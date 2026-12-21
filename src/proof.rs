//! Concrete conversion traces. Bounds and contract checking are compiler
//! decisions; the MMB format records arithmetic on the particular witness.
use crate::{
    Result,
    column::{self, BlockError, BoundError, CountdownError, Interval, OrderSource, PairError,
        ReplayError, RowError, TermError, TraceError},
    front::{Atom, Bound, Function},
};
use serde_core::de::{DeserializeSeed, Deserializer, Error, SeqAccess, Visitor};
// The L0 name table already contains eight primitive terms and sixteen definitions.
pub const TRACE_CELLS: usize = 4096 - 24;
pub const OUTPUT_BYTES: usize = 4096 * 2048;

pub(crate) use column::input_range;

// verus-boundary e7b5d87a7f5f179c6f849b0dd0120cae8169feba8c8e6047843026e4b1b10abb Share the unguarded endpoints with sampling, including conflicts for the draw to reject.
pub(crate) fn input_ranges(f: &Function) -> Vec<Interval> {
    column::premise_ranges(f.inputs, &f.requires)
}

// verus-boundary 7d39c8d1531bf43063e730b226145cef079ff196405e8d19fe4a7f503d433726 Resolve an initial bound without assuming that the success branch executes.
pub(crate) fn interval(x: Atom, f: &column::BackendFunction, limits: &[Interval]) -> Interval {
    column::validation_limit(x, &column::premise_ranges(f.inputs, f.pre), limits).expect("known earlier node")
}

// verus-boundary 072c8171db0ee7b9ad3dff91437ec813f0943d5f4c8ccd5e340d822739074f79 Slice the success premises at the generated boundary shared by arithmetic and order proofs.
fn scope<'a>(f: &column::BackendFunction<'a>) -> (usize, &'a [Bound]) {
    let (split, count) = column::input_scope(f.nodes.len(), f.predicate_len,
        !f.fallback.is_empty(), f.countdown.is_some(), f.guard.len());
    (split, &f.guard[..count])
}

// verus-boundary 53c5dbf03f1d3dbfc3a16be0e25701f79927a9861940fb5524e3a03cd4a90df5 Supply the stored input count, predicate boundary and function form to the generated rule.
fn order_pair(f: &column::BackendFunction, source: OrderSource) -> Option<Bound> {
    column::order_pair(source, f.inputs, f.predicate_len, !f.fallback.is_empty(), f.countdown.is_some())
}

// verus-boundary d95df13cb5d73a90f7e0be14da6d27924578b711a186bf1084c388b1f53de3cc Enumerate candidate nodes and checks in the same order as validation for the finite producer.
pub fn order_targets<'a>(f: &'a column::BackendFunction<'_>) -> impl Iterator<Item = Bound> + 'a {
    f.nodes.iter().enumerate().map(|(i, &n)| OrderSource::Node(i, n))
        .chain(f.checks.iter().map(|&(pair, why)| OrderSource::Check(pair, matches!(why, column::Origin::Call))))
        .filter_map(move |source| order_pair(f, source))
}

// verus-boundary cedf2f2c59b90cc0c20f7c8724c7b53db9d1eafa420ec34582cef0e1ba3be810 Supply original premises and only the active guard slice to the checked path search.
pub fn order_path(f: &column::BackendFunction, small: Atom, large: Atom) -> Option<Vec<Atom>> {
    let (_, active) = scope(f);
    column::order_path(small,large,f.inputs,f.countdown.is_some(),f.pre,active)
}

// verus-boundary 5ed04745fee49d4e552ebae0ada2a24aa8fe8e2e948297c2a652cbe00e712be1 Preserve SSA, input bounds and ordered check reasons at the validator and format the first failure.
pub fn validate(f: &Function) -> Result<()> {
    validate_unit(&f.backend())
}

// verus-boundary 5f2c71be69c6ac281f93a719f9c72cc846bde77cffe7b7d1f6f792f48de56868 Check the borrowed function without rebuilding its tables.
pub(crate) fn validate_unit(f: &column::BackendFunction) -> Result<()> {
    f.validate().map_err(|e| validation_error(f, e))
}

// verus-boundary 534b4955cfc3ed2dc6f26aff90a6a76d62ebbed02beacfac45a6f2db536a418b Resolve the first failing check against the original ordered diagnostic table.
fn validation_error(f: &column::BackendFunction, error: column::ValidationError) -> String {
    use column::ValidationError::*;
    match error {
        Size => format!("CAPACITY: SSA node {}", crate::front::SSA_NODES),
        Witness => "PROOF_GAP: missing complete witness".into(),
        Countdown => "PROOF_GAP: loop needs initial upper bound <=1024, preserved invariant, 0 < step <= guard and guard <= exit".into(),
        Post => "PROOF_GAP: SSA expression differs from postcondition".into(),
        Node(i,1) => format!("PROOF_GAP: OBL_HORIZON_U64 node {i}"),
        Node(i,2) => format!("PROOF_GAP: OBL_SUB_EXACT node {i}"),
        Node(_,3) => "PROOF_GAP: invalid carry".into(),
        Node(_,_) => "PROOF_GAP: invalid operand".into(),
        Check(i) => {
            let ((a,b),reason) = f.checks[i];
            format!("PROOF_GAP: {} {a:?} <= {b:?}",reason.text())
        }
    }
}

const TACTIC: &[u8] = include_bytes!("../tactics/omega_norm.mm1");

// verus-boundary 276d3acd5064fb13e708fc5c0c43ed24797f538be35535aa0d9b40306c1d6527 Cache the generated proof layouts independently of the function and inputs.
fn templates() -> &'static column::ProofTemplates {
    static TABLE: std::sync::OnceLock<column::ProofTemplates> = std::sync::OnceLock::new();
    TABLE.get_or_init(column::proof_templates)
}

// verus-boundary 25e7604f061b8b007dc4887a8c518946c16b403c1c591d74945fb0c0414cfd18 Supply the verified ordered table to proof generation and format the first error.
pub fn generate<'a>(genesis: &str, funcs: &'a [Function])
    -> Result<((String, String), Vec<column::BackendFunction<'a>>)>
{
    let units = column::backend_functions(funcs);
    let pair = column::write_proofs(templates(), genesis.as_bytes(), TACTIC, &units)
        .map_err(|e| match e {
            column::UnitError::Pair(err) => pair_error(err),
            column::UnitError::Invalid(i, err) => validation_error(&units[i], err),
            column::UnitError::Row(i, err) => row_error(units[i].name, err),
            column::UnitError::Block(i, err) => block_error(units[i].name, err),
        })?;
    Ok((proof_text(pair)?, units))
}

#[cfg(test)]
pub fn emit(genesis: &str, funcs: &[Function]) -> Result<(String, String)> {
    generate(genesis, funcs).map(|(pair, _)| pair)
}

// Read exactly the function's arity. Decoding a Vec first would let one
// oversized row defeat the segment memory bound.
struct Row(usize);

impl<'de> DeserializeSeed<'de> for Row {
    type Value = Vec<u64>;
    // verus-boundary 3064c2813e3bbb5045dedf7f0a1d158fc9f461a8574c9403e6403c764204d991 Request a JSON array for the next machine-word input
    fn deserialize<D: Deserializer<'de>>(
        self,
        decoder: D,
    ) -> std::result::Result<Self::Value, D::Error> {
        decoder.deserialize_seq(self)
    }
}

impl<'de> Visitor<'de> for Row {
    type Value = Vec<u64>;
    // verus-boundary deebc97681034b4670560a524f752898dbdc6c883ddc8c56958abf168dc7eee4 Report the required machine-word arity to serde
    fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "an array of {} unsigned words", self.0)
    }

    // verus-boundary c21c6f0778bf2c0ff65acf66c8b4172366335d4e6b465319f1403777d1473af8 Decode only the declared words and reject missing or additional array entries
    fn visit_seq<A: SeqAccess<'de>>(
        self,
        mut seq: A,
    ) -> std::result::Result<Self::Value, A::Error> {
        let mut row = Vec::with_capacity(self.0);
        for i in 0..self.0 {
            row.push(
                seq.next_element()?
                    .ok_or_else(|| A::Error::invalid_length(i, &self))?,
            );
        }
        if seq.next_element::<u64>()?.is_some() {
            return Err(A::Error::custom("too many input words"));
        }
        Ok(row)
    }
}

struct Batches<F> {
    width: usize,
    consume: F,
}

impl<'de, F: FnMut(usize, &[Vec<u64>]) -> Result<()>> Visitor<'de> for Batches<F> {
    type Value = usize;
    // verus-boundary ab4d12c53095794397467b7863d19b192922c0141976f45b1413fc2134bd7352 Describe the replay input sequence
    fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("a nonempty array of replay inputs")
    }

    // verus-boundary bbb34e7de17d17dc73f6142bb5101db75950337f5fe25d157c87959aa3e84bf9 Decode one group and pass its borrowed rows to differential execution and proof emission
    fn visit_seq<A: SeqAccess<'de>>(mut self, mut seq: A) -> std::result::Result<usize, A::Error> {
        let mut start = 0;
        let mut rows = Vec::with_capacity(crate::limits::REPLAY_ROWS);
        loop {
            while rows.len() < crate::limits::REPLAY_ROWS {
                let Some(row) = seq.next_element_seed(Row(self.width))? else {
                    break;
                };
                rows.push(row);
            }
            if rows.is_empty() {
                if start == 0 {
                    return Err(A::Error::custom("empty replay"));
                }
                break;
            }
            let next = crate::limits::replay_next(start, rows.len())
                .ok_or_else(|| A::Error::custom("replay index overflow"))?;
            (self.consume)(start, &rows).map_err(A::Error::custom)?;
            start = next;
            if rows.len() < crate::limits::REPLAY_ROWS {
                break;
            }
            rows.clear();
        }
        Ok(start)
    }
}

// verus-boundary 47ad269ee2763fe0926281191ea5ea75e6571ba33f53f17154d87acd74f55344 Stream one complete JSON sequence while retaining original compiler errors
pub fn read_replay(
    input: impl std::io::Read,
    width: usize,
    mut consume: impl FnMut(usize, &[Vec<u64>]) -> Result<()>,
) -> Result<usize> {
    let mut decoder = serde_json::Deserializer::from_reader(std::io::BufReader::new(input));
    let mut failure = None;
    let batches = Batches {
        width,
        consume: |start, rows: &[Vec<u64>]| {
            consume(start, rows).inspect_err(|e| failure = Some(e.clone()))
        },
    };
    (&mut decoder)
        .deserialize_seq(batches)
        .and_then(|n| decoder.end().map(|_| n))
        .map_err(|e| failure.unwrap_or_else(|| format!("INVALID_INPUT: replay {e}")))
}

// verus-boundary 3b8c8de41f546b30fb9a471c071d5bae9d8f86109090f4a0b6441eab29326e95 Bind a single batch to absolute theorem names and one checked function
pub fn replay(
    genesis: &str,
    f: &column::BackendFunction,
    rows: &[Vec<u64>],
    start: usize,
    mut consume: impl FnMut(usize, (String, String)) -> Result<()>,
) -> Result<()> {
    crate::limits::replay_next(start, rows.len()).ok_or("INVALID_INPUT: invalid replay range")?;
    let program = f.trace().map_err(|e| validation_error(f, e))?;
    let mut next = 0;
    let mut pending = Vec::new();
    while next < rows.len() {
        let first = start + next;
        let part = column::replay_part(templates(), genesis.as_bytes(), TACTIC, &program,
            start, rows, &mut next, &mut pending).map_err(|e| match e {
                ReplayError::Pair(e) => pair_error(e),
                ReplayError::Row(name, e) => row_error(&String::from_utf8_lossy(&name), e),
                ReplayError::Block(name, e) => block_error(&String::from_utf8_lossy(&name), e),
            })?;
        consume(first, proof_text(part)?)?;
    }
    Ok(())
}

// verus-boundary 98d9bb138c52fa3d26395c07e06a4b2181f38f9723d1fb1304f201e82842cf08 Keep the first diagnostic and the original absolute replay number.
fn row_error(label: &str, error: RowError) -> String {
    match error {
        RowError::Shape => "PROOF_GAP: invalid trace program".into(),
        RowError::Arity => format!("INVALID_INPUT: wrong arity for {label}"),
        RowError::Node(TraceError::Predicate) => "PROOF_GAP: invalid predicate".into(),
        RowError::Node(TraceError::Operand) | RowError::Bound(BoundError::Operand) =>
            "PROOF_GAP: invalid witness operand".into(),
        RowError::Node(TraceError::Overflow) => "PROOF_GAP: witness overflow".into(),
        RowError::Node(TraceError::Carry) => "PROOF_GAP: invalid carry".into(),
        RowError::Bound(BoundError::Premise(x, y)) =>
            format!("INVALID_INPUT: {label} witness violates requires ({x} > {y})"),
        RowError::Bound(BoundError::Local) => "PROOF_GAP: witness violates local bound".into(),
        RowError::Loop(CountdownError::Step) =>
            "PROOF_GAP: non-decreasing loop or failed invariant".into(),
        RowError::Loop(CountdownError::Exit) => "PROOF_GAP: invalid loop exit".into(),
    }
}

// verus-boundary 11589e4a0ed53e73ac77bc3ca7519c92cac2e67e50b3e79621e134ae6dbcdf21 Keep the original byte limit and first failing theorem in the CLI diagnostic.
pub(crate) fn pair_error(error: PairError) -> String {
    match error {
        PairError::Slot => "PROOF_GAP: invalid trace slot".into(),
        PairError::Term(TermError::Digit) => "PROOF_GAP: digit mismatch".into(),
        PairError::Term(TermError::Terminal) => "PROOF_GAP: terminal mismatch".into(),
        PairError::Layout(_, _, true) => "PROOF_GAP: non-byte in compiler layout".into(),
        PairError::Layout(pos, field, false) => format!("PROOF_GAP: invalid compiler layout at byte {pos}, field {field}"),
        PairError::Capacity(kind, name) => {
            let file = if kind == 0 { "target.mm0" } else { "proof.mm1" };
            format!("CAPACITY: {file} byte {OUTPUT_BYTES} at {}", String::from_utf8_lossy(&name))
        }
    }
}

// verus-boundary 85f9f59fa0b669c23378b23a130ebac80386452d275ef7bdcd44c2f2ec8f28cd Translate the first failing trace and its remaining slot budget.
fn block_error(label: &str, error: BlockError) -> String {
    match error {
        BlockError::Missing => "PROOF_GAP: missing arithmetic witness trace".into(),
        BlockError::Capacity(cell) =>
            format!("CAPACITY: trace {label} cell {cell} (global {TRACE_CELLS})"),
        BlockError::Pair(e) => pair_error(e),
    }
}

// verus-boundary 45892c4288df52d14bb811bd4b0511cd3539fc6929781aa815307aac124462a9 Check the two byte streams at the UTF-8 boundary.
fn proof_text((target, proof): (Vec<u8>, Vec<u8>)) -> Result<(String, String)> {
    let text = |bytes| String::from_utf8(bytes).map_err(|_| "PROOF_GAP: invalid cell name");
    Ok((text(target)?, text(proof)?))
}

//! Concrete conversion traces. Bounds and contract checking are compiler
//! decisions; the MMB format records arithmetic on the particular witness.
use crate::{
    Result,
    column::{self, BlockError, BoundError, CountdownError, Interval, PairError,
        REPLAY_ROWS, ReplayBatchStep, ReplayError, RowError, TermError, TraceError, replay_batch_step, replay_next},
    front::{Atom, Function},
};
use serde_core::de::{DeserializeSeed, Deserializer, Error, SeqAccess, Visitor};
// The L0 name table already contains eight primitive terms and sixteen definitions.
pub const TRACE_CELLS: usize = 4096 - 24;

pub(crate) use column::{input_range, OUTPUT_BYTES};

// verus-boundary e7b5d87a7f5f179c6f849b0dd0120cae8169feba8c8e6047843026e4b1b10abb Share the unguarded endpoints with sampling, including conflicts for the draw to reject.
pub(crate) fn input_ranges(f: &Function) -> Vec<Interval> {
    column::premise_ranges(f.inputs, &f.requires)
}

// verus-boundary 64c7b19b8ab940b55d3d0dad3d27dd348491dcc9e5e2a6ecf61ddcaee41490e7 Resolve an initial bound without assuming that the success branch executes.
pub(crate) fn interval(x: Atom, f: &Function, limits: &[Interval]) -> Interval {
    column::validation_limit(x, &input_ranges(f), limits).expect("known earlier node")
}

// verus-boundary c4da4fd50be156ffa9d053f853fdd10782f4065a3ab6396f4aa156a9fb1763b8 Preserve SSA, input bounds and ordered check reasons at the validator and format the first failure.
pub fn validate(f: &Function) -> Result<()> {
    f.validate().map_err(|e| validation_error(f, e))
}

// verus-boundary 5cbeb84bfbcaea2c67dd23c18dac7ce72ba2a264ec48775b988950dd4bbe057a Validate a candidate witness count through the verified admission logic and format its first diagnostic.
pub(crate) fn validate_count(f: &Function, count: usize) -> Result<()> {
    f.validate_count(count).map_err(|e| validation_error(f, e))
}

// verus-boundary 21d3592d300030fba99aaa24c3e67e275249cb84524532b68bb803eadb7e5209 Resolve the first failing check against the original ordered diagnostic table.
fn validation_error(f: &column::Compiled, error: column::ValidationError) -> String {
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

pub(crate) const TACTIC: &[u8] = include_bytes!("../tactics/omega_norm.mm1");

// verus-boundary cf31d30887c67fd7619919605c701407a129edcc279a11f24a3a9ae0c5823be0 Cache the generated proof layouts independently of the function and inputs.
pub(crate) fn templates() -> &'static column::ProofTemplates {
    static TABLE: std::sync::OnceLock<column::ProofTemplates> = std::sync::OnceLock::new();
    TABLE.get_or_init(column::proof_templates)
}

// verus-boundary b1b4e23d11492155f7073bf969d7896e6d2507480b0a3397a3bd47eba5317001 Format the first failure against the same definition table.
pub(crate) fn unit_error(functions: &[column::Compiled], error: column::UnitError) -> String {
    match error {
        column::UnitError::Pair(err) => pair_error(err),
        column::UnitError::Invalid(i, err) => validation_error(&functions[i], err),
        column::UnitError::Row(i, err) => row_error(&functions[i].name, err),
        column::UnitError::Block(i, err) => block_error(&functions[i].name, err),
    }
}

#[cfg(test)]
pub fn emit(genesis: &str, functions: &[Function]) -> Result<(String, String)> {
    let pair = column::write_proofs(templates(), genesis.as_bytes(), TACTIC, functions)
        .map_err(|e| unit_error(functions, e))?;
    proof_text(pair)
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

    // verus-boundary 7e0b3abd59f6ac7b4c60393c746fb5b38afe37543dc887b64e989edb7f4bf6da Decode only the declared words and reject missing or additional array entries
    fn visit_seq<A: SeqAccess<'de>>(
        self,
        mut seq: A,
    ) -> std::result::Result<Self::Value, A::Error> {
        let mut row = Vec::with_capacity(self.0);
        let mut cursor = 0;
        while let Some((i, _, _, next)) = column::node_step(0, cursor, self.0, 0) {
            row.push(
                seq.next_element()?
                    .ok_or_else(|| A::Error::invalid_length(i, &self))?,
            );
            cursor = next;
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

    // verus-boundary 0e2c5535cdf67651e811cb242615876012d11a43b93b984bf3d6a1ab86ba8f51 Decode one group and pass its borrowed rows to differential execution and proof emission
    fn visit_seq<A: SeqAccess<'de>>(mut self, mut seq: A) -> std::result::Result<usize, A::Error> {
        let mut start = 0;
        let mut rows = Vec::with_capacity(REPLAY_ROWS);
        let mut eof = false;
        loop {
            match replay_batch_step(start, rows.len(), eof) {
                ReplayBatchStep::Read => match seq.next_element_seed(Row(self.width))? {
                    Some(row) => rows.push(row),
                    None => eof = true,
                },
                ReplayBatchStep::Send(next, stop) => {
                    (self.consume)(start, &rows).map_err(A::Error::custom)?;
                    if stop {
                        return Ok(next);
                    }
                    start = next;
                    rows.clear();
                }
                ReplayBatchStep::End => return Ok(start),
                ReplayBatchStep::Empty => return Err(A::Error::custom("empty replay")),
                ReplayBatchStep::Limit => return Err(A::Error::custom("replay index overflow")),
            }
        }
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

// verus-boundary 3082fb86f3b67f500397ca0fcff8fbc44eec71f475d73706dfbdb82396254ae0 Check the batch range and request another part only after the consumer accepts this one
pub fn replay(
    genesis: &str,
    f: &column::Compiled,
    rows: &[Vec<u64>],
    start: usize,
    mut consume: impl FnMut(usize, (String, String)) -> Result<()>,
) -> Result<()> {
    replay_next(start, rows.len()).ok_or("INVALID_INPUT: invalid replay range")?;
    let program = f.trace().map_err(|e| validation_error(f, e))?;
    let mut batch = Some(column::replay_batch(&program, rows, start));
    while let Some(current) = batch {
        let (first, part, remaining) = current.part(templates(), genesis.as_bytes(), TACTIC)
            .map_err(|e| match e {
                ReplayError::Pair(e) => pair_error(e),
                ReplayError::Row(name, e) => row_error(&String::from_utf8_lossy(&name), e),
                ReplayError::Block(name, e) => block_error(&String::from_utf8_lossy(&name), e),
            })?;
        consume(first, proof_text(part)?)?;
        batch = remaining;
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

// verus-boundary cadb8aef9ebc0f6ee2a281b07ca12430080cb47db09b84917667151e3e3803a2 Keep the original byte limit and first failing theorem in the CLI diagnostic.
pub(crate) fn pair_error(error: PairError) -> String {
    match error {
        PairError::Slot => "PROOF_GAP: invalid trace slot".into(),
        PairError::Plan => "PROOF_GAP: invalid proof delivery plan".into(),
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

// verus-boundary 845915b01338e12d55395eecfc6d4ef6839bdb50828b775c6642e0c979a91a81 Check the two byte streams at the UTF-8 boundary.
pub(crate) fn proof_text((target, proof): (Vec<u8>, Vec<u8>)) -> Result<(String, String)> {
    let text = |bytes| String::from_utf8(bytes).map_err(|_| "PROOF_GAP: invalid cell name");
    Ok((text(target)?, text(proof)?))
}

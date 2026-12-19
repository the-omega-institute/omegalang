//! Concrete conversion traces. Bounds and contract checking are compiler
//! decisions; the MMB format records arithmetic on the particular witness.
use crate::{
    Result,
    column::{self, BlockError, BoundError, CountdownError, Interval, OrderSource, PairError,
        ReplayError, RowError, TermError, TraceError},
    front::{Atom, Bound, Function, Node, Op},
};
use serde_core::de::{DeserializeSeed, Deserializer, Error, SeqAccess, Visitor};
// The L0 name table already contains eight primitive terms and sixteen definitions.
pub const TRACE_CELLS: usize = 4096 - 24;
pub const OUTPUT_BYTES: usize = 4096 * 2048;

const FULL: Interval = Interval { lo: 0, hi: u64::MAX };

pub(crate) use column::input_range;

// verus-boundary 785d83f6dddbcc448b9b61c7e685e16451b0f86028b1f63e2e3d0031fb48d60a Share the unguarded endpoints with sampling, including conflicts for the draw to reject.
pub(crate) fn input_ranges(f: &Function) -> Vec<Interval> {
    let mut inputs = vec![FULL; f.inputs];
    column::propagate(&f.requires, &[], &mut inputs);
    inputs
}

// verus-boundary 2897c36715b20f28c2c133ca92f098fd940e1fc75d6f3ab78309b80a35e85c41 Read a computed node or an input bound in the current phase.
fn range(x: Atom, inputs: &[Interval], limits: &[Interval]) -> Interval {
    match x {
        Atom::Temp(i) => limits[i],
        _ => column::input_limit(input_range(x, inputs)),
    }
}

// verus-boundary 0294dbd4c2a12298f5333cd1a2a439c9ec18aaa4461d0db27ad3145217f51f85 Resolve an initial bound without assuming that the success branch executes.
pub(crate) fn interval(x: Atom, f: &Function, limits: &[Interval]) -> Interval {
    range(x, &input_ranges(f), limits)
}

// verus-boundary 0ccf8066fc268b911fedc511a04f527cefc21afa30e31379c643abbb5deb949a Slice the success premises at the generated boundary shared by arithmetic and order proofs.
fn scope(f: &Function) -> (usize, &[Bound]) {
    let (split, count) = column::input_scope(f.nodes.len(), f.predicate_len,
        !f.fallback.is_empty(), f.countdown.is_some(), f.guard.len());
    (split, &f.guard[..count])
}

// verus-boundary 224e004d68f18418d4a6409864dc657d087a73b5a477590e3aaca54266b9f9cc Recognize only the original literal certificates before pruning a finite order path.
fn direct_bounds(f: &Function, active: &[Bound], small: Atom, large: Atom) -> bool {
    let (mut top, mut bottom) = (u64::MAX, 0);
    for &(a, b) in f.requires.iter().chain(active) {
        match (a, b) {
            (_, Atom::Const(n)) if a == small => top = column::sample_clip(top, n, 0, false),
            (Atom::Const(n), _) if b == large => bottom = column::sample_clip(bottom, n, 0, true),
            _ => {}
        }
    }
    column::covered((small, top), (large, bottom), false, false, 0)
}

// verus-boundary 5f9b49d55a1ffbe354bb1385aa946c028f8da1f8f39793748111920e4deb59cd Supply the stored input count, predicate boundary and function form to the generated rule.
fn order_pair(f: &Function, source: OrderSource) -> Option<Bound> {
    column::order_pair(source, f.inputs, f.predicate_len, !f.fallback.is_empty(), f.countdown.is_some())
}

// verus-boundary af77a3bcf47ec02851dd38f4d98c9c867ab93ee7c86233bb5aa3c8aad7633b73 Enumerate candidate nodes and checks in the same order as validation for the finite producer.
pub fn order_targets(f: &Function) -> impl Iterator<Item = Bound> + '_ {
    f.nodes.iter().enumerate().map(|(i, &n)| OrderSource::Node(i, n))
        .chain(f.checks.iter().map(|(&pair, &why)| OrderSource::Check(pair, why == "call precondition")))
        .filter_map(|source| order_pair(f, source))
}

// verus-boundary e2d6bfcb8e934a4f41bd5256c940c3bbd3b0226b2eb506082c6fe4d220781413 Index the original premises and reconstruct the shortest chain selected by the generated order rule.
pub fn order_path(f: &Function, small: Atom, large: Atom) -> Option<Vec<Atom>> {
    use std::collections::{BTreeMap, VecDeque};
    if small == large || f.inputs < 3 || f.requires.len() + f.guard.len() < 2
        || !matches!((small, large), (Atom::Param(_), Atom::Param(_))) {
        return None;
    }
    // The finite producer also queries this function. Preserve its existing
    // proof when a direct comparison or disjoint intervals already suffice.
    let (_, active) = scope(f);
    let edges = f.requires.iter().copied().map(OrderSource::Premise)
        .chain(active.iter().copied().map(OrderSource::Guard))
        .filter_map(|source| order_pair(f, source));
    if !edges.clone().any(|(a, _)| a == small) || f.requires.contains(&(small, large))
        || active.contains(&(small, large)) {
        return None;
    }
    let mut outgoing = BTreeMap::<Atom, Vec<Bound>>::new();
    for edge in edges {
        outgoing.entry(edge.0).or_default().push(edge);
    }
    let mut queue = VecDeque::from([small]);
    let mut parent = BTreeMap::from([(small, small)]);
    while let Some(here) = queue.pop_front() {
        for edge in outgoing.remove(&here).unwrap_or_default() {
            let next = edge.1;
            match column::order_link(here, large, edge, parent.contains_key(&next)) {
                1 => {
                    parent.insert(next, here);
                    queue.push_back(next);
                }
                2 => {
                    if direct_bounds(f, active, small, large) {
                        return None;
                    }
                    let mut path = vec![next, here];
                    let mut cursor = here;
                    while cursor != small {
                        cursor = *parent.get(&cursor)?;
                        path.push(cursor);
                    }
                    path.reverse();
                    return Some(path);
                }
                _ => {}
            }
        }
    }
    None
}

// verus-boundary 7af054430f85983d8464a1e1b0d1baa201d28d18ecb3e4dfa7189c8980f6e9d5 Supply ordered operands, lazy representative and order tables to the generated validation passes.
pub fn validate(f: &Function) -> Result<()> {
    let high = f.countdown.map_or(0, |_| interval(Atom::Param(0), f, &[]).hi);
    match column::admission(f.witness.len(), f.inputs, f.countdown, high) {
        1 => return Err("PROOF_GAP: missing complete witness".into()),
        2 => return Err("PROOF_GAP: loop needs initial upper bound <=1024, preserved invariant, 0 < step <= guard and guard <= exit".into()),
        _ => {}
    }
    let roots = std::cell::OnceCell::<Vec<Atom>>::new();
    let table = || roots.get_or_init(|| column::words(&f.nodes).roots);
    let root = |a| match a {
        Atom::Temp(_) => column::word_root(a, table()),
        _ => a,
    };
    let same_word = |x,y| Node::Binary(Op::Sub,root(x),root(y)).zero_source().is_some();
    let covered = |guards: &[Bound], small, large, top, bottom, carry| {
        let pair = (small, large);
        column::covered((small, top), (large, bottom),
            f.requires.contains(&pair), guards.contains(&pair), carry)
    };
    let chained = |source| order_pair(f, source)
        .is_some_and(|(small, large)| order_path(f, small, large).is_some());
    let (split, active) = scope(f);
    let (prefix, body) = f.nodes.split_at(split);
    let mut inputs = input_ranges(f);
    let mut limits = Vec::with_capacity(f.nodes.len());
    let schedule = column::validation_plan(f.post.len(),f.otherwise.len(),split,
        f.nodes.len(),active.len(),f.checks.len());
    for pass in schedule {
        use column::ValidationPass::*;
        match pass {
            Skip => {}
            Equalities(failed) => {
                let rows = if failed { &f.otherwise } else { &f.post };
                for &(a,b) in rows {
                    match column::equality(a,b,failed) {
                        Ok(None) => continue,
                        Ok(Some(source)) => {
                            let known = roots.get().map_or(&[][..], Vec::as_slice);
                            if column::zero_chain(&f.nodes,source,known)
                                .or_else(|| column::zero_chain(&f.nodes,source,table())) == Some(true) {
                                continue;
                            }
                        }
                        Err(()) => {}
                    }
                    return Err("PROOF_GAP: SSA expression differs from postcondition".into());
                }
            }
            Guard => column::propagate(&f.requires,active,&mut inputs),
            Nodes(success) => {
                let (nodes,guards) = if success { (body,active) } else { (prefix,&[][..]) };
                for &node in nodes {
                    let i = limits.len();
                    let range = |a| range(a, &inputs, &limits);
                    use column::{Evidence, Inspection};
                    let (op,limb,x,y,carry,query) = match column::inspect(node) {
                        Inspection::Choice(left,right,yes,no) => {
                            let bounded = |a| column::term(a, range(a), match a {
                                Atom::Temp(j) => Some(f.nodes[..i][j]),
                                _ => None,
                            });
                            limits.push(column::select_interval(
                                bounded(left), bounded(right), bounded(yes), bounded(no),
                            ));
                            continue;
                        }
                        Inspection::Arithmetic(op,limb,x,y,carry,query) => (op,limb,x,y,carry,query),
                    };
                    if query == 1 {
                        if same_word(x,y) {
                            limits.push(Interval { lo: 0, hi: 0 });
                            continue;
                        }
                        if let Some(source) = column::remainder(&f.nodes[..i], node) {
                            limits.push(range(source));
                            continue;
                        }
                    }
                    let (a,b,c) = (range(x),range(y),carry.map_or(0, |v| range(v).hi));
                    let direct = query != 0 && covered(guards,y,x,b.hi,a.lo,c);
                    let ordered = match column::evidence(query,direct) {
                        Evidence::Absent => false,
                        Evidence::Direct => true,
                        Evidence::Path => chained(OrderSource::Node(i,node)),
                        Evidence::Borrow => carry.is_some_and(|bit|
                            column::cleared_borrow(prefix,&f.requires,x,y,bit)
                            || column::cleared_borrow(prefix,guards,x,y,bit)),
                    };
                    let (error, bound) = column::arithmetic_bound(op, limb, a, b, c, ordered);
                    match error {
                        0 => limits.push(bound),
                        1 => return Err(format!("PROOF_GAP: OBL_HORIZON_U64 node {i}")),
                        2 => return Err(format!("PROOF_GAP: OBL_SUB_EXACT node {i}")),
                        _ => return Err("PROOF_GAP: invalid carry".into()),
                    }
                }
            }
            Checks => {
                let bound = |a| range(a, &inputs, &limits);
                for (&(a, b), reason) in &f.checks {
                    let call = *reason == "call precondition";
                    let direct = covered(active,a,b,bound(a).hi,bound(b).lo,0);
                    let ok = match column::evidence(column::local_query(call),direct) {
                        column::Evidence::Direct => true,
                        column::Evidence::Path => chained(OrderSource::Check((a,b),call)),
                        _ => false,
                    };
                    if !ok {
                        return Err(format!("PROOF_GAP: {reason} {a:?} <= {b:?}"));
                    }
                }
            }
        }
    }
    Ok(())
}

const TACTIC: &[u8] = include_bytes!("../tactics/omega_norm.mm1");

// verus-boundary 276d3acd5064fb13e708fc5c0c43ed24797f538be35535aa0d9b40306c1d6527 Cache the generated proof layouts independently of the function and inputs.
fn templates() -> &'static column::ProofTemplates {
    static TABLE: std::sync::OnceLock<column::ProofTemplates> = std::sync::OnceLock::new();
    TABLE.get_or_init(column::proof_templates)
}

// verus-boundary 5ee8785f5b66ac7e3d605a93aeafcc045f2f346b709a250b57c9df19ce759f1c Bind each function name to its own prepared witness and preserve declaration order.
pub fn emit(genesis: &str, funcs: &[Function]) -> Result<(String, String)> {
    let t = templates();
    let mut block = column::proof_block(t, genesis.as_bytes(), TACTIC).map_err(pair_error)?;
    let mut cells = Vec::new();
    let mut temps = Vec::new();
    for f in funcs {
        let program = prepare(f)?;
        temps.clear();
        cells.clear();
        program.collect(&f.witness, &mut temps, &mut cells).map_err(|e| row_error(&f.name, e))?;
        block.witness(t, f.name.as_bytes(), &cells).map_err(|e| block_error(&f.name, e))?;
    }
    proof_text(block.finish(t).map_err(pair_error)?)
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

// verus-boundary 740d9d2e46336a1978c797c06e62fb994c0de26079ecd89bb6fa3dd350bcf97d Bind a single batch to absolute theorem names and one checked function
pub fn replay(
    genesis: &str,
    f: &Function,
    rows: &[Vec<u64>],
    start: usize,
    mut consume: impl FnMut(usize, (String, String)) -> Result<()>,
) -> Result<()> {
    crate::limits::replay_next(start, rows.len()).ok_or("INVALID_INPUT: invalid replay range")?;
    let program = prepare(f)?;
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

// verus-boundary 82cff9be6ca941fe624035b628d3089a6a6eb0b9141762fe5646277aa91126f5 Supply immutable SSA nodes and ordered checks once per function.
fn prepare(f: &Function) -> Result<column::TraceProgram<'_>> {
    validate(f)?;
    let nodes = column::trace_nodes(&f.nodes, f.predicate_len)
        .ok_or_else(|| format!("CAPACITY: SSA node {}", crate::front::SSA_NODES))?;
    Ok(column::TraceProgram {
        inputs: f.inputs, prefix: f.predicate_len, nodes, countdown: f.countdown,
        premises: &f.requires, guards: &f.guard, checks: f.checks.keys().copied().collect(),
        post: &f.post,
    })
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

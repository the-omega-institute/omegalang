//! Concrete conversion traces. Bounds and contract checking are compiler
//! decisions; the MMB format records arithmetic on the particular witness.
use crate::{
    Result,
    column::{self, BitStep, Cell, Interval, OrderSource, Record, bit_step, proof_cells, proof_slot},
    emit::{decimal, expand, omega_name_suffix, omega_proof_stmt, omega_row_text},
    front::{Atom, Bound, Countdown, Function, Node, Op},
};
use serde_core::de::{DeserializeSeed, Deserializer, Error, SeqAccess, Visitor};
use std::collections::BTreeMap;
// The L0 name table already contains eight primitive terms and sixteen definitions.
pub const TRACE_CELLS: usize = 4096 - 24;
pub const OUTPUT_BYTES: usize = 4096 * 2048;

// verus-boundary 94c8012b78859a0aba5d39d53fe3c94822cc4c74dc1c230f81ad4fe191f059f5 Resolve a lane operand in a witness trace.
fn concrete(a: Atom, inputs: &[u64], temps: &[u64]) -> u64 {
    match a {
        Atom::Const(c) => c,
        Atom::Param(i) => inputs[i],
        Atom::Temp(i) => temps[i],
    }
}
const FULL: Interval = Interval { lo: 0, hi: u64::MAX };

// verus-boundary d8ad751886ad308ea528b2b2c24a0aba7a729214a680c6e1fd1f78d42e1f2f68 Visit the SSA prefix backwards and store full source counts for each side.
fn sum_terms(nodes: &[Node], body: usize, root: Atom) -> Option<BTreeMap<Atom, u64>> {
    let mut terms = BTreeMap::new();
    let count = column::sum_source(root, nodes.len(), 0, 1)?;
    if count != 0 { terms.insert(root, count); }
    for (i, &node) in nodes.iter().enumerate().rev() {
        let here = Atom::Temp(i);
        let count = terms.get(&here).copied().unwrap_or(0);
        match column::sum_node(node, i, body, count) {
            column::SumNode::Reject => return None,
            column::SumNode::Keep => {}
            column::SumNode::Split(x, y) => {
                terms.remove(&here);
                for source in [x, y] {
                    let old = terms.get(&source).copied().unwrap_or(0);
                    let total = column::sum_source(source, i, old, count)?;
                    if total != 0 { terms.insert(source, total); }
                }
            }
        }
    }
    Some(terms)
}

// verus-boundary b6cd68d6903266d400256eed06cbdbf705e0f7299a4a06edadfb24b7b0334233 Compare complete ordered term tables, limiting the checked result to the original body.
pub(crate) fn same_sum(nodes: &[Node], body: usize, checked: Atom, written: Atom) -> bool {
    let Some(prefix) = nodes.get(..body) else { return false; };
    let Some(left) = sum_terms(prefix, body, checked) else { return false; };
    let Some(right) = sum_terms(nodes, body, written) else { return false; };
    left.len() == right.len() && left.into_iter().zip(right).all(|(a, b)| column::sum_term(a, b))
}

// verus-boundary ddc4ec2e712bec1ba9aa47444b9d17607c1be3a4b7288f717717617c9fdadcba Read a parameter or literal. Predicate temporaries cannot supply input bounds.
pub(crate) fn input_range(x: Atom, inputs: &[Interval]) -> Interval {
    match x {
        Atom::Const(n) => Interval { lo: n, hi: n },
        Atom::Param(i) => inputs[i],
        Atom::Temp(_) => FULL,
    }
}

// verus-boundary 43d66ec02e14c5dca1cd514eccfdf9da0ae1ab2c31c2779f62667dd7cfd0a056 Visit edges in source order. A simple path from a literal crosses at most one edge per input.
fn propagate(f: &Function, guards: &[Bound], inputs: &mut [Interval]) {
    let invalid = |a| matches!(a, Atom::Param(i) if i >= f.inputs);
    for _ in 0..f.inputs {
        let mut changed = false;
        for &(a, b) in f.requires.iter().chain(guards) {
            if invalid(a) || invalid(b) {
                continue;
            }
            let x = input_range(a, inputs);
            let y = input_range(b, inputs);
            let (cap, floor) = column::tighten(a, b, x, y);
            if let Atom::Param(i) = a {
                changed |= x.hi != cap;
                inputs[i].hi = cap;
            }
            if let Atom::Param(i) = b {
                changed |= y.lo != floor;
                inputs[i].lo = floor;
            }
        }
        if !changed {
            break;
        }
    }
}

// verus-boundary b94cc82316f2e10ee35c04bff58850d48d3b0177a62b0829f50c9b1a8516ecc2 Share the unguarded endpoints with sampling, including conflicts for the draw to reject.
pub(crate) fn input_ranges(f: &Function) -> Vec<Interval> {
    let mut inputs = vec![FULL; f.inputs];
    propagate(f, &[], &mut inputs);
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

// verus-boundary 4515407bff8631042aaf3c65e7e3ec7118d77cf376d6dd62c0e5432a250603db Walk preceding borrow sources, supply operand bounds and report failed obligations.
pub fn validate(f: &Function) -> Result<()> {
    if f.witness.len() != f.inputs {
        return Err("PROOF_GAP: missing complete witness".into());
    }
    if let Some(c) = f.countdown {
        let high = interval(Atom::Param(0), f, &[]).hi;
        if !crate::limits::countdown_valid(high, c.invariant, c.guard, c.step, c.exit) {
            return Err("PROOF_GAP: loop needs initial upper bound <=1024, preserved invariant, 0 < step <= guard and guard <= exit".into());
        }
    }
    // Ordinary checks take the exact path first. Only build the word
    // index if a proof needs to look through a neutral operation.
    let roots = std::cell::OnceCell::new();
    let root = |a| match a {
        Atom::Temp(_) => {
            let table = roots.get_or_init(|| crate::front::Words::build(&f.nodes).roots);
            column::word_root(a, table)
        }
        _ => a,
    };
    let same_word = |x, y| Node::Binary(Op::Sub, root(x), root(y)).zero_source().is_some();
    // Follow each incoming borrow strictly backwards to a literal zero.
    let zero = |mut a: Atom| {
        let mut end = f.nodes.len();
        while let Atom::Temp(i) = a {
            if i >= end {
                return false;
            }
            a = match f.nodes[i].zero_source() {
                Some(source) => source,
                None => {
                    let source = root(a);
                    if source == a {
                        return matches!(f.nodes[i], Node::Binary(Op::Sub, x, y) if same_word(x, y));
                    }
                    source
                }
            };
            end = i;
        }
        a == Atom::Const(0)
    };
    if f.post.iter().any(|&(a, b)| {
        a != b && !(a == Atom::Const(0) && zero(b) || b == Atom::Const(0) && zero(a))
    }) || f.otherwise.iter().any(|(a, b)| a != b) {
        return Err("PROOF_GAP: SSA expression differs from postcondition".into());
    }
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
    for (nodes, guards) in [(prefix, &[][..]), (body, active)] {
        if !guards.is_empty() {
            propagate(f, guards, &mut inputs);
        }
        for &node in nodes {
            let i = limits.len();
            let range = |a| range(a, &inputs, &limits);
            let (op, limb, x, y, c) = match node {
                Node::Select { left, right, yes, no } => {
                    let bounded = |a| column::term(a, range(a), match a {
                        Atom::Temp(j) => Some(f.nodes[..i][j]),
                        _ => None,
                    });
                    limits.push(column::select_interval(
                        bounded(left), bounded(right), bounded(yes), bounded(no),
                    ));
                    continue;
                }
                Node::Limb { op, x, y, carry, high } => (op, Some(high), x, y, range(carry).hi),
                Node::Binary(op, x, y) => (op, None, x, y, 0),
            };
            let (a, b) = (range(x), range(y));
            let ordered = op == Op::Sub && (covered(guards, y, x, b.hi, a.lo, c)
                || chained(OrderSource::Node(i, node))
                || matches!(node, Node::Limb { carry, high: false, .. } if
                    column::cleared_borrow(prefix, &f.requires, x, y, carry)
                    || column::cleared_borrow(prefix, guards, x, y, carry))
                || limb.is_none() && same_word(x, y));
            let (error, bound) = column::arithmetic_bound(op, limb, a, b, c, ordered);
            match error {
                0 => limits.push(bound),
                1 => return Err(format!("PROOF_GAP: OBL_HORIZON_U64 node {i}")),
                2 => return Err(format!("PROOF_GAP: OBL_SUB_EXACT node {i}")),
                _ => return Err("PROOF_GAP: invalid carry".into()),
            }
        }
    }
    let bound = |a| range(a, &inputs, &limits);
    for (&(a, b), reason) in &f.checks {
        if !covered(active, a, b, bound(a).hi, bound(b).lo, 0)
            && !chained(OrderSource::Check((a,b), *reason == "call precondition")) {
            return Err(format!("PROOF_GAP: {reason} {a:?} <= {b:?}"));
        }
    }
    Ok(())
}

// verus-boundary bfad0fd4a5a7c0244fbd5fb920f1943e330c1355999ff44501dceadaf1df0f42 Append the checked prefix of the generated record and return the last conversion.
fn record(cells: &mut Vec<Cell>, kind: Record, x: u64, y: u64, a: u64, b: u64) -> Option<i128> {
    let (count, first, second) = proof_cells(kind, x, y, a, b);
    let pair = [first, second];
    let used = &pair[..count];
    cells.extend_from_slice(used);
    used.last().map(|c| c.result())
}
impl Cell {
    // verus-boundary dab8bac7192cc912519e79c0b8155817dfb2fe6dc3da8f651fc9806c0f052a64 Map a circuit opcode to signed reference arithmetic.
    fn result(self) -> i128 {
        crate::limits::signed(self.op == Op::Add, self.x, self.y)
    }
    // verus-boundary 0fff7de20f21c75593f57a9cca4a11e955f3e79cdf2bd98ac43b681a1f419fb1 Check the signed reference and nest generated MM0 frames around their shared terminal.
    pub(crate) fn expressions(self, mut n: i128) -> Result<(String, String, char)> {
        let mut carry = 0u64;
        let (mut x, mut y) = (self.x, self.y);
        // Each input bit contributes exactly 7 and 14 bytes. Only the
        // terminal varies in length, up to the nine bytes of "( b1 n0 )".
        let width = (u64::BITS - (x | y).leading_zeros()) as usize;
        let mut expected = Vec::with_capacity(7 * width + 9);
        let mut actual = Vec::with_capacity(14 * width + 9);
        let mut frames = Vec::with_capacity(width);
        let tag = loop {
            match bit_step(self.op, x, y, carry) {
                BitStep::End { tag, layout } => {
                    if n != i128::from(layout) - 4 {
                        return Err("PROOF_GAP: terminal mismatch".into());
                    }
                    let (tail, len) = column::bit_tail(layout);
                    expected.extend_from_slice(&tail[..len]);
                    actual.extend_from_slice(&tail[..len]);
                    break char::from(tag);
                }
                BitStep::More { name, layout, digit, next } => {
                    if digit != (n & 1) as u64 {
                        return Err("PROOF_GAP: digit mismatch".into());
                    }
                    let (bits, cell, split) = column::bit_frame(name, layout, digit);
                    expected.extend_from_slice(&bits[..5]);
                    actual.extend_from_slice(&cell[..split]);
                    frames.push((bits, cell, split));
                    carry = next;
                    x >>= 1;
                    y >>= 1;
                    n >>= 1;
                }
            }
        };
        for (bits, cell, split) in frames.into_iter().rev() {
            expected.extend_from_slice(&bits[5..]);
            actual.extend_from_slice(&cell[split..]);
        }
        let text = |bytes| String::from_utf8(bytes).map_err(|_| "PROOF_GAP: invalid cell name");
        Ok((text(expected)?, text(actual)?, tag))
    }
}

// verus-boundary 872bdbbe7b6450557e9c78dfba042a7a8ac297941648041a2049156ee782d754 Write MM0 declarations and MM1 macro invocations from the witness trace.
pub fn emit(genesis: &str, funcs: &[Function]) -> Result<(String, String)> {
    emit_rows(
        genesis,
        funcs
            .iter()
            .map(|f| (f, f.name.clone(), f.witness.as_slice())),
        None,
    )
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

// verus-boundary cd2af480395d96b8694dd0c61d580ca6f4fa3e81b12d4dd2ad584f0145a08b4d Bind a single batch to absolute theorem names and one checked function
pub fn replay(
    genesis: &str,
    f: &Function,
    rows: &[Vec<u64>],
    start: usize,
    mut consume: impl FnMut(usize, (String, String)) -> Result<()>,
) -> Result<()> {
    let end = crate::limits::replay_next(start, rows.len())
        .ok_or("INVALID_INPUT: invalid replay range")?;
    let mut first = start;
    let last = emit_rows(
        genesis,
        (start..end)
            .zip(rows)
            .map(|(i, row)| (f, format!("replay{}", decimal(i as u128)), row.as_slice())),
        Some(&mut |offset, part| {
            consume(first, part)?;
            first = start + offset;
            Ok(())
        }),
    )?;
    consume(first, last)
}

type Recorded = std::collections::BTreeSet<(bool, Atom, Atom, Atom)>;

// Predicate borrows precede the body and have their own conversions.
// verus-boundary 2666c44aee4def3a7cecd004297207191a84c4c393a2da1adee08ff22ab9b4bc Read witness values and store the generated conversion and selected SSA result.
fn record_node(
    node: Node,
    witness: &[u64],
    temps: &mut Vec<u64>,
    cells: &mut Vec<Cell>,
    recorded: Option<&mut Recorded>,
) -> Result<()> {
    let plan = node.emission(false);
    let [x, y, a, b] = plan.args;
    let word = plan.word();
    let predicate = recorded.is_none();
    let seen = match (word, recorded) {
        (Some((add, _)), Some(entries)) => !entries.insert((add, x, y, a)),
        _ => false,
    };
    let kind = plan.trace(predicate, seen).ok_or("PROOF_GAP: invalid predicate")?;
    let read = |atom| concrete(atom, witness, temps);
    let (x, y) = (read(x), read(y));
    let result = if let Some((add, high)) = word {
        let carry = read(a);
        record(cells, kind, x, y, carry, 0);
        crate::limits::limb(add, x, y, carry, high)
    } else {
        let (a, b) = if plan.statement == 2 { (read(a), read(b)) } else { (0, 0) };
        let value = record(cells, kind, x, y, a, b).ok_or("PROOF_GAP: missing conversion")?;
        u64::try_from(value).map_err(|_| "PROOF_GAP: witness overflow")?
    };
    temps.push(result);
    Ok(())
}

// verus-boundary 7bb95ccad9ad1fb3b84122234819bd2973009bef6a04cc13051795c59336d59e Read bound operands in source order and record the selected comparisons or diagnostic.
fn row_tests(
    role: u64,
    bounds: impl Iterator<Item = Bound>,
    label: &str,
    witness: &[u64],
    temps: &[u64],
    cells: &mut Vec<Cell>,
) -> Result<bool> {
    for (a, b) in bounds {
        let (x, y) = (concrete(a, witness, temps), concrete(b, witness, temps));
        match column::row_test(role, x, y) {
            0 => return Err(format!("INVALID_INPUT: {label} witness violates requires ({x} > {y})")),
            1 => { record(cells, Record::Bound, x, y, 0, 0); }
            2 => {
                record(cells, Record::Bound, x, y, 0, 0);
                return Ok(false);
            }
            3 => return Err("PROOF_GAP: witness violates local bound".into()),
            _ => unreachable!(),
        }
    }
    Ok(true)
}

// verus-boundary 6a5b9d1c2310463bc5c0d40a68aa0d4749fa0b1292c64cc7d510fe89f96d8940 Store the loop conversions and independently check each decrease and the final exit.
fn row_loop(c: Countdown, mut x: u64, cells: &mut Vec<Cell>) -> Result<()> {
    loop {
        for action in column::row_loop(c.guard, x) {
            match action {
                0 => {}
                1 => { record(cells, Record::Bound, c.guard, x, 0, 0); }
                2 => { record(cells, Record::Binary(Op::Sub), x, c.step, 0, 0); }
                3 => {
                    x = crate::limits::countdown_step(x, c.invariant, c.guard, c.step)
                        .ok_or("PROOF_GAP: non-decreasing loop or failed invariant")?;
                }
                4 => {
                    if !crate::limits::countdown_exit(x, c.invariant, c.guard, c.exit) {
                        return Err("PROOF_GAP: invalid loop exit".into());
                    }
                    return Ok(());
                }
                _ => unreachable!(),
            }
        }
    }
}

// verus-boundary 67801919bce16b2806a0bb53c84fc7cdcc0e505a49ada9791bef3b43929c17c6 Expand the selected layouts and append each declaration or instruction within its budget.
fn write_trace(label: &str, cells: &[Cell], target: &mut String, proof: &mut String) -> Result<()> {
    for (i, c) in cells.iter().enumerate() {
        let slot = proof_slot(i, cells.len()).ok_or("PROOF_GAP: invalid trace slot")?;
        let n = c.result();
        let [arity, first, second, sign] = column::row_output(slot, n < 0);
        let index = decimal(i as u128);
        let suffix = expand(omega_name_suffix, slot, &[index.as_str()][..arity as usize]);
        let name = expand(omega_row_text, 2, &[label, &suffix]);
        let (expected, actual, tag) = c.expressions(n)?;
        for kind in [first, second] {
            let (output, text) = match kind {
                0 => (&mut *target, expand(omega_proof_stmt, kind, &[&name, &expected, &actual])),
                1 => {
                    let z = expand(omega_row_text, sign, &[&decimal(n.unsigned_abs())]);
                    let instruction = expand(
                        omega_proof_stmt,
                        kind,
                        &[&name, &tag.to_string(), &decimal(c.x.into()), &decimal(c.y.into()), &z],
                    );
                    (&mut *proof, instruction)
                }
                _ => unreachable!(),
            };
            match column::row_space(kind + 1, output.len(), text.len()) {
                1 => output.push_str(&text),
                3 => return Err(format!("CAPACITY: target.mm0 byte {OUTPUT_BYTES} at {name}")),
                4 => return Err(format!("CAPACITY: proof.mm1 byte {OUTPUT_BYTES} at {name}")),
                _ => unreachable!(),
            }
        }
    }
    Ok(())
}

// verus-boundary 0621a746a5d2c913f1ba70711dcf6e45a0ab431c1030bdf7eca0b63e35accaa3 Traverse the selected SSA ranges, retain row storage and dispatch the generated phases.
fn emit_rows<'a>(
    genesis: &str,
    rows: impl Iterator<Item = (&'a Function, String, &'a [u64])>,
    mut split: Option<&mut dyn FnMut(usize, (String, String)) -> Result<()>>,
) -> Result<(String, String)> {
    let begin = || {
        let mut proof = format!("{genesis}\n{}", include_str!("../tactics/omega_norm.mm1"));
        proof.push_str(&expand(omega_row_text, 3, &[]));
        (genesis.to_owned(), proof)
    };
    let close = expand(omega_row_text, 4, &[]);
    let space = if split.is_some() { 3 } else { 0 };
    let (mut target, mut proof) = begin();
    let mut emitted = 0usize;
    for (offset, (f, label, witness)) in rows.enumerate() {
        validate(f)?;
        let mut cells = vec![];
        let mut temps = vec![];
        let mut active = true;
        let mut state = 0;
        loop {
            state = column::row_phase(
                state, f.inputs, witness.len(), f.countdown.is_some(), active, cells.len(), f.nodes.len(),
            );
            match state {
                0 => return Err(format!("INVALID_INPUT: wrong arity for {label}")),
                1 => {
                    for &node in &f.nodes[..f.predicate_len] {
                        record_node(node, witness, &mut temps, &mut cells, None)?;
                    }
                }
                2 => {
                    row_tests(0, f.requires.iter().copied(), &label, witness, &temps, &mut cells)?;
                }
                3 => row_loop(f.countdown.unwrap(), witness[0], &mut cells)?,
                4 => {
                    active = row_tests(1, f.guard.iter().copied(), &label, witness, &temps, &mut cells)?;
                }
                5 => {
                    let mut recorded = Recorded::new();
                    for &node in &f.nodes[f.predicate_len..] {
                        record_node(node, witness, &mut temps, &mut cells, Some(&mut recorded))?;
                    }
                }
                6 => {
                    row_tests(2, f.checks.keys().copied(), &label, witness, &temps, &mut cells)?;
                }
                7 => {
                    for &(a, b) in &f.post {
                        let x = concrete(a, witness, &temps);
                        let y = concrete(b, witness, &temps);
                        record(&mut cells, Record::Binary(Op::Sub), x, y, 0, 0);
                    }
                }
                8 => match column::row_space(space, emitted, cells.len()) {
                    0 => return Err("PROOF_GAP: missing arithmetic witness trace".into()),
                    1 => emitted += cells.len(),
                    2 => return Err(format!(
                        "CAPACITY: trace {label} cell {} (global {TRACE_CELLS})",
                        TRACE_CELLS - emitted
                    )),
                    5 => {
                        // The current row is complete, but none of it was written yet.
                        proof.push_str(&close);
                        split.as_mut().ok_or("PROOF_GAP: unexpected replay part")?(
                            offset, (target, proof),
                        )?;
                        (target, proof) = begin();
                        emitted = cells.len();
                    }
                    _ => unreachable!(),
                },
                9 => write_trace(&label, &cells, &mut target, &mut proof)?,
                10 => break,
                _ => unreachable!(),
            }
        }
    }
    proof.push_str(&close);
    Ok((target, proof))
}

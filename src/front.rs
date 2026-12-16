//! Typed single-assignment IR. Registers are flattened in index order at elaboration.
use crate::{
    Result,
    column::{self, TypeForm, WordView, omega_intern, omega_kind},
};
use std::{borrow::Cow, cell::RefCell, cmp::Ordering, collections::{BTreeMap, btree_map::Entry}, sync::LazyLock};

pub const SOURCE_BYTES: usize = u16::MAX as usize;
pub const TOKENS: usize = 4096;
pub const SSA_NODES: usize = 4096;
pub const DEPTH: usize = 64;

pub use crate::column::{Atom, Node, Op, Type};
pub type Bound = (Atom, Atom);

static OPERANDS: LazyLock<Vec<String>> = LazyLock::new(|| {
    let text = crate::emit::expand(column::generated_operand::omega_terminal, 0, &[]);
    std::iter::once(String::new()).chain(text.split_ascii_whitespace().map(str::to_owned)).collect()
});

// Index zero is reserved for padding and unknown input.
static TERMINALS: LazyLock<Vec<String>> = LazyLock::new(|| {
    let mut words = vec![String::new()];
    for group in 0..=1 {
        let text = crate::emit::expand(column::generated_body::omega_terminal, group, &[]);
        words.extend(text.split_ascii_whitespace().map(str::to_owned));
    }
    words
});

static HEADER: LazyLock<String> = LazyLock::new(|| crate::emit::expand(column::header_words, 0, &[]));

// One byte per possible slot, with zero for empty. Only spellings from the
// generated tables get an entry. A spelling may occur in several grammars.
const WORD_SLOTS: usize = 1084; // word_slot gives 0..=1083 for every byte slice.
struct Vocabulary {
    slots: [u8; WORD_SLOTS],
    entries: Vec<(&'static str, [u8; 3])>,
}

static WORDS: LazyLock<Vocabulary> = LazyLock::new(|| {
    let mut slots = [0u8; WORD_SLOTS];
    let mut entries = Vec::with_capacity(OPERANDS.len() + TERMINALS.len() + 3);
    entries.push(("", [0u8; 3]));
    let mut bind = |word: &'static str, table: usize, pos: usize| {
        let slot = column::word_slot(word.as_bytes());
        assert_ne!(slot, 0, "unsupported grammar word {word}");
        if slots[slot] == 0 {
            slots[slot] = u8::try_from(entries.len()).expect("too many grammar words");
            entries.push((word, [0; 3]));
        }
        let (prior, marks) = &mut entries[slots[slot] as usize];
        assert_eq!(*prior, word, "grammar word collision");
        assert_eq!(marks[table], 0, "duplicate grammar word {word}");
        marks[table] = u8::try_from(pos).expect("too many grammar positions");
    };
    for (slot, table) in [&*OPERANDS, &*TERMINALS].into_iter().enumerate() {
        for (i, word) in table.iter().enumerate().skip(1) {
            bind(word, slot, i);
        }
    }
    for (i, word) in HEADER.split_ascii_whitespace().enumerate() {
        bind(word, 2, i + 1);
    }
    Vocabulary { slots, entries }
});

// verus-boundary 99b362e09ff948337151cfcf55def4c06e3e2e5376ab74dbb82f1fcf733205fb Read the candidate from the generated vocabulary and return its registered positions only on a full match.
pub(crate) fn grammar_marks(raw: &[u8]) -> [u64; 3] {
    let words = &*WORDS;
    let id = words.slots[column::word_slot(raw)];
    let (word, marks) = words.entries[id as usize];
    if id != 0 && column::word_match(raw, word.as_bytes()) {
        marks.map(u64::from)
    } else {
        [0; 3]
    }
}

// Each parsed body owns its index. Only insertion order reaches the backends.
#[derive(Default)]
struct Nodes {
    ordered: Vec<Node>,
    index: BTreeMap<crate::column::NodeKey, usize>,
    body_len: usize,
    // Success-contract only. Each pair was found by both complete chains.
    projections: BTreeMap<Atom, Atom>,
    words: Option<std::cell::OnceCell<Words>>,
}

pub(crate) struct Words {
    pub(crate) roots: Vec<Atom>,
    index: BTreeMap<column::NodeKey, Atom>,
}

impl Words {
    // verus-boundary da69d2b527e739c58064ffc348794a8a719f28e62161a0d8a88937af082032db Index the frozen body once in SSA order and keep the first equivalent computation.
    pub(crate) fn build(body: &[Node]) -> Self {
        let mut words = Self { roots: Vec::with_capacity(body.len()), index: BTreeMap::new() };
        for (i, &node) in body.iter().enumerate() {
            let root = match column::word_view(node, &words.roots) {
                WordView::Exact => Atom::Temp(i),
                WordView::Source(atom) => column::word_root(atom, &words.roots),
                WordView::Operation(key) => *words.index.entry(key).or_insert(Atom::Temp(i)),
            };
            words.roots.push(root);
        }
        words
    }
}

impl Nodes {
    // verus-boundary 2cb0331225e2114a144850fab009150369af36b257f56a50fe5746932f02fdee Enable read-only alternate lookups only before a contract has introduced new nodes.
    fn words(&self) -> Option<&Words> {
        if self.body_len != self.ordered.len() { return None; }
        Some(self.words.as_ref()?.get_or_init(|| Words::build(&self.ordered)))
    }

    // verus-boundary 1903d771817e7d05437d57ecb520c9206ccc590f0f76959847ead068a9f04589 Preserve exact and projected matches before resolving equivalent arithmetic operands.
    fn equation(&self, x: Atom, y: Atom) -> Bound {
        let y = column::bind_view(x, y, self.projections.get(&y).copied());
        if x != y && let Some(words) = self.words() {
            return column::word_equation(x, y, &words.roots);
        }
        (x, y)
    }

    // verus-boundary ebf74f2940ad2db79e88cd1ea3a2bd637ad8c5aef3c403de7e177b2b556b8e32 Discard only a proven sum's private contract nodes and retain all executable obligations.
    fn sum_equation(&mut self, vars: &Env, (x, y): Bound) -> Bound {
        let body = self.body_len;
        let extra = |a: Atom| matches!(a, Atom::Temp(i) if i >= body);
        let (checked, written) = if extra(x) { (y, x) } else { (x, y) };
        if x == y || extra(checked) || self.words.is_none() {
            return (x, y);
        }
        // A narrower intermediate or an inlined call can require a check of
        // the new grouping itself. Such a node must never be erased.
        if body < self.ordered.len()
            && vars.checks.borrow().keys().any(|&(a, b)| extra(a) || extra(b))
        {
            return (x, y);
        }
        if !crate::proof::same_sum(&self.ordered, body, checked, written) {
            return (x, y);
        }
        for node in self.ordered.drain(body..) {
            self.index.remove(&node.lookup_key());
        }
        (checked, checked)
    }

    // verus-boundary 6a949145f5e41a2b89a3e2b1017571ef11e1ddac5b486c9b263f4c810e5f32bf Probe the original ordered key first, then at most two proved views per selection operand.
    fn selection(&self, node: Node) -> Option<Atom> {
        let find = |n: Node| self.index.get(&n.lookup_key()).copied().map(Atom::Temp);
        let exact = find(node);
        if exact.is_some() || self.projections.is_empty() {
            return exact;
        }
        let Node::Select { left, right, yes, no } = node else { return None };
        let views = |a| std::iter::once(a).chain(self.projections.get(&a).copied());
        for left in views(left) {
            for right in views(right) {
                for yes in views(yes) {
                    for no in views(no) {
                        if let Some(word) = find(Node::Select { left, right, yes, no }) {
                            return Some(word);
                        }
                    }
                }
            }
        }
        None
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct Value {
    pub reg: bool,
    bits: u16,
    pub lanes: Vec<Atom>,
}
impl Value {
    // verus-boundary 38fb5d0a32e423060858c2f2c93c9835b18d0f0eba4e040e077c80a07f09f0dd Lower an external scalar token to a one-lane SSA operand.
    fn scalar(a: Atom, bits: u16) -> Self {
        Self {
            reg: false,
            bits,
            lanes: vec![a],
        }
    }
    // verus-boundary e0581ca082115f8c2270197ec728ba8bcaf8ec06edfafc6866f3fe60cfda4b86 Pack the stored shape and width for the generated expression rules.
    fn ty(&self) -> Type {
        Type { reg: self.reg, bits: self.bits, slots: self.lanes.len() }
    }
    // verus-boundary d26a4ac291bfd59400a8597f31aa90e094c01f7165251547a89ccb5003bbd2dc Visit the unsized atoms selected for checking against a word limit.
    fn literals_fit(source: u16, bits: u16, lanes: &[Atom]) -> bool {
        let width = column::literal_width(source, bits);
        if width == 0 {
            return true;
        }
        let cap = limit(width);
        lanes.iter().all(|&a| column::literal_fits(a, cap))
    }
    // verus-boundary 250eb6c24c0784e0094d77c5ef4659218fcfe14291b0017eb530780efef6f51e Use the declaration as the fixed left type and materialize only the requested extension.
    fn typed(mut self, ty: Type) -> Option<Self> {
        let source = self.ty();
        let target = column::expression_type(ty, source, ty.bits);
        let fits = Self::literals_fit(self.bits, target.bits, &self.lanes);
        let (path, count, plan) = column::resolve(ty, source, target, fits);
        match (path, plan) {
            (4 | 5, 1) => {}
            (4 | 5, 2) => {
                self.lanes = (0..count).map(|pos| self.word(count, pos)).collect::<Result<_>>().ok()?;
            }
            _ => return None,
        }
        self.bits = target.bits;
        Some(self)
    }
    // verus-boundary be0322b1704bf42334ba17a738591d0036d713ac4bbbbddfe7a15a9ac5034cda Report the selected diagnostic before exposing paired storage to SSA construction.
    fn pair<'a>(&'a self, rhs: &'a Self, default: u16) -> Result<Pair<'a>> {
        let (left, right) = (self.ty(), rhs.ty());
        let target = column::expression_type(left, right, default);
        let fits = Self::literals_fit(self.bits, target.bits, &self.lanes)
            && Self::literals_fit(rhs.bits, target.bits, &rhs.lanes);
        let (path, count, _) = column::resolve(left, right, target, fits);
        match path {
            0 => Err("TYPE_ERROR: incompatible bit widths".into()),
            1 => Err("TYPE_ERROR: literal exceeds bit width".into()),
            2 => Err("TYPE_ERROR: incompatible lane types".into()),
            3 => Err("TYPE_ERROR: different multiword shapes".into()),
            _ => Ok(Pair { left: self, right: rhs, bits: target.bits, count, wide: path == 5 }),
        }
    }
    // verus-boundary c0d625cd8859e7945181c3a10a49871f98fdb1f78a026c56a8fcb3038653b84f Read a scalar word or a generated zero without changing the original storage.
    fn word(&self, count: usize, pos: usize) -> Result<Atom> {
        column::limb_source(self.reg, self.bits == 0, &self.lanes, count, pos)
            .ok_or_else(|| "TYPE_ERROR: different multiword shapes".into())
    }
}

struct Pair<'a> {
    left: &'a Value,
    right: &'a Value,
    bits: u16,
    count: usize,
    wide: bool,
}

impl Pair<'_> {
    // verus-boundary 36795f1ca4b226c1d18bc27618774b36d3d4e20f1020c54a8a3fff8257fe2eb7 Walk the compared words and bind each generated operation to the preceding result.
    fn chain(
        &self, equal: bool, on: Atom, off: Atom,
        mut step: impl FnMut(Node) -> Result<Option<Atom>>,
    ) -> Result<Option<Atom>> {
        let mut prior = on;
        for i in 0..self.count {
            let (a, b) = self.at(i)?;
            for outer in [false, true] {
                if let Some(node) = column::compare_node(equal, i == 0, outer, a, b, prior, on, off) {
                    let Some(next) = step(node)? else { return Ok(None) };
                    prior = next;
                }
            }
        }
        Ok(Some(prior))
    }

    // verus-boundary 9944ff1caad2773ea2b53ea447d29d446bf7b88f7584ac0f28db80249bc58cf2 Look up complete comparison and output keys without inserting speculative SSA nodes.
    fn projected(
        &self, equal: bool, nodes: &mut Nodes, result: &Pair, plan: u64,
    ) -> Result<Option<Vec<Atom>>> {
        let flag = self.chain(equal, Atom::Const(1), Atom::Const(0), |n| Ok(nodes.selection(n)))?;
        if plan == 1 && flag.is_none() { return Ok(None); }
        let mut lanes = Vec::with_capacity(result.count);
        for pos in 0..result.count {
            let (yes, no) = result.at(pos)?;
            let shared = flag.and_then(|f| nodes.selection(column::result_node(f, yes, no)));
            if plan == 1 && shared.is_none() { return Ok(None); }
            let direct = self.chain(equal, yes, no, |n| Ok(nodes.selection(n)))?;
            let (selected, pair) = column::reuse(plan, shared, direct);
            if let Some((a, b)) = pair {
                nodes.projections.insert(a, b);
                nodes.projections.insert(b, a);
            }
            let Some(word) = selected else { return Ok(None) };
            lanes.push(word);
        }
        Ok(Some(lanes))
    }

    // verus-boundary 5d02391f329877346d08c8754e9fa11de7c04f48ff8aa16c4fcfa596091a1480 Fetch one pair in low-word or register index order.
    fn at(&self, pos: usize) -> Result<Bound> {
        if self.wide {
            Ok((self.left.word(self.count, pos)?, self.right.word(self.count, pos)?))
        } else {
            Ok((self.left.lanes[pos], self.right.lanes[pos]))
        }
    }
}
#[derive(Default, Debug)]
pub struct Function {
    pub name: String,
    pub inputs: usize,
    pub params: Vec<Type>,
    pub output: Type,
    pub checks: BTreeMap<Bound, &'static str>,
    pub witness: Vec<u64>,
    pub requires: Vec<Bound>,
    pub guard: Vec<Bound>,
    // Initial SSA nodes evaluate only input comparisons, even on fallback.
    pub predicate_len: usize,
    pub nodes: Vec<Node>,
    pub result: Vec<Atom>,
    pub fallback: Vec<Atom>,
    pub post: Vec<Bound>,
    pub otherwise: Vec<Bound>,
    pub countdown: Option<Countdown>,
}
#[derive(Clone, Copy, Debug)]
pub struct Countdown {
    pub guard: u64,
    pub invariant: u64,
    pub step: u64,
    pub exit: u64,
}
// verus-boundary 77864f9a1e19b2c7934dbe0406e09f5c2025d76d36ac4b29e26e7c4996c77fe5 Pass both complete UTF-8 spellings to the verified byte comparator.
fn same_name(a: &str, b: &str) -> bool {
    column::name_order(a.as_bytes(), b.as_bytes()) == 0
}

// Bindings own their spelling. A probe borrows the source and uses the same order.
#[derive(Clone)]
struct Spelling<'a>(Cow<'a, str>);
impl PartialEq for Spelling<'_> {
    // verus-boundary 288114a5c8b8a151fec2a1cdb9621c97744783aee2828d30c9a217664991cc79 Delegate equality to the same spelling rule as direct comparisons.
    fn eq(&self, other: &Self) -> bool {
        same_name(&self.0, &other.0)
    }
}
impl Eq for Spelling<'_> {}
impl PartialOrd for Spelling<'_> {
    // verus-boundary ab0d7adf061c8351b1487219671f61640e4cad6a051c81007637155dcb2dd3f6 Expose the total order to the standard collection interface.
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for Spelling<'_> {
    // verus-boundary bb447ec61866a46d400794184561435156ea6bcb93319e50f05064314c9ac5b0 Translate the verified order tag to the Rust ordering enum.
    fn cmp(&self, other: &Self) -> Ordering {
        match column::name_order(self.0.as_bytes(), other.0.as_bytes()) {
            0 => Ordering::Equal,
            1 => Ordering::Less,
            2 => Ordering::Greater,
            _ => unreachable!("invalid spelling order"),
        }
    }
}

#[derive(Clone)]
struct Symbols<T> {
    slots: BTreeMap<Spelling<'static>, usize>,
    values: Vec<T>,
}
impl<T> Symbols<T> {
    // verus-boundary dcc37e0a93fd8fea9c5475385b13e199dbe443d80d60a8d19b764fdc199e2881 Allocate host containers for the current scope.
    fn new() -> Self {
        Self {
            slots: BTreeMap::new(),
            values: Vec::new(),
        }
    }
    // verus-boundary 98f0d1996eb5b1f35851cdad7646497e44000a2e0a2f4e3136453eb9e7bf03c5 Retrieve the one-based slot without allocating a lookup key.
    fn slot(&self, name: &str) -> Option<usize> {
        self.slots.get(&Spelling(Cow::Borrowed(name))).copied()
    }
    // verus-boundary 5a47e29368e9be26f0795c2f87e64baa22a2964093358705f63f887083d41792 Pass the exact name lookup and visible interval to the generated decision.
    fn visible(&self, name: &str, first: usize, limit: usize) -> Option<&T> {
        let slot = self.slot(name).unwrap_or(0);
        let index = crate::column::symbol_slot(slot, first, limit, false)?;
        self.values.get(index)
    }
    // verus-boundary f9df78a0face9bd87170f45ce006cb10191fada3dd440911cbc401ad0d0944d8 Look up an identifier within one local scope.
    fn get(&self, name: &str) -> Option<&T> {
        self.visible(name, 0, self.values.len())
    }
    // verus-boundary 1eaadb4b9a9708e706b0e25b5ae23c2a25246c88e02158c689d2d5fd8a3efc19 Commit only fresh names at the next checked slot and preserve the original on error.
    fn bind(&mut self, name: String, value: T) -> Option<usize> {
        let entry = self.slots.entry(Spelling(Cow::Owned(name)));
        let slot = match &entry {
            Entry::Occupied(existing) => *existing.get(),
            Entry::Vacant(_) => 0,
        };
        let i = crate::column::symbol_slot(slot, 0, self.values.len(), true)?;
        entry.or_insert(i + 1);
        self.values.push(value);
        Some(i)
    }
}
#[derive(Clone, Copy)]
struct Scope<'a> {
    exports: &'a Symbols<Function>,
    paths: &'a [&'a [Token<'a>]],
    first: usize,
    limit: usize,
}
#[derive(Clone)]
struct Env<'a> {
    names: Symbols<Value>,
    prior: Option<Scope<'a>>,
    default_bits: u16,
    types: &'a Types,
    folding: bool,
    pair_result: bool,
    contract_mode: u64,
    checks: &'a RefCell<BTreeMap<Bound, &'static str>>,
}

use crate::limits::limit;

impl Env<'_> {
    // verus-boundary fb8af8465070fd5fc50e761f52eafeb9a5a47a6b8919f1be7d3aa271fdce4937 Intern a local obligation once, preserving the first diagnostic and the existing capacity.
    fn obligation(&self, phase: u64, key: Bound, reason: Option<&'static str>, token: usize) -> Result<()> {
        use std::collections::btree_map::Entry;
        let mut checks = self.checks.borrow_mut();
        let used = checks.len();
        let entry = checks.entry(key);
        let known = matches!(entry, Entry::Occupied(_));
        match (column::merge_bound(phase, known, used, SSA_NODES), entry, reason) {
            (1, Entry::Occupied(_), _) => {}
            (2, Entry::Vacant(slot), None) => { slot.insert("call precondition"); }
            (3, Entry::Vacant(slot), Some(why)) => { slot.insert(why); }
            _ => return Err(format!("CAPACITY: local bounds at token {token}")),
        }
        Ok(())
    }

    // verus-boundary cd33f27ca46550afd5159af0025cfd747b9c921f06ef7d58e6135e5d11fd1f17 Record a horizon check even for an unused temporary.
    fn bounded(&self, a: Atom, bits: u16) -> Atom {
        if column::needs_bound(bits, false) {
            self.checks
                .borrow_mut()
                .insert((a, Atom::Const(limit(bits as u8))), "bit width");
        }
        a
    }
}
type Types = Symbols<Type>;

pub(crate) struct Token<'a> {
    pub(crate) raw: &'a str,
    pub(crate) decoded: Option<Vec<u8>>,
    operand: u64,
    body: u64,
    kind: u64,
    look: column::Look,
}

impl<'a> Token<'a> {
    // verus-boundary c7f8644648b5d61b843779c8b8b076e1a7ea58e045afdf45c83fda2b4a9d0a0d Index each complete nonempty spelling once and cache the generated lookahead.
    fn new(raw: &'a str, decoded: Option<Vec<u8>>) -> Self {
        let [operand, body, extra] = grammar_marks(raw.as_bytes());
        let kind = omega_kind([raw.as_bytes()[0] as u64]).1[0];
        Self { raw, decoded, operand, body, kind, look: column::recognize(operand, extra) }
    }
}

// verus-boundary 3b686ce2831c85daaebd56b42027378b9d3716127e2d9cfa624731bfe0e20f35 Enter the shared scanner at the given byte and return the first complete quoted value.
pub(crate) fn quoted(s: &str, start: usize) -> Result<(usize, Vec<u8>)> {
    let (_, end, bytes) = scan(s, start, 3)?;
    Ok((end, bytes))
}

// verus-boundary 194cb027c25b1d6c2077f35198d45f56e5710bf0941a965369aa5c85e7ff54fd Enter the shared scanner in source mode and collect complete tokens.
pub(crate) fn lex(s: &str) -> Result<Vec<Token<'_>>> {
    Ok(scan(s, 0, 0)?.0)
}

// verus-boundary 9a6360b65e78033d17a293d5106f17fa5fbef73af71a8dfb44f8493d1604a255 Supply UTF-8 windows at character boundaries, store decoded bytes and tokens and report the selected error at its origin.
fn scan(s: &str, mut pos: usize, mut phase: u64) -> Result<(Vec<Token<'_>>, usize, Vec<u8>)> {
    let (mut tokens, mut out) = (Vec::new(), Vec::new());
    let (mut depth, mut mode, mut start) = (0, 0, pos);
    let (mut state, mut high, mut unit) = (8, 0, 0);
    loop {
        let mut symbol = None;
        let [after, end, origin, action, next_phase, level] = match column::scanner_route(s.len(), pos, mode, phase) {
            1 => {
                // The cursor is at a UTF-8 boundary. Only EOF pads the first byte.
                let rest = &s.as_bytes()[pos..];
                let byte = |i: usize| rest.get(i).copied().unwrap_or(0);
                let window = [byte(0), byte(1), byte(2), byte(3)];
                let (scalar, width) = column::source_scalar(window);
                if !rest.is_empty() {
                    symbol = Some(scalar);
                }
                column::scanner_step(s.len(), [
                    mode, window[0] as u64, window[1] as u64, window[2] as u64,
                    u64::from(column::unicode_space(scalar)), width,
                    pos as u64, start as u64, tokens.len() as u64,
                ], depth)
            }
            2 => {
                let block = s.as_bytes()[pos..].first_chunk::<8>()
                    .ok_or_else(|| format!("CAPACITY: token span at byte {start}"))?;
                let [m, end, origin, event, batch] = column::scanner_block(s.len(), pos, start, mode, *block);
                [m, end, origin, event, batch, depth]
            }
            3 => return Ok((tokens, pos, out)),
            4 => {
                // Raw text bytes may be inside a multi-byte scalar. Only
                // take a str slice after consuming the closing quote.
                let invalid = || format!("PARSE_ERROR: invalid text at byte {start}");
                let byte = s.as_bytes().get(pos).copied().unwrap_or(0);
                let [next, pending, prefix, event, value] = column::decode_byte(state, high, unit, byte);
                let (buf, width) = if event == 4 {
                    column::scalar_bytes(value).ok_or_else(invalid)?
                } else {
                    ([value as u8; 4], 1)
                };
                let [write, end, resume, decoder] =
                    column::text_output(event, out.len(), width, phase, next, pos, s.len());
                pos = end as usize;
                (phase, state, high, unit) = (resume, decoder, pending, prefix);
                match write {
                    1 => tokens.push(Token::new(&s[start..pos], Some(std::mem::take(&mut out)))),
                    2 | 4 => out.extend_from_slice(&buf[..width]),
                    3 => {}
                    5 => return Err(format!("PARSE_ERROR: embedded zero at byte {start}")),
                    6 => return Err(format!("CAPACITY: text exceeds 128 bytes at byte {start}")),
                    7 => return Ok((tokens, pos, out)),
                    _ => return Err(invalid()),
                }
                continue;
            }
            _ => return Err(format!("CAPACITY: source byte {SOURCE_BYTES}")),
        };
        (mode, pos, start, phase, depth) = (after, end as usize, origin as usize, next_phase, level);
        let span = || format!("CAPACITY: token span at byte {start}");
        if !s.is_char_boundary(pos) {
            return Err(span());
        }
        match action {
            1 | 3 => {}
            2 => tokens.push(Token::new(s.get(start..pos).ok_or_else(span)?, None)),
            4 => return Err(format!("CAPACITY: token {TOKENS} at byte {start}")),
            5 => return Err(span()),
            6 => return Err(format!("CAPACITY: nesting {DEPTH} at byte {start}")),
            _ => return Err(format!(
                "PARSE_ERROR: invalid symbol {:?} at byte {pos}", symbol.and_then(char::from_u32)
            )),
        }
    }
}
#[derive(Clone, Copy)]
struct Parser<'a> {
    tokens: &'a [Token<'a>],
    position: usize,
    node_base: usize,
    binding: Option<(&'a str, u64)>,
    used_width: bool,
}
impl<'a> Parser<'a> {
    // verus-boundary dfb980dc6030ccf1575d52006ed3940aeadcf3d230c9a9e934fda17498680d0d Read the next .omega token without consuming it.
    fn peek(&self) -> &'a str {
        self.tokens.first().map_or("", |t| t.raw)
    }
    // verus-boundary be20878d503bb2e9a298e02b7309954a1b2df5c61e6abcb3f773b68446cee924 Slice only the generated span and keep the absolute token position.
    fn consume(&mut self, span: usize, want: u64, seen: u64, expected: Option<&str>) -> Result<()> {
        let (event, step) = column::consume(self.tokens.len(), span, want, seen);
        match (event, expected) {
            (1, _) => {
                self.tokens = &self.tokens[step..];
                self.position += step;
                Ok(())
            }
            (_, Some(s)) => Err(format!("PARSE_ERROR: expected {s}, got {:?}", self.peek())),
            _ => Err("PARSE_ERROR: unexpected end of file".into()),
        }
    }
    // verus-boundary 2ac39da9a450c7dc2e7954e1a47f31117da54fdc05ebbc5c29df648a15793b84 Supply exact equality for captured names and declaration spellings.
    fn expect(&mut self, s: &str) -> Result<()> {
        self.consume(1, 1, same_name(self.peek(), s) as u64, Some(s))
    }
    // verus-boundary c71d92cdd83b8f676bc97a6f7d67e18ccd4e4b891baa3df4d68f1ff9cb5cd83e Borrow a token selected by the grammar only after checking the cursor.
    fn word(&mut self) -> Result<&'a Token<'a>> {
        let stream = self.tokens;
        self.consume(1, 1, 1, None)?;
        Ok(&stream[0])
    }
    // verus-boundary 8422f59f2cd10a1e0f54ebc9717f33feaed5faaa5bb49051de093fddb195655b Report the generated shadowing or reserved-name decision after checking EOF.
    fn ident(&mut self) -> Result<String> {
        let token = self.word()?;
        self.identifier(token).map(str::to_owned)
    }
    // verus-boundary 1acaf3a11d5578798b6b6d4833e503003a2f91f54ad1e8bd7cabb74726db2e44 Retain the source spelling for a width binder without allocating a second copy.
    fn identifier(&self, token: &'a Token<'a>) -> Result<&'a str> {
        let name = token.raw;
        match column::identifier(token.kind, token.operand, self.parameter(name, 0).0 == 1) {
            1 => Ok(name),
            2 => Err(format!("TYPE_ERROR: cannot shadow width parameter {name}")),
            _ => Err(format!("PARSE_ERROR: invalid identifier {name}")),
        }
    }
    // verus-boundary 6b788f8fa6fb5ea5918d9b87da22884bde01eb45be7136e06f17113f3e2831ed Supply exact spelling equality and the syntactic role to the binding rule.
    fn parameter(&self, name: &str, role: u64) -> (u64, bool) {
        let same = self.binding.is_some_and(|(key, _)| same_name(key, name));
        column::parameter(same, role, self.used_width)
    }
    // verus-boundary 7f7f096a8c6a2cd5a32d768b1dc973e106612e4a09984d753923cdb1da7b2893 Read a numeric position outside the type's lane width.
    fn number(&mut self) -> Result<u64> {
        self.numeric(1)
    }
    // verus-boundary ad0b2dc9680274abaa4e7e951acb7d2f51b521319cc7379595440a314ad8a967 Consume the selected parameter or decode the literal via the decimal step.
    fn numeric(&mut self, role: u64) -> Result<u64> {
        let (action, used) = self.parameter(self.peek(), role);
        self.used_width = used;
        if action == 2 {
            self.word()?;
            return Ok(self.binding.unwrap().1);
        }
        self.word()?.raw
            .bytes()
            .try_fold(0, crate::column::decimal_step)
            .ok_or_else(|| "TYPE_ERROR: expected U64 literal".into())
    }

    // verus-boundary d516d0e6f5b8f283930f7055503686e3d702ffbc243976c484a6777883dfc59a Absent lookahead slots carry no punctuation or keyword flags.
    fn at(&self, offset: usize) -> column::Look {
        self.tokens.get(offset).map(|t| t.look).unwrap_or_default()
    }
    // verus-boundary 455b4d51a9f72d95bea85d1d61b0bcc4668a76da005e81aaa917f204f4db2636 Pass the cached delimiter slots to the generated type grammar.
    fn type_form(&self, bind: bool) -> TypeForm {
        column::type_form(self.peek().as_bytes(), bind, self.at(1).sep, self.at(3).sep, self.at(5).sep)
    }

    // verus-boundary 263695f121e5740fa274bb8e99da983635428454b27ff4317b2d68027c3c8e5d Consume the selected form and resolve numeric arguments or the module-local alias.
    fn ty(&mut self, types: &Types) -> Result<Type> {
        let form = self.type_form(false);
        match form {
            TypeForm::Alias => {
                return types
                    .get(&self.ident()?)
                    .copied()
                    .ok_or_else(|| "TYPE_ERROR: unknown type".into());
            }
            TypeForm::Invalid => {
                return Err(format!("PARSE_ERROR: malformed {} type", self.peek()));
            }
            _ => {}
        }
        self.word()?;
        let [tag, syntax @ ..] = column::builtin(form);
        let reg = tag == 1;
        let (mut length, mut bits) = (1, 64);
        for action in syntax {
            match action {
                30 => length = self.number()?,
                31 => bits = self.numeric(2)?,
                _ => self.punctuation(action)?,
            }
        }
        let (slots, bits) = column::storage(reg, length, bits)
            .ok_or("TYPE_ERROR: expected Nat[1..4096] or Reg with 1..64 slots of 1..64 bits")?;
        Ok(Type { reg, slots, bits })
    }
    // verus-boundary cd18c1b547874353132cf54465ffc4e84b162a96a45bc744c44fb8b48ad8f0a8 Intern a typed operation or report the source token at the bounded table limit.
    fn intern(&self, nodes: &mut Nodes, node: Node, token: usize) -> Result<Atom> {
        self.checked(nodes, node, token, std::convert::identity)
    }

    // verus-boundary 2ce87764cdaee715eebb445c767650772e9fe27d69218c289f344a5745ef8a26 Apply the local width check to actual operations and preserve the already typed source of a contract identity.
    fn checked(&self, nodes: &mut Nodes, node: Node, token: usize, bound: impl FnOnce(Atom) -> Atom) -> Result<Atom> {
        let used = nodes.ordered.len();
        let key = node.lookup_key();
        let index = nodes.index.get(&key).copied().unwrap_or(used);
        if index == used && let Some(words) = nodes.words() {
            match column::word_view(node, &words.roots) {
                WordView::Source(atom) => return Ok(atom),
                WordView::Operation(k) => {
                    if let Some(&atom) = words.index.get(&k) { return Ok(bound(atom)); }
                }
                WordView::Exact => {}
            }
        }
        match omega_intern([self.node_base as u64, used as u64, index as u64]).1[0] {
            1 => Ok(bound(Atom::Temp(index))),
            2 => {
                nodes.index.insert(key, used);
                nodes.ordered.push(node);
                Ok(bound(Atom::Temp(used)))
            }
            _ => Err(format!("CAPACITY: SSA node {SSA_NODES} at token {token}")),
        }
    }

    // verus-boundary 84ff90c77f95b164c7917d2ddcb0c8a544f2419eada81a11408d2845db15f484 Match the entire lexeme at a lookahead offset against the generated vocabulary.
    fn mark(&self, offset: usize) -> u64 {
        self.tokens.get(offset).map_or(0, |t| t.operand)
    }
    // verus-boundary e2228b5afbee08cbc42887d9c2e3001d955d35f6f2e57ce28e0d01cf83a59ba6 Consume an operand terminal or a generated empty slot.
    fn punctuation(&mut self, mark: u64) -> Result<()> {
        self.consume(1, mark, self.mark(0), Some(&OPERANDS[mark as usize]))
    }
    // verus-boundary f73f1a661e913f8ef550261fe2bc446aa02ef5e2f0f36cef0a7b643f670212d2 Pass lexical class, parameter binding and exact marks to the generated symbol rule.
    fn symbol(&self) -> u64 {
        let kind = self.tokens.first().map_or(0, |t| t.kind);
        column::operand_symbol(self.mark(0), kind, self.parameter(self.peek(), 1).0 == 2, self.mark(1))
    }
    // verus-boundary 218be1273b1d77dd9e1044609f79225866d9f8e6d9e4e2fe6db023418f545873 Resolve source operands and wire the generated comparison plan to SSA inputs.
    fn primary(
        &mut self,
        vars: &Env,
        nodes: &mut Nodes,
        lane: Option<(&str, usize)>,
    ) -> Result<Value> {
        let action = column::expression_action(0, self.symbol());
        if action == 0 {
            return Err(format!(
                "PARSE_ERROR: expected operand, got {:?}",
                self.peek()
            ));
        }
        if action == 12 {
            self.word()?;
            let mut bits = 0;
            let mut lanes = Vec::new();
            let mut literal = 0;
            loop {
                if !column::check_room(lanes.len() + 1, 64) {
                    return Err("TYPE_ERROR: register literal exceeds 64 lanes".into());
                }
                let item = self.expr(vars, nodes, lane)?;
                let value = match item.lanes[0] { Atom::Const(n) => n, _ => 0 };
                let [action, sep, next, high] = column::register_item(
                    item.reg, item.bits, bits, self.mark(0), literal, value,
                );
                match action {
                    1 | 3 => {}
                    2 => return Err("TYPE_ERROR: incompatible register lane widths".into()),
                    _ => return Err("TYPE_ERROR: register lanes must be single-word scalars".into()),
                }
                bits = next as u16;
                literal = high;
                lanes.push(item.lanes[0]);
                let close = self.at(0).close_index;
                self.punctuation(sep)?;
                if close {
                    break;
                }
            }
            if !Value::literals_fit(0, bits, &[Atom::Const(literal)]) {
                return Err("TYPE_ERROR: literal exceeds register lane width".into());
            }
            return Ok(Value {
                reg: true,
                bits,
                lanes,
            });
        }
        if action == 3 {
            self.word()?;
            return Ok(self.part(vars, nodes, lane, 2)?.0);
        }
        if action == 2 {
            let mut n = self.number()?;
            let shift = column::suffix(self.mark(0), false)[0];
            if shift != 0 {
                self.punctuation(shift)?;
                let b = self.number()?;
                if !column::can_shift(n, b) {
                    return Err("TYPE_ERROR: shift overflow".into());
                }
                n <<= b;
            }
            return Ok(Value::scalar(Atom::Const(n), 0));
        }
        let token = self.position;
        let start = self.tokens;
        let head = self.word()?;
        let name = head.raw;
        if column::declaration(2, self.peek().as_bytes(), 0) == 3 {
            self.identifier(head)?;
            loop {
                let path = &start[..start.len() - self.tokens.len()];
                self.word()?;
                let component = self.word()?;
                let export = self.identifier(component)?;
                if column::declaration(2, self.peek().as_bytes(), 0) != 3 {
                    self.punctuation(1)?;
                    return self.call(export, path, vars, nodes, lane, token);
                }
            }
        }
        let form = column::named(head.operand, self.mark(0), self.mark(2), lane.is_some(), vars.folding);
        match form {
            2 => return self.byte(vars, nodes, lane, token),
            3 => return self.fold(vars, nodes),
            4 => return Err("TYPE_ERROR: nested fold or quantified range".into()),
            5 => return Err("TYPE_ERROR: nested fold".into()),
            _ => {}
        }
        if action == 4 {
            self.word()?;
            let mut scalar = |state| -> Result<(Value, u64)> {
                let (v, end) = self.part(vars, nodes, lane, state)?;
                if !column::scalar_operand(v.reg, v.bits, false) {
                    return Err("TYPE_ERROR: select requires scalar operands".into());
                }
                Ok((v, end))
            };
            let [lhs, rhs, then_part, else_part, ..] = column::choice(0);
            let (left, cmp) = scalar(lhs)?;
            let right = scalar(rhs)?.0;
            let yes = self.part(vars, nodes, lane, then_part)?.0;
            let no = self.part(vars, nodes, lane, else_part)?.0;
            let condition = left.pair(&right, 64)?;
            let result = yes.pair(&no, vars.default_bits)?;
            let [.., eq] = column::choice(cmp);
            let (reg, bits) = (yes.reg, result.bits);
            let (a, b) = result.at(0)?;
            let ty = Type { reg, bits, slots: result.count };
            let plan = column::project(vars.contract_mode, ty, nodes.body_len, nodes.ordered.len());
            if plan != 0 && let Some(lanes) = condition.projected(eq == 1, nodes, &result, plan)? {
                for &word in &lanes {
                    vars.bounded(word, bits);
                }
                return Ok(Value { reg, bits, lanes });
            }
            let (on, off, count, width) = column::select_seed(ty, a, b);
            let prior = condition.chain(eq == 1, on, off, |node| {
                if plan == 1 && !nodes.projections.is_empty() && let Some(word) = nodes.selection(node) {
                    return Ok(Some(vars.bounded(word, width)));
                }
                Ok(Some(vars.bounded(self.intern(nodes, node, token)?, width)))
            })?.unwrap();
            if count == 0 {
                return Ok(Value::scalar(prior, bits));
            }
            let mut lanes = Vec::with_capacity(count);
            for i in 0..count {
                let (a, b) = result.at(i)?;
                let node = column::result_node(prior, a, b);
                let width = column::live_width(reg, bits, count, i);
                lanes.push(vars.bounded(self.intern(nodes, node, token)?, width));
            }
            return Ok(Value { reg, bits, lanes });
        }
        if form == 1 {
            let dot = column::suffix(self.mark(0), false)[1];
            self.punctuation(dot)?;
            if !column::projection(vars.pair_result, dot != 0, self.at(0).one) {
                return Err("TYPE_ERROR: use result for a single value or result.1 for a pair".into());
            }
            if dot != 0 {
                self.word()?;
            }
        }
        let local = lane.is_some_and(|(key, _)| same_name(key, name));
        let [_, _, source, bracket] = column::suffix(self.mark(0), local);
        let current;
        let value = match source {
            1 => {
                self.punctuation(source)?;
                return self.call(name, &[], vars, nodes, lane, token);
            }
            2 => {
                current = Value::scalar(Atom::Const(lane.unwrap().1 as u64), 0);
                &current
            }
            _ => vars.names.get(name).ok_or_else(|| format!("TYPE_ERROR: unbound {name}"))?,
        };
        if bracket == 0 {
            return Ok(value.clone());
        }
        self.punctuation(bracket)?;
        let local = lane.is_some_and(|(key, _)| same_name(key, self.peek()));
        let index = vars.names.get(self.peek());
        let subscript = |pos| column::subscript(value.ty(), pos, local, index.map(Value::ty),
            vars.prior.is_some(), vars.contract_mode);
        let i = match subscript(0)[0] {
            0 => return Err("TYPE_ERROR: indexing a scalar".into()),
            2 => {
                self.word()?;
                lane.unwrap().1
            }
            3 => {
                if self.mark(0) == column::layout(0)[3]
                    && !column::projection(vars.pair_result, false, false) {
                    return Err("TYPE_ERROR: use result for a single value or result.1 for a pair".into());
                }
                self.word()?;
                self.punctuation(column::layout(0)[4])?;
                let axis = index.unwrap().lanes[0];
                let (mut out, bound) = column::index_start(axis, &value.lanes);
                vars.obligation(4, bound, Some("register index"), token)?;
                let width = column::common_width(value.bits, 0, vars.default_bits.min(64));
                if !Value::literals_fit(value.bits, width, &value.lanes) {
                    return Err("TYPE_ERROR: literal exceeds register lane width".into());
                }
                let mut done = 1;
                while let Some(node) = column::index_node(axis, &value.lanes, done, out) {
                    out = vars.bounded(self.intern(nodes, node, token)?, width);
                    done += 1;
                }
                return Ok(Value::scalar(out, width));
            }
            4 => return Err("TYPE_ERROR: register lookup requires a single-word scalar index".into()),
            5 => return Err("PROOF_GAP: register lookup needs a checked expression".into()),
            _ => usize::try_from(self.number()?).map_err(|_| "TYPE_ERROR: index overflow")?,
        };
        self.punctuation(column::layout(0)[4])?;
        let [_, valid, width] = subscript(i);
        if valid == 0 {
            return Err("TYPE_ERROR: index out of range".into());
        }
        Ok(Value::scalar(value.lanes[i], width as u16))
    }
    // verus-boundary 943a6ce1f104a518026ccba8c122bbf0c8fda3b316c055e5d50777e2426c3218 Read the decoded literal and intern its reverse-ordered selection chain.
    fn byte(
        &mut self, vars: &Env, nodes: &mut Nodes, lane: Option<(&str, usize)>, token: usize,
    ) -> Result<Value> {
        let mut index = Atom::Const(0);
        let mut text = &[][..];
        for op in column::operand_form(false) {
            match op {
                30 => {
                    let value = self.expr(vars, nodes, lane)?;
                    if !column::scalar_operand(value.reg, value.bits, true) {
                        return Err("TYPE_ERROR: byte index must be scalar".into());
                    }
                    index = value.lanes[0];
                }
                31 => {
                    text = self.word().ok().and_then(|t| t.decoded.as_deref())
                        .ok_or("PARSE_ERROR: byte needs a text literal")?;
                }
                _ => self.punctuation(op)?,
            }
        }
        let mut out = Atom::Const(0);
        let mut done = 0;
        while let Some(i) = column::operand_step(text.len(), done, true) {
            let node = column::lookup_node(index, i as u64, Atom::Const(text[i] as u64), out);
            out = self.intern(nodes, node, token)?;
            done += 1;
        }
        Ok(Value::scalar(out, 64))
    }
    // verus-boundary 57497c9edda7d62bedfa610960d8ff220a6f6438abb6e0f8066c2523a71ae6a4 Resolve earlier definitions and bind parameters and SSA temporaries at each source call.
    fn call(
        &mut self,
        name: &str,
        path: &[Token<'_>],
        vars: &Env,
        nodes: &mut Nodes,
        lane: Option<(&str, usize)>,
        token: usize,
    ) -> Result<Value> {
        let callee = vars
            .prior
            .and_then(|s| {
                let slot = s.exports.slot(name)?;
                let exact = !path.is_empty() && s.paths.get(slot - 1).is_some_and(|p| {
                    p.len() == path.len() && p.iter().zip(path).all(|(a, b)| same_name(a.raw, b.raw))
                });
                let index = column::call_slot(slot, s.first, s.limit, !path.is_empty(), exact)?;
                s.exports.values.get(index)
            })
            .ok_or_else(|| {
                format!("TYPE_ERROR: no earlier function {name} in scope at token {token}")
            })?;
        let mut args = Vec::new();
        let mut temps = Vec::new();
        let bind = |a: Atom, args: &[Atom], t: &[Atom]| {
            column::call_source(a, args, t).ok_or("TYPE_ERROR: invalid call operand")
        };
        let plan = column::call_plan(
            callee.countdown.is_some(), !callee.fallback.is_empty(),
            callee.nodes.len(), callee.requires.len(), callee.checks.len(),
        );
        let slots = |count| {
            let mut done = 0;
            std::iter::from_fn(move || {
                let i = column::operand_step(count, done, false)?;
                done = i + 1;
                Some(i)
            })
        };
        let mut phase = plan[0];
        loop {
            match phase {
                1 => {
                    args.reserve(callee.inputs);
                    let mut done = 0;
                    loop {
                        let (sep, next) = column::formal(callee.params.len(), done, true);
                        self.punctuation(sep)?;
                        if next == 0 {
                            break;
                        }
                        let actual = self.expr(vars, nodes, lane)?.typed(callee.params[next - 1])
                            .ok_or_else(|| format!("TYPE_ERROR: argument {next} of {name} at token {token}"))?;
                        args.extend(actual.lanes);
                        done = next;
                    }
                }
                2 => {
                    temps.reserve(callee.nodes.len());
                    for i in slots(callee.nodes.len()) {
                        let mapped = column::inline_node(callee.nodes[i], &args, &temps)
                            .ok_or("TYPE_ERROR: invalid call operand")?;
                        temps.push(self.intern(nodes, mapped, token)?);
                    }
                }
                3 | 4 => {
                    let merge = |&(a, b): &Bound, reason| -> Result<()> {
                        let key = (bind(a, &args, &temps)?, bind(b, &args, &temps)?);
                        vars.obligation(phase, key, reason, token)
                    };
                    if phase == 3 {
                        for i in slots(callee.requires.len()) {
                            merge(&callee.requires[i], None)?;
                        }
                    } else {
                        for (_, (bound, &reason)) in slots(callee.checks.len()).zip(&callee.checks) {
                            merge(bound, Some(reason))?;
                        }
                    }
                }
                5 => {
                    let mut lanes = Vec::with_capacity(callee.result.len());
                    for i in slots(callee.result.len()) {
                        lanes.push(bind(callee.result[i], &args, &temps)?);
                    }
                    return Ok(Value { reg: callee.output.reg, bits: callee.output.bits, lanes });
                }
                _ => return Err(format!("TYPE_ERROR: {name} is not a straight-line function")),
            }
            phase = plan[phase as usize];
        }
    }
    // verus-boundary 762ce0e70b0d6a942076365865ca16721efefac7572a0e0f2f4fd39ef76317aa Translate left-associated source expressions to a typed SSA graph.
    fn expr(
        &mut self,
        vars: &Env,
        nodes: &mut Nodes,
        lane: Option<(&str, usize)>,
    ) -> Result<Value> {
        Ok(self.part(vars, nodes, lane, 1)?.0)
    }
    // verus-boundary 103922b7d9ce459a4506fef5a816c384aee9df3155247c3059f6f55df0336f3b Execute generated expression and limb plans, intern the selected nodes and store their bounds.
    fn part(
        &mut self,
        vars: &Env,
        nodes: &mut Nodes,
        lane: Option<(&str, usize)>,
        state: u64,
    ) -> Result<(Value, u64)> {
        let mut x = self.primary(vars, nodes, lane)?;
        loop {
            let token = self.position;
            let action = column::expression_action(state, self.symbol());
            if action == 11 {
                return Ok((x, action));
            }
            if action == 0 {
                return Err(format!(
                    "PARSE_ERROR: unexpected {:?} in expression",
                    self.peek()
                ));
            }
            self.word()?;
            let Some(op) = column::arithmetic(action) else {
                return Ok((x, action));
            };
            let y = self.primary(vars, nodes, lane)?;
            let pair = x.pair(&y, vars.default_bits)?;
            let bits = pair.bits;
            let mut previous = None;
            let mut words = Vec::with_capacity(pair.count);
            for pos in 0..pair.count {
                let (a, b) = pair.at(pos)?;
                if pair.wide {
                    let plan = column::limb_plan(op, bits, pos, a, b, previous);
                    let low = self.intern(nodes, plan.low, token)?;
                    let high = self.intern(nodes, plan.high, token)?;
                    words.push(low);
                    if let Some(check) = plan.terminal {
                        let reason = match check {
                            Op::Add => "multiword overflow",
                            Op::Sub => "multiword underflow",
                        };
                        vars.checks.borrow_mut().insert((high, Atom::Const(0)), reason);
                    } else {
                        previous = Some(high);
                    }
                    if let Some(width) = plan.partial {
                        vars.bounded(low, width);
                    }
                } else {
                    let node = column::arithmetic_node(op, 0, false, a, b, Atom::Const(0));
                    words.push(self.checked(nodes, node, token, |v| vars.bounded(v, bits))?);
                }
            }
            x.bits = bits;
            x.lanes = words;
        }
    }
    // verus-boundary 7ac92124647b0dddfdfb84170ca79d989607bd1914d6c61b8ef98857017f3f87 Expand a fixed left fold with typed local bindings into ordinary checked SSA.
    fn fold(&mut self, outer: &Env, nodes: &mut Nodes) -> Result<Value> {
        let mut env = outer.clone();
        env.folding = true;
        let (mut index, mut count) = (String::new(), 0);
        let mut state = String::new();
        let mut ty = Type::default();
        let mut initial = None;
        let plan = column::operand_form(true);
        let (close, header) = plan.split_last().unwrap();
        for &op in header {
            match op {
                32 => (index, count) = self.indices(outer, false)?,
                33 => {
                    state = self.ident()?;
                    if !column::fresh_state(same_name(&state, &index), outer.names.get(&state).is_some()) {
                        return Err("TYPE_ERROR: fold binding shadows an existing name".into());
                    }
                }
                34 => {
                    ty = self.ty(outer.types)?;
                    env.default_bits = ty.bits;
                }
                35 => {
                    initial = Some(self.expr(&env, nodes, None)?.typed(ty)
                        .ok_or("TYPE_ERROR: fold initial state")?);
                }
                _ => self.punctuation(op)?,
            }
        }
        let mut value = initial.ok_or("TYPE_ERROR: fold initial state")?;
        let body = *self;
        let slot = env.names.bind(state, value.clone()).ok_or("TYPE_ERROR: duplicate fold state")?;
        let mut done = 0;
        while let Some(i) = column::operand_step(count, done, false) {
            *self = body;
            env.names.values[slot] = value;
            value = self.expr(&env, nodes, Some((&index, i)))?.typed(ty)
                .ok_or_else(|| format!("TYPE_ERROR: fold state at iteration {i}"))?;
            self.punctuation(*close)?;
            done += 1;
        }
        Ok(value)
    }
    // verus-boundary 0a6e224ef1de799c5a5d2e94a24d7fd155747d0d8cd21b62cdfb79d4fbde9bfb Look up the complete token in the generated terminal vocabulary.
    fn look(&self) -> u64 {
        self.tokens.first().map_or(0, |t| t.body)
    }
    // verus-boundary 40b485bb407b11a02377e9d687b8207c9eccbaf5c6c86ab7511507c3a54e6c1e Consume a nonempty slot using the original mismatch diagnostic.
    fn fixed(&mut self, code: u64) -> Result<()> {
        self.consume(1, code, self.look(), Some(&TERMINALS[code as usize]))
    }
    // verus-boundary 8d03ade69b97cdb67cc73e935e19cc59488001843cc83186e3ffbfc7c147cace Bind the index and read the numeric extent at the generated range action.
    fn indices(&mut self, vars: &Env, quantified: bool) -> Result<(String, usize)> {
        let index = self.ident()?;
        if vars.names.get(&index).is_some() {
            return Err(format!(
                "TYPE_ERROR: range index {index} shadows an existing name"
            ));
        }
        let mut count = 0;
        for op in column::body_frame(if quantified { 1 } else { 2 }) {
            if op == 40 {
                count = column::range_extent(self.number()?);
                if count == 0 {
                    return Err("TYPE_ERROR: range must be nonempty and finite".into());
                }
            } else {
                self.fixed(op)?;
            }
        }
        Ok((index, count))
    }
    // verus-boundary 7918784ce91d932dd407e4e02db7de90523822b818a66203a821737115eb4e08 Resolve two expressions and materialize the selected pairs or borrow chain.
    fn comparison(
        &mut self, vars: &Env, nodes: &mut Nodes, lane: Option<(&str, usize)>, mode: u64,
        equal: &mut Vec<Bound>, ordered: &mut Vec<Bound>,
    ) -> Result<()> {
        let before = nodes.ordered.len();
        let a = self.expr(vars, nodes, lane)?;
        let [token, op] = column::comparison(mode, self.look());
        if token == 0 {
            self.word()?;
        } else {
            self.fixed(token)?;
        }
        let b = self.expr(vars, nodes, lane)?;
        if op == 0 {
            return Err("PROOF_GAP: unsupported postcondition".into());
        }
        let pair = a.pair(&b, 64)?;
        match column::relation(op, pair.wide) {
            direction @ (1 | 2 | 5) => {
                for pos in 0..pair.count {
                    let (x, y) = pair.at(pos)?;
                    match direction {
                        1 => ordered.push((x, y)),
                        2 => ordered.push((y, x)),
                        _ => {
                            let eq = nodes.equation(x, y);
                            // Never absorb an earlier unmatched conjunct, another
                            // output lane, or a multiword carry into this equation.
                            let single = !a.reg && pair.bits == 64 && pair.count == 1;
                            equal.push(if single && before == nodes.body_len {
                                nodes.sum_equation(vars, eq)
                            } else {
                                eq
                            });
                        }
                    }
                }
            }
            direction @ (3 | 4) => {
                let mut previous = None;
                for pos in 0..pair.count {
                    let (x, y) = pair.at(pos)?;
                    let step = column::borrow_plan(direction == 4, pos, x, y, previous)
                        .ok_or("PROOF_GAP: computed predicate operand")?;
                    previous = Some(self.intern(nodes, step, self.position)?);
                }
                ordered.push((previous.ok_or("TYPE_ERROR: empty comparison")?, Atom::Const(0)));
            }
            _ => unreachable!(),
        }
        Ok(())
    }
    // verus-boundary d483050f2412593d9dc9c277d91df2348b94ef788ebf1ae0b1ed8794089da851 Scan a leading run once and consume only the condition groups identified by the generated rule.
    fn condition_groups(&mut self, mode: u64) -> Result<(u64, u64)> {
        let [open, _, close] = column::condition(mode, self.look());
        if open == 0 {
            return Ok((0, 0));
        }
        let count = self.tokens.iter().take_while(|t| t.body == open).count();
        let mut remaining = count as u64;
        let mut depth = remaining;
        // A closed operand may be followed by more arithmetic. A new
        // delimiter inside it (e.g. select or fold) hides its own relations.
        for t in &self.tokens[count..] {
            let [live, action] = column::group_scan(remaining, depth, t.body);
            match action {
                1 => {
                    self.consume(live as usize, open, self.look(), None)?;
                    return Ok((live, close));
                }
                2 => break,
                _ => {
                    remaining = live;
                    depth = column::nesting(depth, t.raw.as_bytes()[0])
                        .ok_or("CAPACITY: condition nesting")?;
                }
            }
        }
        Ok((0, 0))
    }

    // verus-boundary 0c48c4674e16d32a397409c0007ee41b5dfb27f9230f930c569f5d1047477bdc Replay the complete grouped conjunction per index and check each strict failure complement.
    fn conditions(
        &mut self, vars: &Env, nodes: &mut Nodes, mode: u64, guard: &[Bound],
    ) -> Result<(Vec<Bound>, Vec<Bound>)> {
        let (prefix, close) = self.condition_groups(mode)?;
        let quantifier = column::condition(mode, self.look())[1];
        self.fixed(quantifier)?;
        // Groups enclosing a binder close only after the last lane. With
        // no binder, the leading groups can close before any conjunction.
        let (index, n, outer, initial) = if quantifier == 0 {
            (String::new(), 0, 0, prefix)
        } else {
            let (index, n) = self.indices(vars, true)?;
            (index, n, prefix, self.condition_groups(mode)?.0)
        };
        let start = *self;
        let (mut equal, mut ordered) = (vec![], vec![]);
        let mut done = 0;
        loop {
            let lane = match column::expand(mode, n, done, guard.len()) {
                0 => break,
                1 => None,
                2 => {
                    *self = start;
                    Some((index.as_str(), done))
                }
                _ => return Err("PROOF_GAP: guard coverage".into()),
            };
            let mut depth = initial;
            'lane: loop {
                self.comparison(vars, nodes, lane, mode, &mut equal, &mut ordered)?;
                if mode == 4 {
                    if !column::failure_guard(guard, &ordered, done) {
                        return Err("PROOF_GAP: failure guard differs from contract".into());
                    }
                    ordered.clear();
                }
                loop {
                    let next = column::group_next(mode, depth, self.look());
                    if next == 0 {
                        break 'lane;
                    }
                    self.fixed(next)?;
                    if next == 29 {
                        depth += self.condition_groups(mode)?.0;
                        break;
                    }
                    depth -= 1;
                }
            }
            done += 1;
        }
        for _ in 0..outer {
            self.fixed(close)?;
        }
        Ok((equal, ordered))
    }
    // verus-boundary 6c431d7173b73cdbea7e51ff2f4fe77f9608ebc50fc7deb1696240a0b4cf6cd2 Store local values and evaluate the selected return before consuming its terminator.
    fn block(&mut self, mut env: Env, nodes: &mut Nodes, branch: u64) -> Result<Value> {
        loop {
            let mut name = String::new();
            let mut result = None;
            for op in column::statement(self.look(), branch) {
                match op {
                    40 => name = self.ident()?,
                    41 => {
                        let value = self.expr(&env, nodes, None)?;
                        if env.names.bind(std::mem::take(&mut name), value).is_none() {
                            return Err("TYPE_ERROR: reassignment".into());
                        }
                    }
                    42 => return Err("PROOF_GAP: loop must be the first statement of a scalar function".into()),
                    43 => result = Some(self.expr(&env, nodes, None)?),
                    _ => self.fixed(op)?,
                }
            }
            if let Some(v) = result {
                return Ok(v);
            }
        }
    }
    // verus-boundary b10b353f1b5915ee3bcf6c6b771da01af0ea4652aa09619c750bdf761bfb475a Capture loop fields and switch from the body to the saved postcondition cursor.
    fn countdown(&mut self, mut post: Self, name: &str) -> Result<Countdown> {
        let mut stream = self;
        let (mut guard, mut invariant, mut step) = (0, 0, 0);
        for op in column::countdown() {
            match op {
                40 => stream.expect(name)?,
                41 => guard = stream.number()?,
                42 => invariant = stream.number()?,
                43 => step = stream.number()?,
                44 => stream = &mut post,
                _ => stream.fixed(op)?,
            }
        }
        let [cmp, literal, bound] = column::exit_bound(post.look());
        post.fixed(cmp)?;
        post.fixed(literal)?;
        let exit = if bound == 0 { post.number()? } else { bound };
        if !column::contract_accept(true, post.tokens.len(), true) {
            return Err("PROOF_GAP: unsupported loop postcondition".into());
        }
        Ok(Countdown { guard, invariant, step, exit })
    }
    // verus-boundary a7d75c29a8ea64d71d1e7fe559bd9754b2bfcd07978fc319f1debf0ba4449079 Bind parameters and witnesses and materialize the chosen body and contract environments.
    fn function(&mut self, types: &Types, scope: Scope) -> Result<Function> {
        let mut f = Function {
            name: self.ident()?,
            ..Function::default()
        };
        let checks = RefCell::new(BTreeMap::new());
        let mut env = Env {
            names: Symbols::new(),
            prior: None,
            contract_mode: 0,
            default_bits: 64,
            types,
            folding: false,
            pair_result: false,
            checks: &checks,
        };
        let mut names = vec![];
        let [start, colon, assign, result_name, ..] = column::layout(0);
        self.punctuation(start)?;
        let pair = loop {
            let name = self.ident()?;
            self.punctuation(colon)?;
            let ty = self.ty(types)?;
            let value = Value { reg: ty.reg, bits: ty.bits, lanes: Vec::with_capacity(ty.slots) };
            let fresh = env.names.bind(name.clone(), value).is_some();
            let (action, span) = column::header(
                fresh, self.at(0).sep, self.at(1).arrow, self.at(2).open, self.at(3).flag, self.at(4).comma,
            );
            match action {
                4 => return Err("TYPE_ERROR: duplicate parameter".into()),
                0 => return Err("PARSE_ERROR: expected another parameter or a return type".into()),
                _ => {}
            }
            names.push(name);
            f.params.push(ty);
            self.consume(span, 1, 1, None).map_err(|_| "PARSE_ERROR: incomplete signature")?;
            if action != 1 {
                break action == 3;
            }
        };
        env.pair_result = pair;
        let ret = self.ty(types)?;
        f.output = ret;
        env.default_bits = ret.bits;
        let [close, witness] = column::result_header(pair, self.at(0).witness, self.at(1).witness);
        self.punctuation(close)?;
        let given = witness != 0;
        if given {
            self.word()?;
            self.punctuation(witness)?;
        }

        // Bind one input and its optional witness at the same cursor.
        // Delay narrow bounds so explicit conditions keep their order.
        let mut implicit = Vec::new();
        let mut k = 0;
        loop {
            let (sep, next_param) = column::formal(names.len(), k, given);
            self.punctuation(sep)?;
            if next_param == 0 {
                break;
            }
            if given {
                self.expect(&names[k])?;
                self.punctuation(assign)?;
            }
            let mut pos = 0;
            loop {
                let (mark, step) = column::input_step(f.params[k], f.inputs, pos, given, f.witness.len());
                self.punctuation(mark)?;
                match step {
                    column::InputStep::Invalid => return Err("TYPE_ERROR: invalid witness shape".into()),
                    column::InputStep::End(end) => {
                        f.inputs = end;
                        break;
                    }
                    column::InputStep::Word { index, next, read, narrow } => {
                        env.names.values[k].lanes.push(Atom::Param(index));
                        if read {
                            f.witness.push(self.number()?);
                        }
                        if let Some(width) = narrow {
                            implicit.push((index, width));
                        }
                        pos = next;
                    }
                }
            }
            k = next_param;
        }
        let [requires, open, ..] = column::body_frame(0);
        self.fixed(requires)?;
        let mut nodes = Nodes::default();
        f.requires = self.conditions(&env, &mut nodes, 0, &[])?.1;
        let explicit = f.requires.len();
        for (index, width) in implicit {
            let bound = (Atom::Param(index), Atom::Const(limit(width)));
            if column::needs_bound(width.into(), f.requires[..explicit].contains(&bound)) {
                f.requires.push(bound);
            }
        }
        if !nodes.ordered.iter().all(Node::input_borrow) {
            return Err("PROOF_GAP: preconditions require scalar comparisons".into());
        }
        f.predicate_len = nodes.ordered.len();
        let mut post = *self;
        let body = self
            .tokens
            .iter()
            .position(|x| column::consume(1, 1, open, x.body).0 == 1)
            .ok_or("PARSE_ERROR: missing body")?;
        post.tokens = &self.tokens[..body];
        self.consume(body + 1, 1, 1, None)?;
        let mut result = None;
        for op in column::body(self.look(), pair, f.inputs, ret.reg, f.params == [ret]) {
            match op {
                40 => {
                    f.guard = self.conditions(&env, &mut nodes, 0, &[])?.1;
                    if !nodes.ordered.iter().all(Node::input_borrow) {
                        return Err("PROOF_GAP: guard arithmetic".into());
                    }
                    f.predicate_len = nodes.ordered.len();
                }
                41 | 43 => {
                    let (calls, branch, _) = column::branch(false, op);
                    let local = Env { prior: calls.then_some(scope), ..env.clone() };
                    result = Some(self.block(local, &mut nodes, branch)?);
                }
                42 => {
                    let mut detached = Nodes::default();
                    let (calls, branch, _) = column::branch(false, op);
                    let local = Env { prior: calls.then_some(scope), ..env.clone() };
                    let fallback = self.block(local, &mut detached, branch)?;
                    if !column::fallback_path(detached.ordered.len()) {
                        return Err("PROOF_GAP: fallback arithmetic has no execution path".into());
                    }
                    f.fallback = fallback.typed(ret)
                        .filter(|v| v.lanes.iter().copied().all(column::fallback_source))
                        .ok_or("PROOF_GAP: fallback must be an input or constant")?.lanes;
                }
                44 => {
                    f.countdown = Some(self.countdown(post, &names[0])?);
                    f.result = vec![Atom::Param(0)];
                    f.nodes = nodes.ordered;
                    return Ok(f);
                }
                45 => return Err("PROOF_GAP: countdown needs one scalar input and output".into()),
                _ => self.fixed(op)?,
            }
        }
        let v = result.and_then(|v| v.typed(ret)).ok_or("TYPE_ERROR: return shape")?;
        f.result = v.lanes.clone();
        let result_slot = env
            .names
            .bind(OPERANDS[result_name as usize].clone(), v)
            .ok_or("TYPE_ERROR: duplicate result")?;
        nodes.body_len = nodes.ordered.len();
        for op in column::contract(pair) {
            match op {
                40..=43 => {
                    let (calls, mode, source) = column::branch(true, op);
                    env.prior = calls.then_some(scope);
                    env.contract_mode = mode;
                    match source {
                        0 => {
                            nodes.words = Some(std::cell::OnceCell::new());
                            let (equal, enabled) = post.conditions(&env, &mut nodes, mode, &f.guard)?;
                            nodes.words = None;
                            let same = column::success_guard(&f.guard, &enabled);
                            if !column::contract_accept(false, equal.len(), same) {
                                return Err("PROOF_GAP: success guard differs from contract".into());
                            }
                            f.post = equal;
                        }
                        1 => {
                            env.names.values[result_slot] = Value {
                                reg: ret.reg,
                                bits: ret.bits,
                                lanes: f.fallback.clone(),
                            };
                            // Wide comparisons must reuse the original predicate nodes.
                            post.conditions(&env, &mut nodes, mode, &f.guard)?;
                        }
                        _ => {
                            let mut detached = Nodes::default();
                            f.otherwise = post.conditions(&env, &mut detached, mode, &[])?.0;
                            if !column::fallback_path(detached.ordered.len()) {
                                return Err("PROOF_GAP: fallback contract requires inputs or constants".into());
                            }
                        }
                    }
                }
                44 => {
                    let unchanged = nodes.body_len == nodes.ordered.len();
                    if !column::contract_accept(true, post.tokens.len(), unchanged) {
                        return Err("PROOF_GAP: unsupported contract or unmatched expression".into());
                    }
                }
                _ => post.fixed(op)?,
            }
        }
        f.checks = checks.into_inner();
        f.nodes = nodes.ordered;
        Ok(f)
    }
}
// verus-boundary e1670b16c73f6eea4cbbda1888b33340a1466a5c04e79af02a2f6dbb7750ab41 Read the module stream, resolving aliases and function names.
pub fn parse(src: &str) -> Result<Vec<Function>> {
    let tokens = lex(src)?;
    let mut p = Parser {
        tokens: &tokens,
        position: 0,
        node_base: 0,
        binding: None,
        used_width: false,
    };
    let mut expanded = tokens.len();
    let mut types = Types::new();
    let mut funcs = Symbols::new();
    // Store only borrowed spans, one per exported instance.
    let mut paths = Vec::new();
    let mut module = &tokens[..0];
    let mut module_start = 0;
    loop {
        let declaration = p.tokens;
        let mut state = 0;
        let mut name = String::new();
        let mut ty = Type::default();
        let mut key = "";
        let mut widths = Vec::new();
        let visible = loop {
            let exports = funcs.values.len();
            state = column::declaration(state, p.peek().as_bytes(), exports);
            match column::declaration_action(state) {
                0 => p.expect(&crate::emit::expand(column::generated_decl::omega_terminal, state, &[]))?,
                1 => { p.word()?; }
                2 => { p.ident()?; }
                3 => {
                    if p.type_form(true) != TypeForm::Alias {
                        return Err(format!("TYPE_ERROR: cannot redefine built-in type {}", p.peek()));
                    }
                    name = p.ident()?;
                }
                4 => ty = p.ty(&types)?,
                5 => {
                    let binder = p.word().map_err(|_| "PARSE_ERROR: missing width name")?;
                    key = p.identifier(binder)?;
                }
                6 => {
                    let width = p.number()?;
                    match column::instance_width(width, widths.contains(&width)) {
                        1 => widths.push(width),
                        2 => return Err(format!("TYPE_ERROR: duplicate instance width {width}")),
                        _ => return Err(format!("TYPE_ERROR: instance width {width} outside 1..4096")),
                    }
                }
                7 => p.expect(key)?,
                8 => return Ok(funcs.values),
                9 => return Err("PARSE_ERROR: no functions".into()),
                _ => unreachable!("invalid declaration token"),
            }
            let (action, first, limit) = column::declaration_scope(state, module_start, exports);
            match action {
                0 => continue,
                1 => {
                    types = Types::new();
                    module = &declaration[1..declaration.len() - p.tokens.len() - 1];
                    module_start = first;
                }
                2 => {
                    types.bind(name, ty).ok_or("TYPE_ERROR: duplicate type")?;
                }
                3 => break Some((first, limit)),
                _ => unreachable!("invalid declaration action"),
            }
            break None;
        };
        let Some((first, limit)) = visible else { continue };
        let start = p;
        for index in 0.. {
            let binding = match column::instance(widths.len(), index) {
                column::Instance::Done => break,
                column::Instance::Plain => None,
                column::Instance::Width(i) => Some((key, widths[i])),
            };
            let mut instance = Parser { binding, node_base: p.node_base, ..start };
            let scope = Scope { exports: &funcs, paths: &paths, first, limit };
            let mut f = instance.function(&types, scope).map_err(|e| match binding {
                Some((key, width)) => format!("{e} ({} {key}={width})", start.peek()),
                None => e,
            })?;
            let (action, total) = column::publish(
                widths.len(), index, instance.used_width, expanded, instance.position - start.position,
            );
            match action {
                0 => return Err(format!("TYPE_ERROR: {key} must specify a lane width")),
                1 => return Err(format!("CAPACITY: expanded token {TOKENS} at {}", f.name)),
                2 => {}
                3 => f.name = crate::emit::expand(
                    column::generated_decl::omega_export_name, 0,
                    &[&f.name, &crate::emit::decimal(binding.unwrap().1 as u128)],
                ),
                _ => unreachable!("invalid export action"),
            }
            expanded = total;
            let node_count = f.nodes.len();
            let name = f.name.clone();
            funcs.bind(name.clone(), f)
                .ok_or_else(|| format!("TYPE_ERROR: duplicate function {name}"))?;
            paths.push(module);
            p.tokens = instance.tokens;
            p.position = instance.position;
            p.node_base += node_count;
        }
    }
}

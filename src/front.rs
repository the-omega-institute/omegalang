//! Typed single-assignment IR. Registers are flattened in index order at elaboration.
use crate::{
    Result,
    column::{
        self, TypeForm, common_width, omega_ascii_run, omega_intern,
        omega_kind, same_shape,
    },
};
use std::{cell::RefCell, collections::BTreeMap, sync::LazyLock};

pub const SOURCE_BYTES: usize = u16::MAX as usize;
pub const TOKENS: usize = 4096;
pub const SSA_NODES: usize = 4096;
pub const DEPTH: usize = 64;

pub use crate::column::{Atom, Node, Op};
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

// Each parsed body owns its index. Only insertion order reaches the backends.
#[derive(Default)]
struct Nodes {
    ordered: Vec<Node>,
    index: BTreeMap<crate::column::NodeKey, usize>,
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
    // verus-boundary 0a1ae252f252ec19d8aabe75680291a183b49b2c9c9f49ae391715204c4928df Check every unsized lane against the target word limit.
    fn literals_fit(&self, bits: u16) -> bool {
        let cap = limit(bits.min(64) as u8);
        self.bits != 0 || self.lanes.iter().all(|&a| crate::column::literal_fits(a, cap))
    }
    // verus-boundary 538e716f62670d20d1dd5dc3fdbbe97035735bc6f5ea7708f0d83148b13255b2 Materialize the generated binding and store the declared width.
    fn typed(mut self, ty: Type) -> Option<Self> {
        if !self.literals_fit(ty.bits) {
            return None;
        }
        match crate::column::binding(self.reg, self.lanes.len(), self.bits, ty.reg, ty.slots, ty.bits) {
            1 => {}
            2 => {
                let mut words = Vec::with_capacity(ty.slots);
                for pos in 0..ty.slots {
                    words.push(self.word(ty.slots, pos).ok()?);
                }
                self.lanes = words;
            }
            _ => return None,
        }
        self.bits = ty.bits;
        Some(self)
    }
    // verus-boundary f97ad6ee2161dfe714b2dac5260c305799823e541dc4439a07b60e65d5ac5f5f Resolve unsized literals against a typed operand.
    fn common(&self, rhs: &Self, default: u16) -> Result<u16> {
        let bits = common_width(self.bits, rhs.bits, default);
        if bits == 0 {
            return Err("TYPE_ERROR: incompatible bit widths".into());
        }
        if !self.literals_fit(bits) || !rhs.literals_fit(bits) {
            return Err("TYPE_ERROR: literal exceeds bit width".into());
        }
        Ok(bits)
    }
    // verus-boundary 86fb5d002d635d090d420dfe8caaa3404929885b05f9dc6d19c880077c3db63a Pass the scalar shape and literal tag to the generated word selector.
    fn word(&self, count: usize, pos: usize) -> Result<Atom> {
        crate::column::limb_source(self.reg, self.bits == 0, &self.lanes, count, pos)
            .ok_or_else(|| "TYPE_ERROR: different multiword shapes".into())
    }
    // verus-boundary a610bc07dbebe30be7a1b32092b60703b094268d0ced89d5f87dafac821d319b Translate two operand lists to lane pairs or a shape diagnostic.
    fn zip(&self, b: &Self) -> Result<Vec<Bound>> {
        let width = self.common(b, 64)?;
        if width > 64 {
            let count = usize::from(width.div_ceil(64));
            return (0..count)
                .map(|i| Ok((self.word(count, i)?, b.word(count, i)?)))
                .collect();
        }
        if !same_shape(self.reg, self.lanes.len(), b.reg, b.lanes.len(), false) {
            return Err("TYPE_ERROR: incompatible lane types".into());
        }
        Ok(self
            .lanes
            .iter()
            .copied()
            .zip(b.lanes.iter().copied())
            .collect())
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
// Storage remains in Rust. The generated rule selects the slot and enforces
// the visible declaration interval for calls in the current module.
#[derive(Clone)]
struct Symbols<T> {
    slots: BTreeMap<String, usize>,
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
    // verus-boundary 7a96370c6805163cc82575c5e527874f6daa29ee3ba808afd3aa9260cbb64b33 Pass the exact name lookup and visible interval to the generated decision.
    fn visible(&self, name: &str, first: usize, limit: usize) -> Option<&T> {
        let slot = self.slots.get(name).copied().unwrap_or(0);
        let index = crate::column::symbol_slot(slot, first, limit, false)?;
        self.values.get(index)
    }
    // verus-boundary f9df78a0face9bd87170f45ce006cb10191fada3dd440911cbc401ad0d0944d8 Look up an identifier within one local scope.
    fn get(&self, name: &str) -> Option<&T> {
        self.visible(name, 0, self.values.len())
    }
    // verus-boundary 2b97f3afa7f8cfe052c5512848c67a5cdac5831c3325bd08c7aebfb9ae0bc4f4 Commit only fresh names at the next checked slot and preserve the original on error.
    fn bind(&mut self, name: String, value: T) -> Option<usize> {
        let slot = self.slots.get(&name).copied().unwrap_or(0);
        let i = crate::column::symbol_slot(slot, 0, self.values.len(), true)?;
        self.slots.insert(name, i + 1);
        self.values.push(value);
        Some(i)
    }
}
#[derive(Clone, Copy)]
struct Scope<'a> {
    exports: &'a Symbols<Function>,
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
    checks: &'a RefCell<BTreeMap<Bound, &'static str>>,
}
#[derive(Default, Clone, Copy, Debug, PartialEq, Eq)]
pub struct Type {
    reg: bool,
    slots: usize,
    bits: u16,
}

use crate::limits::limit;

impl Env<'_> {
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

struct Token<'a> {
    raw: &'a str,
    decoded: Option<Vec<u8>>,
}

// verus-boundary 9d8ae888e539519f15198e4e08a206471cf6a1a565c78f5d0e4d29ec4c5436ab Drive the generated string transitions and store the decoded UTF-8 bytes.
pub(crate) fn quoted(s: &str, start: usize) -> Result<(usize, Vec<u8>)> {
    use column::generated_text::omega_hex_append;
    let invalid = || format!("PARSE_ERROR: invalid text at byte {start}");
    let mut out = Vec::new();
    let (mut state, mut high, mut unit) = (8, 0, 0);
    let tail = s.as_bytes().get(start..).ok_or_else(invalid)?;
    for (i, byte) in tail.iter().copied().chain([0]).enumerate() {
        let [next, event, value] = column::text_step(state, byte);
        state = next;
        let mut buf = [0u8; 4];
        let bytes = match event {
            1 => return Ok((start + i + 1, out)),
            2 => {
                buf[0] = value as u8;
                &buf[..1]
            }
            3 => continue,
            4 | 5 => {
                unit = omega_hex_append([unit, value]).1[0];
                if event == 4 {
                    continue;
                }
                let (action, mode, pending, scalar) = column::finish_unit(high, unit);
                state = mode;
                high = pending;
                unit = 0;
                match action {
                    1 => char::from_u32(scalar as u32).ok_or_else(invalid)?
                        .encode_utf8(&mut buf).as_bytes(),
                    2 => continue,
                    3 => return Err(format!("PARSE_ERROR: embedded zero at byte {start}")),
                    _ => return Err(invalid()),
                }
            }
            _ => return Err(invalid()),
        };
        if !column::text_room(out.len(), bytes.len()) {
            return Err(format!("CAPACITY: text exceeds 128 bytes at byte {start}"));
        }
        out.extend_from_slice(bytes);
    }
    Err(invalid())
}

// verus-boundary 0409a1211bbf72410ad4cf5b47887ebe7e3b51b8e57e0fa29492e8df4ec6a7e7 Tokenize .omega source bytes and report unsupported syntax.
fn lex(s: &str) -> Result<Vec<Token<'_>>> {
    let mut depth = 0;
    let mut tokens = Vec::new();
    let mut pos = 0;
    let mut start = 0;
    let mut mode = 0;
    loop {
        match column::cursor(s.len(), pos, mode) {
            1 => {}
            2 => return Ok(tokens),
            _ => return Err(format!("CAPACITY: source byte {SOURCE_BYTES}")),
        }
        let rest = &s[pos..];
        let ch = rest.chars().next().unwrap_or('\0');
        let byte = |i: usize| u64::from(rest.as_bytes().get(i).copied().unwrap_or(0));
        let step = column::advance([
            mode,
            byte(0),
            byte(1),
            byte(2),
            u64::from(column::unicode_space(ch as u32)),
            ch.len_utf8() as u64,
            pos as u64,
            start as u64,
            tokens.len() as u64,
        ]);
        let [next_mode, next_pos, origin, event] = step;
        start = origin as usize;
        if event == 4 {
            return Err(format!("CAPACITY: token {TOKENS} at byte {start}"));
        }
        if event == 3 {
            let (end, decoded) = quoted(s, pos)?;
            tokens.push(Token {
                raw: &s[pos..end],
                decoded: Some(decoded),
            });
            pos = end;
            continue;
        }
        if event != 1 && event != 2 {
            return Err(format!(
                "PARSE_ERROR: invalid symbol {:?} at byte {pos}",
                rest.chars().next()
            ));
        }
        let next = next_pos as usize;
        if !column::valid_span(s.len(), pos, mode, step) || !s.is_char_boundary(next) {
            return Err(format!("CAPACITY: token span at byte {start}"));
        }
        mode = next_mode;
        pos = next;
        if event == 1 {
            while let Some(block) = s.as_bytes()[pos..].first_chunk::<8>() {
                let mut input = [mode; 9];
                input[1..].copy_from_slice(&block.map(u64::from));
                let (_, [len]) = omega_ascii_run(input);
                let (end, more) = column::run_end(pos, len, s.len())
                    .filter(|&(end, _)| s.is_char_boundary(end))
                    .ok_or_else(|| format!("CAPACITY: token span at byte {start}"))?;
                pos = end;
                if !more {
                    break;
                }
            }
            continue;
        }
        let token = s.get(start..pos)
            .ok_or_else(|| format!("CAPACITY: token span at byte {start}"))?;
        depth = column::nesting(depth, token.as_bytes()[0])
            .ok_or_else(|| format!("CAPACITY: nesting {DEPTH} at byte {start}"))?;
        tokens.push(Token {
            raw: token,
            decoded: None,
        });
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
    // verus-boundary 31d755a9d785612e81425660b96bfe85a96472be964c76ec046e39bc17b5a3bf Read the next .omega token without consuming it.
    fn peek(&self) -> &str {
        self.tokens.first().map_or("", |t| t.raw)
    }
    // verus-boundary 1401771f6dd72ae3c37bcb1178cc39cd1b214a4361d19c18bf4817036ec93b30 Consume the matching .omega token.
    fn eat(&mut self, s: &str) -> bool {
        if self.peek() == s {
            self.tokens = &self.tokens[1..];
            self.position += 1;
            true
        } else {
            false
        }
    }
    // verus-boundary 39625b454e36d301d61dc4ff8e45823339762f7ae08b3613a54972193ccf857d Translate a token mismatch into a parser diagnostic.
    fn expect(&mut self, s: &str) -> Result<()> {
        if self.eat(s) {
            Ok(())
        } else {
            Err(format!("PARSE_ERROR: expected {s}, got {:?}", self.peek()))
        }
    }
    // verus-boundary 510c0b3b42d4d6dffa9fe630a5c73b73a7ed9e365a684e97104a0a74d0692277 Read one source token, rejecting premature EOF.
    fn word(&mut self) -> Result<String> {
        let w = self.peek().to_string();
        if w.is_empty() {
            return Err("PARSE_ERROR: unexpected end of file".into());
        }
        self.tokens = &self.tokens[1..];
        self.position += 1;
        Ok(w)
    }
    // verus-boundary 87d5c78a43970938de76c4d282b65c23ff808f32014432ddec78451a5730b358 Decode the source identifier spelling.
    fn ident(&mut self) -> Result<String> {
        let name = self.word()?;
        if self.parameter(&name, 0).0 == 1 {
            return Err(format!("TYPE_ERROR: cannot shadow width parameter {name}"));
        }
        if omega_kind([u64::from(name.as_bytes()[0])]).1[0] != 1 || name == "result" {
            return Err(format!("PARSE_ERROR: invalid identifier {name}"));
        }
        Ok(name)
    }
    // verus-boundary b714e4de011c979ec7d2d35c94c05b4743f4b07eb31d0a613edaecb49f71577f Supply exact spelling equality and the syntactic role to the binding rule.
    fn parameter(&self, name: &str, role: u64) -> (u64, bool) {
        let same = self.binding.is_some_and(|(key, _)| key == name);
        column::parameter(same, role, self.used_width)
    }
    // verus-boundary 7f7f096a8c6a2cd5a32d768b1dc973e106612e4a09984d753923cdb1da7b2893 Read a numeric position outside the type's lane width.
    fn number(&mut self) -> Result<u64> {
        self.numeric(1)
    }
    // verus-boundary eba1a0e15b0bb5a28f61f8bb33593dbb2cc2b1f01ca15ee2e4b0cb41b00a6cc5 Consume the selected parameter or decode the literal via the decimal step.
    fn numeric(&mut self, role: u64) -> Result<u64> {
        let (action, used) = self.parameter(self.peek(), role);
        self.used_width = used;
        if action == 2 {
            self.word()?;
            return Ok(self.binding.unwrap().1);
        }
        self.word()?
            .bytes()
            .try_fold(0, crate::column::decimal_step)
            .ok_or_else(|| "TYPE_ERROR: expected U64 literal".into())
    }

    // verus-boundary 9fbf4b7d8376bcf15e2fb9baf24f7f404c9a3b6692bc4e3c1e3774e993acf1cf Pass only single-byte punctuation in the lookahead slots to the generated grammar.
    fn type_form(&self, bind: bool) -> TypeForm {
        let mark = |i: usize| match self.tokens.get(i).map(|t| t.raw.as_bytes()) {
            Some([c]) => *c,
            _ => 0,
        };
        crate::column::type_form(self.peek().as_bytes(), bind, mark(1), mark(3), mark(5))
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
    // verus-boundary f17c3c50eb623f4a9b112c15f90e04ae2b97449445b01f1c6dcce1e0bdf2e2cf Intern a typed operation or report the source token at the bounded table limit.
    fn intern(&self, nodes: &mut Nodes, node: Node, token: usize) -> Result<Atom> {
        let used = nodes.ordered.len();
        let key = node.lookup_key();
        let index = nodes.index.get(&key).copied().unwrap_or(used);
        match omega_intern([self.node_base as u64, used as u64, index as u64]).1[0] {
            1 => Ok(Atom::Temp(index)),
            2 => {
                nodes.index.insert(key, used);
                nodes.ordered.push(node);
                Ok(Atom::Temp(used))
            }
            _ => Err(format!("CAPACITY: SSA node {SSA_NODES} at token {token}")),
        }
    }

    // verus-boundary 3a82cf42cd2a8ad493c476ae65077f7780d7cbded95e39c4bc409be6c2825268 Match the entire lexeme at a lookahead offset against the generated vocabulary.
    fn mark(&self, offset: usize) -> u64 {
        self.tokens.get(offset)
            .and_then(|t| OPERANDS.iter().position(|s| s == t.raw))
            .unwrap_or(0) as u64
    }
    // verus-boundary b91728aa3c53755a6c143689d3fb92e9ea7688a1c560858157ca2714c819a059 Consume an operand terminal or a generated empty slot.
    fn punctuation(&mut self, mark: u64) -> Result<()> {
        if mark != 0 {
            self.expect(&OPERANDS[mark as usize])?;
        }
        Ok(())
    }
    // verus-boundary 77493b5326c74d79e97861fc4b21dff150c0ce342c75bf6d6bcf4b9cab3affb6 Pass lexical class, parameter binding and exact marks to the generated symbol rule.
    fn symbol(&self) -> u64 {
        let kind = self.peek().as_bytes().first().map_or(0, |&c| omega_kind([c as u64]).1[0]);
        column::operand_symbol(self.mark(0), kind, self.parameter(self.peek(), 1).0 == 2, self.mark(1))
    }
    // verus-boundary ea928bc8f8aee3afb6a99a24fc8cb8a716c4f62380b5398a43848c235c54498f Resolve source operands and wire the generated comparison plan to SSA inputs.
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
                if column::register_item(lanes.len(), false, 0, 0, 0)[0] == 0 {
                    return Err("TYPE_ERROR: register literal exceeds 64 lanes".into());
                }
                let item = self.expr(vars, nodes, lane)?;
                let next = common_width(bits, item.bits, 0);
                let [_, action, sep] = column::register_item(
                    lanes.len(), item.reg, item.bits, next, self.mark(0),
                );
                match action {
                    1 => {
                        if let Atom::Const(n) = item.lanes[0] {
                            literal = literal.max(n);
                        }
                    }
                    2 => return Err("TYPE_ERROR: incompatible register lane widths".into()),
                    3 => bits = next,
                    _ => return Err("TYPE_ERROR: register lanes must be single-word scalars".into()),
                }
                lanes.push(item.lanes[0]);
                self.punctuation(sep)?;
                if sep == 10 {
                    break;
                }
            }
            if bits != 0 && !column::literal_fits(Atom::Const(literal), limit(bits as u8)) {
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
        let mark = self.mark(0);
        let name = self.word()?;
        let form = column::named(mark, self.mark(0), self.mark(2), lane.is_some(), vars.folding);
        match form {
            2 => return self.byte(vars, nodes, lane, token),
            3 => return self.fold(vars, nodes),
            4 => return Err("TYPE_ERROR: nested fold or quantified range".into()),
            5 => return Err("TYPE_ERROR: nested fold".into()),
            _ => {}
        }
        if action == 4 {
            self.word()?;
            let mut operand = |state| -> Result<(Value, u64)> {
                let (v, end) = self.part(vars, nodes, lane, state)?;
                if !column::scalar_operand(v.reg, v.bits, false) {
                    return Err("TYPE_ERROR: select requires scalar operands".into());
                }
                Ok((v, end))
            };
            let [lhs, rhs, then_part, else_part, ..] = column::choice(0, 0);
            let (left, cmp) = operand(lhs)?;
            let right = operand(rhs)?.0;
            let yes = operand(then_part)?.0;
            let no = operand(else_part)?.0;
            let width = left.common(&right, 64)?;
            let bits = yes.common(&no, vars.default_bits)?;
            let [.., eq, wide] = column::choice(cmp, bits);
            let mut choose = |left, right, yes, no| {
                self.intern(nodes, Node::Select { left, right, yes, no }, token)
            };
            // Keep the one-word lowering unchanged. Wide results share a
            // single predicate, so comparison cost is linear in the width.
            let (on, off) = if wide == 1 {
                (Atom::Const(1), Atom::Const(0))
            } else {
                (yes.word(1, 0)?, no.word(1, 0)?)
            };
            let mut prior = on;
            let words = usize::from(width.div_ceil(64));
            for i in 0..words {
                let (a, b) = (left.word(words, i)?, right.word(words, i)?);
                let (reverse, less) = column::order_plan(eq == 1, i == 0);
                if reverse {
                    prior = choose(b, a, prior, if less { on } else { off })?;
                    vars.bounded(prior, bits);
                }
                prior = choose(a, b, prior, off)?;
                vars.bounded(prior, bits);
            }
            if wide == 0 {
                return Ok(Value::scalar(prior, bits));
            }
            let count = usize::from(bits.div_ceil(64));
            let mut lanes = Vec::with_capacity(count);
            for i in 0..count {
                lanes.push(choose(on, prior, yes.word(count, i)?, no.word(count, i)?)?);
            }
            vars.bounded(lanes[count - 1], column::live_width(false, bits, count, count - 1));
            return Ok(Value { reg: false, bits, lanes });
        }
        if form == 1 {
            let dot = column::suffix(self.mark(0), false)[1];
            self.punctuation(dot)?;
            if !column::projection(vars.pair_result, dot != 0, self.mark(0) == 16) {
                return Err("TYPE_ERROR: use result for a single value or result.1 for a pair".into());
            }
            if dot != 0 {
                self.word()?;
            }
        }
        let local = lane.is_some_and(|(key, _)| key == name);
        let [_, _, source, bracket] = column::suffix(self.mark(0), local);
        let current;
        let value = match source {
            1 => {
                self.punctuation(source)?;
                return self.call(&name, vars, nodes, lane, token);
            }
            2 => {
                current = Value::scalar(Atom::Const(lane.unwrap().1 as u64), 0);
                &current
            }
            _ => vars.names.get(&name).ok_or_else(|| format!("TYPE_ERROR: unbound {name}"))?,
        };
        if bracket == 0 {
            return Ok(value.clone());
        }
        self.punctuation(bracket)?;
        let local = lane.is_some_and(|(key, _)| key == self.peek());
        let subscript = |pos| column::subscript(value.reg, value.bits, value.lanes.len(), pos, local);
        let i = match subscript(0)[0] {
            0 => return Err("TYPE_ERROR: indexing a scalar".into()),
            2 => {
                self.word()?;
                lane.unwrap().1
            }
            _ => usize::try_from(self.number()?).map_err(|_| "TYPE_ERROR: index overflow")?,
        };
        self.punctuation(10)?;
        let [_, valid, width] = subscript(i);
        if valid == 0 {
            return Err("TYPE_ERROR: index out of range".into());
        }
        Ok(Value::scalar(value.lanes[i], width as u16))
    }
    // verus-boundary c594e2076fc4732648ecfa16dec0b84e9b1d14ca04f04a538732212195d68997 Read the decoded literal and intern its reverse-ordered selection chain.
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
                    text = self.tokens.first().and_then(|t| t.decoded.as_deref())
                        .ok_or("PARSE_ERROR: byte needs a text literal")?;
                    self.tokens = &self.tokens[1..];
                    self.position += 1;
                }
                _ => self.punctuation(op)?,
            }
        }
        let mut out = Atom::Const(0);
        let mut done = 0;
        while let Some(i) = column::operand_step(text.len(), done, true) {
            out = self.intern(nodes, Node::Select {
                left: index, right: Atom::Const(i as u64), yes: Atom::Const(text[i].into()), no: out,
            }, token)?;
            done += 1;
        }
        Ok(Value::scalar(out, 64))
    }
    // verus-boundary 80440b335b853359d798ab2dbd96f43d57986c2bf0877e02241ae85f08ee16f2 Resolve earlier definitions and bind parameters and SSA temporaries at each source call.
    fn call(
        &mut self,
        name: &str,
        vars: &Env,
        nodes: &mut Nodes,
        lane: Option<(&str, usize)>,
        token: usize,
    ) -> Result<Value> {
        let callee = vars
            .prior
            .and_then(|s| s.exports.visible(name, s.first, s.limit))
            .ok_or_else(|| {
                format!("TYPE_ERROR: no earlier function {name} in scope at token {token}")
            })?;
        let mut args = Vec::new();
        let mut temps = Vec::new();
        let bind = |a: Atom, args: &[Atom], t: &[Atom]| {
            column::call_source(a, args, t).ok_or("TYPE_ERROR: invalid call operand")
        };
        for phase in column::call_plan(callee.countdown.is_some(), !callee.fallback.is_empty()) {
            match phase {
                1 => {
                    args.reserve(callee.inputs);
                    for i in 0..=callee.params.len() {
                        let [sep, read] = column::argument(callee.params.len(), i);
                        self.punctuation(sep)?;
                        if read == 0 {
                            break;
                        }
                        let actual = self.expr(vars, nodes, lane)?.typed(callee.params[i])
                            .ok_or_else(|| format!("TYPE_ERROR: argument {} of {name} at token {token}", i + 1))?;
                        args.extend(actual.lanes);
                    }
                }
                2 => {
                    temps.reserve(callee.nodes.len());
                    for &node in &callee.nodes {
                        let get = |a| bind(a, &args, &temps);
                        let mapped = match node {
                            Node::Binary(op, a, b) => Node::Binary(op, get(a)?, get(b)?),
                            Node::Limb {
                                op,
                                x,
                                y,
                                carry,
                                high,
                            } => Node::Limb {
                                op,
                                x: get(x)?,
                                y: get(y)?,
                                carry: get(carry)?,
                                high,
                            },
                            Node::Select {
                                left,
                                right,
                                yes,
                                no,
                            } => Node::Select {
                                left: get(left)?,
                                right: get(right)?,
                                yes: get(yes)?,
                                no: get(no)?,
                            },
                        };
                        temps.push(self.intern(nodes, mapped, token)?);
                    }
                }
                3 | 4 => {
                    let mut checks = vars.checks.borrow_mut();
                    let mut insert = |&(a, b): &Bound, reason| -> Result<()> {
                        let key = (bind(a, &args, &temps)?, bind(b, &args, &temps)?);
                        checks.entry(key).or_insert(reason);
                        if !column::check_room(checks.len(), SSA_NODES) {
                            return Err(format!("CAPACITY: local bounds at token {token}"));
                        }
                        Ok(())
                    };
                    if phase == 3 {
                        for bound in &callee.requires {
                            insert(bound, "call precondition")?;
                        }
                    } else {
                        for (bound, &reason) in &callee.checks {
                            insert(bound, reason)?;
                        }
                    }
                }
                5 => return Ok(Value {
                    reg: callee.output.reg,
                    bits: callee.output.bits,
                    lanes: callee.result.iter().map(|&a| bind(a, &args, &temps))
                        .collect::<std::result::Result<_, _>>()?,
                }),
                _ => return Err(format!("TYPE_ERROR: {name} is not a straight-line function")),
            }
        }
        unreachable!("call plan must reject or return")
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
    // verus-boundary c49ec5201f08e3429112a3916404b3230b3406e6a3dfc83748652c2cadc1d2bf Execute generated expression and limb plans, intern the selected nodes and store their bounds.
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
            let (Some(op), _) = column::arithmetic(action, 0) else {
                return Ok((x, action));
            };
            let y = self.primary(vars, nodes, lane)?;
            let bits = x.common(&y, vars.default_bits)?;
            if column::arithmetic(action, bits).1 {
                let count = usize::from(bits.div_ceil(64));
                let mut previous = None;
                let mut words = Vec::with_capacity(count);
                for pos in 0..count {
                    let plan = crate::column::limb_plan(
                        op, bits, pos, x.word(count, pos)?, y.word(count, pos)?, previous,
                    );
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
                }
                x.bits = bits;
                x.lanes = words;
                continue;
            }
            x.bits = bits;
            x.lanes = x
                .zip(&y)?
                .into_iter()
                .map(|(a, b)| {
                    self.intern(nodes, Node::Binary(op, a, b), token)
                        .map(|a| vars.bounded(a, x.bits))
                })
                .collect::<Result<Vec<_>>>()?;
        }
    }
    // verus-boundary 98a35ea5167317c537940c1f4805de0d6008e1a5eb6eedef61da81c6e079cebe Expand a fixed left fold with typed local bindings into ordinary checked SSA.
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
                    if !column::fresh_state(state == index, outer.names.get(&state).is_some()) {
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
    // verus-boundary f2028900d4c9b40303de64ae2344ec617b4c79d026f432bb802891d8c5151293 Look up the complete token in the generated terminal vocabulary.
    fn look(&self) -> u64 {
        TERMINALS.iter().position(|s| s == self.peek()).unwrap_or(0) as u64
    }
    // verus-boundary b0852393905c450d8c7bf48a205b03bc167daecb29f9d1a5bf713d1984d44d29 Consume a nonempty slot using the original mismatch diagnostic.
    fn fixed(&mut self, code: u64) -> Result<()> {
        if code != 0 {
            self.expect(&TERMINALS[code as usize])?;
        }
        Ok(())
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
    // verus-boundary ec62b3c39731c5ef79919304452b17c0e37301fb659c57c2f89c5577d6449286 Resolve two expressions and materialize the selected pairs or borrow chain.
    fn comparison(
        &mut self, vars: &Env, nodes: &mut Nodes, lane: Option<(&str, usize)>, mode: u64,
        equal: &mut Vec<Bound>, ordered: &mut Vec<Bound>,
    ) -> Result<()> {
        let a = self.expr(vars, nodes, lane)?;
        let [token, op] = column::comparison(mode, self.look());
        if token == 0 {
            self.word()?;
        } else {
            self.fixed(token)?;
        }
        let b = self.expr(vars, nodes, lane)?;
        match column::relation(op, a.bits, b.bits) {
            1 => ordered.extend(a.zip(&b)?),
            2 => ordered.extend(b.zip(&a)?),
            direction @ (3 | 4) => {
                let count = usize::from(a.common(&b, 64)?.div_ceil(64));
                let mut previous = None;
                for pos in 0..count {
                    let step = column::borrow_plan(
                        direction == 4, pos, a.word(count, pos)?, b.word(count, pos)?, previous,
                    )
                    .ok_or("PROOF_GAP: computed predicate operand")?;
                    previous = Some(self.intern(nodes, step, self.position)?);
                }
                ordered.push((previous.ok_or("TYPE_ERROR: empty comparison")?, Atom::Const(0)));
            }
            5 => equal.extend(a.zip(&b)?),
            _ => return Err("PROOF_GAP: unsupported postcondition".into()),
        }
        Ok(())
    }
    // verus-boundary fa61670dbb967df4776b56ddf0c447000a974a8dcb30b4642918c76f25632658 Replay the selected conjunction with each bound index in source order.
    fn conditions(
        &mut self, vars: &Env, nodes: &mut Nodes, mode: u64,
    ) -> Result<(Vec<Bound>, Vec<Bound>)> {
        let [open, _, _, close] = column::condition(mode, self.look());
        self.fixed(open)?;
        let quantifier = column::condition(mode, self.look())[1];
        self.fixed(quantifier)?;
        let range = if quantifier == 0 { None } else { Some(self.indices(vars, true)?) };
        let start = *self;
        let (mut equal, mut ordered) = (vec![], vec![]);
        for i in 0..range.as_ref().map_or(1, |(_, n)| *n) {
            *self = start;
            let lane = range.as_ref().map(|(v, _)| (v.as_str(), i));
            loop {
                self.comparison(vars, nodes, lane, mode, &mut equal, &mut ordered)?;
                let next = column::condition(mode, self.look())[2];
                if next == 0 {
                    break;
                }
                self.fixed(next)?;
            }
        }
        self.fixed(close)?;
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
    // verus-boundary 2255537283213efccc833d80f341c22b6b6752b3985ea49a68531e1643666ce9 Bind parameters and witnesses, execute body and contract actions and compare concrete SSA bounds.
    fn function(&mut self, types: &Types, scope: Scope) -> Result<Function> {
        let mut f = Function {
            name: self.ident()?,
            ..Function::default()
        };
        let checks = RefCell::new(BTreeMap::new());
        let mut env = Env {
            names: Symbols::new(),
            prior: None,
            default_bits: 64,
            types,
            folding: false,
            pair_result: false,
            checks: &checks,
        };
        let mut names = vec![];
        self.expect("(")?;
        let (span, pair) = loop {
            let name = self.ident()?;
            self.expect(":")?;
            let ty = self.ty(types)?;
            let first = f.inputs;
            let mut lanes = Vec::with_capacity(ty.slots);
            for pos in 0..=ty.slots {
                let (index, read) = column::position(first, ty.slots, pos);
                if read {
                    lanes.push(Atom::Param(index));
                } else {
                    f.inputs = index;
                }
            }
            let v = Value { reg: ty.reg, bits: ty.bits, lanes };
            if env.names.bind(name.clone(), v).is_none() {
                return Err("TYPE_ERROR: duplicate parameter".into());
            }
            names.push((name, first));
            f.params.push(ty);
            let sep = match self.peek().as_bytes() {
                [c] => *c,
                _ => 0,
            };
            let at = |i: usize, word: &str| self.tokens.get(i).is_some_and(|t| t.raw == word);
            let span =
                crate::column::signature(sep, at(1, "->"), at(2, "("), at(3, "bool"), at(4, ","));
            let action = column::header(span, false, false)[0];
            if action == 0 {
                return Err("PARSE_ERROR: expected another parameter or a return type".into());
            }
            self.tokens = self
                .tokens
                .get(span..)
                .ok_or("PARSE_ERROR: incomplete signature")?;
            self.position += span;
            if action != 1 {
                break (span, action == 3);
            }
        };
        env.pair_result = pair;
        let ret = self.ty(types)?;
        f.output = ret;
        env.default_bits = ret.bits;
        let witness = |i: usize| self.tokens.get(i).is_some_and(|t| t.raw == "witness");
        let [_, close, open] = column::header(span, witness(0), witness(1));
        self.punctuation(close)?;
        if open != 0 {
            self.word()?;
            self.punctuation(open)?;
            for k in 0..=names.len() {
                let [sep, read] = column::argument(names.len(), k);
                self.punctuation(sep)?;
                if read == 0 {
                    break;
                }
                let (name, first) = &names[k];
                self.expect(name)?;
                self.expect("=")?;
                let ty = f.params[k];
                for pos in 0..=ty.slots {
                    match column::delimiter(ty.reg, ty.slots, pos) {
                        Some(b'[') => self.expect("[")?,
                        Some(b',') => self.expect(",")?,
                        Some(b']') => self.expect("]")?,
                        Some(0) => {}
                        _ => return Err("TYPE_ERROR: invalid witness shape".into()),
                    }
                    let (index, read) = column::position(*first, ty.slots, pos);
                    if index != f.witness.len() {
                        return Err("TYPE_ERROR: invalid witness shape".into());
                    }
                    if read {
                        f.witness.push(self.number()?);
                    }
                }
            }
        }
        let [requires, open, ..] = column::body_frame(0);
        self.fixed(requires)?;
        let mut nodes = Nodes::default();
        f.requires = self.conditions(&env, &mut nodes, 0)?.1;
        for (ty, &(_, first)) in f.params.iter().zip(&names) {
            for pos in 0..ty.slots {
                let width = column::live_width(ty.reg, ty.bits, ty.slots, pos);
                if column::needs_bound(width, false) {
                    let (index, _) = column::position(first, ty.slots, pos);
                    let bound = (Atom::Param(index), Atom::Const(limit(width as u8)));
                    if column::needs_bound(width, f.requires.contains(&bound)) {
                        f.requires.push(bound);
                    }
                }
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
            .position(|x| x.raw == TERMINALS[open as usize])
            .ok_or("PARSE_ERROR: missing body")?;
        post.tokens = &self.tokens[..body];
        self.tokens = &self.tokens[body + 1..];
        self.position += body + 1;
        let mut result = None;
        for op in column::body(self.look(), pair, f.inputs, ret.reg, f.params == [ret]) {
            match op {
                40 => {
                    f.guard = self.conditions(&env, &mut nodes, 0)?.1;
                    if !nodes.ordered.iter().all(Node::input_borrow) {
                        return Err("PROOF_GAP: guard arithmetic".into());
                    }
                    f.predicate_len = nodes.ordered.len();
                }
                41 | 43 => {
                    let local = Env { prior: Some(scope), ..env.clone() };
                    result = Some(self.block(local, &mut nodes, u64::from(op == 41))?);
                }
                42 => {
                    let mut detached = Nodes::default();
                    let fallback = self.block(env.clone(), &mut detached, 2)?;
                    if !detached.ordered.is_empty() {
                        return Err("PROOF_GAP: fallback arithmetic has no execution path".into());
                    }
                    f.fallback = fallback.typed(ret)
                        .filter(|v| !v.lanes.iter().any(|a| matches!(a, Atom::Temp(_))))
                        .ok_or("PROOF_GAP: fallback must be an input or constant")?.lanes;
                }
                44 => {
                    f.countdown = Some(self.countdown(post, &names[0].0)?);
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
            .bind("result".into(), v)
            .ok_or("TYPE_ERROR: duplicate result")?;
        let body_nodes = nodes.ordered.len();
        for op in column::contract(pair) {
            match op {
                40 | 41 => {
                    let mode = if op == 40 {
                        env.prior = Some(scope);
                        2
                    } else {
                        3
                    };
                    let (equal, enabled) = post.conditions(&env, &mut nodes, mode)?;
                    if !column::contract_accept(false, equal.len(), enabled == f.guard) {
                        return Err("PROOF_GAP: success guard differs from contract".into());
                    }
                    f.post = equal;
                }
                42 => {
                    let (index, n) = post.indices(&env, true)?;
                    if n != f.guard.len() {
                        return Err("PROOF_GAP: guard coverage".into());
                    }
                    let fail = post;
                    for (i, &expected) in f.guard.iter().enumerate() {
                        post = fail;
                        let lane = Some((index.as_str(), i));
                        let mut actual = vec![];
                        post.comparison(&env, &mut nodes, lane, 4, &mut vec![], &mut actual)?;
                        if actual != [expected] {
                            return Err("PROOF_GAP: failure guard differs from contract".into());
                        }
                    }
                }
                43 => {
                    env.names.values[result_slot] = Value {
                        reg: ret.reg,
                        bits: ret.bits,
                        lanes: f.fallback.clone(),
                    };
                    // A success temporary has no value when the guard is false.
                    let mut detached = Nodes::default();
                    f.otherwise = post.conditions(&env, &mut detached, 1)?.0;
                    if !detached.ordered.is_empty() {
                        return Err("PROOF_GAP: fallback contract requires inputs or constants".into());
                    }
                }
                44 => {
                    let unchanged = body_nodes == nodes.ordered.len();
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
// verus-boundary 58b7275a8e41192108c017dfab3ec1d7229007cb355831d81fd35d6a17ff8489 Read the module stream, resolving aliases and function names.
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
    let mut module_start = 0;
    loop {
        let mut state = 0;
        let mut name = String::new();
        let mut ty = Type::default();
        let mut key = "";
        let mut widths = Vec::new();
        let visible = loop {
            let exports = funcs.values.len();
            state = column::declaration(state, p.peek().as_bytes(), exports);
            match state {
                1 | 3 | 5 | 10 | 17 => { p.word()?; }
                2 => { p.ident()?; }
                6 => {
                    if p.type_form(true) != TypeForm::Alias {
                        return Err(format!("TYPE_ERROR: cannot redefine built-in type {}", p.peek()));
                    }
                    name = p.ident()?;
                }
                8 => ty = p.ty(&types)?,
                13 => {
                    key = p.tokens.first().ok_or("PARSE_ERROR: missing width name")?.raw;
                    p.ident()?;
                }
                16 => {
                    let width = p.number()?;
                    match column::instance_width(width, widths.contains(&width)) {
                        1 => widths.push(width),
                        2 => return Err(format!("TYPE_ERROR: duplicate instance width {width}")),
                        _ => return Err(format!("TYPE_ERROR: instance width {width} outside 1..4096")),
                    }
                }
                23 => p.expect(key)?,
                28 => return Ok(funcs.values),
                29 => return Err("PARSE_ERROR: no functions".into()),
                _ => p.expect(&crate::emit::expand(column::generated_decl::omega_terminal, state, &[]))?,
            }
            let (action, first, limit) = column::declaration_scope(state, module_start, exports);
            match action {
                0 => continue,
                1 => {
                    types = Types::new();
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
            let scope = Scope { exports: &funcs, first, limit };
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
                    &[&f.name, &binding.unwrap().1.to_string()],
                ),
                _ => unreachable!("invalid export action"),
            }
            expanded = total;
            let node_count = f.nodes.len();
            let name = f.name.clone();
            funcs.bind(name.clone(), f)
                .ok_or_else(|| format!("TYPE_ERROR: duplicate function {name}"))?;
            p.tokens = instance.tokens;
            p.position = instance.position;
            p.node_base += node_count;
        }
    }
}

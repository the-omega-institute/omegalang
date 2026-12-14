//! Typed single-assignment IR. Registers are flattened in index order at elaboration.
use crate::{
    Result,
    column::{omega_advance, omega_ascii_run, omega_intern, omega_kind, omega_lanes, omega_parse},
};
use std::{cell::RefCell, collections::BTreeMap};

pub const SOURCE_BYTES: usize = u16::MAX as usize;
pub const TOKENS: usize = 4096;
pub const SSA_NODES: usize = 4096;
pub const DEPTH: usize = 64;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Atom {
    Param(usize),
    Const(u64),
    Temp(usize),
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Op {
    Add,
    Sub,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Node {
    Binary(Op, Atom, Atom),
    // low word and outgoing carry/borrow of the same exact operation
    Limb {
        op: Op,
        x: Atom,
        y: Atom,
        carry: Atom,
        high: bool,
    },
    Select {
        left: Atom,
        right: Atom,
        yes: Atom,
        no: Atom,
    },
}
pub type Bound = (Atom, Atom);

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
    // verus-boundary 391f43cb7ea24fbda75335950ebf539109c0a1ddb1c41ec7bc76c06fad3e38ed Decode the scalar flag and lane count for signature matching.
    fn fits(&self, ty: Type) -> bool {
        self.reg == ty.reg
            && self.lanes.len() == ty.slots
            && (self.bits == ty.bits
                || self.bits == 0
                    && self
                        .lanes
                        .iter()
                        .all(|&a| matches!(a,Atom::Const(n) if n<=limit(ty.bits.min(64) as u8))))
    }
    // verus-boundary fb6a2456b1fba49729cdeb4438ecdd51aecd223ee425f84bf6ee34ae2da73987 Resolve unsized literals against a typed operand.
    fn common(&self, rhs: &Self, default: u16) -> Result<u16> {
        let bits = match (self.bits, rhs.bits) {
            (0, 0) => default,
            (0, b) | (b, 0) => b,
            (a, b) if a == b => a,
            _ => return Err("TYPE_ERROR: incompatible bit widths".into()),
        };
        for v in [self, rhs] {
            if v.bits == 0
                && v.lanes
                    .iter()
                    .any(|&a| matches!(a,Atom::Const(n) if n>limit(bits.min(64) as u8)))
            {
                return Err("TYPE_ERROR: literal exceeds bit width".into());
            }
        }
        Ok(bits)
    }
    // verus-boundary 780f887568d6af97c968f75cd2be40c4f34d375a1fefec071afc7e0fd154784a Translate two operand lists to lane pairs or a shape diagnostic.
    fn zip(&self, b: &Self) -> Result<Vec<Bound>> {
        if self.bits != 0 && b.bits != 0 && self.bits != b.bits {
            return Err("TYPE_ERROR: incompatible bit widths".into());
        }
        if self.bits > 64 || b.bits > 64 {
            if self.reg || b.reg || self.lanes.len() != b.lanes.len() {
                return Err("TYPE_ERROR: different multiword shapes".into());
            }
            return Ok(self
                .lanes
                .iter()
                .copied()
                .zip(b.lanes.iter().copied())
                .collect());
        }
        let width = |v: &Self| if v.reg { v.lanes.len() as u64 } else { 0 };
        let (_, [count]) = omega_lanes([width(self), width(b), 0]);
        if count == 0 {
            return Err("TYPE_ERROR: incompatible lane types".into());
        }
        Ok(self
            .lanes
            .iter()
            .copied()
            .zip(b.lanes.iter().copied())
            .take(count as usize)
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
#[derive(Clone)]
struct Env<'a> {
    names: BTreeMap<String, Value>,
    prior: &'a [Function],
    default_bits: u16,
    types: &'a Types,
    folding: bool,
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
    // verus-boundary b1a523683b4d59f39fcc04af478612a4b6be591f89e47b59b0022213d6c5f9f9 Record a horizon check even for an unused temporary.
    fn bounded(&self, a: Atom, bits: u16) -> Atom {
        if bits < 64 {
            self.checks
                .borrow_mut()
                .insert((a, Atom::Const(limit(bits.min(64) as u8))), "bit width");
        }
        a
    }
}
type Types = BTreeMap<String, Type>;

struct Token<'a> {
    raw: &'a str,
    decoded: Option<Vec<u8>>,
}

// verus-boundary 9f51e64272495bca7fd322eca89ffbf877bb2778188f01fba4016cc14685aac7 Drive the generated string transitions and store the decoded UTF-8 bytes.
pub(crate) fn quoted(s: &str, start: usize) -> Result<(usize, Vec<u8>)> {
    use crate::column::generated_text::{
        omega_hex_append, omega_join, omega_text_step, omega_unit,
    };
    let invalid = || format!("PARSE_ERROR: invalid text at byte {start}");
    let mut out = Vec::new();
    let (mut state, mut high, mut unit) = (0, 0, 0);
    let tail = s
        .as_bytes()
        .get(start..)
        .and_then(|b| b.strip_prefix(b"\""))
        .ok_or_else(invalid)?;
    for (i, &byte) in tail.iter().enumerate() {
        let (_, [next, event, value]) = omega_text_step([state, u64::from(byte)]);
        state = next;
        match event {
            1 => return Ok((start + i + 2, out)),
            2 => out.push(value as u8),
            3 => continue,
            4 | 5 => {
                unit = omega_hex_append([unit, value]).1[0];
                if event == 4 {
                    continue;
                }
                let scalar = match omega_unit([u64::from(high != 0), unit]).1[0] {
                    1 => unit,
                    2 => {
                        high = unit;
                        unit = 0;
                        state = 6;
                        continue;
                    }
                    3 => omega_join([high, unit]).1[0],
                    _ => return Err(invalid()),
                };
                high = 0;
                unit = 0;
                if scalar == 0 {
                    return Err(format!("PARSE_ERROR: embedded zero at byte {start}"));
                }
                let ch = char::from_u32(scalar as u32).ok_or_else(invalid)?;
                out.extend_from_slice(ch.encode_utf8(&mut [0; 4]).as_bytes());
            }
            _ => return Err(invalid()),
        }
        if out.len() > 128 {
            return Err(format!("CAPACITY: text exceeds 128 bytes at byte {start}"));
        }
    }
    Err(invalid())
}

// verus-boundary 62e6bf09d71d0b8a2c9099207a6f99e6c70b66552297985ffae0c62a857365d9 Tokenize .omega source bytes and report unsupported syntax.
fn lex(s: &str) -> Result<Vec<Token<'_>>> {
    if s.len() > SOURCE_BYTES {
        return Err(format!("CAPACITY: source byte {SOURCE_BYTES}"));
    }
    let mut depth = 0usize;
    let mut tokens = Vec::new();
    let mut pos = 0;
    let mut start = 0;
    let mut mode = 0;
    while pos < s.len() || mode == 1 {
        let rest = &s[pos..];
        let ch = rest.chars().next().unwrap_or('\0');
        let byte = |i: usize| u64::from(rest.as_bytes().get(i).copied().unwrap_or(0));
        let unicode_space = !ch.is_ascii() && ch.is_whitespace();
        let (_, [next_mode, next_pos, origin, event]) = omega_advance([
            mode,
            byte(0),
            byte(1),
            byte(2),
            u64::from(unicode_space),
            ch.len_utf8() as u64,
            pos as u64,
            start as u64,
            tokens.len() as u64,
        ]);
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
        if !s.is_char_boundary(next)
            || next < start
            || next < pos
            || (next == pos && !(mode == 1 && event == 2 && next_mode == 0))
        {
            return Err(format!("CAPACITY: token span at byte {start}"));
        }
        mode = next_mode;
        pos = next;
        if event == 1 {
            while let Some(block) = s.as_bytes()[pos..].first_chunk::<8>() {
                let mut input = [mode; 9];
                input[1..].copy_from_slice(&block.map(u64::from));
                let (_, [len]) = omega_ascii_run(input);
                if len > 8 || !s.is_char_boundary(pos + len as usize) {
                    return Err(format!("CAPACITY: token span at byte {start}"));
                }
                pos += len as usize;
                if len < 8 {
                    break;
                }
            }
            continue;
        }
        let span = pos - start;
        let (fits, [remaining]) =
            crate::column::omega_take([(s.len() - start) as u64, span as u64]);
        if !fits || remaining as usize != s.len() - pos {
            return Err(format!("CAPACITY: token span at byte {start}"));
        }
        let token = &s[start..pos];
        match token {
            "(" | "[" => {
                if depth == DEPTH {
                    return Err(format!("CAPACITY: nesting {DEPTH} at byte {start}"));
                }
                depth += 1;
            }
            ")" | "]" => depth = depth.saturating_sub(1),
            _ => {}
        }
        tokens.push(Token {
            raw: token,
            decoded: None,
        });
    }
    Ok(tokens)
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
    // verus-boundary 91e857bfc2eb96457bc0574c7ec636ed1ce81166651716d6cf3595dbc3e64093 Decode the source identifier spelling.
    fn ident(&mut self) -> Result<String> {
        let name = self.word()?;
        if self.binding.is_some_and(|(key, _)| key == name) {
            return Err(format!("TYPE_ERROR: cannot shadow width parameter {name}"));
        }
        if omega_kind([u64::from(name.as_bytes()[0])]).1[0] != 1 || name == "result" {
            return Err(format!("PARSE_ERROR: invalid identifier {name}"));
        }
        Ok(name)
    }
    // verus-boundary b2b9c211956ce314224d331c3cba8b51f2613c032642324ea2f5bdcc7f5b543c Pass source bytes to the verified decimal step and report rejection.
    fn number(&mut self) -> Result<u64> {
        if let Some((key, bits)) = self.binding
            && self.eat(key)
        {
            return Ok(bits);
        }
        self.word()?
            .bytes()
            .try_fold(0, crate::column::decimal_step)
            .ok_or_else(|| "TYPE_ERROR: expected U64 literal".into())
    }
    // verus-boundary 35e91f931adf935ec9002d401178c1754dbd15947e4842af0d2f409840f57d62 Parse explicit finite instantiations and match the declaration's width binder.
    fn instances(&mut self) -> Result<Vec<Option<(&'a str, u64)>>> {
        if !self.eat("@") {
            self.expect("fn")?;
            return Ok(vec![None]);
        }
        self.expect("instantiate")?;
        self.expect("(")?;
        let key = self
            .tokens
            .first()
            .ok_or("PARSE_ERROR: missing width name")?
            .raw;
        self.ident()?;
        self.expect("=")?;
        self.expect("[")?;
        let mut widths = Vec::new();
        loop {
            let width = self.number()?;
            if !(1..=4096).contains(&width) {
                return Err(format!(
                    "TYPE_ERROR: instance width {width} outside 1..4096"
                ));
            }
            if widths.contains(&Some((key, width))) {
                return Err(format!("TYPE_ERROR: duplicate instance width {width}"));
            }
            widths.push(Some((key, width)));
            if !self.eat(",") {
                break;
            }
        }
        for t in ["]", ")", "fn", "<", "const", key, ":", "usize", ">"] {
            self.expect(t)?;
        }
        Ok(widths)
    }

    // verus-boundary 8909195caab93020bfce29a614dfe35c3a4ffc040813b6c43659183610eb7e71 Decode U64, registers and type aliases in the external grammar.
    fn ty(&mut self, types: &Types) -> Result<Type> {
        if self.eat("U64") {
            return Ok(Type {
                reg: false,
                slots: 1,
                bits: 64,
            });
        }
        let reg = self.eat("Reg");
        if reg || self.eat("Nat") {
            self.expect("[")?;
            let slots = if reg { self.number()? } else { 1 };
            let bits = if !reg || self.eat(",") {
                if self.binding.is_some_and(|(key, _)| self.peek() == key) {
                    self.used_width = true;
                }
                self.number()?
            } else {
                64
            };
            self.expect("]")?;
            let slots = if reg { slots } else { bits.div_ceil(64) };
            let top = if reg || bits == 0 {
                bits
            } else {
                (bits - 1) % 64 + 1
            };
            let (_, [width]) = crate::column::omega_extent([slots, top]);
            if width == 0 {
                return Err(
                    "TYPE_ERROR: expected Nat[1..4096] or Reg with 1..64 slots of 1..64 bits"
                        .into(),
                );
            }
            return Ok(Type {
                reg,
                slots: slots as usize,
                bits: bits as u16,
            });
        }
        types
            .get(&self.ident()?)
            .copied()
            .ok_or_else(|| "TYPE_ERROR: unknown type".into())
    }
    // verus-boundary 086b3f5c51ab22b82047e0d18868f7bae56e3539725713474ada53357584a3cb Intern a typed operation or report the source token at the bounded table limit.
    fn intern(&self, nodes: &mut Vec<Node>, node: Node, token: usize) -> Result<Atom> {
        let used = nodes.len();
        let index = nodes.iter().position(|n| *n == node).unwrap_or(used);
        match omega_intern([self.node_base as u64, used as u64, index as u64]).1[0] {
            1 => Ok(Atom::Temp(index)),
            2 => {
                nodes.push(node);
                Ok(Atom::Temp(used))
            }
            _ => Err(format!("CAPACITY: SSA node {SSA_NODES} at token {token}")),
        }
    }

    // verus-boundary 53fbda6f1c7d628972f3ddc5017a74b3293bbcf88544fd0d59f53d9ba3008562 Map token spelling to the terminal alphabet of bootstrap/expr.omega.
    fn symbol(&self) -> u64 {
        if self.binding.is_some_and(|(key, _)| self.peek() == key) {
            return 2;
        }
        match self.peek() {
            "(" => 3,
            "select" if self.tokens.get(1).is_some_and(|t| t.raw == "(") => 4,
            "+" => 5,
            "-" => 6,
            ")" => 7,
            "<=" => 8,
            "==" => 9,
            "," => 10,
            "[" => 11,
            other => match other
                .as_bytes()
                .first()
                .map(|&c| omega_kind([u64::from(c)]).1[0])
            {
                Some(1) => 1,
                Some(2) => 2,
                _ => 0,
            },
        }
    }
    // verus-boundary e88ff7b360b0b7c9f0fc15d5e70f63c324ea6ea5d779992a85e805f8ed4c737d Resolve source operands, projections and indexes into SSA inputs.
    fn primary(
        &mut self,
        vars: &Env,
        nodes: &mut Vec<Node>,
        lane: Option<(&str, usize)>,
    ) -> Result<Value> {
        let action = omega_parse([0, self.symbol()]).1[0];
        if action == 0 {
            return Err(format!(
                "PARSE_ERROR: expected operand, got {:?}",
                self.peek()
            ));
        }
        if action == 12 {
            self.expect("[")?;
            let mut bits = 0;
            let mut lanes = Vec::new();
            let mut literal = 0;
            loop {
                if lanes.len() == 64 {
                    return Err("TYPE_ERROR: register literal exceeds 64 lanes".into());
                }
                let item = self.expr(vars, nodes, lane)?;
                if item.reg || item.bits > 64 {
                    return Err("TYPE_ERROR: register lanes must be single-word scalars".into());
                }
                let atom = item.lanes[0];
                if item.bits == 0 {
                    if let Atom::Const(n) = atom {
                        literal = literal.max(n);
                    }
                } else if bits == 0 {
                    bits = item.bits;
                } else if bits != item.bits {
                    return Err("TYPE_ERROR: incompatible register lane widths".into());
                }
                lanes.push(atom);
                if self.eat("]") {
                    break;
                }
                self.expect(",")?;
            }
            if bits != 0 && literal > limit(bits as u8) {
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
            if self.eat("<<") {
                let b = self.number()?;
                if b >= 64 || n > (u64::MAX >> b) {
                    return Err("TYPE_ERROR: shift overflow".into());
                }
                n <<= b;
            }
            return Ok(Value::scalar(Atom::Const(n), 0));
        }
        let token = self.position;
        let name = self.word()?;
        if name == "fold" && self.peek() == "(" && self.tokens.get(2).is_some_and(|t| t.raw == "in")
        {
            if lane.is_some() {
                return Err("TYPE_ERROR: nested fold or quantified range".into());
            }
            self.expect("(")?;
            return self.fold(vars, nodes);
        }
        if name == "byte" && self.eat("(") {
            let index = self.expr(vars, nodes, lane)?;
            if index.reg || index.bits > 64 {
                return Err("TYPE_ERROR: byte index must be scalar".into());
            }
            self.expect(",")?;
            let text = self
                .tokens
                .first()
                .and_then(|t| t.decoded.as_deref())
                .ok_or("PARSE_ERROR: byte needs a text literal")?;
            self.tokens = &self.tokens[1..];
            self.position += 1;
            self.expect(")")?;
            let mut out = Atom::Const(0);
            for (i, b) in text.iter().copied().enumerate().rev() {
                out = self.intern(
                    nodes,
                    Node::Select {
                        left: index.lanes[0],
                        right: Atom::Const(i as u64),
                        yes: Atom::Const(b.into()),
                        no: out,
                    },
                    token,
                )?;
            }
            return Ok(Value::scalar(out, 64));
        }
        if action == 4 {
            self.word()?;
            let mut operand = |state| -> Result<(Value, u64)> {
                let (v, end) = self.part(vars, nodes, lane, state)?;
                let width = if v.reg { v.lanes.len() as u64 } else { 0 };
                if v.bits > 64 || omega_lanes([width, width, 1]).1[0] == 0 {
                    return Err("TYPE_ERROR: select requires scalar operands".into());
                }
                Ok((v, end))
            };
            let (left, cmp) = operand(3)?;
            let equal = cmp == 9;
            let right = operand(4)?.0;
            let yes = operand(5)?.0;
            let no = operand(6)?.0;
            left.common(&right, 64)?;
            let bits = yes.common(&no, vars.default_bits)?;
            if bits > 64 {
                return Err("TYPE_ERROR: select only supports one word".into());
            }
            let (left, right, yes, no) = (left.lanes[0], right.lanes[0], yes.lanes[0], no.lanes[0]);
            // Equality is the conjunction of both unsigned comparisons.
            let yes = if equal {
                self.intern(
                    nodes,
                    Node::Select {
                        left: right,
                        right: left,
                        yes,
                        no,
                    },
                    token,
                )?
            } else {
                yes
            };
            let yes = if equal { vars.bounded(yes, bits) } else { yes };
            return self
                .intern(
                    nodes,
                    Node::Select {
                        left,
                        right,
                        yes,
                        no,
                    },
                    token,
                )
                .map(|a| Value::scalar(vars.bounded(a, bits), bits));
        }
        if name == "result" && self.eat(".") {
            self.expect("1")?
        }
        if self.eat("(") {
            return self.call(&name, vars, nodes, lane, token);
        }
        let value = vars
            .names
            .get(&name)
            .ok_or_else(|| format!("TYPE_ERROR: unbound {name}"))?;
        if self.eat("[") {
            if !value.reg && value.bits <= 64 {
                return Err("TYPE_ERROR: indexing a scalar".into());
            }
            let i = match lane {
                Some((v, i)) if self.eat(v) => i,
                _ => usize::try_from(self.number()?).map_err(|_| "TYPE_ERROR: index overflow")?,
            };
            self.expect("]")?;
            return value
                .lanes
                .get(i)
                .copied()
                .map(|a| Value::scalar(a, value.bits.min(64)))
                .ok_or_else(|| "TYPE_ERROR: index out of range".into());
        }
        Ok(value.clone())
    }
    // verus-boundary f98508e021ed2663a9782dd92badbf7eb57de88ea4800c15cb9a0ab23dbe9179 Resolve earlier definitions and bind parameters and SSA temporaries at each source call.
    fn call(
        &mut self,
        name: &str,
        vars: &Env,
        nodes: &mut Vec<Node>,
        lane: Option<(&str, usize)>,
        token: usize,
    ) -> Result<Value> {
        let callee = vars.prior.iter().find(|f| f.name == name).ok_or_else(|| {
            format!("TYPE_ERROR: no earlier function {name} in scope at token {token}")
        })?;
        if callee.countdown.is_some() || !callee.fallback.is_empty() {
            return Err(format!(
                "TYPE_ERROR: {name} is not a straight-line function"
            ));
        }
        let mut args = Vec::with_capacity(callee.inputs);
        for (i, &shape) in callee.params.iter().enumerate() {
            if i != 0 {
                self.expect(",")?;
            }
            let actual = self.expr(vars, nodes, lane)?;
            if !actual.fits(shape) {
                return Err(format!(
                    "TYPE_ERROR: argument {} of {name} at token {token}",
                    i + 1
                ));
            }
            args.extend(actual.lanes);
        }
        self.expect(")")?;
        let mut temps = Vec::with_capacity(callee.nodes.len());
        let bind = |a: Atom, t: &[Atom]| match a {
            Atom::Param(i) => args[i],
            Atom::Temp(i) => t[i],
            Atom::Const(_) => a,
        };
        // Eager arguments and unused computations still have safety obligations.
        for &node in &callee.nodes {
            let get = |a| bind(a, &temps);
            let mapped = match node {
                Node::Binary(op, a, b) => Node::Binary(op, get(a), get(b)),
                Node::Limb {
                    op,
                    x,
                    y,
                    carry,
                    high,
                } => Node::Limb {
                    op,
                    x: get(x),
                    y: get(y),
                    carry: get(carry),
                    high,
                },
                Node::Select {
                    left,
                    right,
                    yes,
                    no,
                } => Node::Select {
                    left: get(left),
                    right: get(right),
                    yes: get(yes),
                    no: get(no),
                },
            };
            temps.push(self.intern(nodes, mapped, token)?);
        }
        let mut checks = vars.checks.borrow_mut();
        for (&(a, b), reason) in callee
            .requires
            .iter()
            .map(|b| (b, "call precondition"))
            .chain(callee.checks.iter().map(|(b, &reason)| (b, reason)))
        {
            checks
                .entry((bind(a, &temps), bind(b, &temps)))
                .or_insert(reason);
            if checks.len() > SSA_NODES {
                return Err(format!("CAPACITY: local bounds at token {token}"));
            }
        }
        Ok(Value {
            reg: callee.output.reg,
            bits: callee.output.bits,
            lanes: callee.result.iter().map(|&a| bind(a, &temps)).collect(),
        })
    }
    // verus-boundary 906239b704e41e49dce920baa2b2db590dba13605ea4c69b4cbb19b9cf1d3ee3 Translate left-associated source expressions to a typed SSA graph.
    fn expr(
        &mut self,
        vars: &Env,
        nodes: &mut Vec<Node>,
        lane: Option<(&str, usize)>,
    ) -> Result<Value> {
        Ok(self.part(vars, nodes, lane, 1)?.0)
    }
    // verus-boundary 5fa2c0199bf7b09bf8eaacfc9928681f835abe3f9e63a3709b5f100d0e88d483 Execute the generated expression actions and apply reductions to SSA operands.
    fn part(
        &mut self,
        vars: &Env,
        nodes: &mut Vec<Node>,
        lane: Option<(&str, usize)>,
        state: u64,
    ) -> Result<(Value, u64)> {
        let mut x = self.primary(vars, nodes, lane)?;
        loop {
            let token = self.position;
            let action = omega_parse([state, self.symbol()]).1[0];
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
            let op = match action {
                5 => Op::Add,
                6 => Op::Sub,
                _ => return Ok((x, action)),
            };
            let mut y = self.primary(vars, nodes, lane)?;
            let bits = x.common(&y, vars.default_bits)?;
            if bits > 64 {
                let count = usize::from(bits.div_ceil(64));
                // Unsized literals occupy the low word, with zero extension.
                for operand in [&mut x, &mut y] {
                    if operand.bits == 0 {
                        operand.lanes.resize(count, Atom::Const(0));
                        operand.bits = bits;
                    }
                }
                let mut carry = Atom::Const(0);
                let mut words = Vec::with_capacity(count);
                for (a, b) in x.zip(&y)? {
                    let limb = |high| Node::Limb {
                        op,
                        x: a,
                        y: b,
                        carry,
                        high,
                    };
                    words.push(self.intern(nodes, limb(false), token)?);
                    carry = self.intern(nodes, limb(true), token)?;
                }
                vars.checks.borrow_mut().insert(
                    (carry, Atom::Const(0)),
                    if op == Op::Add {
                        "multiword overflow"
                    } else {
                        "multiword underflow"
                    },
                );
                if bits % 64 != 0 {
                    vars.bounded(words[count - 1], bits % 64);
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
    // verus-boundary 51288f255258ff9857341104e42a4e19fb9aef6fc9f17b7a3078f97fe4ffb31d Expand a fixed left fold with typed local bindings into ordinary checked SSA.
    fn fold(&mut self, outer: &Env, nodes: &mut Vec<Node>) -> Result<Value> {
        if outer.folding {
            return Err("TYPE_ERROR: nested fold".into());
        }
        let (index, count) = self.indices()?;
        self.expect(",")?;
        let state = self.ident()?;
        if state == index || outer.names.contains_key(&state) || outer.names.contains_key(&index) {
            return Err("TYPE_ERROR: fold binding shadows an existing name".into());
        }
        self.expect(":")?;
        let ty = self.ty(outer.types)?;
        self.expect("=")?;
        let mut env = outer.clone();
        env.folding = true;
        env.default_bits = ty.bits;
        let mut value = self.expr(&env, nodes, None)?;
        if !value.fits(ty) {
            return Err("TYPE_ERROR: fold initial state".into());
        }
        self.expect("=>")?;
        let body = *self;
        for i in 0..count {
            *self = body;
            value.bits = ty.bits;
            env.names.insert(state.clone(), value);
            env.names
                .insert(index.clone(), Value::scalar(Atom::Const(i as u64), 0));
            value = self.expr(&env, nodes, Some((&index, i)))?;
            if !value.fits(ty) {
                return Err(format!("TYPE_ERROR: fold state at iteration {i}"));
            }
            self.expect(")")?;
        }
        value.bits = ty.bits;
        Ok(value)
    }
    // verus-boundary dbc0158ec4ba967b0e29e8605ed1267bb91f554de129e8ce51214eeeeecdeb46 Decode finite source ranges for lane expansion.
    fn range(&mut self) -> Result<Option<(String, usize)>> {
        if !self.eat("forall") {
            return Ok(None);
        }
        let indices = self.indices()?;
        self.expect("=>")?;
        Ok(Some(indices))
    }
    // verus-boundary 53a12486e09984a94d504572d0e680a019220aea6bf905ab8682532f7943291b Decode finite index bounds shared by quantified contracts and fixed folds.
    fn indices(&mut self) -> Result<(String, usize)> {
        let index = self.ident()?;
        self.expect("in")?;
        self.expect("0")?;
        self.expect("..")?;
        let n = self.number()?;
        if !(1..=64).contains(&n) {
            return Err("TYPE_ERROR: range must be nonempty and finite".into());
        }
        Ok((index, n as usize))
    }
    // verus-boundary eeee20a36be1d6922893fc9aa6889d2ce2d9cb173a0ad1d04d4e6e0bc991bc20 Translate comparisons to lane-indexed pairs.
    fn conditions(&mut self, vars: &Env, nodes: &mut Vec<Node>, eq: bool) -> Result<Vec<Bound>> {
        let range = self.range()?;
        let start = *self;
        let mut out = vec![];
        for i in 0..range.as_ref().map_or(1, |(_, n)| *n) {
            *self = start;
            let lane = range.as_ref().map(|(v, _)| (v.as_str(), i));
            loop {
                let a = self.expr(vars, nodes, lane)?;
                let rev = if eq {
                    self.expect("==")?;
                    false
                } else if self.eat(">=") {
                    true
                } else {
                    self.expect("<=")?;
                    false
                };
                let b = self.expr(vars, nodes, lane)?;
                if !eq && (a.bits > 64 || b.bits > 64) {
                    return Err(
                        "PROOF_GAP: use indexed word bounds for multiword comparisons".into(),
                    );
                }
                out.extend(if rev { b.zip(&a)? } else { a.zip(&b)? });
                if !self.eat("&&") {
                    break;
                }
            }
        }
        Ok(out)
    }
    // verus-boundary 9abd49719a4e22bb7be12b71218142c966aa2498e6a36e2a326a311f7a556446 Translate a source block and its return shape.
    fn block(
        &mut self,
        mut env: Env,
        nodes: &mut Vec<Node>,
        branch: Option<bool>,
    ) -> Result<Value> {
        while self.eat("let") {
            let name = self.ident()?;
            self.expect("=")?;
            let x = self.expr(&env, nodes, None)?;
            if env.names.insert(name, x).is_some() {
                return Err("TYPE_ERROR: reassignment".into());
            }
            self.expect(";")?;
        }
        if self.peek() == "while" {
            return Err("PROOF_GAP: loop must be the first statement of a scalar function".into());
        }
        self.expect("return")?;
        if let Some(b) = branch {
            self.expect("(")?;
            self.expect(if b { "true" } else { "false" })?;
            self.expect(",")?
        }
        let v = self.expr(&env, nodes, None)?;
        if branch.is_some() {
            self.expect(")")?
        }
        self.expect(";")?;
        self.expect("}")?;
        Ok(v)
    }
    // verus-boundary a9895932e2b988602ae5ada1a35cbd1726088f4f291fc4bfcff9ce143627e609 Translate function contracts, witness and body to the lane IR.
    fn function(&mut self, types: &Types, prior: &[Function]) -> Result<Function> {
        let mut f = Function {
            name: self.ident()?,
            ..Function::default()
        };
        let checks = RefCell::new(BTreeMap::new());
        let mut env = Env {
            names: BTreeMap::new(),
            prior: &[],
            default_bits: 64,
            types,
            folding: false,
            checks: &checks,
        };
        let mut names = vec![];
        self.expect("(")?;
        loop {
            let name = self.ident()?;
            self.expect(":")?;
            let ty = self.ty(types)?;
            let Type {
                reg,
                slots: n,
                bits,
            } = ty;
            f.params.push(ty);
            let v = Value {
                reg,
                bits,
                lanes: (f.inputs..f.inputs + n).map(Atom::Param).collect(),
            };
            if env.names.insert(name.clone(), v).is_some() {
                return Err("TYPE_ERROR: duplicate parameter".into());
            }
            names.push(name);
            f.inputs += n;
            if !self.eat(",") {
                break;
            }
        }
        self.expect(")")?;
        self.expect("->")?;
        let pair = self.eat("(");
        if pair {
            self.expect("bool")?;
            self.expect(",")?
        }
        let ret = self.ty(types)?;
        f.output = ret;
        env.default_bits = ret.bits;
        if pair {
            self.expect(")")?
        }
        if self.eat("witness") {
            self.expect("(")?;
            for (k, name) in names.iter().enumerate() {
                if k > 0 {
                    self.expect(",")?
                }
                self.expect(name)?;
                self.expect("=")?;
                let val = &env.names[name];
                if val.reg || val.bits > 64 {
                    self.expect("[")?
                }
                for j in 0..val.lanes.len() {
                    if j > 0 {
                        self.expect(",")?
                    }
                    f.witness.push(self.number()?);
                }
                if val.reg || val.bits > 64 {
                    self.expect("]")?
                }
            }
            self.expect(")")?;
        }
        self.expect("requires")?;
        f.requires = self.conditions(&env, &mut f.nodes, false)?;
        let mut first = 0;
        for ty in &f.params {
            let used = (ty.bits % 64) as u8;
            if used != 0 {
                let start = if ty.reg { first } else { first + ty.slots - 1 };
                for i in start..first + ty.slots {
                    let bound = (Atom::Param(i), Atom::Const(limit(used)));
                    if !f.requires.contains(&bound) {
                        f.requires.push(bound);
                    }
                }
            }
            first += ty.slots;
        }
        if !f.nodes.is_empty() {
            return Err("PROOF_GAP: preconditions require scalar comparisons".into());
        }
        let mut post = *self;
        let body = self
            .tokens
            .iter()
            .position(|x| x.raw == "{")
            .ok_or("PARSE_ERROR: missing body")?;
        post.tokens = &self.tokens[..body];
        self.tokens = &self.tokens[body + 1..];
        self.position += body + 1;
        if self.eat("while") {
            if f.inputs != 1 || pair || ret.reg || !env.names[&names[0]].fits(ret) {
                return Err("PROOF_GAP: countdown needs one scalar input and output".into());
            }
            let x = &names[0];
            self.expect(x)?;
            self.expect(">=")?;
            let guard = self.number()?;
            self.expect("invariant")?;
            self.expect(x)?;
            self.expect("<=")?;
            let invariant = self.number()?;
            self.expect("decreases")?;
            self.expect(x)?;
            self.expect("{")?;
            self.expect(x)?;
            self.expect("=")?;
            self.expect(x)?;
            self.expect("-")?;
            let step = self.number()?;
            self.expect(";")?;
            self.expect("}")?;
            self.expect("return")?;
            self.expect(x)?;
            self.expect(";")?;
            self.expect("}")?;
            post.expect("ensures")?;
            post.expect("result")?;
            let exit = if post.eat("==") {
                post.expect("0")?;
                1
            } else {
                post.expect("<")?;
                post.number()?
            };
            if !post.tokens.is_empty() {
                return Err("PROOF_GAP: unsupported loop postcondition".into());
            }
            f.countdown = Some(Countdown {
                guard,
                invariant,
                step,
                exit,
            });
            f.result = vec![Atom::Param(0)];
            return Ok(f);
        }
        let v = if pair {
            self.expect("if")?;
            f.guard = self.conditions(&env, &mut f.nodes, false)?;
            if !f.nodes.is_empty() {
                return Err("PROOF_GAP: guard arithmetic".into());
            }
            self.expect("{")?;
            let success = self.block(
                Env {
                    prior,
                    ..env.clone()
                },
                &mut f.nodes,
                Some(true),
            )?;
            self.expect("else")?;
            self.expect("{")?;
            let mut fallback_nodes = Vec::new();
            let fallback = self.block(env.clone(), &mut fallback_nodes, Some(false))?;
            if !fallback_nodes.is_empty() {
                return Err("PROOF_GAP: fallback arithmetic has no execution path".into());
            }
            if !fallback.fits(ret) || fallback.lanes.iter().any(|a| matches!(a, Atom::Temp(_))) {
                return Err("PROOF_GAP: fallback must be an input or constant".into());
            }
            self.expect("}")?;
            f.fallback = fallback.lanes;
            success
        } else {
            self.block(
                Env {
                    prior,
                    ..env.clone()
                },
                &mut f.nodes,
                None,
            )?
        };
        if !v.fits(ret) {
            return Err("TYPE_ERROR: return shape".into());
        }
        f.result = v.lanes.clone();
        env.names.insert("result".into(), v);
        if !pair {
            env.prior = prior;
        }
        let body_nodes = f.nodes.len();
        post.expect("ensures")?;
        if pair {
            for t in ["result", ".", "0", "==", "true", "==>"] {
                post.expect(t)?
            }
        }
        let wrapped = post.eat("(");
        let quantified = post.range()?;
        let mut enabled = vec![];
        let start = post;
        for i in 0..quantified.as_ref().map_or(1, |(_, n)| *n) {
            post = start;
            let lane = quantified.as_ref().map(|(v, _)| (v.as_str(), i));
            loop {
                let a = post.expr(&env, &mut f.nodes, lane)?;
                let cmp = post.word()?;
                let b = post.expr(&env, &mut f.nodes, lane)?;
                match cmp.as_str() {
                    "==" => f.post.extend(a.zip(&b)?),
                    ">=" if pair && a.bits <= 64 && b.bits <= 64 => enabled.extend(b.zip(&a)?),
                    _ => return Err("PROOF_GAP: unsupported postcondition".into()),
                }
                if !post.eat("&&") {
                    break;
                }
            }
        }
        if wrapped {
            post.expect(")")?
        }
        if f.post.is_empty() || enabled != f.guard {
            return Err("PROOF_GAP: success guard differs from contract".into());
        }
        if pair {
            for t in [
                "ensures", "result", ".", "0", "==", "false", "==>", "(", "exists",
            ] {
                post.expect(t)?
            }
            let index = post.ident()?;
            post.expect("in")?;
            post.expect("0")?;
            post.expect("..")?;
            let n = post.number()?;
            post.expect("=>")?;
            if n != f.guard.len() as u64 {
                return Err("PROOF_GAP: guard coverage".into());
            }
            let fail = post;
            for (i, &expected) in f.guard.iter().enumerate() {
                post = fail;
                let lane = Some((index.as_str(), i));
                let a = post.expr(&env, &mut f.nodes, lane)?;
                post.expect("<")?;
                let b = post.expr(&env, &mut f.nodes, lane)?;
                if b.zip(&a)? != [expected] {
                    return Err("PROOF_GAP: failure guard differs from contract".into());
                }
            }
            post.expect(")")?;
            post.expect("&&")?;
            env.names.insert(
                "result".into(),
                Value {
                    reg: ret.reg,
                    bits: ret.bits,
                    lanes: f.fallback.clone(),
                },
            );
            // A success temporary has no value when the guard is false.
            let mut fallback_nodes = Vec::new();
            f.otherwise = post.conditions(&env, &mut fallback_nodes, true)?;
            if !fallback_nodes.is_empty() {
                return Err("PROOF_GAP: fallback contract requires inputs or constants".into());
            }
        }
        if !post.tokens.is_empty() || body_nodes != f.nodes.len() {
            return Err("PROOF_GAP: unsupported contract or unmatched expression".into());
        }
        f.checks = checks.into_inner();
        Ok(f)
    }
}
// verus-boundary 77b094ca4359db0e12b940f0fa1116aa990d86e0382b3488c4837dbaa209bc9f Read the module stream, resolving aliases and function names.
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
    let mut funcs = vec![];
    let mut module_start = 0;
    while !p.tokens.is_empty() {
        if p.eat("module") {
            p.ident()?;
            while p.eat("::") {
                p.ident()?;
            }
            p.expect(";")?;
            types.clear();
            module_start = funcs.len();
        } else if p.eat("type") {
            let name = p.ident()?;
            p.expect("=")?;
            let ty = p.ty(&types)?;
            p.expect(";")?;
            if types.insert(name, ty).is_some() {
                return Err("TYPE_ERROR: duplicate type".into());
            }
        } else {
            let instances = p.instances()?;
            let instances_len = instances.len();
            let start = p;
            let visible = funcs.len();
            for (i, binding) in instances.into_iter().enumerate() {
                let mut instance = Parser {
                    binding,
                    node_base: p.node_base,
                    ..start
                };
                let mut f = instance
                    .function(&types, &funcs[module_start..visible])
                    .map_err(|e| match binding {
                        Some((key, width)) => format!("{e} ({} {key}={width})", start.peek()),
                        None => e,
                    })?;
                if let Some((key, width)) = binding {
                    if !instance.used_width {
                        return Err(format!("TYPE_ERROR: {key} must specify a lane width"));
                    }
                    if i == 0 {
                        let body = instance.position - start.position;
                        let extra = (instances_len - 1) * body;
                        if !crate::limits::fits(expanded, extra, TOKENS) {
                            return Err(format!("CAPACITY: expanded token {TOKENS} at {}", f.name));
                        }
                        expanded += extra;
                    }
                    f.name = format!("{}_b{width}", f.name);
                }
                if funcs.iter().any(|x: &Function| x.name == f.name) {
                    return Err(format!("TYPE_ERROR: duplicate function {}", f.name));
                }
                p.tokens = instance.tokens;
                p.position = instance.position;
                p.node_base += f.nodes.len();
                funcs.push(f);
            }
        }
    }
    if funcs.is_empty() {
        return Err("PARSE_ERROR: no functions".into());
    }
    Ok(funcs)
}

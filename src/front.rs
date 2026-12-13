//! Typed single-assignment IR. Registers are flattened in index order at elaboration.
use crate::{
    Result,
    column::{omega_compound, omega_intern, omega_kind, omega_lanes, omega_parse, omega_scan},
};
use std::{
    cell::RefCell,
    collections::{BTreeMap, BTreeSet},
};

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
    pub lanes: Vec<Atom>,
}
impl Value {
    // verus-boundary ff53c3969d564b46387c8125bb2d93c70a58c554b4e1cafb696738bd165a37a7 Lower an external scalar token to a one-lane SSA operand.
    fn scalar(a: Atom) -> Self {
        Self {
            reg: false,
            lanes: vec![a],
        }
    }
    // verus-boundary 24f81bdf1d99ff8979acd566b33912ae35dc0e36cc95d3994d4a8e8c5cbbd156 Decode the scalar flag and lane count for signature matching.
    fn width(&self) -> (bool, usize) {
        (self.reg, self.lanes.len())
    }
    // verus-boundary d8c0c9896fbe3cb283ea6c250d438dae7c09ca49df603e322da694cc09d905e0 Translate two operand lists to lane pairs or a shape diagnostic.
    fn zip(&self, b: &Self) -> Result<Vec<Bound>> {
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
    pub call_bounds: BTreeSet<Bound>,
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
    checks: &'a RefCell<BTreeSet<Bound>>,
}
type Type = (bool, usize);
type Types = BTreeMap<String, Type>;

// verus-boundary c080a85cb9c00f11d31bddfa655da8d82ba6f36fdf009a6a96690d510dee9fd0 Tokenize .omega source bytes and report unsupported syntax.
fn lex(s: &str) -> Result<Vec<String>> {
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
        let class = if !ch.is_ascii() && ch.is_whitespace() {
            5
        } else {
            omega_kind([byte(0)]).1[0]
        };
        let span = omega_compound([byte(0), byte(1), byte(2)]).1[0];
        let (_, [action]) = omega_scan([mode, class, span, u64::from(ch == '\n')]);
        if mode == 0 {
            start = pos;
            if tokens.len() == TOKENS && action < 6 {
                return Err(format!("CAPACITY: token {TOKENS} at byte {start}"));
            }
        }
        if mode == 0 && ch == '"' {
            let mut stream = serde_json::Deserializer::from_str(rest).into_iter::<String>();
            let text = stream
                .next()
                .and_then(|v| v.ok())
                .ok_or_else(|| format!("PARSE_ERROR: invalid text at byte {pos}"))?;
            if text.len() > 128 {
                return Err(format!("CAPACITY: text exceeds 128 bytes at byte {pos}"));
            }
            if text.contains('\0') {
                return Err(format!("PARSE_ERROR: embedded zero at byte {pos}"));
            }
            pos += stream.byte_offset();
            tokens.push(s[start..pos].to_owned());
            continue;
        }
        let width = match action {
            1..=3 => action as usize,
            4 => {
                mode = 1;
                pos += 1;
                continue;
            }
            5 => 0,
            6 | 7 => {
                mode = if action == 7 { 2 } else { 0 };
                pos += ch.len_utf8();
                continue;
            }
            _ => {
                return Err(format!(
                    "PARSE_ERROR: invalid symbol {:?} at byte {pos}",
                    rest.chars().next()
                ));
            }
        };
        let span = pos - start + width;
        let (fits, [remaining]) =
            crate::column::omega_take([(s.len() - start) as u64, span as u64]);
        if !fits {
            return Err(format!("CAPACITY: token span at byte {start}"));
        }
        pos = s.len() - remaining as usize;
        mode = 0;
        let token = &s[start..pos];
        match token {
            "(" => {
                if depth == DEPTH {
                    return Err(format!("CAPACITY: nesting {DEPTH} at byte {start}"));
                }
                depth += 1;
            }
            ")" => depth = depth.saturating_sub(1),
            _ => {}
        }
        tokens.push(token.to_owned());
    }
    Ok(tokens)
}
#[derive(Clone, Copy)]
struct Parser<'a> {
    tokens: &'a [String],
    position: usize,
    node_base: usize,
}
impl Parser<'_> {
    // verus-boundary 2c1ae68993dc3afb163f9fac4bec898b0858ab1c45e987b20accd3d804cee3f7 Read the next .omega token without consuming it.
    fn peek(&self) -> &str {
        self.tokens.first().map_or("", String::as_str)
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
    // verus-boundary bc61da6aed1242622f53f0509e96fa96e57114e14e3795ab3bc6a474f5a7eb36 Decode the source identifier spelling.
    fn ident(&mut self) -> Result<String> {
        let name = self.word()?;
        if omega_kind([u64::from(name.as_bytes()[0])]).1[0] != 1 || name == "result" {
            return Err(format!("PARSE_ERROR: invalid identifier {name}"));
        }
        Ok(name)
    }
    // verus-boundary 422248e8a7b952773a5ac8c6506131236eb5effee4c03f3272904ef233906343 Pass source bytes to the verified decimal step and report rejection.
    fn number(&mut self) -> Result<u64> {
        self.word()?
            .bytes()
            .try_fold(0, crate::column::decimal_step)
            .ok_or_else(|| "TYPE_ERROR: expected U64 literal".into())
    }
    // verus-boundary 51956cc9dd241b19b99d6b1bdb86c403fbf6204fd559c1f949889a167343165d Decode U64, registers and type aliases in the external grammar.
    fn ty(&mut self, types: &Types) -> Result<Type> {
        if self.eat("U64") {
            return Ok((false, 1));
        }
        if self.eat("Reg") {
            self.expect("[")?;
            let n = self.number()?;
            self.expect("]")?;
            if !(1..=64).contains(&n) {
                return Err("TYPE_ERROR: Reg width must be 1..64".into());
            }
            return Ok((true, n as usize));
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

    // verus-boundary f27d4298d3c8b2b8d29af13b3eaefc875492cc5314580e94df8cd1d4ccecbbc7 Map token spelling to the terminal alphabet of bootstrap/expr.omega.
    fn symbol(&self) -> u64 {
        match self.peek() {
            "(" => 3,
            "select" if self.tokens.get(1).is_some_and(|t| t == "(") => 4,
            "+" => 5,
            "-" => 6,
            ")" => 7,
            "<=" => 8,
            "==" => 9,
            "," => 10,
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
    // verus-boundary e630383ffc57b62b1e20380bae72063a44624d3bea20c83e3589280a6133b506 Resolve source operands, projections and indexes into SSA inputs.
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
            return Ok(Value::scalar(Atom::Const(n)));
        }
        let token = self.position;
        let name = self.word()?;
        if name == "byte" && self.eat("(") {
            let index = self.expr(vars, nodes, lane)?;
            if index.reg {
                return Err("TYPE_ERROR: byte index must be scalar".into());
            }
            self.expect(",")?;
            let text: String = serde_json::from_str(&self.word()?)
                .map_err(|_| "PARSE_ERROR: byte needs a text literal")?;
            self.expect(")")?;
            let mut out = Atom::Const(0);
            for (i, b) in text.bytes().enumerate().rev() {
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
            return Ok(Value::scalar(out));
        }
        if action == 4 {
            self.word()?;
            let mut operand = |state| -> Result<(Atom, u64)> {
                let (v, end) = self.part(vars, nodes, lane, state)?;
                let width = if v.reg { v.lanes.len() as u64 } else { 0 };
                if omega_lanes([width, width, 1]).1[0] == 0 {
                    return Err("TYPE_ERROR: select requires scalar operands".into());
                }
                Ok((v.lanes[0], end))
            };
            let (left, cmp) = operand(3)?;
            let equal = cmp == 9;
            let right = operand(4)?.0;
            let yes = operand(5)?.0;
            let no = operand(6)?.0;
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
                .map(Value::scalar);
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
            if !value.reg {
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
                .map(Value::scalar)
                .ok_or_else(|| "TYPE_ERROR: index out of range".into());
        }
        Ok(value.clone())
    }
    // verus-boundary f11c72e38e43714eaada05b3ca7f46f1a21c5667a5a906dc37cf34e44a9658af Resolve earlier definitions and bind parameters and SSA temporaries at each source call.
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
            if actual.width() != shape {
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
        for &(a, b) in callee.requires.iter().chain(&callee.call_bounds) {
            checks.insert((bind(a, &temps), bind(b, &temps)));
            if checks.len() > SSA_NODES {
                return Err(format!("CAPACITY: call bounds at token {token}"));
            }
        }
        Ok(Value {
            reg: callee.output.0,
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
    // verus-boundary a8bb1c452966388a90a24d26d15b7601ac1d3251e64dbb93d32945fffc86a286 Execute the generated expression actions and apply reductions to SSA operands.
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
            let y = self.primary(vars, nodes, lane)?;
            x.lanes = x
                .zip(&y)?
                .into_iter()
                .map(|(a, b)| self.intern(nodes, Node::Binary(op, a, b), token))
                .collect::<Result<Vec<_>>>()?;
        }
    }
    // verus-boundary 4d69cd513513809cb2372fac3c94827ea93ae916c107a373ad940a8b026bd27b Decode finite source ranges for lane expansion.
    fn range(&mut self) -> Result<Option<(String, usize)>> {
        if !self.eat("forall") {
            return Ok(None);
        }
        let index = self.ident()?;
        self.expect("in")?;
        self.expect("0")?;
        self.expect("..")?;
        let n = self.number()?;
        self.expect("=>")?;
        if !(1..=64).contains(&n) {
            return Err("TYPE_ERROR: range must be nonempty and finite".into());
        }
        Ok(Some((index, n as usize)))
    }
    // verus-boundary af5ee9f001241fff7efae6e6f12c5fffcacda026148e39bee731d2367b90ffa0 Translate comparisons to lane-indexed pairs.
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
    // verus-boundary 1747b711c35094315fca60de740c51779a3608b3a6335c81b4678d2720bc2934 Translate function contracts, witness and body to the lane IR.
    fn function(&mut self, types: &Types, prior: &[Function]) -> Result<Function> {
        let mut f = Function {
            name: self.ident()?,
            ..Function::default()
        };
        let checks = RefCell::new(BTreeSet::new());
        let mut env = Env {
            names: BTreeMap::new(),
            prior: &[],
            checks: &checks,
        };
        let mut names = vec![];
        self.expect("(")?;
        loop {
            let name = self.ident()?;
            self.expect(":")?;
            let (reg, n) = self.ty(types)?;
            f.params.push((reg, n));
            let v = Value {
                reg,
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
                if val.reg {
                    self.expect("[")?
                }
                for j in 0..val.lanes.len() {
                    if j > 0 {
                        self.expect(",")?
                    }
                    f.witness.push(self.number()?);
                }
                if val.reg {
                    self.expect("]")?
                }
            }
            self.expect(")")?;
        }
        self.expect("requires")?;
        f.requires = self.conditions(&env, &mut f.nodes, false)?;
        if !f.nodes.is_empty() {
            return Err("PROOF_GAP: preconditions require scalar comparisons".into());
        }
        let mut post = *self;
        let body = self
            .tokens
            .iter()
            .position(|x| x == "{")
            .ok_or("PARSE_ERROR: missing body")?;
        post.tokens = &self.tokens[..body];
        self.tokens = &self.tokens[body + 1..];
        self.position += body + 1;
        if self.eat("while") {
            if f.inputs != 1 || pair || ret != (false, 1) || env.names[&names[0]].reg {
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
            if fallback.width() != ret || fallback.lanes.iter().any(|a| matches!(a, Atom::Temp(_)))
            {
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
        if v.width() != ret {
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
                    ">=" if pair => enabled.extend(b.zip(&a)?),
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
                    reg: ret.0,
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
        f.call_bounds = checks.into_inner();
        Ok(f)
    }
}
// verus-boundary 5ca6cf1e65dc23ff8d84e3e5b2450ef669ca603340769bd1b6eb7671a862495a Read the module stream, resolving aliases and function names.
pub fn parse(src: &str) -> Result<Vec<Function>> {
    let tokens = lex(src)?;
    let mut p = Parser {
        tokens: &tokens,
        position: 0,
        node_base: 0,
    };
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
            p.expect("fn")?;
            let f = p.function(&types, &funcs[module_start..])?;
            if funcs.iter().any(|x: &Function| x.name == f.name) {
                return Err("TYPE_ERROR: duplicate function".into());
            }
            p.node_base += f.nodes.len();
            funcs.push(f);
        }
    }
    if funcs.is_empty() {
        return Err("PARSE_ERROR: no functions".into());
    }
    Ok(funcs)
}

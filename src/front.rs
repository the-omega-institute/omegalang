//! Typed single-assignment IR. Registers are flattened in index order at elaboration.
use crate::{
    Result,
    column::{omega_compound, omega_kind},
};
use std::collections::BTreeMap;

pub const SOURCE_BYTES: usize = u16::MAX as usize;
pub const TOKENS: usize = 4096;
pub const SSA_NODES: usize = 4096;
pub const DEPTH: usize = 64;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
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
    // verus-boundary 9fb059aa21db8efc3d728d086a8a784405fd47d39e5d180b84fcec3344a4657a Translate two operand lists to lane pairs or a shape diagnostic.
    fn zip(&self, b: &Self) -> Result<Vec<Bound>> {
        if self.width() != b.width() {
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
type Env = BTreeMap<String, Value>;
type Type = (bool, usize);
type Types = BTreeMap<String, Type>;

// verus-boundary 3c3f6018baf6bbf2f251b7f00e8cebc4ebf98b9f4e68611b6985a5bf6552f634 Tokenize .omega source bytes and report unsupported syntax.
fn lex(s: &str) -> Result<Vec<String>> {
    if s.len() > SOURCE_BYTES {
        return Err(format!("CAPACITY: source byte {SOURCE_BYTES}"));
    }
    let mut depth = 0usize;
    let mut rest = s;
    let mut tokens = Vec::new();
    while !rest.is_empty() {
        let bytes = rest.as_bytes();
        let first = u64::from(bytes[0]);
        let (_, [kind]) = omega_kind([first]);
        if kind == 5 {
            rest = &rest[1..];
            continue;
        }
        if !bytes[0].is_ascii() {
            let trimmed = rest.trim_start();
            if trimmed.len() < rest.len() {
                rest = trimmed;
                continue;
            }
        }
        let next_byte = |i: usize| u64::from(bytes.get(i).copied().unwrap_or(0));
        let (_, [compound]) = omega_compound([first, next_byte(1), next_byte(2)]);
        if compound == 4 {
            rest = rest.split_once('\n').map_or("", |(_, r)| r);
            continue;
        }
        let byte = s.len() - rest.len();
        if tokens.len() == TOKENS {
            return Err(format!("CAPACITY: token {TOKENS} at byte {byte}"));
        }
        let count = match (compound, kind) {
            (2 | 3, _) => compound as usize,
            (0, 4) => 1,
            (0, 1..=3) => rest
                .bytes()
                .take_while(|&b| matches!(omega_kind([u64::from(b)]).1[0], 1..=3))
                .count(),
            _ => 0,
        };
        if count == 0 {
            return Err(format!(
                "PARSE_ERROR: invalid symbol {:?} at byte {byte}",
                rest.chars().next()
            ));
        }
        let (fits, [remaining]) = crate::column::omega_take([rest.len() as u64, count as u64]);
        if !fits {
            return Err(format!("CAPACITY: token span at byte {byte}"));
        }
        let next = s.len() - remaining as usize;
        let token = &s[byte..next];
        match token {
            "(" => {
                if depth == DEPTH {
                    return Err(format!("CAPACITY: nesting {DEPTH} at byte {byte}"));
                }
                depth += 1;
            }
            ")" => depth = depth.saturating_sub(1),
            _ => {}
        }
        tokens.push(token.to_string());
        rest = &s[next..];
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
    // verus-boundary 92b8866e8841e53c0a40fd29c9bd4d7a965bf5b82f678e17cc8bc34cc6f580ae Decode a decimal source literal to a U64.
    fn number(&mut self) -> Result<u64> {
        self.word()?
            .parse()
            .map_err(|_| "TYPE_ERROR: expected U64 literal".into())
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
    // verus-boundary 47a65da1cba7f37f4dfb8aad44f6d075705a05182766b228eae1f6424522a352 Intern a typed operation or report the source token at the bounded table limit.
    fn intern(&self, nodes: &mut Vec<Node>, node: Node, token: usize) -> Result<Atom> {
        if let Some(i) = nodes.iter().position(|n| *n == node) {
            return Ok(Atom::Temp(i));
        }
        if self.node_base + nodes.len() >= SSA_NODES {
            return Err(format!("CAPACITY: SSA node {SSA_NODES} at token {token}"));
        }
        nodes.push(node);
        Ok(Atom::Temp(nodes.len() - 1))
    }

    // verus-boundary 89c55a09a28496490f56d7a5bcc35b4dc1aa0d098b4968da9a86ea30619c0e9f Resolve source operands, projections and indexes into SSA inputs.
    fn primary(
        &mut self,
        vars: &Env,
        nodes: &mut Vec<Node>,
        lane: Option<(&str, usize)>,
    ) -> Result<Value> {
        if self.eat("(") {
            let x = self.expr(vars, nodes, lane)?;
            self.expect(")")?;
            return Ok(x);
        }
        if self
            .peek()
            .as_bytes()
            .first()
            .is_some_and(|&c| omega_kind([u64::from(c)]).1[0] == 2)
        {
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
        if name == "select" && self.eat("(") {
            let operand = |p: &mut Self, nodes: &mut Vec<Node>| -> Result<Atom> {
                let v = p.expr(vars, nodes, lane)?;
                if v.reg {
                    return Err("TYPE_ERROR: select requires scalar operands".into());
                }
                Ok(v.lanes[0])
            };
            let left = operand(self, nodes)?;
            let equal = self.eat("==");
            if !equal {
                self.expect("<=")?;
            }
            let right = operand(self, nodes)?;
            self.expect(",")?;
            let yes = operand(self, nodes)?;
            self.expect(",")?;
            let no = operand(self, nodes)?;
            self.expect(")")?;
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
        let value = vars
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
    // verus-boundary ab3ed41ccdd71aafb943f869eb79e1436f63a78eb6a685b47c87b0a41a349b53 Translate left-associated source expressions to a typed SSA graph.
    fn expr(
        &mut self,
        vars: &Env,
        nodes: &mut Vec<Node>,
        lane: Option<(&str, usize)>,
    ) -> Result<Value> {
        let mut x = self.primary(vars, nodes, lane)?;
        loop {
            let token = self.position;
            let op = if self.eat("+") {
                Op::Add
            } else if self.eat("-") {
                Op::Sub
            } else {
                break;
            };
            let y = self.primary(vars, nodes, lane)?;
            x.lanes = x
                .zip(&y)?
                .into_iter()
                .map(|(a, b)| self.intern(nodes, Node::Binary(op, a, b), token))
                .collect::<Result<Vec<_>>>()?;
        }
        Ok(x)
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
    // verus-boundary 155cba1f260eed7249673f145883097580b4a885aafda33fd9939bc9b09d8312 Translate a source block and its return shape.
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
            if env.insert(name, x).is_some() {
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
    // verus-boundary dfe023782126f8d1e508beac0fa8661144e24c75069489090322d33efdc8f56a Translate function contracts, witness and body to the lane IR.
    fn function(&mut self, types: &Types) -> Result<Function> {
        let mut f = Function {
            name: self.ident()?,
            ..Function::default()
        };
        let mut env = Env::new();
        let mut names = vec![];
        self.expect("(")?;
        loop {
            let name = self.ident()?;
            self.expect(":")?;
            let (reg, n) = self.ty(types)?;
            let v = Value {
                reg,
                lanes: (f.inputs..f.inputs + n).map(Atom::Param).collect(),
            };
            if env.insert(name.clone(), v).is_some() {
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
                let val = &env[name];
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
            if f.inputs != 1 || pair || ret != (false, 1) || env[&names[0]].reg {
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
            let success = self.block(env.clone(), &mut f.nodes, Some(true))?;
            self.expect("else")?;
            self.expect("{")?;
            let fallback = self.block(env.clone(), &mut vec![], Some(false))?;
            if fallback.width() != ret || fallback.lanes.iter().any(|a| matches!(a, Atom::Temp(_)))
            {
                return Err("PROOF_GAP: fallback must be an input or constant".into());
            }
            self.expect("}")?;
            f.fallback = fallback.lanes;
            success
        } else {
            self.block(env.clone(), &mut f.nodes, None)?
        };
        if v.width() != ret {
            return Err("TYPE_ERROR: return shape".into());
        }
        f.result = v.lanes.clone();
        env.insert("result".into(), v);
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
            env.insert(
                "result".into(),
                Value {
                    reg: ret.0,
                    lanes: f.fallback.clone(),
                },
            );
            f.otherwise = post.conditions(&env, &mut f.nodes, true)?;
        }
        if !post.tokens.is_empty() || body_nodes != f.nodes.len() {
            return Err("PROOF_GAP: unsupported contract or unmatched expression".into());
        }
        Ok(f)
    }
}
// verus-boundary 0b93c27ce03a02e214b2922ba090fcec479c1b2a8fcaf4b06b1cb24d130ff0e2 Read the module stream, resolving aliases and function names.
pub fn parse(src: &str) -> Result<Vec<Function>> {
    let tokens = lex(src)?;
    let mut p = Parser {
        tokens: &tokens,
        position: 0,
        node_base: 0,
    };
    let mut types = Types::new();
    let mut funcs = vec![];
    while !p.tokens.is_empty() {
        if p.eat("module") {
            p.ident()?;
            while p.eat("::") {
                p.ident()?;
            }
            p.expect(";")?;
            types.clear();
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
            let f = p.function(&types)?;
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

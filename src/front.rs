//! Typed single-assignment IR. Registers are flattened in index order at elaboration.
use crate::Result;
use std::collections::BTreeMap;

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
pub type Node = (Op, Atom, Atom);
pub type Bound = (Atom, Atom);

#[derive(Clone, Debug, PartialEq)]
pub struct Value {
    pub reg: bool,
    pub lanes: Vec<Atom>,
}
impl Value {
    fn scalar(a: Atom) -> Self {
        Self {
            reg: false,
            lanes: vec![a],
        }
    }
    fn width(&self) -> (bool, usize) {
        (self.reg, self.lanes.len())
    }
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
}
type Env = BTreeMap<String, Value>;
type Type = (bool, usize);
type Types = BTreeMap<String, Type>;

fn lex(s: &str) -> Result<Vec<String>> {
    let mut rest = s;
    let mut tokens = Vec::new();
    while !rest.is_empty() {
        rest = rest.trim_start();
        if rest.is_empty() {
            break;
        }
        if rest.starts_with("//") {
            rest = rest.split_once('\n').map_or("", |(_, r)| r);
            continue;
        }
        let count = if let Some(op) = ["==>", "::", "->", "..", "=>", "<=", ">=", "==", "&&", "<<"]
            .iter()
            .find(|&&op| rest.starts_with(op))
        {
            op.len()
        } else if "(){}[],.:;=+-<".contains(rest.as_bytes()[0] as char) {
            1
        } else {
            rest.bytes()
                .take_while(|c| c.is_ascii_alphanumeric() || *c == b'_')
                .count()
        };
        if count == 0 {
            return Err(format!(
                "PARSE_ERROR: invalid symbol {:?}",
                rest.chars().next()
            ));
        }
        tokens.push(rest[..count].to_string());
        rest = &rest[count..];
    }
    Ok(tokens)
}
#[derive(Clone, Copy)]
struct Parser<'a> {
    tokens: &'a [String],
}
impl Parser<'_> {
    fn peek(&self) -> &str {
        self.tokens.first().map_or("", String::as_str)
    }
    fn eat(&mut self, s: &str) -> bool {
        if self.peek() == s {
            self.tokens = &self.tokens[1..];
            true
        } else {
            false
        }
    }
    fn expect(&mut self, s: &str) -> Result<()> {
        if self.eat(s) {
            Ok(())
        } else {
            Err(format!("PARSE_ERROR: expected {s}, got {:?}", self.peek()))
        }
    }
    fn word(&mut self) -> Result<String> {
        let w = self.peek().to_string();
        if w.is_empty() {
            return Err("PARSE_ERROR: unexpected end of file".into());
        }
        self.tokens = &self.tokens[1..];
        Ok(w)
    }
    fn ident(&mut self) -> Result<String> {
        let name = self.word()?;
        if !name.as_bytes()[0].is_ascii_alphabetic() || name == "result" {
            return Err(format!("PARSE_ERROR: invalid identifier {name}"));
        }
        Ok(name)
    }
    fn number(&mut self) -> Result<u64> {
        self.word()?
            .parse()
            .map_err(|_| "TYPE_ERROR: expected U64 literal".into())
    }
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
        if self.peek().starts_with(|c: char| c.is_ascii_digit()) {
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
        let name = self.word()?;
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
    fn expr(
        &mut self,
        vars: &Env,
        nodes: &mut Vec<Node>,
        lane: Option<(&str, usize)>,
    ) -> Result<Value> {
        let mut x = self.primary(vars, nodes, lane)?;
        loop {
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
                .map(|(a, b)| {
                    let node = (op, a, b);
                    let i = nodes.iter().position(|n| *n == node).unwrap_or_else(|| {
                        nodes.push(node);
                        nodes.len() - 1
                    });
                    Atom::Temp(i)
                })
                .collect();
        }
        Ok(x)
    }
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
            return Err("PROOF_GAP: loop requires an induction proof".into());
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
pub fn parse(src: &str) -> Result<Vec<Function>> {
    let tokens = lex(src)?;
    let mut p = Parser { tokens: &tokens };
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
            funcs.push(f);
        }
    }
    if funcs.is_empty() {
        return Err("PARSE_ERROR: no functions".into());
    }
    Ok(funcs)
}

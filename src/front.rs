//! Typed single-assignment IR. Registers are flattened in index order at elaboration.
use crate::{
    Result,
    column::{self, DeclError, SignatureError, Symbols, TypeError, Vocabulary, WordCache},
};
use std::{cell::RefCell, sync::LazyLock};

pub const SOURCE_BYTES: usize = u16::MAX as usize;
pub const TOKENS: usize = 4096;
pub const SSA_NODES: usize = 4096;
pub const DEPTH: usize = 64;

pub use crate::column::{Atom, Countdown, Node, Op, Type, Value};
pub type Bound = (Atom, Atom);

pub(crate) static WORDS: LazyLock<Vocabulary> =
    LazyLock::new(|| column::grammar().expect("invalid generated grammar"));

// verus-boundary 82ffd4561cdc5c5752bb68d6c2f58b7103361cf0ac0332229ba95d7dbc73600a Decode a spelling for diagnostics from the same entry used by the lexer.
fn spelling(table: usize, mark: usize) -> &'static str {
    std::str::from_utf8(WORDS.word(table, mark)).expect("invalid grammar bytes")
}

// Each parsed body owns its index. Only insertion order reaches the backends.
struct Nodes {
    ordered: Vec<Node>,
    index: column::NodeIndex,
    body_len: usize,
    // Success-contract only. Each pair was found by both complete chains.
    projections: column::Projections,
    words: WordCache,
}

impl Nodes {
    // verus-boundary 978780acded1ec226f1f152a948737fd4d6f2b3693f0f75ebfc3cc89f8c241e7 Initialize each body with its own empty SSA index.
    fn new() -> Self {
        Self {
            ordered: Vec::new(), index: column::node_index(), body_len: 0,
            projections: column::projections(), words: WordCache::Off,
        }
    }
}

impl Value {
    // verus-boundary 9b1f0e61c724f7a2cbdeb6ceac470199b2111172bdf68c69c0ef4ab8a79195cf Render the diagnostic selected by the verified pairing rule.
    fn pair_error(path: u64) -> String {
        match path {
            0 => "TYPE_ERROR: incompatible bit widths".into(),
            1 => "TYPE_ERROR: literal exceeds bit width".into(),
            2 => "TYPE_ERROR: incompatible lane types".into(),
            _ => "TYPE_ERROR: different multiword shapes".into(),
        }
    }
}

pub use column::Compiled as Function;

use column::Scope;
pub(crate) use column::Checks;

struct Env<'a> {
    names: &'a Symbols<Value>,
    context: Context<'a>,
}

#[derive(Clone, Copy)]
struct Context<'a> {
    prior: Option<Scope<'a>>,
    binding: Option<(&'a [u8], u64)>,
    node_base: usize,
    default_bits: u16,
    types: &'a Types,
    pair_result: bool,
    contract_mode: u64,
    checks: &'a RefCell<Checks>,
}

impl Env<'_> {
    // verus-boundary a5f31d269de8fc8f09336ff879588bf10b8c4fa4302193cd7047a390f5af9d75 Submit the verified binding's width check or report capacity at the original token.
    fn intern(&self, nodes: &mut Nodes, node: Node, token: usize, retry: bool, width: Option<u16>) -> Result<Atom> {
        nodes.index.bind_checked(&mut nodes.ordered, node, self.context.node_base,
            nodes.body_len, &mut nodes.words, &nodes.projections, retry, width,
            &mut *self.context.checks.borrow_mut()).map_err(|e| match e {
                column::Full::Nodes => format!("CAPACITY: SSA node {SSA_NODES} at token {token}"),
                column::Full::Bounds => format!("CAPACITY: local bounds at token {token}"),
            })
    }

    // verus-boundary 7d9cbe56c492968e4c5c360368721944bd3adf312e6ab5d45f5bcba16d285462 Hold one exclusive borrow across registration and report capacity at the source token.
    fn obligation(&self, request: column::Local, token: usize) -> Result<()> {
        if !column::apply_local(&mut *self.context.checks.borrow_mut(),request) {
            return Err(format!("CAPACITY: local bounds at token {token}"));
        }
        Ok(())
    }
}

type Types = Symbols<Type>;


pub(crate) use crate::column::Token;

// verus-boundary 2c784ed25b5b374ce6a4aff04a817e52ed9cf28c2e51679490909a4f51166a2d Format the first failure selected by the scanner at its byte offset.
fn scan_error(e: column::ScanError) -> String {
    use column::ScanError::*;
    match e {
        Source => format!("CAPACITY: source byte {SOURCE_BYTES}"),
        Tokens(at) => format!("CAPACITY: token {TOKENS} at byte {at}"),
        Span(at) => format!("CAPACITY: token span at byte {at}"),
        Depth(at) => format!("CAPACITY: nesting {DEPTH} at byte {at}"),
        Symbol(at, c) => format!("PARSE_ERROR: invalid symbol {:?} at byte {at}", char::from_u32(c)),
        Text(at) => format!("PARSE_ERROR: invalid text at byte {at}"),
        Zero(at) => format!("PARSE_ERROR: embedded zero at byte {at}"),
        Full(at) => format!("CAPACITY: text exceeds 128 bytes at byte {at}"),
    }
}

// verus-boundary 3a4ad75b670cb9e52e9d9c83ae755b5891939b877ddf3ecd486d9913cca53d71 Read a standalone quoted value from a byte offset.
pub(crate) fn quoted(s: &str, start: usize) -> Result<(usize, Vec<u8>)> {
    column::read_quote(s.as_bytes(), start, 3).map_err(scan_error)
}

// verus-boundary 4cb62230ea76e4292874480054c312edaca134cddd5379dd21e491556a099b60 Supply the registered vocabulary and format the first scan failure.
pub(crate) fn lex(s: &str) -> Result<Vec<Token<'_>>> {
    column::lex(s, &WORDS).map_err(scan_error)
}
struct Bindings<'a, 'env> {
    vars: &'a Env<'env>,
    nodes: &'a mut Nodes,
    token: usize,
    retry: bool,
}


impl column::WordHost for Bindings<'_, '_> {
    // verus-boundary 232513dbf620e4ffa19126e6b21a5050c932b7aa974bbf8a2da8a1d6190f6d6d Intern the requested SSA node and bound materialized lanes only.
    fn bind(&mut self, node: Node, width: Option<u16>) -> Result<Atom> {
        self.vars.intern(self.nodes, node, self.token, self.retry, width)
    }

    // verus-boundary ce29776ec183084817216c6c73c2e19519997d3bd71a35ac84419f4d55718b50 Submit the requested index, exactness or width check at the original operator.
    fn check(&mut self, value: Atom, limit: column::WordLimit) -> Result<()> {
        self.vars.obligation(column::Local::Word(value,limit), self.token)
    }
}

impl column::RelationHost for Bindings<'_, '_> {
    // verus-boundary 8ed38858f4396451858dc756b284c3ab32dac2ec56184032784ade9378d39d84 Supply the function's tables and the prefix needed by all recorded checks.
    fn equation(&mut self, pair: Bound, sum: bool) -> Bound {
        self.nodes.index.equation(&mut self.nodes.ordered, self.nodes.body_len,
            &mut self.nodes.words, &self.nodes.projections, self.vars.context.checks.borrow().prefix,
            pair, sum)
    }
}

struct Locals<'a, 'env> {
    used: &'a mut bool,
    context: Context<'env>,
    nodes: &'a mut Nodes,
}

impl<'src> column::LocalHost<'src> for Locals<'_, '_> {
    // verus-boundary 12b42b324144158ff9f8edc0575e787afaccdd8af0bd902f8646df87c8d9f991 Lend the current scope to one expression without cloning or inserting its destination.
    fn expression(&mut self, at: &mut column::Cursor<'src>, names: &Symbols<Value>) -> Result<Value> {
        let vars = Env { names, context: self.context };
        at.expr(&vars, self.nodes, None, self.used)
    }
}

struct Clauses<'a, 'env> {
    vars: &'a Env<'env>,
    nodes: &'a mut Nodes,
}

impl<'src> column::ClauseHost<'src> for Clauses<'_, '_> {
    // verus-boundary 248e51e452c46632c654ca33f28d73cded92cf170e1dc3dc67915731f6c3afdb Evaluate one requested term and report the starting SSA length, cursor and width use.
    fn term(&mut self, at: &mut column::Cursor<'src>, width: &mut bool,
        name: &'src str, index: Option<usize>) -> Result<(Value,usize)>
    {
        let before = self.nodes.ordered.len();
        at.expr(self.vars, self.nodes, index.map(|i| (name, i)), width).map(|v| (v,before))
    }

    // verus-boundary 44e75c3a9833cb7d419326005df37df4bd3106c4d9be686e67c057b8a7769e18 Lend the actual node store to the checked pair at the supplied position.
    fn submit(&mut self, p: &column::Pair, op: u64, before: usize, _start: usize, end: usize,
        _name: &'src str, _index: Option<usize>, _first: bool,
        equal: &mut Vec<Bound>, ordered: &mut Vec<Bound>) -> std::result::Result<(),column::RelationError>
    {
        let body = self.nodes.body_len;
        let mut host = Bindings {
            vars: self.vars, nodes: self.nodes, token: end, retry: false,
        };
        p.comparison(op, before, body, equal, ordered, &mut host)
    }
}

struct Reading<'env> {
    names: Symbols<Value>,
    context: Context<'env>,
    scope: Scope<'env>,
    nodes: Nodes,
}

impl<'src: 'env, 'env> column::BodyHost<'src> for Reading<'env> {
    type Storage = (Scope<'env>, &'env Types, &'env RefCell<Checks>, usize);

    // verus-boundary 07b5d2305f6bc03df732bff5989ab43a0b2df3c2e2f34da3c5aa5410860d5d5a Lend the declaration environment to the checked signature and allocate a fresh node store.
    fn begin(store: Self::Storage, names: Symbols<Value>,
        binding: Option<(&'src [u8],u64)>, bits: u16, pair: bool) -> Self
    {
        let (scope, types, checks, node_base) = store;
        let context = Context {
            prior: None, binding, node_base, contract_mode: 0, default_bits: bits, types, pair_result: pair, checks,
        };
        Self { names, context, scope, nodes: Nodes::new() }
    }

    // verus-boundary 6f6372c20d0e6508050bfd13bcb259ae7c40b17a6a64e6f57b23653806b09f32 Return the node store and recorded checks for this definition.
    fn finish(self) -> (Vec<Node>, Checks) {
        (self.nodes.ordered, self.context.checks.replace(column::empty_checks()))
    }

    // verus-boundary 43958a5a3dbe5114aeb2ad4ea5757de090ffe753ba2128c42842d0af6d39d504 Supply the current parameter scope to the selected predicate and propagate lane-width use.
    fn predicate(&mut self, at: &mut column::Cursor<'src>, used: &mut bool, _guard: bool) -> Result<Vec<Bound>> {
        let vars = Env { names: &self.names, context: self.context };
        at.conditions(&vars, &mut self.nodes, 0, &[], used).map(|(_,rows)| rows)
    }

    // verus-boundary 020e703b6d64a3531aeffac0dc3eb77c56a0e2e2d2516d6f450215ba599f0c5e Borrow the ordered predicate nodes produced by the current read.
    fn predicate_nodes(&self) -> &[Node] { &self.nodes.ordered }

    // verus-boundary 6dc232b551c99cf131d1d5c945bf8b30656fb2c1613e1206d7031fd999a5932e Record the actual body length and transfer the original formal parameter table.
    fn seal(&mut self, size: usize) -> Symbols<Value> {
        self.nodes.body_len = size;
        std::mem::replace(&mut self.names, column::symbols())
    }

    // verus-boundary 3cfbf869f526e03475ae5dcbfa1692fe353514255f944781436afa7dafe7a3e8 Supply a fresh local scope and the requested node store, reporting its actual final length.
    fn block(&mut self, at: &mut column::Cursor<'src>, used: &mut bool,
        calls: bool, mode: u64, detached: bool)
        -> Result<(Value,usize)>
    {
        let mut isolated;
        let nodes = if detached {
            isolated = Nodes::new();
            &mut isolated
        } else {
            &mut self.nodes
        };
        let local = Context { prior: calls.then_some(self.scope), ..self.context };
        let value = at.block(&mut self.names, local, nodes, mode, used)?;
        Ok((value,nodes.ordered.len()))
    }
}

impl<'src> column::ContractHost<'src> for Reading<'_> {
    // verus-boundary a93b1bec7ae074228cf082116c49e10b77f9dc6b9b3c9fcd847e3f2370fe5447 Evaluate one requested clause in its supplied scope and report the actual length of the selected store.
    fn clause(&mut self, request: column::ContractRead, at: &mut column::Cursor<'src>,
        names: &Symbols<Value>, guard: &[Bound],
    ) -> Result<(Vec<Bound>, Vec<Bound>, usize)> {
        let column::ContractRead { calls, mode, detached, views } = request;
        let context = Context { prior: calls.then_some(self.scope), contract_mode: mode, ..self.context };
        let vars = Env { names, context };
        let mut isolated;
        let nodes = if detached {
            isolated = Nodes::new();
            &mut isolated
        } else {
            &mut self.nodes
        };
        if views { nodes.words = WordCache::Pending; }
        // Postconditions can refer to the width, but cannot establish its use by the definition.
        let conditions = at.conditions(&vars, nodes, mode, guard, &mut false);
        nodes.words = WordCache::Off;
        conditions.map(|(equal, ordered)| (equal, ordered, nodes.ordered.len()))
    }
}

// verus-boundary 9a0480a1e7b3e184eec8d3b856f2ee95a63b1bfddbaabf089b351b4c91e4571f Keep the original diagnostics for rejected returns and contracts.
fn return_error(e: column::ReturnError) -> String {
    use column::ReturnError::*;
    match e {
        Predicate => "PROOF_GAP: preconditions require scalar comparisons".into(),
        GuardArithmetic => "PROOF_GAP: guard arithmetic".into(),
        Missing => "PARSE_ERROR: missing body".into(),
        LoopShape => "PROOF_GAP: countdown needs one scalar input and output",
        Shape => "TYPE_ERROR: return shape",
        Computation => "PROOF_GAP: fallback arithmetic has no execution path",
        Source => "PROOF_GAP: fallback must be an input or constant",
        Duplicate => "TYPE_ERROR: duplicate result",
        Guard => "PROOF_GAP: success guard differs from contract",
        Otherwise => "PROOF_GAP: fallback contract requires inputs or constants",
        Suffix => "PROOF_GAP: unsupported contract or unmatched expression",
    }.into()
}

impl column::CallHost for Evaluation<'_, '_> {
    // verus-boundary 5f6f80f23a1ba0b3b10f963147ddcda2209dd98a1b1fd45b6eab7184a97cf5e3 Record each substituted node and return the caller's actual SSA binding.
    fn intern(&mut self, node: Node) -> std::result::Result<Atom, column::InlineError> {
        self.outer.intern(self.nodes, node, self.token, false, None).map_err(column::InlineError::Host)
    }

    // verus-boundary 00306c9a8e8d295e108367896f643c68d12d5079f8371e9bf5651e0ab473b9dd Submit bounds in arrival order and keep the first reason for each key.
    fn submit(&mut self, (key, reason): (Bound, Option<column::Origin>)) -> std::result::Result<(), column::InlineError> {
        self.outer.obligation(column::Local::Call((key,reason)), self.token)
            .map_err(column::InlineError::Host)
    }
}

struct Evaluation<'a, 's> {
    outer: &'a Env<'s>,
    nodes: &'a mut Nodes,
    token: usize,
    retry: bool,
}

impl Evaluation<'_, '_> {
    // verus-boundary 1d4b41f752a3d46bcbb50c54ed6a8f50217b046ffd7c1c2e3f50295a6033e868 Use the active fold or caller environment at the current source position.
    fn bindings(&mut self) -> Bindings<'_, '_> {
        Bindings {
            vars: self.outer,
            nodes: self.nodes, token: self.token, retry: self.retry,
        }
    }
}

impl column::WordHost for Evaluation<'_, '_> {
    // verus-boundary 8582cf87c12aadbf109a70aebf9f66a9966743f1845183c7a82f810b028ab3b8 Forward each generated operation to the same SSA index as comparisons.
    fn bind(&mut self, node: Node, width: Option<u16>) -> Result<Atom> {
        self.bindings().bind(node,width)
    }

    // verus-boundary 1c410273b8e60bf5e7ca0e25774adaed8c6e217b9a1e7d4b2d838e7a13d7f72c Keep each generated width, index or exactness check at the requested token.
    fn check(&mut self, value: Atom, limit: column::WordLimit) -> Result<()> {
        self.bindings().check(value,limit)
    }
}

impl column::EvalHost for Evaluation<'_, '_> {
    // verus-boundary 1d65bcd30de2959168921b9024bfd70e96633e08588fe360390e001de1dabf2d Reset the token and projection retry flag before binding a node.
    fn begin(&mut self, token: usize) {
        self.token = token;
        self.retry = false;
    }

    // verus-boundary 5b4a49fa9b42f294868e48974b0657d7c1f8d3cee3d623c4b4d7f18d9bf4f735 Lend the current mode, body lengths, index and equivalences to one selection.
    fn take_views(&mut self) -> (u64,usize,usize,&column::NodeIndex,column::Projections) {
        let nodes = &mut self.nodes;
        let views = std::mem::replace(&mut nodes.projections,column::projections());
        (self.outer.context.contract_mode,nodes.body_len,nodes.ordered.len(),&nodes.index,views)
    }

    // verus-boundary ff26c1a60df9b7dacb2d474a213b4e4257b1f82100b22ee5efdddd3fd759435e Restore the same table and the generated retry flag before binding any result node.
    fn put_views(&mut self, views: column::Projections, retry: bool) {
        self.nodes.projections = views;
        self.retry = retry;
    }
}

impl<'a> column::Cursor<'a> {
    // verus-boundary dfb980dc6030ccf1575d52006ed3940aeadcf3d230c9a9e934fda17498680d0d Read the next .omega token without consuming it.
    fn peek(&self) -> &'a str {
        self.tokens.first().map_or("", |t| t.raw)
    }
    // verus-boundary 885028c88d0e404db3cb3f6f23b4e8586b50411c0ff1c27e3a7d004ac98bc7da Render the first rejected signature field or type using its original token.
    fn signature_error(word: &str, e: SignatureError<'_>) -> String {
        match e {
            SignatureError::Mark(n, got) => format!("PARSE_ERROR: expected {}, got {got:?}", spelling(0, n as usize)),
            SignatureError::Identifier(s) => format!("PARSE_ERROR: invalid identifier {s}"),
            SignatureError::Shadow(s) => format!("TYPE_ERROR: cannot shadow width parameter {s}"),
            SignatureError::Unknown => "TYPE_ERROR: unknown type".into(),
            SignatureError::Duplicate => "TYPE_ERROR: duplicate parameter".into(),
            SignatureError::Continuation => "PARSE_ERROR: expected another parameter or a return type".into(),
            SignatureError::Witness(name, error) => match error {
                column::InputError::Name => format!("PARSE_ERROR: expected {}, got {:?}", name, word),
                column::InputError::Mark(n) => format!("PARSE_ERROR: expected {}, got {:?}", spelling(0, n as usize), word),
                column::InputError::Literal => "TYPE_ERROR: expected U64 literal".to_owned(),
                column::InputError::Eof => "PARSE_ERROR: unexpected end of file".to_owned(),
                column::InputError::Shape => "TYPE_ERROR: invalid witness shape".to_owned(),
            },
            SignatureError::Type(error) => match error {
                TypeError::Eof => "PARSE_ERROR: unexpected end of file".to_owned(),
                TypeError::Malformed => format!("PARSE_ERROR: malformed {} type", word),
                TypeError::Shadow => format!("TYPE_ERROR: cannot shadow width parameter {}", word),
                TypeError::Identifier => format!("PARSE_ERROR: invalid identifier {}", word),
                TypeError::Literal => "TYPE_ERROR: expected U64 literal".to_owned(),
                TypeError::Extent => "TYPE_ERROR: expected Nat[1..4096] or Reg with 1..64 slots of 1..64 bits".to_owned(),
            },
        }
    }
    // verus-boundary 7faa66dc93002ee196a996f767f90904d4aba6b6bb6fafe85dce0553ad3293b0 Render the first failed name, subscript or terminator selected by the operand reader.
    fn reference_error(name: &str, error: column::ReferenceError<'_>) -> String {
        use column::ReferenceError::*;
        match error {
            Unbound => format!("TYPE_ERROR: unbound {name}"),
            Scalar => "TYPE_ERROR: indexing a scalar".into(),
            Shape => "TYPE_ERROR: register lookup requires a single-word scalar index".into(),
            Unchecked => "PROOF_GAP: register lookup needs a checked expression".into(),
            Eof => "PARSE_ERROR: unexpected end of file".into(),
            Literal => "TYPE_ERROR: expected U64 literal".into(),
            Overflow => "TYPE_ERROR: index overflow".into(),
            Projection => "TYPE_ERROR: use result for a single value or result.1 for a pair".into(),
            Close(got) => format!("PARSE_ERROR: expected ], got {got:?}"),
            Range => "TYPE_ERROR: index out of range".into(),
        }
    }

    // verus-boundary 34951534d4cc5d09c3ae1b8891cf2b89392f64eeb36b1a819ecb43b804d4a9ce Supply the lexical environment and format the first rejected operand or evaluation.
    fn expr(
        &mut self,
        outer: &Env,
        nodes: &mut Nodes,
        outer_lane: Option<(&str, usize)>,
        used: &mut bool,
    ) -> Result<Value> {
        use column::{ExprError as Error, PrefixError as E, OperandError::*, ReadError};
        let token = self.position;
        let context = outer.context;
        let base = column::OperandScope {
            names: outer.names, types: context.types, binding: context.binding,
            lane: outer_lane.map(|(k,i)| (k.as_bytes(),i as u64)),
            pair: context.pair_result, width: context.default_bits,
            prior: context.prior, mode: context.contract_mode,
        };
        let answer = column::evaluate_expression(self, &mut Evaluation {
            outer, nodes, token, retry: false,
        }, base, used);
        answer.map_err(|err| match err {
            ReadError::Call(column::CallError::Hidden, name, token) =>
                format!("TYPE_ERROR: no earlier function {name} in scope at token {token}"),
            ReadError::Call(column::CallError::Shape, name, _) =>
                format!("TYPE_ERROR: {name} is not a straight-line function"),
            ReadError::State => "TYPE_ERROR: duplicate fold state".into(),
            ReadError::Header(e) => Self::header_at(self.peek(), e),
            ReadError::Operand(e) => match e {
                Reference(name, err) => Self::reference_error(name, err),
                Prefix(e) => match e {
                    E::Operand => format!("PARSE_ERROR: expected operand, got {:?}", self.peek()),
                    E::Eof => "PARSE_ERROR: unexpected end of file".to_owned(),
                    E::Literal => "TYPE_ERROR: expected U64 literal".to_owned(),
                    E::Shift => "TYPE_ERROR: shift overflow".to_owned(),
                    E::Range => "TYPE_ERROR: nested fold or quantified range".to_owned(),
                    E::Fold => "TYPE_ERROR: nested fold".to_owned(),
                    E::Projection => "TYPE_ERROR: use result for a single value or result.1 for a pair".to_owned(),
                    E::Identifier(s) => format!("PARSE_ERROR: invalid identifier {s}"),
                    E::Shadow(s) => format!("TYPE_ERROR: cannot shadow width parameter {s}"),
                    E::Open(s) => format!("PARSE_ERROR: expected (, got {s:?}"),
                },
            },
            ReadError::Action(e) => match e {
                Error::InvalidCall => "TYPE_ERROR: invalid call operand".into(),
                Error::Host(message) => message,
                Error::Pair(code) => Value::pair_error(code),
                Error::Argument(at, i, callee) => format!(
                    "TYPE_ERROR: argument {} of {} at token {}", i+1, callee.name, at
                ),
                Error::Seed => "TYPE_ERROR: fold initial state".into(),
                Error::Update(i) => format!("TYPE_ERROR: fold state at iteration {i}"),
                Error::Delimiter => format!("PARSE_ERROR: unexpected {:?} in expression", self.peek()),
                Error::Comparison => "TYPE_ERROR: select requires scalar operands".into(),
                Error::Scalar => "TYPE_ERROR: register lanes must be single-word scalars".into(),
                Error::Width => "TYPE_ERROR: incompatible register lane widths".into(),
                Error::Comma => format!("PARSE_ERROR: expected ,, got {:?}", self.peek()),
                Error::Capacity => "TYPE_ERROR: register literal exceeds 64 lanes".into(),
                Error::Literal => "TYPE_ERROR: literal exceeds register lane width".into(),
                Error::Index => "TYPE_ERROR: byte index must be scalar".into(),
                Error::Text => "PARSE_ERROR: byte needs a text literal".into(),
                Error::Mark(mark, offset) => format!("PARSE_ERROR: expected {}, got {:?}",
                    spelling(0, mark as usize), self.tokens.get(offset).map_or("", |t| t.raw)),
            },
        })
    }
    // verus-boundary 723f4f2f5d670d2b6790fda65afd9011b6358ef01196c0bc9eb9bd6371894fb0 Format the rejected header at the supplied cursor.
    fn header_at(word: &str, error: column::HeaderError<'_>) -> String {
        use column::HeaderError::*;
        match error {
            Signature(e) => Self::signature_error(word, e),
            Body(n) => format!("PARSE_ERROR: expected {}, got {:?}", spelling(1, n as usize), word),
            Index(key) => format!("TYPE_ERROR: range index {key} shadows an existing name"),
            State => "TYPE_ERROR: fold binding shadows an existing name".into(),
            Extent => "TYPE_ERROR: range must be nonempty and finite".into(),
        }
    }
    // verus-boundary 55643c3525bcba4d54b7ae18d48af02cff0cf35a08cfb200d8b4665c85e68276 Supply the lexical scope and format the first reported clause error.
    fn conditions(
        &mut self, vars: &Env, nodes: &mut Nodes, mode: u64, guard: &[Bound], used: &mut bool,
    ) -> Result<(Vec<Bound>, Vec<Bound>)> {
        use column::ClauseError::*;
        let mut host = Clauses { vars, nodes };
        self.clauses(&mut host, used, vars.names, vars.context.binding, mode, guard)
            .map_err(|e| match e {
                Header(e) => Self::header_at(self.peek(), e),
                Eof => "PARSE_ERROR: unexpected end of file".into(),
                Unsupported => "PROOF_GAP: unsupported postcondition".into(),
                Shape(code) => Value::pair_error(code),
                Relation(column::RelationError::Computed) => "PROOF_GAP: computed predicate operand".into(),
                Relation(column::RelationError::Host(e)) => e,
                Host(s) => s,
                Coverage => "PROOF_GAP: guard coverage".into(),
                Mismatch => "PROOF_GAP: failure guard differs from contract".into(),
                Close => format!("PARSE_ERROR: expected ), got {:?}", self.peek()),
                Depth => "CAPACITY: condition nesting".into(),
            })
    }
    // verus-boundary 5659233ab23900f6b56374c4d717c9951ee73df5e5d8d7fa14465dedbb436934 Hand off the branch-local table and report the first failed expression or statement.
    fn block(&mut self, names: &mut Symbols<Value>, context: Context, nodes: &mut Nodes,
        branch: u64, used: &mut bool) -> Result<Value> {
        use column::StatementError::*;
        let mut host = Locals { used, context, nodes };
        self.read_block(names, &mut host, branch, context.binding).map_err(|e| match e {
            Mark(mark, got) => format!("PARSE_ERROR: expected {}, got {got:?}", spelling(1, mark as usize)),
            Eof => "PARSE_ERROR: unexpected end of file".into(),
            Invalid(name) => format!("PARSE_ERROR: invalid identifier {name}"),
            Shadow(name) => format!("TYPE_ERROR: cannot shadow width parameter {name}"),
            Reassignment => "TYPE_ERROR: reassignment".into(),
            Loop => "PROOF_GAP: loop must be the first statement of a scalar function".into(),
            Host(message) => message,
        })
    }
    // verus-boundary fe1caad560a3d87acac85dbd18145ed019206f28cc7592502ced6f0fef626299 Format the first loop error with the original state spelling.
    fn loop_error(name: &str, e: column::LoopError<'_>) -> String {
        use column::LoopError::*;
        match e {
            Expected(code, raw) => {
                let expected = if code == 40 { name } else { spelling(1, code as usize) };
                format!("PARSE_ERROR: expected {expected}, got {raw:?}")
            }
            Eof => "PARSE_ERROR: unexpected end of file".into(),
            Literal => "TYPE_ERROR: expected U64 literal".into(),
            Suffix => "PROOF_GAP: unsupported loop postcondition".into(),
        }
    }
}

// verus-boundary a72034cb9f8d81ce29358ed92282a4bb9318f9d0ee71653a11391f7bbbdfed61 Format the first rejected declaration using the original spelling.
fn declaration_error(e: DeclError<'_>) -> String {
    match e {
        DeclError::Terminal(state, got) => {
            let bytes = column::expected_terminal(state);
            let expected = std::str::from_utf8(&bytes).expect("ASCII terminal");
            format!("PARSE_ERROR: expected {expected}, got {got:?}")
        }
        DeclError::Binder(key, got) => format!("PARSE_ERROR: expected {key}, got {got:?}"),
        DeclError::Builtin(name) => format!("TYPE_ERROR: cannot redefine built-in type {name}"),
        DeclError::Identifier(name) => format!("PARSE_ERROR: invalid identifier {name}"),
        DeclError::MissingBinder => "PARSE_ERROR: missing width name".into(),
        DeclError::Number => "TYPE_ERROR: expected U64 literal".into(),
        DeclError::Duplicate(w) => format!("TYPE_ERROR: duplicate instance width {w}"),
        DeclError::Range(w) => format!("TYPE_ERROR: instance width {w} outside 1..4096"),
        DeclError::Eof => "PARSE_ERROR: unexpected end of file".into(),
        DeclError::Empty => "PARSE_ERROR: no functions".into(),
    }
}

impl<'a> column::GroupHost<'a> for Function {
    // verus-boundary 83aac06a9c2b88e3eb3b96eb6467dc70c061e36395281ebbb533e6c92efba89f Read the same body with a fresh width binding and return its consumed span and retained node count.
    fn read_body(prior: &column::Exports<'a,Self>, at: &mut column::Cursor<'a>, types: &Types, binding: Option<(&'a str,u64)>,
        first: usize, limit: usize, base: usize) -> Result<(Function,bool,usize)>
    {
        let name = at.peek();
        let checks = RefCell::new(column::empty_checks());
        let scope = Scope { exports: prior, first, limit };
        let store = (scope, types, &checks, base);
        let width = binding.map(|(key, v)| (key.as_bytes(), v));
        at.read_function::<Reading>(types, width, &WORDS, store)
            .map_err(|error| match error {
                column::DefinitionError::Header(e) => column::Cursor::header_at(at.peek(), e),
                column::DefinitionError::Body(state, e) => match e {
                    column::ContractError::Mark(code, got) =>
                        format!("PARSE_ERROR: expected {}, got {got:?}", spelling(1, code as usize)),
                    column::ContractError::Return(reason) => return_error(reason),
                    column::ContractError::Loop(reason) => column::Cursor::loop_error(state, reason),
                    column::ContractError::Host(message) => message,
                },
            }).map_err(|e| match binding {
                Some((key, width)) => format!("{e} ({name} {key}={width})"),
                None => e,
            })
    }

    // verus-boundary 3b0bc22da7824235757c3a6a22c2595d2eab9e615e85ab4f640514167d34d3f3 Borrow the spelling from the parsed function.
    fn name(&self) -> &str { &self.name }

    // verus-boundary 85d42621bc12a5a1c383ffc5f326690c72067abfdf708fa79e2923fe2aa8569e Replace only the name with the UTF-8 source spelling and decimal suffix.
    fn rename(&mut self, bytes: &[u8]) {
        self.name.clear();
        self.name.push_str(std::str::from_utf8(bytes).expect("source name and decimal suffix"));
    }

    // verus-boundary c7fdeb35ca7d3a14852c0a58645214a53fa254a90e550a912b5e10f2121352af Format the selected export error with its binder or name.
    fn export_error(reason: column::ExportError, key: &str, bytes: &[u8]) -> String {
        let name = std::str::from_utf8(bytes).expect("source name and decimal suffix");
        match reason {
            column::ExportError::Unused => format!("TYPE_ERROR: {key} must specify a lane width"),
            column::ExportError::Capacity => format!("CAPACITY: expanded token {TOKENS} at {name}"),
            column::ExportError::Duplicate => format!("TYPE_ERROR: duplicate function {name}"),
        }
    }
}

// verus-boundary 80224b9cd0bd87114fdcfa85653bbd57ca20927323ba72d6b2e3ed0357326ddf Supply the source and empty export table to the checked declaration stream and format failures.
pub fn parse(src: &str) -> Result<Vec<Function>> {
    use column::StreamError;
    let tokens = lex(src)?;
    let mut at = column::Cursor { tokens: &tokens, position: 0 };
    let mut host = column::exports::<Function>();
    match at.declarations(&mut host) {
        Ok(()) => Ok(host.finish()),
        Err(StreamError::Grammar(e)) => Err(declaration_error(e)),
        Err(StreamError::Signature(e, word)) => Err(column::Cursor::signature_error(word, e)),
        Err(StreamError::Duplicate) => Err("TYPE_ERROR: duplicate type".into()),
        Err(StreamError::Body(e)) => Err(e),
    }
}

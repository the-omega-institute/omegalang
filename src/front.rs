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

#[derive(Clone, Copy)]
struct Context<'a> {
    eval: column::EvalScope<'a>,
    node_base: usize,
    checks: &'a RefCell<Checks>,
}

impl Context<'_> {
    // verus-boundary 286c506eb1738af7571084cb0a0cbf37301bd63b3844e5dcdf073715d521f97f Submit the verified binding's width check or report capacity at the original token.
    fn intern(&self, nodes: &mut Nodes, node: Node, token: usize, retry: bool, width: Option<u16>) -> Result<Atom> {
        nodes.index.bind_checked(&mut nodes.ordered, node, self.node_base,
            nodes.body_len, &mut nodes.words, &nodes.projections, retry, width,
            &mut *self.checks.borrow_mut()).map_err(|e| match e {
                column::Full::Nodes => format!("CAPACITY: SSA node {SSA_NODES} at token {token}"),
                column::Full::Bounds => format!("CAPACITY: local bounds at token {token}"),
            })
    }

    // verus-boundary dcb7e69397c1361130173f1e4e1146a10032196a6079695b7caed92eceb3239d Hold one exclusive borrow across registration and report capacity at the source token.
    fn obligation(&self, request: column::Local, token: usize) -> Result<()> {
        if !column::apply_local(&mut *self.checks.borrow_mut(),request) {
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
struct Bindings<'env> {
    context: Context<'env>,
    nodes: Nodes,
    token: usize,
    retry: bool,
}

impl column::WordHost for Bindings<'_> {
    // verus-boundary c79b45390819921803bfb85e9249ce7086758e6b3005780bce7f0e2f0113a25b Intern the requested SSA node and bound materialized lanes only.
    fn bind(&mut self, node: Node, width: Option<u16>) -> Result<Atom> {
        self.context.intern(&mut self.nodes, node, self.token, self.retry, width)
    }

    // verus-boundary ce97f7aa6b39e952b319dad799b9a97cc82166fdb12a7135cc5ef0ee5696338a Submit the requested index, exactness or width check at the original operator.
    fn check(&mut self, value: Atom, limit: column::WordLimit) -> Result<()> {
        self.context.obligation(column::Local::Word(value,limit), self.token)
    }
}

impl column::RelationHost for Bindings<'_> {
    // verus-boundary f7244d5e4c51de86ad18475e45bbffcf55b28352f7643c05573b9f33a48838f4 Supply the function's tables and the prefix needed by all recorded checks.
    fn equation(&mut self, pair: Bound, sum: bool) -> Bound {
        self.nodes.index.equation(&mut self.nodes.ordered, self.nodes.body_len,
            &mut self.nodes.words, &self.nodes.projections, self.context.checks.borrow().prefix,
            pair, sum)
    }
}

impl column::ClauseHost for Bindings<'_> {
    // verus-boundary 31f4ec05e66715f304c99768bb3d6b2d214e57b6650ed47a6b974b5f27a8577b Report the ordered SSA length before either side of a relation is read.
    fn node_count(&self) -> usize { self.nodes.ordered.len() }

    // verus-boundary aa8fb7e84bbd3ba2432b541122e76d94df4cb5a0c363beb1bec523c2fd0c9710 Reset the binding cursor and retry flag and report the original body length.
    fn begin_relation(&mut self, end: usize) -> usize {
        self.token = end;
        self.retry = false;
        self.nodes.body_len
    }
}

struct Reading<'env> {
    names: Symbols<Value>,
    bindings: Bindings<'env>,
    scope: Scope<'env>,
}

impl<'src: 'env, 'env> column::BodyHost<'src> for Reading<'env> {
    type Block = Bindings<'env>;
    type Storage = (Scope<'env>, &'env Types, &'env RefCell<Checks>, usize);

    // verus-boundary a5038e1521ea6010a1ed98ed34283a5160bb91ac3838819a71fc08b21479901d Lend the declaration environment to the checked signature and allocate a fresh node store.
    fn begin(store: Self::Storage, names: Symbols<Value>,
        binding: Option<(&'src [u8],u64)>, bits: u16, pair: bool) -> Self
    {
        let (scope, types, checks, node_base) = store;
        let context = Context {
            eval: column::EvalScope { prior: None, binding, width: bits, types, pair, mode: 0 },
            node_base, checks,
        };
        let bindings = Bindings { context, nodes: Nodes::new(), token: 0, retry: false };
        Self { names, bindings, scope }
    }

    // verus-boundary 9f800022ecda902499a4cb8ae6e746efbd2b8eaff937397b135451b51a66a199 Return the node store and recorded checks for this definition.
    fn finish(self) -> (Vec<Node>, Checks) {
        (self.bindings.nodes.ordered, self.bindings.context.checks.replace(column::empty_checks()))
    }

    // verus-boundary f2321812218eade661e7dc4e999e0e95c6433ee28d015dffc8d11408e7437c0b Supply the current parameter scope to the selected predicate and propagate lane-width use.
    fn predicate(&mut self, at: &mut column::Cursor<'src>, used: &mut bool, _guard: bool) -> Result<column::ClauseRows> {
        at.conditions(&self.names, &mut self.bindings, 0, &[], used)
    }

    // verus-boundary 3428ca636fd666fe084bdb8e2c199d6336b3eeb77683adf3c3eb55f94f837efe Borrow the ordered predicate nodes produced by the current read.
    fn predicate_nodes(&self) -> &[Node] { &self.bindings.nodes.ordered }

    // verus-boundary 06fa91e2d974158968388658af3a23b74582e50e226814844d5783d65fd7f7fa Record the actual body length and transfer the original formal parameter table.
    fn seal(&mut self, size: usize) -> Symbols<Value> {
        self.bindings.nodes.body_len = size;
        std::mem::replace(&mut self.names, column::symbols())
    }

    // verus-boundary fef96d9a361390a4dfa7a438cacb1b3d1c489cfa5efa9d4d71922fc85c520608 Transfer the formal table and the selected SSA store without copying parameter values.
    fn take_block(&mut self, detached: bool) -> (Symbols<Value>, Self::Block) {
        let empty = Bindings { context: self.bindings.context, nodes: Nodes::new(), token: 0, retry: false };
        let block = if detached { empty } else { std::mem::replace(&mut self.bindings, empty) };
        (std::mem::replace(&mut self.names, column::symbols()), block)
    }

    // verus-boundary c152fe7565570f669270c79dc1c5c27996e9c6c25dcb1ceeba2bfdb7f54c606a Supply the signature, types and call scope before applying the generated block policy.
    fn block_scope(&self) -> column::EvalScope<'_> {
        column::EvalScope { prior: Some(self.scope), ..self.bindings.context.eval }
    }

    // verus-boundary 0094888ced0d982c57897fce0261f7943b34cc75230ab3c515e01e2e2aa1294c Restore the formal table and shared node store and report the observed node count.
    fn restore_block(&mut self, names: Symbols<Value>, block: Self::Block, detached: bool) -> usize {
        let count = block.nodes.ordered.len();
        self.names = names;
        if !detached { self.bindings = block; }
        count
    }

    // verus-boundary bd17cdf00f9321eba853a7e90dd0ffd7811ff1ed755ddebce5edb9fbf9ee4c05 Format the first statement failure at the actual cursor.
    fn block_error(at: &column::Cursor<'src>, e: column::StatementError<'_>) -> String {
        use column::StatementError::*;
        match e {
            Mark(mark, got) => format!("PARSE_ERROR: expected {}, got {got:?}", spelling(1, mark as usize)),
            Eof => "PARSE_ERROR: unexpected end of file".into(),
            Invalid(name) => format!("PARSE_ERROR: invalid identifier {name}"),
            Shadow(name) => format!("TYPE_ERROR: cannot shadow width parameter {name}"),
            Reassignment => "TYPE_ERROR: reassignment".into(),
            Loop => "PROOF_GAP: loop must be the first statement of a scalar function".into(),
            Expression(e) => at.expr_error(e),
        }
    }
}

impl<'src> column::ContractHost<'src> for Reading<'_> {
    // verus-boundary 8f9480af974c92c6a87503eb6673f38c5b746e5fc70b47ff32a946d409474477 Evaluate one requested clause in its supplied scope and report the actual length of the selected store.
    fn clause(&mut self, request: column::ContractRead, at: &mut column::Cursor<'src>,
        names: &Symbols<Value>, guard: &[Bound],
    ) -> Result<(column::ClauseRows, usize)> {
        let column::ContractRead { calls, mode, detached, views } = request;
        let mut isolated;
        let host = if detached {
            isolated = Bindings { context: self.bindings.context, nodes: Nodes::new(), token: 0, retry: false };
            &mut isolated
        } else {
            &mut self.bindings
        };
        host.context.eval.prior = calls.then_some(self.scope);
        host.context.eval.mode = mode;
        if views { host.nodes.words = WordCache::Pending; }
        // Postconditions cannot establish use of the signature's width.
        let conditions = at.conditions(names, host, mode, guard, &mut false);
        host.nodes.words = WordCache::Off;
        conditions.map(|rows| (rows, host.nodes.ordered.len()))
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

impl column::CallHost for Bindings<'_> {
    // verus-boundary 229c8065c44d7e651a095b64f783ccc9c80d17f9a595ac9039f938a7cec952d5 Record each substituted node and return the caller's actual SSA binding.
    fn intern(&mut self, node: Node) -> std::result::Result<Atom, column::InlineError> {
        self.context.intern(&mut self.nodes, node, self.token, false, None).map_err(column::InlineError::Host)
    }

    // verus-boundary 934254bbeda531cc7cb8f7f125adcb2b13e0ade630a9eb0c9a693e4808d75de0 Submit bounds in arrival order and keep the first reason for each key.
    fn submit(&mut self, (key, reason): (Bound, Option<column::Origin>)) -> std::result::Result<(), column::InlineError> {
        self.context.obligation(column::Local::Call((key,reason)), self.token)
            .map_err(column::InlineError::Host)
    }
}

impl column::EvalHost for Bindings<'_> {
    // verus-boundary 1d65bcd30de2959168921b9024bfd70e96633e08588fe360390e001de1dabf2d Reset the token and projection retry flag before binding a node.
    fn begin(&mut self, token: usize) {
        self.token = token;
        self.retry = false;
    }

    // verus-boundary f43b8784ed3870479fb26852255dbeabd80d1020d2fcd97e0bd71d3e27e97e22 Lend the current mode, body lengths, index and equivalences to one selection.
    fn take_views(&mut self) -> (u64,usize,usize,&column::NodeIndex,column::Projections) {
        let nodes = &mut self.nodes;
        let views = std::mem::replace(&mut nodes.projections,column::projections());
        (self.context.eval.mode,nodes.body_len,nodes.ordered.len(),&nodes.index,views)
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

    // verus-boundary 19742fb87cd084138ce85dc9f1afd372c790f3731be426daacb2b2544151611d Format the evaluator's first error at the current token without advancing the cursor.
    fn expr_error(&self, err: column::ReadError<'_, '_>) -> String {
        use column::{ExprError as Error, PrefixError as E, OperandError::*, ReadError};
        match err {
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
        }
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
    // verus-boundary 19e39eb1493bcec6f34b01eebf38b8adfec5a28897cd052cd23dc37cf51c2598 Supply the lexical scope and format the first reported clause error.
    fn conditions(
        &mut self, names: &Symbols<Value>, host: &mut Bindings, mode: u64, guard: &[Bound], used: &mut bool,
    ) -> Result<column::ClauseRows> {
        use column::ClauseError::*;
        host.token = self.position;
        host.retry = false;
        let scope = column::OperandScope { names, env: host.context.eval, lane: None };
        self.clauses(host, used, scope, mode, guard)
            .map_err(|e| match e {
                Header(e) => Self::header_at(self.peek(), e),
                Eof => "PARSE_ERROR: unexpected end of file".into(),
                Unsupported => "PROOF_GAP: unsupported postcondition".into(),
                Shape(code) => Value::pair_error(code),
                Relation(column::RelationError::Computed) => "PROOF_GAP: computed predicate operand".into(),
                Relation(column::RelationError::Host(e)) => e,
                Expression(e) => self.expr_error(e),
                Coverage => "PROOF_GAP: guard coverage".into(),
                Mismatch => "PROOF_GAP: failure guard differs from contract".into(),
                Close => format!("PARSE_ERROR: expected ), got {:?}", self.peek()),
                Depth => "CAPACITY: condition nesting".into(),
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

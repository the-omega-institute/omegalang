//! Typed single-assignment IR. Registers are flattened in index order at elaboration.
use crate::{
    Result,
    column::{self, DeclError, SignatureError, TypeError, Vocabulary},
};
use std::{io::{self, Read}, sync::LazyLock};

pub const SOURCE_BYTES: usize = u16::MAX as usize;
pub const TOKENS: usize = 4096;
pub const SSA_NODES: usize = 4096;
pub const DEPTH: usize = 64;

// verus-boundary d8eaadd55cd6e377a0a0a47e238503a771aa3a3fc0dde7de4ca272925c8aa2bf Read at most one byte beyond the source budget so either consumer can diagnose overflow.
pub(crate) fn read_source(reader: impl Read) -> io::Result<Vec<u8>> {
    let mut source = Vec::new();
    reader.take(SOURCE_BYTES as u64 + 1).read_to_end(&mut source)?;
    Ok(source)
}

// verus-boundary 4de6cd8d015d5269927cd296affa7859932ebf64669d3c88ecca0349ec3c37e7 Use the generated source capacity decision before borrowing valid UTF-8.
pub(crate) fn source_text(source: &[u8]) -> Result<&str> {
    if column::cursor(source.len(), 0, 0) == 0 {
        return Err(scan_error(column::ScanError::Source));
    }
    std::str::from_utf8(source)
        .map_err(|e| format!("PARSE_ERROR: UTF-8 at byte {}", e.valid_up_to()))
}

pub use crate::column::{Atom, Countdown, Node, Op, Type, Value};
pub type Bound = (Atom, Atom);

pub(crate) static WORDS: LazyLock<Vocabulary> =
    LazyLock::new(|| column::grammar().expect("invalid generated grammar"));

// verus-boundary 82ffd4561cdc5c5752bb68d6c2f58b7103361cf0ac0332229ba95d7dbc73600a Decode a spelling for diagnostics from the same entry used by the lexer.
fn spelling(table: usize, mark: usize) -> &'static str {
    std::str::from_utf8(WORDS.word(table, mark)).expect("invalid grammar bytes")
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

pub(crate) use column::Checks;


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

#[derive(Clone, Copy)]
pub(crate) struct Messages;

impl column::Diagnostics for Messages {
    // verus-boundary ca7b1619fe3381f2b8ac8e0a22c8a442b02b97d8342d402f34e7fa9018a426d5 Format the scanner failure at its source offset.
    fn scan_error(e: column::ScanError) -> String { scan_error(e) }

    // verus-boundary 9bdaad448ca59b32c69335b4de2d9750a2c98c4bee8b19b13508cdc1d869fda4 Format the declaration error selected by the checked stream.
    fn stream_error(e: column::StreamError<'_>) -> String {
        use column::StreamError::*;
        match e {
            Grammar(e) => declaration_error(e),
            Signature(e, word) => column::Cursor::signature_error(word, e),
            Duplicate => "TYPE_ERROR: duplicate type".into(),
            Body(e) => e,
            Receipt => "PROOF_GAP: source stage receipt does not match scanned input".into(),
        }
    }

    // verus-boundary 9d1d8d4cfdfb80907b645ff38b87e0d08e94b692610f9b824b2427b8cf11bff3 Format the reported function error with its instance width and cursor.
    fn body_error(before: &column::Cursor<'_>, after: &column::Cursor<'_>,
        error: column::DefinitionError<'_>, key: &str, width: Option<u64>) -> String
    {
        let e = match error {
            column::DefinitionError::Header(e) => column::Cursor::header_at(after.peek(), e),
            column::DefinitionError::Body(state, e) => match e {
                column::ContractError::Mark(code, got) =>
                    format!("PARSE_ERROR: expected {}, got {got:?}", spelling(1, code as usize)),
                column::ContractError::Return(reason) => return_error(reason),
                column::ContractError::Loop(reason) => column::Cursor::loop_error(state, reason),
                column::ContractError::Host(message) => message,
            },
        };
        match width {
            Some(w) => format!("{e} ({} {key}={w})", before.peek()),
            None => e,
        }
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

    // verus-boundary 6a5dae9ff269cceefc85230b3d1927cb0c9f61841ea49b65a71ec3278b1fa1af Format capacity at the reported token.
    fn full(at: column::Full, token: usize) -> String {
        match at {
            column::Full::Nodes => format!("CAPACITY: SSA node {SSA_NODES} at token {token}"),
            column::Full::Bounds => format!("CAPACITY: local bounds at token {token}"),
        }
    }

    // verus-boundary a759b702d38f9a80378728553e9e1b51088500f22ceaba9c2a15b60987525571 Format the first statement failure at the actual cursor.
    fn block_error(at: &column::Cursor<'_>, e: column::StatementError<'_>) -> String {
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

    // verus-boundary ed9ae62544ac42970e7234c8fbc12df7fd42e283ec4830db0919faa88c932272 Format the first clause error at the actual source position.
    fn clause_error(at: &column::Cursor<'_>, e: column::ClauseError<'_>) -> String {
        use column::ClauseError::*;
        match e {
            Header(e) => column::Cursor::header_at(at.peek(), e),
            Eof => "PARSE_ERROR: unexpected end of file".into(),
            Unsupported => "PROOF_GAP: unsupported postcondition".into(),
            Shape(code) => Value::pair_error(code),
            Relation(column::RelationError::Computed) => "PROOF_GAP: computed predicate operand".into(),
            Relation(column::RelationError::Host(e)) => e,
            Expression(e) => at.expr_error(e),
            Coverage => "PROOF_GAP: guard coverage".into(),
            Mismatch => "PROOF_GAP: failure guard differs from contract".into(),
            Close => format!("PARSE_ERROR: expected ), got {:?}", at.peek()),
            Depth => "CAPACITY: condition nesting".into(),
        }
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

impl<'a> column::Cursor<'a> {
    // verus-boundary dfb980dc6030ccf1575d52006ed3940aeadcf3d230c9a9e934fda17498680d0d Read the next .omega token without consuming it.
    fn peek(&self) -> &'a str {
        self.tokens.first().map_or("", |t| t.raw)
    }
    // verus-boundary f43fd037a6f9250e8ddd4f2040b50b218c9a8752b82089b967e995a8cba04953 Render the first rejected signature field or type using its original token.
    fn signature_error(word: &str, e: SignatureError<'_>) -> String {
        match e {
            SignatureError::Mark(n, got) => format!("PARSE_ERROR: expected {}, got {got:?}", spelling(0, n as usize)),
            SignatureError::Identifier(s) => format!("PARSE_ERROR: invalid identifier {s}"),
            SignatureError::Shadow(s) => format!("TYPE_ERROR: cannot shadow width parameter {s}"),
            SignatureError::Unknown => "TYPE_ERROR: unknown type".into(),
            SignatureError::Duplicate => "TYPE_ERROR: duplicate parameter".into(),
            SignatureError::Continuation => "PARSE_ERROR: expected another parameter or a return type".into(),
            SignatureError::Receipt => "PROOF_GAP: incomplete header read".into(),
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

// verus-boundary 9dd8b2d5e9a3c2557f32504969d5427f7d7f26788e454e04dcd4aa95720fe298 Pass the source, registered vocabulary and diagnostic formatter to the checked front end.
pub fn parse(src: &str) -> Result<Vec<Function>> {
    column::compile_source(src,&WORDS,Messages)
}

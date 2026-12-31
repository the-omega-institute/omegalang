# OmegaLang

[中文说明](README.zh-CN.md) · [Architecture guide (中文)](docs/ARCHITECTURE.zh-CN.md) · [Roadmap](https://github.com/the-omega-institute/omegamm0/issues/8)

The compiler accepts a finite subset of `.omega`. It elaborates the source once into ordered scalar SSA nodes. A `Reg[K]` expands to K lanes (1 through 64). The same nodes drive the mathematical reference evaluator, checked Rust output, and a concrete MM1 trace. See [two functions](examples/workspace.omega) and [guarded transfer](examples/fire.omega).

The production lexer calls `advance` in [tokens.omega](bootstrap/tokens.omega).
It combines three bytes of lookahead with the scanner state. One call
returns the next mode, byte cursor, token start and event. At a word
boundary the scanner emits the word without consuming its delimiter.
At EOF a pending word is emitted once and a comment ends immediately.
The generated rules classify Unicode whitespace and check spans, the
65,535-byte source limit and the 4,096-token limit. Only emitted
parentheses and brackets count toward the nesting limit of 64.
Opening a 65th level reports the delimiter's byte offset.

[Scanner rules](bootstrap/scanner.omega) choose a scalar window, an
eight-byte ASCII block or one quoted byte. They also specify how many
bytes are readable at the current position. Rust copies those bytes
into a zero-padded buffer, and Verus checks each byte against the source.
[Token delivery](bootstrap/control.omega) admits the completed span and
sets the exact next cursor and depth, or ends the stream when no token remains.

[Text rules](bootstrap/text.omega) read the first scalar and its width
from a four-byte source window. For example, the scanner skips three
bytes for the space U+3000 before reporting the next invalid symbol.
Inside quotes the rules recognize escapes and hexadecimal digits,
validate UTF-16 surrogate pairs and emit the shortest UTF-8 encoding.
The 128-byte limit admits 32 four-byte characters. One more byte causes
an error at the opening quote. Each token borrows its source spelling.
A string also holds its decoded bytes, so `byte` reads them directly.

## Bit widths

Use `type Byte = Nat[8]` for an eight-bit alias. `U64`, `Nat` and `Reg` are built-in type names. Declaring an alias with any of those names is an error, even when unused.

[The type-read plan](bootstrap/layout.omega) matches the complete built-in
name and drives every later token read through the same request loop.
For example, `Nat` needs just the brackets. `Reg` also checks for a
closing bracket after an optional second argument. The plan returns the
exact token offset for each request, then the type form and consumed span.
`U64` consumes one token. Both `Nat[B]` and `Reg[B]` consume four.
In `Reg[B]`, B counts lanes of 64 bits each. Only a width such as B in
`Nat[B]` or the six-token `Reg[2,B]` counts as using the instance width.

The Rust cursor reads only the mark, alias identity or number that Omega
requests. Omega requests each mark after the previous one passes. A sized
register checks the closing bracket before requesting its arguments.
Then it reads the lane count and asks for the width if the count is a
valid number. For example, `Reg[Bad,8]` reports the literal error without
reading the width. A built-in type does not request alias identity.
The storage rule returns the dimensions and the cursor advance together.
An invalid extent returns a rejection with zero advance.

[The declaration rule](bootstrap/decl.omega) selects the width table slot.
The parser uses that slot both to detect a duplicate and to record an accepted
width. For example, `8,08` repeats width 8. Zero and 4097 have no slot.

The cursor reads the original tokens at the offsets selected by Omega.
The [number rule](bootstrap/decl.omega) keeps the source of each value.
With `B=2`, `Reg[B,02]` and `Reg[2,B]` occupy the same space. Only the
second uses the binding for its width. [Omega](bootstrap/layout.omega)
applies the defaults of one slot and 64 bits at omitted positions, records
whether the width used the binding, and returns an alias to resolve, the
checked storage dimensions, or the first error. Storage is computed after
the number reads succeed. For example, `Reg[0,bad]` reports the invalid number and
`Reg[0,8]` reports the invalid lane count. The cursor advances only
when the rule accepts a type.

[Verus](src/syntax.rs) checks argument selection, defaults, width use,
storage layout and the exact suffix left by each read. [Rust](src/front.rs)
provides the current binding and the module's alias table. Verus checks
the lookup against the complete spelling. The proof assumes correctly
classified tokens, a bounded cursor and a valid table of input types.
Malformed type syntax takes precedence over numeric errors.

A scalar `Nat[B]` has 1 to 4096 bits, subject to the SSA and circuit
limits. Wider than 64 bits, its arguments and witnesses use an array of
64-bit words, least significant first. For example, adding 1 to
`[18446744073709551615, 0]` in `Nat[128]` produces `[0, 1]`. Index
individual words as `x[0]`, `x[1]`. Addition and subtraction propagate
carry and borrow. A flag leaving the last word or a nonzero bit above
B fails the check, even in a discarded expression. Input filters
require the unused high bits to be zero.

Whole-value equality checks every word. In `select(x <= y, x, y)`,
the highest differing word decides which scalar is smaller. The test
also accepts `==`. Comparison width and result width are independent.
Numeric literals fit in one word and are zero-extended when paired with
a wide scalar. Both `requires` and `if` accept whole scalar comparisons
using `<=` and `>=`. For example, `x >= y` tests the last borrow of
`x - y` before any body arithmetic executes. The same borrow can justify
the subtraction in the success branch. Indexed bounds such as
`x[1] <= 0` still compare a single word. Conditions use input values
or literals. A register comparison checks every lane independently.

For example, with the low word first, `[0,1]` exceeds `[2^64-1,0]`.
The low word borrows in the subtraction, and the higher word pays it
back. Equal higher words preserve the lower comparison.
The [comparison rule](bootstrap/body.omega) advances the word cursor and
stops at its end before Rust reads either operand. Given both operand tags,
the same rule selects their order and requests a direct bound, an equality
or a borrow binding. For the last wide word it requests a bound on the
borrow just returned by the binding. A binding failure stops before that
request. Arithmetic operands,
predicate inputs and both the test and result arms of `select` use
[limb_source](bootstrap/expr.omega). Only an unsized scalar literal can
be extended with zeros. A missing word of a typed value is an error.

[Verus](src/syntax.rs) checks the entire comparison loop. It preserves
prior conditions and appends each ordered lane, each resolved equation
or a single bound on the last borrow. Given zero and the per-node
[limb](src/limits.rs) semantics, `whole_order` proves that the last
borrow is zero exactly when the complete unsigned values are ordered.
The Rust host supplies the actual SSA bindings and resolves projections
and eligible sums. The loop proof covers the arguments to those requests
and the use of their returned values.

For a `Nat[128]` return type, `return 7;` binds `result` to the two
words `[7,0]`. The same rule applies to function arguments, fallback
values and the initial value and every update of a `fold`. Equality
checks the high words too. A typed `U64` cannot fill a wider argument,
and a scalar cannot fill a register. For `x:Nat[8]`, even the comparison
`x <= 256` is a type error.

For `ensures result == 0` with `return x - x;`, the generated
[`sub_zero`](bootstrap/expr.omega) rule checks the operand identities.
[Verus](src/syntax.rs) proves that subtracting equal words gives an exact
zero when the incoming borrow is zero. [Rust](src/proof.rs) follows
each borrow to an earlier node until it reaches zero. The original
operations and all intermediate bounds remain in the verification.

Arithmetic, comparisons, both pairs of `select` operands and typed
bindings use the same [binding rule](bootstrap/expr.omega).
Omega uses the word count from [the layout rule](bootstrap/layout.omega)
and requests literal reads for a single value or a pair. The request
identifies the operand, and each literal reply rejects, finishes or
names the next lane. It reports width conflicts first, oversized
literals second and mismatched shapes third. A register constructor keeps the
largest unsized constant until its lane width is known.

For a return of type `Nat[8]`, `255` fits and `256` fails with
`TYPE_ERROR: return shape`. [Omega](bootstrap/operand.omega) selects the
low word width and how many lanes to check. A typed value, a width
conflict or a failed left operand skips the scan. Only an in-range
constant can [advance](bootstrap/layout.omega) the [shared cursor](bootstrap/ssa.omega).
The same cursor visits the missing high words for zero extension.

Adding `[1,0]` to `[18446744073709551615,0]` gives `[0,1]` for
`Nat[128]`. With `Reg[2,64]` the first lane overflows. [Verus](src/syntax.rs)
checks the order of errors, every word of a typed binding and both
operands at any valid position. Each side gets its own storage plan
from Omega. Binding `7` to `Nat[65]` extends the low word to `[7,0]`.
Binding it to `Reg[2,8]` fails because a register needs two lanes.
[Rust](src/front.rs) supplies well-formed declarations and bounded
values, visits the positions in range and stores the SSA nodes.
The live width of the final word still applies to unused results.

For addition and subtraction, the front end gets the
[final word's width](bootstrap/layout.omega) once. At each position,
[`limb_plan`](bootstrap/proof_bits.omega) either stops before reading an operand
or issues one request with the node tag, incoming flag, result slot and
binding width. It requests exactness and any
partial-width check only on the last word.
The initial request uses zero for the first
carry or borrow. Later words read the flag bound on the previous word.
For example, the second word of a 65-bit
subtraction reads the first borrow, checks the last borrow and then
checks that the top word fits one bit. Rust carries out each request
and uses the returned cursor to obtain the next one. A host error
stops the sequence. [Verus](src/syntax.rs) checks
the resulting chain and the order and targets of the final checks.
The [selection output schedule](bootstrap/body.omega) likewise requests
a cached value, a new projection, a width check or an append when needed.
It can append a direct result immediately.
The [comparison rule](bootstrap/body.omega) stops at zero remaining words
or requests the current operands. For wide `x <= y` it reads input words
or constants and requests the high subtraction node (SSA tag 5) of
`y - x`. A computed operand stops the comparison at that word. The rule
supplies both operand slots and the incoming borrow slot. It starts with
zero and asks for a bound on the last borrow. For `x >= y` the inputs swap.
Only a 64-bit
scalar equality starting at the original body boundary can try sum regrouping.

[Omega](bootstrap/vocabulary.omega) classifies the first token. One
[reduction](bootstrap/expr.omega) then selects the action, comparison
flag and cursor movement. In `x-7-3`, the first subtraction executes
before the second minus is consumed. A wrong separator stays in place.
A valid separator is consumed even when the comparison then rejects
a register. The outer expression leaves its delimiter in place. Groups and `select`

consume their own separators. Verus checks the cursor against the token marks.

The proof of `Pair::arithmetic` covers the entire sequence of requests.
Independent lanes bind at their own width. Each wide pair reads the same
incoming bit, binds the low word first and passes the returned high bit to
the next pair. Only low words enter the result. The final flag must be zero,
then any partial word must fit. Adding one to `[18446744073709551615,1]`
at 65 bits fails the second check. Given the zero constant and the
per-node semantics of [limb](src/limits.rs), `whole_arithmetic` proves
the whole-number equation by induction. A failed binding or check ends
the loop with that error and no further requests. Rust looks up complete keys,
binds the actual atoms and supplies the operator position.

[Validation](bootstrap/validation.omega) rejects more than 4096 nodes first,
then a mismatched witness length, before Rust allocates the input ranges.
Sampling, validation and the countdown circuit use the same initial ranges.
Rust passes the complete normalized interval to Omega. For a countdown
starting in `[0,64]`, the witness `1` fits an invariant of `x <= 63`,
but the upper endpoint `64` violates it. Omega rejects the loop before
emission. The same endpoint must also fit the input limit of 1024.
Omega selects a known input, a literal or the full word range. Verus proves
that propagating the premises preserves every input satisfying them.
For example, a tick of 255 can still take the fallback when the last tick is
250. Only the success branch can use the guard to bound the tick by 250.

Omega checks countdown bounds and schedules six passes. Each instruction
selects the operation, source, node interval and number of visible guards.
The success pass reads the function's postconditions and may derive zero.
The fallback pass reads its own equalities and requires identical operands.
For example, equal balances and costs can hide a wrong fallback in the
witness. A balance of `[3,2]` against costs of `[1,3]` exposes it. Returning
the balance cannot satisfy a claim to return the costs. Both passes run
when their tables are present, regardless of the branch the witness takes.
The predicate sees no guards. Guard refinement can still narrow the inputs
of a local check when there are no body nodes left.

Inlining, range checks, proof traces and circuit wiring use the same
[Omega rule](bootstrap/ssa.omega) `node_step` to visit operands in order
and stop before padding. For example, calling `smaller(y,x)` swaps the
arguments of `smaller(a,b)`. Inlining must turn `select(a<=b,a,b)` into
`select(y<=x,y,x)`. Swapping only the comparison would return 7 for
`x=3,y=7`. The [regression test](tests/behavior.rs) checks the trace,
interpreter and circuit for every pair of decimal digits.

[parts](bootstrap/ssa.omega) gives the operand count for inlining, validation
and wiring. Exact arithmetic reads two operands. A limb also reads the
incoming bit. A selection reads all four. A predicate can compute only a
borrow. The circuit checks every requested source before adding a gate.
[circuit_node](bootstrap/ssa.omega) supplies the operand and carry slots,
then requests the lane result, a gated arithmetic fault, or a projection
from two specified branch slots. The choice record uses those same slots.
An invalid predicate stops before any wire lookup.
[Verus](src/backend.rs) relates each wire to the original operand and checks
the result, incoming bit, fault and selection against the node. Rust supplies
the ordered node, input count and earlier wire rows.

The same [parts](bootstrap/ssa.omega) result tells the interval checker
whether to add or subtract and whether to return the exact word, the low
word or the outgoing bit. The checker passes the ordered operands straight
to the [word rule](bootstrap/word.omega). Verus reads the original node
independently and checks the result or error at the call and the intervals
kept after each node. For example, the low word of `7 - 7 - 1` is
`u64::MAX`. A bound of 7 for the first operand alone cannot bound that
result. A guard that rules out the borrow can justify the bound on the
success path only when it covers the same words and incoming bit.
[borrow_match](bootstrap/rewrite.omega) requires an outgoing borrow with
a literal zero ceiling. It compares both operands in order and the incoming
bit, keeping each source tag and full value. A guard for `x >= y` cannot
justify the width of `y-x`.

After the operands are read, [one range plan](bootstrap/interval.omega)
requests a selection bound, arithmetic, or evidence. For exact subtraction,
it checks full operand identities first. A direct match needs no table.
A temporary operand may request its representative. If the representatives
differ, an earlier sum can supply the remaining summand, as in `(x+y)-y`.
A miss requests order evidence. Addition can go straight to arithmetic.
[The source rule](bootstrap/word.omega) rejects undeclared inputs and
references to future definitions before any of these requests. Verus also
checks intervals and the source and offset used by a choice.

[Verus](src/backend.rs) checks the six pass slots, the segment cursors,
access to prior intervals, and the index and error code on a rejected
node. Omega sets the guard visibility and selects cancellation, recovery
of a summand or ordinary arithmetic. [The zero evidence plan](bootstrap/interval.omega)
prefers a direct reason. An equal pair of limb operands still needs a
zero incoming borrow, so it follows that source before testing its value.
Otherwise the plan requests representatives, follows an earlier definition,
or compares both representatives for an exact subtraction. Verus checks
that descent only reads earlier definitions and that every successful
claim denotes zero under the original node and representative semantics.
[Rust](src/proof.rs) supplies the bounded SSA,
initial input intervals and ordered checks, then formats the diagnostic.

[Omega](bootstrap/validation.omega) requests one validation pass at a time.
Each request selects the operation, source table and node span. A vacant
pass returns success without reading a table. Rust reports the result,
including the row index and diagnostic code on failure. Omega advances
after success and keeps the cursor and payload at the first failed reply.
The
[local check rule](bootstrap/validation.omega) reads both original
operands before requesting evidence. Inherited call requirements can
use a transitive order path. Other local bounds use direct evidence.
Verus checks the selected operands and the outcome against the original bound.

Verus checks the selected table against the same definition and records replies for the
proof only and follows the error through trace preparation to the proof
writer for that function. For example, a witness of 1 can evaluate
`select(x<=1,x,1)-1`, but x=0 underflows. The writer must reject the
function before emitting its witness. This relies on Rust supplying the
original tables. It does not establish the semantics of every accepted function.

[obligation](bootstrap/decl.omega) selects the local width mask, index
limit or final carry or borrow check. A full word needs no width check.
[register](bootstrap/validation.omega) determines when a new or repeated
bound fits and computes the shortest node prefix covering both operands.
[Omega](bootstrap/terminal.omega) compares both operands by kind and full
value, then selects the next search interval. Only 16-bit indices move
during insertion. Verus checks the order, first origin, capacity and
shortest retained prefix. A full table accepts duplicate checks.
For example, if a call and a subtraction need the same borrow check,
the first origin determines the diagnostic and whether validation can
use a chain of premises. Rust supplies the operands and reports capacity
at the original operator. Inlining, validation, Rust output, proof rows
and circuits read the same ordered records.

[SSA rules](bootstrap/ssa.omega) choose the next result slot, stop on the
first miss, and allow a scalar retry using proven pairs. With two slots,
if only the first matches, its equivalence remains available but the
partial result is discarded. Rust reads the actual keys and stores the
pairs. Verus checks the loop and the returned slots against the index.

[bind_ssa](src/syntax.rs) uses the action and slot returned by `intern`.
An exact hit precedes a lookup in the frozen body or a new insertion.
With a full table an existing sum still binds its original
slot and retains its width check. [Omega](bootstrap/ssa.omega) probes a
selection only on retry. The [view rule](bootstrap/terminal.omega)
accepts the first matching key, advances to the next available alternative
on a miss, or ends the search when no alternative remains. Rust reads the
index and borrows the slot selected by that rule. The proof assumes the
supplied projections agree under evaluation and the index describes the
current ordered nodes.

An inlined check inherits its diagnostic. A bare premise becomes a call
check. Rust looks up the exact pair of operands. Given that lookup,
[Omega](bootstrap/validation.omega) keeps the first diagnostic even at
4,096 entries and rejects a new pair at capacity. Only insertion can
extend the prefix of nodes required by the checks.

[predicate_step](bootstrap/decl.omega) admits only the high subtraction
outputs used for comparisons. The guard continues at the end of the
preconditions. Verus checks the scan and preservation of that
prefix. The parser starts the fallback with an empty node table.
The return check rejects a computed fallback even when the successful
branch already computed the same expression.
[Omega](bootstrap/wiring.omega) selects all fallback lanes for this
check and skips ordinary returns. The [shared cursor](bootstrap/ssa.omega)
also visits narrow inputs and searches the explicit preconditions for
their exact bounds. For `x:Nat[8]`, `255<=x` still needs `x<=255`.

The [Omega operand rule](bootstrap/vocabulary.omega) requests only the
token marks, width lookup and separator comparison needed for the current
lexical class and caller context. It chooses the prefix and its length together. A bound
width wins first. `select(x`, `byte(x` and `fold(i in` consume the opening
parenthesis with the name. `fold(x)` can still call a function. In
`m::select(x`, the [path rule](bootstrap/terminal.omega) requests each name
and then its separator. The closing reply sets the call's consumed span and
the end of the module prefix. `select +` reads a name. Rust supplies the
requested tokens, borrows that prefix and commits the span once.

The [literal rule](bootstrap/statement.omega) requests the left token first.
Only a valid left operand and a complete shift request the count at offset
2. Each request carries its next stage. A successful literal returns the
exact number of tokens to consume. The [number rule](bootstrap/decl.omega)
returns an exact width binding before requesting decimal input. The linked
[resolution rule](bootstrap/control.omega) selects the phase receiving
each lookup reply, both for numbers and for qualified calls. With `B=2`, both operands of `B << B`
come from the binding and the expression gives 8. The layout rules reject
counts above 63 and check the value against the mask for the bits that will
remain. For example, shifting by 1 accepts values up to `2^63-1`.
The host reads the requested token and applies the machine shift after both checks pass.

[Verus](src/syntax.rs) checks the successful cursor advance, the complete
path and export name, the first rejected component, projections and shifted
literals against the tokens.
A rejected prefix leaves the cursor unchanged. This assumes correct token
marks and the caller's width binding, return shape and fold context.

The [reduction rule](bootstrap/expr.omega) determines when to return from
a group, bind a register lane or advance a `select`. Both comparison
operands must be scalar. The selection consumes both arms in source order.
Each level finishes its pending addition or subtraction before reading the
next operator. Thus `20-(7-3)-2` yields 14 and `20-7-3-2` yields 8.
The linked [expression schedule](bootstrap/control.omega) selects whether to
fetch an operand, run a reduction, return a value or lower a request. On a
fold restart, Rust copies between the two cursor slots selected by Omega.
[unwind](bootstrap/terminal.omega) decides whether to return to the parent
from the last token consumed by this step. Computing `7-3` consumes no
token. Only the following step consumes `)` and returns 4 to the outer
subtraction. A fold consumes its closing `)` on each update and returns
only on the last one. A register ends at `]`. The
[lane plan](bootstrap/operand.omega) reads the operand's type and source
and returns the separator, inferred width, largest unsized literal and
next action. It checks the shape and lane width before the separator,
rejects a comma at lane 64, and checks the largest unsized literal only
when the bracket closes. Rust consumes the selected token and stores the lane.

[Verus](src/syntax.rs) relates the stack of saved operands to all enclosing
frames. Each selection owns zero to three operands. Reducing it takes the
innermost three in order and appends the false arm. Only the root can
return with both stacks empty.

Function arguments, `byte` indices, fold seeds and updates share one
expression loop. A call frame holds the callee, formal types, argument
schedule and words bound so far. A fold frame holds its type, extent and
position. [Call steps](bootstrap/operand.omega) select the next item, while
[fold steps](bootstrap/terminal.omega) advance the round. For
`take(fold(i in 0..4,n:U64=x=>n+take(i,0)),3)`, each inner call returns
to the fold. After index 3 the outer call resumes at its second argument.

For each item, Omega returns a zero-based position and the next cursor
separately. A suspended call keeps the position until its argument returns.
In `pick(i,wrap(i,values))`, the inner result binds to parameter 1 of
`pick` even after the cursor has advanced to 2. Witness names, types and
values use the same position. A reverse walk counts positions down while
the cursor advances. A standalone walk ends at a zero next cursor. A call
ends on an explicit stop event.

[Omega](bootstrap/expr.omega) checks each argument before the next
separator and checks the seed and updates against the fold type. Given
`pair(a:Nat[128],b:U64)`, the call `pair(7,9)` binds `[7,0,9]`. The
unsized literal fills the low word and the high word is zero. A typed
`U64` in the first position fails even if its value is 7.

[Verus](src/syntax.rs) checks that each argument preserves the previous
words, appends the right words in order and closes at the exact total
width. The first argument starts at the current cursor. Later arguments
consume a comma and the last one consumes the closing parenthesis.
For `byte(x,"abc")`, [text_end](bootstrap/operand.omega) checks the index
shape, comma, decoded text and closing parenthesis in that order. Each
request supplies the position to read.
Verus checks the slice and the three consumed tokens. A bad suffix
leaves the cursor in place and identifies the first failing slot.

[frame](bootstrap/terminal.omega) selects the next stack state from the
opening tokens. A group, selection or byte lookup starts with no register
buffer. A register literal starts with an empty buffer. Rust supplies the
token marks and stores the frames. Verus checks the request against the
tokens and the saved stack.

The [expression stack](src/syntax.rs) reads the operand head and suffix
together. It uses the [Omega rules](bootstrap/operand.omega) to distinguish
a call, a whole value, a lane and a subscript. Verus checks the consumed
tokens, operand sources, saved stack prefix and operand order. One loop
uses [reduction](bootstrap/expr.omega) to read an operand, apply
pending arithmetic, or check a delimiter. It also supplies the absolute
token position after the step. For `x + (y - z)`, the outer
addition must wait for the grouped value. [Omega](bootstrap/statement.omega)
assigns the current value and requests the saved values in turn. Rust
moves them from the stack. The pair schedule requests the comparison before
the two alternatives. Verus checks each source,
destination and untouched stack prefix. Without reading tokens or advancing a fold,
each step requests an operand, removes a parent or clears a pending
operation at the same depth. Verus checks this progress measure and
assumes the host supplies the actual tokens.

For a nested `select`, [child](bootstrap/body.omega) tells the parser
which state to save and whether the closing comparison uses `<=` or `==`.
For example, `select(3==4,7,0)` must return 0. Losing the comparison
and using `<=` would return 7. [unwind](bootstrap/terminal.omega) uses the
executed action and the register, call, or fold reply to select the next
operation. It can read another operand, deliver the typed value, lower a
request, or install the next fold accumulator. From that continuation,
[exit_scope](bootstrap/decl.omega) selects the change to the frame and
lexical scope. A byte lookup inside a fold closes its own frame. An
intermediate fold update keeps the fold frame active. The final update
restores the parent and releases both local names before the parent
resumes. Verus checks that every successful
closing action restores exactly one parent, only a completed fold
releases the local scope, and the selected operation receives the
matching value or request. Rust supplies the reply and moves its payload.

After the operand lookup, [fetch_reply](bootstrap/operand.omega) decides whether
to read again, install the returned value, open a fold scope, or issue a
lookup or inline request. A call supplies its completion status after
reading its opening. Verus checks that the action receives the matching
typed payload, including a suspended frame when arguments remain.

For a direct read, Verus relates the returned value to the original
tokens and visible bindings, including the current fold index and state.
For `[7,q[1],q[0],q[i]]`, the literal retains its value, the fixed
slots retain their SSA operands and widths, and the dynamic request
retains the table, index and starting token. With `q=[7,7]` the values
alone hide a swapped slot. With `q=[2,5]` and `i=0` the result must be
`[7,5,2,2]`. The proof covers the request up to the table lookup.

When Omega selects return, the loop delivers the ready value without
consuming the next token. Verus tracks its scalar or register shape,
width and ordered SSA operands from the read, completed fold or typed
operation through the handoff. Parentheses preserve this record. Closing
a register appends the last operand to the saved prefix. In
[`xor_site`](bootstrap/rewrite.omega) the first two slots are temporary 7
and parameter 2. Swapping them violates the return contract even when
the words happen to be equal. The proof depends on the typed operation
supplying the correct value. These records are erased before execution.

[Omega](bootstrap/body.omega) routes each request from the evaluator.
Two operands select addition or subtraction. Four select a comparison
and two arms. With no pair, the request carries a table or a call.
A call whose argument and result layout fails to match its schedule
stops before expansion. [Omega](bootstrap/statement.omega) places the current value
and requests each saved operand in turn. The [pair schedule](bootstrap/statement.omega)
waits for the comparison's reply before requesting the arms. Rust moves
and checks the requested operands. Verus checks the saved stack prefix
and that a pair error preserves the first diagnostic and leaves the SSA trace empty.
After successful pairing, only a recorded host error can stop the operation.

Both sides of a comparison take their mode from the same contract scope.
Verus checks the argument width against the active fold declaration
or the enclosing expression, and follows the mode through selection.
A successful contract can reuse a scalar or register choice only while
the body still has its original node count and the lane width is at most
64 bits. Verus checks the operator and both operands of arithmetic and
both arms of each selected lane, including reused results. The proof
relies on the host supplying the right lengths, node index, equivalences
and bindings, and on reads agreeing with the emitted nodes.

[Call resolution](src/syntax.rs) matches the full name and module path
against the visible exports. The [call rule](bootstrap/operand.omega)
rejects a hidden export before checking whether its body loops or has
two exits. Both errors precede argument parsing.

[fold_round](bootstrap/terminal.omega) selects the value diagnostic,
delimiter, next round, cursor copy and continuing frame state together. An invalid seed takes
precedence over a missing `=>`. Writing `i` to a one-bit accumulator
reports round 2 even if the closing `)` is missing. After matching the
delimiter, the host saves the first body cursor, rewinds and replaces the
accumulator, or closes the fold. A new fold starts at zero. A replay
requires the saved count and the previous accumulator index plus one.
Verus checks the binding, cursor direction, and progress. Rust supplies
the typed value, stores the accumulator, and applies the cursor copy.
The stack releases both local names before resuming the outer expression.

[fold_scope](bootstrap/decl.omega) selects the default width and visible
names. The seed uses the declared width and sees only outer names. Each
update sees the index and the previous accumulator too. These two names
borrow their spellings from the source. Value reads and dynamic subscripts
share a lookup over the current accumulator and the read-only outer table.
Verus checks these lookups, the slot limit, successive bindings and scope
exit. The host must supply the same outer bindings throughout an expression.

[range_step](bootstrap/statement.omega) requests the action and mark
for the range header. The first five actions read the index, `in`, `0`, `..`
and the upper bound. A quantifier stops after the sixth action, `=>`.
A fold instead reads a comma, state name, colon, type and equals sign.
For `fold(i in 0..6,ok:U64=1 => ...)` the next token is `1`.
Rust reads the requested field and supplies the actual reply. Omega checks
name conflicts and the extent, chooses which field to bind, and advances
the header only after acceptance. Rust reports the selected first error.
Verus checks the fresh index, zero start, bound in 1..=64 and the quantifier arrow.
For a fold it also checks the distinct state name, its type and width
parameter use, and the exact position after the seed's equals sign.
Using a width as a range bound alone does not declare a lane width.

The expression loop passes the original index and table to one
[evaluator](src/syntax.rs). For `p = [3,5,8]`, reading `p[i]` at 0, 1 and 2
must yield 3, 5 and 8. For `byte(i,"Aπ")` the first four results are 65,
207, 128 and 0. Strings use UTF-8 bytes and return zero past the end.
Registers require an in-range index. The [lookup rule](bootstrap/operand.omega)
rejects invalid table sizes and caps inferred lane widths at 64 bits.
It starts with zero for text or the last lane for a register, then
requests a reverse walk. Each step supplies both the source position and
the next cursor. The
[scanner](bootstrap/scanner.omega) decides whether to consume a witness number.

Verus checks the first index error, the table and index passed to the
evaluator, and the returned word and width. Its argument that the
selection chain reads the requested slot assumes the host binds the
original operands and constants, records the requested SSA nodes and
enforces their local checks.

Arithmetic and selection share a stack. [Omega](bootstrap/statement.omega)
requests one saved position and its destination slot at a time. Rust
moves those values into source order. For
`20-select(x<=4,select(x==4,7,8),9)-2`, the inner selection leaves
the outer comparison and the pending 20 intact. The results for
`x = 3, 4, 5` are 10, 11 and 9.
[Omega](bootstrap/expr.omega) carries the comparison through all three
saves in distinct states for `<=` and `==`. For example, in
[xor_site](bootstrap/rewrite.omega) the inputs `[3,6,3,4,5,6,7]` must
return a zero first lane. Reading `3 == 4` as `3 <= 4` would return 7.
[The pair schedule](bootstrap/statement.omega)
reads slots 0 and 1 for arithmetic. For a selection it first checks slots
0 and 1 at a default width of 64 bits, then slots 2 and 3 at the enclosing
width. In an 8-bit context, `select(256<=1,0,1)` is well typed. Moving
256 into either unsized result arm would exceed the 8-bit limit. Verus
checks the preserved stack prefix, the comparison mode, both pairs and
the first error. Omega selects the host operation and operator. Each
pair reply controls the next request. Rust checks the requested pairs before
looking up a projection or writing any SSA node. The projection proof requires an index over
the original body and sound stored views.

The proof assumes correct token marks, valid name and type tables,
and an aligned export table with the current visibility bounds. Rust supplies the
outer default width and a fresh binding trace per request, retains
the checked projection and retry flag for that request, binds SSA
results and records checks at the operator.

The [argument rule](bootstrap/validation.omega) selects the number of
delimiter tokens to consume, the next formal parameter or the inline
request, and the reply to the expression loop. A width error wins over
a bad separator without consuming the token or adding words. After
acceptance, Rust appends the typed words in order. For a wide literal
`7` passed to `Nat[128]`, the two words are `[7,0]` before the next
argument begins.

Once all arguments are bound, the [layout rule](bootstrap/validation.omega)
checks the flattened word count, nodes, premises, local checks and result
slots. The expression loop substitutes nodes and checks in order and
returns the original slot order to the parent. Verus checks the expansion
and return length. The call frame holds one reference to the selected
definition. Its formal parameters, body, checks and results stay together
even if another function has the same dimensions. Rust still binds the
substituted nodes and records checks in the active environment.

`Reg[K,B]` has 1 to 64 independent lanes of 1 to 64 bits each. Carry
and borrow cannot cross lanes. `U64` and `Reg[K]` use 64 bits per lane.

Construct a register in source order with `[x, x + 1]`. The 1 to 64
elements must be single-word scalars with the same width. Constants must
fit that width. You can bind the value, pass it to a function, or return
it. For example `return [p[1], p[0]];` exchanges two slots. Every
element is evaluated even when the caller reads only the first slot.

For `p: Reg[3,8]`, use `p[axis]` with a named single-word scalar such as
`axis: Nat[8]`. Bind a computed index first with `let axis = x + 1;`.
The body and its result contract can use this form in straight-line
functions and on success. Preconditions, guards and fallback expressions
cannot use it. Literal, width parameter and expanded loop or quantifier
indices still read fixed slots. Multiword scalars keep fixed word indices.

The [index rule](bootstrap/operand.omega) selects the source. Each named
read requires proof of `axis <= K-1`, including unused reads, inlined calls
and singletons. This local check leaves the input filter unchanged.
For three slots the [SSA wiring](bootstrap/wiring.omega) produces
`select(axis<=0,p[0],select(axis<=1,p[1],p[2]))`. It needs at most
`K-1` new selections and retains the checks on all lanes.
The same loop builds `byte(i, text)` with a zero default and one test
per decoded byte. [Verus](src/backend.rs) checks the initial value,
reverse order, binding of each prior result and the sequence of local
checks. Induction gives the requested register lane or the byte at the
index, with zero past the end of the text. This relies on the host
supplying valid operands, interning each requested node faithfully and
enforcing checks, and on constants and selections evaluating as specified.

Arithmetic on typed operands requires matching bit widths. Literals use
the other operand's width, or the declared return width for literal-only
arithmetic. Each active operation must fit, including unused temporary
values. A type limit on a computed value is an obligation, never an
extra assumption on the caller. For example, changing 254 to 255 below
admits an overflowing input.

```text
fn inc(x: Nat[8]) -> Nat[8]
    witness(x=1) requires x <= 254 ensures result == x + 1
{ return x + 1; }
```

[Word rules](bootstrap/word.omega) choose operand slots for direct checks
and order paths. Rust supplies atoms and ranges in SSA order and looks up
the selected pair. For `x - y`, Omega asks for `y <= x`. A callee requiring
`x <= y` keeps that order. Both tests pass at `[3,3]`, but at `[1,2]` only
the call is safe. [Verus](src/backend.rs) checks both directions against
the original operation and local obligation. Omega checks the upper
endpoint of the amount spent against the lower endpoint of the balance. With `5 <= x` and `y <= 5`, the difference `x - y`
is safe. A prior sum such as `y + 1` contributes its own checked upper
bound. Each operand keeps its kind and full value or slot.

Consider subtracting two 65-bit values stored low word first. For both
`[3,1] - [1,1]` and `[0,0] - [1,0]` the high words are equal. The first
result is two. The second would underflow. Rust supplies the upper endpoint
of the incoming borrow range. For a range of `[0,1]`, Omega uses one, so a
direct interval check needs a strict gap. With a known zero borrow, equal
operands can also suffice. If neither check settles the order, Omega can
request a comparison from the premises, then from the active guards.
A low subtraction word may use a matching borrow proved zero. Its
outgoing borrow bit cannot justify itself.
[Verus](src/backend.rs) checks the decision against the upper endpoint.

For a checked single-word sum, `(a+b)-b` inherits the range of `a`.
Omega matches either addend by its complete identity. Both operations
and their width checks stay in the program. This rule excludes wrapping
limbs. When the input bounds alone do not establish the subtraction,
the finite proof uses the fact that each prefix borrow implies the
corresponding carry. [Omega](bootstrap/column.omega) selects each
column's operands, initial flags, next index and three LRAT split pins.
For a debit, the low sum feeds the subtraction. For an order path
`a <= b <= c`, the same loop propagates the borrows of `b-a`, `c-b`
and `c-a`. [Verus](src/backend.rs) checks the actual 64 rows, including
the implication from the third borrow to at least one of the first two.
This assumes the host supplies the right SSA words, preserves the rows
and implements the NAND and complement cache contracts.
L0 checks the resulting LRAT proof against the emitted circuit.

If direct comparisons and intervals do not suffice, Omega selects
single-word subtractions in the body and local call preconditions.
For example, `requires first <= tick` and a successful `tick <= last`
guard justify both `last - first` and a call requiring `first <= last`.
The input filter still tests the original preconditions. With inputs
`(5,7,3)` the guard fails and the fallback remains reachable.

[Word rules](bootstrap/word.omega) select the search target.
[Interval rules](bootstrap/interval.omega) carry the strongest literal
bounds from the premises through the available success guards. Omega
skips the chain as soon as it sees a direct comparison or the upper
bound is at most the lower bound. [Validation rules](bootstrap/validation.omega)
choose whether to read the next outgoing edge, advance to the next queued
input with a fresh edge cursor, or stop. Backtracking follows a parent only
when its queue position is earlier. Rust stores the ordered edges, visited
flags and queue entries.
The direct check and the breadth-first search index use the same
[Omega schedule](bootstrap/scout.omega). It visits premises in order,
then any available success guards. Predicates, loops and
multiword borrows cannot use success guards here. Literals and
temporaries cannot link edges.

[Verus](src/backend.rs) checks cursor bounds, progress through each adjacency
list, both endpoints, strictly decreasing parent positions and the source of
each directed edge in a returned path. The caller supplies the original
function tables.
Tests compare reachability and minimum distance on every four-input
directed graph and check source order on ties. General completeness
and shortest distance remain unproved. The finite proof uses the same
paths to derive borrow relations bit by bit.

[Omega](bootstrap/ssa.omega) schedules one scan of the nodes for exact
sum cancellation. For order proofs it schedules nodes then local checks,
including calls in a body with no arithmetic. Verus checks the selected
sequence with duplicates, the guard slice for success, the adjacent
positions on each path and the wire fields of each bit. Rust supplies
the function tables, tracks previously emitted triples, looks up wires
and appends the rows in order.

The sampler and proof checker share [input bounds](bootstrap/scout.omega).
Each differential batch computes these bounds once from the function's
preconditions. All rows use the same bounds, including fallback cases.
The next function gets its own bounds and continues the same random stream.
For `a <= b`, [Omega](bootstrap/scout.omega) reads both intervals before
writing either one. If `a` spans 5 to 255 and `b` spans 0 to 7, both narrow to
5 through 7. The rule returns the two destination slots and their common
interval. The table length marks a skipped write. Constants have one value.
Borrow temporaries supply no bound. Neither has a writable slot.

The sampler and the checker use the same Omega cursor. It selects premises
before the available guards, skips empty lists and [visits each comparison
in order](bootstrap/ssa.omega). It resets the change flag and starts another
pass only if a value changed and a pass remains. For `a<=b`, `b<=c` and
`c<=250`, the upper bound of `a` first reaches 250 on pass three.
Rust supplies the lists for the phase and stores the values.
[Verus](src/backend.rs) checks the cursor, exact interval writes and their
change flags. It proves that early exit gives the same intervals as one pass
per input word and keeps every admissible input. The sampler independently
checks each concrete row against the premises.

Only preconditions contribute to the initial bounds and predicate nodes.
For example, `5 <= first <= tick` justifies `tick - 5`. With `last <= 250`,
the guard `tick <= last` makes `tick + 5` fit in eight bits on success.
The input `(5,255,250)` still takes the fallback. Omega selects the split
before the success body and its local checks. Conflicting endpoints reject
a draw. For arithmetic, [proof_range](bootstrap/scout.omega) widens a
conflicting parameter interval to the full word range. Constants and saved
SSA results retain their intervals. Verus checks both cases.
Indirect bounds never remove a chain needed for the finite proof.

Rust stores each interval and passes both endpoints in SSA order.
[arithmetic_inputs](bootstrap/word.omega) widens those endpoints and
the incoming carry. The same high endpoint has a high word of one in a
difference and zero in a sum. [arithmetic_range](bootstrap/interval.omega)
selects the error or result interval from these words.
[full_sum](bootstrap/interval.omega) keeps both words of the upper sum,
including carry. [extremes](bootstrap/interval.omega) computes the lower
sum and both differences with a bias of 2^64 on the left operand.
Removing the bias with `clamp` bounds each result to the word range.
The finite proof uses the same lower sum to decide whether a subtraction
needs a cancellation argument. Omega rejects overflow in an exact word
and rejects carry inputs greater than one.
For single words it adds corresponding endpoints and subtracts opposite
endpoints, flooring differences at zero only after proving order.
With `5 <= x` on `Nat[8]`, `x-5` lies in `[0,250]`, so `(x-5)+5` fits
and `(x-5)+6` can overflow. For limbs it bounds the
outgoing bit separately and uses the full word range when a carry or
borrow is possible. [Verus](src/backend.rs) checks the decisions against
integer arithmetic. The independent evaluator still checks unused results.

## Width templates

```text
@instantiate(B = [8,16])
fn<const B: usize> reflect(x: Nat[B], span: Nat[B]) -> Nat[B]
    witness(x=3,span=10)
    requires x <= span
    ensures result == span - x
{
    return span - x;
}
```

The list instantiates `reflect_b8` and `reflect_b16` in that order.
Each has its own Rust entry, witness, MM0 statements and finite proof
when built with `--finite`. A later function in this module can call
`reflect_b8(x,span)` with matching types. An error in any instance
rejects the whole build.

[Declaration rules](bootstrap/decl.omega) select the next token or
declaration action. A new module clears local aliases and starts a new
interval for unqualified calls. Every instance sees only functions that
precede the entire group. Widths are compared numerically,
so `[8,08]` repeats the same width and fails.

The [scanner](bootstrap/scanner.omega) compares fixed words byte by byte and requires both
ends to coincide. For example, `@instantiateX` fails at `instantiateX`.
[Omega](bootstrap/terminal.omega) compares the captured width name.
A mismatch preserves the visible interval. [Verus](src/syntax.rs) checks
the complete spellings, the read and scope decisions, path and list
transitions, width use, instance order and expansion cost.
The cursor reads the declaration head on the actual token slice.
[advance](bootstrap/decl.omega) selects the first error, the binding to
store and the token count to consume. For example, `module compiler::`
needs an identifier, while `module compiler::rewrite` needs a semicolon.
For an alias, Omega requests the type on a private cursor and resumes
at its terminator. Only a matching semicolon commits the whole declaration.
The next group reads the actual export table length. All its instances
use the same starting range. [Omega](bootstrap/statement.omega) requests
each instance's compiled body, charges its actual token span and node
count, then requests export. The export receipt selects the next instance
or advances the source cursor. Rust supplies spelling, identifier and width
facts, stores bindings and runs the cursor loop. Verus checks the exact
path span, the original interval visible to every instance, the repeated
binder and the ordered list of distinct numeric widths against their
source tokens. A rejected head leaves the cursor unchanged.
[Omega](bootstrap/decl.omega) supplies the table operation and the
visible export interval together. Rust applies the operation directly
to the [current namespace](src/syntax.rs). A new `module` replaces the
path and clears the aliases even when the path and export count are
unchanged. A `type` binds the second token to the resolved type. For
example, `type T=Unknown` reports the unknown type before checking for
the semicolon or a duplicate. An error preserves the cursor and the
whole namespace. Verus checks the edits against the consumed tokens and
tracks the path, the start of short-name lookup and every alias in
declaration order. Qualified calls can still reach earlier modules.

[The declaration plan](bootstrap/decl.omega) selects each width and the
next instance. [The commit rule](bootstrap/delivery.omega) chooses the
export action, expansion charge, retained node total and whether the
group is ready to advance the source.
Every instance starts at the same body with the same visible exports.
The host advances by the last instance's measured span after registering
its export successfully.
[The span rule](bootstrap/terminal.omega) subtracts the two source
positions. [The charge rule](bootstrap/delivery.omega) consumes the
extra copy count from its highest bit and supplies both the next state
and the stop action. Three widths charge twice the original span.
Rust passes each state back to the rule. Verus proves that the final
charge equals the measured span times the extra copy count.
For example, width `008` adds the suffix `_b8` to `copy`, so an existing
`copy_b8` prevents publication even in a different module.
[The export-name rule](bootstrap/decl.omega) handles the export outcome
before formatting. It can reject the declaration, keep the plain name,
or request decimal digits and return the suffix layout. The host joins
the selected bytes to the original name.

Verus checks progress, width order, capacity and the complete export key.
The declaration loop and call lookup share one table. Each successful
insertion appends a function and its module path at the same index.
A rejected insertion leaves the previous entries intact.
[compile_source](src/syntax.rs) passes the scanner's tokens directly to
the declaration loop. Each instance reads the same starting cursor with
the previous instances' cumulative node count. Verus compares the exported
function with the assembled one, including the ordered nodes, checks and
results. Only the requested name suffix may change. For example, three
one-node bodies starting at 4093 fill the table. Starting at 4094 rejects
the third instance. The [operand rule](bootstrap/operand.omega) also keeps
the unselected increment in range when a call has reached its last slot.

[Omega](bootstrap/body.omega) specifies the tokens around each expression.
[The statement module](bootstrap/statement.omega) requests one mark or
name lookup at a time. Rust supplies only the requested token or name
status. Omega selects the next slot or first error and commits the entire
span only after every check succeeds.
In `let a+x`, the
reader captures `a` and reports the missing `=` at `+`, leaving the cursor
at the start of the prefix. A bare `let` at the end of input reports
unexpected EOF. Verus checks the first failure, the captured name and
the cursor against the original tokens.

For a fixed token, the [procedure rule](bootstrap/procedure.omega) first
requests the mark from the body or saved contract. At the end of a
sequence and for name or number captures, it skips the fixed mark.
An absent requested token still supplies zero. Rust reads only the
requested slice. Verus checks the result against the original slices,
including the failed token and the unchanged cursor on a mismatch.
The receipt keeps the other stream at its original position. A fixed
marker advances exactly one token, a completed clause or block advances
by its actual span, and result binding and final delivery keep both
cursors in place. The semantic instruction stays pending while the host
reads its operands. The countdown reader uses the same instruction
requests, with a separate receipt for the matched name or numeric field,
and commits its 22 body tokens only after checking all four saved tokens.

The [statement grammar](bootstrap/body.omega) gives the required tokens.
[Omega's execution rule](bootstrap/delivery.omega) returns both token
ranges and the local installation flag in one request. After the expression,
Omega requests a vacancy check for a local before reading the closing range.
The lookup reply determines whether the reader reports a duplicate or reads the
closing tokens. Only a successful closing reply installs the local or returns
the expression value.
Suppose `x` is
already in scope. In `let x=missing` the unknown name comes first. Fixing
the right side to `x` exposes the duplicate. With a fresh destination,
`let y=x` reaches the missing semicolon. The statement reader calls the
expression evaluator directly with the current names and cursor. Verus
checks the first failure and follows the evaluator's register flag, width
and ordered words into the new binding or return. A failed statement preserves
its entry name table. The trace exists only in the proof.

Rust checks each requested token slice and runs the selected action. Grouped
conditions have their own cursor for scanning and closing parentheses.

Each branch has its own locals.
[Omega](bootstrap/validation.omega) requests a copy of the sorted parameter
index before the first `let`. Later bindings reuse that snapshot. The
actual return or error ends the block. Omega decides whether to drop local
rows and restore the original index before delivering that outcome.

The [body reader](src/syntax.rs) runs the block in the mode selected by
[Omega](bootstrap/validation.omega) and takes its return value directly.
For `let t=y; return [x,t];`, the second word must come from `y` even
when the contract asks for `[x,x]`. The mismatch reaches the proof checker.
Verus checks the consumed spans, binding order, return value, flag and
closing tokens. The checked exit restores the original parameter names,
values and index on both outcomes. [Rust](src/front.rs) supplies the initial
environment. A parse error discards the entire definition.

For `let q=p; let k=axis; return q[k];`, the [name resolver](bootstrap/decl.omega)
selects the binding for both `q` and `k`. Inside brackets an expansion index
takes precedence over the fold accumulator and then the surrounding
scope. The resolver asks for each lookup only when needed. A suffix call
finishes the operand step without probing for a value and consumes the
opening parenthesis. A subscript first checks that the indexed value can
have slots. It requests a width parameter or decimal literal after a
name miss.

The [subscript rule](bootstrap/operand.omega) returns the action, fixed
slot, word width and either the requested token position or the consumed
count. A single reader answers up to three requests for the name, number
and closing bracket. Reads preserve the original cursor until the rule
accepts the subscript. For a three-slot register, `q[002]`
reads slot 2 and consumes three tokens after the name. An invalid operand
takes priority over a missing `]`, then a fixed index outside the register.
[Verus](src/syntax.rs) checks the selected binding, the value read and
the remaining tokens. A failed reference leaves the cursor just after
the name. Rust supplies the scope, expansion index, token marks, host
index limit and branch mode. It supplies spelling matches and decoded
numbers on request. For a dynamic register index or `byte(i, text)`, the
[table-lowering rule](bootstrap/expr.omega) starts with the last register
slot or a zero byte and requests each remaining slot in descending order.
Rust binds each selection in SSA and checks its width when the rule
requests it. Verus checks the resulting selection chain, including the
zero result past the end of the text.

The function name uses the same binder as the parameter names. The
[signature window](bootstrap/statement.omega) supplies the field offsets and
the return shape together. The body reader uses that shape after the
witness has been read. The [opening rule](bootstrap/body.omega) tests the
exact count, register tag, word count and bit width for a single state
parameter.
[Omega](bootstrap/procedure.omega) directs one loop from the signature through
function assembly. After explicit conditions it asks whether the narrow bounds
are empty. It asks about predicate nodes only when it needs their reply.
Rust visits the requested table and uses the next phase returned by Omega.
The reader saves the clause up to the first opening
brace and requests the body. Only a successful body can reach assembly.
After an error the only request is to return that error. A bad name in
the precondition takes precedence over a missing body. A bad name in
the saved clause is reported only after the body has been read.
For each comparison, [Omega](bootstrap/terminal.omega) supplies the next
phase and the slots for the two terms. [The parser](src/syntax.rs) evaluates
the left expression, consumes one comparison operator and evaluates the
right expression in the same scope. It passes the values in source order
even for `x >= y`. The comparison rule then orders the bound as `y <= x`.
For example, on the second pass through
`forall i in 0..2 => p[i] <= q[i]`, both sides use slot 1. Verus checks
the cursor positions and that the [comparison rule](bootstrap/body.omega)
receives the evaluator's register flags, widths and words in that order.
The shared operand traversal supplies the next lane. The rule selects the
source of the bound to publish. A single-word inequality publishes its
oriented operands. A wide inequality publishes the last borrow bounded
by zero, after binding the preceding borrows in order.
The parser uses the signature's own parameter table for preconditions
and guards. Saved clauses extend that same table with the result.
In [pull_site](bootstrap/rewrite.omega), `1 <= z` excludes wire zero
and still permits an empty site list (`remaining == 0`). Swapping the
first two bindings just for that comparison reverses both decisions.
Verus checks the bindings used by each comparison, including during
quantifier expansion. Restoring the table afterwards cannot hide a swap.
The assembled function must
keep those exact rows in order, followed by the missing width bounds
from the same header. For two 8-bit inputs with `y >= x && y <= 255`,
the reader keeps `x <= y` and `y <= 255` and adds just `x <= 255`.
Verus also compares the final guard, success and fallback words, both
postconditions, predicate length and countdown with the definition
returned by the body reader.

[The read scope rule](bootstrap/operand.omega) selects the SSA table and
whether to enable its word views. It also selects what to do after a
successful read. A shared clause leaves its table open, a normal or
successful body seals its nodes, and a detached read restores the
shared table with the accumulated checks. The [block result
plan](bootstrap/body.omega) then selects which slot receives the result,
whether to check its type and sources, and which node counts to retain
or check. At the final binding it selects the saved main and fallback
slots. Verus checks that the successful body keeps its own node count
and a detached computation cannot enter a fallback. For example,
`return (false,y+0)` is rejected even when the value would equal `y`.

The [parser](src/syntax.rs) owns the ordered SSA nodes, their lookup
index and the checks from the first premise through assembly. Each
binding keeps the original table or appends the requested node. Verus
records the successful body at return and checks that assembly delivers
the same nodes in order. This record takes no space in the executable.
For example, [pull_site](bootstrap/rewrite.omega) consumes the last
matching site in `pull_site(6,1,6,3)` and returns `[1,0,3]`. Replacing
the decrement with subtraction of zero during delivery yields `[1,1,3]`.
A specification produced from the altered table could agree with that
result. Comparing the delivered nodes with the saved body detects the
change.
The body plan retains local checks for ordinary and flagged returns.
A countdown carries its own exit proof. [read_function](src/syntax.rs)
keeps the signature and witness while the body reader borrows the scope.
Verus checks that the resulting function has the source name, parameter
order, input count, output type and exact witness words read from that
header. Swapping the inputs of a witnessed subtraction changes its meaning
even when the types and lengths agree. The [Omega branch rule](bootstrap/procedure.omega)
requests separate storage for both the fallback body and its equality.
[Rust](src/front.rs) supplies the registered vocabulary and formats errors.
The checked path ends at the ordered export vector. The caller must still
supply the actual source and use those functions for the two outputs.
The proof of this handoff does not establish the meaning of every SSA node.

After the opening brace, [Omega](bootstrap/procedure.omega) schedules the
body, result binding and saved contract together. An ordinary return
takes five steps. A flag and value take 30, including the fallback
before binding. A countdown has one step and reads its own exit clause.
For example, an invalid `else` is reported before a malformed `ensures`,
even though the contract appears first in the file.

Statements, predicates and expressions advance the cursor passed by
[the syntax reader](src/syntax.rs). Each expression borrows one set of
names, type aliases and visible functions. A fold can introduce a local
binding, but a function body cannot lend its locals to a deferred
contract. For example, a fold whose accumulator has type `Nat[W]` can
establish use of the width in a precondition or body. Reading that type
only in a postcondition leaves the parameter unused. Verus checks that
a successful expression advances the cursor and preserves any previous
use of the width. It assumes [Rust](src/front.rs) supplies the correct
initial scope.

Rust supplies the current instruction and both leading token marks,
using zero for an empty stream. [Omega](bootstrap/tokens.omega) selects
the body or saved contract, the next step and the action. The end of the
schedule takes priority over the value left in that slot. [Verus](src/syntax.rs)
checks the actual cursors and requests. A fixed token consumes one match
from the selected stream. A mismatch or missing word leaves both cursors
and the step unchanged. [Omega](bootstrap/body.omega)
selects the first return error from the type, source and number of new
operations. Verus checks the width and each output word, including zero
extension. A fallback can use only inputs and constants.

[The block effect](bootstrap/procedure.omega) selects the table used for the
read, how it closes, the saved result slot, and which node count the
return check uses. The main block seals its SSA and saves its count. The
fallback starts with an empty table, restores the sealed table after its
read and checks its own count. Repeating the main block's `x-y` in the
fallback still counts as new arithmetic. Binding then checks the saved
main shape and supplies both results to the contract. Rust performs the
requested table operations and Verus checks the encounter order, source
counts and retained table. [Clause scope](bootstrap/operand.omega) handles
cache use and restoring the table for detached equalities.

[The contract reader](bootstrap/procedure.omega) requests the initial
success binding before reading the first contract marker. It selects
the clause, the exchange to the fallback binding, the guard scope and
when to compare the success guard or record the shared SSA length.
The same module uses the guard match and actual counts to select a table
write, result delivery or the first rejection. An accepted clause reply
gives the next phase and says whether to record the shared SSA length.
Rejection keeps the current phase. Two slots independently name the source of
each output, with absent (0), live (1) or saved (2). Only a completed
contract with no remaining tokens and unchanged
shared SSA length can deliver either value. An ordinary
return reads one set of equations and takes the live value. For a flagged
return the reader saves the success value and binds the fallback before
checking the failure guard. That binding stays live for the failure
equations. At exit the saved value comes first. Verus checks this order,
the original parameters, both equation tables and both SSA outputs.
[Branch rules](bootstrap/procedure.omega) select the return form separately
from the expression mode, call scope and node store. For example, the
success block can call `math::keep(x)` in a local binding or a return.
Moving that call into the fallback fails even with the full module path.
For the input precondition, [the function reader](bootstrap/procedure.omega)
sends the current stream and clause number to the same branch rule.
For example, after defining `keep`, a body can use `return keep(x);`.
The same call in `requires keep(x) <= 9` is out of scope.
The function reader first requests a read. Its generated receipt commits
the phase after a successful read, using the actual token positions.
Signature, predicate, saved contract and body reads must advance the
cursor. Adding width limits or checking the predicate's SSA keeps the
cursor in place. A failed read returns its original error and leaves
the phase at the last accepted read.
Verus checks that each statement and contract operand passes the selected
scope and mode through to lookup. This check assumes the original table
of earlier functions was built correctly.

Only the success clause enables reuse of equivalent body
expressions. Its guard complement reads the same store with reuse
disabled. Fallback equality starts from an empty store. For example,
a body can subtract `z-b` on success, but its fallback contract cannot
borrow that subtraction.

[The read scope rule](bootstrap/operand.omega) selects the store mode,
body seal, fallback check and result slot. The success block seals its
SSA before the saved contract. The fallback block first restores the
main store, then checks its own value and node count before publishing.
Verus ties those requests to the original return roles and retained tables.

[Verus](src/syntax.rs) checks the handoff from the body to the saved
contract. Both bindings extend the original parameters. [Omega](bootstrap/validation.omega)
compares the final shared node count with the count at body return.
The fallback block and its equality must each end with zero nodes.
A countdown reads the original two streams and returns parameter zero.
Omega commits the absolute body cursor after 22 tokens once all four
saved contract tokens match. Returning from a separate clause restores
the previous nodes and keeps the accumulated checks. Verus checks both
properties and the lengths reported to the clause reader. The expression reader
passes the clause mode directly to selection.

[Omega](bootstrap/body.omega) chooses the quantifier, range frame and
grouping for a condition. Every lane borrows the index name from the
source and starts at the same token. The [comparison read plan](bootstrap/terminal.omega)
requests the left term, the operator and the right term in that order.
It assigns each value its slot. The operator supplies the early diagnostic,
span, normalized relation and pair width. A fixed operator must match before the reader requests the right
operand. In an ordinary or successful
postcondition, the reader evaluates that operand before reporting an
unsupported relation. For example, `result < missing` reports the unbound
name. End of input has its own diagnostic. The [guard read](bootstrap/body.omega)
selects the matching actual row in a successful contract or row zero of
the single strict comparison for a failure lane. Verus checks the row
selection and the complete identities of both operands.

[Verus](src/syntax.rs) checks the range, replay order, both operand
spans and the pair handed to the relation reader. An unsupported relation
can be reported only after the plan has read a valid right term. The host must evaluate
the requested expressions, supply their actual SSA positions and pass
the pair to the checked operation with the current tables.

[Body rules](bootstrap/body.omega) prescribe the token sequence for
bindings, ordinary and flagged returns, both branches of an `if` and
their contracts. They select comparison direction, lane pairs or a
multiword borrow, quantifiers and conjunctions. A countdown repeats
one state name through the guard, invariant, decrease, update and
return. Its exit `result == 0` means the strict bound `result < 1`.
The generated rules choose the input stream, read kind and numeric
destination for each token. Verus checks the Rust cursor loop against
the grammar for the 22 body tokens and four saved contract tokens.
It verifies the four captured values and that a failed read leaves
the cursor unchanged. The caller supplies token codes, the parameter
name and width binding, and formats errors. Arithmetic checks follow
parsing.

[Branch rules](bootstrap/wiring.omega) bind `result.1` to the fallback
before the existential comparison and keep that binding for the equality.
For example, if `x >= d` fails and the function returns `d`, the clause
`result.1 < d` means `d < d` and is rejected. Returning `x` makes the
clause the exact complement, even if success returns `x - d`.

You can group a condition as `((first <= tick) && (tick <= last))`
or group an operand as `(last - first) == result`. The body rules track
which leading parentheses remain open. A comparison or `=>` at one of
those levels identifies a condition group. Comparisons inside `select`
and arrows inside `fold` belong to the nested expression. The nesting
limit stays at 64.

Use one quantifier at the start of a condition. For example,
`forall i in 0..2 => ((s[i] <= 100) && num[i] <= 100)` checks both
terms for slot 0, then both for slot 1. Keep the full conjunction inside
the quantifier's outer parentheses. A closed quantified group cannot
continue with `&&`. For an existential failure, use one strict comparison
per guard slot.

[Omega](bootstrap/scanner.omega) follows the leading opens with the same
bracket rule used by the lexer. [Verus](src/syntax.rs) checks the whole
lookahead against a recursive definition on the parser's token slice.
Only consecutive opening parentheses can enter the prefix. A closed
level cannot rejoin it. [Omega](bootstrap/body.omega) supplies the next
lane, separator width, closing mark and depth. The cursor consumes the
matched prefix or conjunction once. Verus checks the resulting position
and the combined depth after `&&`. Inner and outer groups share a closing
loop. A missing `)` leaves the cursor at the first other token or the end.
Each lane starts at the saved position and depth. A conjunction continues
in the same lane.

[Omega](bootstrap/terminal.omega) reads both operands in one lane.
It chooses the left slot, consumes one operator, chooses the right slot
and requests a pair. Two untyped literals default to 64 bits. With
`x: Nat[8]`, `256 <= 257` is legal and `x <= 256` is a width error.
In a precondition, `x == missing` fails at `==`. In an ordinary or
successful postcondition, `result < missing` reports the unknown name
before the unsupported comparison.

The [type admission rule](bootstrap/expr.omega) checks the agreed width
before requesting a literal read. It asks for each active unsized operand
in source order and stops at the first out-of-range value. After the reads,
it returns a storage plan for each operand or reports a shape error. The
[return rule](bootstrap/body.omega) rejects computations in the detached
fallback before asking for the declared shape. Once a fallback value
has that shape, it checks each resulting word's source. Words added to
pad a scalar are zero. For example, a returned 7 widened to 128 bits
still produces `[7, 0]`.

[Verus](src/syntax.rs) checks the operator at the actual cursor, the
positions on either side, the default width and the order of both values
passed to pairing. The expression evaluator supplies each value or the
first expression error. A strict comparison must match its guard before
the buffer is cleared. Only the last lane consumes the outer closes.
The [group reader](bootstrap/statement.omega) requests each lookahead
step and decides when to consume a close, stop or report a mismatch.
The Rust cursor supplies the token at the requested position and
leaves the first mismatched token available for the diagnostic.
The proof assumes nonempty, correctly marked tokens. [Rust](src/front.rs)
supplies the binder and extent and records bounds in the SSA.
The operand reader uses the declared return shape. A single value uses
`result`, while a pair exposes its value as `result.1`. Verus checks a
projection error against the tokens at that operand and the return shape
in the evaluation context. It also checks that a bad prefix stays in place.

Success must reproduce the entire guard in order. Failure must give
one strict complement per index. Each comparison checks both atom
kinds and their full payloads. [Verus](src/syntax.rs) checks the phase
sequence, range steps, ordered traversal and strict complement.
Rust resolves names and types and stores the bindings and SSA nodes.
Wide comparisons reuse the original borrow
chain. The fallback equality cannot use successful temporaries.
[Proof validation](src/proof.rs) checks both returned values independently.

Use one const parameter per template. It must occur in a `Nat[B]` or
`Reg[K,B]` width. It can also appear as a number in the body, witness
and contract. The binding is local to the function. Choose distinct
widths valid for every type using the parameter and unique exported names. Each expanded
function body and signature counts against the shared token and SSA
limits. Each proof covers its own declared domain.

## Function signatures

[Omega](bootstrap/decl.omega) supplies both lookahead offsets and the
number of tokens before the type. The first parameter consumes three
tokens and later ones consume two. A zero prefix requests the result
type immediately. The offsets then locate the optional witness in the
remaining tokens, skipping the closing parenthesis for a pair.

Use `result` for a single return value. For `(bool, T)`, use `result.0` for the success or failure condition and `result.1` for the value in both branches. An optional `witness` supplies arguments in parameter order. A one-word natural uses a number. Registers including `Reg[1]` and multiword naturals use bracketed lists with exactly one number per storage word. See [the transfer](examples/fire.omega).

[Omega](bootstrap/decl.omega) requests the opening parenthesis for the first
parameter, then selects the name and colon slots. A later parameter starts
with its name. The reader stops at the first rejected token.
The [type reader](src/syntax.rs) resolves a type before checking for a
duplicate name. In `f(x:U64,x:Missing` the unknown type wins. With `x:U64`
in both positions the duplicate wins even when the final delimiter is missing.

[Omega](bootstrap/terminal.omega) requests each continuation mark by
position and category. The [token rule](bootstrap/text.omega) selects
the body, operand or header mark from the row supplied by Rust. A
missing token supplies zero marks, and an unchecked span consumes
only when enough tokens remain. A comma consumes one token, `) ->` two, and
`) -> (bool,` five. A duplicate parameter or a malformed continuation
leaves the cursor in place. [The declaration rule](bootstrap/decl.omega)
checks the opening mark before the name and asks for the colon only
after the name is valid. [The result rule](bootstrap/operand.omega)
requires the closing parenthesis of a pair before requesting the
optional witness head. It requests the following parenthesis only
for an exact `witness`. The next reader still sees `witnessx`.

Inside `witness(...)`, [Omega](bootstrap/statement.omega) requests the
separator, complete parameter name and `=` mark in order. On success or
failure, it supplies the exact prefix the cursor consumes. If the reader
expects `x`, it leaves `xx=1` untouched. In `,x 1` it consumes the comma
and `x` and reports the missing `=` at `1`. The [slot rule](bootstrap/decl.omega)
uses the lexer’s marks for `[`, `,` and `]` directly.
[Number reading](bootstrap/operand.omega) consumes one token even for
a malformed literal. A missing number at end of input consumes none.
Omitting the witness leaves the next token available for the contract.

[Verus](src/syntax.rs) checks the complete read from the opening parenthesis
through the optional witness. The proof assumes correctly marked tokens
and a valid table of aliases in scope. The reader creates the parameter
table and returns each name with its resolved type and assigned input slots.
[Rust](src/front.rs) formats the first error.

[Signature rules](bootstrap/operand.omega) preserve each parameter boundary.
[Parameter](bootstrap/terminal.omega) and [return](bootstrap/operand.omega)
suffix rules return the next state with each mark request. For a parameter suffix, it is also the one-based
token offset. [Type forms](bootstrap/layout.omega) ask for `[`, the separator
and `]` in turn. Rust reads the selected token column and feeds the mark back.
Verus checks the requests against the cursor and error contracts.

One `Nat[128]` takes `witness(x=[2,3])`. Two `Nat[64]` parameters take
`witness(x=2,y=3)`. After reading the return type, one pass assigns each
input word, reads its optional witness and records its width limit.
The generated step distinguishes named witnesses from undelimited
walks. The [declaration rules](bootstrap/decl.omega) select
each delimiter, absolute slot, read action and narrow width. For
`z:Nat[65],a:Reg[1,8]`, reading `z=[3,1],a=[5]` produces words
`[3,1,5]` and widths 1 and 8 at slots 1 and 2. Verus checks the original
names and values, preservation of prior words and limits at each step,
consecutive SSA slots and the exact remaining tokens.
Omitting the witness consumes no tokens and preserves the solver's layout.
The [scanner rule](bootstrap/scanner.omega) decides when to read a witness
number. A malformed number consumes its token, and a missing number
consumes nothing.
After the read, `input_commit` returns the slot, witness value, narrow
width and next position together. If reading `[9,bad]` as a `Nat[65]`
fails at `bad`, the first word remains and none of the second word's
entries are added. Verus checks the complete prefix on both outcomes.
For each word, the [Omega layout rules](bootstrap/layout.omega) give the
maximum value and the action for a missing or present bound. Input limits,
local width checks and unsized literals share that maximum. Rust looks up
the ordered pair in the explicit prefix and appends it when requested.
Verus checks the mask, every unsized literal and
the complete sequence of requirements against the supplied word layout.
For two 8-bit inputs with `x <= y && x <= 255`, the compiler still adds
`y <= 255`. Both native execution and the circuit reject `[3,256]`. The explicit
prefix keeps its order and duplicates. For an 8-bit input, only an exact
`x <= 255` in that prefix suppresses the implicit bound. Both `255 <= x`
and `x <= 254` keep their own meaning. Missing bounds follow in input
order. Narrow local results retain their checks even when unused.

For `Nat[65]`, only the high word is limited to one bit. The witness
`[256,1]` fits. For `Reg[2,8]` the same input exceeds the first lane's
limit of 255. For `Nat[4095]` the last word holds at most
`9223372036854775807`. A `Nat[4096]` uses all 64 bits of that word.
The [layout rule](bootstrap/layout.omega) returns the declared width for
each register lane, 64 for a nonfinal natural word, and the remaining
bits for the final word. Verus checks the result against the word's position
in the declared layout.

Declarations and expression types share [the Omega layout rule](bootstrap/layout.omega).
For natural numbers, it finds the last occupied 64-bit word. A 64-bit
value occupies one word and a 65-bit value occupies two. Registers keep
their declared lane count. The same layout rules give the width of each
word. For a 65-bit natural the two widths are 64 and 1, so the upper word
can only be 0 or 1. The lower word of a wider natural stays 64 bits, while
each register lane uses its declared width. The bound plan gives the exact
upper value and whether to record an implicit or local check. Literal shifts
use the same upper value. [Verus](src/syntax.rs) checks each result against
the declared width. Rust looks up existing bounds, stores words and reports errors.
[Proof validation](src/proof.rs) checks arithmetic independently, and proof
generation checks the witness.

## Calls

A straight-line function may call earlier straight-line functions in the
same module. For example, if `inc(x)` accepts x up to 10 and returns x+1,
then `inc(inc(x))` needs x at most 9. Arguments are eager and must match
the declared scalar or register shape. The compiler expands all nodes,
even for unused results, and interns identical operations. A function may
accumulate at most 4,096 distinct local bounds. Call preconditions,
inherited checks, register indices, word widths and final carries or
borrows all share this table.

Calls work in expressions in a plain body and its result contract, and
in the success body of a guarded function. Preconditions, guards, fallback
bodies, both contracts of a guarded function and loop bodies cannot
call functions. Forward and recursive
calls fail. The caller must establish each bound from literal
limits, a comparison already in scope, or a computed upper bound. Unsupported
proofs fail closed. An active violation sets a circuit fault. The LRAT
generator can split on the actual selection conditions in the argument.

To call an earlier function from another module in the same source stream,
write its full path, for example `mm3::octarcon::cycle_axes(p)`. A short
name only searches the current module block. A new `module` declaration
starts a fresh block even when its name repeats. Type aliases stay local.
For a width instance, use its exported name, such as `geom::reflect_b8`.
[Omega](bootstrap/decl.omega) gives every instance the same two export
counts, taken when the module opened and just before the group began.
Rust passes the pair to the [call rule](bootstrap/program.omega). It
rejects an empty search range before requesting a name lookup. The
returned name slot must lie in the current module interval for a short
call. A qualified call instead requests the stored path, which must
match exactly and may reach an earlier module. Neither spelling can
reach an instance from the current group. A path or definition request
provides the exact export index. Countdown and fallback checks follow
successful visibility checks.

For example, after reopening `module nums::lib;`, a previously defined
`shift` needs the spelling `nums::lib::shift(x)`. A function defined
inside the new block can still be called as `local(x)`.
[Verus](src/syntax.rs) checks the group bounds and exported paths, the
scope supplied to the body reader and the target selected at a call
or its first lookup error. These local checks assume the caller supplies
the actual source and export table. They do not establish equivalence
of the entire inlined program.

## Differential inputs

[The sampling rules](bootstrap/scout.omega) choose the witness for case
zero, then the lower and upper endpoints, their neighbours and random
values. They propagate bounds between lanes. Wide comparisons start with
the highest word and continue only while the adjusted words are equal.
From case five onward, odd cases also try to satisfy the branch guards.

For example, a zero balance cannot cover a positive cost. Lowering the
cost to zero would break `1 <= cost`. If the guarded row fails the
precondition check, the sampler regenerates the same draw once using
only required constraints. The next case starts at the same random state.
A second failure stops the build. Arithmetic that never runs still fails
the coverage check.

[Verus](src/backend.rs) checks the decisions for each interval, word and
case. [sample_pick](bootstrap/interval.omega) uses the same saturating step as the interval checker.
[Rust](src/native.rs) advances the fixed random stream, computes the
full-width remainder and stores the lanes. The linked [draw schedule](bootstrap/control.omega)
selects the next slot and the guard-free retry stream. It also requests
each earlier borrow word and identifies which input slots to write back.
The host independently evaluates the predicates and
executes the case for comparison with native and finite outputs.

## Build and check

From this checkout, run `./verify.sh` with Rust 2024, Cargo, GCC, curl, tar and sha256sum available. It builds the pinned MM0 tools, tests the compiler, compiles the examples, checks 5,000 inputs per function, and verifies the stripped certificates using both the in-process L0 candidate and mm0-c. The script removes its temporary build afterwards.

For your own source, put `mm0-rs` from [this revision](https://github.com/the-omega-institute/mm0/tree/f5e4a27485eb932f4321b7d71fed8462958ebe7c) and `rustc` on PATH, then run

```sh
cargo build --release --locked
target/release/omegalang build examples/fire.omega --diff-test=5000 --out-dir=target/fire
```

`--workspace` reads `workspace.omega` in the current directory. The package assembler concatenates modules in dependency order. Function names must be unique. `--genesis=PATH` checks the supplied bytes against the genesis file embedded in the [L0 revision pinned in Cargo.toml](Cargo.toml). The build writes `target.mm0`, `proof.mm1`, `proof.mmb`, `impl.rs`, `native` and `report.json` after verification. Default output is `target_universe/`. Only use results from a successful invocation.

For a new path, Rust assembles only the planned outputs and publishes the directory with one rename. In an existing directory, the compiler checks all reserved names first. Regular output files may be replaced. Use a new path if an older build left `finite`, `replay`, or module files omitted by this invocation. Symlinks and other conflicting entries at reserved names cause `OUTPUT_EXISTS`. Unrelated entries stay in place.

Use one writer and wait for it to exit before reading. In an existing directory a failed rename triggers reverse-order restoration. If restoration also fails, the error identifies the retained staging directory. In-place updates cannot guarantee recovery from process termination or power loss.

The linked [option rule](bootstrap/control.omega) admits one input and at
most one occurrence of each mode flag. Every `--diff-test` value must be
at least 1,000. A later valid count replaces the previous count. The shared
[cursor](bootstrap/ssa.omega) supplies the sample number, replay word
index, and absolute replay row number. A failure at the first row of the
second batch reports `replay256`.

## Ordered inputs

Use `build FILE --finite --replay=rows.json` with a single function. Supply a
nonempty JSON array of input arrays. Each row contains exactly the
function's unsigned 64-bit words in parameter order, low word first.
For example, `[[1,2],[13,28]]` calls a two-word function twice.
Each row runs through the interpreter, circuit and native driver in addition
to the ordinary differential samples. The report records their count in
`replayed`. The compiler reads the file once, buffering up to 256 rows.
It checks each driver reply before sending the next request. The proof
uses the same rows. A malformed tail, driver failure or rejected proof
stops the build before any batch is published.

Each input batch starts a proof group. If the next complete row would
exceed 4,072 conversions, the compiler verifies the current group and
starts another at that row. A row too large for an empty group fails.
Each directory is named for its first absolute row and contains
`target.mm0`, `proof.mm1` and `proof.mmb`. For example, with 257 conversions
per row the first two directories are `replay/0` and `replay/15`, and
the second starts with `replay15_witness`. A 256-row batch that fits
still produces just one group. Each MM0, MM1 and MMB file is limited
to 8 MiB. The input stream can exceed 8 MiB. Staging space on
disk still grows with the number of certificates.
The consumer checks the expected input sequence and continuity across groups.

## All-input certificates

Add `--finite` to build a NAND circuit for each function in the same compilation. Use a fresh output directory. The compiler rejects an existing `finite/` to keep old proofs separate from new builds.

```sh
target/release/omegalang build examples/workspace.omega --finite --out-dir=target/checked
omegamm0-cli finite --circuit target/checked/finite/add.ocirc \
    --witness target/checked/finite/add.witness --lrat target/checked/finite/add.lrat
```

For example, `add` has 128 input bits. The filter accepts exactly the pairs with each argument at most 100. The circuit reports a violation if an enabled operation overflows, a subtraction borrows, the branch disagrees with its guard contract, or a returned bit violates an equality. The compiler checks every executed intermediate, including unused temporaries and both values evaluated before a `select`. A guarded fallback skips the body. Each lane is 64 bits in parameter order, least significant bit first. The packed witness is the concatenation of the lanes in little-endian order.

[The emitter](src/finite.rs) uses reverse unit propagation. It retains directly proven unit clauses. If the remaining violation does not yield an immediate conflict, it traces unresolved faults back to open input bits. Loop proofs split only the supplied state bits. It derives each parent clause from both cases. Every unresolved fault remains in the violation circuit. The same budget of 16,384 derived clauses and 16 MiB covers the whole proof. L0 checks the witness, reconstructs the clauses from OC01 and replays the positive LRAT hints in memory before publication. A checked proof excludes every input satisfying both the filter and the violation circuit. Unsupported loop forms or contracts, exhausted 16-bit wire IDs and failed derivations stop the build. This producer can fail to find a proof for a valid circuit. It never accepts a solver verdict alone.

For `x-(y+1)`, an unrelated tag can appear first or be returned unchanged.
The search starts with the first relevant word, high bit first. It then
visits other relevant words in descending wire order and can still use
any remaining open input in the clauses. The full filter stays in force.
The linked [search rules](bootstrap/control.omega) choose the default
root when the live list is empty, admit at most 128 assumptions and
require each writer reply to carry a strictly newer clause ID. The
generated cursor chooses each candidate in the reverse fallback sweep.

The [gate cursor](bootstrap/column.omega) supplies the instruction offset
and destination slot for logic, compact borrow and bit plans. Generated
cursors also walk the wiring ranges, word bits and public outputs.
For [NAND substitution](bootstrap/rewrite.omega) the generated rules
classify public roots and original inputs, visit the gate dependencies
backward and rebuild surviving wires in order. L0 checks the images
before publication.

At a leaf of a nested selection, an unresolved call obligation can still
depend on the comparison inputs. The compiler follows the comparison wires
back through the NAND gates and splits open inputs on those paths first.
For `select(x<=x+1,0,1)` this prioritizes `x` even when other parameters
come first. The same proof limits and independent LRAT check apply.

[The linked chain rules](bootstrap/control.omega) admit a path triple only
when its next node exists. They select addition followed by subtraction
for a debit, or three subtractions for transitive order. They also choose
the pins published for each bit. Shared path prefixes are emitted once.

[Omega](bootstrap/emit.omega) requests each order lemma, debit lemma, fault,
and reflexive goal in that order. An empty or exhausted table advances to
the next phase. Countdown proofs go directly to their induction root.
For a normal root, Omega selects the live prefix to rotate so the highest
open bit of the earliest relevant word comes first. After the explicit or comparison list runs out, the search
can still use the remaining incident inputs in descending order.
[Verus](src/backend.rs) checks the next table index, word boundary, decreasing
list index and the last eligible input over the entire fallback range.
The fault and comparison passes both use [rewire](bootstrap/rewrite.omega)
with no replacement site. They trace each live gate to both of its inputs.
Verus checks the open inputs in strictly increasing wire order against a
reverse scan of the supplied graph. The search may still fail to find a proof.

A call can move a requirement such as `x <= x` onto the second input.
Splitting the first input cannot settle that word's borrow chain.
For an unresolved local check with identical SSA operands, the producer
derives unit clauses for existing `NAND(bit, !bit)` gates by propagation.
These units let the original subtractor propagate zero borrow. The OC01
fault and the proof budget stay in place. L0 checks each LRAT step.

In `report.json`, each function's `finite` entry maps its name to the three files by prefix. It records the input width, the active-branch wire and the output wires for each branch and lane. L0 establishes the circuit claim. It does not check the source translation or authenticate this report. Pin the circuit and the expected source together in consuming packages. On every differential sample the compiler also replays the serialized gates, checks the filter and compares branch and result against the integer evaluator and compiled Rust. These samples exercise the translation and leave general compiler correctness open.

[Omega ports](bootstrap/wiring.omega) orders the filter, violation and
active wires followed by success and fallback words. Countdown outputs
select the successor and stopped state instead. The public prefix of the
root list supplies both reports. Verus checks each 64-bit row against
the supplied SSA operands or state, the two report slices and the first
missing image on remapping. This assumes that Rust supplies valid SSA
indices, the actual state and prefix boundaries, and the lookup returned
by L0. The caller discards a partially mapped prefix on error.

[Omega circuit_path and retry](bootstrap/wiring.omega) schedule ordinary
lowering and debit wires or countdown induction and state bits, followed
by order lemmas and the violation wire. A failed ordinary lowering can
retry once with compact comparisons only on a capacity error at wire
65,535 with a selection in the SSA. A fitting graph keeps its layout.

[`bundle_stage`](bootstrap/program.omega) requests the lowered circuit,
public roots, OC01 with any verified substitution, LRAT, and final
artifact in that order. Each request receives the actual completed data
from the preceding operations. [Verus](src/backend.rs) checks the ordered
calls and their failure prefixes. The [host](src/finite.rs) binds the
selected SSA, circuit, and roots to the existing producers.

`circuit_path` also sets the number of witness blocks. Ordinary functions
write the input words once. A countdown writes a second copy to initialize
its independent state. For [drain](examples/countdown.omega), the compiler
writes `[11,11]`. The kernel also accepts `[11,0]` because state 0 satisfies
the invariant. It rejects `[11]` and `[11,12]`. Verus checks that the
compiler copies the original input. The same Omega cursor visits the
witness words, OC01 gates, OS01 images and substitution sites in order.

For a circuit without substitutions, `proof_ports` selects direct OC01 output.
For a replacement [Omega](bootstrap/wiring.omega) requests collection,
kernel verification and rebinding, in that order. The [executor](src/backend.rs)
returns the first error. Only a verified graph reaches rebinding and both
passes use the same row cursor. After the public prefix come state bits, order borrows, debit
rows, faults, choices, call goals and reflexive comparisons. Each row takes
1, 3, 5, 1, 1, 1 or 65 wires respectively. The generated `node_step` advances
through groups, rows and incoming wires, skipping empty tables.
[Omega proof_fields](bootstrap/rewrite.omega) checks the key and value lengths
before either field moves. Two borrow rows must each supply three wires.
Four followed by two would shift the second row despite the correct total.
A reflexive row stores 64 operand wires followed by its goal. A missing
goal leaves the entire row untouched. L0 must supply an
image for every wire before any row is rebound. The compiler delivers the
exact OC01 bytes checked by L0 and uses the returned map for the LRAT goals.
Verus checks the order and stopping point of host calls, group widths,
prefix overflow, the sequence of row requests and the contents of both
fields on success or failure. It assumes the host performs
the requested action and reports the actual outcome of L0 verification.
It also checks the retry decision for the supplied error and SSA.
Rust supplies the actual tables, counts and stable order, executes the
actions and passes the checked buffer to the caller.

## Checked NAND substitution

In `decimal_append`, three doublings such as `n + n` each use the same wire twice for a bitwise XOR. With `--finite`, the compiler retains the original OC01 and replaces each such XOR with false. Shared internal gates stay available to other expressions. Functions without a match keep their ordinary files.

[Omega](bootstrap/rewrite.omega) recognizes a complete XOR with equal
nonconstant inputs and ordered rule wires. For example, calling a two-lane
mediant with the same pair twice produces 128 sites. Distinct input pairs
produce none. Gates run in descending wire order. At each gate, `pull_site`
compares the largest pending site with the current wire. It consumes an
exact match, leaves a smaller site for later and rejects a larger site or
a zero output or input binding. An empty table yields no match. This
cursor replaces a tree lookup per gate.

Each match retains its rule input and maps its output to wire 1 (false).
A retained NAND needs both inputs. A private gate with no remaining
consumer or output gets image 0 (absent).

[Omega](bootstrap/rewrite.omega) marks only the two internal gates of a
site as candidates for removal. A public output or proof goal keeps its
wire live. The reverse pass consumes each site once, keeps its bound input
and selects wire 1 exactly at site outputs. Both inputs of every retained
NAND stay live. The forward pass preserves input numbers and reuses the
same table to store new wire numbers. A request to rebuild from a dropped
operand stops compilation.

[Verus](src/backend.rs) checks these passes under the supplied graph and
site ordering. It checks each rebuilt NAND against the host's Boolean
values. [Rust](src/finite.rs) supplies complete output and proof roots,
strictly increasing site outputs and backward references. It must bind
each gate to a wire with the requested value. When there are no sites
the compiler skips substitution.

L0 checks the one-bit rule with its filter set to true. It replays the OS01 map and each site against both graphs, including the filter and violation wires. The compiler uses the returned wire images for the active branch, both sets of result lanes and proof goals. Missing images stop compilation. The optimized circuit still needs its own witness and LRAT proof.

```sh
target/release/omegalang build bootstrap/tokens.omega --finite --out-dir=target/tokens
p=target/tokens/finite
omegamm0-cli substitute --before "$p/decimal_append.before.ocirc" \
    --after "$p/decimal_append.ocirc" --map "$p/decimal_append.os01" \
    --lemma "$p/xor-self" \
    --sha256 f2010765e971d00a551ecb2e5417fbd37fce2a55d24980df5002f7f0a5c2f5ae
omegamm0-cli finite --circuit "$p/decimal_append.ocirc" \
    --witness "$p/decimal_append.witness" --lrat "$p/decimal_append.lrat"
```

The rule files share the `xor-self` prefix. The digest above pins the rule OC01. Consumers should authenticate the original circuit and its public outputs separately. The `finite.substitution.before` entry in `report.json` lists the original output wires for comparison with the mapped outputs. Neither CLI command authenticates the JSON or the source translation.

For this decimal function, 192 sites reduced 4,308 gates to 3,911. The original circuit, map and shared rule cost 27,855 additional bytes. Including these files, the finite bundle went from 327,166 to 289,325 bytes because the final LRAT also shrank. These figures exclude JSON and apply to this input.

## Witnesses and bounded loops

[The countdown example](examples/countdown.omega) uses Bitwuzla for a missing witness. Put `bitwuzla` on PATH. For builds on Linux x86_64 or arm64 and macOS arm64, `verify.sh` can also download and check the static 0.11.1 archive using curl, sha256sum and unzip. Each SMT query gets 200 ms. The compiler checks the returned input and records it in `report.json`. An unsuccessful witness search returns `VACUOUS_PRECONDITION`, `SOLVER_UNKNOWN` or `SOLVER_TIMEOUT`. When a local arithmetic or postcondition check fails, the compiler first replays the available input. If it satisfies the precondition and demonstrates the failure, the compiler returns it immediately. Otherwise it asks the solver for a counterexample. Only a replayed failure yields `COUNTEREXAMPLE` with input values. An unsatisfiable violation query leaves the original `PROOF_GAP` in place.

[The solver rules](bootstrap/scout.omega) build both queries from ordered SSA
operands. A missing witness needs only the predicate prefix and preconditions.
A violation query also covers the active body, local bounds and both exits.
For example, overflow of `x + 1` compares the 64-bit result with `x`.
Limb operations first widen the operands and incoming bit to 65 bits.

Model definitions may arrive in any order. Each declared name must occur
exactly once with 64 binary digits. `x10` is valid for input 10.
`x00` and `x+0` both fail with `SOLVER_MODEL`. [Verus](src/backend.rs)
checks the query plans, model decisions and witness search transitions.
[The query and model cursors](bootstrap/control.omega) select each SSA or constraint row and
each bit of a 64-bit model value in order. [Rust](src/scout.rs) reads the selected
row, expands templates, matches tokens,
stores values, invokes Bitwuzla and independently replays candidates.
The [field plan](bootstrap/scout.omega) selects the widened expression
and the operands of each failure comparison. The same generated cursors
drive binding and rollback of the SSA suffix.
On timeout it terminates and reaps the process. `launch_us` and `wait_us`
measure launch and waiting in microseconds within the same 200 ms budget.
These intervals alone cannot identify the cause of a delay.

A loop function has a single U64 parameter x and a literal upper bound of at most 1024 in its precondition. The body is `while x >= G invariant x <= I decreases x { x = x - D; } return x;` with literal G, I, D. The input bound must fit I. Each iteration requires 0 < D <= G and strictly decreases x. The postcondition is `result < E` for G <= E, or `result == 0` when G is 1. The compiler uses these checks before code generation. MM1 records each guard, subtraction and exit on the witness. The MMB check covers those concrete conversions.

With `--finite`, [countdown](examples/countdown.omega) also gets a single-step OC01 certificate per function. It has two independent U64 inputs, the initial value x and current state s. The witness repeats the initial value in both lanes. The filter requires the source precondition on x and `s <= H`, where H is the tightest literal input upper bound. Since H fits I, keeping s within H also preserves the stated invariant. The circuit checks that x starts within H. For `s >= G`, it checks that subtracting D never borrows, strictly decreases s and stays within H. Otherwise it checks the exit condition. Thus each legal execution takes at most H subtractions. These checks concern the encoded finite transition. L0 has no loop or induction rule.

For these entries, `finite.countdown_bound` in the report gives H. The active wire selects another iteration. The result wires give the next state and the fallback wires give the exit value. The differential check starts at (x,x) and replays the serialized circuit until exit. For example, `drain(11)` visits 11, 8, 5 and 2. Only the first lane must stay equal to 11.

## Concrete proof records

[The output plan](bootstrap/emit.omega) reads the three build flags and
the parsed function count. Replay requires a finite build with exactly
one function. [Verus](src/backend.rs) checks admission and all ten slots
in order. The first four select `replay/`, `finite/` and the pair
`module.rs`, `driver.rs`. Every accepted plan includes `target.mm0`,
`proof.mm1`, `proof.mmb`, `impl.rs`, `native` and `report.json`.
[Rust](src/main.rs) supplies the flags and count, binds each slot to
its path and handles staging, verification and publication.

Witness preparation, SSA projection and driver checks step through the same
absolute function numbers. For each function the Omega plan schedules
the circuit check in finite mode, then sampling, optional replay and the
coverage report. Verus checks the cursor, the correspondence between
definitions and SSA views, and the stage order. Rust runs these stages,
compares native results with the interpreter, calls L0 and stops at the
first error before publication.

[The row rules](bootstrap/emit.omega) drive both witness builds and replay.
After checking arity, they select predicate nodes, preconditions, any
countdown (including the last failed test), then guards in order. If the
second of three balances is too small, the trace includes the first two
guard comparisons and skips the third, the body and local bounds. On
success, local bounds follow the body. An active identity with no loop,
no nodes and just one conversion also records its output comparisons.

Each `row` request carries the next phase, its action and the data to read.
For node stages it gives the SSA range. For comparisons it selects one
of the four tables in order of premises, guards, local checks and output
comparisons. The countdown action checks for a first input and a positive
guard when it is reached, after the premises have passed.
The shared witness and replay recorder sends the actual outcome of each
read to `row_reply`. A successful read commits its phase. A failed guard
ends the fallback row at its recorded deficit. A read error returns the
original diagnostic before any later phase runs.
[Verus](src/backend.rs) reconstructs the required sequence from
the function and the actual input, independently of the generated index.
Each stage must start with the previous words and conversions. Only an
active row can continue. A failed guard ends the row at that comparison.

For each comparison, `row_test` supplies the action, record count, operation and both operands.
A test of `x <= y` records `y - x`, including the first guard deficit.
A failed precondition or local bound stops before the offending pair.
The supplementary identity uses `x - y`. [Verus](src/backend.rs) proves
that `record_bounds` reads each operand from the supplied inputs, constants
or temporaries and appends exactly the indicated prefix, preserving all
earlier cells. An invalid reference stops at the first unreadable pair.

The compiler uses the same [Omega cursor](bootstrap/ssa.omega) to select
an index or stop at the end of the supplied table. It covers comparisons,
arithmetic records, contract equalities, node arguments, nodes, local checks
and proof collection. When a zero comparison needs
the representative table, [the verdict](bootstrap/validation.omega)
requests it once and retries the same equality before advancing.
Verus checks every equality accepted so far, including those checked
before the table was built. This assumes that the table preserves
values and that the supplied nodes obey the zero identities. For each
accepted local check both operands must resolve. Their ranges, identity
or a declared comparison must justify the order. A call outside a loop
can also use a path through the supplied comparisons.

The caller still supplies the tables. For example, dropping the second
premise of `xor_site` removes `last <= 6` from both MM0 and MM1.
The remaining proof can verify. Checking completeness also requires
comparing the recorded operations against the original premises.

Each row needs at least two conversions. Rows in one build or replay batch
share 4,072 slots. Replay names keep their absolute input numbers across
batches. For each conversion the rules check the MM0 declaration before
the MM1 instruction. Each file has an 8 MiB limit, including the three
closing bytes of the MM1 script.

[Omega](bootstrap/proof_bits.omega) specifies both field lists for a conversion.
MM0 reads the name, expected digits and actual bit expression. MM1 reads
the same name, operation, left operand, right operand and result magnitude.
For example, swapping 1 and 2 preserves the sum 3 but changes the bit
expression and the MM1 call. [proof_rows](bootstrap/emit.omega) supplies
nine layouts. Three of them give the complete names `@_witness`, `@_trace@`
and `@_sound`. [row_fields](bootstrap/proof_bits.omega) selects the arithmetic
templates and orders their arguments. [proof_part](bootstrap/emit.omega)
requests the theorem name and bit expressions before either line. For a line
it returns the next cursor, destination, template, field range and decimal
request. Rust
returns the destination's byte length after writing each line. Omega uses
that reply to request the next line, finish the pair or report which file overflowed.
The [writer](src/backend.rs) writes the MM0 declaration before requesting
the matching MM1 instruction. If the declaration exceeds its limit,
that error takes precedence over an invalid MM1 template or an MM1 overflow.
A malformed theorem name is rejected during preparation, before the
declaration is written. Both files keep their original contents.
[proof_frame](bootstrap/emit.omega)
selects the name template and fields. Every theorem name uses the label
first. The middle form also requests a decimal index.
For example, reversing the two arguments of `xor_site_trace1` gives
`1_tracexor_site`. Both files can agree on that spelling and still fail
when the MM1 compiler reads the name.

For each conversion, [proof_read](bootstrap/proof_bits.omega) reads the three
numbers, sign and initial carry from `row_output`.
`proof_part` uses that same row and the reported length to advance and reserves
three bytes for the MM1 closing delimiter. Rust joins each low and high word.
MM0 uses those numbers for its bit expression. Once the declaration fits,
the MM1 part requests decimal encodings of the same operands and result magnitude.
Swapping only the MM1 operands of `5 - 6` would leave its call claiming
that `6 - 5` gives −1, even though MM0 stayed correct. [Verus](src/backend.rs)
checks the decoded numbers and both emitted lines against the original
operation and operands. The same renderer
reads the indices for proof frames, theorem names and [Rust templates](bootstrap/rust.omega)
as it reaches each placeholder. Rust supplies the source bytes and appends
each selected field verbatim.

[first_occurrence](bootstrap/program.omega) selects whether to request an
exact key from the ordered node table. A hit returns the earlier node.
A miss stores the current node. For proof rows, the key includes the
operation, both operands and the incoming bit, and leaves out the low or
high projection. The two projections can therefore share one calculation.
Rust looks up the exact key and performs the requested write. Verus checks
the selected position and the unchanged table on a hit or skipped lookup.

For a witness file and for every replay part, [proof_frame](bootstrap/emit.omega)
selects the raw MM0 prefix and the ordered fields of the MM1 opening.
MM0 starts with the genesis specification. MM1 starts with the same bytes,
then the arithmetic tactic and `do {`. Omitting the tactic leaves the
arithmetic calls intact but makes `arithmetic` undefined when compiling MM1.
The closing frame adds `};` and a newline only to MM1. The same plan selects
the theorem names and replay labels. A replay label uses the absolute row
index, including at the start of a new part. Rust encodes a decimal value
when the plan requests it, copies the selected bytes and expands the
templates. Placeholders in supplied bytes stay literal.
[Verus](src/backend.rs) checks these bindings relative to the supplied
resources and templates. The host still supplies the actual files.

[row_input](bootstrap/proof_bits.omega) widens the two operands to
`[x,1]` and `[y,0]` in low-word-first order. Adding `2^64` to `x` lets
one subtraction fit even when `x < y`. `row_output` sets the initial carry
or borrow to zero and supplies the sign and three ordered pairs of words.
For `3 - 9` the pairs are `[3,0]`, `[9,0]` and `[6,0]`. MM0 uses the
original operands from the first two pairs. Rust renders all three as
unsigned decimal numbers in order. MM1 uses the negative template to
write the last one as `{0 - 6}`.
For `MAX + 1` the other template prints `[0,1]` as `18446744073709551616`.
Verus checks the signed result against the original operands and operation.

For Rust output the signature and paired fields carry two numbers.
Driver dispatch and single numeric fields supply only one. The writer
formats the supplied values without checking template numbers again.

[Verus](src/backend.rs) checks the template columns and the entire
`write_trace` loop. Every successful pair uses the same theorem name
at the same position, both original operands and the exact signed result.
Each pair starts with zero carry or borrow. Verus rules out an arithmetic
term error for the supplied operands. Slot, layout and capacity errors
remain possible. An error restores both buffers to their contents before
this trace.
The proof of each pair starts with the supplied label and cells.

A definition supplies its witness. A replay supplies an input row and the
absolute label of its current cursor. [`proof_record`](bootstrap/delivery.omega)
selects both the source of the label and the source of the operands. It checks
shape before arity and retains any row already recorded for the next part.
A replay cursor advances its label and input
together when a row commits. A function named `replay256` may
add 1 and 2 in its witness, while
replay row 256 adds 13 and 28. Both labels match, but the results must be
3 and 41 respectively. An empty row still counts as a supplied row and
fails the two-input arity check. The science checker reconstructs the
expected operands from the checkpoints and checks both proof files.

[`replay_batch` and `replay_span`](bootstrap/delivery.omega) admit a full batch
of 256 input rows or the final nonempty partial batch. Rust decodes the JSON
and supplies the space left in the machine's index range. The consumer
receives the checked absolute range before another batch can be read.

For each complete row, `row_space` receives the replay flag, occupied slots
and row length. It returns an action, the count after that action and the
number of slots available before the row. A witness that needs one more
slot fails at that offset. Only replay may move a complete row to another
file. `byte_space` checks the separate byte limit of each file using the
actual stored and pending lengths. It caps both operands above the maximum
budget before addition, so even a maximal word yields the correct rejection.
[Verus](src/backend.rs) proves that a successful append commits exactly
that many conversions in total. A split or error leaves the count and
both byte buffers unchanged. The `replay_part` proof links the generated
opening and closing layouts to all the paired rows in between. Their
absolute numbers are consecutive. A part ends at the batch boundary
or before a complete row that fits only in a fresh part. The next part
uses those same pending cells first. For example, countdown inputs
1024 and 1010 take 2050 and 2022 slots. Input 0 then opens a new part
with two conversions. [`replay_cursor`](bootstrap/delivery.omega) selects
whether to read again, clear an appended row, or return a continuation.
Only a successful append advances the cursor and clears the saved cells.
A deferred row keeps both its cells and absolute label for the next part.
Verus checks the generated decision and the resulting row range.

[trace_node](bootstrap/rewrite.omega) chooses the operations, operand order
and number of conversions. For both witnesses and replay,
[proof_slot](bootstrap/emit.omega) selects the name frame, the source
record and the next position for each MM0/MM1 pair. The record index
also names the intermediate theorem. With inputs 9 and 4, bounds
`x >= y && x <= 10` and return value `x + 1`, the three records must
describe `9 - 4`, `10 - 9` and `9 + 1` in that order. Verus checks the
sequence against the original records. Checking a proof against a
specification generated from the same wrong row can miss a wiring error.
The rule advances only after both lines succeed and reports completion at
the exact end of a trace with 2 to 4,072 conversions. It rejects shorter or
longer traces and positions past the end. A failed write makes the rule
request restoration of both buffers to their saved lengths before the
whole trace. A selection records the difference of the compared words
and the selected value. A limb records its arithmetic and the incoming
carry or borrow. The low word and its flag share a single recording of
the same operation, operands and carry, whichever appears first in the
body. An inlined condition with no low result still records both operations.

[The SSA rules](bootstrap/ssa.omega) encode ordinary addition, its low
word and carry as 0 through 2. Subtraction, its low word and borrow use
3 through 5. Selection uses 6. Inlining, predicate admission, Rust and
proof emission, and circuit lowering use the same decoded fields. Rust
supplies the node variant and operands, then binds the returned fields.
[Verus](src/backend.rs) checks each interpretation against the original
node, including the high output and the order of both selection arms.

[operand_pair](bootstrap/operand.omega) selects the next of four operands
and the two positions for its source and value, counted from the end of
the record. Node lookup, condition matching and ordering, proof paths,
Rust emission and repeated-word detection share this layout. Rust supplies
the operands and writes the indicated positions. [Verus](src/ir.rs)
checks the untouched header and each pair against its original operand.
For example, parameter zero, the literal zero and temporary zero have
distinct sources even though their numeric fields all contain zero.
[emit_plan](bootstrap/ssa.omega)
reads the third pair for a limb's incoming bit and chooses the statement,
bit check and operation class used by SMT. For a selection, `statement_plan`
reads the first two pairs as left and right. Reversing them would turn
`remaining <= 0` into an always true test and lose the last matching wire
in [pull_site](bootstrap/rewrite.omega).
[trace_kind](bootstrap/ssa.omega) sets the operand count, arithmetic
direction, result mode and recording policy from the original SSA tag.
It shares the node layout with Rust emission and circuit lowering.
[trace_read](bootstrap/rewrite.omega) rejects an invalid predicate before
lookup and requests two, three or four operands in order for each witness
or replay. Rust performs the lookup and reports whether it found all the
requested operands. A selection needs both arms even when only one
contributes to the result.
[trace_input](bootstrap/rewrite.omega) clears unused slots and passes
`[x,2]`, `[y,0]`, `[a,0]` and the fourth word to `trace_node`. Omega returns
the error code, temporary value and two conversion slots with presence flags.
Rust appends the indicated conversions and the temporary only on success.
It computes both `x ± y` and `x ± (y + a)` after adding `2 × 2^64` to `x`.
Both eager branches fit in 128 bits even for an invalid incoming bit.
Exact arithmetic uses `a = 0` and rejects a high word other than 2.
Limb arithmetic requires `a` to be 0 or 1. The second conversion starts
from the low word of the first operation. A selection accepts arbitrary
words in both arms and uses the same chosen word for the temporary and
the second conversion. For MAX + 1 the carry is 1
and the low word is 0. Each gets a temporary even though the body records
the pair once. A predicate borrow always has its own record.
[Verus](src/backend.rs) checks operand lookup, arithmetic, error priority
and the exact additions to both buffers. For each segment given to
`visit`, the proof relates each temporary and its zero, one or two
conversions to the corresponding node in sequence. A failed read keeps
earlier results and appends nothing for the rejected node.
[trace_key](bootstrap/ssa.omega) reads the same four pairs and indexes
only body limbs. It keeps the operation and the first three pairs, including
the incoming bit. Padding cannot replace that bit. For example, two inputs
that happen to hold MAX have different
keys when each is added to 1. A low word and its carry have the same key,
even if other nodes intervene. Rust supplies the current node index and
the first index stored for the key. For a new key both indices are the
current index. `trace_kind` shares the two arithmetic records only when
the first index precedes the current body limb. The same size check
that admits the function to validation bounds this traversal at 4,096
nodes. Verus proves for the entire supplied SSA
that a record is shared exactly when an earlier body limb has those
same sources and operation. The lookup uses the existing nine-word index.

The Omega rules [row_test](bootstrap/emit.omega) and [row_loop](bootstrap/delivery.omega)
return the action, next value, count and two ordered (operation, left, right)
triples. A failed guard still records its deficit.
[proof_result](bootstrap/delivery.omega) converts the count into presence
flags for the same [Rust writer](src/backend.rs) that stores node records.
Verus checks the recorded sequence and value against the original operands.

For example, the first
selection in [xor_site](bootstrap/rewrite.omega) compares 6 with 5 and
keeps 6. Both proof files must record `5 - 6` before `6 + 0`. Swapping
both records can leave a valid proof of a different sequence.

For a countdown, [row_loop](bootstrap/delivery.omega) always records the
guard. An accepted step records the subtraction and returns its result as
the next state. With guard 3 and step 2, the loop tests 5, 3 and 1.
An exclusive exit bound of 1 rejects the last test. A zero step rejects
the first test at 5, but starting at 2 never uses the step.

Given a positive guard, Verus checks `record_countdown` against the
original loop parameters. Each accepted step preserves the invariant
and strictly decreases the state. Both error paths preserve the previous
records and stop immediately after the offending comparison, with the
corresponding error. Rust appends the cells in order and dispatches
the actions. Independent arithmetic rechecks each transition and exit.

[statement_plan](bootstrap/rust.omega) uses that decision once per node
and output mode. It selects an ordered range of fragments and gives each
one a template number and a slice of operand sources. For a subtraction
with an incoming borrow `t1`, executable Rust first checks `t1 <= 1`,
then computes the widened difference and writes the low word or the
outgoing flag. The contract uses signed integers and skips the bit check.
Literal bits 0 and 1 also need no executable check. [Verus](src/backend.rs)
checks the order and exact argument sequence against the original node.
[Omega](bootstrap/rust.omega) binds each source to the statement
number or one complete operand and supplies its prefix and suffix.
For example, the same number can give `0`, `x[0]`, `0u64` or `t0`.
The [same cursor](bootstrap/ssa.omega) visits nodes, live fields and
template rows. It stops before reading the end slot. The field rule
always writes the first value. Only adjacent repeats of the same source
reuse a byte range. Two operand positions with identical text still
occupy separate ranges. Verus checks every spelling, the contiguous
ranges through the last byte and the empty unused slots. Rust stores
the previous source and range, reads the selected row and supplies the
ranges to the renderer. On success Verus checks the append from the first
node through the last row, including numbering from the supplied base.
For example, a slice starting at 99 writes `t99` and then `t100`. A
template error rolls back just the failing row. The proof records of
prior output do not exist at runtime.

The Rust writer, proof generator, finite encoder and replay all borrow the same ordered SSA views. The independent integer evaluator reads the original definitions. [finite_files](bootstrap/rewrite.omega) orders the files for each function. If two functions use substitution, each has its own original circuit and map, but only the first writes the shared lemma. [coverage](bootstrap/scout.omega) counts nodes, obligations and fallback cases. A function with arithmetic must take the active branch at least once. A loop contributes one node to the report. Verus checks the per-function choices given the actual counts and the previous publication state. The host binds slots to paths and bytes and only advances the state after successful writes.

[Proof generation](src/proof.rs) walks the shared function table once.
For each definition, the [verified writer](src/backend.rs) validates the
function, prepares the node plans and writes the witness into both MM0 and
MM1. It preserves function order, checks the cumulative conversion count
and stops on the first error. For example, two functions can both compute
`x - 1` with witness 1. If only the first requires `1 <= x`, the second
can underflow at zero. Verus checks that the file writer returns the second
function's index and the original error from validation, row collection or
block writing. It checks that all preceding functions succeeded. The record
of these replies is erased before execution. Rust formats the diagnostic.

Replay prepares those plans once per batch of up to 256 rows.
Each row starts with empty temporary and conversion buffers. The generated
`row` supplies the next phase and the exact SSA range to visit.
[Verus](src/backend.rs) checks the production traversal and its progress.
On success there is one temporary per node. On fallback only the predicate
prefix has run and the last conversion records a failed guard. This assumes
the supplied SSA, predicate boundary, comparison lists and loop parameters
faithfully describe the function. Rust also handles
the cached templates, genesis, tactic and final UTF-8 checks. It checks
the batch length and absolute range before starting. It requests the next
part only after the consumer accepts the previous one.

## Scalar and register selection

Use a fresh index in `forall`, `exists` and `fold`. In `forall j in 0..2 => x[j] <= j` both uses of `j` refer to the current position. The bounds are zero and one. Reusing an outer parameter as the index is a type error. The index expires with the range.

`fold(i in 0..3, n:U64=0 => n+n+x[i])` visits three lanes in order. For `[1,2,3]`, `n` takes the values 1, 4 and 11. Use a fixed count from 1 to 64 and a scalar or register state. The two local names must be fresh. Each step is expanded into the same checked SSA and counts toward its limits, including overwritten computations. Folds cannot nest or appear inside a quantified range.

The [Omega node table rule](bootstrap/expr.omega) selects the local SSA
slot. Each operation searches the exact index once. A hit wins even when
all 4,096 slots across functions are taken. On a miss, only an unextended
success contract can consult the original body's representatives. The first
such query builds the table. A typed identity such as `x + 0` can return
`x` directly. Reused and newly appended operations retain the requested
width check. Only appending spends a slot.

[Verus](src/ir.rs) checks the lookup, the optional probe, the returned
slot and width obligation, and preservation of the original body and its
cached representatives. Equivalence assumes the values satisfy the body's
operations and literal values. [NodeStore](src/syntax.rs) uses its ordered
nodes and saved body boundary and submits the returned obligation.

A fold that starts at zero may specify its sum as `x[0]+x[1]+x[2]`.
Successful contracts try the original SSA keys first. On a miss,
[Omega](bootstrap/wiring.omega) uses single-word representatives to
recognize `x+0`, `0+x`, `x-0` and same-source subtraction. For example,
`x+(y-y)` retains both operations and the difference has bounds `[0,0]`.
Equal witness values alone cannot justify replacing `y-z` with zero.
[Verus](src/ir.rs) checks the actual table construction for each
prefix, the complete operation keys and the values returned by lookup.
Rust supplies the ordered body and binds temporaries to their definitions.
Width, overflow and call checks remain active. Each same-wire subtraction
can reuse the per-bit reflexive borrow proof. The kernel checks the
derived clauses. Multiword borrows keep their original rules.

When both operands of a selection test resolve to constants, the
contract can use the selected word. For example, reading slot 2 of
`[0,0,x]` after inlining matches `x`. This assumes each literal has its
stated value. Both arms retain their SSA operations and checks.
The generated rule returns the selected operand slot or the arity of a
complete lookup key. The key for an unresolved choice includes both
arms. The key for a binary operation has two operands. Rust follows the
returned slots and reads their representatives. Verus checks the
selected source and the resulting full key against the original node.

For a `U64` success equation, `(x+y)+(x+z)` can also match
`(x+x)+(y+z)`. You can group the first operand in `(y+z)+x==result`
or enclose the entire condition in `(result==x+(y+z))`.
[Omega](bootstrap/word.omega) splits only single-word additions and drops
literal zero. It adds each count as two words and rejects a nonzero high
word. [The row rule](bootstrap/validation.omega) uses both replies to
decide whether to reject, skip, replace or append the row. Rust stores
the returned counts after that decision. Verus checks that a rejected
row leaves the table unchanged and that accepted counts preserve the sum.
Two copies of `1` remain distinct from a single `2`. Subtractions,
selections and limb operations retain their original node identities.
Every new node must be an addition reached from the contract sum.
The compiler conservatively rejects regrouping if a width check or
call precondition needs a new temporary.

[Omega's step](bootstrap/operand.omega) uses the task, length and number
of items visited to select the next slot or stop. Building representatives
and collecting local checks run forward. Expanding sums
and restoring borrow paths run backward. For example, given `t0 = x+y`
and `t1 = t0+t0`, expanding `t1` first tells us to count `t0` twice.
[Rust](src/ir.rs) supplies the tables and cursors. Verus checks direction,
bounds and termination for each traversal.

Each source has a row with two counts. [Omega](bootstrap/word.omega) decides
which additions to split and owns the count comparison cursor. A matching
row advances, a mismatch stops at its row, and reaching the end accepts the
comparison. Rust supplies the counts when a row is available. A body addition is split
when either side uses it. Only a live addition on the written side can
extend the body. A count above `2^64 - 1` stops the match. Every lookup
hit is checked for a valid slot and the complete source identity.

[Verus](src/ir.rs) interprets addition over natural numbers. Each
split and count update preserves both totals. On acceptance the totals
are equal and every added node is bounded by the checked total. This
assumes the supplied SSA and body boundary, bindings of temporaries to
their operations and the original overflow checks. The proof establishes
soundness on acceptance. Missed directory entries could still cause a
valid grouping to be rejected. Executable operations and their checks
stay in their original order.

`select(a <= b, yes, no)` returns `yes` when the unsigned comparison holds.
The two comparison operands must be scalars. Equality uses both unsigned
comparisons. The result arms can be matching scalars or registers with
the same lane count and width. A single lane still forms a register.
For example, with `p:Reg[2,8]`, `select(bit == 0, p, [11,22])` returns
both lanes of `p` or the pair `[11,22]`. Each literal must fit its lane.
Both arms keep their arithmetic, width and call checks even when the
result is unused.

[order_plan](bootstrap/expr.omega) starts at the lowest word and selects
the operands and next position for each comparison node. A tie keeps the
previous decision. For example, with the low word first, `[0,1]` exceeds
`[MAX,0]` but precedes `[1,1]`. The low word of `<=` needs only one test.
Equality and all higher words also need the reverse test.
The same plan serves cache lookup and a fresh comparison. Lookup only
requests the existing node. A fresh step requests binding the node and
checking the returned word's width before advancing the comparison.
[seed](bootstrap/wiring.omega) selects a scalar arm directly or shares a
single Boolean result across the words of a wide scalar or register.
On a complete projection hit it skips the comparison nodes and requests
a width check for every reused word, including a single scalar.
[The output plan](bootstrap/body.omega) supplies an ordered list of
actions for each lane. The host reads the selected source, checks its
width when requested, and appends the same word when requested. A failed
bind or check stops the plan at that lane. The scalar path appends the
comparison result once. The cached path checks each existing lane in
order without adding new nodes or lanes.

[select_word](bootstrap/wiring.omega) supplies the same true and false
values (1 and 0) when building the comparison and matching the contract.
Rust binds the selector, pivot and two arms. Omega orders the comparison
as `1 <= flag` for each output word and `index <= position` for a table.
For example, rebuilding [row_output](bootstrap/proof_bits.omega) must keep
both words of the subtraction for `0 - 1` (negative, MM1 template 3)
and both words of the addition for `0 + 1` (positive, template 6).

[Verus](src/syntax.rs) checks advancement, the effect of each emitted node
on the selected arm, and the complete comparison against unsigned integers
with up to 64 words. Both construction and contract lookup use the same
output positions and operand pairs. Omega stops before reading past the
last word and selects the true arm only for the first test. Rust supplies
the SSA reference it just built or found. Omega uses it even on the second
test of word zero. For `3 == 4`, the successful `3 <= 4` must preserve the
failure of `4 <= 3`. Each single-word selection still records two
arithmetic conversions for MM0 verification on the witness.

An ordinary or guarded success contract can describe
`select(n==1,[0,2],[2,0])` as `[select(n==1,0,2),select(n==1,2,0)]`,
or use the two forms in reverse. [Omega](bootstrap/ssa.omega) enables
reuse only while the body node count is unchanged. When both forms
exist, the compiler records a pair for nested selections and equality
checks. [Omega](bootstrap/terminal.omega) tries the original operands
first. After a miss it advances the last operand with an unused
alternative, in the order left, right, true arm, false arm. At most
16 complete keys can be tried. No lookup creates a node.

[Omega](bootstrap/ssa.omega) starts eligible lookups at the shared flag
and walks the lanes in order. Rust reports the previous instruction,
whether it found the flag and the latest lane, and whether the table
contains equivalents. The Omega rule chooses the next instruction,
slot and scalar retry permission. A missing flag still permits direct
register comparisons. A missing lane ends the search and discards the
partial result. Earlier pairs of equivalent nodes remain available.
If a register lane has no shared result, the compiler must try the
direct comparison for that lane. For example, the first lane of
`select(x<=7,[2,3],[4,5])` can reuse a shared result while the second
uses `select(x<=7,3,5)`. The outputs at 7 and 8 are `[2,3]` and `[4,5]`.
Verus tracks the first matching node at every step until the comparison
is complete or the next key is unavailable. The trace exists only in
the proof. For an eligible register contract, Verus also checks that a
failed lookup has a specific missing lane, with neither a shared nor a
direct match in the table at that point. A missing scalar projection resumes
ordinary elaboration with all intermediate width checks. The store checks
the body length against its actual index and retains the retry decision
for scalar contracts with known equivalent nodes. For example, if a
scalar and lane zero compute the same inner choice, an outer choice can
refer to either one. Using lane one still requires its own match.
When retry is enabled and a matching key exists, Verus checks that
binding returns the first matching node without appending a node or
a width check. This relies on the supplied equivalences being sound.
[Verus](src/syntax.rs) checks the whole comparison from low to high
words, the selected value of every returned lane, and preservation of
equivalent pairs even when a later lane is missing. For example, if
`x + y` is a 128-bit addition, the low word of `1 + 2` is 3. The
selection proof uses only selection rows in the actual index. It
leaves the low word and carry to the arithmetic semantics.

For each result, [seed](bootstrap/wiring.omega) chooses once whether to
return the scalar directly, check every reused word of a complete contract
match, or project each word using one shared flag. [node_step](bootstrap/ssa.omega)
supplies the current position and the next one. Choosing between `[3,5]` and
`[7,9]` reads 5 or 9 at position 1. Inlining, interval validation and
the [proof trace](src/backend.rs) share [one generated plan](bootstrap/word.omega).
It admits the whole operand row before any read and supplies each source
together with its index or literal. For example, temporary 1 reads position 1
in the saved values, and interval validation uses the same position to find its
definition. A selection requires both alternatives even when the first wins.
Verus checks the comparison loop, bindings, projections, width requests
and operand reads. This assumes correctly typed pairs in
source order, faithful lookup, interning and enforcement of checks, and
correct reads of zero, one and selection nodes. Arithmetic and call checks
from both arms stay in force. The ordinary path still enforces fallback
restrictions.

Consider [pull_site](bootstrap/rewrite.omega). Before consuming a site it
computes `select(remaining<=1,1,remaining)-1`. For counts 0, 1, 2 and 65535
the subtraction gives 0, 0, 1 and 65534. Swapping the arms would let the
subtraction see zero even if a later choice discards the result.
[definition](bootstrap/rewrite.omega) permits a lookup only when enabled
and the operand is a temporary in the supplied prefix. Selection projections,
equivalent words, interval checks and borrow checks share that rule through
[the SSA interface](src/ir.rs). Only temporary 0 can read definition 0.
Parameter 0 and the literal 0 cannot. [same_key](bootstrap/word.omega) compares
both the kind and the full value or slot. For example, after resolving
`t0 = x + 0`, the compiler can cancel `t0 - x`. It cannot infer that
`t0 - 0` vanishes just because `x` is parameter 0.

Rust supplies the stored node. [Verus](src/backend.rs)
checks the request and the resulting interval against the original SSA.
The proof assumes the operand values fit their incoming intervals and
recorded additions. Missing operands on either arm fail at that node.

For a single word, Rust supplies the four keys, offsets and intervals in
SSA order. [choice_inputs](bootstrap/word.omega) compares the kind and
full value or slot, determines which arms are possible and selects the
endpoints. [choice_true](bootstrap/interval.omega) tightens the inclusive
arm and passes its bounds with the reversed operands to `choice_range`.
That last step applies the strict limits and joins the results. With
`a <= b`, returning `a` limits the result
from above by the high end of `b`. Returning `b` limits it from below by
the low end of `a`. On the false arm, `a` exceeds `b` by at least one.
That raises the lower bound for `a` and lowers the upper bound for `b`.
For example, `select(y<=5,5,y)` is at least 5. [select_join](bootstrap/interval.omega)
combines both ranges unless a common source or separate ranges settle
the comparison. Verus checks both endpoints. Both `select(y<=7,y,7)` and
`select(8<=y,7,y)` therefore meet a call requirement of at most 7.
All intermediate arithmetic and the call itself are still checked.

For example, suppose a call needs a value at most 7. For
`select(x<=y,x,0)` with both inputs in `0..=9`, the upper endpoint
is 9. Taking the lower endpoint of `y` by mistake would admit the
call even though `x=8, y=9` passes 8. Restricting `y` to `0..=7`
makes the call valid. Verus checks the exact joined interval against
the original operands and proves it contains every possible result
given the incoming ranges and the verified offsets.

[offset_source](bootstrap/word.omega) looks through one checked exact
addition of a literal on either side. For a common base, `select_order`
compares the two offsets, so `x<=x+1` holds whenever the sum fits.
For a branch returning `x+2` under `x+1<=y`, the upper bound becomes
at most `high(y)+1`. [shift](bootstrap/interval.omega) starts each endpoint
at `2^64 + bound`, subtracts the old offset and adds the new one in
`Nat[128]`. The high word distinguishes values below, within and above
`U64`. A strict step of one can reach the nearest boundary from outside.
[clamp](bootstrap/interval.omega) accounts for this step and saturates at zero
or `MAX`. Verus checks the result with unbounded integers. A wrapping limb
keeps its own identity. The analysis does not flatten chains of sums.

[Token classification](bootstrap/tokens.omega) uses this expression for
byte classes and longest compound operators. For example, when the first
two bytes are `==`, a third byte of `>` changes the length from two to three.

## Scope

An explicit witness must supply every argument in parameter order. Preconditions are finite conjunctions of non-strict inequalities over inputs and literals. Postconditions compare the returned expression to the same normalized SSA terms. The guarded form checks the conjunction on success and its existential failure on the original state. The failure branch and its postcondition can only use inputs, aliases and constants. A calculation there is rejected even if the returned value ignores it, since this IR only executes arithmetic when the guard holds. Numeric shifts are constant. Branches and quantifiers use the forms shown in the examples. Unsupported forms fail.

When a supplied witness or replay row violates a precondition, the compiler
reports `INVALID_INPUT` and the first failed comparison. For example,
`[7,2]` exceeds the high-word limit for `Nat[65]` (`2 > 1`).
Replay labels are zero based across batches. `replay256` means row 257.
`VACUOUS_PRECONDITION` indicates conflicting bounds or an unsatisfiable
witness search. Solver timeouts and unknown results remain separate errors.

Every exact single-word addition requires an upper bound that fits U64. Subtraction requires ordered intervals, equal operands or a matching input or branch comparison. Even unused operations are checked. Unresolved conditions return `PROOF_GAP`. Generated Rust checks preconditions, then uses checked arithmetic. Differential execution includes the witness, boundary values and deterministic pseudorandom valid inputs, with a minimum of 1,000 cases per function.

The MM0 profile has **zero axioms**. Each exported theorem converts an expected bit-string observation into the corresponding cell expression on one witness. The first and last steps carry the required `_witness` and `_sound` names. Intermediate observations use `_traceN`. MM0 checks each conversion independently. The names give no unconditional truth, universal contract proof, or proof of the compiler's translation. Auditors must compare the operand bits and trace ordering to the SSA and witness. The compiler checks these separately from L0.

The registered strict Verus root [src/limits.rs](src/limits.rs) covers the arithmetic checks, reference operations, range selection and the single-literal scan in the proof producer. The language and trace translators, differential case encoding and process I/O remain outside that proof. [Behavior tests](tests/behavior.rs) and the native differential runs exercise these boundaries.

## Bootstrap

[The proof bit module](bootstrap/proof_bits.omega) drives the concrete proof from the low bit up. A single `bit_check` call names the MM0 cell using the original bits, computes the digit and outgoing carry or borrow, and returns the two frames or a terminal. For subtraction the second input and incoming borrow are complemented. A sum of at least two then means no borrow. When both inputs run out, the terminal layout gives `n0` for zero, `( b1 n0 )` for a carry or `deficit` for a borrow. For example, `0 - 1` produces `( s010 dead deficit )`. The conversion for `0 + 0` ends immediately.

The compiler emits [the Rust module](src/generated_proof_bits.rs) and its contracts from the same SSA nodes. [Verus](src/backend.rs) independently checks the name, branch and signed arithmetic at each step, including the terminal value. Tests cover all 16 bit combinations.

For a live bit, `bit_frame` supplies seven bytes for the expected digit and fourteen for
the cell. It sets the insertion points to 5 in the first array and 7 or 12
in the second, before or after `dead`. At the end, `bit_tail` supplies the
terminal bytes and their length. Both strings use exactly that prefix.
`proof_value` converts the generated row's sign and magnitude to two
two's-complement words. A zero low word propagates the increment into
the high word. The proof writer keeps this pair from the first check
through the terminal. Rust supplies each word's half and low bit.
Omega shifts the bit between the words and extends the high sign bit.
Verus checks the initial signed value against the original operands and
checks `n = bit + 2 * quotient` for the full signed range. Only two
all-ones words close a borrow. A carry requires
`[1, 0]`, so `1 + 2^64` fails. A mismatch returns
`PROOF_GAP`. [Verus](src/backend.rs) proves that `write_terms` succeeds
exactly for the arithmetic result, appends both complete MM0 expressions
in order and returns the MM1 operation tag. `bit_check` passes both halved
operands, the new carry or borrow and the signed quotient to the next
column together. For example, the second column of 5−6 borrows from the
third. Rust stores up to 64 pairs of frames. At the terminal, `bit_resume`
selects each pair to close, starting with the innermost. `bit_slices`
selects both prefix ranges while descending and both suffix ranges while
closing. Rust copies the selected bytes. Verus checks both ranges and
that the pending suffixes complete both expressions. [Rust](src/proof.rs) supplies
the operands, checks UTF-8 and discards both private
buffers on error. This proof covers one conversion given those inputs.

The same module chooses the wiring for NOT, AND, OR and XOR. It emits up to four pairs of input slots. [Verus](src/backend.rs) checks every slot bound and all Boolean assignments consistent with constant and shared wires. Equal nonconstant XOR inputs keep all four steps for the OS01 substitution proof.

The generated `wire_key` sorts the two NAND inputs. `wire_slot` accepts only existing operands and selects reuse, append, or append with a two-way complement entry for tied inputs. At wire 65,535 a full table can reuse a gate but cannot append one. Both OC01 emission and OS01 reconstruction use these rules. `inverse` chooses a constant, a cached complement or a new tied NAND. Verus checks these decisions. [Rust](src/finite.rs) stores gates and substitution sites and looks up the entries. The proof assumes each lookup returns the correct entry.

[chain_edge](bootstrap/delivery.omega) skips the premise and repeated triples on each ordered path. For `a <= b <= c <= d`, proving both `c-a` and `d-a` uses the first 64 borrow rows once. [sum_index](bootstrap/validation.omega) restricts cancellation to a subtraction from an earlier temporary. The matching sum must be exact. The compiler keeps the ordinary proof when the input bounds cover the payment. [xor_rule](bootstrap/lrat.omega) supplies the seven gates and proof pins of the substitution lemma. Verus checks the individual decisions and the exact comparator layout. Rust supplies the ordered paths, prior definitions and set membership. L0 checks the resulting proofs.

[Gate actions](bootstrap/column.omega) stop, copy, invert or request a
NAND. [Bit actions](bootstrap/wiring.omega) check each opcode and input
against the last filled slot, including unused rows. [Verus](src/backend.rs)
checks the values on the returned wires for the executed gate sequence,
both outputs of a seven-row bit plan, and the compact borrow chain of
five NANDs or its unchanged input. For each fixed input this assumes
Rust returns wires with the stated NAND and complement values and stores
the requested sites. The proof does not verify the cache implementation.
L0 still checks the serialized circuit, witnesses and proofs.

[Record layouts](bootstrap/column.omega) write wire 256 as `00 01`.
The 12-byte OC01 header contains the tag, input and gate counts, then
the filter and violation wires. Each NAND adds four bytes in operand
order. OS01 starts with its tag, then one two-byte image per original
gate and ten bytes per site (output ID and four bindings). Each witness
word occupies eight bytes, least significant byte first.

[Verus](src/backend.rs) reads the fields back and proves the complete
OC01 header, length and every gate in order. The caller asserts that
the gate count fits in a `u16`. Verus also checks the witness length
and word order, including the second copy of the original inputs for
a countdown. This proof assumes at most `usize::MAX / 16` words.
The compiler's input limits keep the word count below that bound.

For OS01, Verus checks the entire byte sequence against the supplied
tables, each limited to 65,535 entries. With `g` original gates and `s`
sites, the length is `4 + 2*g + 10*s`. The proof reads back the tag,
image `i` at `4 + 2*i` and all five fields of site `j` at `4 + 2*g + 10*j`.
[Rust](src/finite.rs) supplies the gate images and the sites in increasing
output order. The independent kernel checks them against the circuits.

If lowering a function with a selection fills the OC01 table and needs another wire, the compiler rebuilds once with [borrow_gates](bootstrap/column.omega). Comparisons in opposite directions share `NAND(x,y)` and both directional tests. Verus checks the outgoing borrow against `x < y + incoming`. Layouts that already fit keep their wire numbers. The 4096-bit `select(x<=y,7,y)` test uses 8,192 input wires and 53,571 gates, or 61,765 wires including the constants. The kernel checks the full circuit, witness and LRAT proof under the same limits.

[Omega](bootstrap/word.omega) checks a full row of operands before any
storage is read. Inlining, range validation, concrete proofs and OC01
wiring use the same reader with their respective tables. Each live slot
carries its source and exact address or literal. Padding is never read.
The same source rule applies the 1,023-word limit when reading OC01 pins.
[The pin location](bootstrap/wiring.omega) supplies the bit offset or the
unchanged literal or table index. [Column operations](bootstrap/column.omega)
assign individual wires. Parameter 0 ends at wire 66 and parameter 1 starts
at 67. Rust supplies the tables, extracts literal bits and stores the
results. Verus checks the source, all 64 positions and the accumulator,
branch and fault returned by each comparison.

For ordinary functions and countdowns, Omega supplies five fields per row
of the wiring plan. They identify the action, the first index, the exclusive
end and two operands. The same [loop](src/backend.rs) skips empty ranges and
stops on the first error. Verus proves that successful traversal issues each
call in order, assuming the host records one call per visit.
For ordinary graphs, Omega also converts the checked word count to
64 input pins per word. A graph with 1,023 words has 65,472 input pins.
Verus checks the conversion fits the OC01 address space with two constant
wires reserved.

The [connection rule](bootstrap/lrat.omega) selects an action, two addresses,
an accumulator and an enable wire. [Omega](bootstrap/ssa.omega) checks
the selected table length, the next SSA index and both countdown operands.
Only a decrement needs an address for writing the next state. A guard
inversion either saves the fallback flag or reports a missing guard
failure on an enabled branch. [Operand lookup](bootstrap/body.omega)
rejects undeclared inputs, input numbers above 1022 and unfinished SSA
rows before reading their wires. Rust supplies the tables and their sizes,
executes gate requests and stores results. [Verus](src/backend.rs) checks
the original request, including aliased slots, the appended SSA value,
the decrement without borrow and which slots remain untouched.

[Wiring rules](bootstrap/wiring.omega) initialize the filter and active wires
to true and the fallback to false. The fourth wire starts false for guard
failures and true for unconditional induction checks. `compare_target`
selects the accumulator or branch to update, preserves the source of
a local bound and sends equalities through 64 pairs of mismatch wires.
For each bit, `exit_pair` lists left-only before right-only and skips wire
1 (constant false). Verus checks the ordered calls from bit 0 through 63
before the host merges duplicates. For a live check, identical operands
take priority over a recorded selection.
Verus checks these decisions and proves that the final fault wire is true
exactly when some supplied fault is true, including an empty list. This
assumes that [Rust](src/finite.rs) stores and returns the full ordered fault
set, supplies accurate selection membership and respects the NAND cache
contract. Whole-circuit equivalence to the source remains unproved.

[OC01 wiring](bootstrap/wiring.omega) chooses the word order, incoming
flag and gate sequence. To test `x <= y`, it subtracts `x` from `y` and
negates the final borrow. A violation uses that borrow directly. For each
bit, `0 - 1` gives both a one and a borrow. A flag-only step omits the two
parity gates. Selection keeps one arm per bit. A postcondition records
both directions of inequality under the corresponding branch.

The same module schedules the predicate prefix, input filter, guard,
body, local checks and both exits. Only high subtraction outputs can
precede the filter. The guard and the disjunction of its violations
must agree on opposite branches. Subtracting 2 from 1 on a disabled
path leaves the fallback valid. On the active path even an unused
`Nat[8]` addition of 1 to 255 raises a fault. A live local check on
equal operands uses the reflexive proof before considering a split
on a saved selection.

A countdown has two inputs. The original precondition applies to the
initial value. The other input ranges over all states up to the smaller
of the inferred bound and the invariant. The generated schedule checks
initialization, then borrow, strict decrease and preservation on a
running step, and the exit bound on a stopped step. With initial value
11 and a guard and step of 3, state 2 must satisfy the exit bound and
state 3 must decrease, even though repeated subtraction from 11 never
visits 3. Verus checks the order, operand sources and branch conditions.

[Verus](src/backend.rs) follows the actual arithmetic circuit through
all 64 positions. At each step the low bits plus the outgoing carry
(or minus the outgoing borrow) at its binary weight equal the exact
integer result so far. For flag-only chains the proof bounds the
unwritten residue and checks the returned flag and its polarity.
[Rust](src/finite.rs) supplies the SSA operands, nonzero wire numbers,
mode and consistent cache entries. The verified branch loop binds each
selected bit and both mismatch directions to the same branch wire.
The host stores the reported faults and generates the proof.
The kernel checks the submitted certificates.

[Token rules](bootstrap/tokens.omega) classify bytes, choose the longest operator and decide when to extend or finish a word, skip whitespace or consume a comment. After a continue event, `ascii_run` reads full eight-byte blocks using a left fold. It stops before a delimiter, a mode change or a non-ASCII byte. The single-character scanner handles the next transition and any short tail.

For each source or model byte, [digit_inputs](bootstrap/tokens.omega) uses
`decimal_path` to select the valid range and bound both arithmetic inputs.
`read_digit` returns the acceptance flag and value. At prefix
1844674407370955161, only digits 0 through 5 fit. Both arms stay in range
even for invalid bytes. [Verus](src/syntax.rs) proves that
`read_decimal` accepts exactly nonempty sequences of ASCII digits whose
value fits in a U64 and returns that value. Source literals may have leading
zeroes. Solver model names still require the exact spelling of each index.

Tests cover every byte at each of eight positions in all three modes. They compare the linked classifier with an independent grammar on all 256 bytes and all 16,777,216 three-byte inputs.

[Expression rules](bootstrap/expr.omega) choose what to read next inside a group or a `select` call. They check declaration bounds before narrowing, infer the width of a literal from its partner or the surrounding expression, and reject incompatible widths and storage shapes. A two-word natural and a pair of register lanes have different carry rules. [Verus contracts](src/syntax.rs) independently specify these decisions. Tests cover 84 parser state and symbol pairs, all supported widths, and every lane count in scalar and register contexts. The generated rules also permit reusing an existing node when the table is full.

[Operand rules](bootstrap/vocabulary.omega) distinguish names from built-ins
using complete tokens and lookahead. For instance, `fold(x)` can call
an earlier function, while `fold(i in 0..2, n:U64=0 => n+x[i])` binds
an index and threads the typed state forward. Byte lookup builds selects
in reverse order. [Operand rules](bootstrap/operand.omega) select register lanes and wide scalar
words, check shift bounds and choose single-word or multiword arithmetic.
For `x:Reg[2,8]`, `x[1]` has width 8 and `x[2]` is out of range.

The operand module selects the setup sequence for a dynamic lookup.
A register checks its index and literal widths before reading the last
slot as its initial value. Each generated selection also checks its
result width. Text starts with zero and needs no bounds or width check.
[Verus](src/syntax.rs) checks the order and ties each selection to the
original index and operands. Rust supplies the table and performs the
requested reads and writes.

The [Omega lookahead rule](bootstrap/vocabulary.omega) requests the second
mark and exact separator only when the head needs them. An unqualified
paired result projection can request the third mark and a fold opener can
request the fourth. A plain numeric token only looks for a shift marker.
The [input rule](bootstrap/scanner.omega) chooses the read operation,
token offset and reply field for each request. The host places the
third or fourth mark in the designated field and returns the full reply
array to the classifier. Verus compares the result with the direct
interpretation of the token prefix.
The [operand tail rules](bootstrap/operand.omega) request each slot after
the checks for the preceding fields. A scalar subscript stops before
reading the index token. A valid index requests the
closing bracket at its own position. An invalid index stops before it.
For a byte expression, an invalid comma stops before the text token, and
invalid text stops before the closing parenthesis. The fourth token distinguishes `fold(i in` from a
call starting with `fold(i`. The [literal rule](bootstrap/statement.omega)
reports an invalid value before a missing shift amount. For `byte(i,"AB"]`
the text rule points to `]` and consumes none of the suffix.
[Verus](src/syntax.rs) checks the actual tokens, literal errors and
cursor against the original input. Rust supplies the token slice,
follows the selected actions and performs the checked shift.

For each straight-line call, [Omega](bootstrap/operand.omega) orders
the arguments, closing parenthesis, SSA nodes, preconditions, inherited
checks and result words. The closing parenthesis is consumed once.
Each `call_step` reads the selected definition's current section lengths
and returns the next item and its position, skipping empty stages.
The call cursor holds the current phase and position. The
[argument rule](bootstrap/validation.omega) reports a type mismatch before
a missing comma or closing parenthesis. For example,
`cycle_axes(cycle_axes(p))` maps `[1,2,3]` to `[3,1,2]` without arithmetic
nodes. An unused call still carries its preconditions and all checked arithmetic.
[Omega](bootstrap/word.omega) admits all operands of a node, both ends of
a bound, or a single result before Rust reads from the arguments and
earlier temporaries. Padding is ignored. A precondition or inherited
check keeps its original origin. For example,
a caller may have computed `q` before inlining a body that computes
`p` then `q`. Substituting `p<=q` must then check slot 1 against slot 0.
[Verus](src/syntax.rs) checks the expansion loop from the closing
parenthesis to the last result. On success each node uses only preceding
bindings, every premise precedes the inherited checks, and all returned
words use the same substitution. The expression reader must also preserve
the declared register flag and bit width. For instance, `Reg[2,8]` and
`Nat[128]` both occupy two words and cannot be interchanged.
The proof trace records requests before
deduplication and is erased at build time.

[Rust](src/front.rs) resolves the callee and provides its definition.
Verus checks the cursor against that same definition on each step.
[NodeStore](src/syntax.rs) registers substituted nodes and bounds.
Verus checks the returned bindings and preserves the order and origin
of the inlined rows. At 4,096 entries
a duplicate still fits and a new pair fails.

[For multiword addition and subtraction](bootstrap/expr.omega), `binding` rejects incompatible storage before `limb_source` reads a word or supplies zero above an unsized literal. [`limb_plan`](bootstrap/proof_bits.omega) starts with zero and passes each carry or borrow to the next word. It requires the final carry or borrow to be zero and selects the live width of a partial top word. For `Nat[65]`, adding one to `[2^64-1,0]` gives `[0,1]`. Adding one to `[2^64-1,1]` would produce `[0,2]`, so the one-bit upper word check rejects it even when the result is unused.

For `x <= span`, the final borrow of `span - x` is zero. This also bounds
the top result word by the top word of `span`. For example, subtracting
`[3,0]` from `[0,1]` at 65 bits gives `[18446744073709551613,0]`.
[Verus](src/backend.rs) checks that both operands and the incoming borrow
match the constrained subtraction. The proof assumes the recorded borrow
values follow the SSA operations and the supplied comparisons hold.
[Rust](src/proof.rs) supplies preconditions and adds guards only on the
success path. The finite circuit still checks the actual result and carry.

[evidence](bootstrap/delivery.omega) supplies the operation, bound table and reply position for arithmetic and
local checks. It tests intervals and identity first, requests a premise only
for a zero carry and requests an active guard after a premise miss. An exact
subtraction or call precondition can then ask for an ordered path. A low subtraction word can
search for its matching zero borrow, first in the premises, then in the
active guards. [borrow_reference](bootstrap/rewrite.omega) reads a definition only for a bound that sets an earlier temporary to zero. Rust supplies the selected table and the lookup result.
Verus connects every accepted reply to the exact operands and scope.

[The shared operand plan](bootstrap/word.omega) resolves the whole live
prefix before the validator reads an interval. [The range rule](bootstrap/scout.omega)
requests an earlier definition only when a selection reads a checked
temporary. Both reads use the same slot. For `select(x+2<=7,x+3,5)`,
this ties the then value to the comparison and establishes the upper
bound 8. Verus checks the original SSA operands, the interval at their
actual slots and the resulting base and offset. Rust reads the tables in
the planned order.

[Verus](src/syntax.rs) independently checks the selected operands, the two SSA nodes per word and the final checks. [The expression reader](src/syntax.rs) walks words from low to high, interns the nodes, passes the previous high output and records bounds. The proof assumes the parser supplies the correct width, position and previous output. Single words and register lanes keep their independent arithmetic.

The [expression pair rules](bootstrap/statement.omega) use the actual operand
count to request the comparison before the result arms. Each typed answer
must match the outstanding stage. Verus checks the bound operands, storage
destination and that the first failure stops the walk with its original error.

[Rust templates](bootstrap/rust.omega) supply scalar statements and operand references for Rust and Verus. [Emission rules](bootstrap/emit.omega) supply MM0 bit terms and declarations, theorem suffixes and MM1 arithmetic calls. The expression `byte(i, "AB")` yields 65 at index zero, 66 at one and zero beyond the last byte. Text uses JSON quoting, contains up to 128 UTF-8 bytes after decoding and excludes embedded zero. The parser lowers this operation into a chain of bounded selects. In the compiler's own layouts, each `@` consumes one field. The writer copies the field without interpreting it again.

The generated [decimal_pair](bootstrap/text.omega) supplies two bytes,
the number of digits to keep, the sign byte and whether to continue.
[decimal_place](bootstrap/tokens.omega) chooses the byte positions and
the start of the valid suffix. The writer retains both zeros in `100`, emits
`0` for either sign of zero
and chooses the minus sign in an LRAT literal such as `-637`. MM1 keeps
its own negative expression `{0 - 637}`. Generated code, width instance
names, SMT queries, theorem and replay numbers use the same decimal digits.
[Rust](src/ir.rs) supplies the quotient and remainders and stores
the bytes in a 40-byte buffer. Verus reads the suffix from left to right
to check its full `u128` value, sign, length and absence of leading zeros.
It also proves the loop terminates. [The writer](src/emit.rs) appends
the suffix to the destination.

For addition, `return x+y` can satisfy `ensures result==y+x`. The generated [node_key](bootstrap/expr.omega) rule returns nine full words. An operation tag distinguishes binary operations, low and high limb outputs and selection. Four pairs preserve operand origins and values. Only addition sorts its first two operands. The incoming carry stays in place, and subtraction and all four selection operands stay ordered.

[Names and SSA keys](src/ir.rs) share one ordered scan. The
[word comparison](bootstrap/terminal.omega) reads the full value and
[prefix](bootstrap/expr.omega) decides when to stop. A first
difference narrows the binary search. Only a match through the ninth word
can reuse an entry. The directory sorts 16-bit row numbers, so the
backends still receive the original node order. A hit reuses the first
slot even at the 4,096-node limit. Rewinding a temporary sum removes the
corresponding rows and directory entries.

[Verus](src/ir.rs) checks the order, coverage, exact hits, misses,
insertion, suffix removal and reuse of the first representative. It also
checks that exchanging the two inputs of an addition preserves its key
and exact sum. [NodeStore](src/syntax.rs) maintains the local body, binds each
temporary to its definition and records each new local check.

[bind_value](bootstrap/ssa.omega) preserves a borrowed source's kind and
full value. Both a reused and a new temporary keep the requested width
check. For example, reusing an eight-bit sum still requires `t0 <= 255`.
Borrowing the source of a proven identity such as `x+0` reuses the
existing checks. The generated insertion plan selects whether to consult
the frozen body after an exact miss. On append it returns the new SSA slot
and the directory insertion rank together. Rust applies both writes in the
same branch. `equation_read` selects when to read
those representatives for an equation. Omega selects the right operand
from the stored projection match and requests the frozen body only for
distinct sources at the original boundary. Regrouping compares that
normalized pair and skips an already bound equation.

[Omega](bootstrap/decl.omega) determines how many initial nodes each
operand needs. The compiler keeps the largest count across both ends of
all recorded checks. Given this count and the original body length,
`regroup` selects the operands for an exact comparison. After that
comparison, [equation_commit](bootstrap/rewrite.omega) returns the cutoff,
both output sources and whether to remove a temporary suffix. One host
operation applies that cutoff to the SSA nodes and their lookup entries.
For example, a call that checks `y+z` in `x+cap(y+z)` still needs its
temporary. [Verus](src/syntax.rs) checks the count update and the
preservation of the body, directory and required slots when removing
a proven equivalent sum. The host must register every check and supply
the correct projection pairs and contract phase.
The directory can move up to 4,095 row numbers on a single insertion.

The [Omega symbol rule](bootstrap/expr.omega) sees the declaration slot on a hit and zero on a miss, for both reads and bindings.
For example, after `let ordered=x;`, the right side of `let ordered=ordered;` reads the existing slot.
The binding then fails because that slot is already taken.
Short names see only earlier functions in the current module block. Export names are unique across the workspace.
Rust stores the sorted index separately from declaration order. [Verus](src/syntax.rs) checks both positions and that a rejected binding leaves the table unchanged.

Rust, Verus, MM0, MM1 and SMT layouts share the generated `render_step`.
Omega rejects out-of-range cursors before any other check, including
maximum-word positions.
It checks each raw value before narrowing it to a byte. For example,
320 is an error even though its low byte is `@`. A zero ends the
template only after every field has been consumed. The first 128 bytes
can contain data and position 128 must terminate a full template.
Expanding `@/@` with `a@` and `水` produces `a@/水`.

[Verus](src/backend.rs) checks the entire `column::render` loop for
termination, exact output bytes, consumption of each field once in
order, and the position and field of each rejection. The caller supplies
the fields in order. The proof and Rust writers use cached rows.
[Rust](src/emit.rs) selects layouts for queries and checks UTF-8. The proof assumes that the layout
accepts every position from 0 through 128 for that kind and returns the
corresponding raw value. The 129-element sequence used in the proof is
erased at build time. The loop reads only the requested positions.

[Rust templates](bootstrap/rust.omega) emit the word operations for wide arithmetic. For example, borrowing from the next word leaves a low word of `2^64 - 1` for `0 - 1`. The Rust expression adds `2^64` before subtracting, while the Verus expression uses signed integers.

[Program rules](bootstrap/program.omega) schedule the [Rust templates](bootstrap/rust.omega) for a standalone program, library or driver. The proof writer uses the same definition order, and the driver dispatches by that order. Only a library scans for a countdown to enable the loop feature. `function_plan` supplies the number of predicate nodes to render once for the Verus contract. Executable predicates and preconditions still run before an early return. For example, a guarded difference of 1 and 2 returns the fallback before attempting subtraction. Only the active path runs the body and checks its local bounds. Long driver templates are split at line boundaries. List punctuation is fixed once per list.

The isolated translator and the full compiler follow one
[output plan](bootstrap/emit.omega). Its first action writes MM0 and MM1.
With module output enabled, the remaining actions write the library,
driver and standalone program in that order. Without it, only the
standalone program follows the proof. At each position, Omega returns the
writer and its output slots. [`produce`](src/column.rs) runs the same
render-and-deliver loop for both consumers. The isolated translator stores the result in its private buffer
and the full compiler stores it in its staging directory. The [Omega receipt rule](bootstrap/body.omega)
requires both the target and proof-script slots for a proof delivery, or exactly one expected Rust slot.
Only then does the writer advance. The same byte limit
applies to Rust files in both paths.
The [shared source transaction](src/column.rs) uses
[`bundle_stage`](bootstrap/program.omega) to request parsing, output-plan
selection, witness preparation, rendering and delivery. Each request uses
the results that actually exist. The full compiler opens the selected replay
input and borrows the immutable definition table to prepare optional
witnesses in declaration order. Bootstrap keeps its supplied witnesses.
The linked [control rules](bootstrap/control.omega) reject an incorrectly
sized replacement list, select each witness write, and assign receipt slots.
They also admit a new SSA slot only after its width check succeeds.
Verus proves that each replacement applies to its original function,
all other fields remain identical, and every delivered stream uses that
same ordered SSA.
A missing final function
body fails before an invalid witness in an earlier function. The host still
provides the external solver and the output storage. The
[Omega cursor](bootstrap/ssa.omega) selects the columns of
both template tables, including position 128, and stops before the next read.
[Clause scope](bootstrap/statement.omega) also selects prefix protection
before reading a predicate and restoration after a detached clause. The
host maintains the node store and cache according to that request.
The full compiler builds and checks the initial MMB certificate before
requesting the first Rust file. Omega supplies the ordered verification
steps and their count. A plain build samples
and reports. `--finite` first checks a circuit, then requires that circuit
for sampling and the report. Replay inserts checked input rows between
sampling and the report. The host resolves each requested circuit against
the bundle already checked for that function.

For example, instantiate `reflect` at 8 bits and then 16 bits. With
`x=0, span=256`, driver ID 0 must reject the input and ID 1 must return
256. Reversing the declaration order must reverse those outcomes.
Checking the proofs individually cannot detect a swap of the driver IDs.
The [isolated translation entry](src/column.rs) uses this transaction.
Verus checks the slots, modes and shared function
order through the five in-memory byte streams. The [Rust host](src/selfhost.rs)
supplies the vocabulary, source, genesis and tactic, formats errors and writes
the named files. The full compiler invokes external tools separately.
[Omega names](bootstrap/delivery.omega) select the public name for each output
slot. The isolated writer, full compiler and publisher use that table. Verus
checks every byte of each complete name. Rust binds the bytes to filesystem
operations and invokes the registered proof and native tools.

For MM0 and MM1, `file_plan` opens the pair, visits each definition once and closes the pair, even for an empty file. The proof writer then requires and acknowledges the terminal visit from the same generated plan before returning the pair. [proof_step](bootstrap/emit.omega) selects validation, recording and writing in that order. Verus connects the definition name and both files to a complete execution on that definition's witness.

[`ReplayBatch::part`](src/backend.rs) consumes the current batch state and returns a pair of files with the first absolute row number. If another part is needed, the returned state keeps the same program, input slice and starting number together with the next offset and the deferred row. Verus checks that the row belongs to that input and that the next part writes its exact conversions first. These proofs start at the supplied SSA and templates. Independent checkers verify the resulting proofs.

[SSA rules](bootstrap/ssa.omega) give statement emission, witness preparation and replay one cursor. For example, if three predicate nodes precede the body, the first body statement reads slice index 0 and defines `t3`. The trace reads full table index 3. Verus checks the offsets and stop condition. Rust supplies the ordered slices and binds the corresponding nodes.

`file_plan` and `function_plan` return the repetition rule with the ordered actions. The proof, Rust file and function writers pass only the number of functions or local checks to the plan. The generated `visit` step skips disabled actions and empty ranges. Definitions and dispatch arms repeat in source order. Within each definition, only the local checks repeat. A request leaves the current position in place. The generated [visit reply](bootstrap/body.omega) checks the origin, emitted action, item and success before accepting the next position. Verus connects the accepted visit to the actual emitted bytes. Tests reject wrong items, failed writes, stale requests and requests from a different plan. Each driver arm uses the same ordinal for the printed number and the selected function. For the Rust header, `feature_scan` requests a definition only in library mode and stops after the first countdown, including one in the last definition.

The [source completion rules](bootstrap/body.omega) also check the actual declaration cursor, the extra exported instance and the end of the scanned token table. Only the last successful instance commits the consumed source, and only an exhausted source with an ordered nonempty export table reaches the writers. Rust supplies the cursor, tables and renderer replies.

Rust passes the signature widths, countdown values, predicate length and node count from one definition to [`function_fields`](bootstrap/program.omega). Omega selects the actual numbers and absolute slice endpoints together with the row template and comparison mode. Rust uses these directly, slicing the statements or fetching a local check by its index. Verus checks the result against the definition before formatting. For example, `row_output` gets a signature with five input words and 24 output words. A two-lane 8-bit sum needs separate bounds on `t0` and `t1` even when both limits are 255. A zero value still occupies a slot. The [arguments](bootstrap/rust.omega) rule selects the arity, source order and number of decimal values to encode. A dispatch arm takes the decimal ordinal and the selected function name. Its definition takes the same name followed by the input and result slot counts. A countdown row uses one decimal for its exit or invariant and two for the guard and step. An empty text field still consumes a slot.

`file_fields` and `list_fields` select templates, repetitions and argument order. Rust supplies the lengths of the preconditions, guards, results and fallback values. `list_fields` selects the slices and the active length. At each cursor `list_fetch` requests a comparison, a lane or no read. Rust indexes the selected slice once and passes those same operands to the writer. A function with no guards can still have five results, as in `xor_site`. The failure contract and early return read the same fallback vector. `list_step` reads both operand kinds and values, skips tautologies in native conditions and returns the next cursor. It separates only retained items and omits an empty condition. At the end it keeps the original cursor, even at `u64::MAX`. For example, `0 <= x && x <= 7` keeps both terms in the specification and emits just `x <= 7` in the executable check.

`function_fields` uses one list path for contracts and executable checks. `list_fields` chooses whether to write a list alone, wrap it with the predicate prefix or attach a fallback to a failed guard. [`list_sources`](bootstrap/program.omega) supplies both frames with their byte sources. Rust takes each length and its operands from the same slice of the current definition. Verus checks the resulting bytes and the omission of empty conditions against that definition. For example, `transfer([1,2], [1,3], [5,6])` returns `(false, [1,2])` because the second balance is short. Replacing `6` with `101` exceeds the input limit of 100, so the assertion rejects the request before the guard runs.

`list_step` returns the retained item's field keys together with its next cursor. A comparison gets two operands, a result equality gets its lane number and operand, and an array entry gets one operand. The same step supplies the separator offset, so the first retained item skips the separator even after omitted comparisons. `list_fields` supplies the punctuation and the wrapping action. For example, in ` && r.1[10] == t2` the first eight bytes end at the opening bracket. Rust writes `10`, copies the next five punctuation bytes `] == `, then writes `t2`. On the first item the first range starts at byte 4. For array elements the second range is empty and only one operand is written. Verus checks the complete sequence of bytes, including brackets, each retained entry and every gap in the input. The writer computes a predicate prefix once when the plan requests it and includes it in the verified wrapper.

Input preconditions and local checks share the comparison list (field 10) and the `assert!(@)` template (row 17). The fifth output of `function_fields` enables native comparison filtering for input assertions (13), guards (17) and local checks (19). For example, the executable can omit `0u64 <= x[0]`. The Verus contract retains the comparison. A failed guard returns the fallback before any local check runs. Action 19 selects each width or call check in order. Adding two pairs of 8-bit values still checks `t0 <= 255u64` and then `t1 <= 255u64` in separate assertions.

For executable unsigned comparisons, Omega identifies `0 <= x` and `x <= u64::MAX` from the operand kinds and values. The emitter omits these terms and drops the assertion or early return if no terms remain. For a selection, `statement_plan` uses `direct_arm` to choose the already computed true arm only in executable code. The plan supplies the live field count and each row’s range. A scalar statement needs one copy of its number, a high word needs two, and a low word needs four. Omega reuses the preceding byte range only for the same source. Rust stores the ranges and fills the template. An operand such as `x[0]` still denotes an input. Both arms retain their original SSA operations and checks. Reversed comparisons and adjacent bounds still require a decision. Verus specifications and finite circuits keep the original conditions.

[Verus](src/backend.rs) checks each successful file write from the supplied initial bytes through the last visit. The proof follows both plans, including the bytes appended by each definition, statement, local check and dispatch arm. The proof writer, Rust writers, circuit builder and differential check read the same ordered definitions returned by the parser. The isolated translator verifies that this exact sequence accounts for every output. For driver number `i`, the independent evaluator reads definition `i` directly. The generated [output plan](bootstrap/emit.omega) starts with proof generation (slot 4), adds the library and driver (slots 2 and 3) for `--emit-module`, and ends with the standalone program (slot 7). Verus checks the complete sequence. Rust invokes each writer and checks the proof before staging Rust sources. Rust supplies the ordered definitions and template cache, checks final UTF-8 and invokes external tools. The plans use one row number for each of 42 templates. For example, rows 23 and 24 both take three fields but emit `checked_add` and `checked_sub` respectively. The nine groups in [program.omega](bootstrap/program.omega) and [rust.omega](bootstrap/rust.omega) each return their first row number followed by one byte per row. For example, `statement_rows` starts at 23, so its first two bytes go to the addition and subtraction rows. Rust uses the same copy loop for these groups and the nine proof templates. Verus independently checks the original row order and every position from 0 through 128 against the generated contracts. Template text and the meaning of the resulting Rust still need separate checks. Rust also retains the token buffer, grammar table initialization, recursion, node storage and lookup, parts of the grammar and type checks, SSA assembly, output buffers, proof scheduling and circuit storage.

[SSA wiring](bootstrap/wiring.omega) selects the operands of arithmetic,
byte and comparison nodes. Equal high words preserve the comparison of
the lower words. Otherwise the high words decide, so `[0,1]` exceeds
`[18446744073709551615,0]`. Wide scalars and registers use the same predicate
for every output word. Inlining substitutes each live operand in its original
order, even when the lookup key sorts a sum. Guards can compute only
subtraction borrows. Fallbacks read inputs or constants.

[Verus](src/backend.rs) checks the ordered node fields, substitutions and
branch restrictions. [The parser](src/syntax.rs) traverses words and source nodes, looks up
names, interns nodes and stores results. [Rust](src/front.rs) formats errors.

[The token window](bootstrap/tokens.omega) receives lookahead bytes,
the decoded value, width and source size. Omega classifies Unicode spaces,
flushes a pending word once at EOF and finishes a trailing comment.
In [scanner.omega](bootstrap/scanner.omega), `deliver` checks the span,
updates nesting and selects the next read. It requests a batch only when
eight bytes fit. `block` accepts the length of the ASCII prefix. Both
return mode, cursor, start, action, next read and depth. `begin_scan`
selects the entry error from the source size, position and entry mode.
Rust supplies the requested windows. For each ordinary window, batch or
quoted byte, `scan_commit` returns the next cursor, origin, scanner and
decoder states, byte count, delivery action and diagnostic offset together.
The host uses one path to apply the returned state or deliver the token.
Entering a quote
changes phase at the same cursor and preserves the token's opening byte.
In `abc"water"` a batch can read zero bytes at the quote.
The scanner delivers `abc` and starts the next token at that same quote.
[Verus](src/lexer.rs) checks the loops and the nonempty span returned
for each token. Within a token each continuing step consumes input or
lowers the rank at the current byte. The ranks are batch (3), pending
word (2), ordinary scan (1) and text (0).

Each successful `quote_step` consumes one input byte. [Text rules](bootstrap/text.omega)
extend a hexadecimal prefix, extract each half from its UTF-16 code unit
and validate the pair. For example, D83D and DE00 contribute 61 and
512, giving U+1F600. Omega chooses the width and divisors for the
UTF-8 bytes. Rust computes the quotients and remainders. The `output`
rule copies raw bytes unchanged, selects the
UTF-8 bytes of decoded scalars, checks capacity and returns the absolute
cursor and the next action. For example, `\u6c34` writes nothing until
the last digit, then appends three UTF-8 bytes. Verus checks that the
write fits the 128-byte buffer and the next decoder state is valid.
An invalid escape or escaped zero still takes precedence over a full
buffer. The standalone `quoted` entry starts the same loop in text mode
at the given byte offset and permits input beyond the source limit.

[Verus](src/lexer.rs) checks `source_scalar` and `scalar_bytes` against
UTF-8 lead and continuation byte ranges, place values and minimum widths.
The scanner supplies four bytes to `payload`. For the space U+2003,
the bytes E2 80 83 give 2, 0 and 3. The fourth byte belongs to the next character
or to padding and cannot affect the value.

The encoder accepts zero and rejects surrogates and values above U+10FFFF.
The text grammar rejects escaped zero separately. The scalar and width
agree with UTF-8 when the window starts with a valid character. The
scanner pads missing bytes with zero. [Rust](src/front.rs) supplies a
valid `str` and formats the first error. The collection loop resumes at
each returned end with the actual count and depth. `token_span` uses the
first byte and the byte after the token to decide whether to borrow the
span. At EOF the second byte is zero. The same rule supplies the first-byte
class. Verus checks both boundaries before Rust borrows the slice, and
the loop appends at most 4,096 tokens. Their original
spellings match nonempty, ordered, disjoint source slices. A decoded
value belongs to a quoted slice and occupies at most 128 bytes. This
does not prove that the scanner finds every token required by the
language specification or that every decoded value is correct.

[Terminal rules](bootstrap/terminal.omega) use the complete spelling of
each token. `result` is reserved and `resultx` is a valid name. The
[operand grammar](bootstrap/operand.omega) reads `select` as an operator
only before `(`. The signature consumes five tokens for `) -> ( bool ,`.
A misspelling such as `boolean` rejects that form. Empty grammar slots
consume nothing, even at EOF. A mismatch or a short span leaves the cursor
unchanged.
The [source-head rule](bootstrap/statement.omega) requests the first token
for both type and operand reads. An empty stream preserves the cursor and
reports the corresponding missing-token error.

[The terminal rule](bootstrap/terminal.omega) handles padding, short
spans and unchecked spans before requesting a mark. A fitting checked
span requests the body or operand table and advances only after a match.
[Verus](src/syntax.rs) checks the consumed prefix, the remaining suffix
and the absolute token position against each read. [Omega](bootstrap/text.omega)
requests each token through the first `{` and supplies both slice boundaries.
The saved contract ends before the brace, and the body starts after it. The original cursor stays in place
if the brace is missing. The body advances through the same terminal rule.
The [path rule](bootstrap/scanner.omega) takes the whole declaration or
call head. It removes `module` and the semicolon
from a declaration, or the final `::`, name and `(` from a call. Path
comparison checks the length and each token's complete spelling.
The parser assumes the collected
tokens and a bounded span. Rust pairs offsets from the same stream,
selects the read operation and restores checkpoints. These proofs
leave the full parse unproved.

For the three fixed word lists, [Omega](bootstrap/vocabulary.omega) picks
a candidate slot using `first + 3 * last + 7 * length` in bytes. Empty
tokens and tokens longer than nine bytes miss the table. This limit
applies only to the fixed words. Longer identifiers remain valid.
`result` and `resxlt` share a slot, so Omega compares the length and
every byte before accepting a candidate.

The production [front end](src/front.rs) can parse source into typed SSA
without the Rust writer, solver, circuits or proof generator. Its
[syntax module](src/syntax.rs) and [SSA definitions](src/ir.rs) use the
generated modules for `tokens`, `scanner`, `text`, `vocabulary`, `terminal`, `word`, `decl`, `statement`,
`validation`, `body`, `procedure`, `operand`, `wiring`, `ssa`, `expr` and `layout`. The full compiler
reuses these definitions through [column.rs](src/column.rs). Omega selects
identifier, type and decimal checks for a declaration. A missing semicolon
uses the same generated bytes for matching and diagnostics. Instance names
and both writers share the decimal routine in [text.omega](bootstrap/text.omega).
Handwritten Rust still handles traversal, bindings, storage, assembly of
typed nodes and diagnostics. Independent compilation of the front end
does not establish independent regeneration of the compiler.

Both [writers](src/backend.rs) borrow the same typed functions from
[ir.rs](src/ir.rs). Given those functions, their contracts and complete
witnesses, the writers can build and run without the parser or lexer.
The proof writer also takes the pinned genesis and tactic. The complete
[compiler](src/column.rs) joins the front end and both writers for the
same production build and Verus check. Rust still traverses the tables
and dispatches the generated actions.

The production [lexer](src/lexer.rs) reads source bytes with just four
generated modules (`tokens`, `text`, `scanner` and `vocabulary`). It can build
without the parser or backends. Rust supplies byte windows, stores tokens
and executes the generated actions. Omega decides when to complete a
Unicode unit and when to write its UTF-8 bytes. The parser consumes this
same token stream. A standalone lexer covers only the first step of
rebuilding a compiler module.

[Omega](bootstrap/vocabulary.omega) reads four fragments into three word
lists. Body positions continue from 21 (`-`) to 22 (`ensures`) across
the middle two fragments. Operand 14 and body 23 share the spelling
`result`. Omega selects a reverse slot and decides whether to append,
reuse or reject an entry. Rust stores bytes and marks only after acceptance.
Collisions and duplicate positions leave both indexes unchanged.

A ninth byte fits, a tenth fails. Only the last header word can finish
registration. [Verus](src/lexer.rs) checks progress and both directions
of lookup. On success every required slot has a nonempty spelling, covering
20 operands, 33 body marks and 3 header marks. Ending before the header
violates that contract. Independent tests check the actual spellings and
order. Rust initializes the index and formats diagnostics.

The [prefix rule](bootstrap/expr.omega) requests the next byte, SSA word,
or path token at its exact position. Paths of different lengths and
exhausted sequences require no item read. After each reply, the rule
advances or stops at the first difference. [Verus](src/ir.rs) checks the
requested positions and the complete prefix.
[The decimal rules](bootstrap/tokens.omega) classify the actual byte,
then decide whether to consume it and commit its value, reject the
token, or return the complete number. Empty tokens and overflow are
rejected. [Verus](src/syntax.rs) checks the whole number against the
input bytes.

Binding names use [the same comparison](bootstrap/terminal.omega) for
symbol table keys, witness names, width parameters, quantifier and fold
indices, and each component of a qualified call. The first differing byte
decides the order. If one name is a prefix, the shorter name comes first.
For example, `axis`, `axis0` and `axis1` occupy distinct slots.
[Verus](src/syntax.rs) proves equality and both directions of this order
for arbitrary byte slices, including empty slices and embedded zeros.
The symbol table keeps names and values in declaration order. Only the
slot numbers are sorted. For parameters `z, a`, a lookup of `a` finds
the first sorted entry and returns slot 2. The [ordered search plan](bootstrap/delivery.omega)
chooses the row and narrows the interval for names, SSA nodes and local
checks. Local checks try the last row first. Rust supplies the midpoint
and compares the requested keys. Verus checks that a hit returns the
exact key and a miss gives the position between smaller and larger keys.
Insertion preserves earlier bindings. A duplicate or a full table
(4,096 names) leaves it unchanged.
A missing binding never matches, even if the comparison buffer is empty.
The [source-address rule](bootstrap/statement.omega) resolves cursor offsets
and one-based token requests before Rust borrows the requested token.
Verus checks the exact index, including empty input, one-based zero and
out-of-range requests. Declaration fields, witness labels, decimal bytes,
lookahead marks and signature diagnostics use that result.
[Function entrance](bootstrap/procedure.omega) requests real lengths for
the implicit bounds and predicate node tables. An unread table and an empty
table have distinct responses. Omega decides which table needs processing.
The generated [binding rule](bootstrap/terminal.omega) distinguishes an
absent token, a name that shadows the active width, an invalid identifier,
and an accepted name. The function header, formal parameters, local
statements and type aliases all read this result. The [formal parameter
rule](bootstrap/decl.omega) requests the colon only after the name passes.
Verus checks the classification against the original token and verifies
which cursor moves on acceptance.
Exact [name matching](bootstrap/terminal.omega) checks witness labels,
width parameters, local accumulators and loop names. For a parameter
`op`, both `oo` and `oq` fail before the name is consumed. Rust supplies
the available names and follows the returned cursor steps. [Omega](bootstrap/expr.omega)
checks the scope and capacity before returning a slot.
Source syntax and size limits still apply.

For `z = NAND(x,y)`, the [proof rules](bootstrap/lrat.omega) emit
`x z` first, followed by `y z` and `-x -y -z`. Equal inputs
keep both forward IDs and shorten the last clause to `-x -z`.
Omega's `assigned` selects both literal states as a register, positive
first and negative second. Padding gives `[0,0]`, an open variable
`[1,1]`, a positive assignment `[2,0]` and a negative assignment `[0,2]`.
For example, assigning `-13` makes the second literal of `[7,-13,0]`
true, so propagation skips that clause.

If only one literal is open and the others are false, `propagate`
selects `[pos+1,ids[pos]]` as one register. With `7` false and `13` open,
the same clause yields `[2,-13]`. A conflict returns `[0,0]` and a
skipped clause returns `[4,0]`. The rules trace reasons from
the conflict back to their causes and emit hints in propagation order.
The depth-first search follows known values without propagating again.
Omega requires both selection arms to precede their definition and chooses
the branch order, the assumption slot and the comparison prefix to restore.
A known test still contributes its dependencies to the input sweep. The
[verified loop](src/backend.rs) checks descent through earlier temporaries
and decreasing input ranges. Each new assumption consumes a slot within
the 128-literal limit. Each sibling visit or parent merge follows a
strictly increasing proof ID. Failed writes stop the search. Omega sets
the number of order, debit, fault and reflexive requests. A countdown
uses only the induction bits. The kernel independently checks each reason.
Only proved units enter the index, with the actual LRAT ID after any
child proofs. A row negates its assumptions and cites earlier clauses.
The limits are 128 literals, 16,384 derived clauses and 16 MiB including
the last newline.

The [Omega writer](bootstrap/lrat.omega) selects the field order. For example,
in `15470 -4330 0 11642 11637 11638 11258 0`, clause 15470 contains one
negated assumption. The first zero separates it from four earlier clause
IDs. Even the final empty clause needs that separator. The second zero and
a newline end the row. [Rust](src/backend.rs) writes the fields and rolls
back a bad reference or an oversized row without spending the ID. Verus
checks the field order, both zeros and preservation of earlier bytes.
The kernel checks whether the cited clauses justify the new clause.

Omega's `cnf_step` schedules the false and true wires, three clauses per
gate in circuit order, the filter and the violation. Verus checks the
entire table and both signed occurrence lists against that order. When
a learned row follows child deductions, the index retains the actual proof
ID even if it differs from the local row number.
After queuing initial units, the generated `queue` rule advances through
three phases. The first assigns all assumptions. The second revisits them
in their original order using the final value of each variable. The third
consumes clauses in arrival order, including those added by new units.
For each assumption and each derived unit, Omega wakes the opposite sign.
For example, setting `x` true wakes `-x -y -z` and skips `x z`.
[Verus](src/backend.rs) checks that the omitted literal is true. No
assigned value changes during that propagation pass. An exhausted queue
still returns the partial assignment for search.

The lists and queue store local indices as `u32`. The wire limit allows
at most 65,533 gates, with three clauses per gate, four initial units
and at most 16,384 learned clauses. Learned reasons keep their actual
proof IDs. Search considers both lists when looking for open inputs.

[Verus](src/backend.rs) checks the signed word conversion, the exact
clauses, NAND equivalence, each cached state against the signed literal's
truth value, propagation positions and values,
branch decisions, identifiers, signs and bounds. A unit reduces the number
of free variables. Skipping a clause reduces the unread queue. Verus proves
termination and preservation of the last value of each assumption. On
conflict, `trace` walks the trail backwards. Verus checks the selected
reasons against a suffix fold, their restoration to propagation order
and the last proof ID against the conflicting clause.
[Rust](src/finite.rs) supplies topologically ordered gates, valid filter,
violation and root wires, matching states, nonzero in-range assumptions
and the IDs of successfully written rows. Rust traverses and stores the
tables and binds wire and comparison lookups. The generated layout selects
negated literals, earlier reasons and terminators. Verus checks the row's
decimal values, spaces, final newline and byte budget. Rejection preserves
the entire previous buffer. The host updates the ID only on success.
The schedule assumes faithful ordered lookups and recording. Success of
the schedule alone does not establish the validity of any deduction.
L0 reconstructs the initial clauses and checks the complete proof independently.

`./verify.sh` builds the [pinned seed](https://github.com/the-omega-institute/omegalang/commit/ce2852450da52e59f88734a2e379f50c17c8388d). The seed translates the [listed Omega modules](verify.sh#L90). Both the full compiler A and its [isolated translator](src/selfhost.rs) start from these generated modules. The old emitter still writes tautologies such as `0u64 <= x[0]`. A uses the current emitter, so the standalone and library Rust may change at this step. The driver and the MM0, MM1 and stripped MMB outputs must match the seed byte for byte. The script also runs mm0-c on each new MMB.

For each generation, rustc builds the translator with the standard library, seven [shared Rust sources](verify.sh#L103) and the preceding modules. Its only proof inputs beyond the Omega source are the tactic and the 962-byte genesis prefix of the seed target, checked against the pinned L0 digest. Each source supplies witnesses. The translator parses it once and uses the same typed SSA for `module.rs`, `impl.rs`, `driver.rs`, `target.mm0` and `proof.mm1`. The full compiler separately builds the same input and checks the proofs. A difference in any of the five files stops the build. Both paths still rely on shared Rust parsing and emission logic.

Both paths execute the requests from the [source stage rule](bootstrap/statement.omega).
The driver visits the scanner or declaration reader only when requested. It
supplies the actual scanner count, declaration cursor, remaining tokens and
exported rows. Delivery requires the generated terminal request and the
completed table. A failed scan or declaration preserves its original diagnostic.
At the binary source boundary both consumers read at most 65,536 bytes and
use the same generated capacity decision before decoding UTF-8. Invalid
UTF-8 reports the first invalid byte; an oversized source reports capacity.
The shared header route in [validation.omega](bootstrap/validation.omega)
requests the function name, signature, input witnesses and body marker in
the appropriate reader. The host checks the actual cursor effect and
requires the accepted records at delivery. Missing witnesses consume no
tokens. Name resolution, field reads, text indices, call lookup and
function-table requests follow their generated request until its terminal
reply. The [emit rule](bootstrap/emit.omega) also orders the punctuation
and numeric fragments for list entries and individual Rust operands.

`signature_row` requests the field and its resolved type before selecting
the formal's table insertion and continuation or the output's witness marker.
The generated reply preserves duplicate and missing-delimiter errors. Verus
checks the actual field and type spans, the complete appended name/type row,
and the witness cursor before the signature can be assembled.

Only the isolated translator's `module.rs` files feed the next pair of builds, first from A to B and then from B to C. Each build has a separate source and target directory. All three compilers must emit identical Rust and proof files. B and C each translate all modules with `--finite` and 5,000 differential cases per function. The check compares their native programs, reports, circuits, witnesses and LRAT proofs byte for byte. Both pass their own source file to rustc and remap its embedded path to `/omega/impl.rs`. The default check also compares C's generated modules with the checked-in ones.

The [architecture and bootstrap audit](docs/ARCHITECTURE.zh-CN.md) lists the remaining handwritten files, their execution responsibilities, and the scope of the source and production-path review. It records the fixed historical rewrite fixture separately from the current complete module and its research consumer.

Both consumers use the shared [writer plan](bootstrap/emit.omega) and
[`produce`](src/column.rs). The sink handles the MM0 and MM1 pair or
one Rust file at a time. Each accepted receipt advances the same request
that produced the files. The [terminal rule](bootstrap/procedure.omega)
requires the final cursor and the exact order of all three or five file
acknowledgments.
Verus checks the complete ordered delivery in either
mode, assuming the sink faithfully stores the named bytes and acknowledges
each successful write. Later writes preserve the proof pair.
The proof action carries the named MM0, MM1 and MMB destinations. The
full compiler uses those same destinations when compiling a replay segment.
The [finite artifact templates](bootstrap/program.omega) use the finite
output IDs to name each circuit, witness, LRAT proof and substitution file.

### Deliver the rebuilt compiler

During bootstrap, compiler builds map the Cargo cache path to
`/omega/cargo` in embedded source locations. A plain `cargo build`
can retain local paths and has no guarantee of matching the delivered
compiler's SHA-256 digest.

When comparing the compiler across Linux machines, pin the linker inputs
as well as Rust and the Cargo lock. Replaying the same Rust objects with
Debian 12 and Ubuntu 24.04 startup files and glibc reproduced the two
[observed compiler hashes](https://github.com/the-omega-institute/omegalang/issues/187).
Compare the generated science files separately. The bootstrap checks
byte equality of both compilers within each build.

From a fixed omegalang checkout, the [science workspace](https://github.com/the-omega-institute/omegammX/issues/121) can request a compiler in an existing directory. Supply an absolute path to a new file.

```sh
sh verify.sh --bootstrap "$dest"
```

Both modes snapshot the hand-written Rust, Cargo manifest and lockfile, proof tactic and Omega inputs once. The script compares B and C with `cmp` in the same build. This checks a fixed point under the same toolchain, dependencies and host code. It does not establish correctness of the seed or the hand-written code.

Delivery runs both rebuilds, their module and proof checks, the external library comparison and the examples with C. Only the default check also builds and tests the checkout and compares the checked-in generated files. Delivery needs none of those generated files. After all checks pass, the script copies C to a temporary directory beside the destination, compares the copy and publishes it by hard link. Existing names, including dangling symlinks, are rejected. A failure leaves no new compiler at the requested path.

Use the file only after exit zero. The caller supplies `rustc`, `mm0-rs` and Bitwuzla on `PATH` for subsequent builds. The script's temporary tools are removed on exit.

The `--emit-module` option writes a standalone `module.rs` and a separate `driver.rs`. Put the former in the library and import its public functions in the binary before including the driver. The stdin protocol is the same as in `impl.rs`.

With `--emit-module`, the compiler also links the staged module and driver in a temporary executable. Every differential sample and replay row goes to both executables. Each must match the same interpreter result, finish without extra output and exit successfully before publication. A loop with a wrong decrement could still satisfy an upper bound. Comparing the exact output can catch that change on the exercised inputs. The extra build runs only in this mode.

## Repository harness

The [Chrono Harness upgrade](https://github.com/the-omega-institute/omegamm0/issues/23)
covers three repositories only. [omegammX](https://github.com/the-omega-institute/omegammX)
provides the science packages. OmegaLang compiles their `.omega` programs
and uses the [omegamm0](https://github.com/the-omega-institute/omegamm0)
kernel to check certificates. Each repository installs its own tools.

Install mise and run these commands from the OmegaLang root.

```sh
mise trust
mise run harness-setup
```

When setup needs GitHub release metadata, it uses the supplied CI credentials or your existing `gh` login for github.com. Check it with `gh auth status --hostname github.com`. Without credentials, public queries share GitHub's anonymous rate limit. Keep tokens out of template answers and version files.

Setup reads the GitHub repository and default branch from `origin`. Run `mise current` to see the installed tools. Open `AGENTS.md` or `CLAUDE.md` for this project's working instructions. The project starts in English. You can [switch the generated guides and GitHub forms to Simplified Chinese](.chrono-harness/TEMPLATE.md#language).

OmegaLang's `dev` branch pins stable releases in the [Copier answers](.chrono-harness/template-answers.yml), including Runner 0.1.51 and chrono-pr 0.2.0. Setup verifies the SHA-256 for your platform. [Version selection](.chrono-harness/TEMPLATE.md#tool-versions)

A host can use a default branch such as `trunk`. The initial push reads the default branch from the GitHub event. Local setup generates case-sensitive branch filters for that branch, `dev` and `main`. On a new repository, start the registered worktree from the parentless default-branch commit and submit the generated workflow and host answers in its first pull request. Rerun setup after renaming the default branch. Pull requests check their merge commit. Landed pushes check the event's before and after commits.

When adding your first source file, register its path, owner and affected checks in [FILEMAP.json](.chrono-harness/FILEMAP.json). Follow the example of `.chrono-harness/verification/template_setup.rs` in the [file registration guide](.chrono-harness/TEMPLATE.md#project-files).

GitHub Actions dependencies receive daily update checks. [Configure Dependabot](.chrono-harness/TEMPLATE.md#dependency-updates)

All components are selected by default. See the [template guide](.chrono-harness/TEMPLATE.md) for installation, local rules and the issue roadmap. Existing projects can use the [Copier template](https://github.com/chrono-harness/chrono-harness-copier). [Component index](https://github.com/chrono-harness/chrono-harness-main)

Template maintainers update affected requirements in feature PRs. Find dependencies and release records by stable ID in the [product specification](spec/catalog.json) and [version policy](https://github.com/chrono-harness/chrono-harness-main/blob/dev/spec/versions.md).

## Compilation limits

A 16-bit source cursor admits up to 65,535 bytes. The generated `span` rule checks the proposed end against the source length before `deliver` can emit a token. The token and scalar arithmetic node tables each hold 4,096 entries per compilation. Parentheses and brackets together may nest 64 levels. A register operation emits one node per unique lane operation. The trace can use 4,072 names after the 24 genesis declarations. Each emitted Rust, MM0, MM1 and MMB file is limited to 8 MiB (4,096 entries at an average 2 KiB each). The diagnostic JSON and native executable are outside that file budget. `CAPACITY` locations are zero based.

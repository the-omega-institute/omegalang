//! Source grammar and declaration stream over the common typed SSA.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
use super::generated_program;
use super::generated_control;
use super::delivery::generated_delivery;
use super::ir::*;
#[path = "generated_decl.rs"]
pub(crate) mod generated_decl;
#[path = "generated_statement.rs"]
pub(crate) mod generated_statement;
#[path = "generated_procedure.rs"]
pub(super) mod generated_procedure;
#[path = "generated_layout.rs"]
mod generated_layout;
#[path = "lexer.rs"]
pub mod lexer;
pub use self::lexer::*;

impl Intern {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires match width { Some(bits) => bits <= 4096, None => true },
        ensures match self {
            Self::Full => r == None,
            Self::Source(a) => r == Some((a,None)),
            Self::Reuse(i) | Self::Append(i) => {
                let a = Atom::Temp(i);
                r == Some((a, match width {
                    Some(bits) if bits < 64 => Some((a,Atom::Const(word_cap(bits)))),
                    _ => None,
                }))
            },
        },
    ))]
    pub fn binding(self, width: Option<u16>) -> Option<(Atom, Option<(Atom, Atom)>)> {
        let (action, slot, src) = match self {
            Self::Full => (0u64, 0usize, (0u64, 0u64)),
            Self::Source(a) => (2, 0, key(a)),
            Self::Reuse(i) => (3, i, (0, 0)),
            Self::Append(i) => (4, i, (0, 0)),
        };
        let (given, bits) = match width { Some(w) => (1u64, w as u64), None => (0, 0) };
        let (_, [kind, value, check]) = generated_ssa::omega_bind_value([
            action, slot as u64, src.0, src.1, given, bits,
        ]);
        let atom = match kind {
            0 => Atom::Param(value as usize),
            1 => Atom::Const(value),
            2 => Atom::Temp(value as usize),
            _ => return None,
        };
        Some((atom, local_bound(atom, check as u16)))
    }
}

// A guard extends the accepted precondition prefix. The caller keeps the
// earlier nodes intact and passes the first position that still needs a check.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires start <= nodes.len(), nodes.len() <= 4096,
        forall|j:int| 0 <= j < start ==> predicate_node(#[trigger] nodes@[j]),
    ensures
        r.is_ok() == (forall|j:int| 0 <= j < nodes.len() ==> predicate_node(#[trigger] nodes@[j])),
        r.is_ok() ==> r.unwrap() == nodes.len(),
        r.is_err() ==> r == Err(if guard { 3u64 } else { 2u64 }),
))]
pub(crate) fn predicate_end(nodes: &[Node], start: usize, guard: bool) -> Result<usize,u64> {
    let mut pos = start;
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            pos <= nodes.len(), nodes.len() <= 4096,
            verus_proof_expr!(forall|j:int| 0 <= j < pos ==> predicate_node(#[trigger] nodes@[j])),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases(nodes.len() - pos);
        let valid = pos < nodes.len() && nodes[pos].input_borrow();
        let [action,next] = generated_decl::omega_predicate_step([
            guard as u64, pos as u64, nodes.len() as u64, valid as u64,
        ]).1;
        match action {
            0 => return Ok(next as usize),
            1 => pos = next as usize,
            _ => return Err(action),
        }
    }
}

/// Convert the generated one-based decision to a zero-based storage index.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r.is_some() == (slot <= 4096 && first <= 4096 && limit <= 4096 &&
            if bind { slot == 0 && limit < 4096 } else { first < slot <= limit }),
        r.is_some() && bind ==> r.unwrap() == limit,
        r.is_some() && !bind ==> first <= r.unwrap() < limit && r.unwrap() + 1 == slot,
))]
pub fn symbol_slot(slot: usize, first: usize, limit: usize, bind: bool) -> Option<usize> {
    let (_, [id,target]) = generated_expr::omega_symbol([
        slot as u64, first as u64, limit as u64, if bind {1} else {0},
    ]);
    if id == 0 { None } else { Some(target as usize) }
}

#[cfg(verus_keep_ghost)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TypeForm {
    Invalid,
    Alias,
    U64,
    Natural,
    Register,
    SizedRegister,
}


#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn precedes_at(a: Seq<u8>, b: Seq<u8>, i: int) -> bool {
        0 <= i <= a.len() && i < b.len()
            && (forall|j: int| 0 <= j < i ==> a[j] == b[j])
            && (i == a.len() || a[i] < b[i])
    }

    pub open spec fn precedes(a: Seq<u8>, b: Seq<u8>) -> bool {
        exists|i: int| #[trigger] precedes_at(a, b, i)
    }

    proof fn name_decided(a: Seq<u8>, b: Seq<u8>, i: int, order: u64)
        requires 0 <= i <= a.len(), i <= b.len(),
            forall|j: int| 0 <= j < i ==> a[j] == b[j],
            order <= 2,
            order == 0 ==> i == a.len() && i == b.len(),
            order == 1 ==> precedes_at(a, b, i),
            order == 2 ==> precedes_at(b, a, i),
        ensures (order == 0) == (a == b),
            (order == 1) == precedes(a, b), (order == 2) == precedes(b, a),
    {
        if order == 0 { vstd::assert_seqs_equal!(a, b); }
        assert forall|j: int| #[trigger] precedes_at(a, b, j) implies order == 1 by {
            if i < j { assert(a[i] == b[i]); }
        }
        assert forall|j: int| #[trigger] precedes_at(b, a, j) implies order == 2 by {
            if i < j { assert(a[i] == b[i]); }
        }
    }
}

/// Values keep declaration order. Only the compact row numbers move on insertion.
#[cfg_attr(not(verus_keep_ghost), derive(Clone))]
pub struct Symbols<T> {
    pub(crate) keys: Vec<Vec<u8>>,
    pub(crate) order: Vec<u16>,
    pub values: Vec<T>,
}

#[cfg(verus_keep_ghost)]
verus! {
    proof fn name_transitive(a: Seq<u8>, b: Seq<u8>, c: Seq<u8>)
        requires precedes(a,b), precedes(b,c),
        ensures precedes(a,c),
    {
        let i = choose|i: int| precedes_at(a,b,i);
        let j = choose|j: int| precedes_at(b,c,j);
        if i < j {
            assert(b[i] == c[i]);
            assert(precedes_at(a,c,i));
        } else if i == j {
            assert(precedes_at(a,c,i));
        } else {
            assert(a[j] == b[j]);
            assert(precedes_at(a,c,j));
        }
    }

    impl<T> Symbols<T> {
        pub closed spec fn at(&self, i: int) -> Seq<u8> { self.keys@[self.order@[i] as int]@ }
        closed spec fn listed(&self, i: int) -> bool {
            exists|j: int| 0 <= j < self.order.len() && #[trigger] self.order@[j] == i
        }
        pub closed spec fn valid(&self) -> bool {
            &&& self.values.len() == self.keys.len() == self.order.len() <= 4096
            &&& forall|i: int| 0 <= i < self.order.len() ==>
                self.order@[i] < self.keys.len()
            &&& forall|i: int| 0 <= i < self.keys.len() ==> self.listed(i)
            &&& forall|i: int, j: int| 0 <= i < j < self.order.len() ==>
                precedes(#[trigger] self.at(i), #[trigger] self.at(j))
        }

        closed spec fn gap(&self, key: Seq<u8>, p: int) -> bool {
            &&& 0 <= p <= self.order.len()
            &&& forall|i:int| 0 <= i < p ==> precedes(self.at(i), key)
            &&& forall|i:int| p <= i < self.order.len() ==> precedes(key, self.at(i))
        }

        proof fn locate(&self, n: int) -> (p: int)
            requires self.valid(), 0 <= n < self.keys.len(),
            ensures 0 <= p < self.order.len(), self.order@[p] == n,
        {
            assert(self.listed(n));
            choose|p:int| 0 <= p < self.order.len() && self.order@[p] == n
        }

        proof fn unique(&self, p: int, i: int)
            requires self.valid(), 0 <= p < self.order.len(), 0 <= i < self.order.len(),
                self.at(i) == self.at(p),
            ensures i == p,
        {
            if i != p {
                assert(precedes(self.at(i), self.at(i)));
                let k = choose|k:int| precedes_at(self.at(i),self.at(i),k);
            }
        }

        proof fn absent(&self, key: Seq<u8>, p: int)
            requires self.valid(), self.gap(key,p),
            ensures forall|i:int| 0 <= i < self.keys.len() ==> self.keys@[i]@ != key,
        {
            assert forall|i:int| 0 <= i < self.keys.len() implies self.keys@[i]@ != key by {
                let j = self.locate(i);
                if self.at(j) == key {
                    assert(precedes(key,key));
                    let k = choose|k:int| precedes_at(key,key,k);
                }
            }
        }
        pub closed spec fn contains(&self, key: Seq<u8>) -> bool {
            exists|i:int| 0 <= i < self.keys.len() && #[trigger] self.keys@[i]@ == key
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.valid(), r.values.len() == 0,
))]
pub(crate) fn symbols<T>() -> Symbols<T> {
    Symbols { keys: Vec::new(), order: Vec::new(), values: Vec::new() }
}

impl<T> Symbols<T> {

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.valid(),
        ensures match r {
            Ok(i) => i < self.order.len() && self.at(i as int) == key@,
            Err(p) => self.gap(key@, p as int),
        },
    ))]
    fn find(&self, key: &[u8]) -> Result<usize, usize> {
        let compare = |i: usize| {
            #[cfg(verus_keep_ghost)]
            verus_builtin::requires([verus_proof_expr!(self.valid() && i < self.order.len())]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::ensures(|r: u64| [
                verus_proof_expr!(r <= 2 && r == relative_order(self.at(i as int) == key@,
                    precedes(key@,self.at(i as int)),precedes(self.at(i as int),key@)))
            ]);
            let row = self.order[i] as usize;
            name_order(key, &self.keys[row])
        };
        #[cfg(verus_keep_ghost)]
        let side = verus_exec_expr!(Ghost(|i:usize| relative_order(self.at(i as int) == key@,
            precedes(key@,self.at(i as int)),precedes(self.at(i as int),key@))));
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|i:usize,j:usize| i < j < self.order.len() implies
                ((#[trigger] (side@)(j) == 2 ==> #[trigger] (side@)(i) == 2)
                && ((side@)(i) == 1 ==> (side@)(j) == 1)) by {
                let a = self.at(i as int);
                let b = self.at(j as int);
                assert(precedes(a,b));
                if (side@)(j) == 2 { name_transitive(a,b,key@); }
                if (side@)(i) == 1 { name_transitive(key@,a,b); }
            }
        }
        let found = locate_sorted(self.order.len(),false,compare,#[cfg(verus_keep_ghost)] side);
        #[cfg(verus_keep_ghost)]
        proof! {
            if let Err(p) = found {
                assert forall|i:int| 0 <= i < p implies precedes(self.at(i),key@) by {
                    assert((side@)(i as usize) == 2);
                }
                assert forall|i:int| p <= i < self.order.len() implies precedes(key@,self.at(i)) by {
                    assert((side@)(i as usize) == 1);
                }
            }
        }
        found
    }


    // Keep the sorted position separate from the one-based declaration slot.
    // The same Omega rule sees both hits and misses, on reads and insertions.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.valid(),
        ensures
            r.0.is_some() == (if bind { !self.contains(name@) && self.values.len() < 4096 }
                else { self.contains(name@) }),
            bind && r.0.is_some() ==> r.0.unwrap() == self.values.len() && self.gap(name@,r.1 as int),
            !bind && r.0.is_some() ==> r.0.unwrap() < self.values.len() && self.keys@[r.0.unwrap() as int]@ == name@,
            forall|i:int| !bind && 0 <= i < self.keys.len() && #[trigger] self.keys@[i]@ == name@
                ==> r.0 == Some(i as usize),
    ))]
    fn resolve_symbol(&self, name: &[u8], bind: bool) -> (Option<usize>,usize) {
        let (slot,p) = match self.find(name) {
            Ok(p) => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert forall|i:int| 0 <= i < self.keys.len()
                        && #[trigger] self.keys@[i]@ == name@
                        implies self.order@[p as int] == i by {
                        let j = self.locate(i);
                        self.unique(j, p as int);
                    }
                }
                (self.order[p] as usize + 1,p)
            }
            Err(p) => {
                #[cfg(verus_keep_ghost)]
                proof! { self.absent(name@,p as int); }
                (0,p)
            }
        };
        (symbol_slot(slot, 0, self.values.len(), bind),p)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.valid(),
        ensures r.is_some() == self.contains(name.spec_bytes()),
            r.is_some() ==> 1 <= r.unwrap() <= self.values.len()
                && self.keys@[r.unwrap()-1]@ == name.spec_bytes(),
            forall|i:int| 0 <= i < self.keys.len() && #[trigger] self.keys@[i]@ == name.spec_bytes()
                ==> r == Some((i+1) as usize),
    ))]
    pub(crate) fn slot(&self, name: &str) -> Option<usize> {
        let index = self.resolve_symbol(name.as_bytes(),false).0?;
        Some(index + 1)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.valid(),
        ensures r.is_some() == self.contains(name.spec_bytes()),
            forall|i:int| 0 <= i < self.keys.len() && #[trigger] self.keys@[i]@ == name.spec_bytes()
                ==> *r.unwrap() == self.values@[i],
    ))]
    pub(crate) fn get(&self, name: &str) -> Option<&T> {
        let index = self.resolve_symbol(name.as_bytes(),false).0?;
        Some(&self.values[index])
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires old(self).valid(), old(self).keys.len() < 4096, old(self).gap(key@, p as int),
        ensures final(self).valid(), final(self).keys@ == old(self).keys@.push(key),
            final(self).values@ == old(self).values@.push(value),
    ))]
    fn insert(&mut self, p: usize, key: Vec<u8>, value: T) {
        let n = self.keys.len();
        self.keys.push(key);
        self.values.push(value);
        self.order.insert(p, n as u16);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|i:int| 0 <= i < self.order.len() implies
                self.order@[i] < self.keys.len() && self.at(i) == (
                    if i == p { key@ } else { old(self).at(if i < p { i } else { i-1 }) }
                ) by {
                if i != p {
                    let j = if i < p { i } else { i-1 };
                    assert(self.order@[i] == old(self).order@[j]);
                }
            }
            assert forall|i:int| 0 <= i < self.keys.len() implies self.listed(i) by {
                if i == n {
                    assert(self.order@[p as int] == i);
                } else {
                    let j = old(self).locate(i);
                    assert(self.order@[if j < p {j} else {j+1}] == i);
                }
            }
            assert forall|i:int,j:int| 0 <= i < j < self.order.len() implies
                precedes(#[trigger] self.at(i), #[trigger] self.at(j)) by {
                if i != p && j != p {
                    assert(precedes(old(self).at(if i < p { i } else { i-1 }),
                        old(self).at(if j < p { j } else { j-1 })));
                }
            }
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).valid(),
        ensures final(self).valid(),
            r.is_some() == (!old(self).contains(name@) && old(self).values.len() < 4096),
            r.is_none() ==> *old(self) == *final(self),
            r.is_some() ==> r.unwrap() == old(self).values.len()
                && final(self).keys@ == old(self).keys@.push(name)
                && final(self).values@ == old(self).values@.push(value),
    ))]
    pub(crate) fn bind(&mut self, name: Vec<u8>, value: T) -> Option<usize> {
        self.try_bind(name,value).ok()
    }

    // Report the rejected key without copying every successful insertion.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).valid(),
        ensures final(self).valid(),
            r.is_ok() == (!old(self).contains(name@) && old(self).values.len() < 4096),
            r.is_err() ==> *old(self) == *final(self) && r.unwrap_err() == name,
            r.is_ok() ==> r.unwrap() == old(self).values.len()
                && final(self).keys@ == old(self).keys@.push(name)
                && final(self).values@ == old(self).values@.push(value),
    ))]
    fn try_bind(&mut self, name: Vec<u8>, value: T) -> Result<usize,Vec<u8>> {
        let (Some(i),p) = self.resolve_symbol(&name,true) else { return Err(name) };
        self.insert(p, name, value);
        Ok(i)
    }
}

/// Scan only the shared prefix. A zero byte is part of the name.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r <= 2, (r == 0) == (a@ == b@),
        (r == 1) == precedes(a@, b@), (r == 2) == precedes(b@, a@),
))]
pub fn name_order(a: &[u8], b: &[u8]) -> u64 {
    let (order,_i) = ordered_prefix(OrderInput::Bytes(a),OrderInput::Bytes(b));
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|k:int| 0 <= k < _i implies #[trigger] a@[k] == b@[k] by {
            assert(OrderInput::Bytes(a).item(k) == OrderInput::Bytes(b).item(k));
        }
        name_decided(a@, b@, _i as int, order);
    }
    order
}

// The empty slice is a valid comparison operand. A missing word is not.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == match b { Some(key) => a@ == key@, None => false },
))]
pub(crate) fn same_name(a: &[u8], b: Option<&[u8]>) -> bool {
    let order = match b { Some(key) => name_order(a, key), None => 0 };
    generated_terminal::omega_same_name([b.is_some() as u64, order]).1[0] == 1
}


#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires mark <= 20,
    ensures r == (if shadow { 2int } else if kind == 1 && mark != 14 { 1 } else { 0 }),
))]
pub fn identifier(kind: u64, mark: u64, shadow: bool) -> u64 {
    generated_terminal::omega_binding([1, kind, mark, shadow as u64]).1[0]
}

// A cursor offset starts at zero. A generated request starts at one, with
// zero reserved for no request. Rust borrows the selected element.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures {
        let at = slot as int - (if one_based { 1int } else { 0int });
        &&& r.is_some() == (0 <= at < ts.len())
        &&& r.is_some() ==> *r.unwrap() == ts[at]
    },
))]
pub(crate) fn source_item<T>(ts: &[T], slot: usize, one_based: bool) -> Option<&T> {
    let [present,at] = generated_statement::omega_source_address([
        ts.len() as u64, slot as u64, one_based as u64,
    ]).1;
    if present == 1 { Some(&ts[at as usize]) } else { None }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == if pos < ts.len() { ts[pos as int].raw } else { "" },
))]
fn source_spelling<'a>(ts: &[Token<'a>], pos: usize) -> &'a str {
    match source_item(ts,pos,false) { Some(t) => t.raw, None => "" }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires i < ts.len() ==> ts[i as int].operand <= 20,
    ensures if ts.len() <= i { r == (3u64, "") } else {
        let t = ts[i as int];
        &&& r.0 == if names_width(t.raw.spec_bytes(),binding) { 2u64 }
            else if well_named(t,binding) { 1 } else { 0 }
        &&& r.1 == t.raw
    },
))]
fn binding_at<'a>(ts: &[Token<'a>], i: usize, binding: Option<(&[u8],u64)>)
    -> (u64, &'a str)
{
    let (raw, input) = match source_item(ts,i,false) {
        Some(t) => (t.raw, [1, t.kind, t.operand, bound_spelling(t.raw,binding) as u64]),
        None => ("", [0, 0, 0, 0]),
    };
    (generated_terminal::omega_binding(input).1[0], raw)
}

#[derive(Clone, Copy)]
pub struct Cursor<'a> {
    pub tokens: &'a [Token<'a>],
    pub position: usize,
}

#[derive(Clone, Copy)]
pub enum Slot {
    Span,
    Body(u64),
    Operand(u64),
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires table <= 3,
    ensures r == if table == 0 { 1u64 } else { match token {
        None => 0, Some(t) => if table == 1 { t.body } else if table == 2 { t.operand } else { t.header },
    } },
))]
fn token_mark(token: Option<&Token<'_>>, table: u64) -> u64 {
    let [body,operand,header] = match token {
        Some(t) => [t.body,t.operand,t.header],
        None => [0;3],
    };
    generated_text::omega_token_mark([table,body,operand,header]).1[0]
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires table <= 3,
    ensures r == if table == 0 { 1u64 } else if pos >= ts.len() { 0 }
        else if table == 1 { ts[pos as int].body }
        else if table == 2 { ts[pos as int].operand } else { ts[pos as int].header },
))]
fn read_mark(ts: &[Token<'_>], pos: usize, table: u64) -> u64 {
    token_mark(source_item(ts,pos,false),table)
}

/// The generated cursor requests a mark only for a fitting, checked span.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires pos + ts.len() <= 4096, 1 <= span <= 4096,
    ensures r.0 == (if padding(slot) { 1int } else if ts.len() < span { 2 }
        else if slot_matches(slot,ts@) { 1 } else { 0 }),
        r.1 == (if !padding(slot) && r.0 == 1 { span as int } else { 0 }),
        r.1 <= ts.len(), r.2 == pos + r.1, r.2 <= 4096,
))]
fn consume(pos: usize, ts: &[Token<'_>], span: usize, slot: Slot) -> (u64, usize, usize) {
    let (table,want) = match slot {
        Slot::Span => (0,1),
        Slot::Body(n) => (1,n),
        Slot::Operand(n) => (2,n),
    };
    let [pos,left,span] = [pos as u64,ts.len() as u64,span as u64];
    let first = generated_terminal::omega_consume([pos,left,span,table,want,0,0]).1;
    let request = first[3];
    let [event,step,next,_] = if request == 0 {
        first
    } else {
        let seen = read_mark(ts,0,request);
        generated_terminal::omega_consume([pos,left,span,table,want,1,seen]).1
    };
    (event, step as usize, next as usize)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires i <= size <= 4096,
    ensures r.0 == if i == size { 0int } else if reply.is_none() { 3 }
        else if reply.unwrap() == open { 2 } else { 1 },
        r.1 == i, r.2 == if r.0 == 1 || r.0 == 2 { i + 1 } else { i as int },
))]
fn deferred_mark(size: usize, i: usize, open: u64, reply: Option<u64>) -> (u64,usize,usize) {
    let input = match reply { Some(mark) => [1u64,mark], None => [0u64,0] };
    let [action,slot,next] = generated_text::omega_defer([
        size as u64, i as u64, open, input[0], input[1],
    ]).1;
    (action,slot as usize,next as usize)
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn padding(s: Slot) -> bool {
        match s { Slot::Body(n) | Slot::Operand(n) => n == 0, _ => false }
    }

    pub open spec fn slot_matches(s: Slot, t: Seq<Token<'_>>) -> bool {
        match s {
            Slot::Span => true,
            Slot::Body(n) => t.len() > 0 && t[0].body == n,
            Slot::Operand(n) => t.len() > 0 && t[0].operand == n,
        }
    }
}

impl<'a> Cursor<'a> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).position + old(self).tokens.len() <= 4096,
            1 <= span <= 4096,
        ensures
            r.is_ok() == (padding(slot) || (span <= old(self).tokens.len()
                && slot_matches(slot, old(self).tokens@))),
            r.is_err() ==> *final(self) == *old(self)
                && r == Err(if span > old(self).tokens.len() { 2u64 } else { 0 }),
            r.is_ok() ==> {
                let n = if padding(slot) { 0int } else { span as int };
                &&& r.unwrap()@ == old(self).tokens@.take(n)
                &&& final(self).tokens@ == old(self).tokens@.skip(n)
                &&& final(self).position == old(self).position + n
            },
            final(self).position + final(self).tokens.len() == old(self).position + old(self).tokens.len(),
    ))]
    pub fn take(&mut self, span: usize, slot: Slot) -> Result<&'a [Token<'a>], u64> {
        let ts = self.tokens;
        let (event, step, next) = consume(self.position, ts, span, slot);
        if event != 1 { return Err(event); }
        self.tokens = &ts[step..];
        self.position = next;
        Ok(&ts[..step])
    }

    // The delayed contract excludes the first opening brace. The main
    // cursor starts just past it and keeps the original absolute offset.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).position + old(self).tokens.len() <= 4096, open > 0,
        ensures match r {
            None => *final(self) == *old(self) && (forall|i: int| 0 <= i < old(self).tokens.len()
                ==> #[trigger] old(self).tokens[i].body != open),
            Some(post) => {
                let i = post.tokens.len() as int;
                &&& i < old(self).tokens.len()
                &&& post.position == old(self).position
                &&& post.tokens@ == old(self).tokens@.take(i)
                &&& old(self).tokens[i].body == open
                &&& (forall|k: int| 0 <= k < i ==> #[trigger] post.tokens[k].body != open)
                &&& final(self).tokens@ == old(self).tokens@.skip(i + 1)
                &&& final(self).position == post.position + i + 1
            },
        },
    ))]
    pub fn defer(&mut self, open: u64) -> Option<Self> {
        let ts = self.tokens;
        let mut i = 0usize;
        loop {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                verus_proof_expr!(*self == *old(self)), verus_proof_expr!(ts == self.tokens),
                verus_proof_expr!(self.position + ts.len() <= 4096),
                open > 0, i <= ts.len(),
                verus_proof_expr!(forall|k: int| 0 <= k < i ==> #[trigger] ts[k].body != open),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases(ts.len() - i);
            let (request,slot,_) = deferred_mark(ts.len(),i,open,None);
            if request == 0 { return None; }
            let (event,saved,next) = deferred_mark(ts.len(),i,open,Some(ts[slot].body));
            match event {
                1 => i = next,
                _ => {
                    let post = Self { tokens: &ts[..saved], position: self.position };
                    self.take(next, Slot::Span).unwrap();
                    return Some(post);
                }
            }
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.position + self.tokens.len() <= 4096,
        ensures ({
            let start = if declaration { 1int } else { 0 };
            let suffix = if declaration { 1int } else { 3 };
            let n = end - self.position;
            &&& r.is_some() == (start + suffix < n <= self.tokens.len())
            &&& r.is_some() ==> r.unwrap()@ == self.tokens@.subrange(start, n - suffix)
        }),
    ))]
    pub fn enclosed_path(&self, end: usize, declaration: bool) -> Option<&'a [Token<'a>]> {
        let [ok, lo, skip] = generated_scanner::omega_capture([
            self.position as u64, self.tokens.len() as u64, end as u64, declaration as u64,
        ]).1;
        if ok == 0 { return None; }
        let hi = generated_terminal::omega_copy_span([skip,end as u64]).1[0];
        Some(&self.tokens[lo as usize..hi as usize])
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == (a.len() == b.len() && forall|k: int| 0 <= k < a.len()
        ==> #[trigger] a[k].raw.spec_bytes() == b[k].raw.spec_bytes()),
))]
pub fn same_path(a: &[Token<'_>], b: &[Token<'_>]) -> bool {
    let (mut action, mut i) = prefix_request(1, a.len(), b.len(), 0, 0);
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            i <= a.len(), i <= b.len(),
            verus_proof_expr!(action == 3 ==> a.len() == b.len() && i < a.len()),
            verus_proof_expr!(action == 0 ==> a.len() == b.len() && i == a.len()),
            verus_proof_expr!(forall|k: int| 0 <= k < i
                ==> #[trigger] a[k].raw.spec_bytes() == b[k].raw.spec_bytes()),
            verus_proof_expr!(action != 0 && action != 3 && a.len() == b.len()
                ==> i < a.len() && a[i as int].raw.spec_bytes() != b[i as int].raw.spec_bytes()),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((a.len() - i, verus_proof_expr!(if action == 3 { 1int } else { 0int })));
        if action != 3 { return action == 0; }
        let order = name_order(a[i].raw.as_bytes(), b[i].raw.as_bytes());
        let next = prefix_request(1, a.len(), b.len(), i, order + 1);
        action = next.0;
        i = next.1;
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires field <= 2,
    ensures r == (if field == 0 { 1int } else if field == 1 { 18 } else { 14 }),
))]
fn layout(field: u64) -> u64 {
    generated_terminal::omega_layout([field]).1[0]
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires 1 <= state <= 29,
    ensures r == (if state == 1 || state == 3 || state == 5 || state == 10 || state == 17 { 1int }
        else if state == 2 { 2 } else if state == 6 { 3 } else if state == 8 { 4 }
        else if state == 13 { 5 } else if state == 16 { 6 } else if state == 23 { 7 }
        else if state == 28 { 8 } else if state == 29 { 9 } else { 0 }),
        r == 0 ==> state <= 27,
))]
fn declaration_action(state: u64) -> u64 {
    generated_terminal::omega_declaration([state]).1[0]
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == if word.len() == 0 { 0int }
        else if word.len() == 6 && word@[0] == b'm' && word@[1] == b'o'
            && word@[2] == b'd' && word@[3] == b'u' && word@[4] == b'l' && word@[5] == b'e' { 1 }
        else if word.len() == 4 && word@[0] == b't' && word@[1] == b'y'
            && word@[2] == b'p' && word@[3] == b'e' { 2 }
        else if word.len() == 1 && word@[0] == b'@' { 3 }
        else if word.len() == 2 && word@[0] == b':' && word@[1] == b':' { 4 }
        else if word.len() == 1 && word@[0] == b',' { 5 }
        else { 6 },
))]
fn lead(word: &[u8]) -> u64 {
    lexer::generated_vocabulary::omega_lead([
        word.len() as u64, decl_byte(word, 0), decl_byte(word, 1), decl_byte(word, 2),
        decl_byte(word, 3), decl_byte(word, 4), decl_byte(word, 5),
    ]).1[0]
}

/// Only exact heads start a declaration. Independently check the two
/// backward edges: path components and list elements.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires state <= 25, exports <= 4096,
    ensures
        1 <= r <= 29,
        r == (if state == 0 {
            if word.len() == 0 { if exports == 0 { 29int } else { 28 } }
            else if word.len() == 6 && word@[0] == b'm' && word@[1] == b'o'
                && word@[2] == b'd' && word@[3] == b'u' && word@[4] == b'l' && word@[5] == b'e' { 1 }
            else if word.len() == 4 && word@[0] == b't' && word@[1] == b'y'
                && word@[2] == b'p' && word@[3] == b'e' { 5 }
            else if word.len() == 1 && word@[0] == b'@' { 10 }
            else { 27 }
        } else if state == 2 {
            if word.len() == 2 && word@[0] == b':' && word@[1] == b':' { 3 } else { 4 }
        } else if state == 3 { 2 }
        else if state == 16 { if word.len() == 1 && word@[0] == b',' { 17 } else { 18 } }
        else if state == 17 { 16 }
        else { state + 1 }),
))]
pub fn declaration(state: u64, word: &[u8], exports: usize) -> u64 {
    generated_decl::omega_step([state, lead(word), exports as u64]).1[0]
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn declaration_text(state: u64) -> Seq<u8> {
        if state == 4 || state == 9 { seq![b';'] }
        else if state == 7 || state == 14 { seq![b'='] }
        else if state == 11 { seq![b'i',b'n',b's',b't',b'a',b'n',b't',b'i',b'a',b't',b'e'] }
        else if state == 12 { seq![b'('] }
        else if state == 15 { seq![b'['] }
        else if state == 18 { seq![b']'] }
        else if state == 19 { seq![b')'] }
        else if state == 21 { seq![b'<'] }
        else if state == 22 { seq![b'c',b'o',b'n',b's',b't'] }
        else if state == 24 { seq![b':'] }
        else if state == 25 { seq![b'u',b's',b'i',b'z',b'e'] }
        else if state == 26 { seq![b'>'] }
        else { seq![b'f',b'n'] }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires state <= 27, i <= 11,
    ensures r <= 255, (r == 0) == (i >= declaration_text(state).len()),
        i < declaration_text(state).len() ==> r == declaration_text(state)[i as int],
))]
fn declaration_byte(state: u64, i: usize) -> u64 {
    generated_scanner::omega_terminal([state, i as u64]).1[0]
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires state <= 27,
    ensures r@ == declaration_text(state),
))]
pub(crate) fn expected_terminal(state: u64) -> Vec<u8> {
    let mut out = Vec::new();
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            state <= 27,
            verus_proof_expr!(out.len() <= declaration_text(state).len() <= 11),
            verus_proof_expr!(out@ == declaration_text(state).take(out.len() as int)),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((11 - out.len(),));
        let c = declaration_byte(state, out.len());
        if c == 0 {
            #[cfg(verus_keep_ghost)]
            proof! { vstd::assert_seqs_equal!(out@, declaration_text(state)); }
            return out;
        }
        out.push(c as u8);
        #[cfg(verus_keep_ghost)]
        proof! { vstd::assert_seqs_equal!(out@, declaration_text(state).take(out.len() as int)); }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires state <= 27,
    ensures r == (word@ == declaration_text(state)),
))]
fn declaration_matches(state: u64, word: &[u8]) -> bool {
    let mut i = 0;
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            state <= 27, i <= word.len(),
            verus_proof_expr!(i <= declaration_text(state).len() <= 11),
            verus_proof_expr!(forall|j: int| 0 <= j < i ==> word@[j] == declaration_text(state)[j]),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((word.len() - i,));
        let want = declaration_byte(state, i);
        let (_, [event,next]) = generated_scanner::omega_probe([
            want, decl_byte(word, i), i as u64, word.len() as u64,
        ]);
        if event != 2 {
            #[cfg(verus_keep_ghost)]
            proof! {
                if event == 1 { vstd::assert_seqs_equal!(word@, declaration_text(state)); }
            }
            return event == 1;
        }
        i = next as usize;
    }
}

/// A scope operation includes its last terminal. Only a complete
/// terminal match may request a module, alias or function group.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires 1 <= state <= 29, first <= exports <= 4096,
    ensures
        r.0 == (if state == 1 || state == 3 || state == 5 || state == 10 || state == 17 { 1int }
            else if state == 2 { 2 } else if state == 6 { 3 } else if state == 8 { 4 }
            else if state == 13 { 5 } else if state == 16 { 6 }
            else if state == 28 { 8 } else if state == 29 { 9 }
            else if state == 23 { if binder.len() > 0 && word@ == binder@ { 1 } else { 7 } }
            else if word@ != declaration_text(state) { 0 }
            else if state == 4 || state == 9 { 10 }
            else if state == 26 || state == 27 { 12 } else { 1 }),
        r.0 == 0 ==> state <= 27,
        r.0 >= 10 ==> word.len() > 0,
        r.1 == (if r.0 != 10 { 0int } else if state == 4 { 1 } else { 2 }),
        r.2 == (if r.0 == 10 && state == 4 { exports } else { first }), r.3 == exports,
))]
pub fn declaration_read(state: u64, word: &[u8], binder: &[u8], first: usize, exports: usize)
    -> (u64, usize, usize, usize)
{
    let action = declaration_action(state);
    let same = match action {
        0 => declaration_matches(state, word),
        7 => same_name(word, if binder.is_empty() { None } else { Some(binder) }),
        _ => true,
    };
    let (_, [read, edit, begin, limit]) = generated_decl::omega_scope([
        state, first as u64, exports as u64, action, same as u64,
    ]);
    (read, edit as usize, begin as usize, limit as usize)
}

// Request only the facts needed by this declaration slot. The generated
// transition owns error precedence and how far the cursor advances.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires read <= 12, mark <= 20,
    ensures
        r.0 == (if read == 0 || read == 4 || read == 7 || read == 8 || read == 9 { read as int }
            else if word.len() == 0 { if read == 5 { 13 } else { 14 } }
            else if read == 3 && parsed_form(word@, true, 0, 0, 0) == TypeForm::Invalid { 15 }
            else if read == 2 || read == 3 || read == 5 {
                if kind != 1 || mark == 14 { 16 } else if read == 5 { 5 } else { 1 }
            } else if read == 6 {
                if !(exists|w: u64| #[trigger] decimal_read(word@, 0, w as int)) { 17 }
                else if r.2 == 0 || r.2 > 4096 { 18 }
                else if seen[(r.2 - 1) as int] { 19 } else { 6 }
            } else { read as int }),
        r.0 == 6 || r.0 == 18 || r.0 == 19 ==> decimal_read(word@, 0, r.2 as int),
        10 <= r.0 <= 12 ==> read == r.0 && r.1 == 1,
        r.0 == 6 ==> read == 6 && 1 <= r.2 <= 4096 && r.3 + 1 == r.2 && !seen[r.3 as int],
        r.1 == (if r.0 == 1 || r.0 == 5 || r.0 == 6 || 10 <= r.0 <= 12 { 1int } else { 0 }),
        r.1 > 0 ==> word.len() > 0,
))]
fn declaration_advance(read: u64, word: &[u8], kind: u64, mark: u64, seen: &[bool; 4096])
    -> (u64, usize, u64, usize)
{
    let (_, [name, check_type, width]) = generated_scanner::omega_declaration_facts([read]);
    let valid = name == 1 && identifier(kind, mark, false) == 1;
    let builtin = check_type == 1 && type_head(word) != 0;
    let number = if width == 1 { read_decimal(word) } else { None };
    let w = match number { Some(w) => w, None => 0 };
    #[cfg(verus_keep_ghost)]
    proof! {
        if read == 6 && word.len() > 0 {
            if number.is_some() {
                assert(decimal_read(word@, 0, w as int));
            } else {
                assert forall|v: u64| !#[trigger] decimal_read(word@, 0, v as int) by {};
            }
        }
    }
    let [slot] = generated_decl::omega_width([w]).1;
    let duplicate = slot < 4096 && seen[slot as usize];
    let [op, step] = generated_decl::omega_advance([
        read, word.is_empty() as u64, valid as u64, builtin as u64,
        number.is_some() as u64, slot, duplicate as u64,
    ]).1;
    (op, step as usize, w, slot as usize)
}

// Export counts at the module boundary and at the start of the group.
#[derive(Clone, Copy)]
pub struct CallRange { pub first: usize, pub limit: usize }

pub enum Heading<'a> {
    End,
    Updated,
    Group(&'a str, Vec<u64>, CallRange),
}

pub(crate) struct Namespace<'a> {
    pub(crate) module: &'a [Token<'a>],
    pub(crate) first: usize,
    pub(crate) types: Symbols<Type>,
}

#[derive(Debug)]
pub enum DeclError<'a> {
    Terminal(u64, &'a str),
    Binder(&'a str, &'a str),
    Builtin(&'a str),
    Identifier(&'a str),
    MissingBinder,
    Number,
    Duplicate(u64),
    Range(u64),
    Eof,
    Empty,
}

#[cfg(verus_keep_ghost)]
verus! {
    proof fn extended_widths(list: Seq<u64>, w: u64)
        ensures forall|x: u64| #[trigger] list.push(w).contains(x) == (x == w || list.contains(x)),
    {
        let entries = list.push(w);
        assert forall|x: u64| #[trigger] entries.contains(x) == (x == w || list.contains(x)) by {
            if x == w {
                assert(entries[list.len() as int] == x);
            } else if list.contains(x) {
                let k = choose|k: int| 0 <= k < list.len() && list[k] == x;
                assert(entries[k] == x);
            } else if entries.contains(x) {
                let k = choose|k: int| 0 <= k < entries.len() && entries[k] == x;
                assert(k < list.len() && list[k] == x);
            }
        }
    }

    #[verifier::opaque]
    pub open spec fn pending_alias<'a>(head: Cursor<'a>, types: &Symbols<Type>, ty: Type, i: usize) -> bool {
        exists|a: Cursor<'a>, b: Cursor<'a>| {
            &&& suffix_of(head,a) && a.position == head.position + 3
            &&& #[trigger] reads(a,b,None,*types,false,ty,false)
            &&& suffix_of(head,b) && b.position == head.position + i
        }
    }

    impl<'a> Namespace<'a> {
        pub closed spec fn snapshot(&self) -> Self { *self }
    }

    // Compare the committed table with the source, independently of the generated edit.
    pub(crate) open spec fn scope_change<'a>(head: Cursor<'a>, n: int, exports: usize,
        prior: Namespace<'a>, next: Namespace<'a>) -> bool
    {
        let ts = head.tokens@;
        &&& 3 <= n <= ts.len()
        &&& ts[n-1].raw.spec_bytes() == seq![b';']
        &&& if ts[0].raw.spec_bytes() == seq![b'm',b'o',b'd',b'u',b'l',b'e'] {
            &&& next.first == exports
            &&& next.module@ == ts.subrange(1,n-1)
            &&& next.types.values.len() == 0
        } else {
            let k = prior.types.values.len();
            &&& ts[0].raw.spec_bytes() == seq![b't',b'y',b'p',b'e']
            &&& n >= 5 && ts[2].raw.spec_bytes() == seq![b'=']
            &&& next.first == prior.first && next.module == prior.module
            &&& next.types.values.len() == k + 1
            &&& next.types.keys@ == prior.types.keys@.push(next.types.keys@[k as int])
            &&& next.types.values@ == prior.types.values@.push(next.types.values@[k as int])
            &&& next.types.keys@[k as int]@ == ts[1].raw.spec_bytes()
            &&& pending_alias(head,&prior.types,next.types.values@[k as int],(n-1) as usize)
        }
    }

    pub open spec fn declared_widths(ts: Seq<Token<'_>>, ws: Seq<u64>) -> bool {
        &&& ws.no_duplicates()
        &&& forall|j: int| 0 <= j < ws.len() ==> {
            &&& 6 + 2*j < ts.len()
            &&& 1 <= #[trigger] ws[j] <= 4096
            &&& decimal_read(ts[6 + 2*j].raw.spec_bytes(), 0, ws[j] as int)
        }
    }
}

impl<'a> Cursor<'a> {
    // An incomplete head never changes the cursor or the namespace.
    // The closing operation supplies the table edit and export boundary.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(scope).first <= exports <= 4096, old(scope).types.checked_types(),
            old(self).position + old(self).tokens.len() <= 4096,
            forall|k: int| 0 <= k < old(self).tokens.len() ==>
                #[trigger] old(self).tokens[k].operand <= 20
                && old(self).tokens[k].raw.spec_bytes().len() > 0,
        ensures
            r.is_err() ==> *final(self) == *old(self) && *final(scope) == *old(scope),
            final(scope).types.checked_types(), final(scope).first <= exports,
            r.is_ok() && r.unwrap() != Heading::Updated ==> *final(scope) == *old(scope),
            r.is_ok() ==> {
                let n = final(self).position - old(self).position;
                let ts = old(self).tokens@;
                &&& 0 <= n <= ts.len()
                &&& final(self).tokens@ == ts.skip(n)
                &&& match r.unwrap() {
                    Heading::End => n == 0 && ts.len() == 0 && exports > 0,
                    Heading::Updated => scope_change(*old(self),n,exports,*old(scope),*final(scope)),
                    Heading::Group(key, widths, range) => range.first == old(scope).first && range.limit == exports
                        && if widths.len() == 0 { n == 1 && ts[0].raw.spec_bytes() == seq![b'f',b'n'] }
                        else {
                            &&& n == 14 + 2 * widths.len()
                            &&& key == ts[3].raw
                            &&& ts[n-4].raw.spec_bytes() == key.spec_bytes()
                            &&& ts[n-1].raw.spec_bytes() == seq![b'>']
                            &&& declared_widths(ts, widths@)
                        },
                }
            },
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    pub(crate) fn heading(&mut self, scope: &mut Namespace<'a>, exports: usize)
        -> Result<Heading<'a>, StreamError<'a>>
    {
        use StreamError::{Duplicate, Grammar, Signature};
        let mut alias = None;
        let ts = self.tokens;
        let mut state = 0u64;
        let mut i = 0usize;
        let mut key = "";
        let mut widths = Vec::new();
        let mut seen = [false; 4096];
        loop {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                scope.first <= exports, exports <= 4096, i <= ts.len(),
                verus_proof_expr!(scope.snapshot() == old(scope).snapshot() && scope.types.checked_types()),
                verus_proof_expr!(alias.is_some() == (state == 8)),
                verus_proof_expr!(1 <= state <= 3 ==> ts[0].raw.spec_bytes() == seq![b'm',b'o',b'd',b'u',b'l',b'e']),
                verus_proof_expr!(5 <= state <= 8 ==> ts[0].raw.spec_bytes() == seq![b't',b'y',b'p',b'e']),
                verus_proof_expr!(state == 8 ==> i >= 4 && ts[2].raw.spec_bytes() == seq![b'=']
                    && input_type(alias.unwrap()) && pending_alias(*self,&scope.types,alias.unwrap(),i)),
                verus_proof_expr!(*self == *old(self) && ts == self.tokens),
                verus_proof_expr!(self.position + ts.len() <= 4096),
                verus_proof_expr!(forall|k: int| 0 <= k < ts.len() ==>
                    #[trigger] ts[k].operand <= 20 && ts[k].raw.spec_bytes().len() > 0),
                verus_proof_expr!(state == 0 && i == 0 || 1 <= state <= 3 && i >= state
                    || 5 <= state <= 7 && i == state - 4 || state == 8 && i >= 4
                    || 10 <= state <= 15 && i == state - 9
                    || 16 <= state <= 17 && i == state - 11 + 2 * widths.len()
                    || 18 <= state <= 25 && i == state - 12 + 2 * widths.len()),
                verus_proof_expr!(state == 7 ==> ts[2].raw.spec_bytes() == seq![b'=']),
                verus_proof_expr!(state >= 13 ==> key == ts[3].raw),
                verus_proof_expr!(state >= 23 ==> ts[10 + 2*widths.len()].raw.spec_bytes() == key.spec_bytes()),
                verus_proof_expr!((state >= 16) == (widths.len() > 0)),
                verus_proof_expr!(declared_widths(ts@, widths@)),
                verus_proof_expr!(forall|j: int| 0 <= j < 4096 ==>
                    #[trigger] seen[j] == widths@.contains((j + 1) as u64)),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases(ts.len() - i);
            let (word, kind, mark) = match source_item(ts,i,false) {
                Some(t) => (t.raw,t.kind,t.operand),
                None => ("",0,0),
            };
            state = declaration(state, word.as_bytes(), exports);
            let (read, edit, begin, limit) =
                declaration_read(state, word.as_bytes(), key.as_bytes(), scope.first, exports);
            let (op, step, w, width_slot) = declaration_advance(read, word.as_bytes(), kind, mark, &seen);
            let next = i + step;
            #[cfg(verus_keep_ghost)]
            proof! {
                reveal_strlit("");
                if i == ts.len() { assert(word.spec_bytes().len() == 0 && step == 0); }
                assert(next <= ts.len());
                assert(next <= 4096);
            }
            match op {
                0 => return Err(Grammar(DeclError::Terminal(state, word))),
                1 => {}
                4 => {
                    let mut at = *self;
                    at.take(next, Slot::Span).unwrap();
                    #[cfg(verus_keep_ghost)]
                    let start = at;
                    #[cfg(verus_keep_ghost)]
                    proof! { type_suffix(*self,*self,at); }
                    let (ty,_) = at.resolved_type(&scope.types,None,false).map_err(|e| Signature(e,word))?;
                    alias = Some(ty);
                    i = at.position - self.position;
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        assert(pending_alias(*self,&scope.types,ty,i)) by {
                            reveal(pending_alias);
                            type_suffix(*self,start,at);
                            assert(reads(start,at,None,scope.types,false,ty,false));
                        }
                    }
                    continue;
                }
                5 => key = word,
                6 => {
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        assert(!widths@.contains(w));
                        extended_widths(widths@, w);
                    }
                    seen[width_slot] = true;
                    widths.push(w);
                }
                7 => return Err(Grammar(DeclError::Binder(key, word))),
                8 => {
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        assert(i == 0 && exports > 0);
                        if i < ts.len() { assert(ts[i as int].operand <= 20); }
                        assert(ext_equal(ts@.skip(0), ts@));
                    }
                    return Ok(Heading::End);
                }
                9 => return Err(Grammar(DeclError::Empty)),
                10 => {
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        assert(next == i + 1 && ts[i as int].raw.spec_bytes() == seq![b';']);
                        assert(state == 4 || state == 9);
                    }
                    if edit == 1 {
                        scope.module = self.enclosed_path(self.position + next, true).unwrap();
                        scope.types = symbols();
                    } else {
                        let mut name = Vec::new();
                        name.extend_from_slice(ts[edit - 1].raw.as_bytes());
                        #[cfg(verus_keep_ghost)]
                        proof! {
                            assert(name@ == ts[1].raw.spec_bytes());
                            assert(pending_alias(*old(self),&old(scope).types,alias.unwrap(),i));
                        }
                        if scope.types.bind(name, alias.unwrap()).is_none() { return Err(Duplicate); }
                    }
                    scope.first = begin;
                    #[cfg(verus_keep_ghost)]
                    proof! { assert(scope_change(*old(self),next as int,exports,*old(scope),*scope)); }
                    self.take(next, Slot::Span).unwrap();
                    return Ok(Heading::Updated);
                }
                12 => {
                    self.take(next, Slot::Span).unwrap();
                    return Ok(Heading::Group(key, widths, CallRange { first: begin, limit }));
                }
                13 => return Err(Grammar(DeclError::MissingBinder)),
                14 => return Err(Grammar(DeclError::Eof)),
                15 => return Err(Grammar(DeclError::Builtin(word))),
                16 => return Err(Grammar(DeclError::Identifier(word))),
                17 => return Err(Grammar(DeclError::Number)),
                18 => return Err(Grammar(DeclError::Range(w))),
                19 => return Err(Grammar(DeclError::Duplicate(w))),
                _ => unreachable!(),
            }
            i = next;
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn group_width(ws: Seq<u64>, i: int) -> Option<u64> {
        if ws.len() == 0 { None } else { Some(ws[i]) }
    }
}

#[derive(Debug, PartialEq, Eq)]
pub(crate) enum ExportError { Unused, Capacity, Duplicate }

#[cfg(verus_keep_ghost)]
verus! {
    pub(crate) closed spec fn named_export(name: Seq<u8>, width: Option<u64>, key: Seq<u8>) -> bool {
        match width {
            None => key == name,
            Some(w) => {
                let prefix = name + seq![95u8,98u8];
                let digits = key.skip(prefix.len() as int);
                &&& key.len() > prefix.len()
                &&& key.take(prefix.len() as int) == prefix
                &&& decimal_read(digits,0,w as int)
                &&& digits.len() == 1 || digits[0] != 48
            }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires action <= 3, action == 2 ==> width.is_none(), action == 3 ==> width.is_some(),
    ensures
        (r == Err(ExportError::Unused)) == (action == 0),
        (r == Err(ExportError::Capacity)) == (action == 1),
        r.is_ok() == (action >= 2),
        r.is_ok() ==> named_export(name.spec_bytes(),width,r.unwrap()@),
))]
pub(crate) fn export_key(name: &str, width: Option<u64>, action: u64) -> Result<Vec<u8>,ExportError> {
    let present = width.is_some() as u64;
    let [request,_,_,_] = generated_decl::omega_export_name([action,present,0,40]).1;
    match request {
        0 => return Err(ExportError::Unused),
        1 => return Err(ExportError::Capacity),
        _ => {}
    }
    let mut key = Vec::new();
    key.extend_from_slice(name.as_bytes());
    #[cfg(verus_keep_ghost)]
    proof! { assert(ext_equal(key@,name.spec_bytes())); }
    if request == 3 {
        let (digits,first) = decimal(width.unwrap() as u128,false);
        let [_,offset,sep,letter] =
            generated_decl::omega_export_name([action,present,1,first as u64]).1;
        key.push(sep as u8);
        key.push(letter as u8);
        key.extend_from_slice(&digits[offset as usize..]);
        #[cfg(verus_keep_ghost)]
        proof! {
            let n = name.spec_bytes().len() + 2;
            assert(ext_equal(key@.take(n as int), name.spec_bytes() + seq![95u8,98u8]));
            let suffix = key@.skip(n as int);
            assert(ext_equal(suffix, digits@.subrange(first as int,40)));
            assert(width.is_some());
            assert(suffix[0] == digits[first as int]);
            assert(decimal_read(suffix,0,width.unwrap() as int));
            assert(suffix.len() == 1 || suffix[0] != 48);
            assert(named_export(name.spec_bytes(),width,key@));
        }
    }
    Ok(key)
}

// Only the ASCII instance suffix is appended. The source name may span
// many bytes and the declaration's translated body never leaves this module.
#[cfg(verus_keep_ghost)]
verus! {
    proof fn decimal_ascii(s: Seq<u8>, acc: int, v: int, i: int)
        requires decimal_read(s,acc,v), 0 <= i < s.len(),
        ensures s[i] <= 127,
        decreases i,
    {
        if i > 0 {
            decimal_ascii(s.drop_first(),10*acc+s[0]-48,v,i-1);
            assert(s.drop_first()[i-1] == s[i]);
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(
    requires named_export(vstd::utf8::encode_utf8(old(name)@),Some(width),key@),
    ensures vstd::utf8::encode_utf8(final(name)@) == key@,
))]
fn append_width(name: &mut String, key: &[u8], width: u64) {
    let _ = width;
    let n = name.as_str().as_bytes().len();
    let mut i = n;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(ext_equal(key@.take(n as int),vstd::utf8::encode_utf8(name@)));
        assert forall|j:int| n <= j < key.len() implies #[trigger] key[j] <= 127 by {
            if j >= n + 2 {
                let s = key@.skip(n+2);
                decimal_ascii(s,0,width as int,j-n-2);
                assert(s[j-n-2] == key[j]);
            } else {
                assert(key@.take(n+2)[j] == key[j]);
            }
        }
    }
    while i < key.len() {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            n <= i, i <= key.len(),
            verus_proof_expr!(forall|j:int| n <= j < key.len() ==> #[trigger] key[j] <= 127),
            verus_proof_expr!(vstd::utf8::encode_utf8(name@) == key@.take(i as int)),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases(key.len() - i);
        let c = key[i] as char;
        #[cfg(verus_keep_ghost)]
        proof! {
            let x = key[i as int] as u32;
            assert(x <= 127 && c as u32 == x);
            assert(x & 127u32 == x) by(bit_vector) requires x <= 127u32;
            vstd::utf8::encode_utf8_push(name@,c);
            assert(vstd::utf8::encode_scalar(c as u32) == seq![key[i as int]]);
            assert(ext_equal(key@.take(i as int) + seq![key[i as int]],key@.take(i+1)));
        }
        name.push(c);
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! { assert(ext_equal(key@.take(i as int),key@)); }
}

pub(crate) struct Exports<'a> {
    pub(crate) funcs: Symbols<Compiled>,
    #[cfg(verus_keep_ghost)]
    pub(crate) assembled: Ghost<Seq<(Compiled,&'a [Token<'a>])>>,
    pub(crate) paths: Vec<&'a [Token<'a>]>,
    #[cfg(verus_keep_ghost)]
    pub(crate) history: Ghost<Seq<Option<u64>>>,
}

#[cfg(verus_keep_ghost)]
verus! {
    // A row records the value before export, independently of the index
    // key. Every later insertion must preserve these rows and their paths.
    pub(crate) closed spec fn as_exported(f: Compiled, raw: Compiled, width: Option<u64>) -> bool {
        &&& f == (Function {name:f.name, ..raw})
        &&& named_export(raw.spelling(),width,f.spelling())
        &&& width.is_none() ==> f == raw
    }

    impl<'a> Exports<'a> {
        pub closed spec fn widths(&self) -> Seq<Option<u64>> { self.history@ }

        pub closed spec fn aligned(&self) -> bool {
            &&& self.funcs.valid()
            &&& self.funcs.values.len() == self.paths.len() == self.widths().len()
            &&& self.assembled@.len() == self.paths.len()
            &&& forall|i:int| 0 <= i < self.paths.len() ==> {
                &&& #[trigger] self.funcs.keys@[i]@ == self.funcs.values@[i].spelling()
                &&& as_exported(self.funcs.values@[i],self.assembled@[i].0,self.widths()[i])
                &&& self.paths@[i] == self.assembled@[i].1
            }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.ready(), r.widths().len() == 0,
))]
pub(crate) fn exports<'a>() -> Exports<'a> {
    Exports {
        funcs: symbols(), paths: Vec::new(),
        #[cfg(verus_keep_ghost)]
        assembled: verus_exec_expr!(Ghost(Seq::empty())),
        #[cfg(verus_keep_ghost)]
        history: verus_exec_expr!(Ghost(Seq::empty())),
    }
}

impl<'a> Exports<'a> {

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r@ == self.funcs.values@,
    ))]
    pub(crate) fn finish(self) -> Vec<Compiled> { self.funcs.values }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).ready(), action <= 3,
            forall|k:int| 0 <= k < item.params.len() ==> input_type(#[trigger] item.params@[k]),
            action == 2 ==> width.is_none(), action == 3 ==> width.is_some(),
        ensures final(self).ready(),
            r.is_err() ==> *final(self) == *old(self),
            r.is_ok() ==> {
                let i = old(self).paths.len() as int;
                &&& action >= 2
                &&& final(self).widths() == old(self).widths().push(width)
                &&& final(self).paths@ == old(self).paths@.push(module)
                &&& final(self).funcs.values@.take(i) == old(self).funcs.values@
                &&& final(self).funcs.keys@.take(i) == old(self).funcs.keys@
                &&& named_export(item.spelling(),width,final(self).funcs.keys@[i]@)
                &&& final(self).assembled@ == old(self).assembled@.push((item,module))
                &&& as_exported(final(self).funcs.values@[i],item,width)
            },
    ))]
    pub(crate) fn export<D: Diagnostics>(&mut self, item: Compiled, module: &'a [Token<'a>], key: &str,
        width: Option<u64>, action: u64) -> Result<(),String>
    {
        let bytes = match export_key(item.name.as_str(),width,action) {
            Ok(bytes) => bytes,
            Err(e) => return Err(D::export_error(e,key,item.name.as_str().as_bytes())),
        };
        let mut unit = item;
        if let Some(w) = width { append_width(&mut unit.name,&bytes,w); }
        if let Err(taken) = self.funcs.try_bind(bytes,unit) {
            return Err(D::export_error(ExportError::Duplicate,key,&taken));
        }
        self.paths.push(module);
        #[cfg(verus_keep_ghost)]
        proof! {
            self.history = Ghost(old(self).widths().push(width));
            self.assembled = Ghost(old(self).assembled@.push((item,module)));
            let n = old(self).paths.len() as int;
            assert(ext_equal(self.funcs.values@.take(n),old(self).funcs.values@));
            assert(ext_equal(self.funcs.keys@.take(n),old(self).funcs.keys@));
            assert forall|i:int| 0 <= i < self.paths.len() implies {
                &&& #[trigger] self.funcs.keys@[i]@ == self.funcs.values@[i].spelling()
                &&& as_exported(self.funcs.values@[i],self.assembled@[i].0,self.widths()[i])
                &&& self.paths@[i] == self.assembled@[i].1
            } by {
                if i < n { assert(old(self).funcs.keys@[i]@ == old(self).funcs.values@[i].spelling()); }
            }
            assert forall|i:int,j:int| 0 <= i < self.funcs.values.len() &&
                0 <= j < self.funcs.values@[i].params.len() implies
                input_type(#[trigger] self.funcs.values@[i].params@[j]) by {
                if i < n { assert(input_type(old(self).funcs.values@[i].params@[j])); }
            }
        }
        Ok(())
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires ws.len() <= 4096, i < ws.len() || (i == 0 && ws.len() == 0),
    ensures r.0 == group_width(ws@,i as int),
        r.1 == if i == 0 && ws.len() > 0 { ws.len()-1 } else { 0int },
        r.2 == if i+1 < ws.len() { i+1 } else { 0int },
))]
fn instance(ws: &[u64], i: usize) -> (Option<u64>,usize,usize) {
    let [slot,copies,next] = generated_decl::omega_instance([ws.len() as u64,i as u64]).1;
    let width = if slot == 0 { None } else { Some(ws[slot as usize - 1]) };
    (width,copies as usize,next as usize)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires span <= 4096, copies <= 4096,
    ensures r == copies * span, r <= 16777216,
))]
fn copy_charge(copies: usize, span: usize) -> u64 {
    let (mut round, mut left, mut charge) = (0u64, copies as u64, 0u64);
    #[cfg(verus_keep_ghost)]
    let mut prefix: Ghost<int> = verus_exec_expr!(Ghost(0int));
    #[cfg(verus_keep_ghost)]
    let mut powers: Ghost<Seq<int>> = verus_exec_expr!(Ghost(Seq::empty()));
    #[cfg(verus_keep_ghost)]
    proof! {
        powers@ = seq![1int,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192];
        assert(copies * span <= 16777216) by(nonlinear_arith)
            requires copies <= 4096, span <= 4096;
        assert(powers@[0] == 1 && powers@[13] == 8192);
        assert forall|j:int| 0 <= j <= 13 implies 1 <= #[trigger] powers@[j] <= 8192 by {}
        assert forall|j:int| 0 <= j < 13 implies #[trigger] powers@[j+1] == 2 * powers@[j] by {}
    }
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            round <= 13, left <= 8191, charge <= 16777216,
            copies <= 4096, span <= 4096,
            verus_proof_expr!(copies * span <= 16777216),
            verus_proof_expr!(powers@.len() == 14 && powers@[13] == 8192),
            verus_proof_expr!(forall|j:int| 0 <= j <= 13 ==> 1 <= #[trigger] powers@[j] <= 8192),
            verus_proof_expr!(forall|j:int| 0 <= j < 13 ==> #[trigger] powers@[j+1] == 2 * powers@[j]),
            verus_proof_expr!(0 <= prefix@ && charge == prefix@ * span),
            verus_proof_expr!(left + 8192 * prefix@ == copies * powers@[round as int]),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases(13-round);
        let [live,next,remaining,paid] = generated_delivery::omega_charge_budget([
            round,left,charge,span as u64,
        ]).1;
        if live == 0 {
            #[cfg(verus_keep_ghost)]
            proof! {
                if round == 13 {
                    assert(prefix@ == copies);
                } else if span != 0 {
                    assert(left == 0 && charge == 0);
                    assert(prefix@ == 0) by(nonlinear_arith)
                        requires prefix@ * span == 0, span > 0, prefix@ >= 0;
                    assert(copies == 0) by(nonlinear_arith)
                        requires copies * powers@[round as int] == 0,
                            powers@[round as int] >= 1, copies >= 0;
                }
            }
            return charge;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            let bit = if left >= 4096 { 1int } else { 0 };
            let prev = prefix@;
            let scale = powers@[round as int];
            let next_scale = powers@[next as int];
            prefix@ = 2 * prev + bit;
            assert(next_scale == 2 * scale);
            assert(remaining == 2 * left - 8192 * bit && remaining <= 8191);
            assert(remaining + 8192 * prefix@ == copies * next_scale) by(nonlinear_arith)
                requires next_scale == 2 * scale, remaining == 2 * left - 8192 * bit,
                    prefix@ == 2 * prev + bit, left + 8192 * prev == copies * scale;
            assert(paid == prefix@ * span) by(nonlinear_arith)
                requires paid == 2 * charge + bit * span, charge == prev * span, prefix@ == 2 * prev + bit;
            assert(copies * next_scale <= copies * 8192) by(nonlinear_arith)
                requires copies >= 0, next_scale <= 8192;
            assert(prefix@ <= copies);
            assert(paid <= copies * span) by(nonlinear_arith)
                requires prefix@ <= copies, span >= 0, paid == prefix@ * span;
        }
        round = next;
        left = remaining;
        charge = paid;
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires size <= 4096, span <= 4096, copies <= 4096, base + added <= 4096,
        !named ==> copies == 0,
    ensures r.0 == (if !named { 2int } else if !used { 0 }
            else if size + copies * span > 4096 { 1 } else { 3 }),
        r.1 == size + copies * span, r.2 == base + added,
        r.0 >= 2 ==> r.1 <= 4096, r.3 == (r.0 >= 2 && next == 0),
))]
fn group_commit(named: bool, used: bool, size: usize, copies: usize,
    span: usize, base: usize, added: usize, next: usize) -> (u64,usize,usize,bool)
{
    let extra = copy_charge(copies,span);
    let [action,total,nodes,finish] = generated_delivery::omega_group_commit([
        named as u64, used as u64, size as u64, extra, base as u64, added as u64,
        next as u64,
    ]).1;
    (action,total as usize,nodes as usize,finish == 1)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires kind <= 2,
    ensures r == if kind == 0 {
        if before == after && left == 0 && exports > 0 { 1int } else { 0 }
    } else if before < after { kind + 1 } else { 0 },
))]
pub(crate) fn heading_receipt(kind: u64, before: usize, after: usize, exports: usize, left: usize) -> u64 {
    generated_body::omega_heading_reply([
        kind,before as u64,after as u64,exports as u64,left as u64,
    ]).1[0]
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires exports <= 4096,
    ensures r.0 == if before < after && stored == exports + 1 {
            if next == 0 { 2int } else { 1 }
        } else { 0 },
        r.1 == if r.0 == 2 { after } else { before },
        r.2 == if r.0 == 1 { next } else { 0usize },
))]
pub(crate) fn group_receipt(before: usize, after: usize, exports: usize, stored: usize, next: usize)
    -> (u64, usize, usize)
{
    let [action,cursor,index] = generated_body::omega_group_reply([
        before as u64,after as u64,exports as u64,stored as u64,next as u64,
    ]).1;
    (action,cursor as usize,index as usize)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires phase <= 2, reply <= 2,
    ensures r == if phase == 0 {
        if reply == 0 && tokens == 0 && pos == 0 && left == 0 && rows == 0 { 1int } else { 0 }
    } else if reply == 2 { 4 }
    else if reply != 1 || tokens > 4096 { 0 }
    else if phase == 1 {
        if pos == 0 && left == tokens && rows == 0 { 2 } else { 0 }
    } else if tokens == pos && left == 0 && 0 < rows <= tokens { 3 } else { 0 },
))]
pub(crate) fn source_stage(phase: u64, reply: u64, tokens: usize, pos: usize, left: usize, rows: usize) -> u64 {
    generated_statement::omega_source_stage([
        phase,reply,tokens as u64,pos as u64,left as u64,rows as u64,
    ]).1[0]
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires phase <= 2,
    ensures r[0] == if phase == 0 { if !loaded && !ready {1int} else {0} }
        else if phase == 1 { if loaded && !ready {2int} else {0} }
        else if loaded && ready {3int} else {0},
        r[1] == if 1 <= r[0] <= 2 { phase+1 } else { phase as int },
))]
fn group_stage(phase: u64, loaded: bool, ready: bool) -> [u64;2] {
    generated_statement::omega_group_stage([phase,loaded as u64,ready as u64]).1
}

#[cfg(verus_keep_ghost)]
verus! {
    type GroupRetention<'r> = spec_fn(&'r Compiled,Option<Definition>,Tables) -> bool;
}

impl<'a> Cursor<'a> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires marked_stream(*old(self)), ns.types.checked_types(), words.valid(),
            range.first == ns.first, range.limit == old(host).widths().len(),
            old(host).ready(), range.first <= range.limit <= 4096, ws.len() <= 4096, size <= 4096, base <= 4096,
        ensures r.is_ok() ==> {
            let n = if ws.len() == 0 { 1int } else { ws.len() as int };
            let start = old(host).widths().len();
            &&& suffix_of(*old(self),*final(self))
            &&& final(self).position > old(self).position
            &&& size <= r.unwrap().0 <= 4096 && base <= r.unwrap().1 <= 4096
            &&& final(host).ready()
            &&& final(host).assembled@.take(start as int) == old(host).assembled@
            &&& final(host).funcs.values@.take(start as int) == old(host).funcs.values@
            &&& forall|j:int| 0 <= j < n ==> #[trigger] final(host).paths@[start+j] == ns.module
            &&& final(host).widths().len() == start + n
            &&& final(host).widths().take(start as int) == old(host).widths()
            &&& forall|j:int| 0 <= j < n ==> #[trigger] final(host).widths()[start+j] == group_width(ws@,j)
        },
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
    pub(crate) fn expand_group<D: Diagnostics>(&mut self, host: &mut Exports<'a>,
        ns: &Namespace<'a>, key: &'a str,
        ws: &[u64], range: CallRange, size: usize, base: usize,
        words: &Vocabulary, diag: D) -> Result<(usize,usize),String>
    {
        let types = &ns.types;
        let (mut i, mut total, mut nodes) = (0usize, size, base);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(ext_equal(host.assembled@.take(host.widths().len() as int),host.assembled@));
            assert(ext_equal(host.funcs.values@.take(host.widths().len() as int),host.funcs.values@));
        }
        loop {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                verus_proof_expr!(host.ready() && types.checked_types() && words.valid() && marked_stream(*self)),
                verus_proof_expr!(host.assembled@.take(old(host).widths().len() as int) == old(host).assembled@),
                verus_proof_expr!(host.funcs.values@.take(old(host).widths().len() as int) == old(host).funcs.values@),
                verus_proof_expr!(forall|j:int| 0 <= j < i ==> #[trigger] host.paths@[old(host).widths().len()+j] == ns.module),
                range.first <= range.limit, range.limit <= 4096, ws.len() <= 4096,
                verus_proof_expr!(range.first == ns.first && range.limit == old(host).widths().len()),
                i < ws.len() || (i == 0 && ws.len() == 0),
                size <= total, total <= 4096, base <= nodes, nodes <= 4096,
                verus_proof_expr!(*self == *old(self) && self.position + self.tokens.len() <= 4096),
                verus_proof_expr!(host.widths().len() == old(host).widths().len() + i),
                verus_proof_expr!(host.widths().take(old(host).widths().len() as int) == old(host).widths()),
                verus_proof_expr!(forall|j:int| 0 <= j < i ==>
                    #[trigger] host.widths()[old(host).widths().len()+j] == group_width(ws@,j)),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases(ws.len() - i);
            let (width, copies, next) = instance(ws,i);
            let mut end = *self;
            let binding = match width { Some(w) => Some((key.as_bytes(),w)), None => None };
            let mut phase = 0;
            let mut built: Option<(Compiled,bool,usize)> = None;
            let mut budget: Option<(u64,usize,usize)> = None;
            let exports = host.paths.len();
            #[cfg(verus_keep_ghost)]
            let prior: Ghost<Exports<'a>> = verus_exec_expr!(Ghost(*host));
            #[cfg(verus_keep_ghost)]
            let origin: Ghost<(usize,usize,usize)> = verus_exec_expr!(Ghost((i,total,nodes)));
            #[cfg(verus_keep_ghost)]
            let mut original: Ghost<Option<Compiled>> = verus_exec_expr!(Ghost(None));
            #[cfg(verus_keep_ghost)]
            let mut source: Ghost<Option<Premises>> = verus_exec_expr!(Ghost(None));
            #[cfg(verus_keep_ghost)]
            let mut parsed: Ghost<Option<Definition>> = verus_exec_expr!(Ghost(None));
            #[cfg(verus_keep_ghost)]
            let mut tables: Ghost<Tables> = verus_exec_expr!(Ghost((Seq::empty(),Seq::empty())));
            #[cfg(verus_keep_ghost)]
            let retained: Ghost<GroupRetention<'_>> = verus_exec_expr!(Ghost(|f:&Compiled,d:Option<Definition>,t:Tables|
                d.is_some() && d.unwrap().retained(*f,t)));
            loop {
                #[cfg(verus_keep_ghost)]
                verus_builtin::invariant([
                    phase <= 2, exports <= 4096,
                    verus_proof_expr!(&*host == &prior@ && host.ready() && exports == host.paths.len()),
                    verus_proof_expr!((i,total,nodes) == origin@),
                    verus_proof_expr!(exports == old(host).widths().len()+i),
                    verus_proof_expr!(host.assembled@.take(old(host).widths().len() as int) == old(host).assembled@
                        && host.funcs.values@.take(old(host).widths().len() as int) == old(host).funcs.values@
                        && host.widths().take(old(host).widths().len() as int) == old(host).widths()),
                    verus_proof_expr!(forall|j:int| 0 <= j < i ==> #[trigger] host.paths@[old(host).widths().len()+j] == ns.module),
                    verus_proof_expr!(forall|j:int| 0 <= j < i ==> #[trigger] host.widths()[old(host).widths().len()+j] == group_width(ws@,j)),
                    verus_proof_expr!(i < ws.len() || (i == 0 && ws.len() == 0)),
                    verus_proof_expr!(width == group_width(ws@,i as int) && next == if i+1 < ws.len() {i+1} else {0int}),
                    verus_proof_expr!(marked_stream(*self) && types.checked_types() && words.valid()),
                    verus_proof_expr!(*self == *old(self)),
                    size <= total, total <= 4096, base <= nodes, nodes <= 4096,
                    verus_proof_expr!(phase == 0 ==> built.is_none() && *self == end),
                    verus_proof_expr!(phase >= 1 ==> match &built {
                        Some((item,used,added)) => {
                            &&& suffix_of(*self,end) && end.position > self.position
                            &&& item.name@ == self.tokens[0].raw@
                            &&& *added == item.nodes.len() && nodes + *added <= 4096
                            &&& forall|k:int| 0 <= k < item.params.len() ==> input_type(#[trigger] item.params@[k])
                            &&& match &original@ { Some(f) => f == item, None => false }
                            &&& retained@(item,parsed@,tables@)
                        },
                        None => false,
                    }),
                    verus_proof_expr!(phase < 2 ==> budget.is_none()),
                    verus_proof_expr!(phase == 2 ==> match budget {
                        Some((action,charged,after)) => {
                            &&& action <= 3 && (action == 2 ==> width.is_none())
                            &&& (action == 3 ==> width.is_some())
                            &&& (action >= 2 ==> total <= charged <= 4096)
                            &&& nodes <= after <= 4096
                        },
                        None => false,
                    }),
                ]);
                #[cfg(verus_keep_ghost)]
                verus_builtin::decreases(2-phase);
                let [request,stage] = group_stage(phase,built.is_some(),budget.is_some());
                match request {
                    1 => {
                        let scope = Scope { exports:host, range };
                        #[cfg(verus_keep_ghost)]
                        proof! {
                            assert(scope.range.first == ns.first && scope.range.limit == old(host).widths().len());
                            assert(*scope.exports == *host);
                        }
                        let (item,used,added) = match end.read_function(types,binding,scope,words,(diag,nodes),
                            #[cfg(verus_keep_ghost)] &mut source,
                            #[cfg(verus_keep_ghost)] &mut parsed,
                            #[cfg(verus_keep_ghost)] &mut tables) {
                            Ok(row) => row,
                            Err(e) => return Err(D::body_error(self,&end,e,key,width)),
                        };
                        #[cfg(verus_keep_ghost)]
                        proof! {
                            let (h,at) = choose|h: Opening<'a>, at: Cursor<'a>| {
                                &&& #[trigger] h.header_for(*self,at,binding,types)
                                &&& suffix_of(at,end) && end.position > at.position
                                &&& at.position < source@.unwrap().1 && source@.unwrap().0.len() > 0
                                &&& h.input.symbols == source@.unwrap().2
                                &&& h.supplies(item,source@.unwrap().0)
                            };
                            reveal(Opening::header_for);
                            assert(item.name@ == self.tokens[0].raw@);
                        }
                        #[cfg(verus_keep_ghost)]
                        { original = verus_exec_expr!(Ghost(Some(item))); }
                        built = Some((item,used,added));
                    },
                    2 => {
                        let Some((_,used,added)) = built.as_ref() else {
                            return Err(D::stream_error(StreamError::Receipt));
                        };
                        let [span] = generated_terminal::omega_copy_span([self.position as u64,end.position as u64]).1;
                        let (action,charged,after,_) = group_commit(width.is_some(),*used,total,copies,span as usize,nodes,*added,next);
                        budget = Some((action,charged,after));
                    },
                    3 => {
                        let Some((item,_,_)) = built else { return Err(D::stream_error(StreamError::Receipt)); };
                        let Some((action,charged,after)) = budget else { return Err(D::stream_error(StreamError::Receipt)); };
                        host.export::<D>(item,ns.module,key,width,action)?;
                        let (event,cursor,index) = group_receipt(
                            self.position,end.position,exports,host.paths.len(),next,
                        );
                        #[cfg(verus_keep_ghost)]
                        proof! {
                            let j = (old(host).widths().len()+i) as int;
                            assert(host.assembled@[j].0 == original@.unwrap());
                            assert(host.funcs.keys@[j]@ == host.funcs.values@[j].spelling());
                            assert(parsed@.unwrap().retained(host.funcs.values@[j],tables@));
                            assert(named_export(self.tokens[0].raw.spec_bytes(),width,host.funcs.keys@[j]@));
                            assert(ext_equal(host.assembled@.take(old(host).widths().len() as int),old(host).assembled@));
                            assert(ext_equal(host.funcs.values@.take(old(host).widths().len() as int),old(host).funcs.values@));
                            assert(ext_equal(host.widths().take(old(host).widths().len() as int),old(host).widths()));
                            assert(host.widths()[old(host).widths().len()+i] == group_width(ws@,i as int));
                        }
                        if event == 2 {
                            self.take(cursor - self.position,Slot::Span).unwrap();
                            return Ok((charged,after));
                        }
                        if event != 1 { unreachable!(); }
                        i = index;
                        total = charged;
                        nodes = after;
                        break;
                    },
                    _ => return Err(D::stream_error(StreamError::Receipt)),
                }
                if stage <= phase { return Err(D::stream_error(StreamError::Receipt)); }
                phase = stage;
            }
        }
    }
}

#[derive(Debug)]
pub(crate) enum StreamError<'a> {
    Grammar(DeclError<'a>),
    Signature(SignatureError<'a>, &'a str),
    Duplicate,
    Body(String),
    Receipt,
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn marked_stream(c: Cursor<'_>) -> bool {
        marked_types(c) && well_marked(c)
    }

    proof fn stream_suffix(a: Cursor<'_>, b: Cursor<'_>)
        requires marked_stream(a), suffix_of(a,b),
        ensures marked_stream(b),
    {
        type_suffix(a,a,b);
        suffix_step(a,a,b);
    }

    proof fn scanner_marks(ts: Seq<Token<'_>>, src: Seq<u8>, pos: int, words: &Vocabulary, i: int)
        requires in_order(ts,src,pos,words), 0 <= i < ts.len(),
        ensures ts[i].operand <= 20, ts[i].body <= 33, ts[i].raw.spec_bytes().len() > 0,
        decreases ts.len(),
    {
        let (a,b) = choose|a:int,b:int| b <= pos && #[trigger] token_at(ts.last(),src,a,b,words)
            && in_order(ts.drop_last(),src,a,words);
        if i+1 < ts.len() {
            scanner_marks(ts.drop_last(),src,a,words,i);
            assert(ts.drop_last()[i] == ts[i]);
        }
    }
}

impl<'a> Cursor<'a> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires words.valid(), marked_stream(*old(self)), old(self).position == 0, old(host).widths().len() == 0, old(host).ready(),
        ensures r.is_ok() ==> final(self).tokens.len() == 0
            && final(self).position == old(self).tokens.len()
            && final(host).ready() && 0 < final(host).widths().len() <= final(self).position,
    ))]
    pub(crate) fn declarations<D: Diagnostics>(&mut self, host: &mut Exports<'a>, words: &Vocabulary, diag: D)
        -> Result<(),StreamError<'a>>
    {
        let mut scope = Namespace { module: &[], first: 0, types: symbols() };
        // Follow the source declarations across function groups, including
        // module changes with no intervening exports.
        #[cfg(verus_keep_ghost)]
        let mut block: Ghost<(Seq<Token<'a>>,int)> = verus_exec_expr!(Ghost((Seq::empty(),0int)));
        #[cfg(verus_keep_ghost)]
        let mut visible: Ghost<Seq<(Seq<u8>,Type)>> = verus_exec_expr!(Ghost(Seq::empty()));
        let mut nodes = 0usize;
        let mut size = self.tokens.len();
        loop {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                verus_proof_expr!(marked_stream(*self) && scope.types.checked_types()),
                verus_proof_expr!(ext_equal(block@.0,scope.module@) && block@.1 == scope.first),
                verus_proof_expr!(scope.types.keys.len() == visible@.len()),
                verus_proof_expr!(forall|i:int| 0 <= i < visible@.len() ==>
                    #[trigger] visible@[i] == (scope.types.keys@[i]@,scope.types.values@[i])),
                verus_proof_expr!(self.position + self.tokens.len() == old(self).tokens.len()),
                verus_proof_expr!(host.ready() && words.valid() && scope.first <= host.widths().len() <= self.position),
                size <= 4096, nodes <= 4096,
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases(self.tokens.len());
            let before = *self;
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|i:int| 0 <= i < self.tokens.len() implies
                    #[trigger] self.tokens[i].operand <= 20 && self.tokens[i].raw.spec_bytes().len() > 0 by {
                    assert(self.tokens[i].body <= 33);
                }
            }
            #[cfg(verus_keep_ghost)]
            let prior: Ghost<Namespace<'a>> = verus_exec_expr!(Ghost(scope.snapshot()));
            let head = self.heading(&mut scope, host.paths.len())?;
            let kind = match &head { Heading::End => 0, Heading::Updated => 1, Heading::Group(..) => 2 };
            let route = heading_receipt(kind,before.position,self.position,host.paths.len(),self.tokens.len());
            #[cfg(verus_keep_ghost)]
            proof! { stream_suffix(before,*self); }
            #[cfg(verus_keep_ghost)]
            let rest = *self;
            match (route,head) {
                (1,Heading::End) => return Ok(()),
                (2,Heading::Updated) => {
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        let ts = before.tokens@;
                        if ts[0].raw.spec_bytes() == seq![b'm',b'o',b'd',b'u',b'l',b'e'] {
                            block@ = (ts.subrange(1,self.position-before.position-1),host.widths().len() as int);
                            visible@ = Seq::empty();
                        } else {
                            let ty = scope.types.values@[visible@.len() as int];
                            assert(pending_alias(before,&prior@.types,ty,(self.position-before.position-1) as usize));
                            visible@ = visible@.push((ts[1].raw.spec_bytes(),ty));
                        }
                    }
                }
                (3,Heading::Group(key,widths,range)) => {
                    let totals = self.expand_group(host,&scope,key,&widths,range,size,nodes,words,diag)
                        .map_err(|e| StreamError::Body(e))?;
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        stream_suffix(rest,*self);
                        let limit = range.limit;
                        assert(range.first == block@.1);
                        assert forall|j:int| limit <= j < host.widths().len() implies
                            #[trigger] host.paths@[j]@ == block@.0 by {
                            assert(host.paths@[limit+(j-limit)] == scope.module);
                        }
                    }
                    size = totals.0;
                    nodes = totals.1;
                }
                _ => unreachable!(),
            }
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    type SourceTokens<'a> = spec_fn(Seq<Token<'a>>) -> bool;
}

// Keep the scanner, declaration stream and final ordered table in a single
// checked path. The host receives only diagnostics on rejected declarations.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires words.valid(),
    ensures r.is_ok() ==> 0 < r.unwrap().len() <= 4096 && r.unwrap()@ == final(ordered)@,
))]
#[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
pub(crate) fn compile_source<D: Diagnostics>(src: &str, words: &Vocabulary, diag: D,
    #[cfg(verus_keep_ghost)] ordered: &mut Ghost<Seq<Compiled>>)
    -> Result<Vec<Compiled>,String>
{
    #[cfg(verus_keep_ghost)]
    let valid: Ghost<SourceTokens> = verus_exec_expr!(Ghost(|ts:Seq<Token<'_>>|
        in_order(ts,src.spec_bytes(),src.spec_bytes().len() as int,words)));
    let mut action = source_stage(0,0,0,0,0,0);
    let mut scanned: Option<Vec<Token<'_>>> = None;
    let mut compiled: Option<Vec<Compiled>> = None;
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            action <= 3,
            verus_proof_expr!(words.valid()),
            verus_proof_expr!(action == 1 ==> scanned.is_none() && compiled.is_none()),
            verus_proof_expr!(action == 2 ==> compiled.is_none() && match &scanned {
                Some(ts) => ts.len() <= 4096 && valid@(ts@),
                None => false,
            }),
            verus_proof_expr!(action == 3 ==> scanned.is_none() && match &compiled {
                Some(fs) => 0 < fs.len() <= 4096,
                None => false,
            }),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases(3-action);
        match action {
            1 => {
                if scanned.is_some() || compiled.is_some() {
                    return Err(D::stream_error(StreamError::Receipt));
                }
                match lex(src,words) {
                    Ok(tokens) => {
                        action = source_stage(1,1,tokens.len(),0,tokens.len(),0);
                        scanned = Some(tokens);
                    },
                    Err(e) => {
                        return Err(if source_stage(1,2,0,0,0,0) == 4 {
                            D::scan_error(e)
                        } else { D::stream_error(StreamError::Receipt) });
                    },
                }
            },
            2 => {
                let Some(tokens) = scanned.take() else {
                    return Err(D::stream_error(StreamError::Receipt));
                };
                if compiled.is_some() { return Err(D::stream_error(StreamError::Receipt)); }
                let mut at = Cursor { tokens:&tokens, position:0 };
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(valid@(tokens@));
                    assert forall|i:int| 0 <= i < at.tokens.len() implies
                        #[trigger] at.tokens[i].operand <= 20 by {
                        scanner_marks(tokens@,src.spec_bytes(),src.spec_bytes().len() as int,words,i);
                    }
                    assert forall|i:int| 0 <= i < at.tokens.len() implies
                        #[trigger] at.tokens[i].body <= 33 && at.tokens[i].raw.spec_bytes().len() > 0 by {
                        scanner_marks(tokens@,src.spec_bytes(),src.spec_bytes().len() as int,words,i);
                    }
                }
                let mut host = exports();
                let declared = at.declarations(&mut host,words,diag);
                let reply = if declared.is_ok() { 1 } else { 2 };
                action = source_stage(2,reply,tokens.len(),at.position,at.tokens.len(),host.paths.len());
                match declared {
                    Ok(()) => compiled = Some(host.finish()),
                    Err(e) => return Err(if action == 4 { D::stream_error(e) }
                        else { D::stream_error(StreamError::Receipt) }),
                }
            },
            3 => {
                let Some(functions) = compiled else {
                    return Err(D::stream_error(StreamError::Receipt));
                };
                if scanned.is_some() { return Err(D::stream_error(StreamError::Receipt)); }
                #[cfg(verus_keep_ghost)]
                { *ordered = verus_exec_expr!(Ghost(functions@)); }
                return Ok(functions);
            },
            _ => return Err(D::stream_error(StreamError::Receipt)),
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires 1 <= frame <= 2 && pc <= 10,
    ensures
        r[0] == if pc >= (if frame == 2 { 10usize } else { 6usize }) { 0u64 }
            else if pc == 0 { 3 } else if pc <= 3 { 1 } else if pc == 4 { 4 }
            else if pc == 5 { frame } else if pc == 6 { 5 } else if pc == 8 { 6 } else { 2 },
        r[1] == if pc >= (if frame == 2 { 10usize } else { 6usize }) { 0u64 }
            else if pc == 1 { 31 } else if pc == 2 { 25 } else if pc == 3 { 32 }
            else if pc == 5 { if frame == 2 { 8 } else { 28 } }
            else if pc == 7 { 18 } else if pc == 9 { 19 } else { 0 },
))]
pub(crate) fn range_header_step(frame: u64, pc: usize) -> [u64; 2] {
    generated_statement::omega_range_step([frame, pc as u64]).1
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires 1 <= action <= 6, pc < 10,
    ensures r[0] == if !ok { 7int } else if action == 3 && known { 8 }
            else if action == 5 && (known || same) { 9 }
            else if action == 4 && (value == 0 || value > 64) { 10 }
            else { action as int },
        r[1] == if r[0] <= 6 { pc+1 } else { pc as int },
        r[2] == if r[0] == 4 { value } else { 0u64 },
))]
pub(crate) fn range_header_reply(action: u64, pc: usize, ok: bool, known: bool, same: bool, value: u64)
    -> [u64; 3]
{
    generated_statement::omega_range_reply([action,pc as u64,ok as u64,known as u64,same as u64,value]).1
}

enum RangeField<'a> {
    Mark,
    Name(&'a str, bool, bool),
    Extent(u64),
    Type(Type, bool),
}

#[derive(Debug)]
pub(crate) enum HeaderError<'a> {
    Signature(SignatureError<'a>),
    Body(u64),
    Index(&'a str),
    State,
    Extent,
}

impl<'a> Cursor<'a> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires marked_types(*old(self)),
        ensures r.is_ok() ==> {
            let ts = old(self).tokens@;
            &&& ts.len() > 0 && well_named(ts[0],binding) && ts[0].raw == r.unwrap()
            &&& final(self).position == old(self).position + 1
            &&& suffix_of(*old(self),*final(self)) && marked_types(*final(self))
        },
    ))]
    fn binder(&mut self, binding: Option<(&[u8],u64)>) -> Result<&'a str,SignatureError<'a>> {
        let (status, raw) = binding_at(self.tokens,0,binding);
        if status == 3 { return Err(SignatureError::Type(TypeError::Eof)); }
        self.take(1, Slot::Span).unwrap();
        #[cfg(verus_keep_ghost)]
        proof! { type_suffix(*old(self),*old(self),*self); }
        match status {
            1 => Ok(raw),
            2 => Err(SignatureError::Shadow(raw)),
            _ => Err(SignatureError::Identifier(raw)),
        }
    }

    // Quantifiers stop after the arrow. Folds share the same prefix and
    // stop at the seed, after resolving the accumulator type.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires marked_types(*old(self)), names.valid(),
            frame == 1 || frame == 2,
            (frame == 2) == types.is_some(), types.is_some() ==> types.unwrap().checked_types(),
        ensures r.is_ok() ==> {
            let (name,n,fold) = r.unwrap();
            let ts = old(self).tokens@;
            let last = final(self).position - old(self).position - 1;
            &&& suffix_of(*old(self),*final(self)) && marked_types(*final(self))
            &&& 5 <= last < ts.len()
            &&& well_named(ts[0],binding) && ts[0].raw == name && !names.contains(name.spec_bytes())
            &&& ts[1].body == 31 && ts[2].body == 25 && ts[3].body == 32
            &&& argument_value(ts[4].raw.spec_bytes(),binding) == Some(n as u64) && 1 <= n <= 64
            &&& frame == 1 ==> last == 5 && ts[5].body == 28 && fold.is_none()
            &&& frame == 2 ==> {
                let (state,ty,seen) = fold.unwrap();
                &&& fold.is_some() && (used ==> seen) && 9 <= last
                &&& ts[5].operand == 8 && ts[7].operand == 18 && ts[last].operand == 19
                &&& well_named(ts[6],binding) && ts[6].raw == state
                &&& !names.contains(state.spec_bytes()) && name.spec_bytes() != state.spec_bytes()
                &&& input_type(ty)
                &&& type_read(ts.skip(8),binding,used,last-8,Ok((TypeUse::Builtin(ty),seen)))
                    || (types.unwrap().defines(ts[8].raw.spec_bytes(),ty)
                        && type_read(ts.skip(8),binding,used,last-8,Ok((TypeUse::Alias(ts[8].raw),seen))))
            }
        },
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn read_range(&mut self, names: &Symbols<Value>, binding: Option<(&[u8],u64)>,
        frame: u64, types: Option<&Symbols<Type>>, used: bool)
        -> Result<(&'a str,usize,Option<(&'a str,Type,bool)>),HeaderError<'a>>
    {
        use HeaderError::*;
        let (mut index,mut state) = ("","");
        let (mut n,mut fold) = (0usize,None);
        let mut pc = 0usize;
        #[cfg(verus_keep_ghost)]
        let base = *self;
        loop {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                verus_proof_expr!(base == *old(self)),
                verus_proof_expr!(marked_types(base) && names.valid() && (frame == 1 || frame == 2)),
                verus_proof_expr!((frame == 2) == types.is_some() && (types.is_some() ==> types.unwrap().checked_types())),
                verus_proof_expr!(pc <= (if frame == 2 { 10usize } else { 6usize })
                    && suffix_of(base,*self) && marked_types(*self)),
                verus_proof_expr!(pc <= 8 ==> self.position == base.position + pc),
                verus_proof_expr!(pc >= 1 ==> well_named(base.tokens[0],binding)
                    && index == base.tokens[0].raw && !names.contains(index.spec_bytes())),
                verus_proof_expr!(pc >= 2 ==> base.tokens[1].body == 31),
                verus_proof_expr!(pc >= 3 ==> base.tokens[2].body == 25),
                verus_proof_expr!(pc >= 4 ==> base.tokens[3].body == 32),
                verus_proof_expr!(pc >= 5 ==> 1 <= n <= 64
                    && argument_value(base.tokens[4].raw.spec_bytes(),binding) == Some(n as u64)),
                verus_proof_expr!(pc >= 6 ==> if frame == 1 { base.tokens[5].body == 28 }
                    else { base.tokens[5].operand == 8 }),
                verus_proof_expr!(pc >= 7 ==> well_named(base.tokens[6],binding) && state == base.tokens[6].raw
                    && !names.contains(state.spec_bytes()) && index.spec_bytes() != state.spec_bytes()),
                verus_proof_expr!(pc >= 8 ==> base.tokens[7].operand == 18),
                verus_proof_expr!((pc >= 9) == fold.is_some()),
                verus_proof_expr!(pc >= 9 ==> {
                    let len = self.position - base.position - pc + 9;
                    let (s,ty,seen) = fold.unwrap();
                    &&& len > 8 && s == state && input_type(ty) && (used ==> seen)
                    &&& type_read(base.tokens@.skip(8),binding,used,len-8,Ok((TypeUse::Builtin(ty),seen)))
                        || (types.unwrap().defines(base.tokens[8].raw.spec_bytes(),ty)
                            && type_read(base.tokens@.skip(8),binding,used,len-8,Ok((TypeUse::Alias(base.tokens[8].raw),seen))))
                }),
                verus_proof_expr!(pc == 10 ==> base.tokens[self.position-base.position-1].operand == 19),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases((10 - pc,));
            #[cfg(verus_keep_ghost)]
            let at = *self;
            let [action, mark] = range_header_step(frame, pc);
            if action == 0 { return Ok((index,n,fold)); }
            let field = match action {
                1 => match self.take(1,Slot::Body(mark)) {
                    Ok(_) => Ok(RangeField::Mark),
                    Err(_) => Err(Body(mark)),
                },
                2 => match self.fold_mark(mark) {
                    Ok(()) => Ok(RangeField::Mark),
                    Err(e) => Err(e),
                },
                3 | 5 => match self.binder(binding) {
                    Ok(raw) => Ok(RangeField::Name(raw,names.get(raw).is_some(),
                        action == 5 && same_name(raw.as_bytes(),Some(index.as_bytes())))),
                    Err(e) => Err(Signature(e)),
                },
                4 => match self.take(1,Slot::Span) {
                    Ok(ts) => match number_argument(ts[0].raw.as_bytes(),binding) {
                        Some(value) => Ok(RangeField::Extent(value)),
                        None => Err(Signature(SignatureError::Type(TypeError::Literal))),
                    },
                    Err(_) => Err(Signature(SignatureError::Type(TypeError::Eof))),
                },
                6 => match self.resolved_type(types.unwrap(),binding,used) {
                    Ok((ty,seen)) => Ok(RangeField::Type(ty,seen)),
                    Err(e) => Err(Signature(e)),
                },
                _ => unreachable!(),
            };
            let (known,same,value) = match &field {
                Ok(RangeField::Name(_,a,b)) => (*a,*b,0),
                Ok(RangeField::Extent(v)) => (false,false,*v),
                _ => (false,false,0),
            };
            let [event, next, extent] = range_header_reply(action, pc, field.is_ok(), known, same, value);
            match (event,field) {
                (1 | 2,Ok(RangeField::Mark)) => (),
                (3,Ok(RangeField::Name(raw,_,_))) => index = raw,
                (4,Ok(RangeField::Extent(_))) => n = extent as usize,
                (5,Ok(RangeField::Name(raw,_,_))) => state = raw,
                (6,Ok(RangeField::Type(ty,seen))) => fold = Some((state,ty,seen)),
                (7,Err(e)) => return Err(e),
                (8,Ok(RangeField::Name(raw,_,_))) => return Err(Index(raw)),
                (9,_) => return Err(State),
                (10,_) => return Err(Extent),
                _ => unreachable!(),
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                type_suffix(base,at,*self);
                assert(at.tokens[0] == base.tokens[at.position-base.position]);
            }
            pc = next as usize;
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires marked_types(*old(self)), 1 <= mark <= 20,
        ensures r.is_ok() ==> suffix_of(*old(self),*final(self))
            && final(self).position == old(self).position + 1 && marked_types(*final(self))
            && old(self).tokens.len() > 0 && old(self).tokens[0].operand == mark,
    ))]
    fn fold_mark(&mut self, mark: u64) -> Result<(),HeaderError<'a>> {
        if self.take(1,Slot::Operand(mark)).is_err() {
            let got = source_spelling(self.tokens,0);
            return Err(HeaderError::Signature(SignatureError::Mark(mark,got)));
        }
        #[cfg(verus_keep_ghost)]
        proof! { type_suffix(*old(self),*old(self),*self); }
        Ok(())
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires marked_types(*old(self)), src.names.valid(), src.env.types.checked_types(),
        ensures r.is_ok() ==> {
            let (index,n,state,ty,seen) = r.unwrap();
            let ts = old(self).tokens@;
            let last = final(self).position - old(self).position - 1;
            &&& used ==> seen
            &&& suffix_of(*old(self),*final(self)) && marked_types(*final(self))
            &&& 9 <= last < ts.len()
            &&& ts[5].operand == 8 && ts[7].operand == 18 && ts[last].operand == 19
            &&& well_named(ts[0],src.env.binding) && ts[0].raw == index
            &&& well_named(ts[6],src.env.binding) && ts[6].raw == state
            &&& !src.names.contains(index.spec_bytes()) && !src.names.contains(state.spec_bytes())
            &&& state.spec_bytes() != index.spec_bytes()
            &&& ts[1].body == 31 && ts[2].body == 25 && ts[3].body == 32
            &&& argument_value(ts[4].raw.spec_bytes(),src.env.binding) == Some(n as u64) && 1 <= n <= 64
            &&& input_type(ty)
            &&& type_read(ts.skip(8),src.env.binding,used,last-8,Ok((TypeUse::Builtin(ty),seen)))
                || (src.env.types.defines(ts[8].raw.spec_bytes(),ty)
                    && type_read(ts.skip(8),src.env.binding,used,last-8,Ok((TypeUse::Alias(ts[8].raw),seen))))
        },
    ))]
    fn fold_header(&mut self, src: &OperandScope<'_,'_>, used: bool)
        -> Result<(&'a str,usize,&'a str,Type,bool),HeaderError<'a>>
    {
        let (index,n,fold) = self.read_range(src.names,src.env.binding,2,Some(src.env.types),used)?;
        let (state,ty,seen) = fold.unwrap();
        Ok((index,n,state,ty,seen))
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires mode <= 4, look <= 33, prefix <= 64,
    ensures
        r[0] == (if mode == 4 { 27int } else if look == 30 { 30 } else { 0 }),
        r[1] == (if r[0] == 0 { 0int } else { prefix as int }),
        r[2] == (if r[0] == 0 { prefix as int } else { 0int }),
        r[3] == (if r[0] == 0 { 0int } else { 1 }),
))]
fn condition(mode: u64, look: u64, prefix: u64) -> [u64; 4] {
    generated_body::omega_condition([mode, look, prefix]).1
}

#[cfg(verus_keep_ghost)]
verus! {
    // Compare at the shallowest depth seen since leaving the initial
    // run. Re-entering that depth from outside cannot reopen a group.
    pub open spec fn groups(ts: Seq<Token<'_>>, i: int, leading: bool, live: int, depth: int)
        -> Option<int>
        decreases ts.len() - i,
    {
        if i >= ts.len() { Some(0) }
        else {
            let mark = ts[i].body;
            let c = ts[i].raw.spec_bytes()[0];
            if leading && mark == 5 {
                if depth >= 64 { None }
                else { groups(ts, i + 1, true, live + 1, depth + 1) }
            } else if depth == 0 { Some(0) }
            else if depth <= live && (15 <= mark <= 18 || mark == 28) { Some(depth) }
            else {
                let nested = if c == 40 || c == 91 { depth + 1 }
                    else if c == 41 || c == 93 { depth - 1 } else { depth };
                if nested > 64 { None } else {
                    groups(ts, i + 1, false, if depth < live { depth } else { live }, nested)
                }
            }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires ts.len() <= 4096, forall|k: int| 0 <= k < ts.len() ==>
        #[trigger] ts[k].body <= 33 && ts[k].raw.spec_bytes().len() > 0,
    ensures
        r.is_none() == groups(ts@, 0, true, 0, 0).is_none(),
        r.is_some() ==> r.unwrap() == groups(ts@, 0, true, 0, 0).unwrap()
            && r.unwrap() <= 64 && r.unwrap() <= ts.len()
            && (forall|k: int| 0 <= k < r.unwrap() ==> #[trigger] ts[k].body == 5),
))]
pub(crate) fn condition_groups(ts: &[Token<'_>]) -> Option<u64> {
    let (mut live, mut depth) = (0u64, 0u64);
    let mut leading = true;
    let mut i = 0;
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            i <= ts.len(), ts.len() <= 4096, live <= 64, depth <= 64, live <= i as u64,
            !leading || (live == depth && live == i as u64),
            verus_proof_expr!(forall|k: int| 0 <= k < ts.len() ==>
                #[trigger] ts[k].body <= 33 && ts[k].raw.spec_bytes().len() > 0),
            verus_proof_expr!(forall|k: int| 0 <= k < live ==> #[trigger] ts[k].body == 5),
            verus_proof_expr!(groups(ts@, 0, true, 0, 0)
                == groups(ts@, i as int, leading, live as int, depth as int)),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases(ts.len() - i);
        let (look, byte) = match source_item(ts,i,false) {
            Some(t) => (t.body, t.raw.as_bytes()[0] as u64),
            None => (0, 0),
        };
        let (_, [nested]) = generated_scanner::omega_nesting([depth, byte]);
        let (_, [event, grow, left, next, after]) = generated_statement::omega_group_scan([
            leading as u64, live, depth, look, nested, i as u64, ts.len() as u64,
        ]);
        if event == 1 { return Some(left); }
        if event == 2 { return None; }
        depth = next;
        leading = grow == 1;
        live = left;
        i = after as usize;
    }
}

#[derive(Debug, PartialEq, Eq)]
enum Clause {
    Coverage,
    Close { count: u64, mark: u64, resume: Option<u64> },
    More(usize),
    Read { index: Option<usize>, next: usize, strict: Option<usize>, start: u64 },
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires mode <= 4, n <= 64, done <= 64, depth <= 64, look <= 33, outer <= 64, initial <= 64,
    ensures
        (r == Clause::More(1)) == (done > 0 && mode != 4 && look == 29),
        match r {
            Clause::Close { count, mark, resume: Some(d) } =>
                mark == 9 && count == 1 && done > 0 && d + 1 == depth && (mode == 4 || look != 29),
            Clause::More(span) => span == 1,
            _ => (done == 0 || depth == 0) && (done == 0 || mode == 4 || look != 29)
        },
        match r {
            Clause::Read { index, next, strict, start } => start == initial && next == done + 1 && next <= 64
                && strict == (if mode == 4 { Some(done) } else { None })
                && (strict.is_some() ==> n == guards && done < guards)
                && if n == 0 { strict.is_none() && done == 0 && index.is_none() }
                    else { done < n && index == Some(done) },
            Clause::Close { count, mark, resume: None } => mark == 9 && count == outer
                && done >= n && (if mode == 4 { n == guards } else { done > 0 }),
            Clause::Coverage => mode == 4 && n != guards,
            _ => true
        },
))]
fn next_clause(mode: u64, n: usize, done: usize, guards: usize, depth: u64, look: u64, outer: u64, initial: u64) -> Clause {
    let (_, [action, strict, next, count, mark, inner]) = generated_body::omega_advance([
        mode, n as u64, done as u64, guards as u64, depth, look, outer, initial,
    ]);
    match action {
        0 => Clause::Close { count, mark, resume: None },
        3 => Clause::Coverage,
        4 => Clause::Close { count, mark, resume: Some(inner) },
        5 => Clause::More(count as usize),
        _ => Clause::Read {
            index: if action == 1 { None } else { Some(done) },
            next: next as usize, start: inner,
            strict: if strict == 1 { Some(done) } else { None },
        },
    }
}

#[derive(Debug)]
pub(crate) enum ClauseError<'a> {
    Header(HeaderError<'a>),
    Eof,
    Unsupported,
    Shape(u64),
    Relation(RelationError),
    Coverage,
    Mismatch,
    Close,
    Depth,
    Expression(ReadError<'a,'a>),
}

#[cfg(verus_keep_ghost)]
verus! {
    type ClauseHeads = Seq<(Option<usize>, usize, Seq<(Atom, Atom)>, Seq<u8>)>;

    pub open spec fn well_marked(c: Cursor<'_>) -> bool {
        &&& c.position + c.tokens.len() <= 4096
        &&& forall|i:int| 0 <= i < c.tokens.len() ==>
            #[trigger] c.tokens[i].body <= 33 && c.tokens[i].raw.spec_bytes().len() > 0
    }

    pub open spec fn suffix_of(a: Cursor<'_>, b: Cursor<'_>) -> bool {
        &&& a.position <= b.position
        &&& b.position + b.tokens.len() == a.position + a.tokens.len()
        &&& ext_equal(b.tokens@, a.tokens@.skip(b.position - a.position))
    }

    pub open spec fn order_ok(h: Seq<(Option<usize>, usize, Seq<(Atom, Atom)>, Seq<u8>)>,
        start: usize, name: Seq<u8>, n: usize, strict: bool, guard: Seq<(Atom, Atom)>) -> bool {
        forall|i:int| 0 <= i < h.len() ==> {
            &&& #[trigger] h[i].0 == (if n == 0 { None } else { Some(i as usize) })
            &&& h[i].1 == start && h[i].3 == name
            &&& strict ==> i < guard.len() && h[i].2.len() == 1 && h[i].2[0] == guard[i]
        }
    }

    proof fn deferred_slice(start: Cursor<'_>, at: Cursor<'_>, post: Cursor<'_>)
        requires
            suffix_of(start,at), well_marked(at), marked_types(at), post.position == at.position,
            post.tokens.len() < at.tokens.len(),
            post.tokens@ == at.tokens@.take(post.tokens.len() as int),
        ensures
            well_marked(post), marked_types(post),
            ({
                let offset = post.position - start.position;
                let end = offset + post.tokens.len();
                &&& 0 <= offset <= end < start.tokens.len()
                &&& ext_equal(post.tokens@,start.tokens@.subrange(offset,end))
                &&& at.tokens[post.tokens.len() as int] == start.tokens[end]
            }),
    {
        assert forall|i:int| 0 <= i < post.tokens.len() implies
            #[trigger] post.tokens[i].operand <= 20 && post.tokens[i].body <= 33 && post.tokens[i].raw.spec_bytes().len() > 0 by {
            assert(0 <= i < at.tokens.len());
            assert(at.tokens[i].body <= 33 && at.tokens[i].raw.spec_bytes().len() > 0);
            assert(post.tokens[i] == at.tokens[i]);
            assert(at.tokens[i].operand <= 20);
        }
        let offset = post.position - start.position;
        assert(ext_equal(post.tokens@,start.tokens@.subrange(offset,offset + post.tokens.len())));
    }

    proof fn suffix_step(a: Cursor<'_>, b: Cursor<'_>, c: Cursor<'_>)
        requires suffix_of(a,b), suffix_of(b,c), well_marked(a),
        ensures suffix_of(a,c), well_marked(c),
    {
        assert(ext_equal(c.tokens@, a.tokens@.skip(c.position - a.position)));
        assert forall|i:int| 0 <= i < c.tokens.len() implies
            #[trigger] c.tokens[i].body <= 33 && c.tokens[i].raw.spec_bytes().len() > 0 by {
            assert(c.tokens[i] == a.tokens[i + c.position - a.position]);
        }
    }
}

// Both destinations share the exact table used by every comparison.
struct ClauseRows {
    #[cfg(verus_keep_ghost)]
    names: Ghost<Symbols<Value>>,
    equal: Conditions,
    ordered: Conditions,
    // First comparison of each lane, before clearing strict comparisons.
    #[cfg(verus_keep_ghost)]
    heads: Ghost<ClauseHeads>,
    // Ordered pairs at the last verified comparison, before handing them off.
    #[cfg(verus_keep_ghost)]
    checked: Ghost<Seq<(Atom, Atom)>>,
}

#[cfg(verus_keep_ghost)]
verus! {
    impl ClauseRows {
        pub(crate) closed spec fn equations(&self) -> Conditions { self.equal }
        pub(crate) closed spec fn bounds(&self) -> Conditions { self.ordered }
        pub(crate) closed spec fn starts(&self) -> ClauseHeads { self.heads@ }
        pub(crate) closed spec fn predicate(&self) -> bool {
            self.ordered@ == self.checked@ && self.ordered.len() > 0 && self.equal.len() == 0
        }
    }
}

pub(crate) trait ClauseHost: EvalHost + RelationHost {
    fn node_count(&self) -> usize;

    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires old(self).coherent(),
        ensures final(self).coherent(), final(self).pinned() == old(self).pinned(),
            final(self).bindings().len() == 0, final(self).equations().len() == 0,
            final(self).failure().is_none(),
    ))]
    fn begin_relation(&mut self, end: usize) -> usize;
}

#[cfg(verus_keep_ghost)]
verus! {
    // Zero means to read the right operand. A postcondition checks the
    // operator after that operand, unless the operator itself is missing.
    pub open spec fn comparison_error(mode: u64, mark: u64, empty: bool) -> u64 {
        if mode == 0 && mark != 15 && mark != 16 { 16 }
        else if mode == 1 && mark != 17 { 17 }
        else if mode == 4 && mark != 18 { 18 }
        else if 2 <= mode <= 3 && empty { 34 }
        else { 0 }
    }

    pub open spec fn relation_code(mode: u64, mark: u64) -> u64 {
        if mode == 0 { if mark == 15 { 2 } else { 1 } }
        else if mode == 1 { 3 }
        else if mode == 4 { 2 }
        else if mark == 17 { 3 }
        else if mode == 3 && mark == 16 { 1 }
        else if mode == 3 && mark == 15 { 2 }
        else { 0 }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires mode <= 4, look <= 33, empty ==> look == 0,
    ensures r[0] == comparison_error(mode,look,empty), r[0] == 0 ==> !empty,
        r[1] == if r[0] == 0 { 1int } else { 0 },
        r[2] == relation_code(mode,look), r[2] <= 3, r[3] == 64,
))]
fn comparison_route(mode: u64, look: u64, empty: bool) -> [u64;4] {
    generated_terminal::omega_comparison([mode,look,empty as u64]).1
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires stage <= 3, relation <= 3,
    ensures r == match stage {
        0 => (1u64,0usize,1u64),
        1 => (2u64,0usize,2u64),
        2 => (1u64,1usize,3u64),
        _ => (if relation == 0 { 0u64 } else { 3u64 },0usize,3u64),
    },
))]
fn comparison_read(stage: u64, relation: u64) -> (u64,usize,u64) {
    let [action,slot,next] = generated_terminal::omega_comparison_read([stage,relation]).1;
    (action,slot as usize,next)
}

impl<'a> Cursor<'a> {
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(host).coherent(), well_marked(*old(self)), marked_types(*old(self)), scope.ready(),
        ensures final(host).coherent(), final(host).pinned() == old(host).pinned(),
            match r {
                Err(ClauseError::Expression(_)) => true,
                _ => {
                    let i = final(trace)@.0 - old(self).position;
                    let empty = i == old(self).tokens.len();
                    let mark = if empty { 0u64 } else { old(self).tokens[i].body };
                    let e = comparison_error(scope.env.mode,mark,empty);
                    let code = relation_code(scope.env.mode,mark);
                    &&& suffix_of(*old(self),*final(self)) && 0 < i <= old(self).tokens.len()
                    &&& match r {
                        Err(ClauseError::Eof) => e == 34 && final(self).position == final(trace)@.0,
                        Err(ClauseError::Header(HeaderError::Body(want))) =>
                            0 < e < 34 && want == e && final(self).position == final(trace)@.0,
                        Err(ClauseError::Unsupported) => !empty && e == 0 && code == 0
                            && final(self).position > final(trace)@.0 + 1,
                        Ok((a,b,op,bits)) => !empty && e == 0 && code == op && 1 <= op <= 3 && bits == 64
                            && final(self).position > final(trace)@.0 + 1
                            && final(trace)@.1 == Some((a.reg,a.bits,a.lanes@))
                            && final(trace)@.2 == Some((b.reg,b.bits,b.lanes@)),
                        _ => false,
                    }
                },
            },
    ))]
    fn read_terms<'s,H: ClauseHost>(&mut self, host: &mut H, width: &mut bool,
        scope: OperandScope<'_,'s>,
        #[cfg(verus_keep_ghost)] trace: &mut Ghost<(usize,Option<Payload>,Option<Payload>)>)
        -> Result<(Value,Value,u64,u16),ClauseError<'s>> where 'a: 's
    {
        let mut terms: [Option<Value>;2] = [None,None];
        let mut stage = 0u64;
        let mut relation = 0u64;
        let mut bits = 0u16;
        #[cfg(verus_keep_ghost)]
        let mut operator: Ghost<Cursor<'a>> = verus_exec_expr!(Ghost(*self));
        #[cfg(verus_keep_ghost)]
        let mut left: Ghost<Option<Payload>> = verus_exec_expr!(Ghost(None));
        #[cfg(verus_keep_ghost)]
        let mut right: Ghost<Option<Payload>> = verus_exec_expr!(Ghost(None));
        loop {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                stage <= 3, relation <= 3,
                verus_proof_expr!(host.coherent() && host.pinned() == old(host).pinned()),
                verus_proof_expr!(well_marked(*self) && marked_types(*self) && scope.ready()),
                verus_proof_expr!(suffix_of(*old(self),*self) && suffix_of(*old(self),operator@)),
                verus_proof_expr!(stage == 0 ==> *self == *old(self)),
                verus_proof_expr!(stage >= 1 ==> operator@.position > old(self).position),
                verus_proof_expr!(stage == 1 ==> *self == operator@),
                verus_proof_expr!(stage >= 2 ==> {
                    let offset = operator@.position - old(self).position;
                    &&& offset < old(self).tokens.len()
                    &&& comparison_error(scope.env.mode,old(self).tokens[offset].body,false) == 0
                    &&& relation == relation_code(scope.env.mode,old(self).tokens[offset].body)
                    &&& bits == 64
                }),
                verus_proof_expr!(stage == 2 ==> self.position == operator@.position + 1),
                verus_proof_expr!(stage == 3 ==> self.position > operator@.position + 1),
                verus_proof_expr!(terms[0].is_some() == (stage >= 1)
                    && terms[1].is_some() == (stage == 3)),
                verus_proof_expr!(left@ == match &terms[0] { Some(v) => Some((v.reg,v.bits,v.lanes@)), None => None }),
                verus_proof_expr!(right@ == match &terms[1] { Some(v) => Some((v.reg,v.bits,v.lanes@)), None => None }),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases(3-stage);
            let (action,slot,next) = comparison_read(stage,relation);
            match action {
                1 => {
                    #[cfg(verus_keep_ghost)]
                    let before = *self;
                    #[cfg(verus_keep_ghost)]
                    let mut read = verus_exec_expr!(Ghost(None));
                    let term = match evaluate_expression(self,host,scope,width,#[cfg(verus_keep_ghost)] &mut read) {
                        Ok(value) => value,
                        Err(err) => return Err(ClauseError::Expression(err)),
                    };
                    terms[slot] = Some(term);
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        suffix_step(*old(self),before,*self);
                        if slot == 0 {
                            operator@ = *self;
                            left@ = read@;
                        } else {
                            right@ = read@;
                        }
                    }
                }
                2 => {
                    let empty = self.tokens.is_empty();
                    let look = body_mark(self.tokens,0);
                    let [early,span,op,pair_width] = comparison_route(scope.env.mode,look,empty);
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        trace@ = (operator@.position,left@,None);
                        let offset = operator@.position - old(self).position;
                        assert(offset + operator@.tokens.len() == old(self).tokens.len());
                        if !empty { assert(operator@.tokens[0] == old(self).tokens[offset]); }
                    }
                    if early != 0 {
                        return Err(if early == 34 { ClauseError::Eof }
                            else { ClauseError::Header(HeaderError::Body(early)) });
                    }
                    self.take(span as usize,Slot::Span).unwrap();
                    relation = op;
                    bits = pair_width as u16;
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        suffix_step(*old(self),operator@,*self);
                        type_suffix(*old(self),operator@,*self);
                    }
                }
                _ => {
                    #[cfg(verus_keep_ghost)]
                    proof! { trace@ = (operator@.position,left@,right@); }
                    if action == 0 { return Err(ClauseError::Unsupported); }
                    let [Some(a),Some(b)] = terms else { unreachable!() };
                    return Ok((a,b,relation,bits));
                }
            }
            stage = next;
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(host).coherent(), well_marked(*old(self)), marked_types(*old(self)), base.ready(),
            old(rows).names@ == *base.names,
        ensures final(host).coherent(), final(host).pinned() == old(host).pinned(),
            (r matches Err(ClauseError::Unsupported)) ==> 2 <= base.env.mode <= 3 && suffix_of(*old(self), *final(self)) && ({
                let n = final(self).position - old(self).position;
                exists|i:int| 0 < i && i + 1 < n && i < old(self).tokens.len() && {
                    let m = (#[trigger] old(self).tokens[i]).body;
                    m != 17 && (base.env.mode == 2 || (m != 15 && m != 16))
                }
            }),
            r.is_ok() ==> suffix_of(*old(self), *final(self))
            && final(rows).names@ == *base.names
            && old(self).position < final(self).position
            && final(rows).heads@ == if _first {
                old(rows).heads@.push((index, old(self).position, final(rows).ordered@,name.spec_bytes()))
            } else { old(rows).heads@ }
            && (base.env.mode == 0 ==> final(rows).equal@ == old(rows).equal@
                && final(rows).ordered@ == final(rows).checked@
                && final(rows).ordered.len() > old(rows).ordered.len()
                && final(rows).ordered@.take(old(rows).ordered.len() as int) == old(rows).ordered@),
    ))]
    fn read_comparison<'s,H: ClauseHost>(&mut self, host: &mut H, width: &mut bool,
        base: OperandScope<'_,'s>, name: &'a str, index: Option<usize>, _first: bool,
        rows: &mut ClauseRows) -> Result<(),ClauseError<'s>>
        where 'a: 's
    {
        #[cfg(verus_keep_ghost)]
        let start = self.position;
        // Evaluate both terms in the same range lane. A fold within a term
        // uses the evaluator's local scope and cannot change the next term.
        let lane = match index { Some(i) => Some((name.as_bytes(),i as u64)), None => None };
        let scope = OperandScope { lane, ..base };
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(scope.names == base.names && scope.env == base.env);
            match index {
                Some(i) => assert(scope.lane.is_some() && scope.lane.unwrap().0@ == name.spec_bytes()
                    && scope.lane.unwrap().1 == i),
                None => assert(scope.lane.is_none()),
            }
        }
        let before = host.node_count();
        #[cfg(verus_keep_ghost)]
        let mut trace = verus_exec_expr!(Ghost((start,None,None)));
        let (a,b,op,bits) = self.read_terms(host,width,scope,
            #[cfg(verus_keep_ghost)] &mut trace)?;
        let p = match pair(&a,&b,bits) {
            Ok(v) => v,
            Err(e) => return Err(ClauseError::Shape(e)),
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(op == relation_code(base.env.mode,old(self).tokens[trace@.0 - start].body));
            assert(trace@.1 == Some((p.left.reg,p.left.bits,p.left.lanes@)));
            assert(trace@.2 == Some((p.right.reg,p.right.bits,p.right.lanes@)));
        }
        let body = host.begin_relation(self.position);
        if let Err(e) = p.comparison(op,before,body,&mut rows.equal,&mut rows.ordered,host) {
            return Err(ClauseError::Relation(e));
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(compared(&a,&b,op,p.bits,!a.reg && p.bits == 64 && before == body,
                host.bindings(),host.equations(),old(rows).equal@,old(rows).ordered@,
                rows.equal@,rows.ordered@,p.count as int,p.count as int));
            if base.env.mode == 0 {
                assert(ext_equal(rows.ordered@.take(old(rows).ordered.len() as int),old(rows).ordered@));
                rows.checked@ = rows.ordered@;
            }
            if _first {
                rows.heads@ = rows.heads@.push((index,start,rows.ordered@,name.spec_bytes()));
            }
        }
        Ok(())
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires well_marked(*old(self)),
        ensures r.is_ok() == groups(old(self).tokens@,0,true,0,0).is_some(),
            r.is_err() ==> *final(self) == *old(self),
            r.is_ok() ==> suffix_of(*old(self), *final(self))
                && final(self).position == old(self).position + r.unwrap() && r.unwrap() <= 64
                && groups(old(self).tokens@,0,true,0,0) == Some(r.unwrap() as int),
    ))]
    fn open_groups(&mut self) -> Result<u64, ClauseError<'a>> {
        let count = condition_groups(self.tokens).ok_or(ClauseError::Depth)?;
        if count > 0 {
            // The scan already matched the entire prefix at this cursor.
            self.take(count as usize, Slot::Span).unwrap();
        }
        Ok(count)
    }

    // Omega has matched && at this cursor. The next opening parentheses
    // continue the current lane.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires well_marked(*old(self)), span == 1, depth <= 64,
            old(self).tokens.len() > 0, old(self).tokens[0].body == 29,
        ensures suffix_of(*old(self), *final(self)),
            ({
                let opens = groups(old(self).tokens@.skip(1),0,true,0,0);
                &&& final(self).position == old(self).position + 1 + (if opens.is_some() { opens.unwrap() } else { 0 })
                &&& r.is_ok() == (opens.is_some() && depth + opens.unwrap() <= 64)
                &&& r.is_ok() ==> r.unwrap() == depth + opens.unwrap() && r.unwrap() <= 64
            }),
    ))]
    fn continue_clause(&mut self, span: usize, depth: u64) -> Result<u64, ClauseError<'a>> {
        self.take(span, Slot::Span).unwrap();
        #[cfg(verus_keep_ghost)]
        proof! { suffix_step(*old(self), *old(self), *self); }
        #[cfg(verus_keep_ghost)]
        let after = *self;
        let opens = self.open_groups()?;
        #[cfg(verus_keep_ghost)]
        proof! { suffix_step(*old(self), after, *self); }
        let (_, [joined]) = generated_body::omega_deepen([depth, opens]);
        checked_depth(joined).ok_or(ClauseError::Depth)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires well_marked(*old(self)), count <= 64, mark == 9,
        ensures suffix_of(*old(self), *final(self)),
            ({
                let used = final(self).position - old(self).position;
                &&& used <= count && r.is_ok() == (used == count)
                &&& forall|i:int| 0 <= i < used ==> #[trigger] old(self).tokens[i].body == 9
                &&& r.is_err() ==> final(self).tokens.len() == 0 || final(self).tokens[0].body != 9
            }),
    ))]
    fn close_groups(&mut self, count: u64, mark: u64) -> Result<(), ClauseError<'a>> {
        let total = count as usize;
        let mut i = 0usize;
        loop {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                i <= total, total <= 64, verus_proof_expr!(total == count),
                mark == 9, verus_proof_expr!(self.position == old(self).position + i),
                verus_proof_expr!(suffix_of(*old(self), *self) && well_marked(*old(self)) && well_marked(*self)),
                verus_proof_expr!(forall|k:int| 0 <= k < i ==> #[trigger] old(self).tokens[k].body == 9),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases(total - i);
            let look = body_mark(self.tokens,0);
            let (_, [event,next]) = generated_statement::omega_group_close([
                total as u64, i as u64, mark, look,
            ]);
            if event == 0 { return Ok(()); }
            if event == 2 { return Err(ClauseError::Close); }
            #[cfg(verus_keep_ghost)]
            let before = *self;
            self.take(1, Slot::Span).unwrap();
            #[cfg(verus_keep_ghost)]
            proof! {
                suffix_step(*old(self), before, *self);
                assert(old(self).tokens[i as int] == before.tokens[0]);
            }
            i = next as usize;
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires well_marked(*old(self)), marked_types(*old(self)), names.valid(),
            mode <= 4,
        ensures r.is_ok() ==> {
            let ts = old(self).tokens@;
            let p = groups(ts,0,true,0,0).unwrap();
            let (name,n,depth,outer) = r.unwrap();
            &&& suffix_of(*old(self),*final(self)) && well_marked(*final(self))
            &&& groups(ts,0,true,0,0).is_some() && 0 <= p <= ts.len()
            &&& depth <= 64 && outer <= 64 && n <= 64
            &&& if mode == 4 || (p < ts.len() && ts[p].body == 30) {
                let rest = ts.skip(p+7);
                let inner = groups(rest,0,true,0,0);
                &&& n > 0 && outer == p && p+7 <= ts.len() && ts[p].body == if mode == 4 { 27int } else { 30 }
                &&& well_named(ts[p+1],binding) && !names.contains(ts[p+1].raw.spec_bytes())
                &&& ts[p+2].body == 31 && ts[p+3].body == 25 && ts[p+4].body == 32 && ts[p+6].body == 28
                &&& argument_value(ts[p+5].raw.spec_bytes(),binding) == Some(n as u64)
                &&& inner.is_some() && final(self).position == old(self).position+p+7+inner.unwrap()
                &&& name.spec_bytes() == ts[p+1].raw.spec_bytes()
            } else {
                &&& n == 0 && final(self).position == old(self).position+p
            }
        },
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn clause_prefix(&mut self, names: &Symbols<Value>, binding: Option<(&[u8],u64)>, mode: u64)
        -> Result<(&'a str,usize,u64,u64), ClauseError<'a>>
    {
        let prefix = self.open_groups()?;
        #[cfg(verus_keep_ghost)]
        proof! {
            suffix_step(*old(self),*old(self),*self);
            type_suffix(*old(self),*old(self),*self);
        }
        #[cfg(verus_keep_ghost)]
        let mark = *self;
        let look = body_mark(self.tokens,0);
        let [q,outer,initial,frame] = condition(mode,look,prefix);
        if self.take(1,Slot::Body(q)).is_err() { return Err(ClauseError::Header(HeaderError::Body(q))); }
        #[cfg(verus_keep_ghost)]
        proof! {
            suffix_step(*old(self),mark,*self);
            type_suffix(*old(self),mark,*self);
        }
        #[cfg(verus_keep_ghost)]
        let index = *self;
        let (name,n,depth) = if frame == 0 { ("",0,initial) } else {
            let (key,count,_) = match self.read_range(names,binding,frame,None,false) {
                Ok(range) => range,
                Err(err) => return Err(ClauseError::Header(err)),
            };
            #[cfg(verus_keep_ghost)]
            proof! {
                suffix_step(*old(self),index,*self);
                assert(ext_equal(self.tokens@,old(self).tokens@.skip(prefix+7)));
            }
            #[cfg(verus_keep_ghost)]
            let inner = *self;
            let depth = self.open_groups()?;
            #[cfg(verus_keep_ghost)]
            proof! { suffix_step(*old(self),inner,*self); }
            (key,count,depth)
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            let ts = old(self).tokens;
            if !mark.tokens.is_empty() { assert(ts[prefix as int] == mark.tokens[0]); }
            assert(groups(ts@,0,true,0,0) == Some(prefix as int));
            assert((q != 0) == (mode == 4 || (prefix < ts.len() && ts[prefix as int].body == 30)));
            if q != 0 {
                assert(index.position == old(self).position + prefix + 1);
                assert(index.tokens[0] == ts[prefix+1]);
                assert(index.tokens[1] == ts[prefix+2]);
                assert(index.tokens[2] == ts[prefix+3]);
                assert(index.tokens[3] == ts[prefix+4]);
                assert(index.tokens[4] == ts[prefix+5]);
                assert(index.tokens[5] == ts[prefix+6]);
                assert(ts[prefix+1].raw.spec_bytes() == name.spec_bytes());
                assert(argument_value(ts[prefix+5].raw.spec_bytes(),binding) == Some(n as u64));
                let inner = groups(ts@.skip(prefix+7),0,true,0,0);
                assert(inner.is_some() && self.position == old(self).position+prefix+7+inner.unwrap());
            }
        }
        Ok((name,n,depth,outer))
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(host).coherent(), well_marked(*old(self)), marked_types(*old(self)), base.ready(),
        ensures final(host).coherent(), final(host).pinned() == old(host).pinned(),
            r.is_ok() ==> {
            let ts = old(self).tokens@;
            let p = groups(ts,0,true,0,0).unwrap();
            let h = r.unwrap().starts();
            &&& r.unwrap().names@ == *base.names
            &&& base.env.mode == 0 ==> r.unwrap().predicate()
            &&& suffix_of(*old(self),*final(self)) && final(self).position > old(self).position
            &&& groups(ts,0,true,0,0).is_some() && 0 <= p < ts.len()
            &&& 1 <= h.len() <= 64
            &&& if base.env.mode == 4 || ts[p].body == 30 {
                let rest = ts.skip(p+7);
                let inner = groups(rest,0,true,0,0);
                &&& p+7 <= ts.len() && ts[p].body == if base.env.mode == 4 { 27int } else { 30 }
                &&& well_named(ts[p+1],base.env.binding) && !base.names.contains(ts[p+1].raw.spec_bytes())
                &&& ts[p+2].body == 31 && ts[p+3].body == 25 && ts[p+4].body == 32 && ts[p+6].body == 28
                &&& argument_value(ts[p+5].raw.spec_bytes(),base.env.binding) == Some(h.len() as u64)
                &&& inner.is_some() && h[0].1 == old(self).position+p+7+inner.unwrap()
                &&& order_ok(h,h[0].1,ts[p+1].raw.spec_bytes(),h.len() as usize,base.env.mode==4,guard@)
                &&& base.env.mode == 4 ==> h.len() == guard.len() && r.unwrap().bounds().len() == 0
                &&& forall|i:int| 0 <= i < p ==> #[trigger] ts[
                    final(self).position - old(self).position - p + i].body == 9
            } else {
                &&& h.len() == 1 && h[0].0.is_none() && h[0].1 == old(self).position+p
            }
        },
    ))]
    fn clauses<'s,H: ClauseHost>(&mut self, host: &mut H, width: &mut bool,
        base: OperandScope<'_,'s>, guard: &[(Atom,Atom)])
        -> Result<ClauseRows, ClauseError<'s>> where 'a: 's
    {
        let (name,n,depth,outer) = self.clause_prefix(base.names,base.env.binding,base.env.mode)?;
        #[cfg(verus_keep_ghost)]
        let start = *self;
        #[cfg(verus_keep_ghost)]
        proof! { type_suffix(*old(self),*old(self),start); }
        let out = self.replay_clauses(host,width,base,name,n,guard,depth,outer)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            suffix_step(*old(self),start,*self);
            let ts = old(self).tokens;
            let h = out.heads@;
            let prefix = outer as int;
            assert(h[0].0 == if n == 0 { None } else { Some(0usize) });
            assert(h[0].1 == start.position);
            if n != 0 {
                assert(n == h.len());
                assert forall|i:int| 0 <= i < prefix implies #[trigger] ts[
                    self.position - old(self).position - prefix + i].body == 9 by {
                    assert(start.tokens[self.position-start.position-prefix+i] ==
                        ts[self.position-old(self).position-prefix+i]);
                }
            }
        }
        Ok(out)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(host).coherent(), well_marked(*old(self)), marked_types(*old(self)), base.ready(),
            n <= 64, base.env.mode == 4 ==> n > 0, initial <= 64, outer <= 64,
        ensures final(host).coherent(), final(host).pinned() == old(host).pinned(),
            r.is_ok() ==> {
            &&& suffix_of(*old(self), *final(self))
            &&& final(self).position > old(self).position + outer
            &&& forall|k:int| 0 <= k < outer ==> #[trigger] old(self).tokens[
                final(self).position - old(self).position - outer + k].body == 9
            &&& r.unwrap().heads@.len() == (if n == 0 { 1int } else { n as int })
            &&& r.unwrap().names@ == *base.names
            &&& base.env.mode == 0 ==> r.unwrap().predicate()
            &&& order_ok(r.unwrap().heads@, old(self).position, name.spec_bytes(), n, base.env.mode == 4, guard@)
            &&& base.env.mode == 4 ==> n == guard.len() && r.unwrap().ordered.len() == 0
        },
    ))]
    fn replay_clauses<'s,H: ClauseHost>(&mut self, host: &mut H, width: &mut bool,
        base: OperandScope<'_,'s>, name: &'a str, n: usize, guard: &[(Atom, Atom)], initial: u64, outer: u64)
        -> Result<ClauseRows, ClauseError<'s>> where 'a: 's
    {
        let mode = base.env.mode;
        let start = *self;
        let used = *width;
        let mut rows = ClauseRows {
            #[cfg(verus_keep_ghost)]
            names: verus_exec_expr!(Ghost(*base.names)),
            equal: Vec::new(), ordered: Vec::new(),
            #[cfg(verus_keep_ghost)]
            heads: verus_exec_expr!(Ghost(Seq::empty())),
            #[cfg(verus_keep_ghost)]
            checked: verus_exec_expr!(Ghost(Seq::empty())),
        };
        let (mut done, mut depth, mut lane) = (0usize, 0u64, None);
        loop {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                verus_proof_expr!(host.coherent() && host.pinned() == old(host).pinned()),
                mode == base.env.mode, mode <= 4, n <= 64, initial <= 64, outer <= 64, depth <= 64,
                verus_proof_expr!(&rows.names@ == base.names),
                verus_proof_expr!(mode == 4 ==> n > 0 && rows.ordered.len() == 0),
                verus_proof_expr!(mode == 0 ==> rows.equal.len() == 0 && rows.ordered@ == rows.checked@
                    && (done > 0 ==> rows.ordered.len() > 0)),
                verus_proof_expr!(start == *old(self) && well_marked(start) && marked_types(start) && base.ready()
                    && suffix_of(start, *self) && well_marked(*self)),
                verus_proof_expr!(done <= if n == 0 { 1usize } else { n }),
                verus_proof_expr!(done > 0 ==> self.position > start.position
                    && rows.heads@.last().0 == lane && rows.heads@.last().3 == name.spec_bytes()),
                verus_proof_expr!(rows.heads@.len() == done
                    && order_ok(rows.heads@, start.position, name.spec_bytes(), n, mode == 4, guard@)),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases((64 - done, self.tokens.len()));
            let look = body_mark(self.tokens,0);
            #[cfg(verus_keep_ghost)]
            let prior = *self;
            let (first, strict) = match next_clause(mode, n, done, guard.len(), depth, look, outer, initial) {
                Clause::Coverage => return Err(ClauseError::Coverage),
                Clause::Close { count, mark, resume } => {
                    self.close_groups(count, mark)?;
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        assert(self.position == prior.position + count);
                        suffix_step(start, prior, *self);
                    }
                    if let Some(next) = resume {
                        depth = next;
                        continue;
                    }
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        assert forall|k:int| 0 <= k < count implies #[trigger] start.tokens[
                            self.position - start.position - count + k].body == 9 by {
                            assert(prior.tokens[k] == start.tokens[prior.position - start.position + k]);
                        }
                    }
                    return Ok(rows);
                }
                Clause::More(span) => {
                    depth = self.continue_clause(span, depth)?;
                    #[cfg(verus_keep_ghost)]
                    proof! { suffix_step(start, prior, *self); }
                    (false, None)
                }
                Clause::Read { index, next, strict, start: restart } => {
                    *self = start;
                    *width = used;
                    lane = index;
                    depth = restart;
                    done = next;
                    (true, strict)
                }
            };
            #[cfg(verus_keep_ghost)]
            let at = *self;
            #[cfg(verus_keep_ghost)]
            let prior_heads: Ghost<ClauseHeads> = verus_exec_expr!(Ghost(rows.heads@));
            #[cfg(verus_keep_ghost)]
            proof! {
                type_suffix(start,start,*self);
                if first { assert(depth == initial && *self == start && *width == used); }
            }
            self.read_comparison(host,width,base,name,lane,first,&mut rows)?;
            #[cfg(verus_keep_ghost)]
            proof! { suffix_step(start, at, *self); }
            if let Some(slot) = strict {
                if !failure_guard(guard, &rows.ordered, slot) { return Err(ClauseError::Mismatch); }
                rows.ordered.clear();
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                if first {
                    assert(ext_equal(rows.heads@.drop_last(), prior_heads@));
                    assert(rows.heads@.last().0 == lane);
                }
            }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        (r.0 == 1) == (i < guards && actual == (if fail { 1usize } else { guards })),
        (r.0 == 2) == (!fail && i == guards && actual == guards),
        r.0 <= 2, r.1 == if fail { 0usize } else { i },
        r.2 == if r.0 == 1 { i + 1 } else { i as int },
))]
fn guard_read(fail: bool, guards: usize, actual: usize, i: usize) -> (u64,usize,usize) {
    let [action,slot,next] = generated_body::omega_guard_read([fail as u64,guards as u64,actual as u64,i as u64]).1;
    (action,slot as usize,next as usize)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == (guard@.len() == actual@.len() &&
        forall|j: int| 0 <= j < guard@.len() ==> guard@[j] == actual@[j]),
))]
pub fn success_guard(guard: &[(Atom, Atom)], actual: &[(Atom, Atom)]) -> bool {
    let mut i = 0;
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            i <= guard.len(), i <= actual.len(),
            verus_proof_expr!(forall|j: int| 0 <= j < i ==> guard@[j] == actual@[j]),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((guard.len() - i,));
        let (action,slot,next) = guard_read(false,guard.len(),actual.len(),i);
        match action {
            1 => {
                if !same_bound(guard[i], actual[slot]) { return false; }
                i = next;
            }
            action => return action == 2,
        }
    }
}

// Mode 4 normalizes a < b to the bound (b,a). Its violation is strict,
// including when the normalized pair is a final borrow and zero.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r == (i < guard@.len() && actual@.len() == 1 && guard@[i as int] == actual@[0]),
        r ==> forall|read: spec_fn(Atom) -> u64|
            (#[trigger] read(actual@[0].1) < read(actual@[0].0)) ==
                !(read(guard@[i as int].0) <= read(guard@[i as int].1)),
))]
pub fn failure_guard(guard: &[(Atom, Atom)], actual: &[(Atom, Atom)], i: usize) -> bool {
    let (action,slot,_) = guard_read(true,guard.len(),actual.len(),i);
    action == 1 && same_bound(guard[i],actual[slot])
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn statement_plan(look: u64, branch: u64, r: [u64; 10]) -> bool {
        &&& r[0] <= 2 && 4 <= r[1] <= 7 && 8 <= r[2] <= 10
        &&& look == 14 ==> r[0] == 0
        &&& look == 1 ==> ext_equal(r, [1u64,6,8,1,40,2,8,3,if branch == 0 {10} else {3},10])
        &&& look != 1 && look != 14 ==> match branch {
            0 => ext_equal(r, [2u64,4,9,4,5,7,8,3,10,10]),
            1 => ext_equal(r, [2u64,7,10,4,5,6,8,9,3,10]),
            _ => ext_equal(r, [2u64,7,10,4,5,7,8,9,3,10]),
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires look <= 33, branch <= 2,
    ensures statement_plan(look,branch,r),
))]
fn statement(look: u64, branch: u64) -> [u64; 10] {
    generated_body::omega_statement([look, branch]).1
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires kind <= 2, 4 <= first_end <= 7, 8 <= last_end <= 10,
    ensures ext_equal(r, if kind == 0 { [0u64,0,0,0,0,0] }
        else { [1u64,3,first_end,(kind == 1) as u64,7,last_end] }),
))]
fn statement_effect(kind: u64, first_end: u64, last_end: u64) -> [u64;6] {
    generated_delivery::omega_statement_effect([kind,first_end,last_end]).1
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires bind <= 1, lookup <= 2, trailer <= 2,
    ensures r == if bind == 1 && lookup == 0 { 1int }
        else if bind == 1 && lookup == 2 { 0 }
        else if trailer == 0 { 2 }
        else if trailer == 2 { 5 }
        else if bind == 1 { 3 } else { 4 },
))]
pub(crate) fn statement_commit(bind: u64, lookup: u64, trailer: u64) -> u64 {
    generated_delivery::omega_statement_commit([bind,lookup,trailer]).1[0]
}

#[derive(Debug)]
pub(crate) enum StatementError<'a> {
    Mark(u64, &'a str),
    Eof,
    Invalid(&'a str),
    Shadow(&'a str),
    Reassignment,
    Loop,
    Expression(ReadError<'a,'a>),
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn statement_match(t: Token<'_>, code: u64, binding: Option<(&[u8],u64)>) -> bool {
        if code == 40 { well_named(t,binding) } else { t.body == code }
    }

    spec fn mark_error(ts: Seq<Token<'_>>, i: int, code: u64, binding: Option<(&[u8],u64)>,
        err: StatementError<'_>) -> bool
        recommends 0 <= i <= ts.len()
    {
        if code != 40 {
            &&& i == ts.len() || ts[i].body != code
            &&& err == StatementError::Mark(code, if i == ts.len() { "" } else { ts[i].raw })
        } else if i == ts.len() {
            err == StatementError::Eof
        } else {
            let t = ts[i];
            if names_width(t.raw.spec_bytes(),binding) {
                err == StatementError::Shadow(t.raw)
            } else {
                !well_named(t,binding) && err == StatementError::Invalid(t.raw)
            }
        }
    }

    spec fn first_bad_mark(ts: Seq<Token<'_>>, code: Seq<u64>,
        binding: Option<(&[u8],u64)>, err: StatementError<'_>, i: int) -> bool {
        &&& 0 <= i < code.len() && i <= ts.len()
        &&& forall|j:int| 0 <= j < i ==> statement_match(#[trigger] ts[j],code[j],binding)
        &&& mark_error(ts,i,code[i],binding,err)
    }

    spec fn installed(before: Symbols<Value>, after: Symbols<Value>, key: Seq<u8>, value: Value) -> bool {
        &&& !before.contains(key)
        &&& after.keys@.drop_last() == before.keys@
        &&& after.keys.len() == before.keys.len()+1
        &&& after.keys@.last()@ == key
        &&& after.values@ == before.values@.push(value)
    }

    pub(crate) type LocalRows = Seq<(usize,usize,Symbols<Value>,Value)>;
    type LocalFailure<'s> = Option<(usize,Symbols<Value>,ReadError<'s,'s>)>;

    impl Symbols<Value> {
        pub closed spec fn readable(&self) -> bool {
            &&& self.valid()
            &&& forall|i:int| 0 <= i < self.values.len() ==>
                (#[trigger] self.values@[i]).lanes.len() > 0 && self.values@[i].bits <= 4096
        }

        proof fn readable_bindings(&self)
            requires self.readable(),
            ensures forall|key:Seq<u8>| match #[trigger] self.binding(key) {
                Some(v) => v.lanes.len() > 0 && v.bits <= 4096,
                None => true,
            },
        {
            assert forall|key:Seq<u8>| match #[trigger] self.binding(key) {
                Some(v) => v.lanes.len() > 0 && v.bits <= 4096,
                None => true,
            } by {
                if self.contains(key) {
                    let i = choose|i:int| 0 <= i < self.keys.len() && #[trigger] self.keys@[i]@ == key;
                    assert(self.binding(key) == Some(self.values@[i]));
                }
            }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == if i < ts.len() { ts[i as int].body } else { 0u64 },
))]
fn body_mark(ts: &[Token<'_>], i: usize) -> u64 {
    read_mark(ts,i,1)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires range.0 <= 32,
    ensures {
        let (at,end,split) = range;
        let use_post = split <= at;
        let (ts,i) = if use_post { post } else { body };
        let mark = if i < ts.len() { ts[i as int].body } else { 0u64 };
        let event = if end <= at { 0u64 } else if op > 39 { op }
            else if op == mark { 2u64 } else { 1u64 };
        &&& r[0] == event
        &&& r[1] == if use_post { 1int } else { 0 }
    },
))]
fn procedure_instruction(range: (usize,usize,usize), op: u64,
    body: (&[Token<'_>],usize), post: (&[Token<'_>],usize)) -> [u64; 2]
{
    let (at,end,split) = range;
    let input = [at as u64,end as u64,split as u64,op,0,0];
    let action = generated_procedure::omega_procedure_step(input).1;
    if action[0] != 1 { return action; }
    let (ts,i) = if action[1] == 1 { post } else { body };
    let mark = body_mark(ts,i);
    generated_procedure::omega_procedure_step([input[0],input[1],input[2],op,1,mark]).1
}

impl<'a> Cursor<'a> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires well_marked(*old(self)), marked_types(*old(self)),
            1 <= code.len() <= 4,
            forall|j:int| 0 <= j < code.len() ==> 1 <= #[trigger] code[j] <= 40 && (code[j] == 40 ==> j == 1),
        ensures
            r.is_err() ==> *old(self) == *final(self),
            r.is_ok() == (code.len() <= old(self).tokens.len() && forall|i:int| 0 <= i < code.len() ==>
                statement_match(#[trigger] old(self).tokens[i],code[i],binding)),
            match r {
                Ok(name) => name == if code.len() >= 2 && code[1] == 40 { Some(old(self).tokens[1].raw) } else { None },
                Err(e) => exists|i:int| #[trigger] first_bad_mark(old(self).tokens@,code@,binding,e,i),
            },
            r.is_ok() ==> suffix_of(*old(self),*final(self)) && well_marked(*final(self))
                && marked_types(*final(self)) && final(self).position == old(self).position + code.len(),
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn statement_marks(&mut self, code: &[u64],
        binding: Option<(&[u8],u64)>) -> Result<Option<&'a str>,StatementError<'a>>
    {
        use StatementError::*;
        let ts = self.tokens;
        let mut i = 0usize;
        let mut captured = None;
        loop {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                i <= code.len(), i <= ts.len(),
                verus_proof_expr!(*self == *old(self) && ts == old(self).tokens
                    && well_marked(*self) && marked_types(*self)),
                1 <= code.len(), code.len() <= 4,
                verus_proof_expr!(forall|j:int| 0 <= j < code.len() ==>
                    1 <= #[trigger] code[j] <= 40 && (code[j] == 40 ==> j == 1)),
                verus_proof_expr!(forall|j:int| 0 <= j < i ==> statement_match(#[trigger] ts[j],code[j],binding)),
                verus_proof_expr!(captured == if i > 1 && code[1] == 40 { Some(ts[1].raw) } else { None }),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases(code.len() - i);
            let want = if i < code.len() { code[i] } else { 0 };
            let (len, at) = (code.len() as u64, i as u64);
            let [request, slot, _, advance] =
                generated_statement::omega_statement_step([want,len,at,0,0]).1;
            if request == 0 {
                self.take(advance as usize, Slot::Span).unwrap();
                #[cfg(verus_keep_ghost)]
                proof! {
                    suffix_step(*old(self),*old(self),*self);
                    type_suffix(*old(self),*old(self),*self);
                }
                return Ok(captured);
            }
            let slot = slot as usize;
            let (seen, raw) = if request == 3 {
                binding_at(ts,slot,binding)
            } else {
                (body_mark(ts,slot),"")
            };
            let [event, _, next, _] =
                generated_statement::omega_statement_step([want,len,at,1,seen]).1;
            if event == 5 || event == 6 {
                if event == 6 { captured = Some(raw); }
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(i < ts.len() && statement_match(ts[i as int],code[i as int],binding));
                    assert forall|j:int| 0 <= j < next implies
                        statement_match(#[trigger] ts[j],code[j],binding) by {
                        if j == i { assert(statement_match(ts[j],code[j],binding)); }
                    }
                }
                i = next as usize;
                continue;
            }
            let raw = source_spelling(ts,slot);
            let e = match event {
                1 => Mark(want,raw),
                10 => Invalid(raw),
                12 => Shadow(raw),
                13 => Eof,
                _ => unreachable!(),
            };
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(mark_error(ts@,i as int,code[i as int],binding,e));
                assert(first_bad_mark(ts@,code@,binding,e,i as int));
                assert(exists|k:int| #[trigger] first_bad_mark(ts@,code@,binding,e,k));
            }
            return Err(e);
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    impl Symbols<Value> {
        pub closed spec fn snapshot(&self) -> Self { *self }

        proof fn same_index(&self, prior: Symbols<Value>)
            requires prior.valid(), self.keys@ == prior.keys@, self.order@ == prior.order@,
                self.values.len() == prior.values.len(),
            ensures self.valid(),
        {
            assert forall|i:int| 0 <= i < self.keys.len() implies self.listed(i) by {
                assert(prior.listed(i));
            }
            assert forall|i:int,j:int| 0 <= i < j < self.order.len() implies
                precedes(#[trigger] self.at(i), #[trigger] self.at(j)) by {
                assert(precedes(prior.at(i),prior.at(j)));
            }
        }
    }

    closed spec fn local_row(ts: Seq<Token<'_>>, origin: int, row: (usize,usize,Symbols<Value>,Value),
        names: Symbols<Value>, pos: int, binding: Option<(&[u8],u64)>) -> bool
    {
        let (start,end,before,value) = row;
        let i = start - origin;
        &&& 3 <= i && start < end && end < origin + ts.len()
        &&& ts[i-3].body == 1 && well_named(ts[i-2],binding) && ts[i-1].body == 2
        &&& ts[end-origin].body == 3 && pos == end + 1
        &&& !before.contains(ts[i-2].raw.spec_bytes())
        &&& names.keys@.drop_last() == before.keys@
        &&& names.keys@.len() == before.keys.len()+1
        &&& names.keys@.last()@ == ts[i-2].raw.spec_bytes()
        &&& names.values@ == before.values@.push(value)
    }

    #[verifier::opaque]
    pub closed spec fn local_rows(ts: Seq<Token<'_>>, origin: int, initial: Symbols<Value>,
        rows: Seq<(usize,usize,Symbols<Value>,Value)>, names: Symbols<Value>, pos: int,
        binding: Option<(&[u8],u64)>) -> bool
        decreases rows.len()
    {
        if rows.len() == 0 { pos == origin && names == initial }
        else {
            let (start,_,before,_) = rows.last();
            &&& local_row(ts,origin,rows.last(),names,pos,binding)
            &&& local_rows(ts,origin,initial,rows.drop_last(),before,start-3,binding)
        }
    }

    // Unfold the recursive trace once, outside the block loop and its sorted index.
    proof fn extend_locals(ts: Seq<Token<'_>>, origin: int, initial: Symbols<Value>,
        rows: Seq<(usize,usize,Symbols<Value>,Value)>, names: Symbols<Value>, pos: int,
        binding: Option<(&[u8],u64)>)
        requires
            rows.len() > 0,
            local_row(ts,origin,rows.last(),names,pos,binding),
            local_rows(ts,origin,initial,rows.drop_last(),rows.last().2,rows.last().0-3,binding),
        ensures local_rows(ts,origin,initial,rows,names,pos,binding),
    {
        reveal(local_rows);
    }

    pub open spec fn block_return(ts: Seq<Token<'_>>, branch: u64, start: int, end: int,
        finish: int) -> bool
    {
        &&& start < end && 0 <= start && finish <= ts.len()
        &&& if branch == 0 {
            &&& 1 <= start && ts[start-1].body == 4
            &&& finish == end + 2 && ts[end].body == 3 && ts[end+1].body == 10
        } else {
            &&& 4 <= start && ts[start-4].body == 4 && ts[start-3].body == 5
            &&& ts[start-2].body == if branch == 1 { 6int } else { 7 }
            &&& ts[start-1].body == 8
            &&& finish == end + 3 && ts[end].body == 9 && ts[end+1].body == 3 && ts[end+2].body == 10
        }
    }

    // Shift a return from the current statement to offsets in its block.
    proof fn lift_return(block: Cursor<'_>, at: Cursor<'_>, branch: u64, start: int, end: int, finish: int)
        requires suffix_of(block,at),
            start == at.position + if branch == 0 { 1int } else { 4 },
            block_return(at.tokens@,branch,start-at.position,end-at.position,finish-at.position),
        ensures block_return(block.tokens@,branch,start-block.position,end-block.position,finish-block.position),
    {
        let i = at.position - block.position;
        let j = end - at.position;
        let ts = at.tokens;
        let all = block.tokens;
        assert(ts[0] == all[i]);
        assert(ts[j] == all[i+j]);
        assert(ts[j+1] == all[i+j+1]);
        if branch != 0 {
            assert(ts[1] == all[i+1]);
            assert(ts[2] == all[i+2]);
            assert(ts[3] == all[i+3]);
            assert(ts[j+2] == all[i+j+2]);
        }
    }
}

impl<'a> Cursor<'a> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires well_marked(*old(self)), marked_types(*old(self)), old(names).readable(),
            bind <= 1, bind == 1 ==> captured.is_some(),
            value.lanes.len() > 0, value.bits <= 4096, 1 <= closing.len() <= 3,
            forall|i:int| 0 <= i < closing.len() ==> 1 <= #[trigger] closing[i] < 40,
        ensures final(names).readable(),
            r.is_err() ==> *final(self) == *old(self) && *final(names) == *old(names),
            (r == Err(StatementError::Reassignment)) == (bind == 1
                && (old(names).contains(captured.unwrap().spec_bytes()) || old(names).values.len() >= 4096)),
            r.is_err() && r.unwrap_err() != StatementError::Reassignment ==>
                exists|i:int| #[trigger] first_bad_mark(old(self).tokens@,closing@,binding,r.unwrap_err(),i),
            r.is_ok() ==> {
                &&& suffix_of(*old(self),*final(self))
                &&& final(self).position == old(self).position + closing.len()
                &&& closing.len() <= old(self).tokens.len()
                &&& forall|i:int| 0 <= i < closing.len() ==> #[trigger] old(self).tokens[i].body == closing[i]
                &&& if bind == 1 {
                    r == Ok(None) && installed(*old(names),*final(names),captured.unwrap().spec_bytes(),value)
                } else { r == Ok(Some(value)) && *final(names) == *old(names) }
            },
    ))]
    fn complete_statement(&mut self, names: &mut Symbols<Value>, captured: Option<&str>,
        value: Value, bind: u64, closing: &[u64], binding: Option<(&[u8],u64)>)
        -> Result<Option<Value>,StatementError<'a>>
    {
        let name = captured.unwrap_or("");
        let (admitted, slot) = if statement_commit(bind,0,0) == 1 {
            names.resolve_symbol(name.as_bytes(),true)
        } else { (None,0) };
        let lookup = if bind == 0 { 0 } else if admitted.is_some() { 1 } else { 2 };
        if statement_commit(bind,lookup,0) == 0 { return Err(StatementError::Reassignment); }
        let trailer = self.statement_marks(closing,binding);
        let reply = if trailer.is_ok() { 1 } else { 2 };
        match statement_commit(bind,lookup,reply) {
            3 => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(bind == 1 && admitted.is_some());
                    assert(names.gap(name.spec_bytes(),slot as int));
                }
                let mut key = Vec::new();
                key.extend_from_slice(name.as_bytes());
                #[cfg(verus_keep_ghost)]
                proof! { assert(key@ == name.spec_bytes()); }
                names.insert(slot,key,value);
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(ext_equal(names.keys@.drop_last(),old(names).keys@));
                    assert(installed(*old(names),*names,name.spec_bytes(),value));
                    names.readable_result(*old(names),value);
                }
                Ok(None)
            }
            4 => Ok(Some(value)),
            5 => Err(trailer.unwrap_err()),
            _ => unreachable!(),
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(host).coherent(), well_marked(*old(self)), marked_types(*old(self)), branch <= 2, old(names).readable(),
            env.ready(), old(fault)@.is_none(),
            env.mode == 0, env.prior == if branch == 2 { None } else { original@ },
            statement_plan(if old(self).tokens.len() == 0 { 0 } else { old(self).tokens[0].body },branch,code),
        ensures final(host).coherent(), final(host).pinned() == old(host).pinned(),
            r.is_err() ==> *final(names) == *old(names),
            r.is_err() ==> {
            let ts = old(self).tokens@;
            let err = r.unwrap_err();
            let rows = final(log)@;
            let failure = final(fault)@;
            let pre = code@.subrange(3,code[1] as int);
            let post = code@.subrange(7,code[2] as int);
            let scope = *old(names);
            let start = old(self).position + pre.len();
            if code[0] == 0 {
                &&& err == StatementError::Loop && *final(self) == *old(self) && *final(names) == scope
                &&& failure.is_none() && rows == old(log)@
            } else if failure.is_none() && rows == old(log)@ {
                &&& *final(self) == *old(self) && *final(names) == scope
                &&& exists|i:int| #[trigger] first_bad_mark(ts,pre,env.binding,err,i)
            } else {
                &&& ts.len() >= pre.len() && forall|i:int| 0 <= i < pre.len() ==>
                    statement_match(#[trigger] ts[i],pre[i],env.binding)
                &&& if failure.is_some() {
                    &&& *final(names) == scope && rows == old(log)@
                    &&& failure.unwrap().0 == start && failure.unwrap().1 == scope
                    &&& err == StatementError::Expression(failure.unwrap().2)
                } else {
                    let (a,b,seen,v) = rows.last();
                    &&& rows.len() > 0 && rows.drop_last() == old(log)@
                    &&& a == start && a < b && b == final(self).position && seen == scope
                    &&& suffix_of(*old(self),*final(self)) && final(names).valid()
                    &&& if code[0] == 1 && (scope.contains(ts[1].raw.spec_bytes()) || scope.values.len() >= 4096) {
                        err == StatementError::Reassignment && *final(names) == scope
                    } else {
                        &&& *final(names) == scope
                        &&& exists|i:int| #[trigger] first_bad_mark(final(self).tokens@,post,env.binding,err,i)
                    }
                }
            }
        },
        r.is_ok() ==> {
            let rows = final(log)@;
            let (start,end,scope,value) = rows.last();
            let base = old(self).position;
            let ts = old(self).tokens@;
            &&& final(fault)@ == old(fault)@
            &&& r.unwrap().is_none() == (code[0] == 1)
            &&& r.unwrap().is_some() == (code[0] == 2)
            &&& rows.len() > 0 && rows.drop_last() == old(log)@
            &&& suffix_of(*old(self),*final(self)) && base < final(self).position
            &&& final(names).readable() && (*old(used) ==> *final(used))
            &&& scope == *old(names) && start < end
            &&& value.lanes.len() > 0 && value.bits <= 4096
            &&& if r.unwrap().is_none() {
                &&& start == base+3 && final(self).position == end+1
                &&& ts.len() >= 3 && ts[0].body == 1 && well_named(ts[1],env.binding)
                &&& ts[2].body == 2 && ts[end-base].body == 3
                &&& !scope.contains(ts[1].raw.spec_bytes())
                &&& final(names).keys@.drop_last() == scope.keys@
                &&& final(names).keys.len() == scope.keys.len()+1
                &&& final(names).keys@.last()@ == ts[1].raw.spec_bytes()
                &&& final(names).values@ == scope.values@.push(value)
            } else {
                &&& start == base + if branch == 0 { 1int } else { 4 }
                &&& *final(names) == scope && value == r.unwrap().unwrap()
                &&& block_return(ts,branch,start-base,end-base,final(self).position-base)
            }
        },
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn read_statement<'s,H: EvalHost>(&mut self, names: &mut Symbols<Value>,
        host: &mut H, used: &mut bool, code: [u64; 10], env: EvalScope<'s>,
        #[cfg(verus_keep_ghost)] branch: u64,
        #[cfg(verus_keep_ghost)] original: Ghost<Option<Scope<'s>>>,
        #[cfg(verus_keep_ghost)] log: &mut Ghost<LocalRows>,
        #[cfg(verus_keep_ghost)] fault: &mut Ghost<LocalFailure<'s>>)
        -> Result<Option<Value>,StatementError<'s>> where 'a: 's
    {
        let [read,first,first_end,bind,last,last_end] = statement_effect(code[0],code[1],code[2]);
        if read == 0 { return Err(StatementError::Loop); }
        let opening = &code[first as usize..first_end as usize];
        let captured = self.statement_marks(opening,env.binding)?;
        #[cfg(verus_keep_ghost)]
        let head: Ghost<Cursor<'a>> = verus_exec_expr!(Ghost(*self));

        let scope = OperandScope {
            names, lane: None, env,
            #[cfg(verus_keep_ghost)]
            expected: verus_exec_expr!(Ghost((if branch == 2 { None } else { original@ },0u64))),
        };
        #[cfg(verus_keep_ghost)]
        proof! { names.readable_bindings(); }
        #[cfg(verus_keep_ghost)]
        let mut source = verus_exec_expr!(Ghost(None));
        host.begin(self.position);
        let value = match evaluate_expression(self,host,scope,used,
            #[cfg(verus_keep_ghost)] &mut source) {
            Ok(v) => v,
            Err(e) => {
                #[cfg(verus_keep_ghost)]
                { *fault = verus_exec_expr!(Ghost(Some((head@.position,*names,e)))); }
                return Err(StatementError::Expression(e));
            }
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            suffix_step(*old(self),head@,*self);
            type_suffix(*old(self),head@,*self);
            assert(source@ == Some((value.reg,value.bits,value.lanes@)));
        }
        #[cfg(verus_keep_ghost)]
        { *log = verus_exec_expr!(Ghost(log@.push((head@.position,self.position,*names,value)))); }
        #[cfg(verus_keep_ghost)]
        proof! { assert(ext_equal(log@.drop_last(),old(log)@)); }

        #[cfg(verus_keep_ghost)]
        proof! {
            if bind == 1 { assert(captured.unwrap().spec_bytes() == old(self).tokens@[1].raw.spec_bytes()); }
            assert(*names == *old(names) && value == log@.last().3);
        }
        #[cfg(verus_keep_ghost)]
        let tail: Ghost<Cursor<'a>> = verus_exec_expr!(Ghost(*self));
        let result = self.complete_statement(names,captured,value,bind,
            &code[last as usize..last_end as usize],env.binding)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            suffix_step(*old(self),tail@,*self);
            let ts = old(self).tokens@;
            let j = tail@.position - old(self).position;
            assert(tail@.tokens[0] == ts[j]);
            if bind == 1 {
                assert(ts[0].body == 1 && well_named(ts[1],env.binding) && ts[2].body == 2);
                assert(ts[j].body == 3);
            } else {
                assert(tail@.tokens[1] == ts[j+1]);
                if branch != 0 { assert(tail@.tokens[2] == ts[j+2]); }
                assert(block_return(ts,branch,head@.position-old(self).position,j,
                    self.position-old(self).position));
            }
        }
        Ok(result)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(host).coherent(), well_marked(*old(self)), marked_types(*old(self)), branch <= 2,
            env.ready(), old(names).readable(), old(log)@.len() == 0,
            env.mode == 0, env.prior == original@, request == block_read(branch),
        ensures final(host).coherent(), final(host).pinned() == old(host).pinned(),
            r.is_ok() ==> {
            let rows = final(log)@;
            let (start,end,scope,value) = rows.last();
            let base = old(self).position;
            &&& rows.len() > 0 && suffix_of(*old(self),*final(self))
            &&& final(names).valid() && final(names).keys@ == old(names).keys@
            &&& final(names).values@ == old(names).values@ && final(names).order@ == old(names).order@
            &&& value == r.unwrap() && (*old(used) ==> *final(used))
            &&& value.lanes.len() > 0 && value.bits <= 4096
            &&& local_rows(old(self).tokens@,base as int,*old(names),rows.drop_last(),
                scope,start - if branch == 0 { 1int } else { 4 },env.binding)
            &&& block_return(old(self).tokens@,branch,start-base,end-base,final(self).position-base)
        },
    ))]
    pub(crate) fn read_block<'s,H: EvalHost>(&mut self, names: &mut Symbols<Value>,
        host: &mut H, used: &mut bool, branch: u64, request: ReadPlan, env: EvalScope<'s>,
        #[cfg(verus_keep_ghost)] original: Ghost<Option<Scope<'s>>>,
        #[cfg(verus_keep_ghost)] log: &mut Ghost<LocalRows>)
        -> Result<Value,StatementError<'s>> where 'a: 's
    {
        #[cfg(verus_keep_ghost)]
        proof! {
            reveal(local_rows);
            assert(local_rows(self.tokens@,self.position as int,*names,
                log@,*names,self.position as int,env.binding));
        }
        let active = env.for_read(request);
        #[cfg(verus_keep_ghost)]
        proof! { assert(active.prior == if branch == 2 { None } else { original@ }); }
        let count = names.values.len();
        let mut saved = Vec::new();
        loop {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                verus_proof_expr!(host.coherent() && host.pinned() == old(host).pinned()),
                verus_proof_expr!(well_marked(*old(self)) && marked_types(*old(self))),
                verus_proof_expr!(well_marked(*self) && marked_types(*self)),
                verus_proof_expr!(suffix_of(*old(self),*self)), branch <= 2,
                verus_proof_expr!(names.readable() && old(names).valid() && active.ready() && (*old(used) ==> *used)),
                verus_proof_expr!(active.binding == env.binding && active.mode == 0
                    && active.prior == if branch == 2 { None } else { original@ }),
                verus_proof_expr!(count == old(names).values.len() && count <= names.values.len()),
                verus_proof_expr!(names.keys@.take(count as int) == old(names).keys@),
                verus_proof_expr!(names.values@.take(count as int) == old(names).values@),
                verus_proof_expr!(if names.values.len() == count {
                    names.order@ == old(names).order@ && saved.len() == 0
                } else { saved@ == old(names).order@ }),
                verus_proof_expr!(local_rows(old(self).tokens@,old(self).position as int,old(names).snapshot(),
                    log@,names.snapshot(),self.position as int,env.binding)),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases(self.tokens.len());
            #[cfg(verus_keep_ghost)]
            let entry: Ghost<Cursor<'a>> = verus_exec_expr!(Ghost(*self));
            let ts = self.tokens;
            let code = statement(body_mark(ts, 0), branch);
            let prepare = generated_validation::omega_block_names([
                code[0],count as u64,names.values.len() as u64,0,
            ]).1[0];
            if prepare == 1 { saved.extend_from_slice(&names.order); }
            #[cfg(verus_keep_ghost)]
            let prior: Ghost<Symbols<Value>> = verus_exec_expr!(Ghost(*names));
            #[cfg(verus_keep_ghost)]
            let mut fault = verus_exec_expr!(Ghost(None));
            let result = self.read_statement(names,host,used,code,active,
                #[cfg(verus_keep_ghost)] branch,
                #[cfg(verus_keep_ghost)] original,
                #[cfg(verus_keep_ghost)] log,
                #[cfg(verus_keep_ghost)] &mut fault);
            let reply = match &result { Ok(None) => 1, Ok(Some(_)) => 2, Err(_) => 3 };
            let action = generated_validation::omega_block_names([
                code[0],count as u64,names.values.len() as u64,reply,
            ]).1[0];
            #[cfg(verus_keep_ghost)]
            proof! {
                if result.is_ok() {
                    suffix_step(*old(self), entry@, *self);
                    type_suffix(*old(self), entry@, *self);
                    let i = entry@.position - old(self).position;
                    let ts = entry@.tokens;
                    let all = old(self).tokens;
                    let j = log@.last().1 - entry@.position;
                    assert(ts[0] == all[i]);
                    assert(ts[j] == all[i+j]);
                    if reply == 1 {
                        assert(ts[1] == all[i+1]);
                        assert(ts[2] == all[i+2]);
                        assert(names.values.len() == prior@.values.len() + 1);
                        assert(saved@ == old(names).order@);
                        assert(log@.last().2 == prior@);
                        assert(ext_equal(names.keys@.take(count as int),prior@.keys@.take(count as int)));
                        assert(ext_equal(names.values@.take(count as int),prior@.values@.take(count as int)));
                        extend_locals(all@,old(self).position as int,*old(names),log@,
                            *names,self.position as int,env.binding);
                    } else {
                        let (start,end,_,_) = log@.last();
                        lift_return(*old(self),entry@,branch,start as int,end as int,self.position as int);
                    }
                }
            }
            if action >= 2 {
                if action == 3 {
                    names.keys.truncate(count);
                    names.values.truncate(count);
                    names.order = saved;
                }
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(names.keys@ == old(names).keys@);
                    assert(names.values@ == old(names).values@);
                    assert(names.order@ == old(names).order@);
                    names.same_index(*old(names));
                }
                return match result {
                    Ok(Some(value)) => Ok(value),
                    Err(error) => Err(error),
                    _ => unreachable!(),
                };
            }
        }
    }
}

pub(crate) struct Procedure {
    pub(crate) code: [u64; 35],
    pub(crate) at: usize,
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires at <= 32, before[0] <= 4096, before[1] <= 4096,
    ensures {
        let stream = if split <= at { 1int } else { 0 };
        let other = 1 - stream;
        let observed = if op < 40 { after[stream] == before[stream] + 1 }
            else if (stream == 0 && op == 46) || (stream == 1 && op == 44) {
                after[stream] == before[stream]
            } else { before[stream] < after[stream] };
        r == if after[other] == before[other] && observed { Some((at+1) as usize) } else { None }
    },
))]
pub(crate) fn procedure_receipt(at: usize, split: usize, op: u64, before: [usize;2], after: [usize;2])
    -> Option<usize>
{
    let [accept,next] = generated_procedure::omega_procedure_commit([
        at as u64,split as u64,op,before[0] as u64,before[1] as u64,after[0] as u64,after[1] as u64,
    ]).1;
    if accept == 1 { Some(next as usize) } else { None }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Phase {
    Matched,
    Block(u64, ReadPlan),
    Bind,
    Countdown,
    BadCountdown,
    Clause(ReadPlan),
    Finish,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct ReadPlan {
    pub calls: bool,
    pub mode: u64,
    pub detached: bool,
    pub views: bool,
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires read.mode <= 4,
    ensures r.0 == (read.mode == 0), r.1 == read.detached,
        r.2 == (read.views && !read.detached),
        r.3 == (if read.detached { 2u64 } else { 0 }),
))]
fn clause_scope(read: ReadPlan) -> (bool,bool,bool,u64) {
    let (_, [protect,detach,cache,finish]) = generated_statement::omega_clause_scope([
        read.mode,read.detached as u64,read.views as u64,
    ]);
    (protect == 1,detach == 1,cache == 1,finish)
}

#[cfg(verus_keep_ghost)]
verus! {
    pub(crate) closed spec fn predicate_read() -> ReadPlan {
        ReadPlan { calls: false, mode: 0, detached: false, views: false }
    }
    pub(crate) closed spec fn block_read(branch: u64) -> ReadPlan {
        ReadPlan { calls: branch != 2, mode: 0, detached: branch == 2, views: false }
    }
    pub(crate) closed spec fn equality_clause(single: bool) -> ReadPlan {
        ReadPlan { calls: single, mode: if single { 2 } else { 3 }, detached: false, views: true }
    }
    pub(crate) closed spec fn complement_clause() -> ReadPlan {
        ReadPlan { calls: false, mode: 4, detached: false, views: false }
    }
    pub(crate) closed spec fn fallback_clause() -> ReadPlan {
        ReadPlan { calls: false, mode: 1, detached: true, views: false }
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    impl Procedure {
        pub closed spec fn valid(&self) -> bool {
            &&& 2 <= self.at <= self.code[0] <= 32
            &&& 2 <= self.code[1] <= self.code[0]
            &&& forall|i:int| 2 <= i < self.code[0] ==> {
                let op = #[trigger] self.code[i];
                ||| 1 <= op <= 33
                ||| 40 <= op <= if i < self.code[1] { 46int } else { 44 }
            }
        }
    }

    pub(crate) closed spec fn operation(post: bool, op: u64) -> Phase {
        if op < 40 { Phase::Matched }
        else if post {
            match op {
                40 => Phase::Clause(equality_clause(true)),
                41 => Phase::Clause(equality_clause(false)),
                42 => Phase::Clause(complement_clause()),
                43 => Phase::Clause(fallback_clause()),
                _ => Phase::Finish,
            }
        } else {
            match op {
                40 => Phase::Clause(predicate_read()),
                41 => Phase::Block(1,block_read(1)),
                42 => Phase::Block(2,block_read(2)),
                43 => Phase::Block(0,block_read(0)),
                44 => Phase::Countdown,
                45 => Phase::BadCountdown,
                _ => Phase::Bind,
            }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires look <= 33,
    ensures r.valid(), r.body_shape(), r.at == 2, r.code[32] == (if look == 14 { 0int } else { 1 }),
        r.code[34] == 0,
        look == 14 ==> r.code[0] == 3 && r.code[1] == 3 &&
            r.code[2] == (if !pair && !reg && same && inputs == 1 { 44int } else { 45 }),
        look != 14 && pair ==> ext_equal(r.code, [32u64,11,11,40,12,41,13,12,42,10,46,
            22,23,24,25,17,6,26,41,22,23,24,25,17,7,26,5,42,9,29,43,44,1,2,0]),
        look != 14 && !pair ==> r.code@.take(7) == seq![7u64,4,43,46,22,40,44],
))]
pub(crate) fn procedure(look: u64, pair: bool, inputs: usize, reg: bool, same: bool) -> Procedure {
    let (_, code) = generated_procedure::omega_procedure(
        [look, pair as u64, inputs as u64, reg as u64, same as u64]);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|i:int| 2 <= i < code[0] implies {
            let op = #[trigger] code[i];
            ||| 1 <= op <= 33
            ||| 40 <= op <= if i < code[1] { 46int } else { 44 }
        } by {
            assert(2 <= i < 32);
        }
        if look != 14 && !pair {
            assert(ext_equal(code@.take(7), seq![7u64,4,43,46,22,40,44]));
        }
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal(Procedure::body_code);
        if look != 14 && !pair { assert(ext_equal(code@.take(4),seq![7u64,4,43,46])); }
        if look != 14 && pair { assert(ext_equal(code@.take(11),seq![32u64,11,11,40,12,41,13,12,42,10,46])); }
    }
    Procedure { code, at: code[33] as usize }
}

impl Procedure {
    // A failed fixed token leaves the schedule and both cursors on the mismatch.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).valid(), well_marked(*old(body)), well_marked(*old(post)),
        ensures final(self).valid(), final(self).code == old(self).code,
            final(body).position + final(body).tokens.len() <= 4096,
            final(post).position + final(post).tokens.len() <= 4096,
            r == Ok(None) <==> old(self).at == old(self).code[0],
            final(self).at == old(self).at + if r == Ok(Some(Phase::Matched)) { 1int } else { 0 },
            old(self).at == old(self).code[0] ==>
                *final(body) == *old(body) && *final(post) == *old(post),
            old(self).at < old(self).code[0] ==> {
                let saved = old(self).at >= old(self).code[1];
                let op = old(self).code[old(self).at as int];
                let before = if saved { *old(post) } else { *old(body) };
                let after = if saved { *final(post) } else { *final(body) };
                let ok = op >= 40 || (before.tokens.len() > 0 && before.tokens[0].body == op);
                &&& if saved { *final(body) == *old(body) } else { *final(post) == *old(post) }
                &&& r.is_ok() == ok
                &&& ok ==> r == Ok(Some(operation(saved, op)))
                &&& !ok ==> r == Err((op, if before.tokens.len() > 0 { before.tokens[0].raw } else { "" }))
                &&& if ok && op < 40 {
                    after.position == before.position + 1 && after.tokens@ == before.tokens@.skip(1)
                } else { after == before }
            },
    ))]
    pub(crate) fn next<'a>(&mut self, body: &mut Cursor<'a>, post: &mut Cursor<'a>)
        -> Result<Option<Phase>, (u64, &'a str)>
    {
        let op = self.code[self.at];
        let [event, saved] = procedure_instruction(
            (self.at,self.code[0] as usize,self.code[1] as usize),op,
            (body.tokens,0),(post.tokens,0));
        let before = [body.position,post.position];
        let c = if saved == 1 { &mut *post } else { &mut *body };
        match event {
            0 => Ok(None),
            1 => Err((op, source_spelling(c.tokens,0))),
            2 => {
                c.take(1, Slot::Span).unwrap();
                self.at = procedure_receipt(self.at,self.code[1] as usize,op,
                    before,[body.position,post.position]).unwrap();
                Ok(Some(Phase::Matched))
            }
            request => Ok(Some(branch(saved == 1, request))),
        }
    }

    // A semantic read leaves the instruction pending until its caller
    // supplies the two source positions observed before and after that read.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires old(self).valid(), old(self).at < old(self).code[0],
            old(self).code[old(self).at as int] >= 40,
            before[0] <= 4096, before[1] <= 4096,
            if old(self).at < old(self).code[1] {
                post.position == before[1] &&
                    (if old(self).code[old(self).at as int] == 46 { body.position == before[0] }
                     else { before[0] < body.position })
            } else {
                body.position == before[0] &&
                    (if old(self).code[old(self).at as int] == 44 { post.position == before[1] }
                     else { before[1] < post.position })
            },
        ensures final(self).valid(), final(self).code == old(self).code, final(self).at == old(self).at + 1,
    ))]
    pub(crate) fn accept(&mut self, before: [usize;2], body: Cursor<'_>, post: Cursor<'_>) {
        self.at = procedure_receipt(self.at,self.code[1] as usize,self.code[self.at],
            before,[body.position,post.position]).unwrap();
    }
}

// Only accepted requests enter the trace. The body reader supplies the
// actual width and number of nodes in the selected environment.
#[cfg(verus_keep_ghost)]
verus! {
    impl Procedure {
        pub closed spec fn body_prefix(&self, h: Seq<(Phase,Option<Conditions>,Option<Value>,usize)>,
            prefix: usize, ret: Type, guard: &Conditions, end: usize,
            main: &Option<Value>, other: &Option<Value>) -> bool {
            let guard = *guard;
            let main = *main;
            let other = *other;
            let pair = self.code[1] == 11;
            let guarded = pair && self.at > 3;
            let read = if pair { self.at > 5 } else { self.at > 2 };
            let detached = pair && self.at > 8;
            let j = if pair { 1int } else { 0 };
            &&& h.len() == (if detached { 3int } else if read { j+1 } else if guarded { 1 } else { 0 })
            &&& if guarded { h[0].0 == Phase::Clause(predicate_read()) && h[0].1 == Some(guard) && h[0].3 == end && end >= prefix }
                else { guard.len() == 0 && end == prefix }
            &&& main.is_some() == read
            &&& read ==> h[j].0 == Phase::Block(j as u64,block_read(j as u64)) && h[j].2 == main && main.unwrap().bits <= 4096
            &&& other.is_some() == detached
            &&& detached ==> h[2].0 == Phase::Block(2,block_read(2)) && h[2].3 == 0 && h[2].2.is_some()
                && output_words(h[2].2.unwrap(),ret,other.unwrap()) && all_available(other.unwrap().lanes@)
        }

        pub closed spec fn body_shape(&self) -> bool {
            self.code[1] > 2 && Self::body_code(self.code@)
        }

        #[verifier::opaque]
        spec fn body_code(code: Seq<u64>) -> bool {
            ||| code[1] == 3 && code[0] == 3 && 44 <= code[2] <= 45
            ||| code.take(4) == seq![7u64,4,43,46]
            ||| code.take(11) == seq![32u64,11,11,40,12,41,13,12,42,10,46]
        }

        // Decode the current request once, separately from the reader's state.
        proof fn body_action(&self)
            requires self.valid(), self.body_shape(), self.at < self.code[1],
            ensures ({
                let action = operation(false, self.code[self.at as int]);
                let i = self.at;
                match self.code[1] {
                    3 => i == 2 && (action == Phase::BadCountdown ||
                        (action == Phase::Countdown && self.code[2] == 44)),
                    4 => action == if i == 2 { Phase::Block(0,block_read(0)) } else { Phase::Bind },
                    11 => action == match i {
                        3 => Phase::Clause(predicate_read()),
                        5 => Phase::Block(1,block_read(1)),
                        8 => Phase::Block(2,block_read(2)),
                        10 => Phase::Bind,
                        _ => Phase::Matched,
                    },
                    _ => false,
                }
            }),
        {
            reveal(Procedure::body_code);
        }
    }
}

pub(crate) trait Diagnostics: Copy {
    fn scan_error(e: ScanError) -> String;
    fn stream_error(e: StreamError<'_>) -> String;
    fn body_error(before: &Cursor<'_>, after: &Cursor<'_>, error: DefinitionError<'_>,
        key: &str, width: Option<u64>) -> String;
    fn export_error(reason: ExportError, key: &str, name: &[u8]) -> String;
    fn full(at: Full, token: usize) -> String;
    fn block_error(at: &Cursor<'_>, e: StatementError<'_>) -> String;
    fn clause_error(at: &Cursor<'_>, e: ClauseError<'_>) -> String;
}

// Own the ordered nodes from the first premise through assembly. A detached
// clause uses fresh nodes, but contributes to the same ordered checks.
struct NodeStore<D> {
    diag: D,
    base: usize,
    ordered: Vec<Node>,
    index: NodeIndex,
    body_len: usize,
    words: WordCache,
    projections: Projections,
    checks: Checks,
    token: usize,
    retry: bool,
    #[cfg(verus_keep_ghost)]
    frozen: Ghost<Seq<Node>>,
    #[cfg(verus_keep_ghost)]
    log: Ghost<Requests>,
}

#[cfg(verus_keep_ghost)]
verus! {
    struct Requests {
        bindings: Seq<(Node,Option<u16>,Atom)>,
        limits: Seq<(int,Atom,WordLimit)>,
        equations: Seq<((Atom,Atom),bool,(Atom,Atom))>,
        failure: Option<String>,
        sent: Seq<Node>,
        returned: Seq<Atom>,
        submitted: Seq<CallBound>,
    }

    spec fn fresh_requests() -> Requests {
        Requests { bindings: Seq::empty(), limits: Seq::empty(), equations: Seq::empty(),
            failure: None, sent: Seq::empty(), returned: Seq::empty(), submitted: Seq::empty() }
    }

    impl<D: Diagnostics> NodeStore<D> {
        pub(crate) closed spec fn sequence(&self) -> Seq<Node> { self.ordered@ }
        pub(crate) closed spec fn ledger(&self) -> Checks { self.checks }
    }

    impl<D: Diagnostics> WordTrace for NodeStore<D> {
        closed spec fn coherent(&self) -> bool {
            &&& ssa_indexed(&self.index,self.ordered@)
            &&& self.base + self.ordered.len() <= 4096
            &&& self.body_len <= self.ordered.len()
            &&& self.checks.valid() && self.words.aligned(self.ordered@.take(self.body_len as int))
            &&& self.frozen@.len() <= self.ordered.len()
            &&& self.frozen@ == self.ordered@.take(self.frozen@.len() as int)
            &&& self.words is Off || self.frozen@.len() <= self.body_len
        }
        closed spec fn pinned(&self) -> (Seq<Node>,usize,usize) { (self.frozen@,self.body_len,self.base) }
        closed spec fn bindings(&self) -> Seq<(Node,Option<u16>,Atom)> { self.log@.bindings }
        closed spec fn limits(&self) -> Seq<(int,Atom,WordLimit)> { self.log@.limits }
        closed spec fn equations(&self) -> Seq<((Atom,Atom),bool,(Atom,Atom))> { self.log@.equations }
        closed spec fn failure(&self) -> Option<String> { self.log@.failure }
    }

    impl<D: Diagnostics> CallTrace for NodeStore<D> {
        closed spec fn sent(&self) -> Seq<Node> { self.log@.sent }
        closed spec fn returned(&self) -> Seq<Atom> { self.log@.returned }
        closed spec fn submitted(&self) -> Seq<CallBound> { self.log@.submitted }
    }

    impl<D: Diagnostics> EvalTrace for NodeStore<D> {
        closed spec fn index_at_request(&self) -> NodeIndex { self.index }
        closed spec fn views_at_request(&self) -> Projections { self.projections }
        closed spec fn retrying(&self) -> bool { self.retry }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires origin.1 <= 4096,
    ensures r.coherent(), r.base == origin.1, r.ordered.len() == 0, r.body_len == 0, r.checks.reasons.len() == 0,
))]
fn node_store<D: Diagnostics>(origin: (D,usize)) -> NodeStore<D> {
    let (diag,base) = origin;
    let store = NodeStore { diag, base, ordered: Vec::new(), index: node_index(), body_len: 0,
        words: WordCache::Off, projections: projections(), checks: empty_checks(),
        token: 0, retry: false,
        #[cfg(verus_keep_ghost)]
        frozen: verus_exec_expr!(Ghost(Seq::empty())),
        #[cfg(verus_keep_ghost)]
        log: verus_exec_expr!(Ghost(fresh_requests())),
    };
    #[cfg(verus_keep_ghost)]
    proof! { assert(ext_equal(store.frozen@,store.ordered@.take(0))); }
    store
}

impl<D: Diagnostics> NodeStore<D> {

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.coherent(),
        ensures r@ == self.ordered@, r.len() <= 4096,
    ))]
    fn predicate_nodes(&self) -> &[Node] { &self.ordered }

    // A premise protects all earlier predicates. The success contract can
    // discard its own scratch additions only above the sealed body.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires old(self).coherent(),
        ensures final(self).coherent(), final(self).base == old(self).base, final(self).ordered == old(self).ordered,
            final(self).checks == old(self).checks, final(self).words is Off,
            final(self).frozen@ == old(self).ordered@,
            final(self).body_len == if seal { old(self).ordered.len() } else { old(self).body_len },
    ))]
    fn protect(&mut self, seal: bool) {
        #[cfg(verus_keep_ghost)]
        proof! { assert(ext_equal(self.ordered@,self.ordered@.take(self.ordered.len() as int))); }
        self.words = WordCache::Off;
        if seal { self.body_len = self.ordered.len(); }
        #[cfg(verus_keep_ghost)]
        { self.frozen = verus_exec_expr!(Ghost(self.ordered@)); }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).coherent(),
            views && !detach ==> old(self).frozen@.len() <= old(self).body_len,
        ensures final(self).coherent(), final(self).checks == old(self).checks,
            r.is_some() == detach,
            match r {
                None => final(self).pinned() == old(self).pinned() && final(self).ordered == old(self).ordered
                    && final(self).words == if views { WordCache::Pending } else { WordCache::Off },
                Some(saved) => saved.coherent() && saved.pinned() == old(self).pinned()
                    && saved.ordered == old(self).ordered && final(self).ordered.len() == 0,
            },
    ))]
    fn enter(&mut self, detach: bool, views: bool) -> Option<Self> {
        if detach {
            let mut saved = node_store((self.diag,self.base));
            std::mem::swap(self,&mut saved);
            std::mem::swap(&mut saved.checks,&mut self.checks);
            Some(saved)
        } else {
            self.words = if views { WordCache::Pending } else { WordCache::Off };
            None
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).coherent(), finish <= 2,
            saved.is_some() == (finish == 2), saved.is_some() ==> saved.unwrap().coherent(),
        ensures r == old(self).ordered.len(), final(self).coherent(), final(self).checks == old(self).checks,
            final(self).ordered == saved.unwrap_or(*old(self)).ordered,
            final(self).pinned() == if finish == 1 { (old(self).ordered@,r,old(self).base) }
                else { saved.unwrap_or(*old(self)).pinned() },
    ))]
    fn leave(&mut self, finish: u64, saved: Option<Self>) -> usize {
        let n = self.ordered.len();
        match finish {
            1 => self.protect(true),
            2 => {
                let mut prior = saved.unwrap();
                std::mem::swap(&mut self.checks,&mut prior.checks);
                *self = prior;
            }
            _ => {}
        }
        n
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).coherent(), match width { Some(b) => b <= 4096, None => true },
        ensures final(self).coherent(), final(self).pinned() == old(self).pinned(),
            final(self).log == old(self).log,
            retry && old(self).projections.available(&old(self).index,node) ==>
                r.is_ok() && old(self).projections.first(&old(self).index,node,r.unwrap())
                && final(self).sequence() == old(self).sequence() && final(self).ledger() == old(self).ledger(),
            final(self).retry == old(self).retry,
            final(self).ordered@ == old(self).ordered@ || final(self).ordered@ == old(self).ordered@.push(node),
    ))]
    fn record(&mut self, node: Node, retry: bool, width: Option<u16>) -> Result<Atom, String> {
        let r = self.index.bind_checked(&mut self.ordered,node,self.base,self.body_len,
            &mut self.words,&self.projections,retry,width,&mut self.checks);
        #[cfg(verus_keep_ghost)]
        proof! { assert(ext_equal(self.frozen@,self.ordered@.take(self.frozen@.len() as int))); }
        match r {
            Ok(a) => Ok(a),
            Err(e) => Err(D::full(e,self.token)),
        }
    }
}

impl<D: Diagnostics> WordHost for NodeStore<D> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures final(self).sequence() == old(self).sequence() || final(self).sequence() == old(self).sequence().push(node),
            final(self).retrying() == old(self).retrying(),
            old(self).retrying() && old(self).views_at_request().available(&old(self).index_at_request(),node) ==>
                r.is_ok() && old(self).views_at_request().first(&old(self).index_at_request(),node,r.unwrap())
                && final(self).sequence() == old(self).sequence() && final(self).ledger() == old(self).ledger(),
    ))]
    fn bind(&mut self, node: Node, width: Option<u16>) -> Result<Atom,String> {
        let retry = self.retry;
        let r = self.record(node,retry,width);
        #[cfg(verus_keep_ghost)]
        { self.log = verus_exec_expr!(Ghost(match &r {
            Ok(a) => Requests { bindings: self.bindings().push((node,width,*a)), ..self.log@ },
            Err(e) => Requests { failure: Some(*e), ..self.log@ },
        })); }
        r
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures local_recorded(&old(self).ledger(),&final(self).ledger(),Local::Word(value,limit),r.is_ok()),
            final(self).sequence() == old(self).sequence(),
    ))]
    fn check(&mut self, value: Atom, limit: WordLimit) -> Result<(),String> {
        if !apply_local(&mut self.checks,Local::Word(value,limit)) {
            let e = D::full(Full::Bounds,self.token);
            #[cfg(verus_keep_ghost)]
            { self.log = verus_exec_expr!(Ghost(Requests { failure: Some(e), ..self.log@ })); }
            return Err(e);
        }
        #[cfg(verus_keep_ghost)]
        { self.log = verus_exec_expr!(Ghost(Requests {
            limits: self.limits().push((self.bindings().len() as int,value,limit)), ..self.log@
        })); }
        Ok(())
    }
}

impl<D: Diagnostics> CallHost for NodeStore<D> {
    #[cfg_attr(verus_keep_ghost, verus_spec(
        ensures final(self).sequence() == old(self).sequence() || final(self).sequence() == old(self).sequence().push(node),
    ))]
    fn intern(&mut self, node: Node) -> Result<Atom,InlineError> {
        match self.record(node,false,None) {
            Ok(a) => {
                #[cfg(verus_keep_ghost)]
                { self.log = verus_exec_expr!(Ghost(Requests { sent: self.sent().push(node),
                    returned: self.returned().push(a), ..self.log@ })); }
                Ok(a)
            }
            Err(e) => Err(InlineError::Host(e)),
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures local_recorded(&old(self).ledger(),&final(self).ledger(),Local::Call(b),r.is_ok()),
            final(self).sequence() == old(self).sequence(),
    ))]
    fn submit(&mut self, b: CallBound) -> Result<(),InlineError> {
        if !apply_local(&mut self.checks,Local::Call(b)) {
            return Err(InlineError::Host(D::full(Full::Bounds,self.token)));
        }
        #[cfg(verus_keep_ghost)]
        { self.log = verus_exec_expr!(Ghost(Requests { submitted: self.submitted().push(b), ..self.log@ })); }
        Ok(())
    }
}

impl<D: Diagnostics> RelationHost for NodeStore<D> {
    #[cfg_attr(verus_keep_ghost, verus_spec(
        ensures final(self).ledger() == old(self).ledger(),
            final(self).sequence() == old(self).sequence()
                || (sum && final(self).sequence() == old(self).sequence().take(old(self).pinned().1 as int)),
    ))]
    fn equation(&mut self, pair: (Atom,Atom), sum: bool) -> (Atom,Atom) {
        let r = self.index.equation(&mut self.ordered,self.body_len,
            &mut self.words,&self.projections,self.checks.prefix,pair,sum);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|i:int| 0 <= i < self.ordered.len() implies
                self.ordered@[i].has_key(self.index.entries()[i].0) && self.index.entries()[i].1 == i by {
                assert(self.ordered@[i] == old(self).ordered@[i]);
                assert(self.index.entries()[i] == old(self).index.entries()[i]);
            }
            assert(ext_equal(self.frozen@,self.ordered@.take(self.frozen@.len() as int)));
        }
        #[cfg(verus_keep_ghost)]
        { self.log = verus_exec_expr!(Ghost(Requests {
            equations: self.equations().push((pair,sum,r)), ..self.log@
        })); }
        r
    }
}

impl<D: Diagnostics> EvalHost for NodeStore<D> {
    #[cfg_attr(verus_keep_ghost, verus_spec(
        ensures final(self).sequence() == old(self).sequence(), final(self).ledger() == old(self).ledger(),
    ))]
    fn begin(&mut self, token: usize) {
        self.token = token;
        self.retry = false;
        #[cfg(verus_keep_ghost)]
        { self.log = verus_exec_expr!(Ghost(fresh_requests())); }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(
        ensures final(self).sequence() == old(self).sequence(), final(self).ledger() == old(self).ledger(),
    ))]
    fn project(&mut self, condition: &Pair, out: &Pair, equal: bool, mode: u64,
        #[cfg(verus_keep_ghost)] request: Ghost<(u64,bool)>) -> Option<Vec<Atom>>
    {
        let (cached,retry) = condition.selection(out,equal,mode,self.body_len,self.ordered.len(),
            &self.index,&mut self.projections,
            #[cfg(verus_keep_ghost)] verus_exec_expr!(Ghost((request@.0,old(self).pinned().1,
                old(self).index_at_request().entries().len() as usize))));
        self.retry = retry;
        cached
    }
}

impl<D: Diagnostics> ClauseHost for NodeStore<D> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == self.sequence().len(),))]
    fn node_count(&self) -> usize { self.ordered.len() }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r == old(self).pinned().1, final(self).sequence() == old(self).sequence(), final(self).ledger() == old(self).ledger(),
    ))]
    fn begin_relation(&mut self, end: usize) -> usize {
        self.begin(end);
        self.body_len
    }
}

struct BodyRead<'s,H> {
    names: Symbols<Value>,
    env: EvalScope<'s>,
    store: NodeStore<H>,
    #[cfg(verus_keep_ghost)]
    steps: Ghost<Seq<(Phase, Option<Conditions>, Option<Value>, usize)>>,
    #[cfg(verus_keep_ghost)]
    reads: Ghost<Seq<(ReadPlan,Symbols<Value>,Conditions,Conditions,usize)>>,
}

impl<'s,H: Diagnostics> BodyRead<'s,H> {
    // Preconditions and the branch guard use the same generated policy.
    // Read them before adding locals or publishing a result.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).store.coherent(), well_marked(*old(at)), marked_types(*old(at)), old(self).names.readable(),
            old(self).env.ready(), request == predicate_read(),
        ensures r.is_ok() ==> {
            let after = final(self).store.ordered@;
            let before = old(self).store.ordered@;
            &&& r.unwrap().predicate() && r.unwrap().names@ == old(self).names
            &&& final(self).store.coherent() && final(self).store.base == old(self).store.base
            &&& suffix_of(*old(at),*final(at)) && old(at).position < final(at).position
            &&& final(self).names == old(self).names && final(self).env == old(self).env
            &&& final(self).reads@ == old(self).reads@ && final(self).steps@ == old(self).steps@
            &&& before.len() <= after.len() && after.take(before.len() as int) == before
        },
    ))]
    fn predicate<'a>(&mut self, at: &mut Cursor<'a>, used: &mut bool, request: ReadPlan)
        -> Result<ClauseRows,String>
    {
        let (rows,_) = read_conditions(&mut self.store,at,&self.names,self.env,request,&[],used)?;
        Ok(rows)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires well_marked(*old(at)), marked_types(*old(at)), names.readable(),
        env.ready(), request.mode <= 4, request.detached ==> !request.views,
        request.mode == 0 ==> !request.views && !request.detached,
        old(store).coherent(), request.views ==> old(store).frozen@.len() <= old(store).body_len,
    ensures r.is_ok() ==> {
        let rows = r.unwrap().0;
        &&& final(store).coherent()
        &&& final(store).pinned() == if request.mode == 0 {
            (old(store).ordered@,old(store).body_len,old(store).base)
        } else { old(store).pinned() }
        &&& if request.detached { final(store).ordered == old(store).ordered }
            else { r.unwrap().1 == final(store).ordered.len() }
        &&& suffix_of(*old(at),*final(at)) && old(at).position < final(at).position
        &&& rows.names@ == *names && (request.mode == 0 ==> rows.predicate())
    },
))]
fn read_conditions<'a,'s,H: Diagnostics>(store: &mut NodeStore<H>, at: &mut Cursor<'a>, names: &Symbols<Value>,
    env: EvalScope<'s>, request: ReadPlan, guard: &[(Atom,Atom)], used: &mut bool)
    -> Result<(ClauseRows,usize),String> where 'a: 's
{
    let scope = OperandScope {
        names, lane: None, env: env.for_read(request),
        #[cfg(verus_keep_ghost)]
        expected: verus_exec_expr!(Ghost((if request.calls { env.prior } else { None },request.mode))),
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        names.readable_bindings();
        assert(scope.env.mode == request.mode && scope.env.width == env.width);
        assert(scope.env.prior == if request.calls { env.prior } else { None });
    }
    let (protect,detach,views,finish) = clause_scope(request);
    if protect { store.protect(false); }
    let saved = store.enter(detach,views);
    store.begin(at.position);
    match at.clauses(store,used,scope,guard) {
        Ok(rows) => Ok((rows,store.leave(finish,saved))),
        Err(e) => Err(H::clause_error(at,e)),
    }
}

enum Prepared {
    Countdown,
    Bind(Procedure, Conditions, usize, Value, Option<Value>, usize),
}

struct BlockEffect {
    finish: u64,
    detached: bool,
    slot: usize,
    other: usize,
    shape: bool,
    checked: usize,
    retained: usize,
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires detached ==> read,
    ensures r.finish == if !read { 0int } else if detached { 2 } else { 1 },
        r.detached == detached, r.other == 1,
        r.slot == (detached as int), r.shape == (!read || detached),
        r.checked == (detached as int), r.retained == if read && !detached { 1int } else { 2 },
))]
fn block_effect(read: bool, detached: bool) -> BlockEffect {
    let [finish,slot,other,shape,checked,retained] =
        generated_procedure::omega_block_effect([read as u64,detached as u64]).1;
    BlockEffect { finish, detached: finish == 2, slot: slot as usize, other: other as usize,
        shape: shape == 1, checked: checked as usize, retained: retained as usize }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires input_type(ty), value.bits <= 4096,
    ensures if check {
        &&& r.is_ok() == (fits_output(value,ty) && (!detached || nodes == 0 && all_available(value.lanes@)))
        &&& r.is_ok() ==> output_words(value,ty,r.unwrap())
        &&& r.is_ok() && detached ==> all_available(r.unwrap().lanes@)
    } else { r == Ok(value) },
))]
fn complete_result(value: Value, ty: Type, check: bool, detached: bool, nodes: usize)
    -> Result<Value,ReturnError>
{
    if check { value.returned(ty,detached,nodes) } else { Ok(value) }
}

impl Procedure {
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.valid(), self.body_shape(), self.at == 2, input_type(ret),
            old(reader).store.coherent(),
            prefix == old(reader).store.ordered@.len(),
            forall|i:int| 0 <= i < prefix ==> predicate_node(#[trigger] old(reader).store.ordered@[i]),
            well_marked(*old(body)), marked_types(*old(body)), well_marked(*old(post)), old(reader).steps@.len() == 0,
            old(reader).names.readable(), old(reader).env.ready(), old(reader).env.mode == 0,
        ensures r.is_ok() ==> {
            let h = final(reader).steps@;
            let paired = self.code[1] == 11;
            &&& final(reader).store.coherent() && final(reader).store.base == old(reader).store.base
            &&& final(reader).names.readable() && final(reader).env == old(reader).env
            &&& final(reader).names.keys@ == old(reader).names.keys@
            &&& final(reader).names.values@ == old(reader).names.values@
            &&& final(reader).names.order@ == old(reader).names.order@
            &&& final(reader).reads@ == old(reader).reads@
            &&& *final(post) == *old(post)
            &&& suffix_of(*old(body),*final(body)) && well_marked(*final(body))
            &&& match r.unwrap() {
                Prepared::Countdown => self.code[1] == 3 && self.code[2] == 44
                    && h.len() == 0 && *final(body) == *old(body),
                Prepared::Bind(p,g,n,v,f,size) => {
                    let j = if paired { 1int } else { 0 };
                    &&& final(reader).store.ordered.len() == size
                    &&& final(body).position > old(body).position
                    &&& final(reader).store.pinned() == (final(reader).store.ordered@,size,old(reader).store.base)
                    &&& self.code[1] == if paired { 11int } else { 4 }
                    &&& p.code == self.code && p.valid() && p.at == p.code[1]
                    &&& h.len() == if paired { 3int } else { 1 }
                    &&& h[j].0 == Phase::Block(j as u64,block_read(j as u64))
                    &&& h[j].3 == size && h[j].2.is_some() && output_words(h[j].2.unwrap(),ret,v)
                    &&& if paired {
                        &&& h[0].0 == Phase::Clause(predicate_read()) && Some(g) == h[0].1 && n == h[0].3 && n >= prefix
                        &&& h[2].0 == Phase::Block(2,block_read(2)) && h[2].3 == 0
                        &&& f.is_some() && all_available(f.unwrap().lanes@)
                        &&& h[2].2.is_some() && output_words(h[2].2.unwrap(),ret,f.unwrap())
                    } else { g.len() == 0 && n == prefix && f.is_none() }
                },
            }
        },
    ))]
    fn prepare<'a,H: Diagnostics>(self, body: &mut Cursor<'a>, post: &mut Cursor<'a>,
        ret: Type, prefix: usize, reader: &mut BodyRead<'_,H>, used: &mut bool) -> Result<Prepared,ContractError<'a>>
    {
        use ContractError::*;
        let mut guard = Vec::new();
        let mut end = prefix;
        let mut results: [Option<Value>;2] = [None,None];
        let mut size: usize = 0;
        let mut plan = Procedure { code: self.code, at: self.at };
        loop {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                verus_proof_expr!(plan.code == self.code && plan.valid() && plan.body_shape() && plan.at < plan.code[1]),
                verus_proof_expr!(reader.store.coherent() && reader.store.base == old(reader).store.base && (results[0].is_some() ==>
                    reader.store.ordered.len() == size && reader.store.pinned() == (reader.store.ordered@,size,reader.store.base))),
                verus_proof_expr!(reader.names.readable() && reader.names.keys@ == old(reader).names.keys@
                    && reader.names.values@ == old(reader).names.values@ && reader.names.order@ == old(reader).names.order@),
                verus_proof_expr!(reader.env == old(reader).env && reader.env.ready() && reader.env.mode == 0
                    && reader.reads@ == old(reader).reads@),
                verus_proof_expr!(input_type(ret) && *post == *old(post) && well_marked(*post)),
                verus_proof_expr!(well_marked(*old(body)) && marked_types(*old(body)) && well_marked(*body) && suffix_of(*old(body),*body)),
                verus_proof_expr!(plan.at == 2 ==> *body == *old(body)),
                verus_proof_expr!(results[0].is_some() ==> reader.steps@[if self.code[1] == 11 { 1int } else { 0 }].3 == size),
                verus_proof_expr!(plan.body_prefix(reader.steps@,prefix,ret,&guard,end,&results[0],&results[1])),
                verus_proof_expr!(reader.steps@.len() == 0 ==> reader.store.ordered@ == old(reader).store.ordered@),
                verus_proof_expr!(reader.steps@.len() > 0 ==> body.position > old(body).position),
                verus_proof_expr!(prefix == old(reader).store.ordered@.len()),
                verus_proof_expr!(forall|i:int| 0 <= i < prefix ==> predicate_node(#[trigger] old(reader).store.ordered@[i])),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases(32 - plan.at);
            let start = *body;
            let before = [body.position,post.position];
            #[cfg(verus_keep_ghost)]
            proof! { plan.body_action(); }
            let phase = match plan.next(body,post) {
                Ok(Some(p)) => p,
                Ok(None) => return Err(Return(ReturnError::Suffix)),
                Err((code,raw)) => return Err(Mark(code,raw)),
            };
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(suffix_of(start,*body));
                suffix_step(*old(body),start,*body);
                type_suffix(*old(body),start,*body);
            }
            match phase {
                Phase::Matched => continue,
                Phase::Clause(request) => {
                    let rows = match reader.predicate(body,used,request) {
                        Ok(g) => g,
                        Err(e) => return Err(Host(e)),
                    };
                    let nodes = reader.store.predicate_nodes();
                    #[cfg(verus_keep_ghost)]
                    { reader.steps = verus_exec_expr!(Ghost(reader.steps@.push(
                        (phase,Some(rows.bounds()),None,nodes.len())))); }
                    guard = rows.ordered;
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        assert forall|i:int| 0 <= i < prefix implies predicate_node(#[trigger] nodes@[i]) by {
                            assert(nodes@[i] == old(reader).store.ordered@[i]);
                        }
                    }
                    end = match predicate_end(nodes,prefix,true) {
                        Ok(n) => n,
                        Err(_) => return Err(Return(ReturnError::GuardArithmetic)),
                    };
                }
                Phase::Block(form,request) => {
                    let effect = block_effect(true,request.detached);
                    let saved = reader.store.enter(effect.detached,false);
                    #[cfg(verus_keep_ghost)]
                    let mut source = verus_exec_expr!(Ghost(Seq::empty()));
                    let v = match body.read_block(&mut reader.names,&mut reader.store,used,form,request,reader.env,
                        #[cfg(verus_keep_ghost)] verus_exec_expr!(Ghost(reader.env.prior)),
                        #[cfg(verus_keep_ghost)] &mut source) {
                        Ok(v) => v,
                        Err(e) => return Err(Host(H::block_error(body,e))),
                    };
                    #[cfg(verus_keep_ghost)]
                    proof! { assert(source@.last().3 == v); }
                    let n = reader.store.leave(effect.finish,saved);
                    #[cfg(verus_keep_ghost)]
                    { reader.steps = verus_exec_expr!(Ghost(reader.steps@.push(
                        (phase,None,Some(source@.last().3),n)))); }
                    let counts = [0,n,size];
                    let value = match complete_result(v,ret,effect.shape,effect.detached,counts[effect.checked]) {
                        Ok(v) => v,
                        Err(e) => return Err(Return(e)),
                    };
                    size = counts[effect.retained];
                    results[effect.slot] = Some(value);
                }
                Phase::Countdown => return Ok(Prepared::Countdown),
                Phase::BadCountdown => return Err(Return(ReturnError::LoopShape)),
                Phase::Bind => {
                    let effect = block_effect(false,false);
                    let counts = [0,0,size];
                    let v = match complete_result(results[effect.slot].take().unwrap(),ret,
                        effect.shape,effect.detached,counts[effect.checked]) {
                        Ok(v) => v,
                        Err(e) => return Err(Return(e)),
                    };
                    plan.accept(before,*body,*post);
                    return Ok(Prepared::Bind(plan,guard,end,v,results[effect.other].take(),counts[effect.retained]));
                }
                _ => return Err(Return(ReturnError::Suffix)),
            }
            #[cfg(verus_keep_ghost)]
            proof! { suffix_step(*old(body),start,*body); }
            plan.accept(before,*body,*post);
        }
    }
}

#[derive(Debug)]
pub enum LoopError<'a> {
    Expected(u64, &'a str),
    Eof,
    Literal,
    Suffix,
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn loop_codes(post: Seq<Token<'_>>) -> [u64; 26] {
        let eq = post.len() > 2 && post[2].body == 17;
        [14u64,40,15,41,19,40,16,42,20,40,12,40,2,40,21,43,3,10,4,40,3,10,
            22,23,if eq { 17u64 } else { 18u64 },if eq { 25u64 } else { 44u64 }]
    }

    pub open spec fn loop_at(body: Seq<Token<'_>>, post: Seq<Token<'_>>, i: int,
        name: Seq<u8>, binding: Option<(&[u8], u64)>) -> Option<u64>
        recommends 0 <= i < 26
    {
        let ts = if i < 22 { body } else { post };
        let j = if i < 22 { i } else { i-22 };
        let code = loop_codes(post)[i];
        if j >= ts.len() { None }
        else if code > 40 { argument_value(ts[j].raw.spec_bytes(), binding) }
        else if (if code == 40 { ts[j].raw.spec_bytes() == name } else { ts[j].body == code }) {
            Some(0u64)
        } else { None }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures ext_equal(r@.take(26), loop_codes(post@)@),
        r[26] == if post.len() > 2 && post[2].body == 17 { 1u64 } else { 0u64 },
))]
fn countdown(post: &[Token<'_>]) -> [u64; 27] {
    let codes = generated_procedure::omega_countdown([body_mark(post, 2)]).1;
    #[cfg(verus_keep_ghost)]
    proof! { assert(ext_equal(codes@.take(26), loop_codes(post@)@)); }
    codes
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires i <= 26, code <= 44,
    ensures r.0 == 22, r.1 == (if i < 22 { 0int } else { i - 22 }),
        r.2 < 4, code > 40 ==> r.2 == code - 41,
))]
fn loop_slot(i: usize, code: u64) -> (usize, usize, usize) {
    let [split, offset, field] = generated_procedure::omega_loop_slot([i as u64, code]).1;
    (split as usize, offset as usize, field as usize)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires at <= 26, reply <= 2,
    ensures r.0 == if event <= 2 { if event == 2 { 0u64 } else { 1 } }
        else if event == 40 { if reply == 2 { 0u64 } else { 1 } }
        else if reply == 0 { 2u64 } else if reply == 1 { 3u64 } else { 0 },
        r.1 == if r.0 == 0 { at+1 } else { at as int },
))]
fn loop_receipt(at: usize, event: u64, reply: u64) -> (u64,usize) {
    let [error,next] = generated_procedure::omega_loop_reply([at as u64,event,reply]).1;
    (error,next as usize)
}

impl<'a> Cursor<'a> {
    // Validate against both original slices before committing the body cursor.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).position + old(self).tokens.len() <= 4096,
        ensures
            r.is_err() ==> *final(self) == *old(self),
            r.is_ok() == (post.len() == 4 && (forall|i: int| 0 <= i < 26 ==>
                #[trigger] loop_at(old(self).tokens@, post@, i, name.spec_bytes(), binding).is_some())),
            r.is_ok() ==> {
                let body = old(self).tokens@;
                let c = r.unwrap();
                &&& body.len() >= 22 && suffix_of(*old(self),*final(self))
                &&& final(self).position == old(self).position + 22
                &&& final(self).tokens@ == body.skip(22)
                &&& Some(c.guard) == loop_at(body, post@, 3, name.spec_bytes(), binding)
                &&& Some(c.invariant) == loop_at(body, post@, 7, name.spec_bytes(), binding)
                &&& Some(c.step) == loop_at(body, post@, 15, name.spec_bytes(), binding)
                &&& if post[2].body == 17 { c.exit == 1 }
                    else { Some(c.exit) == loop_at(body, post@, 25, name.spec_bytes(), binding) }
            },
    ))]
    pub fn read_countdown(&mut self, post: &[Token<'a>], name: &str, binding: Option<(&[u8], u64)>)
        -> Result<Countdown, LoopError<'a>>
    {
        let body = self.tokens;
        let plan = countdown(post);
        let codes = &plan[..plan.len() - 1];
        let mut values = [0, 0, 0, plan[plan.len() - 1]];
        let mut i = 0;
        loop {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                verus_proof_expr!(*self == *old(self)), verus_proof_expr!(body == self.tokens),
                verus_proof_expr!(self.position + body.len() <= 4096),
                verus_proof_expr!(codes@ == loop_codes(post@)@),
                i <= 26, verus_proof_expr!(i <= 22 ==> i <= body.len()),
                verus_proof_expr!(i >= 22 ==> body.len() >= 22 && i <= 22 + post.len()),
                verus_proof_expr!(forall|k: int| 0 <= k < i ==>
                    #[trigger] loop_at(body@, post@, k, name.spec_bytes(), binding).is_some()),
                verus_proof_expr!(i > 3 ==> Some(values[0]) == loop_at(body@, post@, 3, name.spec_bytes(), binding)),
                verus_proof_expr!(i > 7 ==> Some(values[1]) == loop_at(body@, post@, 7, name.spec_bytes(), binding)),
                verus_proof_expr!(i > 15 ==> Some(values[2]) == loop_at(body@, post@, 15, name.spec_bytes(), binding)),
                verus_proof_expr!(post.len() > 2 && post[2].body == 17 ==> values[3] == 1),
                verus_proof_expr!(i > 25 && post[2].body != 17 ==>
                    Some(values[3]) == loop_at(body@, post@, 25, name.spec_bytes(), binding)),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases((26 - i,));
            let code = if i < codes.len() { codes[i] } else { 0 };
            let (split, offset, field) = loop_slot(i, code);
            let [event, saved] = procedure_instruction(
                (i,codes.len(),split),code,(body,i),(post,offset));
            let (ts, j) = if saved == 1 { (post, offset) } else { (body, i) };
            if event == 0 {
                let [commit,absolute] = generated_procedure::omega_countdown_commit([
                    self.position as u64,post.len() as u64,
                ]).1;
                if commit == 0 { return Err(LoopError::Suffix); }
                self.tokens = &body[split..];
                self.position = absolute as usize;
                return Ok(Countdown { guard: values[0], invariant: values[1], step: values[2], exit: values[3] });
            }
            let token = source_item(ts,j,false);
            let raw = match token { Some(t) => t.raw, None => "" };
            let mut number = None;
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(i < 26);
                assert(code == loop_codes(post@)[i as int]);
                assert(ts@ == if i < 22 { body@ } else { post@ });
                assert(j == if i < 22 { i as int } else { i - 22 });
                assert(token.is_some() == (j < ts.len()));
                if token.is_some() { assert(raw == ts[j as int].raw); }
            }
            let reply = match event {
                1 | 2 => {
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        assert(code < 40 && code > 0);
                        assert(event == 2 ==> j < ts.len() && ts[j as int].body == code);
                        assert(loop_at(body@,post@,i as int,name.spec_bytes(),binding).is_some() == (event == 2));
                    }
                    0
                }
                40 => {
                    let hit = same_name(name.as_bytes(), if token.is_some() { Some(raw.as_bytes()) } else { None });
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        assert(code == 40);
                        assert(loop_at(body@,post@,i as int,name.spec_bytes(),binding).is_some() == hit);
                    }
                    lookup_reply(hit)
                }
                _ => {
                    if token.is_some() {
                        number = number_argument(raw.as_bytes(), binding);
                        #[cfg(verus_keep_ghost)]
                        proof! { assert(loop_at(body@,post@,i as int,name.spec_bytes(),binding) == number); }
                        lookup_reply(number.is_some())
                    } else {
                        #[cfg(verus_keep_ghost)]
                        proof! { assert(loop_at(body@,post@,i as int,name.spec_bytes(),binding).is_none()); }
                        0
                    }
                }
            };
            let (error,next) = loop_receipt(i,event,reply);
            #[cfg(verus_keep_ghost)]
            proof! {
                assert((error==0) == loop_at(body@,post@,i as int,name.spec_bytes(),binding).is_some());
            }
            match error {
                0 => {}
                1 => return Err(LoopError::Expected(code,raw)),
                2 => return Err(LoopError::Eof),
                _ => return Err(LoopError::Literal),
            }
            if let Some(n) = number { values[field] = n; }
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(loop_at(body@, post@, i as int, name.spec_bytes(), binding).is_some());
            }
            i = next;
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn contract_outcome(phase: u64, count: usize, expected: usize, actual: usize, nodes: usize) -> u64 {
        match phase {
            1 => if expected == actual && count > 0 { 1u64 } else { 4u64 },
            3 => if nodes == 0 { 2u64 } else { 5u64 },
            4 => if expected == actual && count == 0 { 3u64 } else { 6u64 },
            _ => 0u64,
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires phase <= 4, done <= 3,
    ensures r[0] == contract_outcome(phase,count,expected,actual,nodes),
        r[1] == if r[0] == 1 { 1u64 } else if phase == 2 { 2 } else if r[0] == 2 { 3 } else { done },
        r[2] == (if r[0] == 1 || phase == 2 { 1u64 } else { 0 }),
        r[3] == (if r[0] == 3 { if pair { 2u64 } else { 1 } } else { 0 }),
        r[4] == (if r[0] == 3 && pair { 1u64 } else { 0 }),
))]
pub(crate) fn contract_commit(phase: u64, done: u64, count: usize, expected: usize,
                             actual: usize, nodes: usize, pair: bool) -> [u64;5] {
    generated_procedure::omega_contract_commit([
        phase,done,count as u64,expected as u64,actual as u64,nodes as u64,pair as u64,
    ]).1
}

// Operand marks are the one-based positions in the generated vocabulary.

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_some() == (amount < 64 && value <= (u64::MAX >> amount)),
        r.is_some() ==> r.unwrap() == value << amount,
))]
pub fn shifted_literal(value: u64, amount: u64) -> Option<u64> {
    let [valid, count, bits] = generated_layout::omega_shift_plan([amount]).1;
    let cap = limit(bits as u16);
    #[cfg(verus_keep_ghost)]
    proof! {
        if amount < 64 {
            assert(bits as u16 as u64 == bits);
            assert(u64::MAX >> ((64u16 - bits as u16) as u16) == u64::MAX >> amount) by(bit_vector)
                requires amount < 64, bits as u128 + amount as u128 == 64;
            assert(cap == u64::MAX >> amount);
        }
    }
    if generated_layout::omega_shift_fits([value,cap,valid]).1[0] == 1 {
        Some(value << count)
    } else {
        None
    }
}


pub(crate) enum Operand<'a,'v> {
    Read,
    Fold,
    Call(&'a str, &'a [Token<'a>]),
    Whole(&'v Value),
    Word(Atom, u16),
    Dynamic(TableRead<'v>),
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == match *item {
        Operand::Read => 0u64,
        Operand::Whole(_) | Operand::Word(..) => 1u64,
        Operand::Dynamic(_) => 2u64,
        Operand::Fold => 7u64,
        Operand::Call(..) => match prepared { None => 5u64, Some(false) => 0u64, Some(true) => 2u64 },
    },
))]
fn fetch_action(item: &Operand<'_,'_>, prepared: Option<bool>) -> u64 {
    let reply = match prepared { Some(done) => done as u64, None => 2 };
    generated_operand::omega_fetch_reply([
        matches!(item,Operand::Whole(_) | Operand::Word(..)) as u64,
        matches!(item,Operand::Dynamic(_)) as u64,
        matches!(item,Operand::Fold) as u64,
        matches!(item,Operand::Call(..)) as u64,
        reply,
    ]).1[0]
}

#[derive(Debug)]
pub(crate) enum ReferenceError<'a> {
    Unbound, Scalar, Shape, Unchecked, Eof, Literal, Overflow, Projection, Close(&'a str), Range,
}

struct IndexProbe<'a,'v> {
    request: [u64;17],
    found: Option<&'v Value>,
    close: &'a str,
}

struct Visible<'v> {
    outer: &'v Symbols<Value>,
    local: Option<(&'v str,&'v Value)>,
}

impl<'v> Visible<'v> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.valid(), mark <= 20,
        ensures r.1.is_some() == (r.0 == 0 || r.0 == 4 || r.0 == 7),
        r.1.is_some() ==> self.binding(name.spec_bytes()) == Some(*r.1.unwrap()),
        r.2 == (if r.0 == 1 { 1int } else { 0 }),
        r.0 == (if axis {
            if lane { 2int } else if self.binding(name.spec_bytes()).is_some() { 7 } else { 6 }
        } else if mark == 1 { 1 }
        else if lane { if mark == 9 { 3 } else { 2 } }
        else if self.binding(name.spec_bytes()).is_none() { 5 }
        else if mark == 9 { 4 } else { 0 }),
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
    fn resolve(&self, name: &str, mark: u64, axis: bool, lane: bool) -> (u64,Option<&'v Value>,usize) {
        let mut request = [mark,axis as u64,lane as u64,0,0];
        let mut outer: Option<&'v Value> = None;
        #[cfg(verus_keep_ghost)]
        let expected: Ghost<Option<Value>> =
            verus_exec_expr!(Ghost(self.outer.binding(name.spec_bytes())));
        loop {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                verus_proof_expr!(self.outer.valid() && mark <= 20),
                verus_proof_expr!(request[0] == mark && request[1] == axis as u64 && request[2] == lane as u64),
                verus_proof_expr!(request[3] <= 2 && request[4] <= 2),
                verus_proof_expr!(request[3] != 0 ==> (request[3] == 2) ==
                    (self.local.is_some() && self.local.unwrap().0.spec_bytes() == name.spec_bytes())),
                verus_proof_expr!(request[4] != 0 ==> request[3] == 1
                    && (request[4] == 2) == outer.is_some()
                    && match outer {
                        Some(v) => match &expected@ {
                            Some(e) => e == v,
                            None => false,
                        },
                        None => expected@.is_none(),
                    }),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases(verus_proof_expr!((request[3] == 0) as int + (request[4] == 0) as int));
            let [action,slot,span] = generated_decl::omega_reference(request).1;
            match action {
                8 => {
                    let key = match self.local { Some((k, _)) => Some(k.as_bytes()), None => None };
                    request[3] = lookup_reply(same_name(name.as_bytes(),key));
                },
                9 => {
                    outer = self.outer.get(name);
                    request[4] = lookup_reply(outer.is_some());
                },
                _ => {
                    let value = match slot {
                        1 => Some(self.local.unwrap().1),
                        2 => outer,
                        _ => None,
                    };
                    return (action,value,span as usize);
                },
            }
        }
    }
}


#[cfg(verus_keep_ghost)]
verus! {
    impl Symbols<Value> {
        pub(crate) closed spec fn binding(&self, key: Seq<u8>) -> Option<Value> {
            if self.contains(key) {
                let i = choose|i:int| 0 <= i < self.keys.len() && #[trigger] self.keys@[i]@ == key;
                Some(self.values@[i])
            } else { None }
        }
    }

    impl Visible<'_> {
        spec fn valid(&self) -> bool { self.outer.valid() }

        spec fn binding(&self, key: Seq<u8>) -> Option<Value> {
            match self.local {
                Some((name,v)) if name.spec_bytes() == key => Some(*v),
                _ => self.outer.binding(key),
            }
        }
    }

    // Bind observations to the original token slice, including the absence
    // of a token. Zero and 21 denote replies that have not been requested.
    spec fn index_replies(ts: Seq<Token<'_>>, names: Visible<'_>, lane: Option<(&[u8],u64)>,
        binding: Option<(&[u8],u64)>, request: [u64;17], index: Option<&Value>, close: &str) -> bool
    {
        let raw = if ts.len() > 1 { ts[1].raw } else { "" };
        let k = raw.spec_bytes();
        let local = names_width(k,lane);
        let bound = names.binding(k);
        let numeric = argument_value(k,binding);
        &&& names.valid()
        &&& request[3] == 0 || request[3] == if local { 2int } else if bound.is_some() { 7 } else { 6 }
        &&& (request[3] == 7) == index.is_some()
        &&& index.is_some() ==> bound == Some(*index.unwrap()) &&
            request[8] == index.unwrap().reg as u64 && request[9] == index.unwrap().bits as u64 &&
            request[10] == index.unwrap().lanes.len()
        &&& index.is_none() ==> request[8] == 0 && request[9] == 0 && request[10] == 0
        &&& request[3] != 0 ==> request[15] == head_mark(ts,1)
        &&& request[5] <= 2 && (request[5] == 1 ==> numeric.is_none()) &&
            (request[5] == 2 ==> numeric == Some(request[6]))
        &&& request[16] == 21 || request[16] == head_mark(ts,2) &&
            close == if ts.len() > 2 { ts[2].raw } else { "" }
    }

    spec fn remaining_index_reads(request: [u64;17]) -> int {
        (request[3] == 0) as int + (request[5] == 0) as int + (request[16] == 21) as int
    }

    // This reads the protocol fields directly. Keep the nested generated
    // arithmetic out of the recursive token reader's proof.
    spec fn index_action(q: [u64;17]) -> u64 {
        let pos = if q[3] == 2 { q[4] } else { q[6] };
        let close = if q[16] == 21 { 14u64 } else { 8 };
        let fixed = if q[16] == 10 { if pos >= q[2] { 9u64 } else { 1 } } else { close };
        if q[0] == 0 && q[1] <= 64 { 0 }
        else if q[3] == 0 { 13 }
        else if q[3] == 7 {
            if q[0] == 0 || q[8] != 0 || q[9] > 64 { 4 }
            else if q[11] == 0 && q[12] != 3 { 5 }
            else if q[13] == 1 && q[15] == 14 { 7 }
            else if q[16] != 10 { close }
            else if q[10] != 1 { 4 }
            else { 3 }
        } else if q[3] == 2 { fixed }
        else if q[14] <= 1 { 10 }
        else if q[5] == 0 { 12 }
        else if q[5] == 1 { 6 }
        else if q[6] > q[7] { 11 }
        else { fixed }
    }

    spec fn index_failure<'a>(ts: Seq<Token<'a>>, names: Visible<'_>, v: Value,
        lane: Option<(&[u8],u64)>, binding: Option<(&[u8],u64)>, pair: bool, checked: bool)
        -> Option<ReferenceError<'a>>
    {
        use ReferenceError::*;
        let raw = if ts.len() > 1 { ts[1].raw } else { "" };
        let key = raw.spec_bytes();
        let close = if ts.len() > 2 { ts[2].raw } else { "" };
        let local = names_width(key,lane);
        let index = names.binding(key);
        let num = argument_value(key,binding);
        if !v.reg && v.bits <= 64 { Some(Scalar) }
        else if !local && index.is_some() {
            let i = index.unwrap();
            if !v.reg || i.reg || i.bits > 64 { Some(Shape) }
            else if !checked { Some(Unchecked) }
            else if pair && head_mark(ts,1) == 14 { Some(Projection) }
            else if head_mark(ts,2) != 10 { Some(Close(close)) }
            else if i.lanes.len() != 1 { Some(Shape) }
            else { None }
        } else {
            let pos = if local { lane.unwrap().1 } else { num.unwrap() };
            if !local && ts.len() <= 1 { Some(Eof) }
            else if !local && num.is_none() { Some(Literal) }
            else if !local && pos > usize::MAX { Some(Overflow) }
            else if head_mark(ts,2) != 10 { Some(Close(close)) }
            else if pos >= v.lanes.len() { Some(Range) }
            else { None }
        }
    }

    closed spec fn indexed_value(ts: Seq<Token<'_>>, names: Visible<'_>, v: Value,
        lane: Option<(&[u8],u64)>, binding: Option<(&[u8],u64)>, pair: bool, checked: bool,
        result: Operand<'_,'_>) -> bool
    {
        let key = ts[1].raw.spec_bytes();
        let local = names_width(key,lane);
        let index = names.binding(key);
        let pos = if local { Some(lane.unwrap().1) } else { argument_value(key,binding) };
        &&& ts.len() >= 3 && ts[0].operand == 9 && ts[2].operand == 10
        &&& v.reg || v.bits > 64
        &&& match result {
            Operand::Word(a,bits) => {
                &&& local || index.is_none()
                &&& pos.is_some() && pos.unwrap() < v.lanes.len()
                &&& a == v.lanes@[pos.unwrap() as int]
                &&& bits == if v.bits > 64 { 64int } else { v.bits as int }
            },
            Operand::Dynamic(query) => {
                &&& !local && index.is_some() && checked && v.reg
                &&& match query.table {
                    Table::Register(lanes,bits) => lanes@ == v.lanes@ && bits == v.bits,
                    _ => false,
                }
                &&& !index.unwrap().reg && index.unwrap().bits <= 64
                &&& index.unwrap().lanes.len() == 1 && index.unwrap().lanes@[0] == query.axis
                &&& !pair || ts[1].operand != 14
            },
            _ => false,
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires q[0] <= 1, q[8] <= 1, q[13] <= 1, q[11] <= 1, q[5] <= 2,
    ensures
        r[0] == index_action(q),
        r[1] == if q[3] == 2 { q[4] } else { q[6] },
        r[2] == if q[1] <= 64 { q[1] } else { 64 },
        r[3] == match r[0] { 1 | 3 | 14 => 3u64, 12 | 13 => 2, _ => 0 },
))]
fn index_plan(q: [u64;17]) -> [u64;4] {
    generated_operand::omega_index(q).1
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == match action {
        13 => [15usize,3,8,9,10],
        12 => [5usize,6,0,0,0],
        14 => [16usize,0,0,0,0],
        _ => [0usize,0,0,0,0],
    },
))]
fn index_fields(action: u64) -> [usize;5] {
    let [first,second,reg,bits,count] = generated_word::omega_index_reply([action]).1;
    [first as usize,second as usize,reg as usize,bits as usize,count as usize]
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == if found { 2u64 } else { 1u64 },
))]
pub(crate) fn lookup_reply(found: bool) -> u64 {
    generated_tokens::omega_lookup_reply([found as u64]).1[0]
}

impl<'a> Cursor<'a> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires marked_types(*old(self)), names.valid(),
            old(self).tokens.len() > 0, old(self).tokens[0].operand == 9,
        ensures r.is_err() ==> *old(self) == *final(self),
            index_failure(old(self).tokens@,*names,*v,lane,binding,pair,calls || mode == 3)
                == match r { Ok(_) => None, Err(e) => Some(e) },
            r.is_ok() ==> suffix_of(*old(self),*final(self))
                && final(self).position == old(self).position + 3
                && indexed_value(old(self).tokens@,*names,*v,lane,binding,pair,calls || mode == 3,r.unwrap()),
    ))]
    fn read_index<'v>(&mut self, names: &Visible<'v>, v: &'v Value,
        lane: Option<(&[u8],u64)>, binding: Option<(&[u8],u64)>, pair: bool, calls: bool, mode: u64)
        -> Result<Operand<'a,'v>,ReferenceError<'a>>
    {
        let request = [
            v.reg as u64, v.bits as u64, v.lanes.len() as u64, 0,
            match lane { Some((_,n)) => n, None => 0 },
            0, 0, usize::MAX as u64,
            0, 0, 0, calls as u64, mode, pair as u64, self.tokens.len() as u64, 0, 21,
        ];
        let probe = IndexProbe { request, found: None, close: "" };
        #[cfg(verus_keep_ghost)]
        proof! { reveal_strlit(""); }
        self.index_reply(names,v,lane,binding,probe)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires marked_types(*old(self)), old(self).tokens.len() > 0 && old(self).tokens[0].operand == 9,
            probe.request[0] == v.reg as u64 && probe.request[1] == v.bits as u64 && probe.request[2] == v.lanes.len(),
            probe.request[4] == match lane { Some((_,n)) => n, None => 0 },
            probe.request[7] == usize::MAX && probe.request[11] <= 1 && probe.request[13] <= 1 &&
                probe.request[14] == old(self).tokens.len(),
            index_replies(old(self).tokens@,*names,lane,binding,probe.request,probe.found,probe.close),
        ensures r.is_err() ==> *final(self) == *old(self),
            index_failure(old(self).tokens@,*names,*v,lane,binding,probe.request[13] == 1,
                probe.request[11] == 1 || probe.request[12] == 3) == match r { Ok(_) => None, Err(e) => Some(e) },
            r.is_ok() ==> suffix_of(*old(self),*final(self)) && final(self).position == old(self).position + 3 &&
                indexed_value(old(self).tokens@,*names,*v,lane,binding,probe.request[13] == 1,
                    probe.request[11] == 1 || probe.request[12] == 3,r.unwrap()),
        decreases remaining_index_reads(probe.request),
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn index_reply<'v>(&mut self, names: &Visible<'v>, v: &'v Value,
        lane: Option<(&[u8],u64)>, binding: Option<(&[u8],u64)>, mut probe: IndexProbe<'a,'v>)
        -> Result<Operand<'a,'v>,ReferenceError<'a>>
    {
        use ReferenceError::*;
        let ts = self.tokens;
        #[cfg(verus_keep_ghost)]
        proof! { reveal_strlit(""); }
        let [action,i,width,span] = index_plan(probe.request);
        match action {
            13 => {
                let [first,second,reg,bits,count] = index_fields(13);
                let token = requested_operand(ts,span as usize);
                let raw = match token { Some(token) => token.raw, None => "" };
                probe.request[first] = operand_mark(token);
                let (kind, found, _) = names.resolve(raw,0,true,bound_spelling(raw,lane));
                probe.request[second] = kind;
                if let Some(value) = found {
                    probe.request[reg] = value.reg as u64;
                    probe.request[bits] = value.bits as u64;
                    probe.request[count] = value.lanes.len() as u64;
                }
                probe.found = found;
            }
            12 => {
                let [first,second,_,_,_] = index_fields(12);
                let token = requested_operand(ts,span as usize).unwrap();
                let number = number_argument(token.raw.as_bytes(),binding);
                probe.request[first] = lookup_reply(number.is_some());
                probe.request[second] = number.unwrap_or(0);
            }
            14 => {
                let [first,_,_,_,_] = index_fields(14);
                let tail = requested_operand(ts,span as usize);
                probe.close = match tail { Some(token) => token.raw, None => "" };
                probe.request[first] = operand_mark(tail);
            }
            1 | 3 => {
                let result = if action == 1 {
                    Operand::Word(v.lanes[i as usize],width as u16)
                } else {
                    Operand::Dynamic(TableRead {
                        table: Table::Register(&v.lanes,v.bits), axis: probe.found.unwrap().lanes[0],
                    })
                };
                #[cfg(verus_keep_ghost)]
                proof! {
                    let request = probe.request;
                    let index = probe.found;
                    let pair = request[13] == 1;
                    let checked = request[11] == 1 || request[12] == 3;
                    assert(span == 3 && request[16] == 10);
                    assert(ts.len() >= 3 && ts[2].operand == 10);
                    assert(v.reg || v.bits > 64);
                    let key = ts[1].raw.spec_bytes();
                    let local = names_width(key,lane);
                    let bound = names.binding(key);
                    if action == 1 {
                        assert(request[3] == 2 || request[3] == 6);
                        assert(i < v.lanes.len());
                        if request[3] == 2 {
                            assert(local && i == lane.unwrap().1);
                        } else {
                            assert(!local && bound.is_none());
                            assert(request[5] == 2 && argument_value(key,binding) == Some(i));
                        }
                        assert(result == Operand::Word(v.lanes@[i as int],width as u16));
                        assert(width == if v.bits > 64 { 64int } else { v.bits as int });
                    } else {
                        assert(request[3] == 7 && index.is_some());
                        assert(!local && bound == Some(*index.unwrap()));
                        assert(v.reg && checked);
                        assert(!index.unwrap().reg && index.unwrap().bits <= 64 && index.unwrap().lanes.len() == 1);
                        assert(!pair || ts[1].operand != 14);
                        match result {
                            Operand::Dynamic(q) => {
                                assert(q.axis == index.unwrap().lanes@[0]);
                                assert(match q.table {
                                    Table::Register(lanes,bits) => lanes@ == v.lanes@ && bits == v.bits,
                                    _ => false,
                                });
                            }
                            _ => assert(false),
                        }
                    }
                    reveal(indexed_value);
                    assert(indexed_value(ts@,*names,*v,lane,binding,pair,checked,result));
                }
                self.take(span as usize,Slot::Span).unwrap();
                return Ok(result);
            }
            0 => return Err(Scalar),
            4 => return Err(Shape),
            5 => return Err(Unchecked),
            6 => return Err(Literal),
            7 => return Err(Projection),
            8 => return Err(Close(probe.close)),
            9 => return Err(Range),
            10 => return Err(Eof),
            11 => return Err(Overflow),
            _ => unreachable!(),
        }
        self.index_reply(names,v,lane,binding,probe)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires marked_types(*old(self)), names.valid(),
        ensures r.is_err() ==> *old(self) == *final(self),
            r.is_ok() ==> refers(old(self),final(self),name,names,lane,binding,pair,calls,mode,r.unwrap()),
    ))]
    fn read_reference<'v>(&mut self, name: &'a str, names: &Visible<'v>,
        lane: Option<(&[u8],u64)>, binding: Option<(&[u8],u64)>, pair: bool, calls: bool, mode: u64)
        -> Result<Operand<'a,'v>,ReferenceError<'a>>
    {
        let mark = operand_mark(requested_operand(self.tokens,1));
        let (source, base, span) = names.resolve(name,mark,false,bound_spelling(name,lane));
        #[cfg(verus_keep_ghost)]
        proof! { assert(suffix_of(*self,*self)); }
        match source {
            0 => Ok(Operand::Whole(base.unwrap())),
            1 => {
                self.take(span,Slot::Operand(source)).unwrap();
                Ok(Operand::Call(name,&[]))
            }
            2 => Ok(Operand::Word(Atom::Const(lane.unwrap().1),0)),
            3 => Err(ReferenceError::Scalar),
            4 => self.read_index(names,base.unwrap(),lane,binding,pair,calls,mode),
            _ => Err(ReferenceError::Unbound),
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    spec fn refers(a: &Cursor<'_>, b: &Cursor<'_>, name: &str, names: &Visible<'_>,
        lane: Option<(&[u8],u64)>, binding: Option<(&[u8],u64)>, pair: bool,
        calls: bool, mode: u64, value: Operand<'_,'_>) -> bool {
        let ts = a.tokens@;
        let mark = if ts.len() > 0 { ts[0].operand as int } else { 0int };
        let base = names.binding(name.spec_bytes());
        let local = names_width(name.spec_bytes(),lane);
        &&& suffix_of(*a,*b)
        &&& if mark == 1 {
            &&& match value { Operand::Call(n,p) => n == name && p.len() == 0, _ => false }
            &&& b.position == a.position + 1
        } else if local {
            &&& mark != 9 && *b == *a
            &&& value == Operand::Word(Atom::Const(lane.unwrap().1),0)
        } else {
            &&& base.is_some()
            &&& if mark == 9 {
                &&& b.position == a.position + 3
                &&& indexed_value(ts,*names,base.unwrap(),lane,binding,pair,calls || mode == 3,value)
            } else {
                &&& *b == *a
                &&& match value {
                    Operand::Whole(v) => *v == base.unwrap(),
                    _ => false,
                }
            }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires prior <= 64, used < 64,
    ensures {
        let width = if bits == 0 { prior } else if prior == 0 || prior == bits { bits } else { 0 };
        let high = if bits == 0 {
            match atom { Atom::Const(n) => vstd::math::max(largest as int,n as int), _ => largest as int }
        } else { largest as int };
        &&& r[0] <= 7 && r[1] == (if mark == 10 { 10int } else { 8 })
        &&& r[2] == width && r[3] == high
        &&& r[0] == if reg || bits > 64 { 7int }
            else if bits != 0 && width == 0 { 6 }
            else if mark == 10 { if width == 0 || high <= word_cap(width) { 2int } else { 3 } }
            else if mark == 8 { if used < 63 { 1int } else { 4 } }
            else { 5 }
        &&& r[0] <= 4 ==> width <= 64
    },
))]
fn register_lane(
    reg: bool, bits: u16, prior: u16, mark: u64, used: usize, largest: u64, atom: Atom,
) -> [u64; 4] {
    let next = common_width(prior, bits, 0);
    let (origin, value) = key(atom);
    generated_operand::omega_register_lane([
        reg as u64, bits as u64, next as u64, mark, used as u64, largest, origin, value, limit(next),
    ]).1
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Child {
    Fetch, Apply, Extend(Op), Reject, Return, Resume, InvalidComparison,
    Save(u64), Select(bool), Lane, Byte, Argument, Start, Update,
}

#[derive(Clone, Copy)]
pub(crate) struct Reduction {
    pub(crate) action: Child,
    pub(crate) consume: usize,
    pub(crate) next: usize,
    pub(crate) kind: u64,
}

impl Reduction {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.kind == child_kind(self.action), reply <= 3, copy <= 2,
        ensures r.0 == match self.action {
                Child::Resume => 1int,
                Child::Lane => if reply == 2 { 1int } else { 0 },
                Child::Select(_) | Child::Byte => 2int,
                Child::Argument => if reply == 2 { 2int } else { 0 },
                Child::Apply => 3int,
                Child::Start | Child::Update => if reply == 2 { 4int } else if copy == 0 { 6 } else { 5 },
                _ => 0,
            },
            r.1 == if r.0 == 4 { 2int } else if r.0 == 1 || r.0 == 2 { 1 } else { 0 },
    ))]
    pub(crate) fn continuation(self, reply: u64, copy: u64) -> (u64,u64) {
        let [route] = generated_terminal::omega_unwind([self.kind, reply, copy]).1;
        let [scope] = generated_decl::omega_exit_scope([route]).1;
        (route,scope)
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    pub(crate) closed spec fn child_kind(action: Child) -> u64 {
        match action {
            Child::Reject => 0,
            Child::Return => 1,
            Child::Resume => 2,
            Child::InvalidComparison => 3,
            Child::Save(_) => 4,
            Child::Select(_) => 7,
            Child::Lane => 8,
            Child::Byte => 9,
            Child::Argument => 10,
            Child::Start => 11,
            Child::Update => 16,
            Child::Extend(Op::Add) => 17,
            Child::Extend(Op::Sub) => 18,
            Child::Apply => 19,
            Child::Fetch => 20,
        }
    }

    pub(crate) closed spec fn reduce_at(state: u64, mark: u64, reg: bool,
            pending: bool, ready: bool) -> (Child,usize) {
        if !ready { (Child::Fetch,0) }
        else if pending { (Child::Apply,0) }
        else if mark == 3 { (Child::Extend(Op::Add),1) }
        else if mark == 4 { (Child::Extend(Op::Sub),1) }
        else if state == 1 { (Child::Return,0) }
        else if state == 2 && mark == 5 { (Child::Resume,1) }
        else if state == 3 && (mark == 6 || mark == 7) {
            (if reg { Child::InvalidComparison } else { Child::Save(if mark == 7 { 12 } else { 4 }) },1)
        }
        else if (state == 4 || state == 12) && mark == 8 {
            (if reg { Child::InvalidComparison } else { Child::Save((state + 1) as u64) },1)
        }
        else if (state == 5 || state == 13) && mark == 8 { (Child::Save((state + 1) as u64),1) }
        else if (state == 6 || state == 14) && mark == 5 { (Child::Select(state == 14),1) }
        else if state == 7 { (Child::Lane,0) }
        else if state == 8 { (Child::Byte,0) }
        else if state == 9 { (Child::Argument,0) }
        else if state == 10 { (Child::Start,0) }
        else if state == 11 { (Child::Update,0) }
        else { (Child::Reject,0) }
    }
}

impl Cursor<'_> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires 1 <= state <= 14, self.position + self.tokens.len() <= 4096,
        ensures (r.action,r.consume) == reduce_at(state,head_mark(self.tokens@,0),reg,pending,ready),
            r.kind == child_kind(r.action),
            r.consume <= self.tokens.len(), r.consume <= 1, (r.action is Fetch) == !ready,
            r.next == self.position + r.consume,
    ))]
    pub(crate) fn reduction(&self, state: u64, reg: bool,
            pending: bool, ready: bool) -> Reduction {
        let mark = read_mark(self.tokens,0,2);
        let (_, [action,count,next]) = generated_expr::omega_reduction([
            state, mark, reg as u64, pending as u64, ready as u64, self.position as u64,
        ]);
        let [kind,arg] = generated_body::omega_child([action]).1;
        let step = match kind {
            0 => Child::Reject,
            1 => Child::Return,
            2 => Child::Resume,
            3 => Child::InvalidComparison,
            4 => Child::Save(arg),
            7 => Child::Select(arg == 1),
            8 => Child::Lane,
            9 => Child::Byte,
            10 => Child::Argument,
            11 => Child::Start,
            16 => Child::Update,
            17 => Child::Extend(Op::Add),
            18 => Child::Extend(Op::Sub),
            19 => Child::Apply,
            _ => Child::Fetch,
        };
        Reduction { action: step, consume: count as usize, next: next as usize, kind }
    }
}

// A suspended frame keeps the operator and its source position.
// Arithmetic and select save their operands on the same stack.
pub(crate) struct Frame<'s> {
    pub(crate) state: u64,
    pub(crate) token: usize,
    pub(crate) pending: Option<(Op, usize)>,
    pub(crate) work: Work<'s>,
}

// A suspended call owns its actual schedule, including the remaining phases.
pub(crate) enum Work<'s> {
    Plain,
    Register(Register),
    Argument(Box<Invocation<'s>>, usize),
    Fold(usize, usize, Type),
}

// The formal types and the target stay together, even while a nested
// argument is being read. Only the bound words reach the SSA substitution.
pub(crate) struct Invocation<'s> {
    pub(crate) callee: &'s Compiled,
    pub(crate) args: Vec<Atom>,
    pub(crate) schedule: Call,
}

pub(crate) struct Register {
    pub(crate) bits: u16,
    pub(crate) literal: u64,
    pub(crate) lanes: Vec<Atom>,
}

pub(crate) struct Expression<'s> {
    pub(crate) frame: Frame<'s>,
    pub(crate) parents: Vec<Frame<'s>>,
    pub(crate) saved: Vec<Value>,
}

// One borrowed pair of names suffices, since folds cannot nest.
struct Lexical<'a> {
    outer: u16,
    rows: usize,
    index: &'a str,
    state: &'a str,
    bits: u16,
    current: Option<(usize,Value)>,
}

#[cfg(verus_keep_ghost)]
verus! {
    impl Lexical<'_> {
        pub closed spec fn valid(&self) -> bool {
            &&& 1 <= self.outer <= 4096 && self.rows <= 4096 && self.bits <= 4096
            &&& self.current.is_some() ==> self.bits > 0 && self.current.unwrap().0 < 64
                && self.current.unwrap().1.lanes.len() > 0 && self.current.unwrap().1.bits == self.bits
        }

        spec fn fold_ready(&self, round: usize, started: u64, value: Value) -> bool {
            &&& self.bits > 0 && self.rows < 4096
            &&& value.bits == self.bits && value.lanes.len() > 0
            &&& match self.current {
                None => round == 0,
                Some((i,_)) => i + 1 == round && round == started,
            }
        }

        spec fn exposes(&self, outer: &Symbols<Value>, inherited: Option<(&[u8],u64)>,
            names: Visible<'_>, lane: Option<(&[u8],u64)>) -> bool
        {
            &&& names.outer == outer
            &&& names.local.is_some() == self.current.is_some()
            &&& match self.current {
                None => lane == (if self.bits == 0 { inherited } else { None }),
                Some((i,v)) => {
                    &&& names.local.unwrap().0 == self.state && *names.local.unwrap().1 == v
                    &&& lane.is_some() && lane.unwrap().0@ == self.index.spec_bytes()
                    &&& lane.unwrap().1 == i
                },
            }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires 1 <= width <= 4096, rows <= 4096,
    ensures r.valid(), r.outer == width, r.rows == rows, r.bits == 0, r.current.is_none(),
))]
fn lexical<'a>(width: u16, rows: usize) -> Lexical<'a> {
    Lexical { outer: width, rows, index: "", state: "", bits: 0, current: None }
}

impl<'a> Lexical<'a> {

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.valid(),
        ensures r[0] == (if self.bits == 0 { 0int } else if self.current.is_some() { 2 } else { 1 }),
            r[1] == (if self.bits == 0 { self.outer } else { self.bits }), 1 <= r[1] <= 4096,
            (r[2] == 1) == (self.rows < 4096), r[2] <= 1,
    ))]
    fn plan(&self) -> [u64;3] {
        generated_decl::omega_fold_scope([
            self.bits as u64, self.current.is_some() as u64, self.rows as u64, self.outer as u64,
        ]).1
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires old(self).valid(), 1 <= bits <= 4096,
        ensures final(self).valid(), final(self).current.is_none(), final(self).bits == bits,
            final(self).index == index, final(self).state == state,
            final(self).outer == old(self).outer, final(self).rows == old(self).rows,
    ))]
    fn open(&mut self, index: &'a str, state: &'a str, bits: u16) {
        self.index = index;
        self.state = state;
        self.bits = bits;
        self.current = None;
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires old(self).valid(),
        ensures final(self).valid(), final(self).bits == 0, final(self).current.is_none(),
            final(self).outer == old(self).outer, final(self).rows == old(self).rows,
    ))]
    fn close(&mut self) {
        *self = lexical(self.outer,self.rows);
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.valid(), done <= n <= 64, started <= 64,
        ensures r[0] == if value.is_none() { if done == 0 { 0int } else { 1 } }
            else if done == n { 2 } else { 3 },
            r[1] == if done == 0 { 20int } else { 5 },
            r[0] == 1 ==> r[2] + 1 == done,
            r[0] == 3 ==> r[2] == done + 1,
            r[3] <= 2, r[3] != 0 ==> r[0] == 3,
            r[6] == if r[0] == 3 { 11int } else { 0 },
            (r[3] == 1) == (r[3] != 0 && done == 0),
            r[4] == if r[3] == 1 { 1int } else { 0 },
            r[5] == if r[3] == 2 { 1int } else { 0 },
            (r[3] != 0) == (done < n && value.is_some()
                && self.fold_ready(done,started,*value.unwrap())),
    ))]
    fn fold_round(&self, n: usize, done: usize, value: Option<&Value>, started: u64) -> [u64;7] {
        let [phase,width,room] = self.plan();
        let prior = match &self.current { None => 0, Some((i, _)) => *i as u64 };
        let (bits,words) = match value { None => (0,0), Some(v) => (v.bits as u64,v.lanes.len() as u64) };
        generated_terminal::omega_fold_round([n as u64,done as u64,value.is_some() as u64,
            started,phase,prior,room,width,bits,words]).1
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires old(self).valid(), round < 64, old(self).fold_ready(round,started,value),
        ensures final(self).valid(), final(self).index == old(self).index, final(self).state == old(self).state,
            final(self).outer == old(self).outer, final(self).rows == old(self).rows, final(self).bits == old(self).bits,
            final(self).current == Some((round,value)),
    ))]
    fn install(&mut self, round: usize, value: Value, #[cfg(verus_keep_ghost)] started: u64) {
        self.current = Some((round,value));
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.valid(), names.valid(),
        ensures r.0.valid(), r.2 == (self.bits > 0), self.exposes(names,lane,r.0,r.1),
    ))]
    fn view<'v>(&'v self, names: &'v Symbols<Value>, lane: Option<(&'v [u8],u64)>)
        -> (Visible<'v>,Option<(&'v [u8],u64)>,bool)
    {
        match self.plan()[0] {
            0 => (Visible { outer: names, local: None },lane,false),
            1 => (Visible { outer: names, local: None },None,true),
            _ => {
                let (i,v) = self.current.as_ref().unwrap();
                (Visible { outer: names, local: Some((self.state,v)) },Some((self.index.as_bytes(),*i as u64)),true)
            },
        }
    }
}

pub(crate) enum EvalRequest<'a,'s> {
    Apply(usize, Op, [Value; 2]),
    Read(usize, TableRead<'a>),
    Select(usize, bool, [Value; 4]),
    Inline(usize, Box<Invocation<'s>>),
}

// Only reads consistent with the current node index and equivalences
// can reuse a hit. The host lends storage, never the comparison operator.
#[cfg(verus_keep_ghost)]
verus! {
    pub(crate) trait EvalTrace {
        spec fn index_at_request(&self) -> NodeIndex;
        spec fn views_at_request(&self) -> Projections;
        spec fn retrying(&self) -> bool;
    }
}
#[cfg(not(verus_keep_ghost))]
pub(crate) trait EvalTrace {}
#[cfg(not(verus_keep_ghost))]
impl<T> EvalTrace for T {}

pub(crate) trait EvalHost: WordHost + CallHost + EvalTrace {
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires old(self).coherent(),
        ensures final(self).coherent(), final(self).pinned() == old(self).pinned(),
            final(self).sent().len() == 0, final(self).returned().len() == 0,
            final(self).submitted().len() == 0, final(self).failure().is_none(), final(self).equations().len() == 0,
            final(self).bindings().len() == 0 && final(self).limits().len() == 0,
            final(self).index_at_request() == old(self).index_at_request(),
            final(self).views_at_request() == old(self).views_at_request(),
            !final(self).retrying(),
    ))]
    fn begin(&mut self, token: usize);

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires condition.valid(), out.valid(), mode <= 4, request@ == (mode,equal),
            old(self).coherent(), old(self).failure().is_none(),
            old(self).bindings().len() == 0, old(self).limits().len() == 0,
        ensures final(self).coherent(), final(self).pinned() == old(self).pinned(),
            final(self).failure().is_none(), final(self).bindings().len() == 0, final(self).limits().len() == 0,
            final(self).index_at_request() == old(self).index_at_request(),
            final(self).retrying() == (old(self).pinned().1 == old(self).index_at_request().entries().len()
                && (mode == 2 || mode == 3) && !out.left.reg && out.bits <= 64
                && final(self).views_at_request().populated()),
            r.is_some() ==> r.unwrap().len() == out.count && out.bits <= 64,
            forall|read:spec_fn(Atom) -> u64| #[trigger] choice_input(
                &old(self).index_at_request(),&old(self).views_at_request(),read)
                ==> final(self).views_at_request().sound(read)
                    && (r.is_some() ==> condition.choices(out,equal,read,r.unwrap()@)),
    ))]
    fn project(&mut self, condition: &Pair, out: &Pair, equal: bool, mode: u64,
        #[cfg(verus_keep_ghost)] request: Ghost<(u64,bool)>) -> Option<Vec<Atom>>;
}

#[cfg(verus_keep_ghost)]
verus! {
    spec fn operand_width(x: &Value, y: &Value, width: u16) -> u16 {
        if x.bits != 0 { x.bits } else if y.bits != 0 { y.bits } else { width }
    }

    spec fn operand_count(x: &Value, bits: u16) -> int {
        if x.reg { x.lanes.len() as int } else { (bits + 63) / 64 }
    }

    // A shape error precedes any SSA work. Once both pairs fit, only
    // a failure recorded by the host can interrupt arithmetic or choice.
    spec fn pair_result<H: EvalHost>(r: Result<Value,ExprError<'_>>, first: Option<u64>,
        last: Option<u64>, host: &H) -> bool {
        let error = if first.is_some() { first } else { last };
        match r {
            Ok(_) => error.is_none() && host.failure().is_none(),
            Err(ExprError::Pair(code)) => error == Some(code) && host.failure().is_none()
                && host.bindings().len() == 0 && host.limits().len() == 0,
            Err(ExprError::Host(e)) => error.is_none() && host.failure() == Some(e),
            _ => false,
        }
    }

    impl Pair<'_> {
        pub closed spec fn typed_operands(&self, x: &Value, y: &Value, width: u16) -> bool {
            &&& self.valid() && self.left == x && self.right == y
            &&& self.bits == operand_width(x,y,width) && self.count == operand_count(x,self.bits)
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires kind <= 5,
    ensures ext_equal(r, [
        if kind == 0 { 1u64 } else if kind == 1 { if aligned { 2 } else { 0 } }
            else if kind >= 4 { 4 } else { 3 },
        if kind == 3 || kind == 5 { 1u64 } else { 0 },
    ]),
))]
fn expression_request(kind: u64, aligned: bool) -> [u64;2] {
    generated_body::omega_expression_request([kind,aligned as u64]).1
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires 2 <= count <= 4, pos <= 2, 1 <= width <= 4096,
    ensures ext_equal(r, if count == 3 || (count == 2 && pos == 1) { [3u64,0,0,0] }
        else if pos == 0 && count == 4 { [1u64,0,1,64] }
        else if pos < 2 { [2u64,if pos == 0 { 0 } else { 2 },
            if pos == 0 { 1 } else { 3 },width as u64] }
        else { [0u64,0,0,0] }),
))]
fn expression_pair(count: usize, pos: u64, width: u16) -> [u64;4] {
    generated_statement::omega_expression_pair([count as u64,pos,width as u64]).1
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires 2 <= count <= 4, pos <= 2, action <= 3, error <= 3,
    ensures ext_equal(r, if (count == 4 && pos == 0 && action == 1)
            || (action == 2 && (count == 2 && pos == 0 || count == 4 && pos == 1))
        { if failed { [0u64,pos,error] } else { [action,action,0] } }
        else { [3u64,pos,0] }),
))]
fn expression_receipt(count: usize, pos: u64, action: u64, failed: bool, error: u64) -> [u64;3] {
    generated_statement::omega_expression_receipt([
        count as u64,pos,action,failed as u64,error,
    ]).1
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires (args.len() == 2 || args.len() == 4), 1 <= width <= 4096,
    ensures {
        let cmp = args.len() == 4;
        let arm = if cmp { 2int } else { 0 };
        let first = if cmp { pair_error(&args[0],&args[1],64) } else { None };
        &&& (match r { Err(e) => Some(e), Ok(_) => None }) ==
            (if first.is_some() { first } else { pair_error(&args[arm],&args[arm+1],width) })
        &&& r.is_ok() ==> {
            let (test,out) = r.unwrap();
            &&& test.is_some() == cmp
            &&& test.is_some() ==> test.unwrap().typed_operands(&args[0],&args[1],64)
            &&& out.typed_operands(&args[arm],&args[arm+1],width)
        }
    },
))]
fn request_pairs<'a>(args: &'a [Value], width: u16) -> Result<(Option<Pair<'a>>,Pair<'a>),u64> {
    #[cfg(verus_keep_ghost)]
    let cmp = args.len() == 4;
    let mut pos = 0u64;
    let mut test: Option<Pair<'a>> = None;
    let mut out: Option<Pair<'a>> = None;
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            pos <= 2,
            args.len() == 2 || args.len() == 4,
            cmp == (args.len() == 4),
            width >= 1, width <= 4096,
            verus_proof_expr!(pos == 1 ==> cmp),
            verus_proof_expr!(pos == 0 ==> test.is_none() && out.is_none()),
            verus_proof_expr!(pos < 2 ==> out.is_none()),
            verus_proof_expr!(match &test {
                Some(p) => cmp && p.typed_operands(&args[0],&args[1],64),
                None => true,
            }),
            verus_proof_expr!(match &out {
                Some(p) => {
                    let i = if cmp { 2int } else { 0 };
                    p.typed_operands(&args[i],&args[i+1],width)
                },
                None => true,
            }),
            verus_proof_expr!(pos == 1 ==> test.is_some() && pair_error(&args[0],&args[1],64).is_none()),
            verus_proof_expr!(pos == 2 ==> {
                let i = if cmp { 2int } else { 0 };
                let last = pair_error(&args[i],&args[i+1],width);
                &&& test.is_some() == cmp
                &&& (cmp ==> pair_error(&args[0],&args[1],64).is_none())
                &&& out.is_some() && last.is_none()
            }),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases(2 - pos);
        let [action,left,right,bits] = expression_pair(args.len(),pos,width);
        match action {
            0 => return Ok((test,out.unwrap())),
            1 | 2 => {},
            _ => unreachable!(),
        }
        let bound = pair(&args[left as usize],&args[right as usize],bits as u16);
        #[cfg(verus_keep_ghost)]
        proof! {
            if let Ok(p) = &bound {
                if action == 1 { assert(p.typed_operands(&args[0],&args[1],64)); }
                else {
                    let i = if cmp { 2int } else { 0 };
                    assert(p.typed_operands(&args[i],&args[i+1],width));
                }
            }
        }
        let (failed,error) = match &bound { Ok(_) => (false,0), Err(e) => (true,*e) };
        let [commit,next,error] = expression_receipt(args.len(),pos,action,failed,error);
        match commit {
            0 => return Err(error),
            1 => test = Some(bound.unwrap()),
            2 => out = Some(bound.unwrap()),
            _ => unreachable!(),
        }
        pos = next;
    }
}

#[cfg(test)]
pub(crate) fn expression_pairs<'a>(args: &'a [Value], width: u16)
    -> Result<(Option<Pair<'a>>,Pair<'a>),u64>
{
    request_pairs(args,width)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(host).coherent(), mode <= 4, 1 <= width <= 4096, match item { EvalRequest::Inline(_,call) => call.closed(), _ => true },
        source@.0 == width, source@.1 == mode,
    ensures final(host).coherent(), final(host).pinned() == old(host).pinned(),
        match item {
        EvalRequest::Apply(_,op,p) => pair_result(r,None,pair_error(&p[0],&p[1],width),
            final(host)) && match r {
            Ok(v) => v.reg == p[0].reg && v.bits == operand_width(&p[0],&p[1],width)
                && v.lanes.len() == operand_count(&p[0],v.bits)
                && chain(&p[0],&p[1],op,v.bits,final(host).bindings(),v.lanes@),
            Err(_) => true,
        },
        EvalRequest::Select(_,eq,p) => pair_result(r,pair_error(&p[0],&p[1],64),
            pair_error(&p[2],&p[3],width),final(host)) && match r {
            Ok(v) => {
                let n = operand_count(&p[0],operand_width(&p[0],&p[1],64));
                &&& v.reg == p[2].reg && v.bits == operand_width(&p[2],&p[3],width)
                &&& v.lanes.len() == operand_count(&p[2],v.bits)
                &&& forall|read:spec_fn(Atom) -> u64| #[trigger] choice_values(final(host).bindings(),read)
                    && choice_input(&old(host).index_at_request(),&old(host).views_at_request(),read)
                    ==> selected_lanes(p,eq,n,read,v.lanes@)
            },
            Err(_) => true,
        },
        EvalRequest::Inline(_,call) => if !call.callee.fits_call(call.args.len()) {
            matches!(r,Err(ExprError::InvalidCall)) && final(host).sent().len() == 0
                && final(host).returned().len() == 0 && final(host).submitted().len() == 0
        } else { match r {
            Ok(v) => v.lanes.len() == call.callee.result.len()
                && v.reg == call.callee.output.reg && v.bits == call.callee.output.bits
                && final(host).sent().len() == call.callee.nodes.len()
                && final(host).submitted().len() == call.callee.requires.len() + call.callee.checks.len()
                && walked(final(host).sent(),final(host).returned(),final(host).submitted(),
                    call.callee.checks@,call.args@,call.callee.nodes@,call.callee.requires@,call.callee.result@,
                    v.lanes@,call.callee.nodes.len()+call.callee.requires.len()+call.callee.checks.len()+call.callee.result.len()),
            Err(ExprError::InvalidCall) | Err(ExprError::Host(_)) => true,
            Err(_) => false,
        } },
        EvalRequest::Read(_,query) => query.delivered(width,r,final(host).bindings(),
            final(host).limits(),final(host).failure()),
    },
    match r { Ok(v) => v.lanes.len() > 0 && v.bits <= 4096, Err(_) => true },
))]
fn lower_request<'s,H: EvalHost>(item: EvalRequest<'_,'s>, host: &mut H, width: u16, mode: u64,
    #[cfg(verus_keep_ghost)] source: Ghost<(u16,u64)>)
    -> Result<Value,ExprError<'s>>
{
    use EvalRequest::*;
    let (token,kind,aligned) = match &item {
        Apply(at,op,_) => (*at,if matches!(op,Op::Sub) { 3 } else { 2 },true),
        Select(at,eq,_) => (*at,if *eq { 5 } else { 4 },true),
        Inline(at,call) => (*at,1,call.callee.aligned(call.args.len())),
        Read(at,_) => (*at,0,true),
    };
    host.begin(token);
    let [action,alternate] = expression_request(kind,aligned);
    match action {
        0 => Err(ExprError::InvalidCall),
        1 => {
            let Read(_,query) = item else { unreachable!() };
            match query.table.read(query.axis,width,host) {
                Ok((word,bits)) => {
                    #[cfg(verus_keep_ghost)]
                    proof! { query.prove_value(word,bits,host.bindings(),host.limits()); }
                    let mut lanes = Vec::new();
                    lanes.push(word);
                    Ok(Value { reg: false, bits, lanes })
                }
                Err(TableError::Literal) => Err(ExprError::Literal),
                Err(TableError::Shape) => Err(ExprError::Scalar),
                Err(TableError::Text) => Err(ExprError::Text),
                Err(TableError::Host(e)) => Err(ExprError::Host(e)),
            }
        }
        2 => {
            let Inline(_,call) = item else { unreachable!() };
            match call.expand(host) {
                Ok(v) => Ok(v),
                Err(InlineError::Invalid) => Err(ExprError::InvalidCall),
                Err(InlineError::Host(e)) => Err(ExprError::Host(e)),
            }
        }
        3 => {
            let Apply(_,_,ref args) = item else { unreachable!() };
            let (_,out) = match request_pairs(args,width) {
                Ok(pairs) => pairs,
                Err(code) => return Err(ExprError::Pair(code)),
            };
            let op = [Op::Add,Op::Sub][alternate as usize];
            match out.arithmetic(op,host) {
                Ok(v) => Ok(v),
                Err(e) => Err(ExprError::Host(e)),
            }
        }
        4 => {
            let Select(_,_,ref args) = item else { unreachable!() };
            let (test,out) = match request_pairs(args,width) {
                Ok(pairs) => pairs,
                Err(code) => return Err(ExprError::Pair(code)),
            };
            let condition = test.as_ref().unwrap();
            let eq = alternate == 1;
            let cached = host.project(condition,&out,eq,mode,
                #[cfg(verus_keep_ghost)] verus_exec_expr!(Ghost((source@.1,eq))));
            match condition.choose(eq,&out,cached,host) {
                Ok(v) => {
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        assert forall|read:spec_fn(Atom) -> u64| #[trigger] choice_values(host.bindings(),read)
                            && choice_input(&old(host).index_at_request(),&old(host).views_at_request(),read)
                            implies selected_lanes(*args,eq,condition.count as int,read,v.lanes@) by {
                                assert(condition.choices(&out,eq,read,v.lanes@));
                            }
                    }
                    Ok(v)
                }
                Err(e) => Err(ExprError::Host(e)),
            }
        }
        _ => unreachable!(),
    }
}

#[derive(Clone, Copy)]
pub(crate) struct OperandScope<'n,'v> {
    pub names: &'n Symbols<Value>,
    pub lane: Option<(&'v [u8], u64)>,
    pub env: EvalScope<'v>,
    #[cfg(verus_keep_ghost)]
    pub expected: Ghost<(Option<Scope<'v>>,u64)>,
}

#[derive(Clone, Copy)]
pub(crate) struct EvalScope<'v> {
    pub types: &'v Symbols<Type>,
    pub binding: Option<(&'v [u8], u64)>,
    pub pair: bool,
    pub width: u16,
    pub prior: Option<Scope<'v>>,
    pub mode: u64,
}

impl<'v> EvalScope<'v> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r.types == self.types, r.binding == self.binding, r.width == self.width,
            r.pair == self.pair, r.mode == request.mode,
            r.prior == if request.calls { self.prior } else { None },
    ))]
    fn for_read(self, request: ReadPlan) -> Self {
        Self { prior: if request.calls { self.prior } else { None }, mode: request.mode, ..self }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.types == types, r.binding == binding, r.prior == Some(prior), r.mode == 0,
        r.width == sig.output.bits, r.pair == sig.pair,
))]
fn from_signature<'s>(sig: &Signature<'_>, types: &'s Symbols<Type>,
    binding: Option<(&'s [u8],u64)>, prior: Scope<'s>) -> EvalScope<'s>
{
    EvalScope { types, binding, width: sig.output.bits, pair: sig.pair, prior: Some(prior), mode: 0 }
}

#[cfg(verus_keep_ghost)]
verus! {
    impl EvalScope<'_> {
        pub closed spec fn ready(&self) -> bool {
            &&& self.mode <= 4 && self.types.checked_types() && 1 <= self.width <= 4096
            &&& self.prior.is_some() ==> self.prior.unwrap().ready()
        }
    }

    impl OperandScope<'_,'_> {
        pub closed spec fn ready(&self) -> bool {
            &&& self.names.valid() && self.env.ready()
            &&& (self.env.prior,self.env.mode) == self.expected@
            &&& forall|key:Seq<u8>| match #[trigger] self.names.binding(key) {
                Some(v) => v.lanes.len() > 0 && v.bits <= 4096,
                None => true,
            }
        }
    }
}

#[derive(Debug)]
pub(crate) enum ReadError<'a,'s> {
    Operand(OperandError<'a>),
    Header(HeaderError<'a>),
    Action(ExprError<'s>),
    Call(CallError, &'a str, usize),
    State,
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.reg == v.reg, r.bits == v.bits, r.lanes@ == v.lanes@,
))]
fn copy_value(v: &Value) -> Value {
    let mut lanes = Vec::with_capacity(v.lanes.len());
    lanes.extend_from_slice(&v.lanes);
    Value { reg: v.reg, bits: v.bits, lanes }
}

enum Fetched<'a,'q,'s> {
    Start(&'a str,&'a str,u16),
    Child(Option<Value>),
    Request(EvalRequest<'q,'s>),
}

#[derive(Clone,Copy)]
struct FoldCopy {
    round: usize,
    next: u64,
    action: u64,
    dest: usize,
    source: usize,
}

enum ExprStep<'a,'s> {
    Resume(Value),
    Read, NextArgument,
    Request(EvalRequest<'a,'s>),
    Fold(Option<FoldCopy>, Value),
}

#[cfg(verus_keep_ghost)]
verus! {
    spec fn expression_closes(step: ExprStep<'_,'_>) -> bool {
        match step {
            ExprStep::Resume(_) | ExprStep::Request(EvalRequest::Select(..)) |
            ExprStep::Request(EvalRequest::Read(..)) | ExprStep::Request(EvalRequest::Inline(..)) |
            ExprStep::Fold(None, _) => true,
            _ => false,
        }
    }
}

#[derive(Debug)]
pub(crate) enum ExprError<'s> {
    Argument(usize, usize, &'s Compiled), InvalidCall, Seed, Update(usize),
    Delimiter, Comparison, Scalar, Width, Comma, Capacity, Literal,
    Index, Text, Mark(u64,usize), Pair(u64), Host(String),
}

#[cfg(verus_keep_ghost)]
verus! {
    spec fn bindable(raw: Value, ty: Type) -> bool {
        (raw.bits == 0 || raw.bits == ty.bits) && constants_fit(&raw,ty.bits) && has_storage(raw,ty)
    }

    spec fn bound_value(raw: Value, ty: Type, v: Value) -> bool {
        &&& bindable(raw,ty)
        &&& v.bits == ty.bits && v.reg == ty.reg && v.lanes.len() == ty.slots
        &&& forall|j:int| 0 <= j < ty.slots ==> #[trigger] v.lanes@[j] == word_at(raw,j)
    }

    impl<'s> Invocation<'s> {
        spec fn signature(self) -> bool {
            &&& self.schedule.valid(self.callee.sizes())
            &&& self.callee.countdown.is_none() && self.callee.fallback.len() == 0
            &&& forall|i:int| 0 <= i < self.callee.params.len() ==> input_type(#[trigger] self.callee.params[i])
        }

        spec fn waiting(self, pos: usize) -> bool {
            &&& self.signature() && self.schedule.phase == 1 && pos + 1 == self.schedule.done
            &&& self.args.len() == parameter_base(self.callee.params@, pos as int)
        }

        pub(crate) closed spec fn closed(self) -> bool {
            &&& self.signature() && self.schedule.rank(self.callee.sizes()) == self.callee.params.len() + 1
            &&& self.args.len() == parameter_base(self.callee.params@, self.callee.params.len() as int)
        }

        spec fn appended(self, prior: Self, raw: Value) -> bool {
            let i = prior.schedule.done - 1;
            let ty = prior.callee.params@[i];
            let base = prior.args.len() as int;
            &&& self.callee == prior.callee
            &&& self.schedule.rank(self.callee.sizes()) == prior.schedule.rank(prior.callee.sizes())+1
            &&& self.args.len() == base + ty.slots
            &&& self.args@.take(base) == prior.args@
            &&& bindable(raw,ty)
            &&& forall|j:int| 0 <= j < ty.slots ==> #[trigger] self.args@[base+j] == word_at(raw,j)
        }
    }

    // States 4..6 (<=) and 12..14 (==) hold one, two and three operands.
    // At every depth the older frames own a prefix of the operand stack.
    spec fn stacked<'s>(ps: Seq<Frame<'s>>, n: int) -> bool
        decreases ps.len()
    {
        if ps.len() == 0 { n == 0 } else {
            let f = ps.last();
            &&& f.valid(ps.len() - 1)
            &&& f.held() <= n
            &&& stacked(ps.drop_last(), n - f.held())
        }
    }

    impl<'s> Expression<'s> {
        pub closed spec fn valid(&self) -> bool {
            &&& self.frame.valid(self.parents.len() as int)
            &&& self.frame.held() <= self.saved.len()
            &&& stacked(self.parents@, self.saved.len() - self.frame.held())
        }
    }

    impl<'s> Work<'s> {
        spec fn fits(self, state: u64) -> bool {
            match self {
                Work::Plain => state <= 6 || state == 8 || 12 <= state <= 14,
                Work::Register(r) => state == 7 && r.bits <= 64 && r.lanes.len() < 64,
                Work::Argument(c, pos) => state == 9 && c.waiting(pos),
                Work::Fold(d,n,ty) => input_type(ty) && 1 <= n <= 64 && d <= n
                    && (if d == 0 { state == 10 } else { state == 11 }),
            }
        }
    }

    impl<'s> Frame<'s> {
        spec fn held(self) -> int {
            let saved = if 4 <= self.state <= 6 { self.state - 3 }
                else if 12 <= self.state <= 14 { self.state - 11 } else { 0 };
            saved + self.pending.is_some() as int
        }

        spec fn valid(self, depth: int) -> bool {
            &&& 1 <= self.state <= 14
            &&& (self.state == 1) == (depth == 0)
            &&& self.work.fits(self.state)
        }

        pub(crate) closed spec fn fresh(self, state: u64, token: usize) -> bool {
            &&& self.state == state
            &&& self.token == token
            &&& self.pending.is_none()
            &&& self.work.fits(state)
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires work.fits(state),
    ensures r.work == work, r.fresh(state, token),
))]
fn new_frame<'s>(state: u64, token: usize, work: Work<'s>) -> Frame<'s> {
    Frame { state, token, pending: None, work }
}



impl Register {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).lanes.len() < 64, old(self).bits <= 64,
            v.lanes.len() > 0, old(c).position + old(c).tokens.len() <= 4096,
            old(c).tokens.len() > 0 ==> old(c).tokens[0].operand <= 20,
        ensures r.is_err() ==> *final(c) == *old(c) && *final(self) == *old(self),
            r.is_ok() ==> final(self).lanes.len() < 64 && final(self).bits <= 64,
            r.is_ok() ==> !v.reg && v.bits <= 64
                && final(self).bits == (if v.bits == 0 { old(self).bits } else { v.bits }),
            r.is_ok() ==> old(c).tokens.len() > 0 && final(c).position == old(c).position + 1
                && final(c).tokens@ == old(c).tokens@.skip(1),
            match r {
                Err(e) => e is Scalar || e is Width || e is Comma || e is Literal || e is Capacity,
                Ok((reply,None)) => reply == 1 && final(self).lanes@ == old(self).lanes@.push(v.lanes[0])
                    && old(c).tokens[0].operand == 8,
                Ok((reply,Some(out))) => {
                    &&& reply == 2
                    &&& old(c).tokens[0].operand == 10
                    &&& out.reg && out.bits == final(self).bits
                    &&& out.lanes@ == old(self).lanes@.push(v.lanes[0])
                    &&& 1 <= out.lanes.len() <= 64
                },
            },
    ))]
    fn lane<'s>(&mut self, c: &mut Cursor<'_>, v: Value) -> Result<(u64,Option<Value>), ExprError<'s>> {
        let item = v.lanes[0];
        let mark = read_mark(c.tokens,0,2);
        let [end, sep, next, high] = register_lane(
            v.reg, v.bits, self.bits, mark, self.lanes.len(), self.literal, item,
        );
        match end {
            1 | 2 => {}
            3 => return Err(ExprError::Literal),
            4 => return Err(ExprError::Capacity),
            5 => return Err(ExprError::Comma),
            6 => return Err(ExprError::Width),
            7 => return Err(ExprError::Scalar),
            _ => unreachable!(),
        }
        c.take(1, Slot::Operand(sep)).unwrap();
        let bits = next as u16;
        self.bits = bits;
        self.literal = high;
        self.lanes.push(item);
        if end == 1 {
            Ok((end,None))
        } else {
            let mut lanes = Vec::new();
            std::mem::swap(&mut self.lanes, &mut lanes);
            Ok((end,Some(Value { reg: true, bits, lanes })))
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r.valid(), r.frame.fresh(1,0)))]
pub(crate) fn expression<'s>() -> Expression<'s> {
    let state = generated_terminal::omega_frame([0]).1[1];
    Expression { frame: new_frame(state, 0, Work::Plain), parents: Vec::new(), saved: Vec::new() }
}

// A slot supplied by Omega must still be the top after the preceding moves.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires slot + 1 == old(stack).len(),
    ensures r == old(stack)@.last(), final(stack)@ == old(stack)@.drop_last(),
))]
fn take_operand(stack: &mut Vec<Value>, slot: u64) -> Value {
    let value = stack.swap_remove(slot as usize);
    #[cfg(verus_keep_ghost)]
    proof! { assert(ext_equal(stack@,old(stack)@.drop_last())); }
    value
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires pos <= 4,
    ensures {
        let n = if kind == 7 { 4int } else { 2 };
        &&& r[1] == n
        &&& r[0] == if pos == 0 { 1int } else if pos < n { 2 } else { 0 }
        &&& r[2] == if top == 0 { 0int } else { top - 1 }
        &&& r[3] == if pos < n { n-1-pos } else { 0 }
        &&& r[4] == if pos < n { pos+1 } else { pos as int }
    },
))]
fn request_slot(top: usize, kind: u64, pos: u64) -> [u64;5] {
    generated_ssa::omega_request_slots([top as u64,kind,pos]).1
}

// Bind the current value and read the saved suffix in the generated order.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(stack).len() >= if kind == 7 { 3usize } else { 1usize },
    ensures {
        let saved = old(stack)@;
        let (count,bound) = r;
        &&& count == if kind == 7 { 4int } else { 2 }
        &&& final(stack)@ == saved.take(saved.len()-count+1)
        &&& bound[count-1] == Some(value)
        &&& forall|i:int| 0 <= i < count-1 ==>
            #[trigger] bound[i] == Some(saved[saved.len()-count+1+i])
        &&& forall|i:int| count <= i < 4 ==> #[trigger] bound[i].is_none()
    },
))]
fn request_operands(stack: &mut Vec<Value>, value: Value, kind: u64) -> (u64,[Option<Value>;4]) {
    let [_,count,_,current,mut pos] = request_slot(stack.len(),kind,0);
    let mut bound = [None,None,None,None];
    #[cfg(verus_keep_ghost)]
    proof! { assert(ext_equal(stack@,old(stack)@.take(old(stack)@.len() as int))); }
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            count == if kind == 7 { 4 } else { 2 },
            current < 4, verus_proof_expr!(current + 1 == count),
            1 <= pos, pos <= count,
            verus_proof_expr!(old(stack).len() >= count - 1),
            verus_proof_expr!(stack@ == old(stack)@.take(old(stack)@.len() + 1 - pos)),
            verus_proof_expr!(forall|i:int| count-pos <= i < count-1 ==>
                #[trigger] bound[i] == Some(old(stack)@[old(stack)@.len()-count+1+i])),
            verus_proof_expr!(forall|i:int| count <= i < 4 ==> #[trigger] bound[i].is_none()),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases(count - pos);
        let [action,_,slot,into,next] = request_slot(stack.len(),kind,pos);
        if action == 0 {
            #[cfg(verus_keep_ghost)]
            let before: Ghost<[Option<Value>;4]> = verus_exec_expr!(Ghost(bound));
            bound[current as usize] = Some(value);
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(pos == count && current as int == count - 1);
                let saved = old(stack)@;
                assert forall|i:int| 0 <= i < count-1 implies
                    #[trigger] bound[i] == Some(saved[saved.len()-count+1+i]) by {
                    assert(bound[i] == before@[i]);
                }
                assert forall|i:int| count <= i < 4 implies
                    #[trigger] bound[i].is_none() by {
                    assert(bound[i] == before@[i]);
                }
            }
            return (count,bound);
        }
        let _prior_len = stack.len();
        bound[into as usize] = Some(take_operand(stack,slot));
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(ext_equal(stack@,old(stack)@.take((_prior_len-1) as int)));
        }
        pos = next;
    }
}

impl<'s> Expression<'s> {
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires old(self).valid(), frame.valid(old(self).parents.len() as int + 1), frame.held() == 0,
        ensures final(self).valid(), final(self).parents@ == old(self).parents@.push(old(self).frame),
            final(self).saved == old(self).saved, final(self).frame == frame,
    ))]
    fn push(&mut self, mut frame: Frame<'s>) {
        std::mem::swap(&mut self.frame, &mut frame);
        self.parents.push(frame);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(self.parents@.drop_last() == old(self).parents@);
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires old(self).parents.len() > 0,
            stacked(old(self).parents@, old(self).saved.len() as int),
        ensures final(self).valid(),
            final(self).frame == old(self).parents@.last(),
            final(self).parents@ == old(self).parents@.drop_last(),
            final(self).saved == old(self).saved,
    ))]
    fn restore(&mut self) {
        self.frame = self.parents.pop().unwrap();
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires old(self).valid(), state == 2 || state == 3 || state == 7 || state == 8,
            register == (state == 7),
        ensures final(self).valid(), final(self).parents@ == old(self).parents@.push(old(self).frame),
            final(self).saved == old(self).saved, final(self).frame.fresh(state, token),
            register ==> match final(self).frame.work {
                Work::Register(v) => v.bits == 0 && v.literal == 0 && v.lanes.len() == 0,
                _ => false,
            },
    ))]
    fn enter(&mut self, state: u64, register: bool, token: usize) {
        let work = if register {
            Work::Register(Register { bits: 0, literal: 0, lanes: Vec::new() })
        } else { Work::Plain };
        self.push(new_frame(state, token, work));
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires old(self).valid(), 1 <= count <= 64, input_type(ty),
        ensures final(self).valid(), final(self).parents@ == old(self).parents@.push(old(self).frame),
            final(self).saved == old(self).saved, final(self).frame.fresh(10, token),
            final(self).frame.work == Work::Fold(0, count, ty),
    ))]
    pub(crate) fn enter_fold(&mut self, count: usize, ty: Type, token: usize) {
        let state = generated_terminal::omega_frame([7]).1[1];
        self.push(new_frame(state, token, Work::Fold(0, count, ty)));
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).valid(), call.phase == 1, call.done == 0,
            callee.countdown.is_none(), callee.fallback.len() == 0,
            forall|i:int| 0 <= i < callee.params.len() ==> input_type(#[trigger] callee.params[i]),
            old(c).position + old(c).tokens.len() <= 4096,
        ensures final(self).valid(), final(self).saved == old(self).saved,
            r.is_ok() == (callee.params.len() > 0 || head_mark(old(c).tokens@,0) == 5),
            match r {
                Err(n) => n == 5 && *final(c) == *old(c) && *final(self) == *old(self),
                Ok(Some(done)) => callee.params.len() == 0 && done.closed() && done.callee == callee
                    && *final(self) == *old(self)
                    && final(c).position == old(c).position + 1 && final(c).tokens@ == old(c).tokens@.skip(1),
                Ok(None) => callee.params.len() > 0 && *final(c) == *old(c)
                    && final(self).parents@ == old(self).parents@.push(old(self).frame)
                    && final(self).frame.fresh(9, token)
                    && match final(self).frame.work {
                        Work::Argument(a, pos) => pos == 0 && a.schedule.done == 1
                            && a.callee == callee && a.args.len() == 0,
                        _ => false,
                    },
            },
    ))]
    pub(crate) fn enter_call(&mut self, c: &mut Cursor<'_>, callee: &'s Compiled,
        mut call: Call, token: usize) -> Result<Option<Box<Invocation<'s>>>,u64>
    {
        let event = call.next(callee);
        let invocation = Box::new(Invocation { callee, args: Vec::with_capacity(callee.inputs), schedule: call });
        match event {
            Some(CallItem::Argument(_mark, pos)) => {
                #[cfg(verus_keep_ghost)]
                proof! { assert(_mark == 0); }
                let state = generated_terminal::omega_frame([5]).1[1];
                self.push(new_frame(state, token, Work::Argument(invocation, pos)));
                Ok(None)
            }
            Some(CallItem::Close(mark)) => {
                if c.take(1,Slot::Operand(mark)).is_err() { return Err(mark); }
                Ok(Some(invocation))
            }
            _ => unreachable!(),
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).valid(), old(scope).valid(), started <= 64,
            (plan.action,plan.consume) == reduce_at(old(self).frame.state,head_mark(old(c).tokens@,0),
                value.reg,old(self).frame.pending.is_some(),true),
            plan.kind == child_kind(plan.action),
            plan.consume <= old(c).tokens.len(), plan.next == old(c).position + plan.consume, !(plan.action is Return),
            value.lanes.len() > 0, value.bits <= 4096,
            old(c).position + old(c).tokens.len() <= 4096,
            old(c).tokens.len() > 0 ==> old(c).tokens[0].operand <= 20,
        ensures final(scope).valid(), final(scope).outer == old(scope).outer, final(scope).rows == old(scope).rows,
            match r {
                Ok(ExprStep::Read | ExprStep::NextArgument) => *final(route) == 0,
                Ok(ExprStep::Resume(_)) => *final(route) == 1,
                Ok(ExprStep::Request(_)) => *final(route) == 2 || *final(route) == 3,
                Ok(ExprStep::Fold(None,_)) => *final(route) == 4,
                Ok(ExprStep::Fold(Some(copy),_)) => *final(route) == if copy.action == 0 { 6int } else { 5 },
                Err(_) => true,
            },
            if r matches Ok(ExprStep::Fold(None,_)) {
                final(scope).bits == 0 && final(scope).current.is_none()
            } else { *final(scope) == *old(scope) },
            r.is_ok() ==> final(self).valid() && suffix_of(*old(c),*final(c))
                && if expression_closes(r.unwrap()) {
                    &&& old(self).parents.len() > 0
                    &&& final(self).parents@ == old(self).parents@.drop_last()
                    &&& final(self).frame == old(self).parents@.last()
                } else { final(self).parents == old(self).parents },
            match plan.action {
                Child::Reject => r == Err(ExprError::Delimiter) && *final(c) == *old(c),
                Child::Apply => matches!(r, Ok(ExprStep::Request(EvalRequest::Apply(..)))),
                Child::Save(next) => r == Ok(ExprStep::Read)
                    && final(c).position == old(c).position + 1
                    && final(c).tokens@ == old(c).tokens@.skip(1)
                    && final(self).saved@ == old(self).saved@.push(value)
                    && final(self).frame.state == next && final(self).frame.pending.is_none()
                    && final(self).frame.work == old(self).frame.work,
                Child::Select(eq) => matches!(r, Ok(ExprStep::Request(EvalRequest::Select(_,b,_))) if b == eq),
                Child::Start | Child::Update => match old(self).frame.work {
                    Work::Fold(d,_,ty) => {
                        let mark = if d == 0 { 20u64 } else { 5 };
                        if !bindable(value,ty) {
                            *old(c) == *final(c) && match r {
                                Err(ExprError::Seed) => d == 0,
                                Err(ExprError::Update(i)) => i + 1 == d,
                                _ => false,
                            }
                        } else if head_mark(old(c).tokens@,0) != mark {
                            *old(c) == *final(c) && r == Err(ExprError::Mark(mark,0))
                        } else { matches!(r, Ok(ExprStep::Fold(..))) }
                    },
                    _ => false,
                },
                Child::Argument => match old(self).frame.work {
                    Work::Argument(call,i) => {
                        let mark = if i + 1 < call.callee.params.len() { 8u64 } else { 5 };
                        if !bindable(value,call.callee.params[i as int]) {
                            *final(c) == *old(c) && r == Err(ExprError::Argument(old(self).frame.token,i,call.callee))
                        } else if head_mark(old(c).tokens@,0) != mark {
                            *final(c) == *old(c) && r == Err(ExprError::Mark(mark,0))
                        } else { r.is_ok() }
                    },
                    _ => false,
                },
                Child::Byte => match r {
                    Ok(ExprStep::Request(EvalRequest::Read(..))) => true,
                    Err(e) => *old(c) == *final(c) &&
                        byte_failure(old(c).tokens@,value.reg,value.bits) == Some(e),
                    _ => false,
                },
                Child::InvalidComparison => r == Err(ExprError::Comparison)
                    && final(c).position == old(c).position + 1
                    && final(c).tokens@ == old(c).tokens@.skip(1),
                Child::Extend(op) => r == Ok(ExprStep::Read)
                    && final(c).position == old(c).position + 1
                    && final(c).tokens@ == old(c).tokens@.skip(1)
                    && final(self).frame.pending == Some((op,old(c).position))
                    && final(self).saved@ == old(self).saved@.push(value),
                _ => true,
            },
            match r {
                Err(ExprError::Argument(token,i,callee)) => {
                    &&& token == old(self).frame.token && *final(c) == *old(c)
                    &&& match old(self).frame.work {
                        Work::Argument(a, pos) => a.callee == callee && i == pos && i+1 == a.schedule.done
                            && i < a.callee.params.len() && !bindable(value,a.callee.params[i as int]),
                        _ => false,
                    }
                },
                Err(ExprError::Seed) => match old(self).frame.work {
                    Work::Fold(d,_,ty) => d == 0 && !bindable(value,ty) && *final(c) == *old(c),
                    _ => false,
                },
                Err(ExprError::Update(i)) => match old(self).frame.work {
                    Work::Fold(d,_,ty) => i+1 == d && !bindable(value,ty) && *final(c) == *old(c),
                    _ => false,
                },
                Err(_) => true,
                Ok(step) => match step {
                    ExprStep::Resume(v) => {
                        &&& final(self).saved == old(self).saved
                        &&& final(c).position == old(c).position + 1
                        &&& v.lanes.len() > 0 && v.bits <= 4096
                        &&& if old(self).frame.state == 2 {
                            old(c).tokens[0].operand == 5 && v == value
                        } else {
                            &&& old(c).tokens[0].operand == 10 && v.reg
                            &&& match old(self).frame.work {
                                Work::Register(reg) => v.lanes@ == reg.lanes@.push(value.lanes[0])
                                    && v.bits == (if value.bits == 0 { reg.bits } else { value.bits }),
                                _ => false,
                            }
                        }
                    },
                    ExprStep::Request(EvalRequest::Apply(pos,op,p)) => old(self).frame.pending == Some((op,pos))
                        && final(self).frame.pending.is_none() && p[1] == value && *final(c) == *old(c)
                        && old(self).saved.len() > 0 && p[0] == old(self).saved@.last()
                        && final(self).parents == old(self).parents && final(self).saved@ == old(self).saved@.drop_last()
                        && final(self).frame.work == old(self).frame.work
                        && final(self).frame.token == old(self).frame.token,
                    ExprStep::NextArgument => {
                        let ts = old(c).tokens@;
                        &&& ts.len() > 0 && ts[0].operand == 8
                        &&& final(c).position == old(c).position + 1 && final(c).tokens@ == ts.skip(1)
                        &&& final(self).frame.token == old(self).frame.token
                        &&& final(self).saved == old(self).saved && final(self).parents == old(self).parents
                        &&& match (old(self).frame.work,final(self).frame.work) {
                            (Work::Argument(prior, pos),Work::Argument(a, next)) =>
                                next == pos+1 && prior.schedule.done != prior.callee.params.len()
                                && a.appended(*prior,value),
                            _ => false,
                        }
                    },
                    ExprStep::Request(EvalRequest::Inline(token,done)) => {
                        let ts = old(c).tokens@;
                        &&& ts.len() > 0 && ts[0].operand == 5
                        &&& final(c).position == old(c).position + 1 && final(c).tokens@ == ts.skip(1)
                        &&& token == old(self).frame.token && final(self).saved == old(self).saved
                        &&& done.closed() && match old(self).frame.work {
                            Work::Argument(prior, _) =>
                                prior.schedule.done == prior.callee.params.len() && done.appended(*prior,value),
                            _ => false,
                        }
                    },
                    ExprStep::Fold(next,v) => {
                        let ts = old(c).tokens@;
                        &&& final(self).saved == old(self).saved
                        &&& ts.len() > 0 && final(c).position == old(c).position + 1
                        &&& final(c).tokens@ == ts.skip(1)
                        &&& match old(self).frame.work {
                            Work::Fold(d,n,ty) => {
                                &&& ts[0].operand == if d == 0 { 20int } else { 5 }
                                &&& bound_value(value,ty,v) && d <= n && next.is_some() == (d < n)
                                &&& if let Some(copy) = next {
                                    &&& copy.round == d && copy.next == d+1 && d < n
                                    &&& final(self).frame.work == Work::Fold((d+1) as usize,n,ty)
                                    &&& (copy.action != 0) == old(scope).fold_ready(d,started,v)
                                    &&& copy.action <= 2
                                    &&& (copy.action == 1) == (copy.action != 0 && d == 0)
                                    &&& copy.dest == if copy.action == 1 { 1int } else { 0 }
                                    &&& copy.source == if copy.action == 2 { 1int } else { 0 }
                                } else { true }
                            },
                            _ => false,
                        }
                    },
                    ExprStep::Request(EvalRequest::Select(token,eq,p)) => {
                        let s = old(self).saved@;
                        &&& token == old(self).frame.token && eq == (old(self).frame.state == 14)
                        &&& s.len() >= 3 && final(self).saved@ == s.take(s.len()-3)
                        &&& p[3] == value && p[2] == s[s.len()-1]
                        &&& p[1] == s[s.len()-2] && p[0] == s[s.len()-3]
                    },
                    ExprStep::Request(EvalRequest::Read(token,query)) => {
                        let ts = old(c).tokens@;
                        &&& old(self).frame.state == 8 && token == old(self).frame.token
                        &&& !value.reg && value.bits <= 64 && query.axis == value.lanes[0]
                        &&& ts.len() >= 3 && ts[0].operand == 8 && ts[2].operand == 5
                        &&& ts[1].decoded.is_some() && match query.table {
                            Table::Text(text) => text@ == ts[1].decoded.unwrap()@,
                            _ => false,
                        }
                        &&& final(c).position == old(c).position + 3 && final(c).tokens@ == ts.skip(3)
                        &&& final(self).saved == old(self).saved
                    },
                    ExprStep::Read => final(self).parents == old(self).parents
                        && final(self).frame.token == old(self).frame.token
                        && (old(self).frame.state >= 9 ==> final(self).frame.work == old(self).frame.work),
                },
            },
    ))]
    fn reduce_child<'a>(&mut self, c: &mut Cursor<'a>, value: Value, plan: Reduction, scope: &mut Lexical<'a>,
        started: u64, route: &mut u64)
        -> Result<ExprStep<'a,'s>, ExprError<'s>>
    {
        let f = &mut self.frame;
        let at = c.position;
        let action = plan.action;
        if plan.consume != 0 {
            c.tokens = &c.tokens[plan.consume..];
        }
        c.position = plan.next;
        // Forward the local transition reply to the production unwind rule.
        let mut reply = 0;
        let step = match action {
            Child::Fetch | Child::Return => unreachable!(),
            Child::Apply | Child::Select(_) => {
                let (count,parts) = request_operands(&mut self.saved,value,plan.kind);
                let request = match (count,action,parts) {
                    (2,Child::Apply,[Some(left),Some(right),None,None]) => {
                        let (op, token) = f.pending.take().unwrap();
                        EvalRequest::Apply(token,op,[left,right])
                    },
                    (4,Child::Select(eq),[Some(left),Some(right),Some(yes),Some(no)]) => {
                        EvalRequest::Select(f.token,eq,[left,right,yes,no])
                    },
                    _ => unreachable!(),
                };
                ExprStep::Request(request)
            }
            Child::Reject => return Err(ExprError::Delimiter),
            Child::Extend(op) => {
                f.pending = Some((op, at));
                self.saved.push(value);
                ExprStep::Read
            }
            Child::Resume => ExprStep::Resume(value),

            Child::InvalidComparison => return Err(ExprError::Comparison),
            Child::Save(next) => {
                f.state = next;
                self.saved.push(value);
                ExprStep::Read
            }
            Child::Lane => {
                let Work::Register(reg) = &mut f.work else { unreachable!() };
                let (event, completed) = reg.lane(c, value)?;
                reply = event;
                match completed {
                    Some(register) => ExprStep::Resume(register),
                    None => ExprStep::Read,
                }
            }
            Child::Byte => ExprStep::Request(EvalRequest::Read(f.token,TableRead {
                axis: value.lanes[0], table: Table::Text(c.byte_tail(value.reg,value.bits)?),
            })),
            Child::Argument => {
                let mut work = Work::Plain;
                std::mem::swap(&mut f.work, &mut work);
                let Work::Argument(mut call, i) = work else { unreachable!() };
                let (mark,next) = match call.schedule.next(call.callee) {
                    Some(CallItem::Argument(mark,next)) => (mark,next),
                    Some(CallItem::Close(mark)) => (mark,0),
                    _ => unreachable!(),
                };
                let typed = value.typed(call.callee.params[i]);
                let [action,consume,next,advance] =
                    call_argument(typed.is_some(),mark,read_mark(c.tokens,0,2),next);
                match action {
                    0 => return Err(ExprError::Argument(f.token,i,call.callee)),
                    1 => return Err(ExprError::Mark(mark,0)),
                    _ => {}
                }
                let v = typed.unwrap();
                c.take(consume as usize,Slot::Span).unwrap();
                #[cfg(verus_keep_ghost)]
                let prefix: Ghost<Seq<Atom>> = verus_exec_expr!(Ghost(call.args@));
                call.args.extend_from_slice(&v.lanes);
                #[cfg(verus_keep_ghost)]
                proof! {
                    let n = prefix@.len();
                    assert(parameter_base(call.callee.params@, i+1) == call.args.len());
                    assert(ext_equal(call.args@.take(n as int), prefix@));
                    assert forall|j:int| 0 <= j < v.lanes.len() implies
                        #[trigger] call.args@[n+j] == word_at(value,j) by {
                        assert(call.args@[n+j] == v.lanes@[j]);
                    }
                }
                reply = advance;
                match action {
                    2 => {
                        f.work = Work::Argument(call, next as usize);
                        ExprStep::NextArgument
                    }
                    3 => ExprStep::Request(EvalRequest::Inline(f.token,call)),
                    _ => unreachable!(),
                }
            }
            Child::Start | Child::Update => {
                let Work::Fold(done, count, ty) = f.work else { unreachable!() };
                let typed = value.typed(ty);
                let [event,mark,index,copy_action,dest,source,state] =
                    scope.fold_round(count,done,typed.as_ref(),started);
                if event == 0 { return Err(ExprError::Seed); }
                if event == 1 { return Err(ExprError::Update(index as usize)); }
                let value = typed.unwrap();
                if c.take(1, Slot::Operand(mark)).is_err() {
                    return Err(ExprError::Mark(mark,0));
                }
                reply = event;
                if event == 3 {
                    f.work = Work::Fold(index as usize, count, ty);
                    f.state = state;
                    ExprStep::Fold(Some(FoldCopy {
                        round: done, next: index, action: copy_action, dest: dest as usize, source: source as usize,
                    }), value)
                } else {
                    ExprStep::Fold(None, value)
                }
            }
        };
        let copy = match &step { ExprStep::Fold(Some(copy),_) => copy.action, _ => 0 };
        let (next, action) = plan.continuation(reply,copy);
        *route = next;
        match action {
            0 => (),
            1 => self.restore(),
            _ => {
                self.restore();
                scope.close();
            }
        }
        Ok(step)
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    spec fn byte_failure<'s>(ts: Seq<Token<'_>>, reg: bool, bits: u16) -> Option<ExprError<'s>> {
        if reg || bits > 64 { Some(ExprError::Index) }
        else if head_mark(ts,0) != 8 { Some(ExprError::Mark(8,0)) }
        else if ts.len() < 2 || ts[1].decoded.is_none() { Some(ExprError::Text) }
        else if head_mark(ts,2) != 5 { Some(ExprError::Mark(5,2)) }
        else { None }
    }
}

impl<'a> Cursor<'a> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).position + old(self).tokens.len() <= 4096,
        ensures byte_failure(old(self).tokens@,reg,bits) == match r { Ok(_) => None, Err(e) => Some(e) },
            r.is_err() ==> *final(self) == *old(self),
            r.is_ok() ==> old(self).tokens.len() >= 3
                && r.unwrap()@ == old(self).tokens[1].decoded.unwrap()@
                && final(self).position == old(self).position + 3
                && final(self).tokens@ == old(self).tokens@.skip(3),
    ))]
    fn byte_tail<'s>(&mut self, reg: bool, bits: u16) -> Result<&'a [u8],ExprError<'s>> {
        let ts = self.tokens;
        let mut request = [reg as u64,bits as u64,21,2,21];
        let mut bytes: Option<&'a Vec<u8>> = None;
        loop {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                verus_proof_expr!(*self == *old(self) && ts == self.tokens && self.position + ts.len() <= 4096),
                verus_proof_expr!(request[0] == reg as u64 && request[1] == bits as u64 && request[3] <= 2),
                verus_proof_expr!(request[2] != 21 ==> (request[2] == 8) == (head_mark(ts@,0) == 8)),
                verus_proof_expr!(request[3] != 2 ==> request[2] == 8
                    && (request[3] == 1) == bytes.is_some()
                    && match bytes {
                        Some(value) => ts.len() > 1 && match &ts[1].decoded {
                            Some(decoded) => decoded@ == value@,
                            None => false,
                        },
                        None => ts.len() <= 1 || ts[1].decoded.is_none(),
                    }),
                verus_proof_expr!(request[4] != 21 ==> request[2] == 8 && request[3] == 1
                    && (request[4] == 5) == (head_mark(ts@,2) == 5)),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases(verus_proof_expr!((request[2] == 21) as int
                + (request[3] == 2) as int + (request[4] == 21) as int));
            let [code,span,offset,slot] = generated_operand::omega_text_end(request).1;
            match code {
                32 | 34 => {
                    let mark = operand_mark(requested_operand(ts,span as usize));
                    let seen = if mark == 21 { 0 } else { mark };
                    request[slot as usize] = seen;
                },
                33 => {
                    bytes = match requested_operand(ts,span as usize) {
                        Some(arg) => arg.decoded.as_ref(),
                        None => None,
                    };
                    request[slot as usize] = bytes.is_some() as u64;
                },
                1 => {
                    self.take(span as usize,Slot::Span).unwrap();
                    return Ok(bytes.unwrap().as_slice());
                },
                0 => return Err(ExprError::Index),
                31 => return Err(ExprError::Text),
                n => return Err(ExprError::Mark(n,offset as usize)),
            }
        }
    }
}

#[derive(Debug, PartialEq, Eq)]
pub enum CallItem {
    Argument(u64, usize), Close(u64), Node(usize), Premise(usize), Check(usize), Result(usize),
}

pub struct Call {
    pub(crate) phase: u64,
    pub(crate) done: usize,
}

#[cfg(verus_keep_ghost)]
verus! {
    impl Call {
        pub closed spec fn valid(&self, n: [usize;5]) -> bool {
            &&& 1 <= self.phase <= 5
            &&& self.done <= n[self.phase - 1]
        }

        // The independent schedule counts the closing parenthesis as one event.
        pub closed spec fn rank(&self, n: [usize;5]) -> int {
            self.done as int + (if self.phase > 1 { n[0]+1 } else { 0 })
                + (if self.phase > 2 { n[1] as int } else { 0 })
                + (if self.phase > 3 { n[2] as int } else { 0 })
                + (if self.phase > 4 { n[3] as int } else { 0 })
        }

        pub closed spec fn event(&self, n: [usize;5], e: Option<CallItem>) -> bool {
            let p = self.rank(n);
            let nodes = n[0]+1;
            let premises = nodes+n[1];
            let checks = premises+n[2];
            let results = checks+n[3];
            match e {
                Some(CallItem::Argument(mark,i)) =>
                    i == p && i < n[0] && mark == (if i == 0 { 0int } else { 8 }),
                Some(CallItem::Close(mark)) => p == n[0] && mark == 5,
                Some(CallItem::Node(i)) => p == nodes+i && i < n[1],
                Some(CallItem::Premise(i)) => p == premises+i && i < n[2],
                Some(CallItem::Check(i)) => p == checks+i && i < n[3],
                Some(CallItem::Result(i)) => p == results+i && i < n[4],
                None => p == results+n[4],
            }
        }
    }
}

#[derive(Debug,PartialEq,Eq)]
pub(crate) enum CallError { Hidden, Shape }

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires stage <= 3,
    ensures r.0 == if stage == 0 {
        if range.first > range.limit || range.limit > 4096 || range.limit == 0
            || (path == 0 && range.first == range.limit) { 0int } else { 5 }
    } else if stage == 3 {
        if reply || fallback > 0 { 2 } else { 1 }
    } else if slot == 0 || slot > range.limit { 0 }
        else if stage == 2 { if reply { 4 } else { 0 } }
        else if path > 0 { 3 } else if slot > range.first { 4 } else { 0 },
    r.0 == 3 || r.0 == 4 ==> slot > 0 && slot <= range.limit && r.1 == slot - 1,
    r.0 != 3 && r.0 != 4 ==> r.1 == 0,
))]
pub(crate) fn call_request(slot: usize, range: CallRange, path: usize, stage: u64,
    reply: bool, fallback: usize) -> (u64, usize) {
    let [action,index] = generated_program::omega_call([
        slot as u64, range.first as u64, range.limit as u64, path as u64, stage, reply as u64,
        fallback as u64,
    ]).1;
    (action,index as usize)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires request <= 5,
    ensures r == if call {
        match request { 5 => 1u64, 3 => 2, 4 => 3, _ => 0 }
    } else {
        match request { 3 => 1u64, 4 => 2, _ => 0 }
    },
))]
pub(crate) fn resolution(call: bool, request: u64) -> u64 {
    generated_control::omega_resolution([call as u64,request]).1[0]
}

#[derive(Clone,Copy)]
pub(crate) struct Scope<'s> {
    pub exports: &'s Exports<'s>,
    pub range: CallRange,
}

#[cfg(verus_keep_ghost)]
verus! {
    type CallVisible = spec_fn(int) -> bool;

    impl Compiled {
        pub(crate) closed spec fn spelling(&self) -> Seq<u8> { vstd::utf8::encode_utf8(self.name@) }
        pub closed spec fn sizes(&self) -> [usize;5] {
            [self.params.len(), self.nodes.len(), self.requires.len(), self.checks.len(), self.result.len()]
        }
    }

    impl<'s> Scope<'s> {
        pub closed spec fn ready(&self) -> bool { self.exports.ready() }
    }

    impl<'a> Exports<'a> {
        pub closed spec fn ready(&self) -> bool {
            &&& self.aligned()
            &&& forall|i:int,j:int| 0 <= i < self.funcs.values.len() &&
                0 <= j < self.funcs.values@[i].params.len() ==>
                    input_type(#[trigger] self.funcs.values@[i].params@[j])
        }
    }

    pub(crate) closed spec fn accessible(paths: Seq<&[Token<'_>]>, first: usize, limit: usize, i: int, p: &[Token<'_>]) -> bool {
        &&& first <= limit <= 4096 && 0 <= i < limit
        &&& if p.len() == 0 { first <= i }
            else { i < paths.len() && paths[i].len() == p.len()
                && forall|k:int| 0 <= k < p.len() ==>
                    #[trigger] paths[i][k].raw.spec_bytes() == p[k].raw.spec_bytes() }
    }

    // Interpret the call independently of the schedule. The name and path
    // come from the source operand, including the module separators.
    spec fn call_read<'a,'s>(prior: Option<Scope<'s>>, name: &'a str, path: &'a [Token<'a>],
        token: usize, tail: Cursor<'a>, next: Expression<'s>,
        out: Result<Option<Box<Invocation<'s>>>,ReadError<'a,'s>>) -> bool
    {
        let hidden = out == Err(ReadError::Call(CallError::Hidden,name,token));
        match prior {
            None => hidden,
            Some(env) => {
                let exports = env.exports;
                &&& !exports.funcs.contains(name.spec_bytes()) ==> hidden
                &&& forall|i:int| 0 <= i < exports.funcs.keys.len()
                    && #[trigger] exports.funcs.keys@[i]@ == name.spec_bytes() ==> {
                    let f = exports.funcs.values[i];
                    if !accessible(exports.paths@,env.range.first,env.range.limit,i,path) {
                        hidden
                    } else if f.countdown.is_some() || f.fallback.len() > 0 {
                        out == Err(ReadError::Call(CallError::Shape,name,token))
                    } else if f.params.len() > 0 {
                        &&& out == Ok(None) && next.frame.token == token
                        &&& match next.frame.work {
                            Work::Argument(a,0) => *a.callee == f && a.args.len() == 0,
                            _ => false,
                        }
                    } else if head_mark(tail.tokens@,0) == 5 {
                        match out { Ok(Some(a)) => *a.callee == f && a.closed(), _ => false }
                    } else {
                        out == Err(ReadError::Action(ExprError::Mark(5,0)))
                    }
                }
            }
        }
    }
}

impl<'a> Scope<'a> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.ready(),
        ensures
            !self.exports.funcs.contains(name.spec_bytes()) ==> r == Err(CallError::Hidden),
            forall|i:int| 0 <= i < self.exports.funcs.keys.len() && #[trigger] self.exports.funcs.keys@[i]@ == name.spec_bytes()
                ==> {
                    let target = self.exports.funcs.values[i];
                    let visible = accessible(self.exports.paths@,self.range.first,self.range.limit,i,path);
                    let looped = target.countdown.is_some();
                    let paired = target.fallback.len() > 0;
                    &&& (r == Err(CallError::Hidden)) == !visible
                    &&& (r == Err(CallError::Shape)) == (visible && (looped || paired))
                    &&& r.is_ok() == (visible && !looped && !paired)
                    &&& r.is_ok() ==> *r.unwrap().0 == target
                },
            r.is_ok() ==> {
                let (f,plan) = r.unwrap();
                &&& plan.phase == 1 && plan.done == 0
                &&& f.countdown.is_none() && f.fallback.len() == 0
                &&& forall|j:int| 0 <= j < f.params.len() ==> input_type(#[trigger] f.params@[j])
            },
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
    pub(crate) fn resolve_call(self, name: &str, path: &[Token<'_>])
        -> Result<(&'a Compiled,Call),CallError>
    {
        let table = &self.exports.funcs;
        let (mut stage,mut slot,mut reply,mut fallback) = (0,0,false,0);
        let mut target: Option<&'a Compiled> = None;
        #[cfg(verus_keep_ghost)]
        let visible: Ghost<CallVisible> = verus_exec_expr!(Ghost(|i:int| accessible(self.exports.paths@,
            self.range.first,self.range.limit,i,path)));
        loop {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                stage <= 3,
                verus_proof_expr!(self.ready() && table == &self.exports.funcs),
                verus_proof_expr!(stage >= 1 ==> self.range.first <= self.range.limit
                    && 0 < self.range.limit <= 4096 && (path.len() > 0 || self.range.first < self.range.limit)
                    && (slot == 0) == !table.contains(name.spec_bytes())
                    && (slot > 0 ==> slot <= table.values.len()
                        && table.keys@[slot-1]@ == name.spec_bytes())
                    && (forall|i:int| 0 <= i < table.keys.len() && #[trigger] table.keys@[i]@ == name.spec_bytes()
                        ==> slot == i+1)),
                verus_proof_expr!(stage == 2 ==> path.len() > 0 && 0 < slot <= self.range.limit
                    && reply == (self.exports.paths@[slot-1].len() == path.len()
                        && forall|k:int| 0 <= k < path.len() ==>
                            #[trigger] self.exports.paths@[slot-1][k].raw.spec_bytes() == path[k].raw.spec_bytes())),
                verus_proof_expr!(stage == 3 ==> target.is_some() && 0 < slot <= table.values.len()
                    && target.unwrap() == &table.values@[slot-1]
                    && visible@(slot-1)
                    && reply == target.unwrap().countdown.is_some()
                    && fallback == target.unwrap().fallback.len()),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases(3-stage);
            let (action,index) = call_request(slot,self.range,path.len(),stage,reply,fallback);
            match action {
                5 => {
                    slot = table.slot(name).unwrap_or(0);
                },
                3 => {
                    reply = same_path(self.exports.paths[index],path);
                },
                4 => {
                    let function = &table.values[index];
                    #[cfg(verus_keep_ghost)]
                    proof! { assert(accessible(self.exports.paths@,self.range.first,self.range.limit,index as int,path)); }
                    target = Some(function);
                    reply = function.countdown.is_some();
                    fallback = function.fallback.len();
                },
                1 => return Ok((target.unwrap(),Call { phase:action, done:0 })),
                2 => return Err(CallError::Shape),
                _ => return Err(CallError::Hidden),
            }
            stage = resolution(true,action);
        }
    }
}

impl Call {

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).valid(callee.sizes()),
        ensures final(self).valid(callee.sizes()), old(self).event(callee.sizes(),r),
            final(self).rank(callee.sizes()) == old(self).rank(callee.sizes()) + if r.is_some() { 1int } else { 0 },
    ))]
    pub fn next(&mut self, callee: &Compiled) -> Option<CallItem> {
        let counts = [callee.params.len(),callee.nodes.len(),callee.requires.len(),
            callee.checks.len(),callee.result.len()];
        #[cfg(verus_keep_ghost)]
        proof! { assert(ext_equal(counts,callee.sizes())); }
        self.step(counts)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).valid(counts),
        ensures final(self).valid(counts), old(self).event(counts,r),
            final(self).rank(counts) == old(self).rank(counts) + if r.is_some() { 1int } else { 0 },
    ))]
    pub(crate) fn step(&mut self, counts: [usize;5]) -> Option<CallItem> {
        let [parameters,nodes,premises,checks,results] = counts;
        let [action,pos,mark,phase,done] = generated_operand::omega_call_step([
            self.phase,self.done as u64,parameters as u64,nodes as u64,premises as u64,
            checks as u64,results as u64,
        ]).1;
        if action == 7 { return None; }
        self.phase = phase;
        self.done = done as usize;
        let i = pos as usize;
        Some(match action {
            1 => CallItem::Argument(mark,i),
            2 => CallItem::Node(i),
            3 => CallItem::Premise(i),
            4 => CallItem::Check(i),
            5 => CallItem::Result(i),
            _ => CallItem::Close(mark),
        })
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures ext_equal(r, if !fits { [0u64,0,0,0] } else if want != seen { [1,0,0,0] }
        else if want == 5 { [3,1,0,2] } else { [2,1,next as u64,1] }),
))]
fn call_argument(fits: bool, want: u64, seen: u64, next: usize) -> [u64;4] {
    generated_validation::omega_call_argument([fits as u64,want,seen,next as u64]).1
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == actual(atom,args@,temps@),
))]
pub fn call_source(atom: Atom, args: &[Atom], temps: &[Atom]) -> Option<Atom> {
    let source = [atom;4];
    let words = call_words(source,1,args,temps)?;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(source[0] == atom);
        assert(actual(source[0],args@,temps@) == Some(words[0]));
    }
    Some(words[0])
}

type CallBound = (Edge, Option<Origin>);

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn mapped_bound(b: CallBound, a: Seq<Atom>, t: Seq<Atom>) -> Option<CallBound> {
        let x = actual(b.0.0,a,t);
        let y = actual(b.0.1,a,t);
        if x.is_some() && y.is_some() { Some(((x.unwrap(),y.unwrap()),b.1)) } else { None }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == mapped_bound(b,args@,temps@),
))]
fn call_bound(b: CallBound, args: &[Atom], temps: &[Atom]) -> Option<CallBound> {
    let ((x, y), reason) = b;
    let zero = Atom::Const(0);
    let [left,right,_,_] = call_words([x,y,zero,zero],2,args,temps)?;
    Some(((left,right),reason))
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires capacity <= 4096,
    ensures r == (count <= capacity),
))]
pub fn check_room(count: usize, capacity: usize) -> bool {
    generated_operand::omega_room([count as u64, capacity as u64]).1[0] == 1
}

#[derive(Clone, Copy)]
pub enum Primary<'a> {
    Child(u64, bool),
    Literal(u64),
    Qualified(&'a str, &'a [Token<'a>]),
    Fold,
    Name(&'a str),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PrefixError<'a> {
    Operand, Eof, Literal, Shift, Range, Fold, Projection,
    Identifier(&'a str), Shadow(&'a str), Open(&'a str),
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn head_mark(ts: Seq<Token<'_>>, i: int) -> u64 {
        if 0 <= i < ts.len() { ts[i].operand } else { 0 }
    }

    pub open spec fn colon_pair(ts: Seq<Token<'_>>, i: int) -> bool {
        0 <= i < ts.len() && ts[i].raw.spec_bytes().len() == 2
            && ts[i].raw.spec_bytes()[0] == b':' && ts[i].raw.spec_bytes()[1] == b':'
    }

    // Classify directly from the source tokens, independently of the intermediate actions.
    pub open spec fn prefix_at(ts: Seq<Token<'_>>, binding: Option<(&[u8], u64)>,
        pair: bool, lane: bool, folding: bool) -> (int, int)
    recommends ts.len() > 0
    {
        let a = ts[0].operand;
        let b = head_mark(ts, 1);
        if names_width(ts[0].raw.spec_bytes(), binding) { (2, if b == 11 { 3 } else { 1 }) }
        else if a == 1 { (3, 1) }
        else if a == 2 && b == 1 { (4, 2) }
        else if a == 9 { (12, 1) }
        else if 3 <= a <= 8 { (0, 1) }
        else if a != 2 && ts[0].kind == 2 { (2, if b == 11 { 3 } else { 1 }) }
        else if a != 2 && ts[0].kind != 1 { (0, 1) }
        else if colon_pair(ts, 1) { (5, 1) }
        else if a == 14 {
            let correct = if pair { b == 15 && head_mark(ts, 2) == 16 } else { b != 15 };
            (if correct { 1 } else { 10 }, if b == 15 { 3 } else { 1 })
        }
        else if a == 13 && b == 1 { (6, 2) }
        else if a == 12 && b == 1 && head_mark(ts, 3) == 17 {
            if lane { (8, 1) } else if folding { (9, 1) } else { (7, 2) }
        }
        else { (1, 1) }
    }

    pub open spec fn well_named(t: Token<'_>, binding: Option<(&[u8], u64)>) -> bool {
        t.kind == 1 && t.operand != 14 && !names_width(t.raw.spec_bytes(), binding)
    }

    pub open spec fn path_prefix(ts: Seq<Token<'_>>, binding: Option<(&[u8], u64)>, i: int) -> bool {
        forall|j:int| 0 <= j < i ==> (if j % 2 == 0 { well_named(#[trigger] ts[j], binding) }
            else { colon_pair(ts,j) })
    }

    pub open spec fn path_failure(ts: Seq<Token<'_>>, binding: Option<(&[u8], u64)>,
        i: int, error: PrefixError<'_>) -> bool {
        &&& 0 <= i <= ts.len() && i % 2 == 0 && path_prefix(ts,binding,i)
        &&& match error {
            PrefixError::Eof => i == ts.len(),
            PrefixError::Identifier(raw) => i < ts.len() && raw == ts[i].raw
                && !well_named(ts[i],binding) && !names_width(raw.spec_bytes(),binding),
            PrefixError::Shadow(raw) => i < ts.len() && raw == ts[i].raw
                && names_width(raw.spec_bytes(),binding),
            PrefixError::Open(raw) => i < ts.len() && well_named(ts[i],binding)
                && !colon_pair(ts,i+1) && head_mark(ts,i+1) != 1
                && raw == if i+1 < ts.len() { ts[i+1].raw } else { "" },
            _ => false,
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == names_width(s.spec_bytes(), binding),
))]
fn bound_spelling(s: &str, binding: Option<(&[u8], u64)>) -> bool {
    let key = match binding { Some((k, _)) => Some(k), None => None };
    same_name(s.as_bytes(), key)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == match t { None => 0, Some(token) => token.operand },
))]
fn operand_mark(t: Option<&Token<'_>>) -> u64 {
    token_mark(t,2)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires stage <= 3, a <= 20,
    ensures
        r == if stage == 0 { if binding { 1int } else { 0 } }
            else if stage == 1 {
                if binding || a == 2 || ((a == 0 || a >= 10) && (kind == 1 || kind == 2)) { 2 } else { 0 }
            } else if stage == 2 {
                if !binding && (a == 2 && next != 1 || (a == 0 || a >= 10) && kind == 1) { 3 } else { 0 }
            } else if binding || kind != 1 || qualified { 0 }
            else if a == 14 && next == 15 && pair { 3 }
            else if a == 12 && next == 1 { 4 }
            else { 0 },
))]
pub(crate) fn primary_request(stage: u64, a: u64, kind: u64, binding: bool, next: u64,
    qualified: bool, pair: bool) -> usize
{
    lexer::generated_vocabulary::omega_lookahead([
        stage,a,kind,binding as u64,next,qualified as u64,pair as u64,
    ]).1[0] as usize
}

// Consume a requested one-based slot. An absent token has mark zero.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_some() == (0 < slot <= ts.len()),
        r.is_some() ==> *r.unwrap() == ts[slot-1],
))]
fn requested_operand<'a>(ts: &'a [Token<'a>], slot: usize) -> Option<&'a Token<'a>> {
    source_item(ts,slot,true)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires stage <= 3, request <= 4,
    ensures r.0 == (if request == 0 { 0int } else if stage == 0 { 1 } else if stage == 2 { 3 } else { 2 }),
        r.1 == if stage == 2 && request == 3 { 2 } else { request },
        r.2 == if stage <= 2 { stage } else if request == 4 { 4 } else { 3 },
))]
fn primary_input(stage: u64, request: usize) -> (u64,usize,usize) {
    let [action,token,field] = generated_validation::omega_primary_input([stage,request as u64]).1;
    (action,token as usize,field as usize)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires ts.len() > 0,
        forall|i:int| 0 <= i < ts.len() ==> #[trigger] ts[i].operand <= 20,
    ensures (r.0 as int, r.1 as int) == prefix_at(ts@,binding,pair,lane,folding),
))]
fn primary_plan(ts: &[Token<'_>], binding: Option<(&[u8],u64)>, pair: bool, lane: bool, folding: bool)
    -> (u64,u64)
{
    let head = &ts[0];
    let (a,k) = (head.operand,head.kind);
    let mut fields = [binding.is_some() as u64,0,0,0,0];
    let mut stage = 0usize;
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            stage <= 4, a <= 20, ts.len() > 0,
            verus_proof_expr!(a == ts[0].operand && k == ts[0].kind),
            verus_proof_expr!(forall|i:int| 0 <= i < ts.len() ==> #[trigger] ts[i].operand <= 20),
            verus_proof_expr!(stage == 0 ==> fields[0] == binding.is_some() as u64),
            verus_proof_expr!(stage > 0 ==> fields[0] == names_width(ts[0].raw.spec_bytes(),binding) as u64),
            verus_proof_expr!(stage >= 2 ==> fields[1] <= 20 &&
                fields[1] == if fields[0] == 1 || a == 2 || ((a == 0 || a >= 10) && (k == 1 || k == 2))
                    { head_mark(ts@,1) } else { 0 }),
            verus_proof_expr!(stage >= 3 ==> (fields[2] == 4) ==
                (fields[0] == 0 && (a == 2 && fields[1] != 1 || (a == 0 || a >= 10) && k == 1)
                    && colon_pair(ts@,1))),
            verus_proof_expr!(stage <= 3 ==> fields[3] == 0 && fields[4] == 0),
            verus_proof_expr!(stage == 4 ==> fields[3] == if fields[0] == 0 && k == 1 && fields[2] != 4
                && a == 14 && fields[1] == 15 && pair { head_mark(ts@,2) } else { 0 }),
            verus_proof_expr!(stage == 4 ==> fields[4] == if fields[0] == 0 && k == 1 && fields[2] != 4
                && a == 12 && fields[1] == 1 { head_mark(ts@,3) } else { 0 }),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::ensures([
            stage == 4, a <= 20, ts.len() > 0,
            verus_proof_expr!(fields[0] == names_width(ts[0].raw.spec_bytes(),binding) as u64),
            verus_proof_expr!(fields[1] <= 20 &&
                fields[1] == if fields[0] == 1 || a == 2 || ((a == 0 || a >= 10) && (k == 1 || k == 2))
                    { head_mark(ts@,1) } else { 0 }),
            verus_proof_expr!((fields[2] == 4) ==
                (fields[0] == 0 && (a == 2 && fields[1] != 1 || (a == 0 || a >= 10) && k == 1)
                    && colon_pair(ts@,1))),
            verus_proof_expr!(fields[3] == if fields[0] == 0 && k == 1 && fields[2] != 4
                && a == 14 && fields[1] == 15 && pair { head_mark(ts@,2) } else { 0 }),
            verus_proof_expr!(fields[4] == if fields[0] == 0 && k == 1 && fields[2] != 4
                && a == 12 && fields[1] == 1 { head_mark(ts@,3) } else { 0 }),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases(4-stage);
        let Some((index,_,_,next)) = node_step(0,stage,4,0) else { break; };
        let request = primary_request(index as u64,a,k,fields[0] == 1,fields[1],fields[2] == 4,pair);
        let (action,token,field) = primary_input(index as u64,request);
        fields[field] = match action {
            1 => bound_spelling(requested_operand(ts,token).unwrap().raw,binding) as u64,
            2 => operand_mark(requested_operand(ts,token)),
            3 => match requested_operand(ts,token) { Some(t) => lead(t.raw.as_bytes()), None => 0 },
            _ => 0,
        };
        stage = next;
    }
    let [width,b,look,c,d] = fields;
    let [kind,size] = lexer::generated_vocabulary::omega_opening([
        a,k,width,b,c,d,look,pair as u64,lane as u64,folding as u64,
    ]).1;
    (kind,size)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires stage <= 2, at <= count <= 4096, name <= 3,
    ensures r.0 == if stage == 0 { if at == count { 6int } else { 5 } }
        else if stage == 1 { if name == 1 { if count <= at+1 { 4int } else { 7 } }
            else if name == 3 { 6 } else { name as int } }
        else if separator { 1 } else if opening { 3 } else { 4 },
        r.1 == if r.0 == 5 { at as int } else if r.0 == 7 { at+1 }
            else if stage == 2 { at+2 } else { 0 },
        r.2 == if r.0 == 5 { 1int } else if r.0 == 7 { 2 } else { 0 },
        r.3 == if at == 0 { 0int } else { at-1 },
        r.0 == 5 || r.0 == 7 ==> r.1 < count,
))]
pub(crate) fn component_request(stage: u64, count: usize, at: usize, name: u64, separator: bool, opening: bool)
    -> (u64,usize,u64,usize)
{
    let [action,slot,next,path] = generated_terminal::omega_component([
        stage,count as u64,at as u64,name,separator as u64,opening as u64,
    ]).1;
    (action,slot as usize,next,path as usize)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires ts.len() <= 4096, colon_pair(ts@,1),
        forall|j:int| 0 <= j < ts.len() ==> #[trigger] ts[j].operand <= 20,
    ensures !(r matches Err(PrefixError::Projection)),
        match r {
            Err(e) => exists|i:int| #[trigger] path_failure(ts@,binding,i,e),
            Ok(_) => true,
        },
        r.is_ok() ==> {
            let i = r.unwrap().0 as int;
            &&& r.unwrap().1 == i + 2
            &&& r.unwrap().2@ == ts@.take(i-1)
            &&& 2 <= i && i + 1 < ts.len() && i % 2 == 0
            &&& path_prefix(ts@, binding, i)
            &&& well_named(ts[i], binding) && ts[i+1].operand == 1
        },
))]
fn call_head<'a>(ts: &'a [Token<'a>], binding: Option<(&[u8], u64)>)
    -> Result<(usize,usize,&'a [Token<'a>]), PrefixError<'a>>
{
    let mut i = 0usize;
    let mut stage = 0u64;
    let mut name = 0u64;
    let mut tail = "";
    let mut separator = false;
    let mut opening = false;
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            ts.len() <= 4096, i % 2 == 0, i <= ts.len(),
            stage <= 2, name <= 3,
            verus_proof_expr!(colon_pair(ts@,1) && path_prefix(ts@, binding, i as int)),
            verus_proof_expr!(stage >= 1 ==> i < ts.len()
                && (name == 1) == well_named(ts[i as int],binding)
                && (name == 2) == names_width(ts[i as int].raw.spec_bytes(),binding)
                && name != 3),
            verus_proof_expr!(stage == 1 ==> tail == ""),
            verus_proof_expr!(stage == 2 ==> name == 1 && i+1 < ts.len()
                && separator == colon_pair(ts@,i+1) && opening == (ts[i as int+1].operand == 1)
                && tail == ts[i as int+1].raw),
            verus_proof_expr!(forall|j:int| 0 <= j < ts.len() ==> #[trigger] ts[j].operand <= 20),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((ts.len() - i, 2-stage));
        let (action,slot,next,path) = component_request(stage,ts.len(),i,name,separator,opening);
        match action {
            0 => {
                let error = PrefixError::Identifier(ts[i].raw);
                #[cfg(verus_keep_ghost)]
                proof! { assert(path_failure(ts@,binding,i as int,error)); }
                return Err(error);
            }
            1 => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(colon_pair(ts@,i+1));
                    assert(path_prefix(ts@, binding, i+2));
                }
                i = slot;
            }
            2 => {
                let error = PrefixError::Shadow(ts[i].raw);
                #[cfg(verus_keep_ghost)]
                proof! { assert(path_failure(ts@,binding,i as int,error)); }
                return Err(error);
            }
            3 => {
                #[cfg(verus_keep_ghost)]
                proof! { assert(i >= 2); }
                return Ok((i,slot,&ts[..path]));
            }
            4 => {
                let error = PrefixError::Open(tail);
                #[cfg(verus_keep_ghost)]
                proof! { assert(path_failure(ts@,binding,i as int,error)); }
                return Err(error);
            }
            5 => {
                let t = &ts[slot];
                name = identifier(t.kind,t.operand,bound_spelling(t.raw,binding));
                tail = "";
            }
            6 => {
                #[cfg(verus_keep_ghost)]
                proof! { assert(path_failure(ts@,binding,i as int,PrefixError::Eof)); }
                return Err(PrefixError::Eof);
            }
            7 => {
                let t = &ts[slot];
                tail = t.raw;
                separator = lead(tail.as_bytes()) == 4;
                opening = t.operand == 1;
            }
            _ => unreachable!(),
        }
        stage = next;
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    // Decide from the actual name, qualification and declared return shape.
    // The two fold flags can affect a fold header but never a result projection.
    pub open spec fn wrong_result(ts: Seq<Token<'_>>, binding: Option<(&[u8],u64)>, pair: bool) -> bool {
        ts.len() > 0 && prefix_at(ts,binding,pair,false,false).0 == 10
    }

    // Look at the actual shift marker, independent of the planned span.
    pub open spec fn literal_error<'a>(ts: Seq<Token<'a>>, binding: Option<(&[u8], u64)>)
        -> Option<PrefixError<'a>>
    {
        let value = argument_value(type_arg(ts,0), binding);
        let amount = argument_value(type_arg(ts,2), binding);
        if value.is_none() { Some(PrefixError::Literal) }
        else if head_mark(ts,1) != 11 { None }
        else if ts.len() < 3 { Some(PrefixError::Eof) }
        else if amount.is_none() { Some(PrefixError::Literal) }
        else if amount.unwrap() >= 64 || value.unwrap() > (u64::MAX >> amount.unwrap()) {
            Some(PrefixError::Shift)
        } else { None }
    }

    pub open spec fn primary_read(ts: Seq<Token<'_>>, binding: Option<(&[u8], u64)>,
        pair: bool, lane: bool, folding: bool, n: int, v: Primary<'_>) -> bool {
        let (tag, span) = prefix_at(ts, binding, pair, lane, folding);
        &&& ts.len() > 0
        &&& 1 <= n <= ts.len()
        &&& tag != 5 ==> span == n
        &&& match v {
            Primary::Name(name) => tag == 1 && name == ts[0].raw,
            Primary::Literal(x) => {
                let value = argument_value(type_arg(ts,0), binding);
                let amount = argument_value(type_arg(ts,2), binding);
                &&& tag == 2 && value.is_some()
                &&& if n == 1 { x == value.unwrap() } else {
                    &&& n == 3 && amount.is_some() && amount.unwrap() < 64
                    &&& value.unwrap() <= (u64::MAX >> amount.unwrap())
                    &&& x == (value.unwrap() << amount.unwrap())
                }
            },
            Primary::Child(state,register) => {
                &&& register == (tag == 12)
                &&& (tag == 3 && state == 2) || (tag == 4 && state == 3)
                    || (tag == 6 && state == 8) || (tag == 12 && state == 7)
            },
            Primary::Qualified(name, path) => {
                &&& tag == 5 && n >= 4 && n % 2 == 0
                &&& name == ts[n-2].raw && ts[n-1].operand == 1
                &&& path@ == ts.take(n-3) && path_prefix(ts,binding,n-2)
                &&& well_named(ts[n-2],binding)
            },
            Primary::Fold => tag == 7,
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires stage <= 2, source <= 2, count > 0, span == 1 || span == 3,
    ensures
        r.0 == if stage == 0 { 3int } else if source == 0 { 0 }
            else if stage == 2 { 4 } else if span == 1 { 1 }
            else if count < 3 { 2 } else { 3 },
        r.1 == if stage == 1 && r.0 == 3 { 2int } else { 0 },
        r.0 == 3 ==> r.1 < count,
        r.2 == if r.0 == 3 { stage + 1 } else { 0int },
        r.3 == if r.0 == 1 { 1int } else if r.0 == 4 { 3 } else { 0 },
))]
pub(crate) fn literal_request(stage: u64, span: u64, count: usize, source: u64)
    -> (u64, usize, u64, usize)
{
    let [action, at, next, used] = generated_statement::omega_literal([stage, span, count as u64, source]).1;
    (action, at as usize, next, used as usize)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires ts.len() > 0, size == (if head_mark(ts@,1) == 11 { 3int } else { 1 }),
    ensures literal_error(ts@,binding) == match r { Err(e) => Some(e), Ok(_) => None },
        !(r matches Err(PrefixError::Projection)),
        r.is_ok() ==> {
            let value = argument_value(type_arg(ts@,0), binding);
            let amount = argument_value(type_arg(ts@,2), binding);
            &&& r.unwrap().1 == size && size <= ts.len() && value.is_some()
            &&& if size == 1 { r.unwrap().0 == value.unwrap() } else {
                &&& amount.is_some() && amount.unwrap() < 64
                &&& value.unwrap() <= (u64::MAX >> amount.unwrap())
                &&& r.unwrap().0 == (value.unwrap() << amount.unwrap())
            }
        },
))]
fn read_literal<'a>(ts: &[Token<'a>], size: u64, binding: Option<(&[u8], u64)>)
    -> Result<(u64, usize), PrefixError<'a>>
{
    let mut stage = 0;
    let mut origin = 0;
    let mut numbers = [0;3];
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            ts.len() > 0, stage <= 2, origin <= 2,
            verus_proof_expr!(size == if head_mark(ts@,1) == 11 { 3int } else { 1 }),
            verus_proof_expr!(stage == 1 ==> (origin != 0) ==
                argument_value(type_arg(ts@,0),binding).is_some()),
            verus_proof_expr!(stage >= 1 ==> match argument_value(type_arg(ts@,0),binding) {
                Some(v) => numbers[0] == v, None => stage == 1 && origin == 0,
            }),
            verus_proof_expr!(stage == 2 ==> size == 3 && ts.len() >= 3
                && (origin != 0) == argument_value(type_arg(ts@,2),binding).is_some()
                && (origin != 0 ==> numbers[2] == argument_value(type_arg(ts@,2),binding).unwrap())),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases(2-stage);
        let (action, at, next, used) = literal_request(stage,size,ts.len(),origin);
        match action {
            0 => return Err(PrefixError::Literal),
            1 => return Ok((numbers[0],used)),
            2 => return Err(PrefixError::Eof),
            3 => {
                let [source, value] = number_source(ts[at].raw.as_bytes(), binding);
                numbers[at] = value;
                origin = source;
                stage = next;
            }
            4 => match shifted_literal(numbers[0],numbers[2]) {
                Some(value) => return Ok((value,used)),
                None => return Err(PrefixError::Shift),
            },
            _ => unreachable!(),
        }
    }
}

impl<'a> Cursor<'a> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).position + old(self).tokens.len() <= 4096,
            forall|i:int| 0 <= i < old(self).tokens.len() ==> #[trigger] old(self).tokens[i].operand <= 20,
        ensures (r matches Err(PrefixError::Projection)) == wrong_result(old(self).tokens@,binding,pair),
            old(self).tokens.len() > 0
            && prefix_at(old(self).tokens@,binding,pair,lane,folding).0 == 2
            ==> literal_error(old(self).tokens@,binding) == match r {
                Err(e) => Some(e), Ok(_) => None,
            },
        match r {
            Err(_) => *final(self) == *old(self),
            Ok(v) => {
                let n = final(self).position - old(self).position;
                &&& primary_read(old(self).tokens@, binding, pair, lane, folding, n, v)
                &&& final(self).tokens@ == old(self).tokens@.skip(n)
            },
        },
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    pub fn read_primary(&mut self, binding: Option<(&[u8], u64)>, pair: bool, lane: bool, folding: bool)
        -> Result<Primary<'a>, PrefixError<'a>>
    {
        let ts = self.tokens;
        let Some(head) = source_item(ts,0,false) else {
            return Err(PrefixError::Operand);
        };
        let (kind,size) = primary_plan(ts,binding,pair,lane,folding);
        let mut span = size as usize;
        let [action,state,register] = generated_terminal::omega_frame([kind]).1;
        let value = match action {
            1 => Primary::Name(head.raw),
            2 => {
                let (value, used) = read_literal(ts, size, binding)?;
                span = used;
                Primary::Literal(value)
            },
            3 => Primary::Child(state,register == 1),
            5 => {
                let (i, end, path) = call_head(ts, binding)?;
                span = end;
                Primary::Qualified(ts[i].raw, path)
            }
            7 => Primary::Fold,
            8 => return Err(PrefixError::Range),
            9 => return Err(PrefixError::Fold),
            10 => return Err(PrefixError::Projection),
            _ => return Err(PrefixError::Operand),
        };
        self.take(span, Slot::Span).unwrap();
        Ok(value)
    }
}

#[derive(Debug)]
pub(crate) enum OperandError<'a> {
    Prefix(PrefixError<'a>),
    Reference(&'a str, ReferenceError<'a>),
}

#[cfg(verus_keep_ghost)]
verus! {
    spec fn operand_read<'a,'s>(prior: Expression<'s>, next: Expression<'s>,
        start: Cursor<'a>, end: Cursor<'a>, names: &Visible<'_>, lane: Option<(&[u8],u64)>,
        binding: Option<(&[u8],u64)>, pair: bool, folding: bool, calls: bool, mode: u64,
        value: Operand<'a,'_>) -> bool {
        exists|k: Primary<'a>, m: Cursor<'a>|
            primary_read(start.tokens@,binding,pair,lane.is_some(),folding,m.position-start.position,k)
            && suffix_of(start,m) && suffix_of(m,end)
            && #[trigger] requested(prior,next,start.position,k,m,end,names,lane,binding,pair,calls,mode,value)
    }

    spec fn hands_off(op: Operand<'_,'_>, at: usize, out: Fetched<'_,'_,'_>) -> bool {
        match (op,out) {
            (Operand::Whole(v),Fetched::Child(Some(x))) =>
                x.reg == v.reg && x.bits == v.bits && x.lanes@ == v.lanes@,
            (Operand::Word(a,bits),Fetched::Child(Some(x))) =>
                !x.reg && x.bits == bits && x.lanes@ == seq![a],
            (Operand::Dynamic(t),Fetched::Request(EvalRequest::Read(pos,q))) =>
                pos == at && q == t,
            _ => false,
        }
    }

    // Reconstruct the read from the original tokens and lexical bindings.
    spec fn direct_read<'a,'s>(stack: Expression<'s>, start: Cursor<'a>, end: Cursor<'a>,
        src: &OperandScope<'_,'s>, scope: &Lexical<'a>, out: Fetched<'a,'_,'s>) -> bool {
        let env = src.env;
        exists|names: Visible<'_>, lane: Option<(&[u8],u64)>, op: Operand<'a,'_>|
            #[trigger] scope.exposes(src.names,src.lane,names,lane)
            && #[trigger] hands_off(op,start.position,out)
            && operand_read(stack,stack,start,end,&names,lane,env.binding,env.pair,
                scope.bits > 0,src.expected@.0.is_some(),src.expected@.1,op)
    }

    proof fn connect_read<'a,'s>(stack: Expression<'s>, start: Cursor<'a>, end: Cursor<'a>,
        src: &OperandScope<'_,'s>, scope: &Lexical<'a>, names: Visible<'_>,
        lane: Option<(&[u8],u64)>, op: Operand<'a,'_>, out: Fetched<'a,'_,'s>)
        requires
            src.ready(), scope.exposes(src.names,src.lane,names,lane),
            hands_off(op,start.position,out),
            operand_read(stack,stack,start,end,&names,lane,src.env.binding,src.env.pair,
                scope.bits > 0,src.env.prior.is_some(),src.env.mode,op),
        ensures direct_read(stack,start,end,src,scope,out),
    {
    }

    spec fn requested<'a,'s>(prior: Expression<'s>, next: Expression<'s>, start: usize,
        head: Primary<'a>, mid: Cursor<'a>, end: Cursor<'a>, names: &Visible<'_>,
        lane: Option<(&[u8],u64)>, binding: Option<(&[u8],u64)>, pair: bool,
        calls: bool, mode: u64, value: Operand<'a,'_>) -> bool {
        match head {
            Primary::Name(name) => prior == next && refers(&mid,&end,name,names,lane,binding,pair,calls,mode,value),
            Primary::Literal(n) => prior == next && mid == end && value == Operand::Word(Atom::Const(n),0),
            Primary::Qualified(n,p) => prior == next && mid == end && value == Operand::Call(n,p),
            Primary::Fold => prior == next && mid == end && value == Operand::Fold,
            Primary::Child(state,register) => {
                &&& value == Operand::Read
                &&& next.parents@ == prior.parents@.push(prior.frame)
                &&& next.saved == prior.saved
                &&& next.frame.fresh(state,start)
                &&& register ==> match next.frame.work {
                    Work::Register(v) => v.bits == 0 && v.literal == 0 && v.lanes.len() == 0,
                    _ => false,
                }
                &&& end == mid
            },
        }
    }
}

impl<'s> Expression<'s> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).valid(), marked_types(*old(c)), names.valid(),
        ensures (r matches Err(OperandError::Prefix(PrefixError::Projection))) ==
            wrong_result(old(c).tokens@,env.binding,env.pair),
            (r matches Err(OperandError::Prefix(_))) ==> *final(c) == *old(c),
            r.is_err() ==> *final(self) == *old(self),
            r.is_ok() ==> {
                &&& final(self).valid() && suffix_of(*old(c),*final(c)) && marked_types(*final(c))
                &&& final(c).position > old(c).position
                &&& operand_read(*old(self),*final(self),*old(c),*final(c),names,lane,env.binding,env.pair,
                    folding,env.prior.is_some(),env.mode,r.unwrap())
            },
    ))]
    fn operand<'a,'v>(&mut self, c: &mut Cursor<'a>, names: &Visible<'v>,
        lane: Option<(&[u8],u64)>, folding: bool, env: &EvalScope<'s>)
        -> Result<Operand<'a,'v>,OperandError<'a>>
    {
        let EvalScope { binding, pair, prior, mode, .. } = *env;
        let calls = prior.is_some();
        let token = c.position;
        let h = match c.read_primary(binding,pair,lane.is_some(),folding) {
            Ok(h) => h,
            Err(e) => return Err(OperandError::Prefix(e)),
        };
        #[cfg(verus_keep_ghost)]
        let mid: Ghost<Cursor<'a>> = verus_exec_expr!(Ghost(*c));
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(suffix_of(*old(c),*c));
            assert(suffix_of(*c,*c));
            type_suffix(*old(c),*c,*c);
        }
        let item = match h {
            Primary::Name(name) => match c.read_reference(name,names,lane,binding,pair,calls,mode) {
                Ok(v) => v,
                Err(e) => return Err(OperandError::Reference(name,e)),
            },
            Primary::Literal(n) => Operand::Word(Atom::Const(n),0),
            Primary::Qualified(name,path) => Operand::Call(name,path),
            Primary::Fold => Operand::Fold,
            Primary::Child(state,register) => {
                self.enter(state,register,token);
                Operand::Read
            }
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(suffix_of(mid@,*c));
            type_suffix(*old(c),mid@,*c);
            assert(requested(*old(self),*self,token,h,mid@,*c,names,lane,binding,pair,calls,mode,item));
            assert(primary_read(old(c).tokens@,binding,pair,lane.is_some(),folding,mid@.position-token,h));
            assert(c.position > token);
            assert(operand_read(*old(self),*self,*old(c),*c,names,lane,binding,pair,folding,calls,mode,item));
        }
        Ok(item)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).valid(), old(c).position + old(c).tokens.len() <= 4096,
            scope.is_some() ==> scope.unwrap().ready(),
        ensures !(r matches Err(ReadError::Operand(_))),
            call_read(scope,name,path,token,*old(c),*final(self),r),
            r.is_ok() ==> {
                &&& final(self).valid() && final(self).saved == old(self).saved
                &&& suffix_of(*old(c),*final(c))
                &&& match r { Ok(Some(call)) => call.closed(), _ => true }
            },
    ))]
    fn read_call<'a>(&mut self, c: &mut Cursor<'a>, scope: Option<Scope<'s>>,
        name: &'a str, path: &'a [Token<'a>], token: usize)
        -> Result<Option<Box<Invocation<'s>>>,ReadError<'a,'s>>
    {
        let Some(env) = scope else {
            return Err(ReadError::Call(CallError::Hidden,name,token));
        };
        let (callee,schedule) = match env.resolve_call(name,path) {
            Ok(call) => call,
            Err(e) => return Err(ReadError::Call(e,name,token)),
        };
        match self.enter_call(c,callee,schedule,token) {
            Ok(call) => Ok(call),
            Err(mark) => Err(ReadError::Action(ExprError::Mark(mark,0))),
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).valid(), marked_types(*old(c)), scope.valid(), src.ready(),
        ensures
            (r matches Err(ReadError::Operand(OperandError::Prefix(PrefixError::Projection))))
                == wrong_result(old(c).tokens@,src.env.binding,src.env.pair),
            (r matches Err(ReadError::Operand(OperandError::Prefix(_)))) ==> *final(c) == *old(c),
            r.is_ok() ==> {
            &&& *old(width) ==> *final(width)
            &&& final(self).valid() && suffix_of(*old(c),*final(c)) && marked_types(*final(c))
            &&& final(c).position > old(c).position
            &&& match r {
                Ok(Fetched::Child(Some(v))) => v.lanes.len() > 0 && v.bits <= 4096
                    && final(source)@ == Some((v.reg,v.bits,v.lanes@))
                    && *final(route) == 1
                    && *old(self) == *final(self) && *old(width) == *final(width)
                    && direct_read(*old(self),*old(c),*final(c),src,scope,r.unwrap()),
                Ok(Fetched::Start(_,_,bits)) => 1 <= bits <= 4096 && final(source)@ == None
                    && *final(route) == 7
                    && match final(self).frame.work { Work::Fold(0,_,ty) => ty.bits == bits, _ => false },
                Ok(Fetched::Request(EvalRequest::Inline(_,call))) => call.closed() && *final(route) == 2,
                Ok(Fetched::Request(EvalRequest::Read(..))) => final(source)@ == None
                    && *final(route) == 2
                    && *old(self) == *final(self) && *old(width) == *final(width)
                    && direct_read(*old(self),*old(c),*final(c),src,scope,r.unwrap()),
                Ok(Fetched::Child(None)) => final(source)@ == None && *final(route) == 0,
                Ok(_) => false,
                Err(_) => true,
            }
        },
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn fetch<'a,'q>(&mut self, c: &mut Cursor<'a>,
        src: &OperandScope<'q,'s>, scope: &'q Lexical<'a>, width: &mut bool, route: &mut u64,
        #[cfg(verus_keep_ghost)] source: &mut Ghost<Option<Payload>>)
        -> Result<Fetched<'a,'q,'s>,ReadError<'a,'s>> where 's: 'q, 'a: 'q
    {
        #[cfg(verus_keep_ghost)]
        { *source = verus_exec_expr!(Ghost(None)); }
        let token = c.position;
        let (names,lane,folding) = scope.view(src.names,src.lane);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|key:Seq<u8>| match #[trigger] names.binding(key) {
                Some(v) => v.lanes.len() > 0 && v.bits <= 4096,
                None => true,
            } by {
                if names.binding(key) != src.names.binding(key) {
                    assert(names.local.is_some());
                    assert(scope.current.is_some());
                }
            }
        }
        let item = match self.operand(c,&names,lane,folding,&src.env) {
            Ok(item) => item,
            Err(e) => return Err(ReadError::Operand(e)),
        };
        #[cfg(verus_keep_ghost)]
        let mid: Ghost<Cursor<'a>> = verus_exec_expr!(Ghost(*c));
        #[cfg(verus_keep_ghost)]
        proof! {
            if !matches!(item,Operand::Read) {
                assert(*old(self) == *self);
                assert(operand_read(*old(self),*old(self),*old(c),*c,&names,lane,src.env.binding,
                    src.env.pair,folding,src.expected@.0.is_some(),src.expected@.1,item));
            }
        }
        *route = fetch_action(&item,None);
        let task = match (*route,&item) {
            (0,Operand::Read) => return Ok(Fetched::Child(None)),
            (1,Operand::Whole(v)) => {
                #[cfg(verus_keep_ghost)]
                { *source = verus_exec_expr!(Ghost(Some((v.reg,v.bits,v.lanes@)))); }
                let out = Fetched::Child(Some(copy_value(v)));
                #[cfg(verus_keep_ghost)]
                proof! { connect_read(*old(self),*old(c),*c,src,scope,names,lane,item,out); }
                return Ok(out);
            }
            (1,Operand::Word(a,bits)) => {
                #[cfg(verus_keep_ghost)]
                { *source = verus_exec_expr!(Ghost(Some((false,*bits,seq![*a])))); }
                let mut lanes = Vec::new();
                lanes.push(*a);
                let out = Fetched::Child(Some(Value { reg: false, bits: *bits, lanes }));
                #[cfg(verus_keep_ghost)]
                proof! { connect_read(*old(self),*old(c),*c,src,scope,names,lane,item,out); }
                return Ok(out);
            }
            (2,Operand::Dynamic(query)) => EvalRequest::Read(token,*query),
            (7,Operand::Fold) => {
                let (index,count,state,ty,used) = match c.fold_header(src,*width) {
                    Ok(header) => header,
                    Err(e) => return Err(ReadError::Header(e)),
                };
                *width = used;
                #[cfg(verus_keep_ghost)]
                proof! { type_suffix(*old(c),mid@,*c); }
                self.enter_fold(count,ty,token);
                return Ok(Fetched::Start(index,state,ty.bits));
            }
            (5,Operand::Call(name,path)) => {
                let result = self.read_call(c,src.env.prior,name,path,token);
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(call_read(src.expected@.0,name,path,old(c).position,mid@,*self,result));
                }
                let pending = result?;
                #[cfg(verus_keep_ghost)]
                proof! { type_suffix(*old(c),mid@,*c); }
                *route = fetch_action(&item,Some(pending.is_some()));
                match (*route,pending) {
                    (0,None) => return Ok(Fetched::Child(None)),
                    (2,Some(call)) => EvalRequest::Inline(token,call),
                    _ => unreachable!(),
                }
            }
            _ => unreachable!(),
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            if let Operand::Dynamic(query) = item {
                assert(task == EvalRequest::Read(token,query));
                connect_read(*old(self),*old(c),*c,src,scope,names,lane,item,Fetched::Request(task));
            }
        }
        Ok(Fetched::Request(task))
    }
}

// Record the source before each handoff. Parentheses keep the original source.
// Verus erases these records, so an expression never copies slots for the check.
#[cfg(verus_keep_ghost)]
pub(crate) type Payload = (bool,u16,Seq<Atom>);

#[cfg(verus_keep_ghost)]
verus! {
    spec fn answer_payload(r: Result<Value,ExprError<'_>>) -> Option<Payload> {
        match r { Ok(v) => Some((v.reg,v.bits,v.lanes@)), Err(_) => None }
    }
}

// The executor supplies the current instruction and the actual reply.
// The generated schedule selects the next operation and its reply phase.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires phase <= 2, code <= 20,
    ensures
        r[1] == if phase == 0 && code == 20 { 1int }
            else if phase == 0 && code != 1 { 2 } else { 0 },
        r[0] == if phase == 0 {
            if code == 20 { 1int } else if code == 1 { 3 } else { 2 }
        } else if phase == 1 {
            match code { 0 | 1 => 4int, 2 => 6, 7 => 5, _ => 0 }
        } else {
            match code { 0 => 7int, 1 | 4 => 4, 2 | 3 => 6, 5 => 8, 6 => 9, _ => 0 }
        },
))]
pub(crate) fn expression_control(phase: u64, code: u64) -> [u64;2] {
    generated_control::omega_evaluate([phase,code]).1
}

// The first update starts strictly beyond the previous body. Subsequent
// updates rewind to that exact token, increasing the bounded round number.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(host).coherent(), marked_types(*old(c)), base.ready(),
    ensures final(host).coherent(), final(host).pinned() == old(host).pinned(),
        wrong_result(old(c).tokens@,base.env.binding,base.env.pair) ==>
            (r matches Err(ReadError::Operand(OperandError::Prefix(PrefixError::Projection))))
            && *old(c) == *final(c),
        (r matches Err(ReadError::Operand(OperandError::Prefix(PrefixError::Projection)))) ==>
            suffix_of(*old(c),*final(c)) && wrong_result(final(c).tokens@,base.env.binding,base.env.pair),
        r.is_ok() ==> suffix_of(*old(c),*final(c))
        && marked_types(*final(c)) && final(c).position > old(c).position
        && (*old(width) ==> *final(width)),
        match r {
            Ok(v) => v.lanes.len() > 0 && v.bits <= 4096
                && final(source)@ == Some((v.reg,v.bits,v.lanes@))
                && reduce_at(1,head_mark(final(c).tokens@,0),v.reg,false,true) == (Child::Return,0),
            Err(_) => true,
        },
))]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
pub(crate) fn evaluate_expression<'a,'s,H:EvalHost>(c: &mut Cursor<'a>, host: &mut H,
    base: OperandScope<'_,'s>, width: &mut bool,
    #[cfg(verus_keep_ghost)] source: &mut Ghost<Option<Payload>>)
    -> Result<Value,ReadError<'a,'s>>
{
    let mut scope = lexical(base.env.width,base.names.values.len());
    #[cfg(verus_keep_ghost)]
    let mut active_width: Ghost<u16> = verus_exec_expr!(Ghost(0u16));
    let mut stack = expression();
    let mut body = *c;
    let mut started = 0u64;
    let mut phase = 0u64;
    #[cfg(verus_keep_ghost)]
    proof! { assert(suffix_of(*old(c),*c)); }
    let mut child: Option<Value> = None;
    #[cfg(verus_keep_ghost)]
    { *source = verus_exec_expr!(Ghost(None)); }
    #[cfg(verus_keep_ghost)]
    let mut path: Ghost<Seq<Frame<'s>>> = verus_exec_expr!(Ghost(stack.parents@));
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            verus_proof_expr!(host.coherent() && host.pinned() == old(host).pinned()),
            verus_proof_expr!(base.ready() && (*old(width) ==> *width)),
            verus_proof_expr!(!wrong_result(old(c).tokens@,base.env.binding,base.env.pair)
                || (*c == *old(c) && child.is_none())),
            verus_proof_expr!(scope.valid() && scope.outer == base.env.width && scope.bits == active_width@),
            verus_proof_expr!(stack.valid() && marked_types(*old(c)) && marked_types(*c)),
            verus_proof_expr!(suffix_of(*old(c),body) && suffix_of(*old(c),*c)),
            verus_proof_expr!(started > 0 ==> body.position > old(c).position),
            verus_proof_expr!(match &child {
                None => source@ == None,
                Some(v) => c.position > old(c).position && v.lanes.len() > 0 && v.bits <= 4096
                    && source@ == Some((v.reg,v.bits,v.lanes@)),
            }),
            verus_proof_expr!(stack.parents.len() <= path@.len()
                && stack.parents@ == path@.take(stack.parents.len() as int)),
            body.position <= c.position, c.position + c.tokens.len() <= 4096, started <= 64,
            phase == 0,
        ]);
        // Without reading or advancing the fold, a reduction either asks for an
        // operand, pops a frame, or finishes the pending operation in this frame.
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((body.tokens.len(),64u64-started,c.tokens.len(),
            child.is_some() as usize,stack.parents.len(),stack.frame.pending.is_some() as usize));
        #[cfg(verus_keep_ghost)]
        let before: Ghost<Cursor<'a>> = verus_exec_expr!(Ghost(*c));
        let reg = match &child { Some(v) => v.reg, None => false };
        let plan = c.reduction(stack.frame.state, reg,
            stack.frame.pending.is_some(), child.is_some());
        let [instruction,reply] = expression_control(phase,plan.kind);
        let task = match instruction {
            1 => {
                let mut route = 0;
                let loaded = stack.fetch(c,&base,&scope,width,&mut route,
                    #[cfg(verus_keep_ghost)] source)?;
                #[cfg(verus_keep_ghost)]
                {
                    path = verus_exec_expr!(Ghost(stack.parents@));
                    proof! {
                        type_suffix(*old(c),before@,*c);
                        assert(ext_equal(stack.parents@,path@.take(stack.parents.len() as int)));
                    }
                }
                let [action,next] = expression_control(reply,route);
                phase = next;
                match (action,loaded) {
                    (4,Fetched::Child(v)) => { child = v; continue; },
                    (5,Fetched::Start(index,name,bits)) => {
                        scope.open(index,name,bits);
                        #[cfg(verus_keep_ghost)]
                        proof! {
                            assert(scope.index == index && scope.state == name);
                            active_width@ = bits;
                        }
                        continue;
                    },
                    (6,Fetched::Request(query)) => query,
                    _ => return Err(ReadError::State),
                }
            },
            3 => {
                #[cfg(verus_keep_ghost)]
                proof! { assert(stack.parents.len() == 0 && stack.saved.len() == 0); }
                return Ok(child.unwrap());
            },
            2 => {
                #[cfg(verus_keep_ghost)]
                let frame: Ghost<Frame<'s>> = verus_exec_expr!(Ghost(stack.frame));
                let mut route = 0;
                let step = match stack.reduce_child(c,child.take().unwrap(),plan,&mut scope,started,&mut route) {
                    Ok(step) => step,
                    Err(e) => return Err(ReadError::Action(e)),
                };
                #[cfg(verus_keep_ghost)]
                proof! {
                    type_suffix(*old(c),before@,*c);
                    assert(ext_equal(stack.parents@,path@.take(stack.parents.len() as int)));
                }
                #[cfg(verus_keep_ghost)]
                {
                    *source = verus_exec_expr!(Ghost(match &step {
                        ExprStep::Resume(_) => if frame@.state == 2 { source@ } else {
                            match frame@.work {
                                Work::Register(reg) => {
                                    let (_,bits,lanes) = source@.unwrap();
                                    Some((true, if bits == 0 { reg.bits } else { bits },reg.lanes@.push(lanes[0])))
                                },
                                _ => None,
                            }
                        },
                        ExprStep::Fold(None,v) => Some((v.reg,v.bits,v.lanes@)),
                        _ => None,
                    }));
                }
                let [action,next] = expression_control(reply,route);
                phase = next;
                let task = match (action,step) {
                    (7,ExprStep::Read | ExprStep::NextArgument) => continue,
                    (4,ExprStep::Resume(v)) => { child = Some(v); continue; }
                    (6,ExprStep::Request(request)) => request,
                    (4,ExprStep::Fold(None,v)) => {
                        #[cfg(verus_keep_ghost)]
                        proof! { active_width@ = 0; }
                        child = Some(v);
                        continue;
                    }
                    (8,ExprStep::Fold(Some(copy),v)) => {
                        scope.install(copy.round,v,#[cfg(verus_keep_ghost)] started);
                        let mut cursors = [*c,body];
                        cursors[copy.dest] = cursors[copy.source];
                        *c = cursors[0];
                        body = cursors[1];
                        #[cfg(verus_keep_ghost)]
                        proof! { type_suffix(*old(c),body,body); }
                        started = copy.next;
                        continue;
                    }
                    _ => return Err(ReadError::State),
                };
                #[cfg(verus_keep_ghost)]
                proof! { assert(step == ExprStep::Request(task)); }
                task
            },
            _ => return Err(ReadError::State),
        };
        let answer = lower_request(task,host,scope.plan()[1] as u16,base.env.mode,
            #[cfg(verus_keep_ghost)]
            verus_exec_expr!(Ghost((if active_width@ == 0 { base.env.width } else { active_width@ },base.env.mode))));
        #[cfg(verus_keep_ghost)]
        { *source = verus_exec_expr!(Ghost(answer_payload(answer))); }
        child = match answer {
            Ok(v) => Some(v),
            Err(e) => return Err(ReadError::Action(e)),
        };
    }
}

#[cfg(verus_keep_ghost)]
verus! {
pub open spec fn parsed_form(word: Seq<u8>, bind: bool, open: u64, sep: u64, close: u64) -> TypeForm {
        if word.len() == 3 && word[0] == b'U' && word[1] == b'6' && word[2] == b'4' {
            if bind { TypeForm::Invalid } else { TypeForm::U64 }
        } else if word.len() == 3 && word[0] == b'N' && word[1] == b'a' && word[2] == b't' {
            if !bind && open == 9 && sep == 10 { TypeForm::Natural } else { TypeForm::Invalid }
        } else if word.len() == 3 && word[0] == b'R' && word[1] == b'e' && word[2] == b'g' {
            if bind || open != 9 { TypeForm::Invalid }
            else if sep == 10 { TypeForm::Register }
            else if sep == 8 && close == 10 { TypeForm::SizedRegister }
            else { TypeForm::Invalid }
        } else { TypeForm::Alias }
    }

pub open spec fn builtin_mark(word: Seq<u8>) -> u64 {
    if word.len() != 3 { 0 }
    else if word[0] == b'U' && word[1] == b'6' && word[2] == b'4' { 1 }
    else if word[0] == b'N' && word[1] == b'a' && word[2] == b't' { 2 }
    else if word[0] == b'R' && word[1] == b'e' && word[2] == b'g' { 3 }
    else { 0 }
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == builtin_mark(word@), r <= 3))]
fn type_head(word: &[u8]) -> u64 {
    generated_layout::omega_type_word([
        word.len() as u64, decl_byte(word, 0), decl_byte(word, 1), decl_byte(word, 2),
    ]).1[0]
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == (if pair { dot && one } else { !dot }),
))]
pub fn projection(pair: bool, dot: bool, one: bool) -> bool {
    let (_, [ok]) = generated_operand::omega_projection([pair as u64, dot as u64, one as u64]);
    ok == 1
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn parameter_action(ts: Seq<Token<'_>>, fresh: bool) -> u64 {
        if !fresh { 4 }
        else if ts.len() > 0 && ts[0].operand == 8 { 1 }
        else if ts.len() < 2 || ts[0].operand != 5 || ts[1].header != 1 { 0 }
        else if ts.len() < 3 || ts[2].operand != 1 { 2 }
        else if ts.len() >= 5 && ts[3].header == 2 && ts[4].operand == 8 { 3 }
        else { 0 }
    }

    pub open spec fn witness_entry(ts: Seq<Token<'_>>, pair: bool) -> Result<bool, (u64, usize)> {
        let at = pair as int;
        if pair && (ts.len() == 0 || ts[0].operand != 5) { Err((5, 0)) }
        else if ts.len() <= at || ts[at].header != 3 { Ok(false) }
        else if ts.len() <= at + 1 || ts[at + 1].operand != 1 { Err((1, (at + 1) as usize)) }
        else { Ok(true) }
    }
}

impl<'a> Cursor<'a> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).position + old(self).tokens.len() <= 4096,
        ensures
            r == parameter_action(old(self).tokens@, fresh),
            r == 0 || r == 4 ==> *final(self) == *old(self),
            1 <= r <= 3 ==> {
                let span = if r == 3 { 5int } else { r as int };
                &&& span <= old(self).tokens.len()
                &&& final(self).tokens@ == old(self).tokens@.skip(span)
                &&& final(self).position == old(self).position + span
            },
    ))]
    pub fn after_parameter(&mut self, fresh: bool) -> u64 {
        let ts = self.tokens;
        let mut stage = 0u64;
        let mut mark = 0u64;
        loop {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                stage <= 5, verus_proof_expr!(ts == self.tokens && *self == *old(self)),
                verus_proof_expr!(self.position + ts.len() <= 4096),
                verus_proof_expr!(stage >= 1 ==> fresh && ts.len() > 0 && ts[0].operand == if stage == 1 { mark } else { 5u64 }
                    || stage == 1 && fresh && ts.len() == 0 && mark == 0),
                verus_proof_expr!(stage >= 2 ==> mark == if stage == 2 {
                    if ts.len() > 1 { ts[1].header } else { 0u64 }
                } else if stage == 3 { if ts.len() > 2 { ts[2].operand } else { 0u64 } }
                else if stage == 4 { if ts.len() > 3 { ts[3].header } else { 0u64 } }
                else { if ts.len() > 4 { ts[4].operand } else { 0u64 } }),
                verus_proof_expr!(stage >= 3 ==> ts.len() > 1 && ts[1].header == 1),
                verus_proof_expr!(stage >= 4 ==> ts.len() > 2 && ts[2].operand == 1),
                verus_proof_expr!(stage >= 5 ==> ts.len() > 3 && ts[3].header == 2),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases(5 - stage);
            let [action, at, table] = generated_terminal::omega_signature([stage,mark,fresh as u64]).1;
            if action != 5 {
                if at != 0 { self.take(at as usize, Slot::Span).unwrap(); }
                return action;
            }
            mark = token_mark(source_item(ts,at as usize,true),table);
            stage = at;
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).position + old(self).tokens.len() <= 4096, at <= 1, _open == at + 1,
        ensures
            r == witness_entry(old(self).tokens@, at == 1),
            r.is_err() ==> *final(self) == *old(self),
            r.is_ok() ==> {
                let span = at as int + 2 * (r.unwrap() as int);
                &&& span <= old(self).tokens.len()
                &&& final(self).tokens@ == old(self).tokens@.skip(span)
                &&& final(self).position == old(self).position + span
            },
    ))]
    pub fn after_result(&mut self, at: usize, _open: usize) -> Result<bool, (u64, usize)> {
        let ts = self.tokens;
        let pair = at as u64;
        let mut stage = 0u64;
        let mut mark = 0u64;
        loop {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                stage <= 3, pair == at as u64, pair <= 1,
                verus_proof_expr!(ts@ == old(self).tokens@),
                verus_proof_expr!(*self == *old(self) && ts == self.tokens),
                verus_proof_expr!(self.position + ts.len() <= 4096),
                verus_proof_expr!(stage == 1 ==> pair == 1 && mark == head_mark(ts@,0)),
                verus_proof_expr!(stage >= 2 && pair == 1 ==> head_mark(ts@,0) == 5),
                verus_proof_expr!(stage == 2 ==> mark == if pair < ts.len() { ts[pair as int].header } else { 0u64 }),
                verus_proof_expr!(stage == 3 ==> pair < ts.len() && ts[pair as int].header == 3
                    && mark == head_mark(ts@,pair as int+1)),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases(3-stage);
            let [action,offset,span,given,next,table] =
                generated_operand::omega_result_header([pair,stage,mark]).1;
            if next == 0 {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(if action == 0 {
                        &&& witness_entry(ts@,pair == 1) == Ok(given == 1)
                        &&& span == pair + 2*given
                        &&& span <= ts.len()
                    } else {
                        witness_entry(ts@,pair == 1) == Err((action,offset as usize))
                    }) by {
                        if stage == 1 {} else if stage == 2 {} else {}
                    }
                }
                if action != 0 { return Err((action, offset as usize)); }
                if span != 0 { self.take(span as usize, Slot::Span).unwrap(); }
                return Ok(given == 1);
            }
            mark = read_mark(ts,offset as usize,table);
            stage = next;
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires done <= count <= 4096,
    ensures
        r.0 == (if !given { 0int } else if done == count { 5 } else if done == 0 { 0 } else { 8 }),
        (r.1 == 0) == (done == count),
        r.2 == (given && done < count),
        r.3 == done,
        done < count ==> r.1 == done + 1 && r.1 <= count && count - r.1 < count - done,
))]
pub fn formal(count: usize, done: usize, given: bool) -> (u64, usize, bool, usize) {
    let (_, [sep, next, named, pos]) = generated_operand::omega_step([count as u64, done as u64, 0, given as u64]);
    (sep, next as usize, named == 1, pos as usize)
}

#[derive(Debug, PartialEq, Eq)]
pub enum InputError { Mark(u64), Name, Literal, Eof, Shape }

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires stage <= 3, sep <= 8,
    ensures ({
        let next = if named { 2u64 } else { 0 };
        let offset = if sep == 0 { 0u64 } else { 1 };
        let plan: [u64;3] = if stage == 0 {
            if sep == 0 { [next,0,0] } else { [1,0,0] }
        } else if stage == 1 {
            if reply == sep { [next,1,0] } else { [4,0,sep] }
        } else if stage == 2 {
            if reply == 0 { [3,(offset+1) as u64,0] } else { [5,offset,0] }
        } else {
            if reply == 19 { [0,(offset+2) as u64,0] } else { [6,(offset+1) as u64,19] }
        };
        ext_equal(r,plan)
    }),
))]
fn label_step(stage: u64, sep: u64, named: bool, reply: u64) -> [u64;3] {
    generated_statement::omega_label([stage,sep,named as u64,reply]).1
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn label_cursor(t: Seq<Token<'_>>, count: int, k: int, given: bool, name: &str)
        -> (Result<(usize,usize),InputError>,int)
    {
        let next = if k == count { 0usize } else { (k + 1) as usize };
        let cursor = (next,k as usize);
        let i = if k == 0 { 0int } else { 1 };
        if !given { (Ok(cursor),0) }
        else if k == count {
            if t.len() == 0 || t[0].operand != 5 { (Err(InputError::Mark(5)),0) }
            else { (Ok(cursor),1) }
        } else if k > 0 && (t.len() == 0 || t[0].operand != 8) { (Err(InputError::Mark(8)),0) }
        else if t.len() <= i || t[i].raw.spec_bytes() != name.spec_bytes() { (Err(InputError::Name),i) }
        else if t.len() <= i+1 || t[i+1].operand != 19 { (Err(InputError::Mark(19)),i+1) }
        else { (Ok(cursor),i+2) }
    }
}

impl<'a> Cursor<'a> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).position + old(self).tokens.len() <= 4096, done <= names.len() <= 4096,
        ensures
            ({
                let name = if done < names.len() { names[done as int] } else { "" };
                let expected = label_cursor(old(self).tokens@,names.len() as int,done as int,given,name);
                &&& r == expected.0
                &&& final(self).position == old(self).position + expected.1
                &&& final(self).tokens@ == old(self).tokens@.skip(expected.1)
            }),
            final(self).position + final(self).tokens.len() == old(self).position + old(self).tokens.len(),
            r.is_ok() ==> {
                let name = if done < names.len() { names[done as int] } else { "" };
                &&& input_head(*old(self),*final(self),names.len() as int,done as int,given,name)
                &&& r.unwrap().0 == (if done == names.len() { 0int } else { done + 1 })
                &&& r.unwrap().1 == done
            },
    ))]
    pub fn input_header(&mut self, names: &[&str], done: usize, given: bool)
        -> Result<(usize,usize), InputError>
    {
        let (sep, next, named, pos) = formal(names.len(), done, given);
        let ts = self.tokens;
        let mut stage = 0;
        let mut reply = 0;
        #[cfg(verus_keep_ghost)]
        let name_at: Ghost<int> = verus_exec_expr!(Ghost(if sep == 0 { 0 } else { 1 }));
        loop {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                stage <= 3,
                done <= names.len(), names.len() <= 4096, sep <= 8, pos == done,
                named == (given && done < names.len()),
                verus_proof_expr!(next == if done == names.len() { 0int } else { done+1 }),
                verus_proof_expr!(sep == if !given { 0int } else if done == names.len() { 5 }
                    else if done == 0 { 0 } else { 8 }),
                verus_proof_expr!(name_at@ == if sep == 0 { 0int } else { 1 }),
                verus_proof_expr!(*self == *old(self) && self.tokens == ts
                    && self.position + ts.len() <= 4096),
                verus_proof_expr!(stage == 1 ==> sep != 0 && reply == head_mark(ts@,0)),
                verus_proof_expr!(stage >= 2 ==> named && (sep != 0 ==> head_mark(ts@,0) == sep)),
                verus_proof_expr!(stage == 2 ==> (reply == 0) == (name_at@ < ts.len()
                    && ts[name_at@].raw.spec_bytes() == names[pos as int].spec_bytes())),
                verus_proof_expr!(stage == 3 ==> name_at@ < ts.len()
                    && ts[name_at@].raw.spec_bytes() == names[pos as int].spec_bytes()
                    && reply == head_mark(ts@,name_at@+1)),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases(3-stage);
            let [action, span, mark] = label_step(stage,sep,named,reply);
            match action {
                1 | 3 => reply = read_mark(ts,span as usize,2),
                2 => {
                    reply = match source_item(ts,span as usize,false) {
                        Some(t) => name_order(t.raw.as_bytes(),names[pos].as_bytes()),
                        None => 1,
                    };
                }
                _ => {
                    let result = match action {
                        0 => Ok((next,pos)),
                        5 => Err(InputError::Name),
                        _ => Err(InputError::Mark(mark)),
                    };
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        let name = if done < names.len() { names[done as int] } else { "" };
                        let expected = label_cursor(ts@,names.len() as int,done as int,given,name);
                        assert(result == expected.0 && span == expected.1) by {
                            if stage == 0 {} else if stage == 1 {} else if stage == 2 {} else {}
                        }
                        assert(span <= ts.len());
                    }
                    if span > 0 { self.take(span as usize,Slot::Span).unwrap(); }
                    return result;
                }
            }
            stage = action;
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).position + old(self).tokens.len() <= 4096,
        ensures ({
            let ts = old(self).tokens@;
            if !read { r == Ok(None) && *final(self) == *old(self) }
            else if ts.len() == 0 { r == Err(InputError::Eof) && *final(self) == *old(self) }
            else {
                &&& final(self).tokens@ == ts.skip(1)
                &&& final(self).position == old(self).position + 1
                &&& r == match argument_value(ts[0].raw.spec_bytes(),binding) {
                    Some(n) => Ok(Some(n)),
                    None => Err(InputError::Literal),
                }
            }
        }),
    ))]
    fn input_number(&mut self, read: bool, binding: Option<(&[u8],u64)>)
        -> Result<Option<u64>,InputError>
    {
        let action = generated_scanner::omega_witness_token([read as u64,self.tokens.len() as u64]).1[0];
        let token = match action {
            0 => return Ok(None),
            2 => &self.take(1,Slot::Span).unwrap()[0],
            _ => return Err(InputError::Eof),
        };
        let value = number_argument(token.raw.as_bytes(), binding).ok_or(InputError::Literal)?;
        Ok(Some(value))
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn input_head(a: Cursor<'_>, b: Cursor<'_>, count: int, k: int, given: bool, name: &str) -> bool {
        let ts = a.tokens@;
        let start = if k == 0 { 0int } else { 1 };
        let n = if !given { 0int } else if k == count { 1 } else { start + 2 };
        &&& suffix_of(a,b) && b.position == a.position + n
        &&& given && k == count ==> ts[0].operand == 5
        &&& given && k < count ==> {
            &&& k > 0 ==> ts[0].operand == 8
            &&& ts[start].raw.spec_bytes() == name.spec_bytes()
            &&& ts[start+1].operand == 19
        }
    }

    pub open spec fn input_width(ty: Type, j: int) -> int {
        if ty.reg { ty.bits as int }
        else if j + 1 == ty.slots { ty.bits - 64*j }
        else { 64 }
    }

    pub open spec fn bounds_written(ty: Type, n: int) -> int {
        if ty.reg { if ty.bits < 64 { n } else { 0 } }
        else if n == ty.slots && ty.bits < 64*n { 1 } else { 0 }
    }

    pub open spec fn word_span(ty: Type, given: bool, n: int) -> int {
        if !given { 0 } else if ty.reg || ty.slots > 1 { 2*n } else { n }
    }

    pub open spec fn bound_words(ty: Type, first: int, given: bool, binding: Option<(&[u8], u64)>,
        ts: Seq<Token<'_>>, lanes: Seq<Atom>, words: Seq<u64>, limits: Seq<(usize,u8)>,
        start: int, n: int) -> bool
    {
        &&& lanes.len() == n
        &&& words.len() == (if given { first+n } else { 0int })
        &&& limits.len() == start + bounds_written(ty,n)
        &&& word_span(ty,given,n) <= ts.len()
        &&& forall|j: int| 0 <= j < n ==> {
            let width = input_width(ty,j);
            let list = ty.reg || ty.slots > 1;
            let at = if list { 2*j + 1 } else { j };
            &&& #[trigger] lanes[j] == Atom::Param((first+j) as usize)
            &&& given ==> argument_value(ts[at].raw.spec_bytes(),binding) == Some(words[first+j])
            &&& given && list ==> ts[at-1].operand == (if j == 0 { 9int } else { 8 })
            &&& width < 64 ==> {
                let k = start + (if ty.reg { j } else { 0int });
                &&& k < limits.len()
                &&& limits[k] == ((first+j) as usize, width as u8)
            }
        }
    }
}

impl<'a> Cursor<'a> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).position + old(self).tokens.len() <= 4096,
            first <= 4096*64, 1 <= ty.slots <= 64, 1 <= ty.bits <= 4096,
            ty.reg ==> ty.bits <= 64,
            !ty.reg ==> 64*(ty.slots-1) < ty.bits <= 64*ty.slots,
            old(lanes).len() == 0, old(words).len() == (if given { first as int } else { 0int }),
        ensures final(lanes).len() <= ty.slots,
            final(words)@.take(old(words)@.len() as int) == old(words)@,
            final(limits)@.take(old(limits)@.len() as int) == old(limits)@,
            bound_words(ty, first as int, given, binding, old(self).tokens@,
                final(lanes)@, final(words)@, final(limits)@, old(limits)@.len() as int,
                final(lanes).len() as int),
            r.is_ok() ==> {
            let ts = old(self).tokens@;
            let list = given && (ty.reg || ty.slots > 1);
            let used = word_span(ty,given,ty.slots as int) + list as int;
            &&& r.unwrap() == first + ty.slots
            &&& used <= ts.len()
            &&& list ==> ts[used-1].operand == 10
            &&& final(self).position == old(self).position + used
            &&& final(self).tokens@ == ts.skip(used)
            &&& final(lanes).len() == ty.slots
        },
    ))]
    pub fn bind_words(&mut self, ty: Type, first: usize, given: bool, binding: Option<(&[u8], u64)>,
        lanes: &mut Vec<Atom>, words: &mut Vec<u64>, limits: &mut Vec<(usize,u8)>)
        -> Result<usize, InputError>
    {
        let mut pos = 0;
        loop {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                first <= 4096*64, 1 <= ty.slots, ty.slots <= 64, pos <= ty.slots,
                1 <= ty.bits, ty.bits <= 4096,
                verus_proof_expr!(ty.reg ==> ty.bits <= 64),
                verus_proof_expr!(!ty.reg ==> 64*(ty.slots-1) < ty.bits <= 64*ty.slots),
                verus_proof_expr!(old(self).position + old(self).tokens.len() <= 4096),
                verus_proof_expr!(self.position == old(self).position + word_span(ty,given,pos as int)),
                verus_proof_expr!(self.tokens@ == old(self).tokens@.skip(word_span(ty,given,pos as int))),
                verus_proof_expr!(old(words)@.len() == (if given { first as int } else { 0int })),
                verus_proof_expr!(words@.take(old(words)@.len() as int) == old(words)@),
                verus_proof_expr!(limits@.take(old(limits)@.len() as int) == old(limits)@),
                verus_proof_expr!(bound_words(ty, first as int, given, binding, old(self).tokens@,
                    lanes@, words@, limits@, old(limits)@.len() as int, pos as int)),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases(ty.slots - pos);
            let (mark, step) = input_step(ty, first, pos, given, words.len());
            if self.take(1, Slot::Operand(mark)).is_err() { return Err(InputError::Mark(mark)); }
            match step {
                InputStep::Invalid => return Err(InputError::Shape),
                InputStep::End(end) => return Ok(end),
                InputStep::Word { index, next, read, narrow } => {
                    let result = self.input_number(read,binding);
                    let word = commit_input(index,next,read,narrow,result)?;
                    lanes.push(Atom::Param(word.index));
                    if let Some(value) = word.witness { words.push(value); }
                    if let Some(width) = word.narrow { limits.push((word.index,width)); }
                    pos = word.next;
                }
            }
        }
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct Value {
    pub reg: bool,
    pub bits: u16,
    pub lanes: Vec<Atom>,
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn parameter_base(params: Seq<Type>, i: int) -> int
        decreases i
    {
        if i <= 0 { 0 } else { parameter_base(params,i-1) + params[i-1].slots }
    }

    // Relate a whole argument to its exact input span. Preserve both
    // earlier vectors so later arguments cannot rewrite an earlier word.
    pub open spec fn input_field(a: Cursor<'_>, b: Cursor<'_>, end: Cursor<'_>,
        names: Seq<&str>, params: Seq<Type>, k: int, given: bool, binding: Option<(&[u8], u64)>,
        prior: Seq<u64>, bounds: Seq<(usize,u8)>, words: Seq<u64>, limits: Seq<(usize,u8)>,
        lanes: Seq<Atom>) -> bool
    {
        let ty = params[k];
        let list = given && (ty.reg || ty.slots > 1);
        let used = word_span(ty,given,ty.slots as int) + list as int;
        &&& input_head(a,b,params.len() as int,k,given,names[k])
        &&& suffix_of(b,end) && end.position == b.position + used
        &&& list ==> b.tokens[used-1].operand == 10
        &&& words.take(prior.len() as int) == prior
        &&& limits.take(bounds.len() as int) == bounds
        &&& bound_words(ty,parameter_base(params,k),given,binding,b.tokens@,lanes,
                words,limits,bounds.len() as int,ty.slots as int)
    }

    #[verifier::opaque]
    pub open spec fn input_prefix<'a>(start: Cursor<'a>, end: Cursor<'a>,
        names: Seq<&'a str>, params: Seq<Type>, k: int, given: bool, binding: Option<(&[u8], u64)>,
        words: Seq<u64>, limits: Seq<(usize,u8)>) -> bool
        decreases k
    {
        if k <= 0 {
            start == end && words.len() == 0 && limits.len() == 0
        } else {
            exists|a:Cursor<'a>,b:Cursor<'a>,previous:Seq<u64>,bounds:Seq<(usize,u8)>,lanes:Seq<Atom>| {
                &&& input_prefix(start,a,names,params,k-1,given,binding,previous,bounds)
                &&& #[trigger] input_field(a,b,end,names,params,k-1,given,binding,previous,bounds,words,limits,lanes)
            }
        }
    }

    proof fn extend_inputs<'a>(start: Cursor<'a>, a: Cursor<'a>, b: Cursor<'a>, end: Cursor<'a>,
        names: Seq<&'a str>, params: Seq<Type>, k: int, given: bool, binding: Option<(&[u8], u64)>,
        old_words: Seq<u64>, old_limits: Seq<(usize,u8)>, words: Seq<u64>, limits: Seq<(usize,u8)>,
        lanes: Seq<Atom>)
        requires 0 <= k < params.len(), suffix_of(start,a),
            input_prefix(start,a,names,params,k,given,binding,old_words,old_limits),
            input_field(a,b,end,names,params,k,given,binding,old_words,old_limits,words,limits,lanes),
        ensures input_prefix(start,end,names,params,k+1,given,binding,words,limits), suffix_of(start,end)
    {
        assert(ext_equal(b.tokens@,start.tokens@.skip(b.position-start.position)));
        assert(ext_equal(end.tokens@,start.tokens@.skip(end.position-start.position)));
        reveal_with_fuel(input_prefix,2);
        assert(input_prefix(start,a,names,params,k+1-1,given,binding,old_words,old_limits));
        assert(input_field(a,b,end,names,params,k+1-1,given,binding,old_words,old_limits,words,limits,lanes));
        assert(input_prefix(start,end,names,params,k+1,given,binding,words,limits));
    }

    pub open spec fn input_list<'a>(start: Cursor<'a>, end: Cursor<'a>,
        names: Seq<&'a str>, params: Seq<Type>, given: bool, binding: Option<(&[u8], u64)>,
        words: Seq<u64>, limits: Seq<(usize,u8)>) -> bool
    {
        let n = params.len() as int;
        exists|a:Cursor<'a>| #[trigger] input_prefix(start,a,names,params,n,given,binding,words,limits)
            && input_head(a,end,n,n,given,"")
    }

    pub open spec fn input_type(ty: Type) -> bool {
        &&& 1 <= ty.slots <= 64 && 1 <= ty.bits <= 4096
        &&& ty.reg ==> ty.bits <= 64
        &&& !ty.reg ==> 64*(ty.slots-1) < ty.bits <= 64*ty.slots
    }

    pub open spec fn input_row(params: Seq<Type>, i: int, v: Value, ready: bool) -> bool {
        &&& v.reg == params[i].reg && v.bits == params[i].bits
        &&& v.lanes.len() == if ready { params[i].slots as int } else { 0int }
        &&& forall|j: int| 0 <= j < v.lanes.len() ==> {
            let p = parameter_base(params,i)+j;
            &&& 0 <= p < 4096*64
            &&& #[trigger] v.lanes[j] == Atom::Param(p as usize)
        }
    }
}

impl<'a> Cursor<'a> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).position + old(self).tokens.len() <= 4096,
            params.len() == names.len() == old(values).len() <= 4096,
            old(words).len() == 0, old(limits).len() == 0,
            forall|i: int| 0 <= i < params.len() ==> input_type(#[trigger] params[i]),
            forall|i: int| 0 <= i < params.len() ==> input_row(params@,i,#[trigger] old(values)[i],false),
        ensures r.is_ok() ==> {
            &&& input_list(*old(self),*final(self),names@,params@,given,binding,final(words)@,final(limits)@)
            &&& suffix_of(*old(self),*final(self))
            &&& r.unwrap() == parameter_base(params@,params.len() as int)
            &&& final(words).len() == (if given { r.unwrap() as int } else { 0int })
            &&& !given ==> final(self).position == old(self).position && final(self).tokens@ == old(self).tokens@
            &&& final(values).len() == params.len()
            &&& forall|i: int| 0 <= i < params.len()
                ==> input_row(params@,i,#[trigger] final(values)[i],true)
        },
    ))]
    pub fn bind_inputs(&mut self, params: &[Type], names: &[&str], given: bool,
        binding: Option<(&[u8], u64)>, values: &mut [Value], words: &mut Vec<u64>,
        limits: &mut Vec<(usize,u8)>) -> Result<usize, (usize, InputError)>
    {
        let mut k = 0;
        let mut first = 0;
        #[cfg(verus_keep_ghost)]
        proof! { reveal(input_prefix); }
        loop {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                params.len() == values.len(), names.len() == params.len(),
                k <= params.len(), params.len() <= 4096,
                verus_proof_expr!(first <= 64*k),
                verus_proof_expr!(first == parameter_base(params@,k as int)),
                verus_proof_expr!(suffix_of(*old(self),*self)),
                verus_proof_expr!(input_prefix(*old(self),*self,names@,params@,k as int,given,binding,words@,limits@)),
                verus_proof_expr!(self.position + self.tokens.len() <= 4096),
                verus_proof_expr!(!given ==> self.position == old(self).position && self.tokens@ == old(self).tokens@),
                verus_proof_expr!(words.len() == (if given { first as int } else { 0int })),
                verus_proof_expr!(forall|i: int| 0 <= i < params.len() ==> input_type(#[trigger] params[i])),
                verus_proof_expr!(forall|i: int| 0 <= i < params.len()
                    ==> input_row(params@,i,#[trigger] values[i],i < k)),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases(params.len() - k);
            #[cfg(verus_keep_ghost)]
            let before = *self;
            let (next,pos) = match self.input_header(names,k,given) {
                Err(e) => return Err((k,e)),
                Ok((0,_)) => {
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        assert(input_head(before,*self,params.len() as int,k as int,given,""));
                        assert(ext_equal(self.tokens@,old(self).tokens@.skip(self.position-old(self).position)));
                        assert(input_list(*old(self),*self,names@,params@,given,binding,words@,limits@));
                    }
                    return Ok(first);
                }
                Ok(next) => next,
            };
            #[cfg(verus_keep_ghost)]
            let start = *self;
            #[cfg(verus_keep_ghost)]
            let snapshot: Ghost<(Seq<u64>, Seq<(usize,u8)>)> = verus_exec_expr!(Ghost((words@,limits@)));
            first = match self.bind_words(params[pos],first,given,binding,
                &mut values[pos].lanes,words,limits) {
                Err(e) => return Err((pos,e)),
                Ok(end) => end,
            };
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(input_row(params@, k as int, values[k as int], true));
                assert(parameter_base(params@,next as int) == first);
                extend_inputs(*old(self),before,start,*self,names@,params@,k as int,given,binding,
                    snapshot@.0,snapshot@.1,words@,limits@,values[k as int].lanes@);
            }
            k = next;
        }
    }
}

pub enum InputStep {
    End(usize),
    Word { index: usize, next: usize, read: bool, narrow: Option<u8> },
    Invalid,
}

struct InputWord {
    index: usize,
    next: usize,
    narrow: Option<u8>,
    witness: Option<u64>,
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires narrow.is_some() ==> 1 <= narrow.unwrap() <= 63,
    ensures r == match reply {
        Err(e) => Err(e),
        Ok(witness) => if witness.is_some() == read { Ok(InputWord { index, next, narrow, witness }) }
            else { Err(InputError::Shape) },
    },
))]
fn commit_input(index: usize, next: usize, read: bool, narrow: Option<u8>, reply: Result<Option<u64>,InputError>)
    -> Result<InputWord,InputError>
{
    let (status,value) = match &reply {
        Ok(None) => (0,0),
        Ok(Some(value)) => (1,*value),
        Err(_) => (2,0),
    };
    let width = narrow.unwrap_or(0);
    let [action, index, next, bits, concrete, value] = generated_decl::omega_input_commit([
        read as u64,status,index as u64,next as u64,width as u64,value,
    ]).1;
    match action {
        1 => Ok(InputWord { index: index as usize, next: next as usize,
            narrow: if bits == 0 { None } else { Some(bits as u8) },
            witness: if concrete == 1 { Some(value) } else { None },
        }),
        2 => Err(reply.unwrap_err()),
        _ => Err(InputError::Shape),
    }
}

// A single cursor numbers the inputs and the optional witness. At the
// closing delimiter, the next argument starts exactly past the last word.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires first <= 4096 * 64, 1 <= ty.slots <= 64, pos <= ty.slots,
        1 <= ty.bits <= 4096, ty.reg ==> ty.bits <= 64,
        !ty.reg ==> 64 * (ty.slots - 1) < ty.bits <= 64 * ty.slots,
    ensures
        r.0 == (if !given || (!ty.reg && ty.slots == 1) { 0int }
            else if pos == 0 { 9 } else if pos == ty.slots { 10 } else { 8 }),
        match r.1 {
            InputStep::Invalid => given && written != first + pos,
            InputStep::End(end) => pos == ty.slots && end == first + ty.slots &&
                (given ==> written == end),
            InputStep::Word { index, next, read, narrow } => {
                let width = if ty.reg { ty.bits as int } else if pos + 1 < ty.slots { 64int }
                    else { ty.bits - 64 * pos };
                pos < ty.slots && next == pos + 1 && next <= ty.slots &&
                ty.slots - next < ty.slots - pos && index == first + pos &&
                first <= index < first + ty.slots && read == given &&
                (read ==> written == index && written + 1 == first + next) &&
                (narrow.is_some() == (width < 64)) &&
                (narrow.is_some() ==> 1 <= narrow.unwrap() == width)
            },
        },
))]
pub fn input_step(ty: Type, first: usize, pos: usize, given: bool, written: usize) -> (u64, InputStep) {
    let width = live_width(ty.reg, ty.bits, ty.slots, pos);
    let (_, [mark, index, next, action, bits]) = generated_decl::omega_position([
        first as u64, ty.slots as u64, pos as u64, given as u64, written as u64,
        ty.reg as u64, width as u64,
    ]);
    let step = match action {
        0 => InputStep::End(index as usize),
        1 | 2 => {
            let narrow = if bits == 0 { None } else { Some(bits as u8) };
            InputStep::Word { index: index as usize, next: next as usize, read: action == 2, narrow }
        }
        _ => InputStep::Invalid,
    };
    (mark, step)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires 1 <= bits <= 4096, 1 <= words <= 64, pos <= words,
        reg ==> bits <= 64,
        !reg ==> 64 * (words - 1) < bits <= 64 * words,
    ensures 1 <= r <= 64,
        reg ==> r == bits,
        !reg && pos + 1 != words ==> r == 64,
        !reg && pos + 1 == words ==> 64 * pos + r == bits,
))]
pub fn live_width(reg: bool, bits: u16, words: usize, pos: usize) -> u16 {
    let r = generated_layout::omega_lane_width([reg as u64,bits as u64,words as u64,pos as u64]).1[0];
    #[cfg(verus_keep_ghost)]
    proof! {
        if !reg && pos + 1 == words {
            let n = bits as int - 1;
            let a = if 2048 <= n { n - 2048 } else { n };
            let b = if 1024 <= a { a - 1024 } else { a };
            let c = if 512 <= b { b - 512 } else { b };
            let d = if 256 <= c { c - 256 } else { c };
            let e = if 128 <= d { d - 128 } else { d };
            let f = if 64 <= e { e - 64 } else { e };
            assert(0 <= a < 2048 && 0 <= b < 1024 && 0 <= c < 512 &&
                0 <= d < 256 && 0 <= e < 128 && 0 <= f < 64);
            assert(r == f + 1);
            assert(a % 64 == n % 64 && b % 64 == a % 64 &&
                c % 64 == b % 64 && d % 64 == c % 64 &&
                e % 64 == d % 64 && f % 64 == e % 64) by(nonlinear_arith)
                requires a == if 2048 <= n { n - 2048 } else { n },
                    b == if 1024 <= a { a - 1024 } else { a },
                    c == if 512 <= b { b - 512 } else { b },
                    d == if 256 <= c { c - 256 } else { c },
                    e == if 128 <= d { d - 128 } else { d },
                    f == if 64 <= e { e - 64 } else { e };
            assert(n % 64 == n - 64*pos) by(nonlinear_arith)
                requires 64*pos <= n < 64*pos + 64;
            assert(64*pos + r == bits);
        }
    }
    r as u16
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn word_cap(bits: u16) -> u64 {
        if bits == 0 || bits > 64 { 0 } else { u64::MAX >> (64u16 - bits) }
    }

    pub open spec fn with_limits(prefix: Seq<(Atom, Atom)>, widths: Seq<(usize, u8)>, n: int)
        -> Seq<(Atom, Atom)>
        decreases n
    {
        if n <= 0 { prefix }
        else {
            let before = with_limits(prefix, widths, n - 1);
            let (index, bits) = widths[n - 1];
            let pair = (Atom::Param(index), Atom::Const(word_cap(bits as u16)));
            if bits >= 64 || prefix.contains(pair) { before } else { before.push(pair) }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires kind <= 3,
    ensures result[0] == if kind == 0 { if bits < 64 { 1int } else { 0 } } else { kind + 1 },
        result[1] == 0,
        result[2] == if kind == 0 { word_cap(bits) } else if kind == 1 { index } else { 0 },
))]
fn word_bound(kind: u64, bits: u16, index: u64) -> [u64;3] {
    let result = generated_layout::omega_word_bound([kind,bits as u64,index]).1;
    #[cfg(verus_keep_ghost)]
    proof! {
        if kind == 0 {
            if bits > 64 {
                assert(result[2] == 0);
            } else {
                let b = bits;
                let value = result[2];
                match b {
                    0 => { assert(value == word_cap(b)); },
                    1 => { assert(u64::MAX >> 63u16 == 1u64) by(bit_vector); assert(value == 1u64); assert(word_cap(b) == value); },
                    2 => { assert(u64::MAX >> 62u16 == 3u64) by(bit_vector); assert(value == 3u64); assert(word_cap(b) == value); },
                    3 => { assert(u64::MAX >> 61u16 == 7u64) by(bit_vector); assert(value == 7u64); assert(word_cap(b) == value); },
                    4 => { assert(u64::MAX >> 60u16 == 15u64) by(bit_vector); assert(value == 15u64); assert(word_cap(b) == value); },
                    5 => { assert(u64::MAX >> 59u16 == 31u64) by(bit_vector); assert(value == 31u64); assert(word_cap(b) == value); },
                    6 => { assert(u64::MAX >> 58u16 == 63u64) by(bit_vector); assert(value == 63u64); assert(word_cap(b) == value); },
                    7 => { assert(u64::MAX >> 57u16 == 127u64) by(bit_vector); assert(value == 127u64); assert(word_cap(b) == value); },
                    8 => { assert(u64::MAX >> 56u16 == 255u64) by(bit_vector); assert(value == 255u64); assert(word_cap(b) == value); },
                    9 => { assert(u64::MAX >> 55u16 == 511u64) by(bit_vector); assert(value == 511u64); assert(word_cap(b) == value); },
                    10 => { assert(u64::MAX >> 54u16 == 1023u64) by(bit_vector); assert(value == 1023u64); assert(word_cap(b) == value); },
                    11 => { assert(u64::MAX >> 53u16 == 2047u64) by(bit_vector); assert(value == 2047u64); assert(word_cap(b) == value); },
                    12 => { assert(u64::MAX >> 52u16 == 4095u64) by(bit_vector); assert(value == 4095u64); assert(word_cap(b) == value); },
                    13 => { assert(u64::MAX >> 51u16 == 8191u64) by(bit_vector); assert(value == 8191u64); assert(word_cap(b) == value); },
                    14 => { assert(u64::MAX >> 50u16 == 16383u64) by(bit_vector); assert(value == 16383u64); assert(word_cap(b) == value); },
                    15 => { assert(u64::MAX >> 49u16 == 32767u64) by(bit_vector); assert(value == 32767u64); assert(word_cap(b) == value); },
                    16 => { assert(u64::MAX >> 48u16 == 65535u64) by(bit_vector); assert(value == 65535u64); assert(word_cap(b) == value); },
                    17 => { assert(u64::MAX >> 47u16 == 131071u64) by(bit_vector); assert(value == 131071u64); assert(word_cap(b) == value); },
                    18 => { assert(u64::MAX >> 46u16 == 262143u64) by(bit_vector); assert(value == 262143u64); assert(word_cap(b) == value); },
                    19 => { assert(u64::MAX >> 45u16 == 524287u64) by(bit_vector); assert(value == 524287u64); assert(word_cap(b) == value); },
                    20 => { assert(u64::MAX >> 44u16 == 1048575u64) by(bit_vector); assert(value == 1048575u64); assert(word_cap(b) == value); },
                    21 => { assert(u64::MAX >> 43u16 == 2097151u64) by(bit_vector); assert(value == 2097151u64); assert(word_cap(b) == value); },
                    22 => { assert(u64::MAX >> 42u16 == 4194303u64) by(bit_vector); assert(value == 4194303u64); assert(word_cap(b) == value); },
                    23 => { assert(u64::MAX >> 41u16 == 8388607u64) by(bit_vector); assert(value == 8388607u64); assert(word_cap(b) == value); },
                    24 => { assert(u64::MAX >> 40u16 == 16777215u64) by(bit_vector); assert(value == 16777215u64); assert(word_cap(b) == value); },
                    25 => { assert(u64::MAX >> 39u16 == 33554431u64) by(bit_vector); assert(value == 33554431u64); assert(word_cap(b) == value); },
                    26 => { assert(u64::MAX >> 38u16 == 67108863u64) by(bit_vector); assert(value == 67108863u64); assert(word_cap(b) == value); },
                    27 => { assert(u64::MAX >> 37u16 == 134217727u64) by(bit_vector); assert(value == 134217727u64); assert(word_cap(b) == value); },
                    28 => { assert(u64::MAX >> 36u16 == 268435455u64) by(bit_vector); assert(value == 268435455u64); assert(word_cap(b) == value); },
                    29 => { assert(u64::MAX >> 35u16 == 536870911u64) by(bit_vector); assert(value == 536870911u64); assert(word_cap(b) == value); },
                    30 => { assert(u64::MAX >> 34u16 == 1073741823u64) by(bit_vector); assert(value == 1073741823u64); assert(word_cap(b) == value); },
                    31 => { assert(u64::MAX >> 33u16 == 2147483647u64) by(bit_vector); assert(value == 2147483647u64); assert(word_cap(b) == value); },
                    32 => { assert(u64::MAX >> 32u16 == 4294967295u64) by(bit_vector); assert(value == 4294967295u64); assert(word_cap(b) == value); },
                    33 => { assert(u64::MAX >> 31u16 == 8589934591u64) by(bit_vector); assert(value == 8589934591u64); assert(word_cap(b) == value); },
                    34 => { assert(u64::MAX >> 30u16 == 17179869183u64) by(bit_vector); assert(value == 17179869183u64); assert(word_cap(b) == value); },
                    35 => { assert(u64::MAX >> 29u16 == 34359738367u64) by(bit_vector); assert(value == 34359738367u64); assert(word_cap(b) == value); },
                    36 => { assert(u64::MAX >> 28u16 == 68719476735u64) by(bit_vector); assert(value == 68719476735u64); assert(word_cap(b) == value); },
                    37 => { assert(u64::MAX >> 27u16 == 137438953471u64) by(bit_vector); assert(value == 137438953471u64); assert(word_cap(b) == value); },
                    38 => { assert(u64::MAX >> 26u16 == 274877906943u64) by(bit_vector); assert(value == 274877906943u64); assert(word_cap(b) == value); },
                    39 => { assert(u64::MAX >> 25u16 == 549755813887u64) by(bit_vector); assert(value == 549755813887u64); assert(word_cap(b) == value); },
                    40 => { assert(u64::MAX >> 24u16 == 1099511627775u64) by(bit_vector); assert(value == 1099511627775u64); assert(word_cap(b) == value); },
                    41 => { assert(u64::MAX >> 23u16 == 2199023255551u64) by(bit_vector); assert(value == 2199023255551u64); assert(word_cap(b) == value); },
                    42 => { assert(u64::MAX >> 22u16 == 4398046511103u64) by(bit_vector); assert(value == 4398046511103u64); assert(word_cap(b) == value); },
                    43 => { assert(u64::MAX >> 21u16 == 8796093022207u64) by(bit_vector); assert(value == 8796093022207u64); assert(word_cap(b) == value); },
                    44 => { assert(u64::MAX >> 20u16 == 17592186044415u64) by(bit_vector); assert(value == 17592186044415u64); assert(word_cap(b) == value); },
                    45 => { assert(u64::MAX >> 19u16 == 35184372088831u64) by(bit_vector); assert(value == 35184372088831u64); assert(word_cap(b) == value); },
                    46 => { assert(u64::MAX >> 18u16 == 70368744177663u64) by(bit_vector); assert(value == 70368744177663u64); assert(word_cap(b) == value); },
                    47 => { assert(u64::MAX >> 17u16 == 140737488355327u64) by(bit_vector); assert(value == 140737488355327u64); assert(word_cap(b) == value); },
                    48 => { assert(u64::MAX >> 16u16 == 281474976710655u64) by(bit_vector); assert(value == 281474976710655u64); assert(word_cap(b) == value); },
                    49 => { assert(u64::MAX >> 15u16 == 562949953421311u64) by(bit_vector); assert(value == 562949953421311u64); assert(word_cap(b) == value); },
                    50 => { assert(u64::MAX >> 14u16 == 1125899906842623u64) by(bit_vector); assert(value == 1125899906842623u64); assert(word_cap(b) == value); },
                    51 => { assert(u64::MAX >> 13u16 == 2251799813685247u64) by(bit_vector); assert(value == 2251799813685247u64); assert(word_cap(b) == value); },
                    52 => { assert(u64::MAX >> 12u16 == 4503599627370495u64) by(bit_vector); assert(value == 4503599627370495u64); assert(word_cap(b) == value); },
                    53 => { assert(u64::MAX >> 11u16 == 9007199254740991u64) by(bit_vector); assert(value == 9007199254740991u64); assert(word_cap(b) == value); },
                    54 => { assert(u64::MAX >> 10u16 == 18014398509481983u64) by(bit_vector); assert(value == 18014398509481983u64); assert(word_cap(b) == value); },
                    55 => { assert(u64::MAX >> 9u16 == 36028797018963967u64) by(bit_vector); assert(value == 36028797018963967u64); assert(word_cap(b) == value); },
                    56 => { assert(u64::MAX >> 8u16 == 72057594037927935u64) by(bit_vector); assert(value == 72057594037927935u64); assert(word_cap(b) == value); },
                    57 => { assert(u64::MAX >> 7u16 == 144115188075855871u64) by(bit_vector); assert(value == 144115188075855871u64); assert(word_cap(b) == value); },
                    58 => { assert(u64::MAX >> 6u16 == 288230376151711743u64) by(bit_vector); assert(value == 288230376151711743u64); assert(word_cap(b) == value); },
                    59 => { assert(u64::MAX >> 5u16 == 576460752303423487u64) by(bit_vector); assert(value == 576460752303423487u64); assert(word_cap(b) == value); },
                    60 => { assert(u64::MAX >> 4u16 == 1152921504606846975u64) by(bit_vector); assert(value == 1152921504606846975u64); assert(word_cap(b) == value); },
                    61 => { assert(u64::MAX >> 3u16 == 2305843009213693951u64) by(bit_vector); assert(value == 2305843009213693951u64); assert(word_cap(b) == value); },
                    62 => { assert(u64::MAX >> 2u16 == 4611686018427387903u64) by(bit_vector); assert(value == 4611686018427387903u64); assert(word_cap(b) == value); },
                    63 => { assert(u64::MAX >> 1u16 == 9223372036854775807u64) by(bit_vector); assert(value == 9223372036854775807u64); assert(word_cap(b) == value); },
                    64 => { assert(u64::MAX >> 0u16 == 18446744073709551615u64) by(bit_vector); assert(value == 18446744073709551615u64); assert(word_cap(b) == value); },
                    _ => { assert(false); },
                }
            }
        }
    }
    result
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == word_cap(bits),
))]
pub fn limit(bits: u16) -> u64 {
    word_bound(0,bits,0)[2]
}
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires match request { WordLimit::Bits(bits) => bits <= 4096, _ => true },
    ensures r == match request {
        WordLimit::Bits(bits) => if bits < 64 { Some(((a, Atom::Const(word_cap(bits))),1u64)) } else { None },
        WordLimit::Index(n) => Some(((a, Atom::Const(n)),2u64)),
        WordLimit::Exact(Op::Add) => Some(((a, Atom::Const(0)),3u64)),
        WordLimit::Exact(Op::Sub) => Some(((a, Atom::Const(0)),4u64)),
    },
))]
pub fn obligation(a: Atom, request: WordLimit) -> Option<((Atom, Atom), u64)> {
    let (kind, bits, index) = match request {
        WordLimit::Bits(bits) => (0, bits, 0),
        WordLimit::Index(n) => (1, 0, n),
        WordLimit::Exact(Op::Add) => (2, 0, 0),
        WordLimit::Exact(Op::Sub) => (3, 0, 0),
    };
    let [reason, _, bound] = word_bound(kind, bits, index);
    if reason == 0 { return None; }
    Some(((a, Atom::Const(bound)), reason))
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires bits <= 4096,
    ensures r == if bits < 64 { Some((a, Atom::Const(word_cap(bits)))) } else { None },
))]
pub fn local_bound(a: Atom, bits: u16) -> Option<(Atom, Atom)> {
    match obligation(a, WordLimit::Bits(bits)) {
        Some((pair,_)) => Some(pair),
        None => None,
    }
}

// Only the original conditions participate in lookup. The layout pass
// supplies narrow word indices in input order, once per input word.
#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures final(rows)@.take(old(rows)@.len() as int) == old(rows)@,
        final(rows)@ == with_limits(old(rows)@, widths@, widths@.len() as int),
))]
pub fn append_limits(rows: &mut Vec<(Atom, Atom)>, widths: &[(usize, u8)]) {
    let explicit = rows.len();
    let mut i = 0;
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            i <= widths.len(), explicit <= rows.len(),
            verus_proof_expr!(explicit == old(rows)@.len()),
            verus_proof_expr!(rows@.take(explicit as int) == old(rows)@),
            verus_proof_expr!(rows@ == with_limits(old(rows)@, widths@, i as int)),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases(widths.len() - i);
        let Some((slot,_,_,next)) = node_step(0,i,widths.len(),0) else { return; };
        let (index, width) = widths[slot];
        let [missing, present, cap] = word_bound(0, width as u16, 0);
        let pair = (Atom::Param(index), Atom::Const(cap));
        let known = has_bound(&rows[..explicit], pair);
        if [missing, present][known as usize] == 1 {
            rows.push(pair);
        }
        i = next;
    }
}

/// Two known widths must agree. An unsized literal inherits the other width.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        left == 0 && right == 0 ==> r == fallback,
        left != 0 && right != 0 && left != right ==> r == 0,
        left != 0 && (right == 0 || right == left) ==> r == left,
        left == 0 && right != 0 ==> r == right,
))]
pub fn common_width(left: u16, right: u16, fallback: u16) -> u16 {
    let (_, [width]) = generated_expr::omega_common([left as u64, right as u64, fallback as u64]);
    width as u16
}

/// Scalar-only contexts still allow multiple words of a single integer.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == (lreg == rreg && left == right && 1 <= left <= 64 && (!scalar || !lreg)),
))]
pub fn same_shape(lreg: bool, left: usize, rreg: bool, right: usize, scalar: bool) -> bool {
    let (_, [count]) = generated_expr::omega_lanes([
        if lreg {1} else {0}, left as u64, if rreg {1} else {0}, right as u64, if scalar {1} else {0},
    ]);
    count != 0
}

/// Width zero marks a conflict. The left shape determines the proposed
/// storage. Both operands must still match it, including the register tag.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires left.slots <= 64, left.bits <= 4096, right.bits <= 4096, 1 <= fallback <= 4096,
    ensures r.reg == left.reg, r.slots <= 64, r.bits <= 4096,
        (r.bits == 0) == (left.bits != 0 && right.bits != 0 && left.bits != right.bits),
        r.bits != 0 ==> r.bits == (if left.bits != 0 { left.bits }
            else if right.bits != 0 { right.bits } else { fallback }),
        r.reg ==> r.slots == left.slots,
        !r.reg && r.bits > 0 ==> 64 * (r.slots - 1) < r.bits <= 64 * r.slots,
))]
pub fn expression_type(left: Type, right: Type, fallback: u16) -> Type {
    let bits = common_width(left.bits, right.bits, fallback);
    let (_, [slots]) = generated_layout::omega_layout_slots([
        left.reg as u64, left.slots as u64, bits as u64,
    ]);
    Type { reg: left.reg, slots: slots as usize, bits }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires bits <= 4096,
    ensures r == (source != 0 || bits == 0 ||
        forall|j: int| 0 <= j < lanes@.len() ==> match #[trigger] lanes@[j] {
            Atom::Const(n) => n <= word_cap(if bits > 64 { 64u16 } else { bits }),
            _ => false,
        }),
))]
fn literals_fit(source: u16, bits: u16, lanes: &[Atom]) -> bool {
    let [width, count] = generated_operand::omega_literal_scan([
        1, source as u64, bits as u64, lanes.len() as u64,
    ]).1;
    let count = count as usize;
    if count == 0 { return true; }
    let cap = limit(width as u16);
    let mut i = 0usize;
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            i < count, count == lanes.len(), source == 0, bits > 0,
            verus_proof_expr!(cap == word_cap(if bits > 64 { 64u16 } else { bits })),
            verus_proof_expr!(forall|j: int| 0 <= j < i ==> match #[trigger] lanes@[j] {
                Atom::Const(n) => n <= cap, _ => false,
            }),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases(count - i);
        let (origin, value) = key(lanes[i]);
        let [action,next] =
            generated_layout::omega_literal_step([count as u64,i as u64,cap,origin,value]).1;
        if action == 0 { return false; }
        if action == 1 { return true; }
        i = next as usize;
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn scalar_literal(v: Value) -> bool {
        !v.reg && v.bits == 0
    }

    pub open spec fn constants_fit(v: &Value, bits: u16) -> bool {
        v.bits != 0 || bits == 0 ||
            forall|j: int| 0 <= j < v.lanes.len() ==> match #[trigger] v.lanes@[j] {
                Atom::Const(n) => n <= word_cap(if bits > 64 { 64u16 } else { bits }),
                _ => false,
            }
    }

    pub open spec fn has_storage(v: Value, ty: Type) -> bool {
        v.reg == ty.reg && v.lanes.len() == (if scalar_literal(v) { 1int } else { ty.slots as int })
    }

    pub open spec fn word_at(v: Value, i: int) -> Atom {
        if i < v.lanes.len() { v.lanes@[i] } else { Atom::Const(0) }
    }

    pub open spec fn bound_plan(v: Value, count: usize, plan: u64) -> bool {
        if scalar_literal(v) { plan == 2 && v.lanes.len() == 1 }
        else { plan == 1 && v.lanes.len() == count }
    }

    pub(crate) open spec fn fits_shape(a: Type, target: Type) -> bool {
        a.reg == target.reg && a.slots == (if a.bits == 0 && !a.reg { 1usize } else { target.slots })
    }

    spec fn admission_error(left: &Value, right: Option<&Value>, target: Type) -> Option<u64> {
        if target.bits == 0 { Some(0) }
        else if !constants_fit(left,target.bits) || right.is_some() && !constants_fit(right.unwrap(),target.bits) {
            Some(1)
        } else if target.slots == 0 || target.reg && target.bits > 64 || !has_storage(*left,target)
            || right.is_some() && !has_storage(*right.unwrap(),target) {
            Some(if target.bits <= 64 { 2 } else { 3 })
        } else { None }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires target.slots <= 64, target.bits <= 4096, reply[0] <= 2, reply[1] <= 2,
    ensures
        r[0] == if target.bits == 0 { 0int }
            else if reply[0] == 2 || paired && reply[1] == 2 { 1 }
            else if left.bits == 0 && reply[0] == 0 { 6 }
            else if paired && right.bits == 0 && reply[1] == 0 { 7 }
            else if target.slots == 0 || target.reg && target.bits > 64 || !fits_shape(left,target)
                || paired && !fits_shape(right,target) { if target.bits <= 64 { 2int } else { 3 } }
            else if target.bits <= 64 { 4 } else { 5 },
        4 <= r[0] <= 5 ==> {
            &&& r[1] == if left.bits == 0 && !left.reg { 2int } else { 1 }
            &&& r[2] == if paired && right.bits == 0 && !right.reg { 2int } else { 1 }
        },
        r[3] == if r[0] == 7 { 1int } else { 0 },
))]
pub(crate) fn type_request(left: Type, right: Type, target: Type, paired: bool, reply: [u64;2]) -> [u64;4] {
    generated_expr::omega_admission([
        paired as u64, target.bits as u64,
        left.reg as u64, left.bits as u64, left.slots as u64,
        right.reg as u64, right.bits as u64, right.slots as u64,
        target.reg as u64, target.slots as u64, reply[0], reply[1],
    ]).1
}

// Complete all requested literal reads before accepting the storage plan.
// The single-value path never requests the right slot.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires target.slots <= 64, target.bits <= 4096,
    ensures (match r { Ok(_) => None, Err(code) => Some(code) }) == admission_error(left,right,target),
        r.is_ok() ==> bound_plan(*left,target.slots,r.unwrap().0),
        r.is_ok() && right.is_some() ==> bound_plan(*right.unwrap(),target.slots,r.unwrap().1),
))]
fn admit_type(left: &Value, right: Option<&Value>, target: Type) -> Result<(u64,u64),u64> {
    let values = [left,right.unwrap_or(left)];
    let a = values[0].ty();
    let b = values[1].ty();
    let paired = right.is_some();
    let mut reply = [0u64;2];
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            verus_proof_expr!(reply[0] <= 2 && reply[1] <= 2 && paired == right.is_some()),
            target.slots <= 64, target.bits <= 4096,
            verus_proof_expr!(values[0] == left && values[1] == right.unwrap_or(left)),
            verus_proof_expr!(a == Type { reg: left.reg, bits: left.bits, slots: left.lanes.len() }),
            verus_proof_expr!(b == Type { reg: values[1].reg, bits: values[1].bits, slots: values[1].lanes.len() }),
            verus_proof_expr!(reply[0] != 0 ==> (reply[0] == 1) == constants_fit(left,target.bits)),
            verus_proof_expr!(reply[1] != 0 ==> (reply[1] == 1) == constants_fit(values[1],target.bits)),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((verus_proof_expr!((reply[0] == 0) as int + (reply[1] == 0) as int),));
        let [action,left_plan,right_plan,source] = type_request(a,b,target,paired,reply);
        match action {
            0..=3 => return Err(action),
            4 | 5 => return Ok((left_plan,right_plan)),
            _ => (),
        }
        let i = source as usize;
        let value = values[i];
        let fits = literals_fit(value.bits,target.bits,&value.lanes);
        reply[i] = if fits { 1 } else { 2 };
    }
}

// Plan 1 reads exact storage. Plan 2 reads the low literal and supplies
// zero above it. Shape and width have already been checked by resolve.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires 1 <= plan <= 2, pos < 64, lanes.len() > 0,
        plan == 1 ==> pos < lanes.len(),
    ensures r == (if plan == 2 && pos > 0 { Atom::Const(0) } else { lanes@[pos as int] }),
))]
fn limb_source(plan: u64, lanes: &[Atom], pos: usize) -> Atom {
    let (_, [source,padding]) = generated_expr::omega_limb_source([plan, pos as u64]);
    if source == 1 { lanes[pos] } else { Atom::Const(padding) }
}

impl Value {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r.reg == self.reg, r.slots == self.lanes.len(), r.bits == self.bits,
    ))]
    pub fn ty(&self) -> Type {
        Type { reg: self.reg, bits: self.bits, slots: self.lanes.len() }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires input_type(ty), self.bits <= 4096,
        ensures
            r.is_some() == ((self.bits == 0 || self.bits == ty.bits)
                && constants_fit(&self, ty.bits) && has_storage(self, ty)),
            r.is_some() ==> {
                let v = r.unwrap();
                &&& v.reg == ty.reg && v.bits == ty.bits && v.lanes.len() == ty.slots
                &&& forall|i: int| 0 <= i < ty.slots ==> v.lanes@[i] == word_at(self, i)
            },
    ))]
    pub fn typed(self, ty: Type) -> Option<Self> {
        let count = ty.slots;
        let target = Type { bits: common_width(self.bits,ty.bits,ty.bits), ..ty };
        let (plan,_) = admit_type(&self,None,target).ok()?;
        #[cfg(verus_keep_ghost)]
        let input: Ghost<Value> = verus_exec_expr!(Ghost(self));
        let mut lanes = self.lanes;
        loop {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                count <= 64, 1 <= lanes.len(), lanes.len() <= count,
                verus_proof_expr!(lanes.len() < count ==> plan == 2 && input@.lanes.len() == 1),
                verus_proof_expr!(forall|j: int| 0 <= j < lanes.len() ==>
                    #[trigger] lanes@[j] == word_at(input@,j)),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::ensures([
                lanes.len() == count,
                verus_proof_expr!(forall|j: int| 0 <= j < count ==>
                    #[trigger] lanes@[j] == word_at(input@,j)),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases(count - lanes.len());
            let Some((slot,_,_,_)) = node_step(0,lanes.len(),count,0) else { break; };
            let zero = limb_source(plan, &lanes, slot);
            lanes.push(zero);
        }
        Some(Value { reg: ty.reg, bits: ty.bits, lanes })
    }
}

pub(crate) struct Pair<'a> {
    pub(crate) left: &'a Value,
    pub(crate) right: &'a Value,
    pub(crate) plans: (u64, u64),
    pub(crate) bits: u16,
    pub(crate) count: usize,
}

#[cfg(verus_keep_ghost)]
verus! {
    impl Pair<'_> {
        pub closed spec fn valid(&self) -> bool {
            &&& 1 <= self.count <= 64 && 1 <= self.bits <= 4096
            &&& self.left.reg == self.right.reg
            &&& self.left.reg ==> self.bits <= 64
            &&& !self.left.reg ==> 64 * (self.count - 1) < self.bits <= 64 * self.count
            &&& bound_plan(*self.left, self.count, self.plans.0)
            &&& bound_plan(*self.right, self.count, self.plans.1)
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    pub closed spec fn pair_error(left: &Value, right: &Value, default: u16) -> Option<u64> {
        let bits = if left.bits != 0 { left.bits } else if right.bits != 0 { right.bits } else { default };
        let conflict = left.bits != 0 && right.bits != 0 && left.bits != right.bits;
        let fits = constants_fit(left, bits) && constants_fit(right, bits);
        let slots = if left.reg { left.lanes.len() as int } else { (bits + 63) / 64 };
        let ty = Type { reg: left.reg, bits, slots: slots as usize };
        let shape = slots > 0 && (!left.reg || bits <= 64)
            && has_storage(*left, ty) && has_storage(*right, ty);
        if left.lanes.len() > 64 || left.bits > 4096 || right.bits > 4096 { Some(2) }
        else if conflict { Some(0) }
        else if !fits { Some(1) }
        else if !shape { Some(if bits <= 64 { 2 } else { 3 }) }
        else { None }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires 1 <= default <= 4096,
    ensures
        (match r { Err(e) => Some(e), Ok(_) => None }) == pair_error(left,right,default),
        r.is_ok() ==> {
            let bits = if left.bits != 0 { left.bits } else if right.bits != 0 { right.bits } else { default };
            let slots = if left.reg { left.lanes.len() as int } else { (bits + 63) / 64 };
            &&& r.unwrap().valid()
            &&& r.unwrap().bits == bits && r.unwrap().count == slots
            &&& r.unwrap().left == left && r.unwrap().right == right
        },
))]
pub(crate) fn pair<'a>(left: &'a Value, right: &'a Value, default: u16) -> Result<Pair<'a>, u64> {
    let bits = generated_wiring::omega_pair_width([
        default as u64,left.lanes.len() as u64,left.bits as u64,right.bits as u64,
    ]).1[0];
    if bits == 0 { return Err(2); }
    let target = expression_type(left.ty(), right.ty(), bits as u16);
    let plans = admit_type(left,Some(right),target)?;
    Ok(Pair { left, right, plans, bits: target.bits, count: target.slots })
}

impl Pair<'_> {

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.valid(), pos < self.count,
        ensures r == (word_at(*self.left, pos as int), word_at(*self.right, pos as int)),
    ))]
    pub(crate) fn at(&self, pos: usize) -> (Atom, Atom) {
        (limb_source(self.plans.0, &self.left.lanes, pos),
         limb_source(self.plans.1, &self.right.lanes, pos))
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == !matches!(atom, Atom::Temp(_)),
))]
pub fn fallback_source(atom: Atom) -> bool {
    generated_wiring::omega_available([key(atom).0, 0, 1, 0]).1[0] == 1
}

#[derive(Debug)]
pub(crate) enum ReturnError {
    Predicate,
    GuardArithmetic,
    Missing,
    LoopShape,
    Shape,
    Computation,
    Source,
    Duplicate,
    Guard,
    Otherwise,
    Suffix,
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn fits_output(v: Value, ty: Type) -> bool {
        (v.bits == 0 || v.bits == ty.bits) && constants_fit(&v,ty.bits) && has_storage(v,ty)
    }

    pub open spec fn output_words(v: Value, ty: Type, out: Value) -> bool {
        &&& out.bits == ty.bits && out.reg == ty.reg && out.lanes.len() == ty.slots
        &&& forall|i:int| 0 <= i < ty.slots ==> #[trigger] out.lanes@[i] == word_at(v,i)
    }

    pub open spec fn available_word(a: Atom) -> bool {
        !matches!(a,Atom::Temp(_))
    }

    pub open spec fn all_available(words: Seq<Atom>) -> bool {
        forall|i:int| 0 <= i < words.len() ==> available_word(#[trigger] words[i])
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == all_available(words@),
))]
fn available_words(words: &[Atom]) -> bool {
    let end = words.len();
    let mut i = 0;
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            i <= end, end == words.len(),
            verus_proof_expr!(forall|j:int| 0 <= j < i ==> available_word(#[trigger] words@[j])),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases(end - i);
        let Some((slot,_,_,next)) = node_step(0,i,end,0) else { return true; };
        if !fallback_source(words[slot]) { return false; }
        i = next;
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires shape <= 2, ready <= 2,
    ensures r == if fail && nodes != 0 { 2int } else if shape == 2 { 5 }
        else if !fail { if shape == 1 { 1 } else { 4 } }
        else if shape != 1 { 3 } else if ready == 2 { 6 } else if ready == 1 { 1 } else { 3 },
))]
fn return_action(fail: bool, nodes: usize, shape: u64, ready: u64) -> u64 {
    generated_body::omega_returned([fail as u64,nodes as u64,shape,ready]).1[0]
}

impl Value {
    // A failed branch cannot refer to a temporary, even through an alias.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires input_type(ty), self.bits <= 4096,
        ensures
            r.is_ok() == (fits_output(self,ty) && (!fail || nodes == 0 && all_available(self.lanes@))),
            r.is_ok() ==> output_words(self,ty,r.unwrap()),
            r.is_ok() && fail ==> all_available(r.unwrap().lanes@),
            fail && nodes != 0 ==> matches!(r,Err(ReturnError::Computation)),
            fail && nodes == 0 && r.is_err() ==> matches!(r,Err(ReturnError::Source)),
            !fail && r.is_err() ==> matches!(r,Err(ReturnError::Shape)),
    ))]
    pub(crate) fn returned(self, ty: Type, fail: bool, nodes: usize) -> Result<Self,ReturnError> {
        if return_action(fail,nodes,2,2) == 2 { return Err(ReturnError::Computation); }
        let shaped = self.typed(ty);
        #[cfg(verus_keep_ghost)]
        proof! {
            if let Some(out) = &shaped {
                assert(output_words(self,ty,*out));
                assert(forall|i:int| 0 <= i < out.lanes.len() ==> out.lanes@[i] == word_at(self,i));
            }
        }
        let probe = return_action(fail,nodes,shaped.is_some() as u64,2);
        let code = if probe == 6 {
            let out = shaped.as_ref().unwrap();
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(output_words(self,ty,*out));
                assert(forall|i:int| 0 <= i < out.lanes.len() ==> out.lanes@[i] == word_at(self,i));
            }
            let ready = available_words(&out.lanes);
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(self.lanes.len() <= out.lanes.len());
                if all_available(self.lanes@) {
                    assert forall|i:int| 0 <= i < out.lanes.len() implies
                        available_word(#[trigger] out.lanes@[i]) by
                    {
                        assert(out.lanes@[i] == word_at(self,i));
                        if i < self.lanes.len() { assert(out.lanes@[i] == self.lanes@[i]); }
                        else { assert(out.lanes@[i] == Atom::Const(0)); }
                    }
                }
                if all_available(out.lanes@) {
                    assert forall|i:int| 0 <= i < self.lanes.len() implies
                        available_word(#[trigger] self.lanes@[i]) by
                    {
                        assert(out.lanes@[i] == word_at(self,i));
                        assert(self.lanes@[i] == out.lanes@[i]);
                    }
                }
            }
            return_action(fail,nodes,1,ready as u64)
        } else { probe };
        match code {
            1 => {
                let out = shaped.unwrap();
                #[cfg(verus_keep_ghost)]
                proof! {
                    if fail {
                        assert forall|i:int| 0 <= i < out.lanes.len() implies
                            available_word(#[trigger] out.lanes@[i]) by {
                            assert(out.lanes@[i] == word_at(self,i));
                        }
                    }
                }
                Ok(out)
            }
            2 => Err(ReturnError::Computation),
            3 => Err(ReturnError::Source),
            _ => Err(ReturnError::Shape),
        }
    }
}

#[derive(Debug)]
pub(crate) enum ContractError<'a> {
    Loop(LoopError<'a>),
    Mark(u64, &'a str),
    Return(ReturnError),
    Host(String),
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires done <= 6,
    ensures r.0 == (if done == 2 && widths.is_none() { 8 }
        else if done == 2 && widths.is_some() && widths.unwrap() > 0 { 3 }
        else if done == 2 || done == 3 { if nodes.is_none() { 9 } else if nodes.unwrap() == 0 { 5 } else { 4 } }
        else { done + 1 }),
        r.1 == (if r.0 == 2 { Some(predicate_read()) } else { None }),
))]
pub(crate) fn function_step(done: u64, widths: Option<usize>, nodes: Option<usize>) -> (u64, Option<ReadPlan>) {
    let (_, [step, request]) = generated_procedure::omega_entrance([
        done,widths.is_some() as u64,widths.unwrap_or(0) as u64,
        nodes.is_some() as u64,nodes.unwrap_or(0) as u64,
    ]);
    let pre = if request == 0 { None } else {
        match branch(false, request) {
            Phase::Clause(plan) => Some(plan),
            _ => None,
        }
    };
    (step, pre)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires done <= 6, 1 <= action <= 6, before <= 4096,
    ensures r.0 == if failed { 0int }
        else if (if action == 3 || action == 4 { before == after } else { before < after })
        { 1int } else { 2int },
        r.1 == if r.0 == 1 { action } else { done },
))]
pub(crate) fn function_receipt(done: u64, action: u64, before: usize, after: usize, failed: bool)
    -> (u64,u64)
{
    let [event,phase] = generated_procedure::omega_function_reply([
        done, action, before as u64, after as u64, failed as u64,
    ]).1;
    (event,phase)
}

struct FunctionRead<'a,'s,H> {
    name: &'a str,
    open: u64,
    sig: Signature<'a>,
    same: bool,
    count: usize,
    witness: Vec<u64>,
    implicit: Vec<(usize,u8)>,
    reader: BodyRead<'s,H>,
    // Only signature, predicates and executable blocks can publish a lane width.
    used: bool,
    pre: Conditions,
    prefix: usize,
    post: Cursor<'a>,
    body: Option<Definition>,
}

// Read only the table requested by Omega.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires done <= 6, (done == 2 || done == 3) ==> read.is_some(),
    ensures r.0 == (if done == 2 && read.unwrap().implicit.len() > 0 { 3 }
        else if done == 2 || done == 3 {
            if read.unwrap().reader.store.ordered.len() > 0 { 4 } else { 5 }
        } else { done + 1 }),
        done < r.0 <= 7,
        r.1 == (if r.0 == 2 { Some(predicate_read()) } else { None }),
))]
fn function_request<H>(done: u64, read: Option<&FunctionRead<'_,'_,H>>) -> (u64, Option<ReadPlan>) {
    let mut widths = None;
    let mut nodes = None;
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            done <= 6,
            verus_proof_expr!((done == 2 || done == 3) ==> read.is_some()),
            verus_proof_expr!(widths.is_some() ==> done == 2 && widths.unwrap() == read.unwrap().implicit.len()),
            verus_proof_expr!(nodes.is_some() ==> (done == 3 || (done == 2 && widths == Some(0)))
                && nodes.unwrap() == read.unwrap().reader.store.ordered.len()),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases(verus_proof_expr!(widths.is_none() as int + nodes.is_none() as int));
        let plan = function_step(done,widths,nodes);
        match plan.0 {
            8 => widths = Some(read.unwrap().implicit.len()),
            9 => nodes = Some(read.unwrap().reader.store.ordered.len()),
            _ => return plan,
        }
    }
}

// Capture the returned rows and cursor before adding any width bounds.
// Body and contract reads can change the reader without changing this record.
#[cfg(verus_keep_ghost)]
pub(crate) type Premises = (Seq<(Atom,Atom)>,usize,Symbols<Value>);

#[cfg(verus_keep_ghost)]
pub(crate) type Tables = (Seq<Node>, Seq<Check>);

#[cfg(verus_keep_ghost)]
verus! {
    impl<'a,H: Diagnostics> FunctionRead<'a,'_,H> {
        pub closed spec fn ready(&self, h: Opening<'a>, start: Cursor<'a>, at: Cursor<'a>, done: u64,
            source: Option<Premises>, parsed: Option<Definition>, tables: Tables, base: usize) -> bool {
            let i = h.input;
            let src = start.tokens@;
            let offset = self.post.position - start.position;
            let end = offset + self.post.tokens.len();
            &&& self.open == 12 && self.name == h.name && self.sig == i.sig && self.count == i.count
            &&& self.reader.store.coherent() && self.reader.store.base == base
            &&& forall|k:int| 0 <= k < self.sig.params.len() ==> input_type(#[trigger] self.sig.params@[k])
            &&& self.witness == i.witness && self.implicit == i.implicit && self.same == h.same
            &&& input_type(self.sig.output) && self.sig.names.len() > 0
            &&& well_marked(start) && marked_types(start) && suffix_of(start,at)
            &&& done == 1 ==> at == start && source.is_none()
            &&& done >= 2 ==> source.is_some() && start.position < source.unwrap().1 <= at.position
                && source.unwrap().0.len() > 0 && source.unwrap().2 == i.symbols
            &&& done == 2 ==> self.pre@ == source.unwrap().0
            &&& done >= 3 ==> self.pre@ == with_limits(source.unwrap().0,i.implicit@,i.implicit.len() as int)
            &&& 1 <= done <= 5 ==> {
                &&& self.reader.names == i.symbols && self.reader.names.readable()
                &&& self.reader.env.pair == self.sig.pair
                &&& self.reader.env.ready() && self.reader.env.mode == 0 && self.reader.steps@.len() == 0 && self.reader.reads@.len() == 0
                &&& 2 <= done < 5 ==> at.position == source.unwrap().1
                &&& done < 4 ==> self.prefix == 0
                &&& done >= 4 ==> self.prefix == self.reader.store.ordered@.len()
                    && forall|k:int| 0 <= k < self.prefix ==> predicate_node(#[trigger] self.reader.store.ordered@[k])
                &&& done == 5 ==> {
                    &&& self.post.position == source.unwrap().1 && well_marked(self.post) && marked_types(self.post)
                    &&& 0 <= offset <= end < src.len()
                    &&& ext_equal(self.post.tokens@,src.subrange(offset,end))
                    &&& src[end].body == 12 && at.position == start.position + end + 1
                    &&& forall|k:int| 0 <= k < self.post.tokens.len() ==> #[trigger] self.post.tokens[k].body != 12
                }
            }
            &&& done == 6 ==> {
                let d = self.body.unwrap();
                &&& tables == (self.reader.store.ordered@,self.reader.store.checks.rows())
                &&& d.countdown.is_none() ==> tables.0 == self.reader.store.pinned().0
                &&& self.body.is_some() && self.body == parsed && at.position > start.position
                &&& d.keep == d.countdown.is_none()
                &&& d.countdown.is_some() ==> !self.sig.pair && !self.sig.output.reg && self.same && self.count == 1
                &&& !self.sig.pair ==> d.guard.len() == 0 && d.out.fallback.len() == 0
                &&& self.reader.reads@.len() == (if self.sig.pair { 3int } else if d.keep { 1int } else { 0int })
            }
        }
    }
}

pub(crate) struct Definition {
    keep: bool,
    pub guard: Conditions,
    pub prefix: usize,
    pub out: Outputs,
    pub countdown: Option<Countdown>,
}

#[derive(Debug)]
pub(crate) enum DefinitionError<'a> {
    Header(HeaderError<'a>),
    Body(&'a str, ContractError<'a>),
}

#[cfg(verus_keep_ghost)]
verus! {
    impl Definition {
        pub(crate) closed spec fn retained(&self, f: Compiled, tables: Tables) -> bool {
            &&& f.nodes@ == tables.0 && f.guard == self.guard && f.predicate_len == self.prefix
            &&& f.result == self.out.result && f.fallback == self.out.fallback
            &&& f.post == self.out.post && f.otherwise == self.out.otherwise
            &&& f.countdown == self.countdown
            &&& f.checks@ == if self.countdown.is_some() { Seq::empty() } else { tables.1 }
        }
    }

    // The input words must be those read at the signature's own token offsets.
    impl<'a> Opening<'a> {
        #[verifier::opaque]
        pub closed spec fn header_for(&self, origin: Cursor<'a>, next: Cursor<'a>,
            binding: Option<(&[u8],u64)>, types: &Symbols<Type>) -> bool {
            &&& origin.tokens.len() > 0 && self.name == origin.tokens[0].raw
            &&& suffix_of(origin,next) && next.position > origin.position
            &&& exists|from: Cursor<'a>, to: Cursor<'a>| {
                &&& suffix_of(origin,from) && from.position == origin.position + 1
                &&& #[trigger] self.input.complete(from,to,binding,*types,false)
                &&& to.tokens.len() > 0 && to.tokens[0].body == 33
                &&& suffix_of(to,next) && next.position == to.position + 1
            }
        }

        pub(crate) closed spec fn supplies(self, f: Compiled, explicit: Seq<(Atom,Atom)>) -> bool {
            let i = self.input;
            &&& f.name@ == self.name@
            &&& f.inputs == i.count && f.witness == i.witness
            &&& f.requires@ == with_limits(explicit,i.implicit@,i.implicit.len() as int)
            &&& f.params == i.sig.params && f.output == i.sig.output
            &&& !i.sig.pair ==> f.guard.len() == 0 && f.fallback.len() == 0
            &&& f.countdown.is_some() ==> !i.sig.pair && !f.output.reg &&
                f.inputs == 1 && f.checks.len() == 0
        }
    }

    proof fn delivered<'a>(origin: Cursor<'a>, start: Cursor<'a>, end: Cursor<'a>,
        h: Opening<'a>, binding: Option<(&[u8],u64)>, types: &Symbols<Type>, f: Compiled, rows: Premises)
        requires
            well_marked(origin), h.header_for(origin,start,binding,types),
            suffix_of(start,end), start.position < rows.1 <= end.position,
            rows.0.len() > 0, rows.2 == h.input.symbols, h.supplies(f,rows.0),
        ensures
            suffix_of(origin,end), end.position > origin.position,
            exists|s: Opening<'a>, a: Cursor<'a>| {
                &&& #[trigger] s.header_for(origin,a,binding,types)
                &&& suffix_of(a,end) && end.position > a.position
                &&& a.position < rows.1 && rows.0.len() > 0
                &&& s.input.symbols == rows.2 && s.supplies(f,rows.0)
            },
    {
        reveal(Opening::header_for);
        suffix_step(origin,start,end);
        assert(h.header_for(origin,start,binding,types));
    }
}

impl<'a> Cursor<'a> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires store.1 <= 4096, well_marked(*old(self)), marked_types(*old(self)), types.checked_types(), words.valid(), prior.ready(),
        ensures r.is_ok() ==> {
            let (f,_,n) = r.unwrap();
            &&& n == f.nodes.len() && n + store.1 <= 4096
            &&& forall|k:int| 0 <= k < f.params.len() ==> input_type(#[trigger] f.params@[k])
            &&& final(source)@.is_some() && final(source)@.unwrap().1 <= final(self).position
            &&& final(parsed)@.is_some() && final(parsed)@.unwrap().retained(f,final(tables)@)
            &&& suffix_of(*old(self),*final(self)) && well_marked(*final(self))
            &&& final(self).position > old(self).position
            &&& exists|h: Opening<'a>, at: Cursor<'a>| {
                &&& #[trigger] h.header_for(*old(self),at,binding,types)
                &&& suffix_of(at,*final(self)) && final(self).position > at.position
                &&& at.position < final(source)@.unwrap().1 && final(source)@.unwrap().0.len() > 0
                &&& h.input.symbols == final(source)@.unwrap().2
                &&& h.supplies(f,final(source)@.unwrap().0)
            }
        },
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    pub(crate) fn read_function<'s,H: Diagnostics>(&mut self, types: &'s Symbols<Type>,
        binding: Option<(&'a [u8],u64)>, prior: Scope<'s>, words: &Vocabulary, store: (H,usize),
        #[cfg(verus_keep_ghost)] source: &mut Ghost<Option<Premises>>,
        #[cfg(verus_keep_ghost)] parsed: &mut Ghost<Option<Definition>>,
        #[cfg(verus_keep_ghost)] tables: &mut Ghost<Tables>)
        -> Result<(Compiled,bool,usize),DefinitionError<'a>> where 'a: 's
    {
        use ContractError::*;
        let mut pending = Some(store);
        let mut read: Option<FunctionRead<'a,'s,H>> = None;
        let mut done = 0;
        #[cfg(verus_keep_ghost)]
        let mut head: Ghost<Option<(Opening<'a>,Cursor<'a>)>> = verus_exec_expr!(Ghost(None));
        #[cfg(verus_keep_ghost)]
        { *source = verus_exec_expr!(Ghost(None)); }
        loop {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                done <= 6,
                verus_proof_expr!(well_marked(*old(self)) && marked_types(*old(self)) && types.checked_types() && words.valid() && prior.ready()),
                verus_proof_expr!(done == 0 ==> read.is_none() && pending.is_some() && pending.unwrap().1 == store.1 <= 4096
                    && *self == *old(self) && source@.is_none()),
                verus_proof_expr!(done > 0 ==>
                    head@.is_some() && read.is_some() && well_marked(*self)
                    && head@.unwrap().0.header_for(*old(self),head@.unwrap().1,binding,types)
                    && match &read {
                        Some(f) => f.ready(head@.unwrap().0,head@.unwrap().1,*self,done,source@,parsed@,tables@,store.1)
                            && (done <= 5 ==> f.reader.env.prior == Some(prior) && f.reader.env.types == types
                                && f.reader.env.binding == binding),
                        None => false,
                    }),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases(7 - done);
            let (action, precondition) = function_request(done, read.as_ref());
            let start = self.position;
            let mut fault = None;
            match action {
                1 => match self.opening(types,binding,false) {
                    Err(e) => fault = Some(DefinitionError::Header(e)),
                    Ok(h) => {
                        #[cfg(verus_keep_ghost)]
                        proof! {
                            suffix_step(*old(self),*self,*self);
                            assert(h.header_for(*old(self),*self,binding,types)) by { reveal(Opening::header_for); }
                        }
                        #[cfg(verus_keep_ghost)]
                        { head = verus_exec_expr!(Ghost(Some((h,*self)))); }
                        let Inputs { sig, symbols, count, witness, implicit } = h.input;
                        let reader = BodyRead {
                            names: symbols,
                            env: from_signature(&sig,types,binding,prior),
                            store: node_store(pending.take().unwrap()),
                            #[cfg(verus_keep_ghost)]
                            steps: verus_exec_expr!(Ghost(Seq::empty())),
                            #[cfg(verus_keep_ghost)]
                            reads: verus_exec_expr!(Ghost(Seq::empty())),
                        };
                        read = Some(FunctionRead { name:h.name, open:h.open, used:sig.used, sig, same:h.same, count, witness,
                            implicit, reader, pre:Vec::new(), prefix:0, post:*self, body:None });
                    },
                },
                7 => {
                    let f = read.unwrap();
                    let nodes = f.reader.store.ordered;
                    let checks = f.reader.store.checks;
                    let n = nodes.len();
                    let output = f.body.unwrap().assemble(f.name.to_string(), f.sig, f.count, f.witness,
                        f.pre, nodes, checks.ordered(), Vec::new());
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        let (h,start) = head@.unwrap();
                        assert(parsed@.unwrap().retained(output,tables@));
                        delivered(*old(self),start,*self,h,binding,types,output,source@.unwrap());
                    }
                    return Ok((output,f.used,n));
                },
                _ => {
                    #[cfg(verus_keep_ghost)]
                    let before = *self;
                    let f = read.as_mut().unwrap();
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        let start = head@.unwrap().1;
                        type_suffix(start,start,*self);
                    }
                    let error = match action {
                        2 => match f.reader.predicate(self, &mut f.used, precondition.unwrap()) {
                            Ok(rows) => {
                                #[cfg(verus_keep_ghost)]
                                proof! { assert(rows.names@ == head@.unwrap().0.input.symbols); }
                                #[cfg(verus_keep_ghost)]
                                { *source = verus_exec_expr!(Ghost(Some((rows.ordered@,self.position,rows.names@)))); }
                                f.pre = rows.ordered;
                                None
                            },
                            Err(e) => Some(Host(e)),
                        },
                        3 => {
                            append_limits(&mut f.pre,&f.implicit);
                            #[cfg(verus_keep_ghost)]
                            proof! {
                                assert(f.pre@ == with_limits(source@.unwrap().0,f.implicit@,f.implicit.len() as int));
                            }
                            None
                        },
                        4 => match predicate_end(f.reader.store.predicate_nodes(),0,false) {
                            Ok(n) => { f.prefix = n; None },
                            Err(_) => Some(Return(ReturnError::Predicate)),
                        },
                        5 => match self.defer(f.open) {
                            Some(post) => {
                                #[cfg(verus_keep_ghost)]
                                proof! {
                                    deferred_slice(head@.unwrap().1,before,post);
                                }
                                f.post = post;
                                None
                            },
                            None => Some(Return(ReturnError::Missing)),
                        },
                        _ => {
                            let key = words.word(0,layout(2) as usize);
                            match definition(self,&mut f.post,f.sig.output,f.sig.pair,f.count,
                                f.same,f.prefix,f.sig.names[0],binding,key,&mut f.reader,&mut f.used) {
                                Ok(d) => {
                                    #[cfg(verus_keep_ghost)]
                                    {
                                        *parsed = verus_exec_expr!(Ghost(Some(d)));
                                        *tables = verus_exec_expr!(Ghost((
                                            if d.countdown.is_some() { f.reader.store.ordered@ }
                                            else { f.reader.store.pinned().0 },
                                            f.reader.store.checks.rows())));
                                    }
                                    f.body = Some(d);
                                    None
                                },
                                Err(e) => Some(e),
                            }
                        },
                    };
                    if let Some(e) = error {
                        fault = Some(DefinitionError::Body(f.sig.names[0],e));
                    } else {
                        #[cfg(verus_keep_ghost)]
                        proof! {
                            suffix_step(head@.unwrap().1,before,*self);
                            if done == 2 && action > 3 {
                                assert(f.implicit.len() == 0);
                                assert(with_limits(source@.unwrap().0,f.implicit@,0) == source@.unwrap().0);
                            }
                        }
                    }
                },
            }
            let (event,phase) = function_receipt(done,action,start,self.position,fault.is_some());
            match event {
                0 => return Err(fault.unwrap()),
                1 => done = phase,
                _ => unreachable!(),
            }
        }
    }
}

impl Definition {
    // The host owns the ordered map. The accepted loop plan supplies no
    // local rows, while the two ordinary plans retain the whole map.
    #[cfg_attr(verus_keep_ghost, verus_spec(f =>
        requires self.keep == self.countdown.is_none(),
        ensures f.name == name, f.inputs == count, f.params == sig.params, f.output == sig.output,
            f.witness == witness, f.requires == pre, f.guard == self.guard, f.nodes == nodes,
            f.predicate_len == self.prefix, f.countdown == self.countdown,
            f.result == self.out.result, f.fallback == self.out.fallback,
            f.post == self.out.post, f.otherwise == self.out.otherwise,
            f.checks == if self.countdown.is_none() { local } else { empty },
    ))]
    fn assemble<C>(self, name: String, sig: Signature<'_>, count: usize, witness: Vec<u64>,
        pre: Conditions, nodes: Vec<Node>, local: C, empty: C) -> Function<C>
    {
        let checks = if self.keep { local } else { empty };
        Function {
            name, inputs: count, params: sig.params, output: sig.output, checks, witness,
            requires: pre, guard: self.guard, predicate_len: self.prefix, nodes,
            result: self.out.result, fallback: self.out.fallback, post: self.out.post,
            otherwise: self.out.otherwise, countdown: self.countdown,
        }
    }
}

// Connect both consumers of the saved contract to the actual body reader.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires well_marked(*old(body)), marked_types(*old(body)), well_marked(*old(post)), input_type(ret),
        old(reader).store.coherent(),
        marked_types(*old(post)), old(reader).names.readable(), old(reader).env.ready(), old(reader).env.mode == 0, old(reader).steps@.len() == 0, old(reader).reads@.len() == 0,
        prefix == old(reader).store.ordered@.len(),
        forall|i:int| 0 <= i < prefix ==> predicate_node(#[trigger] old(reader).store.ordered@[i]),
    ensures r.is_ok() ==> {
        let d = r.unwrap();
        let h = final(reader).steps@;
        let rows = final(reader).reads@;
        let src = old(body).tokens@;
        let saved = old(post).tokens@;
        let names = old(reader).names;
        let o = d.out;
        &&& final(reader).store.coherent() && final(reader).store.base == old(reader).store.base
        &&& suffix_of(*old(body),*final(body))
            &&& final(body).position > old(body).position
        &&& d.keep == d.countdown.is_none()
        &&& d.countdown.is_some() == (src.len() > 0 && src[0].body == 14)
        &&& if d.countdown.is_some() {
            let c = d.countdown.unwrap();
            &&& !pair && !ret.reg && same && inputs == 1
            &&& h.len() == 0 && rows.len() == 0 && d.guard.len() == 0 && d.prefix == prefix
            &&& o.result@ == seq![Atom::Param(0)] && o.fallback.len() == 0
            &&& o.post.len() == 0 && o.otherwise.len() == 0
            &&& final(body).position == old(body).position + 22 && *final(post) == *old(post)
            &&& saved.len() == 4
            &&& Some(c.guard) == loop_at(src,saved,3,name.spec_bytes(),binding)
            &&& Some(c.invariant) == loop_at(src,saved,7,name.spec_bytes(),binding)
            &&& Some(c.step) == loop_at(src,saved,15,name.spec_bytes(),binding)
            &&& if saved[2].body == 17 { c.exit == 1 }
                else { Some(c.exit) == loop_at(src,saved,25,name.spec_bytes(),binding) }
        } else {
            let j = if pair { 1int } else { 0 };
            let v = rows[0].1.values@.last();
            &&& final(reader).store.pinned() == (final(reader).store.ordered@,h[j].3,old(reader).store.base)
            &&& final(post).tokens.len() == 0
            &&& rows.len() == h.len() && h.len() == if pair { 3int } else { 1 }
            &&& h[j].0 == Phase::Block(j as u64,block_read(j as u64)) && h[j].2.is_some()
            &&& output_words(h[j].2.unwrap(),ret,v) && o.result == v.lanes
            &&& rows[0].0 == equality_clause(!pair) && publishes(rows[0].1,names,key@,v)
            &&& rows[0].2 == o.post && o.post.len() > 0 && rows[0].3@ == d.guard@
            &&& if pair {
                let f = rows[1].1.values@.last();
                &&& h[0].0 == Phase::Clause(predicate_read()) && h[0].1 == Some(d.guard)
                &&& h[0].3 == d.prefix && d.prefix >= prefix
                &&& h[2].0 == Phase::Block(2,block_read(2)) && h[2].3 == 0 && h[2].2.is_some()
                &&& output_words(h[2].2.unwrap(),ret,f) && o.fallback == f.lanes
                &&& all_available(f.lanes@) && publishes(rows[1].1,names,key@,f)
                &&& rows[1].0 == complement_clause() && rows[2].0 == fallback_clause()
                &&& rows[1].1 == rows[2].1 && rows[1].4 == h[1].3 && rows[2].4 == 0
                &&& rows[2].2 == o.otherwise
            } else {
                &&& d.guard.len() == 0 && d.prefix == prefix && rows[0].4 == h[0].3
                &&& o.fallback.len() == 0 && o.otherwise.len() == 0
            }
        }
    },
))]
fn definition<'a,H: Diagnostics>(body: &mut Cursor<'a>, post: &mut Cursor<'a>,
    ret: Type, pair: bool, inputs: usize, same: bool, prefix: usize,
    name: &str, binding: Option<(&[u8],u64)>, key: &[u8], reader: &mut BodyRead<'_,H>, used: &mut bool)
    -> Result<Definition,ContractError<'a>>
{
    let look = body_mark(body.tokens,0);
    let plan = procedure(look,pair,inputs,ret.reg,same);
    #[cfg(verus_keep_ghost)]
    proof! {
        if look == 14 {
            assert(plan.code[1] == 3);
        } else if pair {
            assert(plan.code[1] == 11);
        } else {
            assert(plan.code[1] == 4);
        }
    }
    let keep = plan.code[32] == 1;
    let state = plan.code[34] as usize;
    match plan.prepare(body,post,ret,prefix,reader,used)? {
        Prepared::Countdown => {
            #[cfg(verus_keep_ghost)]
            proof! { assert(look == 14 && !pair && !ret.reg && same && inputs == 1); }
            let c = match body.read_countdown(post.tokens,name,binding) {
                Ok(c) => c,
                Err(e) => return Err(ContractError::Loop(e)),
            };
            let mut result = Vec::new();
            result.push(Atom::Param(state));
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(ext_equal(result@,seq![Atom::Param(0)]));
                assert(suffix_of(*old(body),*body));
            }
            let out = Outputs { result, fallback: Vec::new(), post: Vec::new(), otherwise: Vec::new() };
            return Ok(Definition { keep, guard: Vec::new(), prefix, out, countdown: Some(c) });
        }
        Prepared::Bind(plan,guard,end,success,fallback,size) => {
            #[cfg(verus_keep_ghost)]
            proof! { assert(look != 14 && pair == fallback.is_some()); }
            let mut names = symbols();
            std::mem::swap(&mut names,&mut reader.names);
            let mut result_key = Vec::new();
            result_key.extend_from_slice(key);
            let out = plan.contract(body,post,names,result_key,success,fallback,&guard,size,reader)?;
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(ext_equal(result_key@,key@));
                assert(reader.reads@[0].1.values@.last() == success);
                if pair {
                    assert(reader.reads@[1].1.values@.last() == fallback.unwrap());
                    assert(publishes(reader.reads@[1].1,old(reader).names,key@,fallback.unwrap()));
                }
                assert(publishes(reader.reads@[0].1,old(reader).names,key@,success));
            }
            return Ok(Definition { keep, guard, prefix: end, out, countdown: None });
        }
    }
}

pub(crate) struct Outputs {
    pub result: Vec<Atom>,
    pub fallback: Vec<Atom>,
    pub post: Conditions,
    pub otherwise: Conditions,
}

#[cfg(verus_keep_ghost)]
verus! {
    pub closed spec fn publishes(table: Symbols<Value>, base: Symbols<Value>, key: Seq<u8>, v: Value) -> bool {
        &&& table.valid()
        &&& table.keys@.drop_last() == base.keys@
        &&& table.keys@.last()@ == key
        &&& table.values@ == base.values@.push(v)
    }

    type Bindings = (Symbols<Value>,Seq<u8>,Value,Option<Value>);

    impl Procedure {
        pub closed spec fn contract_prefix(&self, rows: Seq<(ReadPlan,Symbols<Value>,Conditions,Conditions,usize)>,
            initial: Bindings, pair: bool, done: u64, names: &Symbols<Value>, spare: &Option<Value>,
            guard: Seq<(Atom,Atom)>, equations: &Conditions, otherwise: &Conditions, observed: usize) -> bool {
            let (base,key,success,fallback) = initial;
            let names = *names;
            let equations = *equations;
            let otherwise = *otherwise;
            let limit = if pair { 3int } else { 1 };
            &&& pair == fallback.is_some() && rows.len() <= limit
            &&& rows.len() == done
            &&& names.valid() && names.values.len() > 0
            &&& if rows.len() <= 1 {
                publishes(names,base,key,success) && *spare == fallback
            } else {
                publishes(names,base,key,fallback.unwrap()) && *spare == Some(success)
            }
            &&& rows.len() > 0 ==> {
                let row = rows[0];
                &&& row.0 == equality_clause(!pair) && publishes(row.1,base,key,success)
                &&& row.2 == equations && equations.len() > 0 && row.3@ == guard
                &&& rows.len() == 1 ==> observed == row.4
            }
            &&& rows.len() >= 2 ==> {
                let row = rows[1];
                row.0 == complement_clause() && row.1 == names && row.4 == observed
            }
            &&& if rows.len() == 3 {
                let row = rows[2];
                row.0 == fallback_clause() && row.1 == names && row.2 == otherwise && row.4 == 0
            } else { otherwise.len() == 0 }
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    impl Symbols<Value> {
        proof fn readable_result(&self, base: Symbols<Value>, value: Value)
            requires self.valid(), base.readable(), self.values@ == base.values@.push(value),
                value.lanes.len() > 0, value.bits <= 4096,
            ensures self.readable(),
        {
            assert forall|i:int| 0 <= i < self.values.len() implies
                (#[trigger] self.values@[i]).lanes.len() > 0 && self.values@[i].bits <= 4096 by {
                if i < base.values.len() { assert(self.values@[i] == base.values@[i]); }
                else { assert(self.values@[i] == value); }
            }
        }
    }
}

impl Procedure {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).valid(), old(self).at >= old(self).code[1],
            well_marked(*old(body)), well_marked(*old(post)),
        ensures r.is_ok() ==> final(self).valid() && final(self).at >= final(self).code[1]
            && *final(body) == *old(body) && well_marked(*final(post))
            && suffix_of(*old(post),*final(post))
            && r.unwrap().is_contract_marker()
            && final(self).at < final(self).code[0]
            && 40 <= final(self).code[final(self).at as int] <= 44
            && (r.unwrap() == Phase::Finish) == (final(self).code[final(self).at as int] == 44),
    ))]
    fn request<'a>(&mut self, body: &mut Cursor<'a>, post: &mut Cursor<'a>)
        -> Result<Phase,ContractError<'a>>
    {
        loop {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                verus_proof_expr!(self.valid() && self.at >= self.code[1]),
                verus_proof_expr!(well_marked(*body) && *body == *old(body)),
                verus_proof_expr!(well_marked(*old(post)) && well_marked(*post)),
                verus_proof_expr!(suffix_of(*old(post),*post)),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases(32 - self.at);
            #[cfg(verus_keep_ghost)]
            let before = *post;
            #[cfg(verus_keep_ghost)]
            let prior = self.at;
            let phase = match self.next(body,post) {
                Ok(Some(phase)) => phase,
                Ok(None) => return Err(ContractError::Return(ReturnError::Suffix)),
                Err((code,raw)) => return Err(ContractError::Mark(code,raw)),
            };
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(suffix_of(before,*post));
                suffix_step(*old(post),before,*post);
                if phase != Phase::Matched {
                    assert(self.at == prior);
                    assert(phase == operation(true,self.code[prior as int]));
                    assert(40 <= self.code[prior as int] <= 44);
                }
            }
            if !matches!(phase,Phase::Matched) { return Ok(phase); }
        }
    }
}

impl Symbols<Value> {
    // Binding always appends. Exchange the last value without touching the
    // sorted key index or copying either vector of output words.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).valid(), old(self).values.len() > 0,
        ensures final(self).valid(), final(self).keys == old(self).keys,
            final(self).order == old(self).order,
            final(self).values@ == old(self).values@.drop_last().push(replacement),
            r == old(self).values@.last(),
    ))]
    fn switch_result(&mut self, replacement: Value) -> Value {
        let current = self.values.pop().unwrap();
        self.values.push(replacement);
        #[cfg(verus_keep_ghost)]
        proof! { self.same_index(*old(self)); }
        current
    }
}
struct ContractEffect {
    action: u64,
    guard: bool,
    compare: bool,
    exchange: bool,
}

#[cfg(verus_keep_ghost)]
verus! {
    impl Phase {
        pub(crate) open spec fn is_contract_marker(self) -> bool {
            match self {
                Phase::Clause(q) => q == equality_clause(true) || q == equality_clause(false)
                    || q == complement_clause() || q == fallback_clause(),
                Phase::Finish => true,
                _ => false,
            }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires done <= 3, phase.is_some() ==> phase.unwrap().is_contract_marker(),
    ensures r.action <= 6,
        r.guard == (r.action == 1 || r.action == 2),
        r.compare == (r.action == 1),
        r.exchange == (r.action == 2),
        (r.action == 1) == (bound && done == 0 && phase == Some(Phase::Clause(equality_clause(!pair)))),
        (r.action == 2) == (bound && done == 1 && pair && phase == Some(Phase::Clause(complement_clause()))),
        (r.action == 3) == (bound && done == 2 && pair && phase == Some(Phase::Clause(fallback_clause()))),
        (r.action == 4) == (bound && done == (if pair { 3int } else { 1 }) && phase == Some(Phase::Finish)),
        (r.action == 5) == !bound,
        (r.action == 6) == (bound && phase.is_none()),
))]
fn contract_effect(bound: bool, pair: bool, done: u64, phase: Option<Phase>) -> ContractEffect {
    let mode = match phase { None => 5, Some(Phase::Clause(q)) => q.mode, _ => 0 };
    let [action,guard,compare,exchange] =
        generated_procedure::omega_contract_effect([bound as u64,pair as u64,done,mode]).1;
    ContractEffect { action, guard: guard == 1, compare: compare == 1, exchange: exchange == 1 }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == if slot == 1 { *old(live) } else if slot == 2 { *old(saved) } else { None },
        *final(live) == if slot == 1 { None } else { *old(live) },
        *final(saved) == if slot == 2 { None } else { *old(saved) },
))]
fn take_result(slot: u64, live: &mut Option<Value>, saved: &mut Option<Value>) -> Option<Value> {
    match slot {
        1 => live.take(),
        2 => saved.take(),
        _ => None,
    }
}

impl Procedure {
    // The only live result occupies the last row. Keep the displaced
    // success value for the output, and read both failure clauses after
    // the exchange. Ordinary returns use just the first clause.
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.valid(), self.at >= self.code[1], well_marked(*old(body)),
            well_marked(*old(post)), marked_types(*old(post)), base.readable(),
            old(reader).store.coherent(), old(reader).store.pinned() == (old(reader).store.ordered@,size,old(reader).store.base),
            old(reader).store.ordered.len() == size,
            success.lanes.len() > 0, success.bits <= 4096, old(reader).env.ready(),
            fallback.is_some() ==> fallback.unwrap().lanes.len() > 0 && fallback.unwrap().bits <= 4096, old(reader).reads@.len() == 0,
        ensures r.is_ok() ==> {
            let o = r.unwrap();
            let rows = final(reader).reads@;
            &&& final(reader).steps@ == old(reader).steps@
            &&& final(reader).store.coherent() && final(reader).store.ordered@ == old(reader).store.ordered@
            &&& final(reader).store.pinned() == old(reader).store.pinned()
            &&& *final(body) == *old(body) && final(post).tokens.len() == 0
            &&& rows.len() == if fallback.is_some() { 3int } else { 1 }
            &&& rows[0].0 == if fallback.is_some() { equality_clause(false) } else { equality_clause(true) }
            &&& publishes(rows[0].1,base,key@,success)
            &&& rows[0].2 == o.post && o.post.len() > 0
            &&& rows[0].3@ == guard@
            &&& o.result == success.lanes
            &&& if fallback.is_some() {
                &&& rows[1].0 == complement_clause() && rows[2].0 == fallback_clause()
                &&& publishes(rows[1].1,base,key@,fallback.unwrap())
                &&& rows[1].1 == rows[2].1 && rows[1].4 == size
                &&& rows[2].2 == o.otherwise && rows[2].4 == 0
                &&& o.fallback == fallback.unwrap().lanes
            } else { rows[0].4 == size && o.fallback.len() == 0 && o.otherwise.len() == 0 }
        },
        base.contains(key@) || base.values.len() == 4096 ==> {
            &&& r matches Err(ContractError::Return(ReturnError::Duplicate))
            &&& *final(body) == *old(body) && *final(post) == *old(post)
            &&& final(reader).reads@ == old(reader).reads@
        },
    ))]
    fn contract<'a,H: Diagnostics>(mut self, body: &mut Cursor<'a>, post: &mut Cursor<'a>,
        base: Symbols<Value>, key: Vec<u8>, success: Value, fallback: Option<Value>,
        guard: &[(Atom,Atom)], size: usize, reader: &mut BodyRead<'_,H>) -> Result<Outputs,ContractError<'a>>
    {
        use ContractError::*;
        use ReturnError::*;
        #[cfg(verus_keep_ghost)]
        let admission: Ghost<(bool,nat)> = verus_exec_expr!(Ghost((base.contains(key@),base.values@.len())));
        #[cfg(verus_keep_ghost)]
        let initial: Ghost<Bindings> = verus_exec_expr!(Ghost((base,key@,success,fallback)));
        let mut names = base;
        let mut pending = Some((key,success));
        let pair = fallback.is_some();
        let mut spare = fallback;
        let mut done = 0u64;
        let mut equations = Vec::new();
        let mut otherwise = Vec::new();
        let mut observed = size;
        let mut phase: Option<Phase> = None;
        let mut receipt = [0usize;2];
        let mut output = (0,0);
        #[cfg(verus_keep_ghost)]
        proof! {
            reveal(equality_clause);
            reveal(complement_clause);
            reveal(fallback_clause);
        }
        while output.0 == 0 {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                verus_proof_expr!(self.valid() && self.at >= self.code[1]),
                verus_proof_expr!(reader.store.coherent() && reader.store.pinned() == (old(reader).store.ordered@,size,old(reader).store.base)),
                verus_proof_expr!(size == old(reader).store.ordered.len() && observed == reader.store.ordered.len()),
                verus_proof_expr!(*body == *old(body) && well_marked(*body) && well_marked(*post)),
                verus_proof_expr!(reader.steps@ == old(reader).steps@ && done <= 3),
                verus_proof_expr!(output.0 != 0 ==> pending.is_none()
                    && done == (if pair { 3int } else { 1 })
                    && output == (if pair { (2u64,1u64) } else { (1u64,0u64) })
                    && post.tokens.len() == 0 && size == observed),
                verus_proof_expr!(names.readable() && reader.env.ready() && marked_types(*post)),
                verus_proof_expr!(initial@.0.readable() && (initial@.3.is_some() ==>
                    initial@.3.unwrap().lanes.len() > 0 && initial@.3.unwrap().bits <= 4096)),
                verus_proof_expr!(admission@ == (initial@.0.contains(initial@.1),initial@.0.values@.len())),
                verus_proof_expr!(initial@.2.lanes.len() > 0 && initial@.2.bits <= 4096),
                verus_proof_expr!(old(reader).reads@.len() == 0),
                verus_proof_expr!(match &pending {
                    Some((k,v)) => {
                        &&& names.snapshot() == initial@.0.snapshot() && k@ == initial@.1 && v == &initial@.2
                        &&& phase.is_none() && done == 0 && observed == size && *post == *old(post)
                        &&& reader.reads@.len() == 0 && &spare == &initial@.3 && pair == spare.is_some()
                        &&& equations.len() == 0 && otherwise.len() == 0
                    },
                    None => {
                        &&& !initial@.0.contains(initial@.1) && initial@.0.values.len() < 4096
                        &&& self.contract_prefix(reader.reads@,initial@,pair,done,&names,&spare,
                            guard@,&equations,&otherwise,observed)
                    },
                }),
                verus_proof_expr!(match phase {
                    None => true,
                    Some(Phase::Finish) => receipt == [body.position,post.position]
                        && self.at < self.code[0] && self.code[self.at as int] == 44,
                    Some(Phase::Clause(q)) => receipt == [body.position,post.position]
                        && self.at < self.code[0] && 40 <= self.code[self.at as int] < 44 && match q.mode {
                        1 => q.detached && !q.calls && !q.views,
                        2 => !q.detached && q.calls && q.views,
                        3 => !q.detached && !q.calls && q.views,
                        4 => !q.detached && !q.calls && !q.views,
                        _ => false,
                    },
                    _ => false,
                }),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases(((output.0 == 0) as u8, pending.is_some() as u8, 4 - done, phase.is_none() as u8));
            let step = contract_effect(pending.is_none(),pair,done,phase);
            let action = step.action;
            #[cfg(verus_keep_ghost)]
            proof! {
                if action != 5 {
                    assert(pending.is_none());
                    assert(!admission@.0 && admission@.1 < 4096);
                }
            }
            match action {
                0 => return Err(Return(Suffix)),
                4 => {
                    let [commit,_,_,result,fallback] =
                        contract_commit(action,done,post.tokens.len(),size,observed,0,pair);
                    if commit != 3 {
                        return Err(Return(Suffix));
                    }
                    self.accept(receipt,*body,*post);
                    phase = None;
                    output = (result,fallback);
                    continue;
                }
                5 => {
                    let (key,value) = pending.take().unwrap();
                    if names.bind(key,value).is_none() {
                        #[cfg(verus_keep_ghost)]
                        proof! {
                            assert(*body == *old(body) && *post == *old(post));
                            assert(ext_equal(reader.reads@,old(reader).reads@));
                        }
                        return Err(Return(Duplicate));
                    }
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        let (start,k,primary,_) = initial@;
                        assert(ext_equal(names.keys@.drop_last(),start.keys@));
                        assert(names.keys@.last()@ == k);
                        assert(publishes(names,start,k,primary));
                        names.readable_result(start,primary);
                    }
                    continue;
                }
                6 => {
                    #[cfg(verus_keep_ghost)]
                    let prior = *post;
                    phase = Some(self.request(body,post)?);
                    receipt = [body.position,post.position];
                    #[cfg(verus_keep_ghost)]
                    proof! { type_suffix(prior,prior,*post); }
                    continue;
                }
                _ => {}
            }
            let Some(Phase::Clause(read)) = phase.take() else { unreachable!(); };
            if step.exchange {
                let other = spare.take().unwrap();
                spare = Some(names.switch_result(other));
                #[cfg(verus_keep_ghost)]
                proof! {
                    let (start,k,primary,_) = initial@;
                    assert(ext_equal(start.values@.push(primary).drop_last(),start.values@));
                    assert(publishes(names,start,k,other));
                    names.readable_result(start,other);
                }
            }
            #[cfg(verus_keep_ghost)]
            let before = *post;
            let scope: &[(Atom,Atom)] = if step.guard { guard } else { &[] };
            // A postcondition cannot establish use of the signature width.
            let (rows,nodes) = match read_conditions(&mut reader.store,post,&names,
                reader.env,read,scope,&mut false) {
                Ok(v) => v,
                Err(e) => return Err(Host(e)),
            };
            #[cfg(verus_keep_ghost)]
            { reader.reads = verus_exec_expr!(Ghost(reader.reads@.push(
                (read,rows.names@,rows.equations(),rows.bounds(),nodes)))); }
            let ClauseRows { equal: values, ordered: enabled, .. } = rows;
            #[cfg(verus_keep_ghost)]
            proof! {
                suffix_step(before,before,*post);
                type_suffix(before,before,*post);
                assert(reader.reads@[done as int].1 == names);
            }
            let matched = step.compare && success_guard(guard,&enabled);
            let [commit,next,observe,_,_] =
                contract_commit(action,done,values.len(),1,matched as usize,nodes,pair);
            match commit {
                0 => {}
                1 => {
                    #[cfg(verus_keep_ghost)]
                    proof! { assert(ext_equal(enabled@,guard@)); }
                    equations = values;
                }
                2 => otherwise = values,
                4 => return Err(Return(Guard)),
                5 => return Err(Return(Otherwise)),
                _ => unreachable!(),
            }
            if observe == 1 { observed = nodes; }
            self.accept(receipt,*body,*post);
            done = next;
        }
        #[cfg(verus_keep_ghost)]
        proof! { assert(ext_equal(reader.store.ordered@,old(reader).store.ordered@)); }
        let mut live = names.values.pop();
        let result = take_result(output.0,&mut live,&mut spare).unwrap().lanes;
        let failed = match take_result(output.1,&mut live,&mut spare) {
            Some(value) => value.lanes,
            None => Vec::new(),
        };
        Ok(Outputs { result, fallback: failed, post: equations, otherwise })
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.calls == (row[0] == 1), r.mode == row[1], r.detached == (row[3] == 1), r.views == (row[4] == 1),
))]
fn read_plan(row: [u64;6]) -> ReadPlan {
    ReadPlan { calls: row[0] == 1, mode: row[1], detached: row[3] == 1, views: row[4] == 1 }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires 40 <= action <= 46,
    ensures r == operation(post,action),
))]
fn branch(post: bool, action: u64) -> Phase {
    let row = generated_procedure::omega_branch([post as u64, action]).1;
    match row[2] {
        2 => Phase::Block(row[5],read_plan(row)),
        4 => Phase::Countdown,
        5 => Phase::BadCountdown,
        6 => Phase::Bind,
        7 => Phase::Clause(read_plan(row)),
        _ => Phase::Finish,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.0 == Atom::Const(match position { Some(i) => i, None => 1u64 }),
        r.1 == Atom::Const(0),
        ext_equal(r.2, if position.is_some() { [0usize,1,2,3] } else { [1usize,0,2,3] }),
))]
fn selection_wires(position: Option<u64>) -> (Atom, Atom, [usize;4]) {
    let input = match position { Some(i) => [1u64,i], None => [0u64,0] };
    let (_, [pivot,default,x,y,t,f]) = generated_wiring::omega_select_word(input);
    (Atom::Const(pivot), Atom::Const(default), [x as usize,y as usize,t as usize,f as usize])
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires 1 <= ty.bits <= 4096,
    ensures r == (if ty.reg || ty.bits > 64 {
            (Atom::Const(1), Atom::Const(0), if hit { 2u64 } else { 3u64 }, 64u16)
        } else { (yes, no, if hit { 2u64 } else { 1u64 }, ty.bits) }),
))]
fn select_seed(ty: Type, yes: Atom, no: Atom, hit: bool) -> (Atom, Atom, u64, u16) {
    let (_, [on, off, action, width]) = generated_wiring::omega_seed([
        ty.reg as u64, ty.bits as u64, hit as u64,
    ]);
    let (one,zero,_) = selection_wires(None);
    let source = [yes, no, one, zero];
    (source[on as usize], source[off as usize], action, width as u16)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires mode <= 4, ty.bits <= 4096,
    ensures r <= 2,
        (r == 1) == (body == used && (mode == 2 || mode == 3) && !ty.reg && ty.bits <= 64),
        (r == 2) == (body == used && (mode == 2 || mode == 3) && ty.reg && ty.bits <= 64),
))]
pub fn project(mode: u64, ty: Type, body: usize, used: usize) -> u64 {
    generated_ssa::omega_project([mode, ty.reg as u64, ty.bits as u64, body as u64, used as u64]).1[0]
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires 1 <= plan <= 2,
    ensures r.0 == (if plan == 2 && shared.is_none() { direct }
        else if plan == 2 || direct.is_none() { shared }
        else { None }),
        r.1 == (if shared.is_some() && direct.is_some() {
            Some((shared.unwrap(), direct.unwrap()))
        } else { None }),
))]
fn reuse(
    plan: u64, shared: Option<Atom>, direct: Option<Atom>,
) -> (Option<Atom>, Option<(Atom, Atom)>) {
    let (_, [source, both]) = generated_ssa::omega_reuse([
        plan, shared.is_some() as u64, direct.is_some() as u64,
    ]);
    let pair = if both == 1 { Some((shared.unwrap(), direct.unwrap())) } else { None };
    ([None, shared, direct][source as usize], pair)
}

// Only two complete selection hits can supply a pair. The zero sentinel
// leaves every slot (including temporary 0) available to the SSA.
pub struct Projections {
    slots: Vec<u16>,
}

#[cfg(verus_keep_ghost)]
verus! {
    impl Projections {
        pub closed spec fn snapshot(&self) -> Self { *self }

        pub closed spec fn other(&self, a: Atom) -> Option<Atom> {
            match a {
                Atom::Temp(i) if i < self.slots.len() && self.slots@[i as int] > 0 =>
                    Some(Atom::Temp((self.slots@[i as int]-1) as usize)),
                _ => None,
            }
        }

        pub open spec fn sound(&self, read: spec_fn(Atom) -> u64) -> bool {
            forall|a:Atom| #[trigger] self.other(a).is_some() ==>
                read(self.other(a).unwrap()) == read(a)
        }
        pub closed spec fn populated(&self) -> bool { self.slots.len() > 0 }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures forall|a:Atom| r.other(a).is_none(),
))]
pub fn projections() -> Projections {
    Projections { slots: Vec::new() }
}

impl Projections {

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r == !self.populated(), r ==> forall|a:Atom| self.other(a).is_none(),
    ))]
    pub fn is_empty(&self) -> bool { self.slots.is_empty() }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r == self.other(a),
    ))]
    pub fn get(&self, a: Atom) -> Option<Atom> {
        if let Some(i) = definition_index(a, true, self.slots.len()) {
            if self.slots[i] != 0 {
                return Some(Atom::Temp((self.slots[i]-1) as usize));
            }
        }
        None
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires i < 4096, j < 4096,
        ensures final(self).other(Atom::Temp(i)) == Some(Atom::Temp(j)),
            final(self).other(Atom::Temp(j)) == Some(Atom::Temp(i)),
            forall|a:Atom| a != Atom::Temp(i) && a != Atom::Temp(j) ==>
                #[trigger] final(self).other(a) == old(self).other(a),
            forall|read:spec_fn(Atom) -> u64| old(self).sound(read)
                && read(Atom::Temp(i)) == read(Atom::Temp(j)) ==> #[trigger] final(self).sound(read),
    ))]
    pub fn remember(&mut self, i: usize, j: usize) {
        let end = if i < j { j } else { i };
        while self.slots.len() <= end {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                end < 4096, i <= end, j <= end,
                verus_proof_expr!(old(self).slots.len() <= self.slots.len()),
                verus_proof_expr!(forall|k:int| 0 <= k < self.slots.len() ==>
                    self.slots@[k] == (if k < old(self).slots.len() { old(self).slots@[k] } else { 0u16 })),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases((end + 1 - self.slots.len(),));
            self.slots.push(0);
        }
        self.slots[i] = (j+1) as u16;
        self.slots[j] = (i+1) as u16;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|a:Atom| a != Atom::Temp(i) && a != Atom::Temp(j) implies
                #[trigger] self.other(a) == old(self).other(a) by {
                if let Atom::Temp(k) = a {
                    if k < self.slots.len() { let value = self.slots@[k as int]; }
                }
            }
        }
    }
}

type ViewPos = [u64; 4];

enum ViewStep {
    Advance(ViewPos),
    Exhausted,
    Found,
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn view_rank(p: ViewPos) -> int {
        8*p[0] + 4*p[1] + 2*p[2] + p[3]
    }

    pub open spec fn within_view(p: ViewPos, last: ViewPos) -> bool {
        p[0] <= last[0] <= 1 && p[1] <= last[1] <= 1 &&
        p[2] <= last[2] <= 1 && p[3] <= last[3] <= 1
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires within_view(p,last),
    ensures match r {
        ViewStep::Found => hit,
        ViewStep::Exhausted => !hit && p == last,
        ViewStep::Advance(next) => !hit && within_view(next,last) && view_rank(next) > view_rank(p)
            && forall|q:ViewPos| #[trigger] within_view(q,last) && view_rank(q) > view_rank(p) ==>
                view_rank(q) >= view_rank(next),
    },
))]
fn next_view(p: ViewPos, last: ViewPos, hit: bool) -> ViewStep {
    let [action,a,b,c,d] = generated_terminal::omega_next_view([
        p[0],p[1],p[2],p[3],last[0],last[1],last[2],last[3],hit as u64,
    ]).1;
    match action {
        2 => ViewStep::Found,
        1 => {
            #[cfg(verus_keep_ghost)]
            proof! { assert(ext_equal(p,last)); }
            ViewStep::Exhausted
        }
        _ => ViewStep::Advance([a,b,c,d]),
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    // This is the body index, which can include nonzero limbs. Only
    // selections are queried here. Words has its own arithmetic index.
    pub open spec fn selection_rows(rows: Seq<(NodeKey,usize)>, read: spec_fn(Atom) -> u64) -> bool {
        forall|j:int| 0 <= j < rows.len() && rows[j].0[0] == 6 ==>
            read(Atom::Temp(#[trigger] rows[j].1)) == selected_word(decode(rows[j].0),read)
    }

    pub open spec fn body_slots(idx: &NodeIndex) -> bool {
        idx.valid() && forall|j:int| 0 <= j < idx.entries().len() ==> idx.entries()[j].1 == j
    }

    pub proof fn selections_from_body(idx: &NodeIndex, body: Seq<Node>, read: spec_fn(Atom) -> u64)
        requires body_slots(idx), idx.entries().len() == body.len(),
            forall|i:int| 0 <= i < body.len() ==> body[i].has_key(idx.entries()[i].0),
            reads_body(body,body.len() as int,read),
        ensures selection_rows(idx.entries(),read),
    {
        assert forall|j:int| 0 <= j < idx.entries().len() && idx.entries()[j].0[0] == 6 implies
            read(Atom::Temp(#[trigger] idx.entries()[j].1)) ==
                selected_word(decode(idx.entries()[j].0),read) by {
            let n = body[j];
            assert(n.has_key(idx.entries()[j].0));
            assert(n is Select) by { match n { Node::Select {..} => {}, _ => {} } }
            assert(read(Atom::Temp(j as usize)) == word_value(body[(j as usize) as int],read));
        }
    }

    pub open spec fn local_temp(t: Atom) -> bool {
        match t { Atom::Temp(i) => i < 4096, _ => false }
    }

    impl Projections {
        pub open spec fn limits(&self, a: [Atom;4]) -> ViewPos {
            [self.other(a[0]).is_some() as u64, self.other(a[1]).is_some() as u64,
             self.other(a[2]).is_some() as u64, self.other(a[3]).is_some() as u64]
        }

        pub open spec fn operand(&self, a: Atom, pos: u64) -> Atom {
            if pos == 0 { a } else { self.other(a).unwrap() }
        }

        pub open spec fn candidate(&self, a: [Atom;4], p: ViewPos) -> Node {
            Node::Select {
                left: self.operand(a[0],p[0]), right: self.operand(a[1],p[1]),
                yes: self.operand(a[2],p[2]), no: self.operand(a[3],p[3]),
            }
        }

        pub open spec fn hit(&self, idx: &NodeIndex, a: [Atom;4], p: ViewPos, i: int) -> bool {
            0 <= i < idx.entries().len() && self.candidate(a,p).has_key(idx.entries()[i].0)
        }

        pub open spec fn skipped(&self, idx: &NodeIndex, a: [Atom;4], end: int) -> bool {
            forall|p:ViewPos,i:int| within_view(p,self.limits(a)) && view_rank(p) < end ==>
                !#[trigger] self.hit(idx,a,p,i)
        }

        // An exact key takes precedence. An equivalent operand may be used
        // only when every earlier combination is absent from this index.
        pub open spec fn available(&self, idx: &NodeIndex, n: Node) -> bool {
            match n {
                Node::Select { left, right, yes, no } => !self.skipped(idx,[left,right,yes,no],16),
                _ => false,
            }
        }

        pub open spec fn first(&self, idx: &NodeIndex, n: Node, t: Atom) -> bool {
            match n {
                Node::Select { left, right, yes, no } => {
                    let a = [left,right,yes,no];
                    exists|p:ViewPos,i:int| within_view(p,self.limits(a))
                        && #[trigger] self.hit(idx,a,p,i) && t == Atom::Temp(idx.entries()[i].1)
                        && self.skipped(idx,a,view_rank(p))
                },
                _ => false,
            }
        }

        proof fn skip(&self, idx: &NodeIndex, a: [Atom;4], p: ViewPos, k: NodeKey, end: int)
            requires
                within_view(p,self.limits(a)), self.skipped(idx,a,view_rank(p)),
                self.candidate(a,p).has_key(k),
                forall|i:int| 0 <= i < idx.entries().len() ==> idx.entries()[i].0 != k,
                forall|q:ViewPos| #[trigger] within_view(q,self.limits(a)) &&
                    view_rank(q) > view_rank(p) ==> view_rank(q) >= end,
            ensures self.skipped(idx,a,end),
        {
            assert forall|q:ViewPos,i:int| within_view(q,self.limits(a)) && view_rank(q) < end
                implies !#[trigger] self.hit(idx,a,q,i) by {
                if view_rank(q) == view_rank(p) && self.hit(idx,a,q,i) {
                    assert(ext_equal(q,p));
                    let n = self.candidate(a,p);
                    node_key_iff(n,n,k,idx.entries()[i].0);
                }
            }
        }
    }
}

impl Projections {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires pos <= self.other(a).is_some() as u64,
        ensures r == self.operand(a,pos),
    ))]
    fn at(&self, a: Atom, pos: u64) -> Atom {
        if pos == 0 { a } else { self.get(a).unwrap() }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires idx.valid(),
        ensures match r {
            None => self.skipped(idx,a,16),
            Some(t) => exists|p:ViewPos,i:int| within_view(p,self.limits(a))
                && #[trigger] self.hit(idx,a,p,i) && t == Atom::Temp(idx.entries()[i].1)
                && self.skipped(idx,a,view_rank(p)),
        },
        body_slots(idx) && r.is_some() ==> local_temp(r.unwrap()) &&
            (match r.unwrap() { Atom::Temp(i) => i < idx.entries().len(), _ => false }),
        forall|read:spec_fn(Atom) -> u64| r.is_some() && self.sound(read)
            && #[trigger] selection_rows(idx.entries(),read) ==> read(r.unwrap()) ==
                (if read(a[0]) <= read(a[1]) { read(a[2]) } else { read(a[3]) }),
    ))]
    pub fn selection(&self, idx: &NodeIndex, a: [Atom;4]) -> Option<Atom> {
        let last = [self.get(a[0]).is_some() as u64, self.get(a[1]).is_some() as u64,
                    self.get(a[2]).is_some() as u64, self.get(a[3]).is_some() as u64];
        let mut p = [0u64;4];
        loop {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                verus_proof_expr!(idx.valid()),
                verus_proof_expr!(last == self.limits(a)),
                verus_proof_expr!(within_view(p,last)),
                verus_proof_expr!(self.skipped(idx,a,view_rank(p))),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases((verus_proof_expr!(15 - view_rank(p)),));
            let node = Node::Select {
                left: self.at(a[0],p[0]), right: self.at(a[1],p[1]),
                yes: self.at(a[2],p[2]), no: self.at(a[3],p[3]),
            };
            let key = node.lookup_key();
            let slot = idx.get(&key);
            let next = match next_view(p,last,slot.is_some()) {
                ViewStep::Found => {
                    let slot = slot.unwrap();
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        let i = choose|i:int| 0 <= i < idx.entries().len() && idx.entries()[i] == (key,slot);
                        assert(self.hit(idx,a,p,i));
                        if body_slots(idx) {
                            idx.capacity();
                            assert(slot == i);
                        }
                        assert forall|read:spec_fn(Atom) -> u64| self.sound(read)
                            && #[trigger] selection_rows(idx.entries(),read) implies read(Atom::Temp(slot)) ==
                            (if read(a[0]) <= read(a[1]) { read(a[2]) } else { read(a[3]) }) by {
                            assert(read(Atom::Temp(idx.entries()[i].1)) == selected_word(decode(key),read));
                        }
                    }
                    return Some(Atom::Temp(slot));
                }
                ViewStep::Exhausted => {
                    #[cfg(verus_keep_ghost)]
                    proof! { self.skip(idx,a,p,key,16); }
                    return None;
                }
                ViewStep::Advance(next) => next,
            };
            #[cfg(verus_keep_ghost)]
            proof! { self.skip(idx,a,p,key,view_rank(next)); }
            p = next;
        }
    }
}


impl Projections {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires body_slots(idx),
        ensures self.available(idx,node) ==> r.is_some(),
            r.is_some() ==> self.first(idx,node,r.unwrap()),
            r.is_some() ==> node is Select && local_temp(r.unwrap())
                && (match r.unwrap() { Atom::Temp(i) => i < idx.entries().len(), _ => false }),
            forall|read:spec_fn(Atom) -> u64| r.is_some() && self.sound(read)
                && #[trigger] selection_rows(idx.entries(),read) ==>
                    read(r.unwrap()) == selected_word(node,read),
    ))]
    pub(crate) fn probe(&self, idx: &NodeIndex, node: Node) -> Option<Atom> {
        let Node::Select { left, right, yes, no } = node else { return None };
        self.selection(idx,[left,right,yes,no])
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn ssa_indexed(idx: &NodeIndex, nodes: Seq<Node>) -> bool {
        body_slots(idx) && idx.entries().len() == nodes.len() &&
            forall|i:int| 0 <= i < nodes.len() ==> nodes[i].has_key(idx.entries()[i].0)
    }

    pub open spec fn width_key(a: Atom, width: Option<u16>) -> Option<(Atom,Atom)> {
        match width {
            Some(bits) if bits < 64 => Some((a,Atom::Const(word_cap(bits)))),
            _ => None,
        }
    }
}

impl NodeIndex {
    // Probing an equivalent selection borrows its existing value. Ordinary
    // materialization (even a direct hit) keeps the requested lane check.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires ssa_indexed(self,nodes@), body <= nodes.len(),
            base + nodes.len() <= 4096, old(cache).aligned(nodes@.take(body as int)),
            match width { Some(bits) => bits <= 4096, None => true },
        ensures *old(cache) is Off ==> *final(cache) is Off,
            final(cache).aligned(nodes@.take(body as int)),
            r.1.is_some() ==> r.1.unwrap().ready(self,node) && base + nodes.len() < 4096,
            retry && views.available(self,node) ==> r.0.is_some() && r.0.unwrap().1.is_none()
                && views.first(self,node,r.0.unwrap().0) && r.1.is_none(),
            (forall|i:int| 0 <= i < nodes.len() && !retry
                && (nodes@[i] == node || nodes@[i] == node.exchanged())
                ==> r == (Some((Atom::Temp(i as usize),width_key(Atom::Temp(i as usize),width))),None)),
            match r.0 {
                None => r.1.is_none() && base + nodes.len() == 4096 &&
                    forall|i:int| 0 <= i < nodes.len() ==>
                        nodes@[i] != node && nodes@[i] != node.exchanged(),
                Some((a,key)) => if r.1.is_some() {
                    a == Atom::Temp(nodes.len()) && key == width_key(a,width)
                } else {
                    (key == None && nodes.len() == body &&
                        alternate(Intern::Source(a),node,nodes@)) ||
                    match a {
                        Atom::Temp(i) => i < nodes.len() && (
                            (key == width_key(a,width) && (nodes@[i as int] == node
                                || nodes@[i as int] == node.exchanged()
                                || alternate(Intern::Reuse(i),node,nodes@))) ||
                            (retry && node is Select && key == None &&
                                forall|read: spec_fn(Atom) -> u64| views.sound(read)
                                    && #[trigger] reads_body(nodes@,nodes.len() as int,read)
                                    ==> read(a) == word_value(node,read))
                        ),
                        _ => false,
                    }
                },
            },
    ))]
    fn prepare_ssa(&self, nodes: &[Node], node: Node, base: usize,
        body: usize, cache: &mut WordCache, views: &Projections, retry: bool, width: Option<u16>)
        -> (Option<(Atom,Option<Edge>)>, Option<NodeInsertion>)
    {
        let choice = matches!(node, Node::Select { .. });
        let route = generated_ssa::omega_bind_route([retry as u64,choice as u64,0,0]).1[0];
        if route == 1 {
            let view = views.probe(self,node);
            let next = generated_ssa::omega_bind_route([
                retry as u64,choice as u64,1,view.is_some() as u64,
            ]).1[0];
            if next == 2 {
                let t = view.unwrap();
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert forall|read: spec_fn(Atom) -> u64| views.sound(read)
                        && #[trigger] reads_body(nodes@,nodes.len() as int,read)
                        implies read(t) == word_value(node,read) by {
                        selections_from_body(self,nodes@,read);
                        assert(read(t) == selected_word(node,read));
                    }
                }
                return (Intern::Source(t).binding(width), None);
            }
        }
        let (action, insertion) = self.prepare_record(nodes,node,base,body,cache);
        (action.binding(width), insertion)
    }

    #[cfg(test)]
    pub(crate) fn bind_ssa(&mut self, nodes: &mut Vec<Node>, node: Node, base: usize,
        body: usize, cache: &mut WordCache, views: &Projections, retry: bool, width: Option<u16>)
        -> Option<(Atom,Option<Edge>)>
    {
        let (binding, insertion) = self.prepare_ssa(nodes,node,base,body,cache,views,retry,width);
        if let Some(insertion) = insertion {
            self.commit_record(nodes,node,insertion);
        }
        binding
    }
}

pub(crate) enum Local {
    Width(Option<(Atom,Atom)>),
    Word(Atom,WordLimit),
    Call(CallBound),
}

#[cfg(verus_keep_ghost)]
verus! {
    spec fn intended(req: Local) -> Option<Check> {
        match req {
            Local::Width(Some(k)) => Some((k,Origin::Width)),
            Local::Width(None) => None,
            Local::Word(a,WordLimit::Bits(b)) => if b < 64 {
                Some(((a,Atom::Const(word_cap(b))),Origin::Width))
            } else { None },
            Local::Word(a,WordLimit::Index(n)) => Some(((a,Atom::Const(n)),Origin::Index)),
            Local::Word(a,WordLimit::Exact(Op::Add)) => Some(((a,Atom::Const(0)),Origin::Overflow)),
            Local::Word(a,WordLimit::Exact(Op::Sub)) => Some(((a,Atom::Const(0)),Origin::Underflow)),
            Local::Call((k,Some(reason))) => Some((k,reason)),
            Local::Call((k,None)) => Some((k,Origin::Call)),
        }
    }

    pub(crate) closed spec fn local_recorded(a: &Checks, b: &Checks, req: Local, ok: bool) -> bool {
        match intended(req) {
            None => ok && *b == *a,
            Some(row) => a.registered(b,row,ok),
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(table).valid(), match req { Local::Word(_,WordLimit::Bits(b)) => b <= 4096, _ => true },
    ensures final(table).valid(), local_recorded(old(table),final(table),req,r),
))]
pub(crate) fn apply_local(table: &mut Checks, req: Local) -> bool {
    let (key, form, code) = match req {
        Local::Width(k) => (k, 0u64, k.is_some() as u64),
        Local::Word(a,limit) => match obligation(a,limit) {
            Some((k,n)) => (Some(k),1,n),
            None => (None,1,0),
        },
        Local::Call((k,r)) => {
            let n = match r {
                None => 0,
                Some(Origin::Width) => 1,
                Some(Origin::Index) => 2,
                Some(Origin::Overflow) => 3,
                Some(Origin::Underflow) => 4,
                Some(Origin::Call) => 5,
            };
            (Some(k),2,n)
        }
    };
    let reason = match generated_validation::omega_local_origin([form,code]).1[0] {
        0 => return true,
        1 => Origin::Width,
        2 => Origin::Index,
        3 => Origin::Overflow,
        4 => Origin::Underflow,
        5 => Origin::Call,
        _ => unreachable!(),
    };
    register(table,key.unwrap(),reason)
}

#[derive(PartialEq,Debug)]
pub(crate) enum Full { Nodes, Bounds }
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == if !bound { 0int } else if !checked { 1 } else if !accepted { 2 }
        else if fresh { 3 } else { 4 },
))]
pub(crate) fn publication(bound: bool, fresh: bool, checked: bool, accepted: bool) -> u64 {
    generated_control::omega_publish_node([bound as u64,fresh as u64,checked as u64,accepted as u64]).1[0]
}


impl NodeIndex {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(table).valid(), ssa_indexed(old(self),old(nodes)@), body <= old(nodes).len(),
            base + old(nodes).len() <= 4096, old(cache).aligned(old(nodes)@.take(body as int)),
            match width { Some(bits) => bits <= 4096, None => true },
        ensures final(table).valid(), ssa_indexed(final(self),final(nodes)@), base + final(nodes).len() <= 4096,
            *old(cache) is Off ==> *final(cache) is Off,
            final(nodes)@ == old(nodes)@ || final(nodes)@ == old(nodes)@.push(node),
            retry && views.available(old(self),node) ==> r.is_ok()
                && views.first(old(self),node,r.unwrap()) && final(nodes)@ == old(nodes)@
                && *final(table) == *old(table),
            final(cache).aligned(final(nodes)@.take(body as int)),
            final(nodes)@.take(body as int) == old(nodes)@.take(body as int),
            match r {
                Err(Full::Nodes) => *final(table) == *old(table) && *final(self) == *old(self)
                    && final(nodes)@ == old(nodes)@
                    && base + old(nodes).len() == 4096,
                Err(Full::Bounds) => *final(table) == *old(table) && *final(self) == *old(self)
                    && final(nodes)@ == old(nodes)@ && old(table).reasons.len() >= 4096,
                Ok(a) => {
                    &&& final(nodes)@ == old(nodes)@ ||
                        (final(nodes)@ == old(nodes)@.push(node) && a == Atom::Temp(old(nodes).len()))
                    &&& local_recorded(old(table),final(table),Local::Width(width_key(a,width)),true)
                        || (final(nodes)@ == old(nodes)@ && *final(table) == *old(table)
                            && (retry || body == old(nodes).len()))
                    &&& forall|i:int| 0 <= i < old(nodes).len() && !retry &&
                        (old(nodes)@[i] == node || old(nodes)@[i] == node.exchanged()) ==>
                        a == Atom::Temp(i as usize) &&
                        local_recorded(old(table),final(table),Local::Width(width_key(a,width)),true)
                },
            },
    ))]
    pub(crate) fn bind_checked(&mut self, nodes: &mut Vec<Node>, node: Node,
        base: usize, body: usize, cache: &mut WordCache, views: &Projections, retry: bool,
        width: Option<u16>, table: &mut Checks) -> Result<Atom,Full>
    {
        let (binding, insertion) = self.prepare_ssa(nodes,node,base,body,cache,views,retry,width);
        let fresh = insertion.is_some();
        let action = publication(binding.is_some(),fresh,false,false);
        if action == 0 { return Err(Full::Nodes); }
        let (a,k) = binding.unwrap();
        // Check the width before exposing a new temporary to later lookups.
        let accepted = apply_local(table,Local::Width(k));
        let action = publication(true,fresh,true,accepted);
        if action == 2 { return Err(Full::Bounds); }
        if action == 3 {
            let insertion = insertion.unwrap();
            self.commit_record(nodes,node,insertion);
            #[cfg(verus_keep_ghost)]
            proof! {
                let pos = old(nodes).len() as int;
                assert forall|i:int| 0 <= i < nodes.len() implies
                    #[trigger] self.entries()[i].1 == i
                        && nodes@[i].has_key(self.entries()[i].0) by {
                    if i < pos {
                        assert(self.entries()[i] == old(self).entries()[i]);
                        assert(nodes@[i] == old(nodes)@[i]);
                    }
                }
                assert(ext_equal(nodes@.take(body as int),old(nodes)@.take(body as int)));
                assert(ssa_indexed(self,nodes@));
            }
        }
        Ok(a)
    }
}

// Shortest prefix after retaining a check. Both sides may be temporary.
#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn retained(a: Atom, body: usize) -> bool {
        match a { Atom::Temp(i) => i < body, _ => true }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r <= 4097, r == depth_needed(a),
        forall|limit:usize| limit <= 4096 ==> (r <= limit) == #[trigger] retained(a,limit),
))]
fn needed(a: Atom) -> usize {
    let (tag, i) = key(a);
    generated_decl::omega_needed([tag,i]).1[0] as usize
}

#[cfg_attr(not(verus_keep_ghost), derive(Default))]
pub(crate) struct Checks {
    pub(crate) reasons: Vec<Check>,
    pub(crate) order: Vec<u16>,
    pub prefix: usize,
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn depth_needed(a: Atom) -> int {
        match a { Atom::Temp(i) => if i < 4096 { i + 1 } else { 4097 }, _ => 0 }
    }

    pub open spec fn rank(a: Atom) -> int {
        match a {
            Atom::Param(i) => i as int,
            Atom::Const(n) => 18446744073709551616 + n,
            Atom::Temp(i) => 36893488147419103232 + i,
        }
    }

    pub open spec fn edge_before(a: Edge, b: Edge) -> bool {
        rank(a.0) < rank(b.0) || (rank(a.0) == rank(b.0) && rank(a.1) < rank(b.1))
    }

    pub open spec fn covered_checks(rows: Seq<Check>, n: usize) -> bool {
        forall|i:int| 0 <= i < rows.len() ==> retained(#[trigger] rows[i].0.0,n) && retained(rows[i].0.1,n)
    }

    impl Checks {
        pub closed spec fn rows(&self) -> Seq<Check> {
            Seq::new(self.order.len() as nat, |i:int| self.reasons@[self.order@[i] as int])
        }

        pub closed spec fn valid(&self) -> bool {
            &&& self.reasons.len() <= 4096
            &&& self.order.len() == self.reasons.len()
            &&& forall|i:int| 0 <= i < self.order.len() ==>
                #[trigger] self.order@[i] < self.reasons.len()
            &&& forall|i:int,j:int| 0 <= i < j < self.reasons.len() ==>
                edge_before(#[trigger] self.rows()[i].0, #[trigger] self.rows()[j].0)
            &&& forall|n:usize| n <= 4096 ==>
                (self.prefix <= n) == #[trigger] covered_checks(self.rows(),n)
        }

        closed spec fn contains(&self, k: Edge) -> bool {
            exists|i:int| 0 <= i < self.reasons.len() && #[trigger] self.rows()[i].0 == k
        }

        closed spec fn gap(&self, k: Edge, p: int) -> bool {
            &&& 0 <= p <= self.reasons.len()
            &&& forall|i:int| 0 <= i < p ==> edge_before(#[trigger] self.rows()[i].0,k)
            &&& forall|i:int| p <= i < self.reasons.len() ==> edge_before(k,#[trigger] self.rows()[i].0)
        }

        pub(crate) closed spec fn registered(&self, next: &Self, row: Check, ok: bool) -> bool {
            &&& next.valid()
            &&& ok == (self.reasons.len() < 4096 || self.contains(row.0))
            &&& if !ok || self.contains(row.0) { *next == *self }
                else { exists|p:int| self.gap(row.0,p) &&
                    next.rows() == #[trigger] self.rows().insert(p,row) }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.valid(), r.reasons.len() == 0, r.prefix == 0,
))]
pub(crate) fn empty_checks() -> Checks {
    Checks { reasons: Vec::new(), order: Vec::new(), prefix: 0 }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r <= 2, (r == 0) == (a == b), (r == 1) == edge_before(a,b), (r == 2) == edge_before(b,a),
))]
pub(crate) fn edge_order(a: Edge, b: Edge) -> u64 {
    generated_terminal::omega_edge_order(operand_record([0;8], [a.0,a.1,b.0,b.1])).1[0]
}

impl Checks {
    // Only 16-bit indices move during insertion. The parser freezes the rows once.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.valid(),
        ensures r@ == self.rows(),
    ))]
    pub(crate) fn ordered(&self) -> Vec<Check> {
        let mut out = Vec::with_capacity(self.order.len());
        loop {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                self.valid(), out.len() <= self.order.len(),
                verus_proof_expr!(forall|i:int| 0 <= i < out.len() ==> #[trigger] out@[i] == self.reasons@[self.order@[i] as int]),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::ensures([
                out.len() == self.order.len(),
                verus_proof_expr!(forall|i:int| 0 <= i < out.len() ==> #[trigger] out@[i] == self.reasons@[self.order@[i] as int]),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases((self.order.len()-out.len(),));
            let Some((i, _)) = operand_step(self.order.len(), out.len(), Walk::Checks) else { break };
            let slot = self.order[i] as usize;
            out.push(self.reasons[slot]);
        }
        #[cfg(verus_keep_ghost)]
        proof! { assert(ext_equal(out@,self.rows())); }
        out
    }

    // Probe the tail first. Checks on successive SSA outputs usually append.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.valid(),
        ensures r.is_none() == self.contains(k), r.is_some() ==> self.gap(k,r.unwrap() as int),
    ))]
    fn vacancy(&self, k: Edge) -> Option<usize> {
        let compare = |i: usize| {
            #[cfg(verus_keep_ghost)]
            verus_builtin::requires([verus_proof_expr!(self.valid() && i < self.order.len())]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::ensures(|r: u64| [
                verus_proof_expr!(r <= 2 && r == relative_order(self.rows()[i as int].0 == k,
                    edge_before(k,self.rows()[i as int].0),edge_before(self.rows()[i as int].0,k)))
            ]);
            let index = self.order[i] as usize;
            edge_order(k,self.reasons[index].0)
        };
        #[cfg(verus_keep_ghost)]
        let side = verus_exec_expr!(Ghost(|i:usize| relative_order(self.rows()[i as int].0 == k,
            edge_before(k,self.rows()[i as int].0),edge_before(self.rows()[i as int].0,k))));
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|i:usize,j:usize| i < j < self.order.len() implies
                ((#[trigger] (side@)(j) == 2 ==> #[trigger] (side@)(i) == 2)
                && ((side@)(i) == 1 ==> (side@)(j) == 1)) by {
                assert(edge_before(self.rows()[i as int].0,self.rows()[j as int].0));
            }
        }
        let found = locate_sorted(self.order.len(),true,compare,#[cfg(verus_keep_ghost)] side);
        #[cfg(verus_keep_ghost)]
        proof! {
            match found {
                Ok(i) => { assert(self.rows()[i as int].0 == k); }
                Err(p) => {
                    assert forall|i:int| 0 <= i < p implies edge_before(#[trigger] self.rows()[i].0,k) by {
                        assert((side@)(i as usize) == 2);
                    }
                    assert forall|i:int| p <= i < self.order.len() implies edge_before(k,#[trigger] self.rows()[i].0) by {
                        assert((side@)(i as usize) == 1);
                    }
                    assert forall|i:int| 0 <= i < self.order.len() implies #[trigger] self.rows()[i].0 != k by {}
                },
            }
        }
        found.err()
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires old(self).valid(), old(self).reasons.len() < 4096, old(self).gap(row.0,p as int),
            prefix == vstd::math::max(old(self).prefix as int,
                vstd::math::max(depth_needed(row.0.0),depth_needed(row.0.1))),
        ensures final(self).valid(), final(self).rows() == old(self).rows().insert(p as int,row),
    ))]
    fn add(&mut self, p: usize, row: Check, prefix: usize) {
        self.order.insert(p,self.reasons.len() as u16);
        self.reasons.push(row);
        self.prefix = prefix;
        #[cfg(verus_keep_ghost)]
        proof! {
            let a = old(self).rows();
            let b = self.rows();
            assert forall|i:int| 0 <= i < self.order.len() implies
                #[trigger] self.order@[i] < self.reasons.len() by {
                if i != p { assert(old(self).order@[if i < p {i} else {i-1}] < a.len()); }
            }
            assert(ext_equal(b,a.insert(p as int,row)));
            assert forall|i:int,j:int| 0 <= i < j < b.len() implies
                edge_before(#[trigger] b[i].0, #[trigger] b[j].0) by {
                if i != p && j != p {
                    assert(edge_before(a[if i < p {i} else {i-1}].0,a[if j < p {j} else {j-1}].0));
                }
            }
            assert forall|n:usize| n <= 4096 implies
                (prefix <= n) == #[trigger] covered_checks(b,n) by {
                assert((prefix <= n) == (old(self).prefix <= n &&
                    retained(row.0.0,n) && retained(row.0.1,n)));
                if prefix <= n {
                    assert(covered_checks(a,n));
                    assert forall|i:int| 0 <= i < b.len() implies
                        retained(#[trigger] b[i].0.0,n) && retained(b[i].0.1,n) by {
                        if i != p { assert(retained(a[if i < p {i} else {i-1}].0.0,n)); }
                    }
                } else if covered_checks(b,n) {
                    assert(retained(b[p as int].0.0,n) && retained(b[p as int].0.1,n));
                    assert forall|i:int| 0 <= i < a.len() implies
                        retained(#[trigger] a[i].0.0,n) && retained(a[i].0.1,n) by {
                        assert(retained(b[if i < p {i} else {i+1}].0.0,n));
                    }
                    assert(covered_checks(a,n));
                    assert(old(self).prefix <= n);
                }
            }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.0 == if gap { if used < 4096 { 2int } else { 0 } }
                       else { if used <= 4096 { 1int } else { 0 } },
        r.1 == if r.0 == 2 {
            vstd::math::max(prior as int,vstd::math::max(depth_needed(pair.0),depth_needed(pair.1)))
        } else { prior as int },
))]
pub(crate) fn registration(used: usize, prior: usize, pair: (Atom,Atom), gap: bool) -> (u64,usize) {
    let (_, [action,prefix]) = generated_validation::omega_register([
        used as u64, prior as u64, needed(pair.0) as u64, needed(pair.1) as u64, gap as u64,
    ]);
    (action,prefix as usize)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(table).valid(),
    ensures final(table).valid(), old(table).registered(final(table),(key,reason),r),
))]
pub(crate) fn register(table: &mut Checks, key: Edge, reason: Origin) -> bool {
    let gap = table.vacancy(key);
    let (action, prefix) = registration(table.reasons.len(),table.prefix,key,gap.is_some());
    if action != 2 { return action == 1; }
    let p = gap.unwrap();
    table.add(p,(key,reason),prefix);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(table.rows() == old(table).rows().insert(p as int,(key,reason)));
    }
    true
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires body <= size <= 4096,
    ensures r == if !enabled || !sum || pair.0 == pair.1 || (size != body && checks > body) { None }
        else if retained(pair.0,body) { Some((1u64,pair.0,pair.1)) }
        else if retained(pair.1,body) { Some((2u64,pair.1,pair.0)) }
        else { None },
))]
fn sum_order(enabled: bool, sum: bool, body: usize, size: usize, checks: usize, pair: (Atom,Atom))
    -> Option<(u64,Atom,Atom)>
{
    let (_, [side,x,y]) = generated_decl::omega_regroup([
        enabled as u64, sum as u64, same_atom(pair.0,pair.1) as u64, body as u64, size as u64,
        checks as u64, needed(pair.0) as u64, needed(pair.1) as u64,
    ]);
    let slots = [pair.0,pair.1];
    if side == 0 { None } else { Some((side,slots[x as usize],slots[y as usize])) }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires body <= size <= 4096, side <= 2,
    ensures r.0 == if !matched || side == 0 { size } else { body },
        r.1 == if !matched || side == 0 { pair }
            else if side == 1 { (pair.0,pair.0) } else { (pair.1,pair.1) },
        r.2 == (r.0 < size),
))]
fn equation_commit(body: usize, size: usize, side: u64, matched: bool, pair: (Atom,Atom))
    -> (usize,(Atom,Atom),bool)
{
    let (_, [keep, x, y, rewind]) = generated_rewrite::omega_equation_commit([
        body as u64, size as u64, side, matched as u64,
    ]);
    let slots = [pair.0,pair.1];
    (keep as usize,(slots[x as usize],slots[y as usize]),rewind == 1)
}

impl WordCache {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r.0 == (if view == Some(pair.0) { pair.0 } else { pair.1 }),
            r.1 == (!(*self is Off) && pair.0 != r.0 && body == size),
            forall|read: spec_fn(Atom) -> u64|
                (view.is_some() ==> read(view.unwrap()) == read(pair.1)) ==>
                    #[trigger] read(r.0) == read(pair.1),
    ))]
    fn read_equation(&self, body: usize, size: usize, pair: (Atom,Atom), view: Option<Atom>)
        -> (Atom,bool)
    {
        let matched = match view { Some(a) => same_atom(pair.0,a), None => false };
        let [slot,read] = generated_ssa::omega_equation_read([
            body as u64, size as u64, !matches!(self, Self::Off) as u64,
            same_atom(pair.0,pair.1) as u64, matched as u64,
        ]).1;
        ([pair.0,pair.1][slot as usize],read == 1)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires body <= nodes.len() <= 4096, old(self).aligned(nodes@.take(body as int)),
        ensures final(self).aligned(nodes@.take(body as int)),
            (*final(self) is Off) == (*old(self) is Off),
            r == pair || r.0 == r.1,
            forall|read: spec_fn(Atom) -> u64| #[trigger] reads_body(nodes@,body as int,read) &&
                (view.is_some() ==> read(view.unwrap()) == read(pair.1)) ==>
                read(pair.0) == read(r.0) && read(pair.1) == read(r.1),
    ))]
    fn normalize(&mut self, nodes: &[Node], body: usize, pair: (Atom,Atom), view: Option<Atom>)
        -> (Atom,Atom)
    {
        let x = pair.0;
        let (y,read) = self.read_equation(body,nodes.len(),pair,view);
        if read {
            #[cfg(verus_keep_ghost)]
            proof! { assert(ext_equal(nodes@.take(body as int),nodes@)); }
            self.prepare(nodes);
            if let WordCache::Ready(w) = self {
                let result = word_equation(x,y,&w.roots);
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert forall|read: spec_fn(Atom) -> u64| #[trigger] reads_body(nodes@,body as int,read) &&
                        (view.is_some() ==> read(view.unwrap()) == read(pair.1)) implies
                        read(pair.0) == read(result.0) && read(pair.1) == read(result.1) by {
                        assert(w.reflects(read));
                        w.root_values(read);
                    }
                }
                return result;
            }
        }
        (x,y)
    }
}

impl NodeIndex {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).valid(), old(self).entries().len() == old(nodes).len(),
            body <= old(nodes).len() <= 4096, old(cache).aligned(old(nodes)@.take(body as int)),
        ensures final(self).valid(), final(self).entries().len() == final(nodes).len(),
            *old(cache) is Off ==> *final(cache) is Off,
            final(self).entries() == old(self).entries().take(final(nodes).len() as int),
            final(nodes)@ == old(nodes)@.take(final(nodes).len() as int),
            final(nodes)@.take(body as int) == old(nodes)@.take(body as int),
            final(cache).aligned(final(nodes)@.take(body as int)),
            r == pair || r.0 == r.1,
            r != pair ==> (
                (forall|read:spec_fn(Atom) -> u64| #[trigger] reads_body(old(nodes)@,body as int,read) &&
                    (views.other(pair.1).is_some() ==> read(views.other(pair.1).unwrap()) == read(pair.1)) ==>
                    read(pair.0) == read(r.0) && read(pair.1) == read(r.1))
                || (sum && !(*old(cache) is Off) && retained(r.0,body)
                    && (r.0 == pair.0 || r.0 == pair.1)
                    && forall|read:spec_fn(Atom) -> nat| #[trigger] sum_interpretation(old(nodes)@,read) ==>
                        read(pair.0) == read(pair.1))
            ),
            final(nodes).len() == old(nodes).len() || {
                &&& sum && !(*old(cache) is Off) && final(nodes).len() == body && checks <= body
                &&& r.0 == r.1 && retained(r.0,body)
                &&& r.0 == pair.0 || r.0 == pair.1
                &&& forall|read: spec_fn(Atom) -> nat| #[trigger] sum_interpretation(old(nodes)@,read) ==>
                    read(pair.0) == read(pair.1) && sum_bounded(old(nodes)@,0,body,r.0,read)
            },
    ))]
    pub(crate) fn equation(&mut self, nodes: &mut Vec<Node>, body: usize, cache: &mut WordCache,
        views: &Projections, checks: usize, pair: (Atom,Atom), sum: bool) -> (Atom,Atom)
    {
        let eq = cache.normalize(nodes,body,pair,views.get(pair.1));
        let request = sum_order(!matches!(cache, WordCache::Off),sum,body,nodes.len(),checks,eq);
        let (side, matched) = match request {
            None => (0, false),
            Some((side,checked,written)) => {
                let matched = same_sum(nodes,body,checked,written);
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert forall|read:spec_fn(Atom) -> nat| matched && #[trigger] sum_interpretation(nodes@,read)
                        implies read(pair.0) == read(pair.1) && sum_bounded(nodes@,0,body,checked,read) by {
                        assert(eq == pair);
                        assert(read(checked) == read(written));
                    }
                }
                (side,matched)
            }
        };
        let (keep, result, rewind) = equation_commit(body,nodes.len(),side,matched,eq);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(ext_equal(nodes@.take(nodes.len() as int),nodes@));
            assert(ext_equal(self.entries().take(nodes.len() as int),self.entries()));
        }
        if rewind {
            self.rewind(nodes,keep);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(ext_equal(nodes@,old(nodes)@.take(keep as int)));
            assert(ext_equal(nodes@.take(body as int),old(nodes)@.take(body as int)));
        }
        result
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn choice_input(idx: &NodeIndex, views: &Projections, read: spec_fn(Atom) -> u64) -> bool {
        views.sound(read) && selection_rows(idx.entries(),read)
            && read(Atom::Const(1)) == 1 && read(Atom::Const(0)) == 0
    }

    // The prepared request keeps both pairs in source order.
    spec fn selected_lanes(p: [Value;4], equal: bool, n: int, read: spec_fn(Atom) -> u64,
            lanes: Seq<Atom>) -> bool {
        let a = unsigned(p[0],read,n);
        let b = unsigned(p[1],read,n);
        let arm = if (if equal { a == b } else { a <= b }) { p[2] } else { p[3] };
        forall|i:int| 0 <= i < lanes.len() ==> read(#[trigger] lanes[i]) == read(word_at(arm,i))
    }

    impl Pair<'_> {
        // A trace starts at the true branch. It ends either after the last
        // word or at the first key that cannot be obtained by substitution.
        pub closed spec fn requested(&self, eq: bool, on: Atom, off: Atom, s: (int,bool,Atom)) -> Node {
            let (i,rev,prev) = s;
            let a = word_at(*self.left,i);
            let b = word_at(*self.right,i);
            if !rev && (eq || i != 0) {
                Node::Select { left:b, right:a, yes:prev, no:if eq { off } else { on } }
            } else { Node::Select { left:a, right:b, yes:prev, no:off } }
        }

        pub closed spec fn path_edge(&self, idx: &NodeIndex, v: &Projections, eq: bool,
            on: Atom, off: Atom, start: (int,bool,Atom), end: (int,bool,Atom)) -> bool {
            let (i,rev,_) = start;
            let wait = !rev && (eq || i != 0);
            &&& 0 <= i < self.count
            &&& end.0 == (if wait { i } else { i+1 }) && end.1 == wait
            &&& v.first(idx,self.requested(eq,on,off,start),end.2)
        }

        pub closed spec fn followed(&self, idx: &NodeIndex, v: &Projections, eq: bool,
            on: Atom, off: Atom, trail: Seq<(int,bool,Atom)>) -> bool {
            &&& trail.len() > 0 && trail[0] == (0int,false,on)
            &&& forall|k:int| 0 <= k < trail.len()-1 ==>
                self.path_edge(idx,v,eq,on,off,#[trigger] trail[k],trail[k+1])
        }

        pub closed spec fn direct_path(&self, idx: &NodeIndex, v: &Projections, eq: bool,
            on: Atom, off: Atom, end: Option<Atom>) -> bool {
            exists|p:Seq<(int,bool,Atom)>| #[trigger] self.followed(idx,v,eq,on,off,p)
                && if end.is_some() { p.last() == (self.count as int,false,end.unwrap()) }
                    else { 0 <= p.last().0 < self.count && !v.available(idx,self.requested(eq,on,off,p.last())) }
        }

        // Discarding a register projection requires a real missing lane.
        // Both lookups use the equivalences available at that lane.
        pub closed spec fn missing_lane(&self, idx: &NodeIndex, v: &Projections, eq: bool,
            out: &Pair, flag: Option<Atom>, i: int) -> bool {
            let a = word_at(*out.left,i);
            let b = word_at(*out.right,i);
            &&& 0 <= i < out.count
            &&& flag.is_none() || !v.available(idx,Node::Select {
                left:Atom::Const(1), right:flag.unwrap(), yes:a, no:b })
            &&& self.direct_path(idx,v,eq,a,b,None)
        }

        pub closed spec fn picked(&self, out: &Pair, read: spec_fn(Atom) -> u64,
            equal: bool, i: int) -> u64 {
            let a = unsigned(*self.left,read,self.count as int);
            let b = unsigned(*self.right,read,self.count as int);
            if (if equal { a == b } else { a <= b }) { read(word_at(*out.left,i)) }
            else { read(word_at(*out.right,i)) }
        }

        pub closed spec fn chain_prefix(&self, idx: &NodeIndex, views: &Projections,
            equal: bool, on: Atom, off: Atom, done: usize, pending: bool, prior: Atom) -> bool {
            forall|read:spec_fn(Atom) -> u64| views.sound(read)
                && #[trigger] selection_rows(idx.entries(),read) ==> read(prior) ==
                    chosen(*self.left,*self.right,read,equal,done as int,pending,on,off)
        }

        pub closed spec fn projected_prefix(&self, idx: &NodeIndex, before: &Projections,
            views: &Projections, equal: bool, out: &Pair, flag: Option<Atom>, lanes: Seq<Atom>) -> bool {
            forall|read:spec_fn(Atom) -> u64| #[trigger] choice_input(idx,before,read) ==>
                views.sound(read) && (flag.is_some() ==> read(flag.unwrap()) ==
                    chosen(*self.left,*self.right,read,equal,self.count as int,false,Atom::Const(1),Atom::Const(0)))
                && forall|i:int| 0 <= i < lanes.len() ==>
                    read(#[trigger] lanes[i]) == self.picked(out,read,equal,i)
        }
    }

    // Interpret the completed words by their highest differing position.
    pub open spec fn prefix_choice(left: Value, right: Value, read: spec_fn(Atom) -> u64,
        equal: bool, n: int) -> bool
        decreases n,
    {
        if n <= 0 { true }
        else {
            let a = read(word_at(left, n-1));
            let b = read(word_at(right, n-1));
            if a == b { prefix_choice(left, right, read, equal, n-1) }
            else { !equal && a < b }
        }
    }

    pub open spec fn word_scale(n: int) -> int
        decreases n,
    {
        if n <= 0 { 1 } else { 18446744073709551616 * word_scale(n-1) }
    }

    pub open spec fn unsigned(v: Value, read: spec_fn(Atom) -> u64, n: int) -> int
        decreases n,
    {
        if n <= 0 { 0 }
        else { unsigned(v, read, n-1) + read(word_at(v, n-1)) * word_scale(n-1) }
    }

    proof fn higher_word(lo: int, hi: int, scale: int, a: u64, b: u64)
        requires 0 <= lo < scale, 0 <= hi < scale,
        ensures 0 <= lo + a * scale < 18446744073709551616 * scale,
            (lo + a * scale == hi + b * scale) == (a == b && lo == hi),
            (lo + a * scale <= hi + b * scale) == (if a == b { lo <= hi } else { a < b }),
    {
        assert(0 <= a * scale && (a + 1) * scale <= 18446744073709551616 * scale)
            by(nonlinear_arith) requires 0 < scale, 0 <= a < 18446744073709551616;
        assert((a + 1) * scale == a * scale + scale) by(nonlinear_arith);
        assert(a < b ==> a * scale + scale <= b * scale) by(nonlinear_arith) requires 0 < scale;
        assert(b < a ==> b * scale + scale <= a * scale) by(nonlinear_arith) requires 0 < scale;
    }

    pub proof fn whole_choice(left: Value, right: Value, read: spec_fn(Atom) -> u64,
        equal: bool, n: int)
        requires 0 <= n <= 64,
        ensures 0 <= unsigned(left, read, n) < word_scale(n),
            0 <= unsigned(right, read, n) < word_scale(n),
            prefix_choice(left, right, read, equal, n) == (if equal {
                unsigned(left, read, n) == unsigned(right, read, n)
            } else { unsigned(left, read, n) <= unsigned(right, read, n) }),
        decreases n,
    {
        if n > 0 {
            whole_choice(left, right, read, equal, n-1);
            let a = read(word_at(left, n-1));
            let b = read(word_at(right, n-1));
            let lo = unsigned(left, read, n-1);
            let hi = unsigned(right, read, n-1);
            higher_word(lo, hi, word_scale(n-1), a, b);
            higher_word(hi, lo, word_scale(n-1), b, a);
        }
    }

    // No SSA result exists before the first test. The value in the reply
    // slot is immaterial there, even for a one-word equality comparison.
    pub open spec fn chain_value(done: usize, pending: bool, reply: Atom, on: Atom) -> Atom {
        if done == 0 && !pending { on } else { reply }
    }

    // A pending forward test still needs to reject strict greater.
    pub open spec fn chosen(left: Value, right: Value, read: spec_fn(Atom) -> u64,
        equal: bool, done: int, pending: bool, on: Atom, off: Atom) -> u64
    {
        let take = if pending && read(word_at(left, done)) < read(word_at(right, done)) {
            !equal
        } else { prefix_choice(left, right, read, equal, done) };
        if take { read(on) } else { read(off) }
    }

    pub proof fn projection_equivalent(left: Value, right: Value, read: spec_fn(Atom) -> u64,
        equal: bool, count: int, yes: Atom, no: Atom)
        requires read(Atom::Const(1)) == 1, read(Atom::Const(0)) == 0, 1 <= count <= 64,
        ensures ({
            let flag = chosen(left, right, read, equal, count, false, Atom::Const(1), Atom::Const(0));
            &&& flag <= 1
            &&& (flag == 1) == (if equal {
                unsigned(left, read, count) == unsigned(right, read, count)
            } else { unsigned(left, read, count) <= unsigned(right, read, count) })
            &&& chosen(left, right, read, equal, count, false, yes, no)
                == (if flag == 1 { read(yes) } else { read(no) })
        }),
    {
        whole_choice(left, right, read, equal, count);
    }
}

impl Pair<'_> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.valid(), body_slots(idx),
        ensures self.direct_path(idx,views,equal,on,off,r),
            r.is_some() ==> local_temp(r.unwrap()),
            forall|read:spec_fn(Atom) -> u64| r.is_some() && views.sound(read)
                && #[trigger] selection_rows(idx.entries(),read) ==> read(r.unwrap()) ==
                    chosen(*self.left,*self.right,read,equal,self.count as int,false,on,off),
    ))]
    fn probe_chain(&self, idx: &NodeIndex, views: &Projections,
        equal: bool, on: Atom, off: Atom) -> Option<Atom>
    {
        let (mut done, mut pending, mut reply) = (0usize, false, Atom::Const(0));
        #[cfg(verus_keep_ghost)]
        let mut trail: Ghost<Seq<(int,bool,Atom)>> = verus_exec_expr!(Ghost(Seq::empty().push((0int,false,on))));
        loop {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                verus_proof_expr!(self.valid()),
                verus_proof_expr!(body_slots(idx)),
                done <= self.count, !pending || done < self.count,
                verus_proof_expr!(done > 0 || pending ==> local_temp(reply)),
                verus_proof_expr!(self.chain_prefix(idx,views,equal,on,off,done,pending,
                    chain_value(done,pending,reply,on))),
                verus_proof_expr!(self.followed(idx,views,equal,on,off,trail@)),
                verus_proof_expr!(trail@.last() == (done as int,pending,chain_value(done,pending,reply,on))),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases((verus_proof_expr!(2*self.count - 2*done - (pending as int)),));
            let Some((next, wait, node, _, _)) = self.select_step(equal,done,pending,reply,on,off,0)
                else {
                    #[cfg(verus_keep_ghost)]
                    proof! { assert(trail@.last() == (self.count as int,false,reply)); }
                    return Some(reply);
                };
            #[cfg(verus_keep_ghost)]
            proof! { assert(node == self.requested(equal,on,off,trail@.last())); }
            let Some(t) = views.probe(idx,node) else { return None; };
            #[cfg(verus_keep_ghost)]
            proof! {
                let path = trail@.push((next as int,wait,t));
                assert forall|k:int| 0 <= k < path.len()-1 implies
                    self.path_edge(idx,views,equal,on,off,#[trigger] path[k],path[k+1]) by {
                    assert(path[k] == trail@[k]);
                    if k+1 < trail@.len() { assert(path[k+1] == trail@[k+1]); }
                }
                trail@ = path;
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|read:spec_fn(Atom) -> u64| views.sound(read)
                    && #[trigger] selection_rows(idx.entries(),read) implies read(t) ==
                        chosen(*self.left,*self.right,read,equal,next as int,wait,on,off) by {
                    assert(read(t) == selected_word(node,read));
                }
            }
            done = next;
            pending = wait;
            reply = t;
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.valid(), body_slots(idx), 1 <= plan <= 2,
            action == (if flag.is_some() { 2int } else { 3 }),
        ensures
            plan == 2 && r.is_none() ==> final(views).snapshot() == old(views).snapshot(),
            plan == 2 && !(flag.is_some() && old(views).available(idx,Node::Select {
                left: Atom::Const(1), right: flag.unwrap(), yes: on, no: off }))
                ==> self.direct_path(idx,old(views),equal,on,off,r),
            flag.is_some() && old(views).available(idx,Node::Select { left: Atom::Const(1),
                right: flag.unwrap(), yes: on, no: off }) ==> {
                let n = Node::Select { left: Atom::Const(1), right: flag.unwrap(), yes: on, no: off };
                if r.is_some() { old(views).first(idx,n,r.unwrap()) } else {
                    plan == 1 && exists|a:Atom| old(views).first(idx,n,a) && #[trigger] final(views).other(a).is_some()
                }
            },
            r.is_some() ==> local_temp(r.unwrap()),
            forall|read:spec_fn(Atom) -> u64| old(views).sound(read)
                && #[trigger] selection_rows(idx.entries(),read)
                && read(Atom::Const(1)) == 1 && read(Atom::Const(0)) == 0
                && (flag.is_some() ==> read(flag.unwrap()) ==
                    chosen(*self.left,*self.right,read,equal,self.count as int,false,Atom::Const(1),Atom::Const(0)))
                ==> final(views).sound(read) && (r.is_some() ==> read(r.unwrap()) ==
                    chosen(*self.left,*self.right,read,equal,self.count as int,false,on,off)),
    ))]
    fn probe_output(&self, idx: &NodeIndex, views: &mut Projections, equal: bool, plan: u64,
        action: u64, flag: Option<Atom>, on: Atom, off: Atom) -> Option<Atom>
    {
        let shared = if action == 2 { views.probe(idx,result_node(flag.unwrap(),on,off)) } else { None };
        if generated_ssa::omega_seek([plan,shared.is_some() as u64]).1[0] == 0 { return None; }
        let direct = self.probe_chain(idx,views,equal,on,off);
        let (output, pair) = reuse(plan,shared,direct);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|read:spec_fn(Atom) -> u64| views.sound(read)
                && #[trigger] selection_rows(idx.entries(),read)
                && read(Atom::Const(1)) == 1 && read(Atom::Const(0)) == 0
                && (flag.is_some() ==> read(flag.unwrap()) ==
                    chosen(*self.left,*self.right,read,equal,self.count as int,false,Atom::Const(1),Atom::Const(0)))
                && shared.is_some() implies read(shared.unwrap()) ==
                    chosen(*self.left,*self.right,read,equal,self.count as int,false,on,off) by {
                projection_equivalent(*self.left,*self.right,read,equal,self.count as int,on,off);
            }
        }
        if let Some((Atom::Temp(i),Atom::Temp(j))) = pair { views.remember(i,j); }
        output
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.valid(), out.valid(), body_slots(idx), mode <= 4,
            context@ == (mode,body,used),
        ensures
            r.0.is_some() || r.1 ==> body == used && (mode == 2 || mode == 3) && out.bits <= 64,
            r.1 == (body == used && (mode == 2 || mode == 3) && out.bits <= 64
                && !out.left.reg && final(views).populated()),
            body == used && (mode == 2 || mode == 3) && out.left.reg && r.0.is_none() ==>
                exists|flag:Option<Atom>,i:int| self.direct_path(idx,old(views),equal,Atom::Const(1),Atom::Const(0),flag)
                    && #[trigger] self.missing_lane(idx,final(views),equal,out,flag,i),
            r.0.is_some() ==> r.0.unwrap().len() == out.count,
            forall|read:spec_fn(Atom) -> u64| #[trigger] choice_input(idx,old(views),read)
                ==> final(views).sound(read)
                    && (r.0.is_some() ==> self.choices(out,equal,read,r.0.unwrap()@)),
    ))]
    pub(crate) fn selection(&self, out: &Pair, equal: bool, mode: u64, body: usize,
        used: usize, idx: &NodeIndex, views: &mut Projections,
        #[cfg(verus_keep_ghost)] context: Ghost<(u64,usize,usize)>) -> (Option<Vec<Atom>>,bool)
    {
        let ty = Type { reg: out.left.reg, bits: out.bits, slots: out.count };
        let plan = project(mode,ty,body,used);
        #[cfg(verus_keep_ghost)]
        proof! {
            let (m,b,n) = context@;
            assert(plan == if b == n && (m == 2 || m == 3) && out.bits <= 64 {
                if out.left.reg { 2int } else { 1 }
            } else { 0 });
        }
        let mut lanes = Vec::new();
        let mut flag = None;
        let mut previous = 0u64;
        let mut lane: Option<Atom> = None;
        loop {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                verus_proof_expr!(self.valid()), verus_proof_expr!(out.valid()),
                verus_proof_expr!(body_slots(idx)), plan <= 2, previous <= 4,
                verus_proof_expr!((plan != 0) == (body == used && (mode == 2 || mode == 3) && out.bits <= 64)),
                verus_proof_expr!(plan != 0 ==> (plan == 2) == out.left.reg),
                verus_proof_expr!(previous == 0 ==> flag.is_none() && lanes.len() == 0 && views.snapshot() == old(views).snapshot()),
                verus_proof_expr!(previous == 2 ==> flag.is_some()),
                verus_proof_expr!(previous == 3 ==> flag.is_none() && plan == 2),
                verus_proof_expr!(previous != 0 ==> plan > 0 && self.direct_path(idx,old(views),equal,
                    Atom::Const(1),Atom::Const(0),flag)),
                verus_proof_expr!(plan == 2 && 1 <= previous < 4 && lane.is_none() ==>
                    self.missing_lane(idx,views,equal,out,flag,lanes.len() as int)),
                lanes.len() <= out.count,
                verus_proof_expr!(self.projected_prefix(idx,&old(views).snapshot(),views,equal,out,flag,lanes@)),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases((out.count - lanes.len(),
                verus_proof_expr!(if previous == 0 { 2int } else if previous == 4 || lane.is_some() { 1int } else { 0int }),));
            let (_, [action,i,retry]) = generated_ssa::omega_walk([
                plan,out.count as u64,lanes.len() as u64,previous,flag.is_some() as u64,
                lane.is_some() as u64,(!views.is_empty()) as u64,
            ]);
            if action <= 1 {
                #[cfg(verus_keep_ghost)]
                proof! {
                    if plan == 2 && action == 0 {
                        assert(self.missing_lane(idx,views,equal,out,flag,lanes.len() as int));
                    }
                }
                return (if action == 1 { Some(lanes) } else { None },retry == 1);
            }
            previous = action;
            if action == 4 {
                let (on,off,_) = selection_wires(None);
                flag = self.probe_chain(idx,views,equal,on,off);
                continue;
            }
            let (a,b) = out.at(i as usize);
            lane = self.probe_output(idx,views,equal,plan,action,flag,a,b);
            let Some(word) = lane else { continue; };
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|read:spec_fn(Atom) -> u64| #[trigger] choice_input(idx,old(views),read) implies
                    read(word) == self.picked(out,read,equal,i as int) by {
                    projection_equivalent(*self.left,*self.right,read,equal,self.count as int,a,b);
                }
            }
            // A miss on the first lane needs no output allocation.
            if lanes.is_empty() { lanes = Vec::with_capacity(out.count); }
            lanes.push(word);
        }
    }

    // Every emitted node advances a word or consumes its reverse test.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.valid(), done <= self.count, pending ==> done < self.count, width <= 4096,
        ensures r.is_none() == (done == self.count),
            r.is_some() ==> {
                let (next, wait, node, check, actions) = r.unwrap();
                let prior = chain_value(done,pending,reply,on);
                let a = word_at(*self.left, done as int);
                let b = word_at(*self.right, done as int);
                &&& next <= self.count
                &&& check == width
                &&& ext_equal(actions, if width == 0 { [0u64,0] } else { [1u64,2] })
                &&& wait ==> next < self.count
                &&& 2 * next + (wait as int) > 2 * done + (pending as int)
                &&& wait == (!pending && (equal || done != 0))
                &&& next == (if wait { done as int } else { done + 1 })
                &&& node == (if wait {
                    Node::Select { left: b, right: a, yes: prior, no: if equal { off } else { on } }
                } else { Node::Select { left: a, right: b, yes: prior, no: off } })
                &&& forall|read: spec_fn(Atom) -> u64|
                    read(prior) == chosen(*self.left, *self.right, read, equal, done as int, pending, on, off)
                    ==> #[trigger] selected_word(node, read)
                        == chosen(*self.left, *self.right, read, equal, next as int, wait, on, off)
            },
    ))]
    pub(crate) fn select_step(&self, equal: bool, done: usize, pending: bool,
        reply: Atom, on: Atom, off: Atom, width: u16) -> Option<(usize, bool, Node, u16, [u64;2])>
    {
        let (_, [read, next, wait, x, y, t, f, check, bind, verify]) = generated_expr::omega_order_plan([
            equal as u64, done as u64, pending as u64, self.count as u64, width as u64,
        ]);
        if read == 0 { return None; }
        let (a, b) = self.at(done);
        let source = [a, b, reply, on, off];
        let node = Node::Select {
            left: source[x as usize], right: source[y as usize],
            yes: source[t as usize], no: source[f as usize],
        };
        Some((next as usize, wait == 1, node, check as u16, [bind,verify]))
    }

}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == (match position {
        Some(i) => Node::Select { left: selector, right: Atom::Const(i), yes, no },
        None => Node::Select { left: Atom::Const(1), right: selector, yes, no },
    }),
))]
fn select_word(selector: Atom, position: Option<u64>, yes: Atom, no: Atom) -> Node {
    let (pivot,_,[x,y,t,f]) = selection_wires(position);
    let source = [selector, pivot, yes, no];
    Node::Select { left: source[x], right: source[y], yes: source[t], no: source[f] }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == (Node::Select { left: index, right: Atom::Const(pos), yes: lane, no: next }),
))]
pub fn lookup_node(index: Atom, pos: u64, lane: Atom, next: Atom) -> Node {
    select_word(index, Some(pos), lane, next)
}

#[derive(Clone, Copy)]
pub enum Table<'a> {
    Register(&'a [Atom], u16),
    Text(&'a [u8]),
}

#[derive(Clone, Copy)]
pub(crate) struct TableRead<'a> {
    table: Table<'a>,
    axis: Atom,
}

#[derive(Debug, PartialEq)]
pub(crate) enum TableError {
    Shape,
    Text,
    Literal,
    Host(String),
}

#[cfg(verus_keep_ghost)]
verus! {
    impl Table<'_> {
        pub open spec fn register(self) -> bool { matches!(self, Table::Register(..)) }

        pub open spec fn elements(self) -> Seq<Atom> {
            match self {
                Table::Register(a, _) => a@,
                Table::Text(s) => Seq::new(s.len() as nat, |i:int| Atom::Const(s[i] as u64)),
            }
        }

        pub open spec fn valid(self) -> bool {
            match self {
                Table::Register(a, bits) => 1 <= a.len() <= 64 && bits <= 64,
                Table::Text(s) => s.len() <= 128,
            }
        }

        pub open spec fn width(self, fallback: u16) -> u16 {
            match self {
                Table::Register(_,bits) => if bits != 0 { bits }
                    else if fallback <= 64 { fallback } else { 64u16 },
                Table::Text(_) => 64u16,
            }
        }

        pub open spec fn fits(self, bits: u16) -> bool {
            match self {
                Table::Register(lanes,source) => source != 0 || bits == 0 ||
                    forall|i:int| 0 <= i < lanes.len() ==> match #[trigger] lanes@[i] {
                        Atom::Const(n) => n <= word_cap(bits),
                        _ => false,
                    },
                Table::Text(_) => true,
            }
        }

        pub open spec fn tests(self) -> int {
            self.elements().len() - (self.register() as int)
        }

        pub open spec fn base(self) -> Atom {
            if self.register() { self.elements().last() } else { Atom::Const(0) }
        }

        pub open spec fn output(self, t: Seq<(Node, Option<u16>, Atom)>, done: int) -> Atom {
            if done == 0 { self.base() } else { t[done-1].2 }
        }

        pub open spec fn prefix(self, axis: Atom, width: u16,
            t: Seq<(Node, Option<u16>, Atom)>, limits: Seq<(int, Atom, WordLimit)>) -> bool {
            &&& t.len() <= self.tests()
            &&& forall|i:int| 0 <= i < t.len() ==> {
                let pos = self.tests() - i - 1;
                &&& #[trigger] t[i].0 == (Node::Select {
                    left: axis, right: Atom::Const(pos as u64),
                    yes: self.elements()[pos], no: self.output(t,i) })
                &&& t[i].1.is_none()
            }
            &&& if self.register() {
                &&& limits.len() == t.len() + 1
                &&& limits[0] == (0int, axis, WordLimit::Index(self.tests() as u64))
                &&& forall|i:int| 0 <= i < t.len() ==>
                    #[trigger] limits[i+1] == (i+1, t[i].2, WordLimit::Bits(width))
            } else { limits.len() == 0 && width == 64 }
        }

        // The next test prepends one position. A text miss keeps zero.
        pub proof fn projection(self, axis: Atom, width: u16,
            t: Seq<(Node, Option<u16>, Atom)>, limits: Seq<(int, Atom, WordLimit)>,
            read: spec_fn(Atom) -> u64, done: int)
            requires self.valid(), self.prefix(axis,width,t,limits), 0 <= done <= t.len(),
                self.tests() - done <= read(axis),
                self.register() ==> read(axis) < self.elements().len(),
                forall|n:u64| #[trigger] read(Atom::Const(n)) == n,
                choice_values(t,read),
            ensures read(self.output(t,done)) == if read(axis) < self.elements().len() {
                read(self.elements()[read(axis) as int])
            } else { 0u64 },
            decreases done,
        {
            let pos = self.tests() - done;
            if done > 0 {
                let node = t[done-1].0;
                assert(node == (Node::Select { left: axis, right: Atom::Const(pos as u64),
                    yes: self.elements()[pos], no: self.output(t,done-1) }));
                assert(read(t[done-1].2) == selected_word(node,read));
                if read(axis) > pos { self.projection(axis,width,t,limits,read,done-1); }
            }
        }
    }

    impl TableRead<'_> {
        spec fn projected(self, word: Atom, t: Seq<(Node, Option<u16>, Atom)>) -> bool {
            forall|read:spec_fn(Atom) -> u64| #[trigger] choice_values(t,read)
                && (forall|n:u64| #[trigger] read(Atom::Const(n)) == n)
                && (self.table.register() ==> read(self.axis) < self.table.elements().len())
                ==> read(word) == if read(self.axis) < self.table.elements().len() {
                    read(self.table.elements()[read(self.axis) as int])
                } else { 0u64 }
        }

        proof fn prove_value(self, word: Atom, bits: u16, t: Seq<(Node, Option<u16>, Atom)>,
            limits: Seq<(int, Atom, WordLimit)>)
            requires self.table.valid(), self.table.prefix(self.axis,bits,t,limits),
                t.len() == self.table.tests(), word == self.table.output(t,t.len() as int),
            ensures self.projected(word,t),
        {
            let table = self.table;
            assert forall|read:spec_fn(Atom) -> u64| #[trigger] choice_values(t,read)
                && (forall|n:u64| #[trigger] read(Atom::Const(n)) == n)
                && (table.register() ==> read(self.axis) < table.elements().len())
                implies read(word) == if read(self.axis) < table.elements().len() {
                    read(table.elements()[read(self.axis) as int])
                } else { 0u64 } by {
                table.projection(self.axis,bits,t,limits,read,t.len() as int);
            }
        }

        spec fn delivered(self, fallback: u16, r: Result<Value,ExprError<'_>>,
            t: Seq<(Node, Option<u16>, Atom)>, limits: Seq<(int, Atom, WordLimit)>,
            failure: Option<String>) -> bool
        {
            let table = self.table;
            match r {
                Ok(v) => {
                    &&& table.valid() && failure.is_none() && !v.reg && v.lanes.len() == 1
                    &&& v.bits == table.width(fallback) && table.fits(v.bits)
                    &&& table.prefix(self.axis,v.bits,t,limits) && t.len() == table.tests()
                    &&& v.lanes@[0] == table.output(t,t.len() as int)
                    &&& self.projected(v.lanes@[0],t)
                },
                Err(ExprError::Host(e)) => table.valid() && failure == Some(e),
                Err(ExprError::Literal) => table.valid() && !table.fits(table.width(fallback))
                    && t.len() == 0 && table.prefix(self.axis,table.width(fallback),t,limits),
                Err(ExprError::Scalar) => table.register() && !table.valid() && t.len() + limits.len() == 0,
                Err(ExprError::Text) => !table.register() && !table.valid() && t.len() + limits.len() == 0,
                _ => false,
            }
        }
    }
}

impl Table<'_> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.valid(), pos < self.elements().len(),
        ensures r == self.elements()[pos as int],
    ))]
    fn at(self, pos: usize) -> Atom {
        match self {
            Self::Register(lanes, _) => lanes[pos],
            Self::Text(s) => Atom::Const(s[pos] as u64),
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires fallback <= 4096,
        ensures r.2 == if self.valid() { self.register() as int }
            else if self.register() { 3int } else { 2int },
            self.valid() ==> r.0 == self.tests() && r.0 <= 128 && r.1 == self.width(fallback) && r.1 <= 64,
    ))]
    fn plan(self, fallback: u16) -> (usize, u16, u64) {
        let (reg, n, width) = match self {
            Self::Register(a, bits) => (1u64, a.len(), bits),
            Self::Text(s) => (0, s.len(), 0),
        };
        let (_, [count, kind, bits]) = generated_operand::omega_lookup([
            reg, n as u64, width as u64, fallback as u64,
        ]);
        (count as usize, bits as u16, kind)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(host).coherent(), fallback <= 4096, old(host).failure().is_none(),
            old(host).bindings().len() == 0, old(host).limits().len() == 0,
        ensures final(host).coherent(), final(host).pinned() == old(host).pinned(),
            !self.valid() ==> *final(host) == *old(host),
        match r {
            Err(TableError::Shape) => !self.valid() && self.register(),
            Err(TableError::Text) => !self.valid() && !self.register(),
            Err(TableError::Host(e)) => self.valid() && final(host).failure() == Some(e),
            Err(TableError::Literal) => self.valid() && !self.fits(self.width(fallback))
                && final(host).bindings().len() == 0
                && self.prefix(axis,self.width(fallback),final(host).bindings(),final(host).limits()),
            Ok((word,bits)) => {
                let t = final(host).bindings();
                &&& self.valid() && final(host).failure().is_none()
                &&& self.prefix(axis,bits,t,final(host).limits())
                &&& t.len() == self.tests() && word == self.output(t,t.len() as int)
                &&& bits == self.width(fallback) && self.fits(bits)
            }
        },
    ))]
    pub(crate) fn read<H: WordHost>(self, axis: Atom, fallback: u16, host: &mut H)
        -> Result<(Atom,u16), TableError>
    {
        let (count, bits, kind) = self.plan(fallback);
        match kind {
            0 | 1 => (),
            2 => return Err(TableError::Text),
            _ => return Err(TableError::Shape),
        }
        let mut word = Atom::Const(0);
        let mut phase = 0;
        let mut left = count;
        loop {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                phase <= 3, left <= count, count <= 128, bits <= 64,
                verus_proof_expr!(self.valid() && count == self.tests() && bits == self.width(fallback)),
                verus_proof_expr!(kind == self.register() as int),
                verus_proof_expr!(host.coherent() && host.pinned() == old(host).pinned()),
                verus_proof_expr!(host.failure().is_none() && host.bindings().len() == count-left),
                verus_proof_expr!(phase < 3 ==> left == count),
                verus_proof_expr!(phase == 0 ==> host.limits().len() == 0),
                verus_proof_expr!(phase > 0 ==> self.prefix(axis,bits,host.bindings(),host.limits())),
                verus_proof_expr!(phase >= 2 ==> self.fits(bits)),
                verus_proof_expr!(word == if phase == 3 { self.output(host.bindings(),(count-left) as int) }
                    else { Atom::Const(0) }),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases((3-phase,left));
            let [action, next, after] = generated_expr::omega_lookup_step([kind,phase,left as u64]).1;
            match action {
                0 => (),
                1 => {
                    if let Err(e) = host.check(axis, WordLimit::Index(count as u64)) {
                        return Err(TableError::Host(e));
                    }
                }
                2 => {
                    let Self::Register(lanes, source) = self else { unreachable!() };
                    if !literals_fit(source, bits, lanes) { return Err(TableError::Literal); }
                }
                3 => word = self.at(next as usize),
                4 | 5 => {
                    let node = lookup_node(axis,next,self.at(next as usize),word);
                    word = match host.bind(node,None) {
                        Ok(bound) => bound,
                        Err(e) => return Err(TableError::Host(e)),
                    };
                    if action == 5 {
                        if let Err(e) = host.check(word,WordLimit::Bits(bits)) {
                            return Err(TableError::Host(e));
                        }
                    }
                }
                6 => return Ok((word,bits)),
                _ => unreachable!(),
            }
            phase = after;
            left = next as usize;
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn selected_word(node: Node, read: spec_fn(Atom) -> u64) -> u64 {
        match node {
            Node::Select { left, right, yes, no } =>
                if read(left) <= read(right) { read(yes) } else { read(no) },
            _ => 0,
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == (Node::Select { left: Atom::Const(1), right: predicate, yes, no }),
        forall|read: spec_fn(Atom) -> u64| read(Atom::Const(1)) == 1 && read(predicate) <= 1 ==>
            #[trigger] selected_word(r, read) == (if read(predicate) == 1 { read(yes) } else { read(no) }),
))]
pub fn result_node(predicate: Atom, yes: Atom, no: Atom) -> Node {
    select_word(predicate, None, yes, no)
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn actual(a: Atom, args: Seq<Atom>, temps: Seq<Atom>) -> Option<Atom> {
        match a {
            Atom::Param(i) => if i < args.len() { Some(args[i as int]) } else { None },
            Atom::Temp(i) => if i < temps.len() { Some(temps[i as int]) } else { None },
            Atom::Const(_) => Some(a),
        }
    }

    pub open spec fn applied(node: Node, args: Seq<Atom>, temps: Seq<Atom>) -> Option<Node> {
        match node {
            Node::Binary(op, a, b) => {
                let x = actual(a, args, temps);
                let y = actual(b, args, temps);
                if x.is_some() && y.is_some() { Some(Node::Binary(op, x.unwrap(), y.unwrap())) } else { None }
            },
            Node::Limb { op, x, y, carry, high } => {
                let a = actual(x, args, temps);
                let b = actual(y, args, temps);
                let c = actual(carry, args, temps);
                if a.is_some() && b.is_some() && c.is_some() {
                    Some(Node::Limb { op, x: a.unwrap(), y: b.unwrap(), carry: c.unwrap(), high })
                } else { None }
            },
            Node::Select { left, right, yes, no } => {
                let a = actual(left, args, temps);
                let b = actual(right, args, temps);
                let c = actual(yes, args, temps);
                let d = actual(no, args, temps);
                if a.is_some() && b.is_some() && c.is_some() && d.is_some() {
                    Some(Node::Select { left: a.unwrap(), right: b.unwrap(), yes: c.unwrap(), no: d.unwrap() })
                } else { None }
            },
        }
    }
}

// For substitution a literal stays a typed atom.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires 1 <= used <= 4,
    ensures
        r.is_none() ==> exists|j:int| 0 <= j < used && actual(#[trigger] source[j],args@,temps@).is_none(),
        r.is_some() ==> forall|j:int| 0 <= j < used ==>
            actual(#[trigger] source[j],args@,temps@) == Some(r.unwrap()[j]),
))]
fn call_words(source: [Atom;4], used: usize, args: &[Atom], temps: &[Atom]) -> Option<[Atom;4]> {
    let literal = |word: u64| {
        #[cfg(verus_keep_ghost)]
        verus_builtin::ensures(|value:Atom| [verus_proof_expr!(value == Atom::Const(word))]);
        Atom::Const(word)
    };
    #[cfg(verus_keep_ghost)]
    let expected = verus_exec_expr!(Ghost(Seq::new(4, |j:int| Atom::Const(rust_key(source[j]).1 as u64))));
    let mapped = bind_operands(source,literal,used,Atom::Const(0),args,temps,#[cfg(verus_keep_ghost)] expected);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|j:int| 0 <= j < used implies
            actual(#[trigger] source[j],args@,temps@) ==
                operand_value(source[j],Atom::Const(rust_key(source[j]).1 as u64),args@,temps@) by {
            match source[j] { Atom::Param(_) | Atom::Const(_) | Atom::Temp(_) => {} }
        }
    }
    mapped
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == applied(node,args@,temps@),
))]
pub fn inline_node(node: Node, args: &[Atom], temps: &[Atom]) -> Option<Node> {
    let (tag,a,b,c,d) = node.ordered();
    let used = generated_ssa::omega_parts([tag]).1[4] as usize;
    let source = [a,b,c,d];
    let mapped = call_words(source,used,args,temps);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(source[0] == a && source[1] == b && source[2] == c && source[3] == d);
        if mapped.is_none() {
            let j = choose|j:int| 0 <= j < used && actual(#[trigger] source[j],args@,temps@).is_none();
            assert(j == 0 || j == 1 || j == 2 || j == 3);
        }
    }
    let [left,right,third,fourth] = mapped?;
    Some(decode_node(tag,left,right,third,fourth))
}

// The trace records requests before the caller deduplicates them.
// Its indexes are relative to this call, including nested calls.
#[cfg(verus_keep_ghost)]
verus! {
    pub(crate) trait CallTrace {
        spec fn sent(&self) -> Seq<Node>;
        spec fn returned(&self) -> Seq<Atom>;
        spec fn submitted(&self) -> Seq<CallBound>;
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) trait CallTrace {}
#[cfg(not(verus_keep_ghost))]
impl<T> CallTrace for T {}

#[derive(Debug)]
pub(crate) enum InlineError {
    Invalid,
    Host(String),
}

// No callback controls the schedule or picks an operand.
pub(crate) trait CallHost: CallTrace + WordTrace {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).coherent(),
        ensures final(self).coherent(), final(self).pinned() == old(self).pinned(),
            r.is_ok() ==> final(self).sent() == old(self).sent().push(node)
            && final(self).returned() == old(self).returned().push(r.unwrap())
            && final(self).submitted() == old(self).submitted(),
    ))]
    fn intern(&mut self, node: Node) -> Result<Atom, InlineError>;

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).coherent(),
        ensures final(self).coherent(), final(self).pinned() == old(self).pinned(),
            r.is_ok() ==> final(self).sent() == old(self).sent()
            && final(self).returned() == old(self).returned()
            && final(self).submitted() == old(self).submitted().push(b),
    ))]
    fn submit(&mut self, b: CallBound) -> Result<(), InlineError>;
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn original(p: Seq<(Atom,Atom)>, local: Seq<Check>, i:int)
        -> CallBound {
        if i < p.len() { (p[i],None) }
        else { let c=local[i-p.len()]; (c.0,Some(c.1)) }
    }

    pub open spec fn walked(sent: Seq<Node>, t: Seq<Atom>, checks: Seq<CallBound>,
        inherited: Seq<Check>, args: Seq<Atom>, nodes: Seq<Node>,
        pre: Seq<(Atom,Atom)>, outputs: Seq<Atom>, lanes: Seq<Atom>, n: int) -> bool {
        &&& n == t.len() + checks.len() + lanes.len()
        &&& sent.len() == t.len() <= nodes.len()
        &&& checks.len() <= pre.len() + inherited.len()
        &&& lanes.len() <= outputs.len()
        &&& checks.len() > 0 ==> t.len() == nodes.len()
        &&& lanes.len() > 0 ==> t.len() == nodes.len() && checks.len() == pre.len()+inherited.len()
        &&& forall|i:int| 0 <= i < t.len() ==> Some(#[trigger] sent[i])
            == applied(nodes[i], args, t.take(i))
        &&& forall|i:int| 0 <= i < checks.len() ==> Some(#[trigger] checks[i])
            == mapped_bound(original(pre,inherited,i), args, t)
        &&& forall|i:int| 0 <= i < lanes.len() ==> Some(#[trigger] lanes[i])
            == actual(outputs[i], args, t)
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    impl Compiled {
        pub closed spec fn fits_call(&self, n: usize) -> bool {
            n == self.inputs && self.output.slots == self.result.len() && 1 <= self.output.slots <= 64
                && 1 <= self.output.bits <= 4096
        }
    }
}

impl Compiled {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r == self.fits_call(n),
    ))]
    pub(crate) fn aligned(&self, n: usize) -> bool {
        generated_validation::omega_aligned([
            self.inputs as u64, n as u64,
            self.result.len() as u64, self.output.slots as u64,
            self.output.bits as u64,
        ]).1[0] == 1
    }
}

impl<'s> Invocation<'s> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(host).coherent(), self.closed(),
            self.args.len() == self.callee.inputs, self.callee.output.slots == self.callee.result.len(),
            1 <= self.callee.output.slots <= 64, 1 <= self.callee.output.bits <= 4096,
            old(host).sent().len() == 0, old(host).returned().len() == 0, old(host).submitted().len() == 0,
        ensures final(host).coherent(), final(host).pinned() == old(host).pinned(),
            r.is_ok() ==> {
            let v = r.unwrap();
            &&& self.args.len() == self.callee.inputs
            &&& v.reg == self.callee.output.reg && v.bits == self.callee.output.bits && v.lanes.len() == self.callee.output.slots
            &&& 1 <= v.lanes.len() <= 64 && 1 <= v.bits <= 4096
            &&& final(host).sent().len() == self.callee.nodes.len()
            &&& final(host).submitted().len() == self.callee.requires.len() + self.callee.checks.len()
            &&& walked(final(host).sent(),final(host).returned(),final(host).submitted(),
                self.callee.checks@,self.args@,self.callee.nodes@,self.callee.requires@,self.callee.result@,v.lanes@,
                self.callee.nodes.len()+self.callee.requires.len()+self.callee.checks.len()+self.callee.result.len())
        },
    ))]
    fn expand<H: CallHost>(self, host: &mut H) -> Result<Value, InlineError> {
        use InlineError::Invalid;
        let source = self.callee;
        let (nodes,pre,results,output) = (&source.nodes,&source.requires,&source.result,source.output);
        let mut steps = self.schedule;
        let mut temps = Vec::with_capacity(nodes.len());
        let mut lanes = Vec::with_capacity(results.len());
        loop {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                verus_proof_expr!(host.coherent() && host.pinned() == old(host).pinned()),
                verus_proof_expr!(steps.valid(source.sizes()) && output.slots == results.len()),
                verus_proof_expr!(source == self.callee),
                verus_proof_expr!(nodes == &source.nodes && pre == &source.requires && results == &source.result),
                verus_proof_expr!(output == source.output && self.args.len() == source.inputs),
                verus_proof_expr!(1 <= output.slots <= 64 && 1 <= output.bits <= 4096),
                verus_proof_expr!(temps@ == host.returned()),
                verus_proof_expr!(walked(host.sent(),host.returned(),host.submitted(),
                    source.checks@,self.args@,nodes@,pre@,results@,lanes@,
                    steps.rank(source.sizes()) - self.callee.params.len() - 1)),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases((verus_proof_expr!(nodes.len() + pre.len() + results.len()
                + source.checks.len() + source.params.len() + 1 - steps.rank(source.sizes())),));
            let Some(step) = steps.next(source) else {
                return Ok(Value { reg: output.reg, bits: output.bits, lanes });
            };
            match step {
                CallItem::Node(i) => {
                    let Some(node) = inline_node(nodes[i], &self.args, &temps) else { return Err(Invalid) };
                    let slot = host.intern(node)?;
                    #[cfg(verus_keep_ghost)]
                    let before: Ghost<Seq<Atom>> = verus_exec_expr!(Ghost(temps@));
                    temps.push(slot);
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        assert(ext_equal(temps@.take(i as int),before@));
                        assert forall|j:int| 0 <= j < i implies
                            #[trigger] temps@.take(j) == before@.take(j) by {
                            assert(ext_equal(temps@.take(j),before@.take(j)));
                        }
                    }
                }
                CallItem::Premise(_) | CallItem::Check(_) => {
                    let b = match step {
                        CallItem::Premise(i) => (pre[i], None),
                        CallItem::Check(i) => {
                            let (pair, reason) = source.checks[i];
                            (pair, Some(reason))
                        }
                        _ => unreachable!(),
                    };
                    let Some(bound) = call_bound(b, &self.args, &temps) else { return Err(Invalid) };
                    host.submit(bound)?;
                }
                CallItem::Result(i) => {
                    let Some(a) = call_source(results[i], &self.args, &temps) else { return Err(Invalid) };
                    lanes.push(a);
                }
                _ => return Err(Invalid),
            }
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WordLimit {
    Index(u64),
    Exact(Op),
    Bits(u16),
}

// A fresh trace for one expression, before interning and check deduplication.
#[cfg(verus_keep_ghost)]
verus! {
    pub(crate) trait WordTrace {
        spec fn coherent(&self) -> bool;
        spec fn pinned(&self) -> (Seq<Node>,usize,usize);
        spec fn bindings(&self) -> Seq<(Node, Option<u16>, Atom)>;
        spec fn limits(&self) -> Seq<(int, Atom, WordLimit)>;
        spec fn equations(&self) -> Seq<((Atom, Atom), bool, (Atom, Atom))>;
        spec fn failure(&self) -> Option<String>;
    }

    pub open spec fn prior(t: Seq<(Node, Option<u16>, Atom)>, i: int) -> Atom {
        if i == 0 { Atom::Const(0) } else { t[2*i-1].2 }
    }

    pub open spec fn chain(x: &Value, y: &Value, op: Op, bits: u16,
        t: Seq<(Node, Option<u16>, Atom)>, words: Seq<Atom>) -> bool {
        &&& t.len() == (if bits <= 64 { words.len() } else { 2*words.len() })
        &&& forall|i:int| 0 <= i < words.len() ==> {
            let a = word_at(*x, i);
            let b = word_at(*y, i);
            let low = #[trigger] words[i];
            if bits <= 64 {
                t[i] == (Node::Binary(op, a, b), Some(bits), low)
            } else {
                let carry = prior(t, i);
                &&& t[2*i] == (Node::Limb { op, x:a, y:b, carry, high:false }, None, low)
                &&& t[2*i+1].0 == (Node::Limb { op, x:a, y:b, carry, high:true })
                &&& t[2*i+1].1.is_none()
            }
        }
    }

    // Per-node premise from limits::limb. The two outputs are interpreted
    // separately, so the caller need not assume that they form a pair.
    pub open spec fn evaluated_word(entry: (Node, Option<u16>, Atom),
        read: spec_fn(Atom) -> u64) -> bool {
        match entry.0 {
            Node::Limb { op, x, y, carry, high } => {
                let a = read(x);
                let b = read(y);
                let c = read(carry);
                let radix = 18446744073709551616int;
                let raw = if op == Op::Add { a + b + c } else { a - b - c };
                let flag = if raw < 0 || raw >= radix { 1int } else { 0 };
                c <= 1 ==> read(entry.2) == (if high { flag }
                    else if op == Op::Add { raw - flag*radix } else { raw + flag*radix })
            },
            _ => false,
        }
    }

    pub proof fn whole_arithmetic(x: &Value, y: &Value, op: Op, v: &Value,
        t: Seq<(Node, Option<u16>, Atom)>, read: spec_fn(Atom) -> u64, n: int)
        requires v.bits > 64, 0 <= n <= v.lanes.len(), read(Atom::Const(0)) == 0,
            chain(x, y, op, v.bits, t, v.lanes@),
            forall|i:int| 0 <= i < t.len() ==> #[trigger] evaluated_word(t[i], read),
        ensures read(prior(t, n)) <= 1,
            if op == Op::Add {
                unsigned(*v, read, n) + read(prior(t, n))*word_scale(n)
                    == unsigned(*x, read, n) + unsigned(*y, read, n)
            } else {
                unsigned(*x, read, n) + read(prior(t, n))*word_scale(n)
                    == unsigned(*v, read, n) + unsigned(*y, read, n)
            },
        decreases n,
    {
        if n > 0 {
            let i = n - 1;
            whole_arithmetic(x, y, op, v, t, read, i);
            let a = read(word_at(*x, i));
            let b = read(word_at(*y, i));
            let c = read(prior(t, i));
            let d = read(prior(t, n));
            let w = read(v.lanes@[i]);
            let s = word_scale(i);
            let radix = 18446744073709551616int;
            assert(evaluated_word(t[2*i], read));
            assert(evaluated_word(t[2*i+1], read));
            if op == Op::Add {
                assert(w + d*radix == a + b + c);
                assert(w*s + d*(radix*s) == a*s + b*s + c*s)
                    by(nonlinear_arith) requires w + d*radix == a + b + c;
            } else {
                assert(a + d*radix == w + b + c);
                assert(a*s + d*(radix*s) == w*s + b*s + c*s)
                    by(nonlinear_arith) requires a + d*radix == w + b + c;
            }
        }
    }

    pub open spec fn final_limits(op: Op, bits: u16, n: int, flag: Atom, low: Atom,
        checks: Seq<(int, Atom, WordLimit)>) -> bool {
        if bits <= 64 || 64*n < bits { checks.len() == 0 }
        else {
            &&& checks.len() == (if 64*n == bits { 1nat } else { 2 })
            &&& checks[0] == (2*n, flag, WordLimit::Exact(op))
            &&& 64*n > bits ==> checks[1] ==
                (2*n, low, WordLimit::Bits((bits - 64*(n-1)) as u16))
        }
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) trait WordTrace {}
#[cfg(not(verus_keep_ghost))]
impl<T> WordTrace for T {}

pub(crate) trait WordHost: WordTrace {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).coherent(), old(self).failure().is_none(), match width { Some(b) => b <= 4096, None => true },
        ensures final(self).coherent(), final(self).pinned() == old(self).pinned(),
            final(self).failure() == match r { Ok(_) => None, Err(e) => Some(e) },
                r.is_ok() ==> final(self).bindings() ==
            old(self).bindings().push((node, width, r.unwrap()))
            && final(self).equations() == old(self).equations()
            && final(self).limits() == old(self).limits(),
    ))]
    fn bind(&mut self, node: Node, width: Option<u16>) -> Result<Atom, String>;

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).coherent(), old(self).failure().is_none(), match limit { WordLimit::Bits(b) => b <= 4096, _ => true },
        ensures final(self).coherent(), final(self).pinned() == old(self).pinned(),
            final(self).failure() == match r { Ok(_) => None, Err(e) => Some(e) },
                r.is_ok() ==> final(self).bindings() == old(self).bindings()
            && final(self).limits() == old(self).limits().push(
                (old(self).bindings().len() as int, value, limit)),
    ))]
    fn check(&mut self, value: Atom, limit: WordLimit) -> Result<(), String>;
}

#[derive(Debug, PartialEq)]
pub(crate) enum RelationError {
    Computed,
    Host(String),
}

pub(crate) trait RelationHost: WordHost {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).coherent(), old(self).failure().is_none(),
        ensures final(self).coherent(), final(self).pinned() == old(self).pinned(),
            final(self).equations() == old(self).equations().push((pair, sum, r)),
            final(self).bindings() == old(self).bindings(),
            final(self).failure().is_none(),
    ))]
    fn equation(&mut self, pair: (Atom, Atom), sum: bool) -> (Atom, Atom);
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn input_word(v: &Value, i: int) -> bool {
        !matches!(word_at(*v,i), Atom::Temp(_))
    }

    // Keep a lookup of t[i] from recursively triggering lookups of t[i-1].
    #[verifier::opaque]
    pub open spec fn borrow_in(t: Seq<(Node, Option<u16>, Atom)>, i: int) -> Atom {
        if i == 0 { Atom::Const(0) } else { t[i-1].2 }
    }

    // t records high nodes only. For a <= b the chain computes b - a.
    pub open spec fn borrows(a: &Value, b: &Value, t: Seq<(Node, Option<u16>, Atom)>) -> bool {
        forall|i:int| 0 <= i < t.len() ==> {
            let entry = #[trigger] t[i];
            &&& input_word(a,i) && input_word(b,i)
            &&& entry.1.is_none()
            &&& entry.0 == (Node::Limb { op: Op::Sub, high: true,
                x: word_at(*b,i), y: word_at(*a,i),
                carry: borrow_in(t,i) })
        }
    }

    pub proof fn whole_order(a: &Value, b: &Value, t: Seq<(Node, Option<u16>, Atom)>,
        read: spec_fn(Atom) -> u64, n: int)
        requires 1 <= n <= t.len() <= 64, borrows(a,b,t), read(Atom::Const(0)) == 0,
            forall|i:int| 0 <= i < t.len() ==> #[trigger] evaluated_word(t[i], read),
        ensures read(t[n-1].2) <= 1,
            (read(t[n-1].2) == 0) == (unsigned(*a, read, n) <= unsigned(*b, read, n)),
        decreases n,
    {
        if n > 1 {
            whole_order(a,b,t,read,n-1);
            whole_choice(*a,*b,read,false,n-1);
        }
        reveal_with_fuel(prefix_choice, 2);
        let x = read(word_at(*a,n-1));
        let y = read(word_at(*b,n-1));
        reveal(borrow_in);
        let carry = if n == 1 { Atom::Const(0) } else { t[n-2].2 };
        assert(read(carry) <= 1);
        assert((read(carry) == 0) == prefix_choice(*a,*b,read,false,n-1));
        assert(evaluated_word(t[n-1],read));
        assert((read(t[n-1].2) == 0) == (x + read(carry) <= y));
        assert((x + read(carry) <= y) == prefix_choice(*a,*b,read,false,n));
        whole_choice(*a,*b,read,false,n);
    }

    proof fn extend_borrows(a: &Value, b: &Value, t: Seq<(Node, Option<u16>, Atom)>,
        high: Node, word: Atom)
        requires borrows(a,b,t), input_word(a,t.len() as int), input_word(b,t.len() as int),
            high == (Node::Limb { op: Op::Sub, high: true,
                x: word_at(*b,t.len() as int), y: word_at(*a,t.len() as int),
                carry: if t.len() == 0 { Atom::Const(0) } else { t.last().2 } }),
        ensures borrows(a,b,t.push((high,None,word))),
    {
        let rows = t.push((high,None,word));
        assert forall|i:int| 0 <= i < rows.len() implies {
            let entry = #[trigger] rows[i];
            &&& input_word(a,i) && input_word(b,i)
            &&& entry.1.is_none()
            &&& entry.0 == (Node::Limb { op: Op::Sub, high: true,
                x: word_at(*b,i), y: word_at(*a,i),
                carry: borrow_in(rows,i) })
        } by {
            assert(borrow_in(rows,i) == if i < t.len() { borrow_in(t,i) }
                else if i == 0 { Atom::Const(0) } else { t.last().2 }) by { reveal(borrow_in); }
            if i < t.len() { assert(rows[i] == t[i]); }
        }
    }

    pub open spec fn compared(x: &Value, y: &Value, op: u64, bits: u16, sum: bool,
        t: Seq<(Node, Option<u16>, Atom)>, views: Seq<((Atom, Atom), bool, (Atom, Atom))>,
        eq0: Seq<(Atom,Atom)>, le0: Seq<(Atom,Atom)>, eq: Seq<(Atom,Atom)>, le: Seq<(Atom,Atom)>,
        n: int, total: int) -> bool {
        let a = if op == 1 { x } else { y };
        let b = if op == 1 { y } else { x };
        &&& if op == 3 {
            &&& views.len() == n && t.len() == 0 && le == le0
            &&& eq.len() == eq0.len()+n
            &&& forall|i:int| 0 <= i < eq0.len() ==> #[trigger] eq[i] == eq0[i]
            &&& forall|i:int| 0 <= i < n ==> #[trigger] views[i] ==
                ((word_at(*x,i),word_at(*y,i)), sum, eq[eq0.len()+i])
        } else if bits <= 64 {
            &&& views.len() == 0 && t.len() == 0 && eq == eq0
            &&& le.len() == le0.len()+n
            &&& forall|i:int| 0 <= i < le0.len() ==> #[trigger] le[i] == le0[i]
            &&& forall|i:int| 0 <= i < n ==> #[trigger] le[le0.len()+i] ==
                (word_at(*a,i),word_at(*b,i))
        } else {
            &&& views.len() == 0 && t.len() == n && eq == eq0
            &&& borrows(a,b,t)
            &&& le == (if n == total { le0.push((t[n-1].2, Atom::Const(0))) } else { le0 })
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn limb_bindings(before: Seq<(Node,Option<u16>,Atom)>, phase: int, bits: u16,
        op: Op, a: Atom, b: Atom, carry: Atom, low: Atom, high: Atom)
        -> Seq<(Node,Option<u16>,Atom)>
    {
        if phase == 0 { before }
        else if bits <= 64 { before.push((Node::Binary(op,a,b),Some(bits),low)) }
        else {
            let with_low = before.push((Node::Limb { op,x:a,y:b,carry,high:false },None,low));
            if phase < 2 { with_low }
            else { with_low.push((Node::Limb { op,x:a,y:b,carry,high:true },None,high)) }
        }
    }

    pub open spec fn limb_checks(before: Seq<(int,Atom,WordLimit)>, bindings: int, phase: int,
        bits: u16, last: bool, tail: u16, op: Op, low: Atom, high: Atom)
        -> Seq<(int,Atom,WordLimit)>
    {
        let exact = if phase >= 3 && bits > 64 && last {
            before.push((bindings+2,high,WordLimit::Exact(op)))
        } else { before };
        if phase >= 4 && bits > 64 && last && tail < 64 {
            exact.push((bindings+2,low,WordLimit::Bits(tail)))
        } else { exact }
    }

    pub open spec fn limb_instruction(op: Op, done: usize, count: usize, bits: u16, tail: u16, phase: u64)
        -> [u64;6]
    {
        let start = if op == Op::Sub { 3int } else { 0 };
        let last = done + 1 == count;
        let action = if done == count { 0u64 } else if phase == 0 { 1 }
            else if bits <= 64 { 0 } else if phase == 1 { 1 }
            else if !last { 0 } else if phase == 2 { 2 }
            else if phase == 3 && tail < 64 { 3 } else { 0 };
        [
            action,
            if action == 0 { phase } else { (phase+1) as u64 },
            (start + if phase != 0 { 2int } else if bits > 64 { 1 } else { 0 }) as u64,
            if phase == 0 && bits <= 64 { bits as u64 } else if phase == 3 { tail as u64 } else { 0 },
            if bits > 64 && done > 0 { 1 } else { 0 },
            if phase == 1 || phase == 2 { 1 } else { 0 },
        ]
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires done <= count <= 64, phase <= 4,
    ensures ext_equal(r,limb_instruction(op,done,count,bits,tail,phase)),
))]
fn limb_requests(op: Op, done: usize, count: usize, bits: u16, tail: u16, phase: u64) -> [u64;6] {
    let sub = match op { Op::Add => 0, Op::Sub => 1 };
    generated_proof_bits::omega_limb_plan([
        (count-done) as u64,count as u64,bits as u64,tail as u64,sub,phase,
    ]).1
}

// Follow the individual requests through to the limb's result words.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(host).coherent(), old(host).failure().is_none(),
        done < count <= 64, 1 <= bits <= 4096, 1 <= tail <= 64,
        ext_equal(first,limb_instruction(op,done,count,bits,tail,0)),
    ensures final(host).coherent(), final(host).pinned() == old(host).pinned(),
        final(host).failure() == match r { Ok(_) => None, Err(e) => Some(e) },
        r.is_ok() ==> {
            let [low,high] = r.unwrap();
            let carry = if bits > 64 && done > 0 { prev } else { Atom::Const(0) };
            &&& final(host).bindings() ==
                limb_bindings(old(host).bindings(),4,bits,op,a,b,carry,low,high)
            &&& final(host).limits() ==
                limb_checks(old(host).limits(),old(host).bindings().len() as int,
                    4,bits,done + 1 == count,tail,op,low,high)
        },
))]
fn lower_word<H: WordHost>(host: &mut H, a: Atom, b: Atom, prev: Atom, first: [u64;6],
    op: Op, done: usize, count: usize, bits: u16, tail: u16,
) -> Result<[Atom;2],String>
{
    let zero = Atom::Const(0);
    let carry = [zero,prev][first[4] as usize];
    let mut words = [zero, zero];
    let mut phase = 0u64;
    let mut request = first;
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            phase <= 4, done < count, count <= 64, 1 <= bits, bits <= 4096, tail <= 64,
            verus_proof_expr!(host.coherent() && host.pinned() == old(host).pinned() && host.failure().is_none()),
            verus_proof_expr!(ext_equal(request,limb_instruction(op,done,count,bits,tail,phase))),
            verus_proof_expr!(carry == if bits > 64 && done > 0 { prev } else { Atom::Const(0) }),
            verus_proof_expr!(host.bindings() == limb_bindings(
                old(host).bindings(),phase as int,bits,op,a,b,carry,words[0],words[1])),
            verus_proof_expr!(host.limits() == limb_checks(old(host).limits(),old(host).bindings().len() as int,
                phase as int,bits,done + 1 == count,tail,op,words[0],words[1])),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((4 - phase,));
        let [action,next,tag,bits_at,_,slot] = request;
        let slot = slot as usize;
        match action {
            0 => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(limb_bindings(old(host).bindings(),phase as int,bits,op,a,b,carry,words[0],words[1])
                        == limb_bindings(old(host).bindings(),4,bits,op,a,b,carry,words[0],words[1]));
                    assert(limb_checks(old(host).limits(),old(host).bindings().len() as int,
                        phase as int,bits,done+1==count,tail,op,words[0],words[1])
                        == limb_checks(old(host).limits(),old(host).bindings().len() as int,
                            4,bits,done+1==count,tail,op,words[0],words[1]));
                }
                return Ok(words);
            }
            1 => {
                let width = if bits_at == 0 { None } else { Some(bits_at as u16) };
                words[slot] = host.bind(decode_node(tag,a,b,carry,zero),width)?;
            }
            2 => host.check(words[slot],WordLimit::Exact(op))?,
            3 => host.check(words[slot],WordLimit::Bits(bits_at as u16))?,
            _ => unreachable!(),
        }
        phase = next;
        request = limb_requests(op,done,count,bits,tail,phase);
    }
}

impl Pair<'_> {

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(host).coherent(), self.valid(), old(host).bindings().len() == 0, old(host).limits().len() == 0,
            old(host).failure().is_none(),
        ensures final(host).coherent(), final(host).pinned() == old(host).pinned(),
            final(host).failure() == match r { Ok(_) => None, Err(e) => Some(e) },
            r.is_ok() ==> {
            let v = r.unwrap();
            let t = final(host).bindings();
            &&& v.lanes.len() == self.count && v.bits == self.bits && v.reg == self.left.reg
            &&& chain(self.left, self.right, op, self.bits, t, v.lanes@)
            &&& final_limits(op, self.bits, self.count as int, prior(t, self.count as int),
                v.lanes@.last(), final(host).limits())
        },
    ))]
    pub(crate) fn arithmetic<H: WordHost>(&self, op: Op, host: &mut H) -> Result<Value, String> {
        let mut lanes = Vec::with_capacity(self.count);
        let mut flag = None;
        let tail = live_width(self.left.reg, self.bits, self.count, self.count - 1);
        loop {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                verus_proof_expr!(host.coherent() && host.pinned() == old(host).pinned()),
                verus_proof_expr!(self.valid() && lanes.len() <= self.count),
                1 <= tail, tail <= 64,
                verus_proof_expr!(self.bits > 64 ==> 64 * (self.count - 1) + tail == self.bits),
                verus_proof_expr!(host.failure().is_none()),
                verus_proof_expr!(chain(self.left, self.right, op, self.bits, host.bindings(), lanes@)),
                verus_proof_expr!(self.bits > 64 && lanes.len() > 0 ==>
                    flag == Some(prior(host.bindings(), lanes.len() as int))),
                verus_proof_expr!(if self.bits > 64 && lanes.len() > 0 {
                    final_limits(op, self.bits, lanes.len() as int,
                        flag.unwrap(), lanes@.last(), host.limits())
                } else { host.limits().len() == 0 }),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases((verus_proof_expr!(self.count - lanes.len() + 1),));
            let pos = lanes.len();
            let plan = limb_requests(op, pos, self.count, self.bits, tail, 0);
            if plan[0] == 0 {
                return Ok(Value { reg: self.left.reg, bits: self.bits, lanes });
            }
            let (a, b) = self.at(pos);
            let [low, high] = lower_word(host, a, b, flag.unwrap_or(Atom::Const(0)), plan,
                op,pos,self.count,self.bits,tail,
            )?;
            flag = Some(high);
            lanes.push(low);
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.valid(), 1 <= op <= 3, done <= self.count,
        ensures
        r.is_none() == (done == self.count),
        r.is_some() ==> {
            let (actions,pair,incoming,next,tag) = r.unwrap();
            let pos = done as int;
            let a = word_at(*self.left,pos);
            let b = word_at(*self.right,pos);
            let le = op == 1;
            &&& next == done + 1 && next <= self.count
            &&& incoming == (done > 0) as usize && tag == 5
            &&& actions[1] == (if actions[0] == 4 && done + 1 == self.count { 6int } else { 0 })
            &&& if op == 3 {
                actions[0] == (if !self.left.reg && self.bits == 64 && before == body { 3int } else { 2 })
                    && pair == (a,b)
            } else if self.bits <= 64 {
                actions[0] == 5 && pair == (if le { (a,b) } else { (b,a) })
            } else if !input_word(self.left,pos) || !input_word(self.right,pos) {
                actions[0] == 0
            } else {
                actions[0] == 4 && pair == (if le { (b,a) } else { (a,b) })
            }
        },
    ))]
    fn relation(&self, op: u64, before: usize, body: usize, done: usize)
        -> Option<([u64;2], (Atom, Atom), usize, usize, u64)>
    {
        let mut input = [op, self.left.reg as u64, self.bits as u64,
            (before == body) as u64, done as u64, self.count as u64, 0, 0];
        let read = generated_body::omega_relation(input).1[0];
        if read == 0 { return None; }
        let (a, b) = self.at(done);
        input[6] = key(a).0;
        input[7] = key(b).0;
        let [_, action, publish, left, right, incoming, next, tag] =
            generated_body::omega_relation(input).1;
        let source = [a, b];
        Some(([action, publish], (source[left as usize], source[right as usize]),
            incoming as usize, next as usize, tag))
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(host).coherent(), self.valid(), 1 <= op <= 3, old(host).bindings().len() == 0,
            old(host).equations().len() == 0, old(host).failure().is_none(),
        ensures final(host).coherent(), final(host).pinned() == old(host).pinned(),
            match r {
            Ok(_) => final(host).failure().is_none() &&
                compared(self.left, self.right, op, self.bits,
                    !self.left.reg && self.bits == 64 && before == body,
                    final(host).bindings(), final(host).equations(),
                    old(equal)@, old(ordered)@, final(equal)@, final(ordered)@,
                    self.count as int, self.count as int),
            Err(RelationError::Computed) => {
                let i = final(host).bindings().len() as int;
                &&& final(host).failure().is_none() && i < self.count
                &&& op != 3 && self.bits > 64
                &&& final(equal)@ == old(equal)@ && final(ordered)@ == old(ordered)@
                &&& !input_word(self.left,i) || !input_word(self.right,i)
            },
            Err(RelationError::Host(e)) => {
                &&& final(host).failure() == Some(e)
                &&& op != 3 && self.bits > 64
                &&& final(equal)@ == old(equal)@ && final(ordered)@ == old(ordered)@
            },
        },
    ))]
    pub(crate) fn comparison<H: RelationHost>(&self, op: u64, before: usize, body: usize,
        equal: &mut Vec<(Atom,Atom)>, ordered: &mut Vec<(Atom,Atom)>, host: &mut H)
        -> Result<(), RelationError>
    {
        let mut done = 0;
        let mut prior = Atom::Const(0);
        loop {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                verus_proof_expr!(host.coherent() && host.pinned() == old(host).pinned()),
                verus_proof_expr!(self.valid() && done <= self.count && 1 <= op <= 3),
                verus_proof_expr!(host.failure().is_none()),
                verus_proof_expr!(compared(self.left, self.right, op, self.bits,
                    !self.left.reg && self.bits == 64 && before == body,
                    host.bindings(), host.equations(), old(equal)@, old(ordered)@,
                    equal@, ordered@, done as int, self.count as int)),
                verus_proof_expr!(op != 3 && self.bits > 64 && done > 0 ==>
                    prior == host.bindings()[done-1].2),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases((verus_proof_expr!(self.count - done + 1),));
            let Some(([action, publish], pair, incoming, next, tag)) =
                self.relation(op, before, body, done)
                else { return Ok(()); };
            let zero = Atom::Const(0);
            match action {
                0 => return Err(RelationError::Computed),
                2 | 3 => equal.push(host.equation(pair, action == 3)),
                4 => {
                    let carry = [zero,prior][incoming];
                    let high = decode_node(tag, pair.0, pair.1, carry, zero);
                    #[cfg(verus_keep_ghost)]
                    let bindings: Ghost<Seq<(Node,Option<u16>,Atom)>> = verus_exec_expr!(Ghost(host.bindings()));
                    let word = match host.bind(high, None) {
                        Ok(word) => word,
                        Err(e) => return Err(RelationError::Host(e)),
                    };
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        let a = if op == 1 { self.left } else { self.right };
                        let b = if op == 1 { self.right } else { self.left };
                        assert(bindings@.len() == done);
                        assert(carry == if done == 0 { Atom::Const(0) } else { bindings@.last().2 });
                        extend_borrows(a,b,bindings@,high,word);
                    }
                    prior = word;
                }
                5 => ordered.push(pair),
                _ => unreachable!(),
            }
            match publish {
                0 => {}
                6 => ordered.push((prior, zero)),
                _ => unreachable!(),
            }
            done = next;
        }
    }
}



#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn choice_values(t: Seq<(Node, Option<u16>, Atom)>, read: spec_fn(Atom) -> u64) -> bool {
        forall|i:int| 0 <= i < t.len() ==>
            read((#[trigger] t[i]).2) == selected_word(t[i].0, read)
    }

    proof fn previous_choice(t: Seq<(Node, Option<u16>, Atom)>, node: Node, word: Atom,
        read: spec_fn(Atom) -> u64)
        requires choice_values(t.push((node,None,word)),read),
        ensures choice_values(t,read), read(word) == selected_word(node,read),
    {
        let rows = t.push((node,None,word));
        let n = t.len() as int;
        assert(read(rows[n].2) == selected_word(rows[n].0,read));
        assert forall|i:int| 0 <= i < n implies
            read(#[trigger] t[i].2) == selected_word(t[i].0,read) by { assert(t[i] == rows[i]); }
    }

    pub open spec fn checked_choices(t: Seq<(Node, Option<u16>, Atom)>,
        checks: Seq<(int, Atom, WordLimit)>, width: u16) -> bool {
        &&& t.len() == checks.len()
        &&& forall|i:int| 0 <= i < t.len() ==> {
            let node = t[i].0;
            &&& #[trigger] checks[i] == (i+1,t[i].2,WordLimit::Bits(width))
            &&& t[i].1.is_none() && matches!(node, Node::Select { .. })
        }
    }

    impl Pair<'_> {
        pub closed spec fn predicate_prefix(&self, t: Seq<(Node, Option<u16>, Atom)>,
            equal: bool, on: Atom, off: Atom, done: usize, pending: bool, prior: Atom) -> bool {
            forall|read:spec_fn(Atom) -> u64| #[trigger] choice_values(t,read) ==>
                read(prior) == chosen(*self.left,*self.right,read,equal,done as int,pending,on,off)
        }
    }
}

#[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(host).coherent(), old(host).failure().is_none(),
        width <= 4096, ext_equal(actions,[1u64,2]),
    ensures final(host).coherent(), final(host).pinned() == old(host).pinned(),
        final(host).failure() == match r { Ok(_) => None, Err(e) => Some(e) },
        r.is_ok() ==> final(host).bindings() == old(host).bindings().push((node,None,r.unwrap()))
            && final(host).limits() == old(host).limits().push((
                final(host).bindings().len() as int,r.unwrap(),WordLimit::Bits(width))),
))]
fn bind_choice<H: WordHost>(host: &mut H, node: Node, width: u16, actions: [u64;2])
    -> Result<Atom,String>
{
    let mut word = Atom::Const(0);
    let mut phase = 0;
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            phase <= 2,
            verus_proof_expr!(host.coherent() && host.pinned() == old(host).pinned() && host.failure().is_none()),
            verus_proof_expr!(host.bindings() == if phase == 0 { old(host).bindings() }
                else { old(host).bindings().push((node,None,word)) }),
            verus_proof_expr!(host.limits() == if phase < 2 { old(host).limits() }
                else { old(host).limits().push((host.bindings().len() as int,word,WordLimit::Bits(width))) }),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases(2-phase);
        let Some((slot,_,_,next)) = node_step(0,phase,actions.len(),0) else { return Ok(word); };
        match actions[slot] {
            1 => word = host.bind(node,None)?,
            2 => host.check(word,WordLimit::Bits(width))?,
            _ => unreachable!(),
        }
        phase = next;
    }
}

impl Pair<'_> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(host).coherent(), self.valid(), 1 <= width <= 4096, old(host).failure().is_none(),
            old(host).bindings().len() == 0, old(host).limits().len() == 0,
        ensures final(host).coherent(), final(host).pinned() == old(host).pinned(),
            match r {
            Err(e) => final(host).failure() == Some(e),
            Ok(word) => {
                let t = final(host).bindings();
                &&& final(host).failure().is_none()
                &&& t.len() == 2*self.count - ((!equal) as int)
                &&& checked_choices(t,final(host).limits(),width)
                &&& self.predicate_prefix(t,equal,on,off,self.count,false,word)
            },
        },
    ))]
    fn predicate<H: WordHost>(&self, equal: bool, on: Atom, off: Atom, width: u16, host: &mut H)
        -> Result<Atom, String>
    {
        let (mut done, mut pending, mut reply) = (0usize, false, Atom::Const(0));
        loop {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                verus_proof_expr!(host.coherent() && host.pinned() == old(host).pinned()),
                verus_proof_expr!(self.valid() && host.failure().is_none()),
                1 <= width, width <= 4096, done <= self.count, !pending || done < self.count,
                verus_proof_expr!(host.bindings().len() == 2*done + (pending as int)
                    - ((!equal && done > 0) as int)),
                verus_proof_expr!(!equal && done == 0 ==> !pending),
                verus_proof_expr!(checked_choices(host.bindings(),host.limits(),width)),
                verus_proof_expr!(self.predicate_prefix(host.bindings(),equal,on,off,done,pending,
                    chain_value(done,pending,reply,on))),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases((verus_proof_expr!(2*self.count - 2*done - (pending as int)),));
            let Some((next, wait, node, check, actions)) = self.select_step(equal,done,pending,reply,on,off,width)
                else { return Ok(reply); };
            #[cfg(verus_keep_ghost)]
            let old_rows: Ghost<Seq<(Node,Option<u16>,Atom)>> = verus_exec_expr!(Ghost(host.bindings()));
            let word = bind_choice(host,node,check,actions)?;
            #[cfg(verus_keep_ghost)]
            proof! {
                let t = host.bindings();
                let before = old_rows@;
                assert forall|read: spec_fn(Atom) -> u64| #[trigger] choice_values(t,read) implies
                    read(word) == chosen(*self.left,*self.right,read,equal,next as int,wait,on,off) by {
                    previous_choice(before,node,word,read);
                }
            }
            reply = word;
            done = next;
            pending = wait;
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    impl Pair<'_> {
        pub closed spec fn shared(&self) -> bool { self.left.reg || self.bits > 64 }

        spec fn projection_node(&self, flag: Atom, i: int) -> Node {
            Node::Select { left:Atom::Const(1), right:flag,
                yes:word_at(*self.left,i), no:word_at(*self.right,i) }
        }

        pub closed spec fn width(&self, i: int) -> u16 {
            if self.left.reg { self.bits }
            else if i+1 < self.count { 64u16 }
            else { (self.bits - 64*i) as u16 }
        }

        // Rows before base are the comparison chain. A complete probe
        // reuses the lane vector and asks only for the width checks.
        pub closed spec fn produced(&self, t: Seq<(Node, Option<u16>, Atom)>,
            checks: Seq<(int,Atom,WordLimit)>, lanes: Seq<Atom>, cached: Option<Seq<Atom>>,
            base: int, flag: Atom, done: int) -> bool {
            let hit = cached.is_some();
            let shared = self.shared();
            &&& 0 <= base && (hit ==> base == 0)
            &&& lanes.len() == if hit { self.count as int } else { done }
            &&& hit ==> lanes == cached.unwrap() && self.bits <= 64
            &&& t.len() == base + (if !hit && shared { done } else { 0int })
            &&& checks.len() == base + (if hit || shared { done } else { 0int })
            &&& forall|i:int| 0 <= i < done ==> {
                let out = #[trigger] lanes[i];
                if hit {
                    checks[i] == (0int,out,WordLimit::Bits(self.bits))
                } else if shared {
                    &&& t[base+i] == (self.projection_node(flag,i), None::<u16>, out)
                    &&& checks[base+i] == (base+i+1,out,WordLimit::Bits(self.width(i)))
                } else { out == flag }
            }
        }

        pub closed spec fn choices(&self, out: &Pair, equal: bool, read: spec_fn(Atom) -> u64,
            lanes: Seq<Atom>) -> bool {
            forall|i:int| 0 <= i < out.count ==> read(#[trigger] lanes[i]) == self.picked(out,read,equal,i)
        }

        pub closed spec fn seed_result(&self, out: &Pair, equal: bool,
            read: spec_fn(Atom) -> u64, flag: Atom) -> bool {
            if out.shared() {
                read(flag) == chosen(*self.left,*self.right,read,equal,self.count as int,false,
                    Atom::Const(1),Atom::Const(0))
            } else { read(flag) == self.picked(out,read,equal,0) }
        }

        proof fn pick_all(&self, out: &Pair, equal: bool, t: Seq<(Node,Option<u16>,Atom)>,
            checks: Seq<(int,Atom,WordLimit)>, lanes: Seq<Atom>, cached: Option<Vec<Atom>>,
            base: int, flag: Atom, read: spec_fn(Atom) -> u64)
            requires self.valid(), out.valid(),
                out.produced(t,checks,lanes,if cached.is_some() { Some(cached.unwrap()@) } else { None },
                    base,flag,out.count as int),
                read(Atom::Const(0)) == 0, read(Atom::Const(1)) == 1, choice_values(t,read),
                cached.is_some() ==> self.choices(out,equal,read,cached.unwrap()@),
                cached.is_none() ==> self.seed_result(out,equal,read,flag),
            ensures self.choices(out,equal,read,lanes),
        {
            assert forall|i:int| 0 <= i < out.count implies
                read(#[trigger] lanes[i]) == self.picked(out,read,equal,i) by {
                if cached.is_none() && out.shared() {
                    projection_equivalent(*self.left,*self.right,read,equal,self.count as int,
                        word_at(*out.left,i),word_at(*out.right,i));
                    assert(read(lanes[i]) == selected_word(t[base+i].0,read));
                }
            }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires 1 <= mode <= 3, phase <= 4,
    ensures ext_equal(r, if phase == 0 { [if mode == 2 { 0u64 } else { 6 },4] }
        else if phase == 1 { if mode == 1 { [5u64,4] } else { [mode,2] } }
        else if phase == 2 { [if mode == 1 { 0u64 } else { 4 },if mode == 3 { 3 } else { 4 }] }
        else { [if phase == 3 && mode == 3 { 5u64 } else { 0 },4] }),
))]
fn output_request(mode: u64, phase: u64) -> [u64;2] {
    generated_body::omega_select_output([mode,phase]).1
}

impl Pair<'_> {
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(host).coherent(), old(host).failure().is_none(), self.valid(),
            pos < self.count, 1 <= mode <= 3,
            mode == 2 ==> pos < old(lanes).len(),
        ensures final(host).coherent(), final(host).pinned() == old(host).pinned(),
            final(host).failure() == match r { Ok(_) => None, Err(e) => Some(e) },
            r.is_ok() ==> {
                let old_nodes = old(host).bindings();
                let old_checks = old(host).limits();
                let nodes = final(host).bindings();
                let word = if mode == 1 { flag } else if mode == 2 { old(lanes)@[pos as int] }
                           else { nodes.last().2 };
                &&& nodes == if mode == 3 {
                    old_nodes.push((self.projection_node(flag,pos as int), None,word))
                } else { old_nodes }
                &&& final(host).limits() == if mode != 1 {
                    old_checks.push((nodes.len() as int,word,WordLimit::Bits(self.width(pos as int))))
                } else { old_checks }
                &&& final(lanes)@ == if mode != 2 { old(lanes)@.push(word) } else { old(lanes)@ }
            },
    ))]
    fn output_lane<H: WordHost>(
        &self, lanes: &mut Vec<Atom>, pos: usize, mode: u64, flag: Atom, host: &mut H,
    ) -> Result<(),String> {
        let mut word = flag;
        #[cfg(verus_keep_ghost)]
        let projection: Ghost<Node> = verus_exec_expr!(Ghost(self.projection_node(flag,pos as int)));
        let mut phase = 1;
        loop {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                1 <= phase, phase <= 4,
                verus_proof_expr!(phase == 2 ==> mode != 1),
                verus_proof_expr!(phase == 3 ==> mode == 3),
                verus_proof_expr!(host.coherent() && host.pinned() == old(host).pinned() && host.failure().is_none()),
                verus_proof_expr!(if phase >= 2 && mode == 3 {
                    host.bindings() == old(host).bindings().push((projection@,None,word))
                } else { host.bindings() == old(host).bindings() }),
                verus_proof_expr!(mode == 1 ==> word == flag),
                verus_proof_expr!(phase >= 2 && mode == 2 ==> word == old(lanes)@[pos as int]),
                verus_proof_expr!(host.limits() == if phase >= 3 && mode != 1 {
                    old(host).limits().push((host.bindings().len() as int,word,WordLimit::Bits(self.width(pos as int))))
                } else { old(host).limits() }),
                verus_proof_expr!(lanes@ == if phase == 4 && mode != 2 {
                    old(lanes)@.push(word)
                } else { old(lanes)@ }),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases(4-phase);
            let [action,next] = output_request(mode,phase);
            match action {
                0 => return Ok(()),
                2 => word = lanes[pos],
                3 => {
                    let (a,b) = self.at(pos);
                    word = host.bind(result_node(flag,a,b),None)?;
                }
                4 => {
                    let width = live_width(self.left.reg,self.bits,self.count,pos);
                    host.check(word,WordLimit::Bits(width))?;
                }
                5 => lanes.push(word),
                _ => unreachable!(),
            }
            phase = next;
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(host).coherent(), self.valid(), old(host).failure().is_none(),
            mode == 2 || mode == (if self.shared() { 3int } else { 1int }),
            mode != 2 ==> old(lanes).len() == 0,
            mode == 2 ==> old(lanes).len() == self.count && self.bits <= 64
                && old(host).bindings().len() == 0,
            old(host).limits().len() == old(host).bindings().len(),
        ensures final(host).coherent(), final(host).pinned() == old(host).pinned(),
            match r {
            Err(e) => final(host).failure() == Some(e),
            Ok(()) => {
                let n = old(host).bindings().len() as int;
                &&& final(host).failure().is_none()
                &&& final(lanes).len() == self.count
                &&& final(host).bindings().take(n) == old(host).bindings()
                &&& final(host).limits().take(n) == old(host).limits()
                &&& self.produced(final(host).bindings(),final(host).limits(),final(lanes)@,
                    (if mode == 2 { Some(old(lanes)@) } else { None }),n,flag,self.count as int)
            },
        },
    ))]
    fn outputs<H: WordHost>(&self, lanes: &mut Vec<Atom>, mode: u64, flag: Atom, host: &mut H)
        -> Result<(),String>
    {
        let mut done = 0usize;
        loop {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                verus_proof_expr!(host.coherent() && host.pinned() == old(host).pinned()),
                verus_proof_expr!(self.valid() && host.failure().is_none() && done <= self.count),
                verus_proof_expr!(old(host).limits().len() == old(host).bindings().len()),
                verus_proof_expr!(mode == 2 || mode == (if self.shared() { 3int } else { 1int })),
                verus_proof_expr!(mode == 1 ==> self.count == 1),
                verus_proof_expr!(host.bindings().take(old(host).bindings().len() as int) == old(host).bindings()),
                verus_proof_expr!(host.limits().take(old(host).limits().len() as int) == old(host).limits()),
                verus_proof_expr!(self.produced(host.bindings(),host.limits(),lanes@,
                    (if mode == 2 { Some(old(lanes)@) } else { None }),
                    old(host).bindings().len() as int,flag,done as int)),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases((verus_proof_expr!(self.count - done + 1),));
            let Some((pos,_,_,next)) = node_step(0,done,self.count,0) else { return Ok(()); };
            self.output_lane(lanes,pos,mode,flag,host)?;
            #[cfg(verus_keep_ghost)]
            proof! {
                let n = old(host).bindings().len() as int;
                assert(ext_equal(host.bindings().take(n),old(host).bindings()));
                assert(ext_equal(host.limits().take(n),old(host).limits()));
            }
            done = next;
        }
    }
}

impl Pair<'_> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(host).coherent(), self.valid(), out.valid(), old(host).failure().is_none(),
            old(host).bindings().len() == 0, old(host).limits().len() == 0,
            cached.is_some() ==> cached.unwrap().len() == out.count && out.bits <= 64,
        ensures final(host).coherent(), final(host).pinned() == old(host).pinned(),
            match r {
            Err(e) => final(host).failure() == Some(e),
            Ok(v) => {
                let t = final(host).bindings();
                let checks = final(host).limits();
                let base = if cached.is_some() { 0int } else { 2*self.count - ((!equal) as int) };
                let width = if out.shared() { 64u16 } else { out.bits };
                &&& final(host).failure().is_none()
                &&& v.reg == out.left.reg && v.bits == out.bits && v.lanes.len() == out.count
                &&& checked_choices(t.take(base),checks.take(base),width)
                &&& t.len() == base + (if cached.is_none() && out.shared() { out.count as int } else { 0int })
                &&& checks.len() == base + (if cached.is_some() || out.shared() { out.count as int } else { 0int })
                &&& forall|i:int| 0 <= i < out.count && (cached.is_some() || out.shared()) ==>
                    #[trigger] checks[base+i] == (if cached.is_some() { 0int } else { base+i+1 },
                        v.lanes@[i],WordLimit::Bits(out.width(i)))
                &&& forall|read:spec_fn(Atom) -> u64| #[trigger] choice_values(t,read)
                    && read(Atom::Const(0)) == 0 && read(Atom::Const(1)) == 1
                    && (cached.is_some() ==> self.choices(out,equal,read,cached.unwrap()@))
                    ==> self.choices(out,equal,read,v.lanes@)
            },
        },
    ))]
    pub(crate) fn choose<H: WordHost>(&self, equal: bool, out: &Pair,
        cached: Option<Vec<Atom>>, host: &mut H) -> Result<Value,String>
    {
        let (a,b) = out.at(0);
        let ty = Type { reg: out.left.reg, bits: out.bits, slots: out.count };
        let (on,off,action,width) = select_seed(ty,a,b,cached.is_some());
        let [request,_] = output_request(action,0);
        let flag = if request == 6 { self.predicate(equal,on,off,width,host)? } else { Atom::Const(0) };
        #[cfg(verus_keep_ghost)]
        let before: Ghost<(Seq<(Node,Option<u16>,Atom)>,Option<Vec<Atom>>)> =
            verus_exec_expr!(Ghost((host.bindings(),cached)));
        let mut lanes = match cached {
            Some(words) => words,
            None => Vec::with_capacity(out.count),
        };
        out.outputs(&mut lanes,action,flag,host)?;
        let result = Value { reg:ty.reg, bits:ty.bits, lanes };
        #[cfg(verus_keep_ghost)]
        proof! {
            let (chain,view) = before@;
            let t = host.bindings();
            let base = chain.len() as int;
            assert forall|read:spec_fn(Atom) -> u64| #[trigger] choice_values(t,read)
                && read(Atom::Const(0)) == 0 && read(Atom::Const(1)) == 1
                && (view.is_some() ==> self.choices(out,equal,read,view.unwrap()@))
                implies self.choices(out,equal,read,result.lanes@) by {
                if action != 2 {
                    assert(choice_values(chain,read)) by {
                        assert forall|i:int| 0 <= i < base implies
                            read((#[trigger] chain[i]).2) == selected_word(chain[i].0,read) by {
                            assert(chain[i] == t[i]);
                        }
                    }
                    assert(read(flag) == chosen(*self.left,*self.right,read,equal,
                        self.count as int,false,on,off));
                    whole_choice(*self.left,*self.right,read,equal,self.count as int);
                    assert(self.seed_result(out,equal,read,flag));
                }
                self.pick_all(out,equal,t,host.limits(),result.lanes@,view,base,flag,read);
            }
        }
        Ok(result)
    }
}

// The host supplies the byte at the current position, or padding at EOF.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires pos <= size,
    ensures r.0 == if pos == size { if size == 0 { 0u64 } else { 2 } }
            else if 48 <= c <= 57 && 10 * prefix + c - 48 <= u64::MAX { 1 } else { 0 },
        r.1 == if r.0 == 1 { pos + 1 } else { pos as int },
        r.2 == if r.0 == 1 { 10 * prefix + c - 48 } else { prefix as int },
))]
pub(crate) fn decimal_event(pos: usize, size: usize, prefix: u64, c: u8) -> (u64,usize,u64) {
    let [path, n, digit, last] = generated_tokens::omega_digit_inputs([prefix,c as u64]).1;
    let [action, next, value] = generated_tokens::omega_decimal_token([
        pos as u64, size as u64, prefix, path, n, digit, last,
    ]).1;
    (action, next as usize, value)
}

#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

#[cfg(verus_keep_ghost)]
verus! {
    proof fn decimal_lower_bound(s: Seq<u8>, acc: int, value: int)
        requires acc >= 0, decimal_read(s, acc, value),
        ensures acc <= value,
        decreases s.len(),
    {
        if s.len() > 0 {
            decimal_lower_bound(s.drop_first(), 10 * acc + s[0] - 48, value);
        }
    }
}

/// Read one nonempty token. Leading zeroes are legal in source literals.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures forall|v: u64| (r == Some(v)) ==
        (s.len() > 0 && #[trigger] decimal_read(s@, 0, v as int)),
))]
pub fn read_decimal(s: &[u8]) -> Option<u64> {
    let (mut i, mut acc) = (0usize, 0u64);
    #[cfg(verus_keep_ghost)]
    proof! { vstd::assert_seqs_equal!(s@.subrange(0, s@.len() as int), s@); }
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            i <= s.len(),
            verus_proof_expr!(forall|v: u64| #[trigger] decimal_read(s@, 0, v as int)
                == decimal_read(s@.subrange(i as int, s@.len() as int), acc as int, v as int)),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((s.len() - i,));
        let byte = decl_byte(s,i) as u8;
        let (action, next, value) = decimal_event(i, s.len(), acc, byte);
        if action == 2 { return Some(value); }
        #[cfg(verus_keep_ghost)]
        proof! {
            if i < s.len() {
                let rest = s@.subrange(i as int, s@.len() as int);
                assert(rest[0] == byte);
                vstd::assert_seqs_equal!(rest.drop_first(), s@.subrange(i + 1, s@.len() as int));
            }
        }
        if action == 0 {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|v: u64| s.len() > 0 && #[trigger] decimal_read(s@, 0, v as int)
                    implies false by {
                    let rest = s@.subrange(i as int, s@.len() as int);
                    decimal_lower_bound(rest.drop_first(), 10 * acc + byte - 48, v as int);
                }
            }
            return None;
        }
        acc = value;
        i = next;
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn names_width(s: Seq<u8>, binding: Option<(&[u8], u64)>) -> bool {
        binding.is_some() && s == binding.unwrap().0@
    }

    pub open spec fn argument_value(s: Seq<u8>, binding: Option<(&[u8], u64)>) -> Option<u64> {
        if names_width(s, binding) { Some(binding.unwrap().1) }
        else if s.len() > 0 && (exists|v: u64| #[trigger] decimal_read(s, 0, v as int)) {
            Some(choose|v: u64| #[trigger] decimal_read(s, 0, v as int))
        } else { None }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires stage <= 2,
    ensures
        r[0] == if stage == 0 { if available { 3int } else { 4 } }
            else if stage == 1 { if hit { 2 } else { 4 } }
            else if hit { 1 } else { 0 },
        r[1] == if r[0] == 1 || r[0] == 2 { value } else { 0u64 },
))]
pub(crate) fn number_request(stage: u64, available: bool, hit: bool, value: u64) -> [u64; 2] {
    generated_decl::omega_number([stage, available as u64, hit as u64, value]).1
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r[0] <= 2, (r[0] == 2) == names_width(s@,binding),
        (r[0] != 0) == argument_value(s@,binding).is_some(),
        r[0] != 0 ==> r[1] == argument_value(s@,binding).unwrap(),
))]
fn number_source(s: &[u8], binding: Option<(&[u8], u64)>) -> [u64;2] {
    let mut stage = 0;
    let mut hit = false;
    let mut value = 0;
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            stage <= 2,
            verus_proof_expr!(stage == 1 ==> binding.is_some() && hit == names_width(s@,binding)
                && value == binding.unwrap().1),
            verus_proof_expr!(stage == 2 ==> !names_width(s@,binding)
                && hit == argument_value(s@,binding).is_some()
                && (hit ==> value == argument_value(s@,binding).unwrap())),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases(2-stage);
        let result = number_request(stage,binding.is_some(),hit,value);
        match result[0] {
            3 => {
                let (name,bound) = binding.unwrap();
                hit = same_name(s,Some(name));
                value = bound;
            },
            4 => {
                let number = read_decimal(s);
                #[cfg(verus_keep_ghost)]
                proof! { if let Some(n) = number { assert(decimal_read(s@,0,n as int)); } }
                hit = number.is_some();
                value = number.unwrap_or(0);
            },
            _ => return result,
        }
        stage = resolution(false,result[0]);
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == argument_value(s@, binding),
))]
fn number_argument(s: &[u8], binding: Option<(&[u8], u64)>) -> Option<u64> {
    let [source, value] = number_source(s, binding);
    if source == 0 { None } else { Some(value) }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TypeError { Eof, Malformed, Identifier, Shadow, Literal, Extent }

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TypeUse<'a> { Alias(&'a str), Builtin(Type) }

#[derive(Debug)]
pub(crate) enum SignatureError<'a> {
    Witness(&'a str, InputError),
    Mark(u64, &'a str),
    Identifier(&'a str),
    Shadow(&'a str),
    Type(TypeError),
    Unknown,
    Duplicate,
    Continuation,
    Receipt,
}

// The same phase supplies the next host operation, cursor effect and
// successor for each of the two header readers.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires phase <= 3,
    ensures r[0] == if full {
        if phase == 0 { 1int } else if phase == 1 { 2 } else if phase == 2 { 5 } else { 6 }
    } else { if phase == 0 { 3int } else if phase == 1 { 4 } else { 6 } },
        r[1] == if r[0] == 1 || r[0] == 5 { 1int }
            else if r[0] == 4 && !given { 2 } else { 3 },
        r[2] == if r[0] == 6 { phase as int } else { phase+1 },
))]
pub(crate) fn header_route(full: bool, phase: u64, given: bool) -> [u64;3] {
    generated_validation::omega_header_route([full as u64,phase,given as u64]).1
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires before <= 4096,
    ensures r == if effect == 1 { before+1 == after }
        else if effect == 2 { before == after } else { before < after },
))]
fn header_moved(effect: u64, before: usize, after: usize) -> bool {
    generated_procedure::omega_move_accept([effect,before as u64,after as u64]).1[0] == 1
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == (phase == (if full { 3int } else { 2 }) && first && second
        && body == (if full { 12int } else { 0 })),
))]
fn header_done(full: bool, phase: u64, first: bool, second: bool, body: u64) -> bool {
    generated_validation::omega_header_done([
        full as u64,phase,first as u64,second as u64,body,
    ]).1[0] == 1
}

pub(crate) struct Opening<'a> {
    pub name: &'a str,
    pub input: Inputs<'a>,
    pub open: u64,
    pub same: bool,
}

#[cfg(verus_keep_ghost)]
verus! {
    type InputComplete<'a,'r> = spec_fn(&'r Inputs<'a>,Cursor<'a>,Cursor<'a>) -> bool;
    type SignatureComplete<'a,'r> = spec_fn(&'r Signature<'a>,Cursor<'a>) -> bool;
    type SignatureAligned<'a,'r> = spec_fn(&'r Signature<'a>,&'r Symbols<Value>) -> bool;
}

impl<'a> Cursor<'a> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires marked_types(*old(self)), types.checked_types(),
        ensures r.is_ok() ==> {
            let h = r.unwrap();
            let s = h.input.sig;
            &&& suffix_of(*old(self),*final(self)) && marked_types(*final(self))
            &&& old(self).tokens.len() > 0 && well_named(old(self).tokens[0],binding)
            &&& h.name == old(self).tokens[0].raw && h.open == 12
            &&& 1 <= s.params.len() == s.names.len() && h.input.symbols.readable()
            &&& input_type(s.output)
            &&& forall|k:int| 0 <= k < s.params.len() ==> input_type(#[trigger] s.params@[k])
            &&& h.same == (s.params.len() == 1 && s.params[0] == s.output)
            &&& exists|from: Cursor<'a>, to: Cursor<'a>| {
                &&& suffix_of(*old(self),from) && from.position == old(self).position + 1
                &&& #[trigger] h.input.complete(from,to,binding,*types,initial)
                &&& to.tokens.len() > 0 && to.tokens[0].body == 33
                &&& suffix_of(to,*final(self)) && final(self).position == to.position + 1
            }
        },
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
    pub(crate) fn opening(&mut self, types: &Symbols<Type>, binding: Option<(&[u8],u64)>,
        initial: bool) -> Result<Opening<'a>,HeaderError<'a>>
    {
        let mut phase = 0;
        let mut name = "";
        let mut named = false;
        let mut input: Option<Inputs<'a>> = None;
        let (mut same,mut open) = (false,0);
        #[cfg(verus_keep_ghost)]
        let mut from: Ghost<Cursor<'a>> = verus_exec_expr!(Ghost(*self));
        #[cfg(verus_keep_ghost)]
        let mut to: Ghost<Cursor<'a>> = verus_exec_expr!(Ghost(*self));
        #[cfg(verus_keep_ghost)]
        let complete: Ghost<InputComplete<'a,'_>> = verus_exec_expr!(Ghost(|i:&Inputs<'a>,a:Cursor<'a>,b:Cursor<'a>|
            i.complete(a,b,binding,*types,initial)));
        loop {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                phase <= 3,
                verus_proof_expr!(marked_types(*old(self)) && types.checked_types()
                    && marked_types(*self) && suffix_of(*old(self),*self)),
                verus_proof_expr!(named == (phase >= 1)),
                verus_proof_expr!(phase == 0 ==> *self == *old(self) && input.is_none()),
                verus_proof_expr!(phase >= 1 ==> old(self).tokens.len() > 0
                    && well_named(old(self).tokens[0],binding) && name == old(self).tokens[0].raw
                    && suffix_of(*old(self),from@) && from@.position == old(self).position+1),
                verus_proof_expr!(phase == 1 ==> *self == from@ && input.is_none()),
                verus_proof_expr!(phase >= 2 ==> match &input {
                    Some(i) => complete@(i,from@,to@)
                        && suffix_of(*old(self),to@) && suffix_of(to@,*self),
                    None => false,
                }),
                verus_proof_expr!(phase == 2 ==> *self == to@),
                verus_proof_expr!(phase == 3 ==> to@.tokens.len() > 0 && to@.tokens[0].body == 33
                    && self.position == to@.position+1 && open == 12
                    && match &input {
                        Some(i) => same == (i.sig.params.len() == 1 && i.sig.params[0] == i.sig.output),
                        None => false,
                    }),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases(3-phase);
            let [action,effect,next] = header_route(true,phase,false);
            let before = self.position;
            #[cfg(verus_keep_ghost)]
            let at: Ghost<Cursor<'a>> = verus_exec_expr!(Ghost(*self));
            // A fixed header has exactly three advancing operations.
            if action != 6 && next <= phase {
                return Err(HeaderError::Signature(SignatureError::Receipt));
            }
            match action {
                1 => {
                    name = match self.binder(binding) {
                        Ok(raw) => raw,
                        Err(e) => return Err(HeaderError::Signature(e)),
                    };
                    named = true;
                    #[cfg(verus_keep_ghost)]
                    { from = verus_exec_expr!(Ghost(*self)); }
                },
                2 => {
                    input = Some(match self.read_inputs(types,binding,initial) {
                        Ok(value) => value,
                        Err(e) => return Err(HeaderError::Signature(e)),
                    });
                    #[cfg(verus_keep_ghost)]
                    { to = verus_exec_expr!(Ghost(*self)); }
                },
                5 => {
                    let Some(inputs) = input.as_ref() else {
                        return Err(HeaderError::Signature(SignatureError::Receipt));
                    };
                    let s = &inputs.sig;
                    let first = s.params[0];
                    let out = s.output;
                    let (_, [equal,mark,body]) = generated_body::omega_opening([
                        s.params.len() as u64,first.reg as u64,first.slots as u64,first.bits as u64,
                        out.reg as u64,out.slots as u64,out.bits as u64,
                    ]);
                    if self.take(1,Slot::Body(mark)).is_err() { return Err(HeaderError::Body(mark)); }
                    same = equal == 1;
                    open = body;
                },
                6 => {
                    if !header_done(true,phase,named,input.is_some(),open) {
                        return Err(HeaderError::Signature(SignatureError::Receipt));
                    }
                    let header = Opening { name, input: input.unwrap(), open, same };
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        assert(exists|a: Cursor<'a>, b: Cursor<'a>| {
                            &&& suffix_of(*old(self),a) && a.position == old(self).position+1
                            &&& #[trigger] header.input.complete(a,b,binding,*types,initial)
                            &&& b.tokens.len() > 0 && b.tokens[0].body == 33
                            &&& suffix_of(b,*self) && self.position == b.position+1
                        }) by { assert(header.input.complete(from@,to@,binding,*types,initial)); }
                        let t = header.input.symbols;
                        let params = header.input.sig.params@;
                        assert forall|i:int| 0 <= i < t.values.len() implies
                            (#[trigger] t.values@[i]).lanes.len() > 0 && t.values@[i].bits <= 4096 by {
                            assert(input_type(params[i]));
                            assert(input_row(params,i,t.values@[i],true));
                        }
                        assert(t.readable());
                    }
                    return Ok(header);
                },
                _ => return Err(HeaderError::Signature(SignatureError::Receipt)),
            }
            #[cfg(verus_keep_ghost)]
            proof! { type_suffix(*old(self),at@,*self); }
            if !header_moved(effect,before,self.position) {
                return Err(HeaderError::Signature(SignatureError::Receipt));
            }
            phase = next;
        }
    }
}

pub(crate) struct Inputs<'a> {
    pub sig: Signature<'a>,
    pub symbols: Symbols<Value>,
    pub count: usize,
    pub witness: Vec<u64>,
    pub implicit: Vec<(usize,u8)>,
}

pub(crate) struct Signature<'a> {
    pub names: Vec<&'a str>,
    pub params: Vec<Type>,
    pub output: Type,
    pub pair: bool,
    pub given: bool,
    pub used: bool,
}

#[cfg(verus_keep_ghost)]
verus! {

    pub open spec fn marked_types(c: Cursor<'_>) -> bool {
        &&& c.position + c.tokens.len() <= 4096
        &&& forall|i:int| 0 <= i < c.tokens.len() ==> #[trigger] c.tokens[i].operand <= 20
    }

    proof fn type_suffix(a: Cursor<'_>, b: Cursor<'_>, c: Cursor<'_>)
        requires marked_types(a), suffix_of(a,b), suffix_of(b,c),
        ensures suffix_of(a,c), marked_types(c),
    {
        assert(ext_equal(c.tokens@, a.tokens@.skip(c.position - a.position)));
        assert forall|i:int| 0 <= i < c.tokens.len() implies
            #[trigger] c.tokens[i].operand <= 20 by {
            assert(c.tokens[i] == a.tokens[i + c.position - a.position]);
        }
    }

    pub open spec fn field_start(ts: Seq<Token<'_>>, binding: Option<(&[u8],u64)>,
        prior: u64, name: &str) -> bool {
        let i = if prior == 0 { 1int } else { 0int };
        &&& prior <= 1 && ts.len() >= i+2
        &&& prior == 0 ==> ts[0].operand == 1
        &&& well_named(ts[i], binding) && ts[i].raw == name && ts[i+1].operand == 18
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    impl Symbols<Type> {
        pub closed spec fn checked_types(&self) -> bool {
            self.valid() && forall|i:int| 0 <= i < self.values.len() ==> input_type(#[trigger] self.values@[i])
        }

        pub closed spec fn defines(&self, name: Seq<u8>, ty: Type) -> bool {
            exists|i:int| 0 <= i < self.keys.len() && #[trigger] self.keys@[i]@ == name
                && self.values@[i] == ty
        }
    }

    pub open spec fn reads(a: Cursor<'_>, b: Cursor<'_>, binding: Option<(&[u8],u64)>,
        aliases: Symbols<Type>, used: bool, ty: Type, seen: bool) -> bool
    {
        let ts = a.tokens@;
        let n = b.position - a.position;
        &&& suffix_of(a,b) && n > 0 && input_type(ty)
        &&& type_read(ts,binding,used,n,Ok((TypeUse::Builtin(ty),seen)))
            || (ts.len() > 0 && aliases.defines(ts[0].raw.spec_bytes(),ty)
                && type_read(ts,binding,used,n,Ok((TypeUse::Alias(ts[0].raw),seen))))
    }

    pub open spec fn follows(a: Cursor<'_>, b: Cursor<'_>, op: u64) -> bool {
        &&& 1 <= op <= 3 && parameter_action(a.tokens@,true) == op
        &&& suffix_of(a,b) && b.position - a.position == if op == 3 { 5int } else { op as int }
    }

    pub open spec fn field_edge(a: Cursor<'_>, b: Cursor<'_>, c: Cursor<'_>,
        binding: Option<(&[u8],u64)>, aliases: Symbols<Type>, count: nat, name: &str,
        used: bool, ty: Type, seen: bool) -> bool
    {
        let prior = if count == 1 { 0u64 } else { 1u64 };
        &&& field_start(a.tokens@,binding,prior,name)
        &&& suffix_of(a,b) && b.position - a.position == if prior == 0 { 3int } else { 2 }
        &&& reads(b,c,binding,aliases,used,ty,seen)
    }

    // Read backwards through the actual field boundaries to the opening '('.
    #[verifier::opaque]
    pub open spec fn signature_prefix<'a>(start: Cursor<'a>, end: Cursor<'a>,
        binding: Option<(&[u8],u64)>, aliases: &Symbols<Type>,
        initial: bool, seen: bool, names: Seq<&'a str>, params: Seq<Type>, action: u64) -> bool
        decreases params.len()
    {
        if params.len() == 0 {
            names.len() == 0 && action == 0 && start == end && initial == seen
        } else {
            names.len() == params.len() && exists|a:Cursor<'a>,b:Cursor<'a>,c:Cursor<'a>,used:bool| {
                let prior = if params.len() == 1 { 0u64 } else { 1u64 };
                &&& signature_prefix(start,a,binding,aliases,initial,used,
                    names.drop_last(),params.drop_last(),prior)
                &&& #[trigger] field_edge(a,b,c,binding,*aliases,params.len(),names.last(),used,params.last(),seen)
                &&& follows(c,end,action)
            }
        }
    }

    proof fn extend_signature<'a>(start: Cursor<'a>, a: Cursor<'a>, b: Cursor<'a>, c: Cursor<'a>,
        end: Cursor<'a>, binding: Option<(&[u8],u64)>, aliases: Symbols<Type>,
        initial: bool, used: bool, seen: bool, names: Seq<&'a str>, params: Seq<Type>,
        name: &'a str, ty: Type, prior: u64, action: u64)
        requires
            names.len() == params.len(), prior == (if names.len() == 0 { 0int } else { 1 }),
            signature_prefix(start,a,binding,&aliases,initial,used,names,params,prior),
            field_start(a.tokens@,binding,prior,name),
            suffix_of(a,b), b.position - a.position == (if prior == 0 { 3int } else { 2 }),
            reads(b,c,binding,aliases,used,ty,seen), follows(c,end,action),
        ensures signature_prefix(start,end,binding,&aliases,initial,seen,
            names.push(name),params.push(ty),action),
    {
        reveal(signature_prefix);
        assert(ext_equal(names.push(name).drop_last(),names));
        assert(ext_equal(params.push(ty).drop_last(),params));
        assert(field_edge(a,b,c,binding,aliases,params.push(ty).len(),names.push(name).last(),used,params.push(ty).last(),seen));
        reveal_with_fuel(signature_prefix, 2);
    }

    impl<'a> Inputs<'a> {
        pub(crate) closed spec fn complete(&self, start: Cursor<'a>, end: Cursor<'a>,
            binding: Option<(&[u8],u64)>, aliases: Symbols<Type>, initial: bool) -> bool
        {
            let s = self.sig;
            let t = self.symbols;
            &&& suffix_of(start,end) && marked_types(end) && input_type(s.output)
            &&& exists|split:Cursor<'a>| {
                &&& #[trigger] s.complete(start,split,binding,aliases,initial)
                &&& input_list(split,end,s.names@,s.params@,s.given,binding,self.witness@,self.implicit@)
                &&& !s.given ==> split.position == end.position && split.tokens@ == end.tokens@
            }
            &&& 1 <= s.names.len() == s.params.len() == t.values.len() <= 4096
            &&& t.valid() && self.count == parameter_base(s.params@,s.params.len() as int)
            &&& self.witness.len() == if s.given { self.count as int } else { 0int }
            &&& t.formal_rows(s.names@,s.params@,true)
        }
    }

    impl Symbols<Value> {
        proof fn append_formal(&self, prior: Symbols<Value>, names: Seq<&str>, params: Seq<Type>,
            name: &str, ty: Type)
            requires
                prior.formal_rows(names,params,false), input_type(ty),
                names.len() == params.len() == prior.values.len() == prior.keys.len(),
                self.keys.len() == self.values.len() == params.len()+1,
                self.keys@.drop_last() == prior.keys@, self.values@.drop_last() == prior.values@,
                self.keys@.last()@ == name.spec_bytes(),
                self.values@.last().reg == ty.reg, self.values@.last().bits == ty.bits,
                self.values@.last().lanes.len() == 0,
            ensures self.formal_rows(names.push(name),params.push(ty),false),
        {
            let ps = params.push(ty);
            let ns = names.push(name);
            reveal(Symbols::<_>::formal_rows);
            assert(ps.len() == params.len() + 1);
            assert(self.formal_rows(ns,ps,false)) by {
                assert forall|i:int| 0 <= i < ps.len() implies {
                    &&& input_type(#[trigger] ps[i])
                    &&& self.keys@[i]@ == ns[i].spec_bytes()
                    &&& input_row(ps,i,self.values@[i],false)
                } by {
                    if i < params.len() {
                        assert(ps[i] == params[i]);
                        assert(ns[i] == names[i]);
                        assert(self.keys@[i] == prior.keys@[i]);
                        assert(self.values@[i] == prior.values@[i]);
                        assert(input_row(params,i,prior.values@[i],false));
                    } else {
                        assert(i == params.len());
                        assert(ps[i] == ty && ns[i] == name);
                        assert(self.keys@[i] == self.keys@.last());
                        assert(self.values@[i] == self.values@.last());
                        assert(self.keys@[i]@ == name.spec_bytes());
                        assert(self.values@[i].lanes.len() == 0);
                    }
                }
            }
        }

        pub closed spec fn formal_rows(&self, names: Seq<&str>, params: Seq<Type>, ready: bool) -> bool {
            forall|i:int| 0 <= i < params.len() ==> input_type(#[trigger] params[i])
                && self.keys@[i]@ == names[i].spec_bytes()
                && input_row(params,i,self.values@[i],ready)
        }
    }


    proof fn finish_signature<'a>(s: Signature<'a>, start: Cursor<'a>, a: Cursor<'a>,
        b: Cursor<'a>, end: Cursor<'a>, binding: Option<(&[u8],u64)>, aliases: Symbols<Type>,
        initial: bool, used: bool)
        requires signature_prefix(start,a,binding,&aliases,initial,used,s.names@,s.params@,
                if s.pair { 3u64 } else { 2u64 }),
            reads(a,b,binding,aliases,used,s.output,s.used),
            witness_entry(b.tokens@,s.pair) == Ok(s.given),
            suffix_of(b,end), end.position - b.position == s.pair as int + 2 * s.given as int,
        ensures s.complete(start,end,binding,aliases,initial),
    {
        reveal(Signature::complete);
    }

    impl<'a> Signature<'a> {
        spec fn aligned(&self, table: Symbols<Value>) -> bool {
            &&& 1 <= self.names.len() == self.params.len() == table.values.len() <= 4096
            &&& table.valid()
            &&& table.formal_rows(self.names@,self.params@,false)
        }

        #[verifier::opaque]
        pub(crate) closed spec fn complete(&self, start: Cursor<'a>, end: Cursor<'a>,
            binding: Option<(&[u8],u64)>, aliases: Symbols<Type>, initial: bool) -> bool
        {
            exists|a:Cursor<'a>,b:Cursor<'a>,used:bool| {
                &&& signature_prefix(start,a,binding,&aliases,initial,used,self.names@,self.params@,
                    if self.pair { 3u64 } else { 2u64 })
                &&& #[trigger] reads(a,b,binding,aliases,used,self.output,self.used)
                &&& witness_entry(b.tokens@,self.pair) == Ok(self.given)
                &&& suffix_of(b,end) && end.position - b.position == self.pair as int + 2 * self.given as int
            }
        }
    }
}

impl Symbols<Value> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).valid(), input_type(ty), old(names).len() == old(params).len() == old(self).values.len(),
            old(self).formal_rows(old(names)@,old(params)@,false),
        ensures
            r ==> final(self).valid(),
            r ==> final(names)@ == old(names)@.push(name),
            r ==> final(params)@ == old(params)@.push(ty),
            r ==> final(names)@.drop_last() == old(names)@,
            r ==> final(params)@.drop_last() == old(params)@,
            r ==> final(self).values.len() == final(params).len(),
            r ==> final(self).formal_rows(final(names)@,final(params)@,false),
    ))]
    fn formal<'a>(&mut self, names: &mut Vec<&'a str>, params: &mut Vec<Type>, name: &'a str, ty: Type) -> bool {
        let mut key = Vec::new();
        key.extend_from_slice(name.as_bytes());
        #[cfg(verus_keep_ghost)]
        proof! { assert(ext_equal(key@,name.spec_bytes())); }
        let value = Value { reg: ty.reg, bits: ty.bits, lanes: Vec::with_capacity(ty.slots) };
        if self.bind(key, value).is_none() { return false; }
        params.push(ty);
        names.push(name);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(ext_equal(names@.drop_last(),old(names)@));
            assert(ext_equal(params@.drop_last(),old(params)@));
            assert(ext_equal(self.keys@.drop_last(),old(self).keys@));
            assert(ext_equal(self.values@.drop_last(),old(self).values@));
            self.append_formal(*old(self),old(names)@,old(params)@,name,ty);
        }
        true
    }
}

impl Symbols<Type> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.checked_types(),
        ensures r.is_some() == self.contains(name.spec_bytes()),
            r.is_some() ==> input_type(r.unwrap()) && self.defines(name.spec_bytes(),r.unwrap()),
    ))]
    fn alias(&self, name: &str) -> Option<Type> {
        let ty = self.get(name)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            let s = name.spec_bytes();
            let i = choose|i:int| 0 <= i < self.keys.len() && self.keys@[i]@ == s;
            assert(*ty == self.values@[i]);
        }
        Some(*ty)
    }
}

#[derive(Clone, Copy)]
enum Field<'a> { Parameter(&'a str), Output { at: usize, open: usize, pair: bool } }

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires first <= 1, id <= 4,
    ensures {
        let bad_open = first == 1 && start != 1;
        &&& r.0 == if bad_open { if start == 21 { 8int } else { 0 } }
            else if id == 4 { 6 } else if id == 3 { 1 }
            else if id == 2 { 2 } else if id == 0 { 3 }
            else if after == 21 { 7 } else if after == 18 { 5 } else { 4 }
        &&& r.1 == if r.0 == 6 { first as int } else if r.0 == 7 { first + 1 } else { 0 }
    },
))]
fn field_request(first: u64, start: u64, id: u64, after: u64) -> (u64,usize) {
    let [action,slot] = generated_decl::omega_field([first,start,id,after]).1;
    (action,slot as usize)
}

impl<'a> Cursor<'a> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires marked_types(*old(self)), prior <= 3,
        ensures
            r.is_err() ==> *old(self) == *final(self),
            r.is_ok() ==> suffix_of(*old(self), *final(self)) && marked_types(*final(self)),
            match r {
                Ok(Field::Parameter(name)) => field_start(old(self).tokens@,binding,prior,name)
                    && final(self).position == old(self).position + (if prior == 0 { 3int } else { 2 }),
                Ok(Field::Output { at,open,pair }) =>
                    prior >= 2 && at == prior - 2 && open == at+1 && pair == (prior == 3)
                    && *old(self) == *final(self),
                _ => prior <= 1,
            },
    ))]
    fn field(&mut self, prior: u64, binding: Option<(&[u8],u64)>)
        -> Result<Field<'a>,SignatureError<'a>>
    {
        let ts = self.tokens;
        let [pair,offset,second,span] = generated_statement::omega_signature_window([prior]).1;
        let (i,j) = (offset as usize,second as usize);
        if span == 0 { return Ok(Field::Output { at: i, open: j, pair: pair == 1 }); }
        let (mut open,mut id,mut after) = (21,4,21);
        let mut name = "";
        loop {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                verus_proof_expr!(*self == *old(self) && ts == self.tokens && marked_types(*self)),
                offset <= 1, prior <= 1, id <= 4,
                verus_proof_expr!(offset == (if prior == 0 {1int} else {0})
                    && span == (if prior == 0 {3int} else {2}) && second == offset+1 && j == second),
                verus_proof_expr!(open != 21 ==> open == head_mark(ts@,0)),
                verus_proof_expr!(id != 4 ==> (offset == 0 || open == 1)
                    && if offset >= ts.len() { id == 3 && name == "" } else {
                        let t = ts[offset as int];
                        name == t.raw && id == if names_width(t.raw.spec_bytes(),binding) { 2u64 }
                            else if well_named(t,binding) { 1 } else { 0 }
                    }),
                verus_proof_expr!(after != 21 ==> id == 1 && after == head_mark(ts@,offset+1)),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases(verus_proof_expr!((open == 21) as int
                + (id == 4) as int + (after == 21) as int));
            let (action,slot) = field_request(offset,open,id,after);
            match action {
                8 => open = read_mark(ts,slot,2),
                6 => {
                    let (status,raw) = binding_at(ts,slot,binding);
                    id = status;
                    name = raw;
                },
                7 => after = read_mark(ts,slot,2),
                0 => return Err(SignatureError::Mark(layout(0),source_spelling(ts,0))),
                1 => return Err(SignatureError::Type(TypeError::Eof)),
                2 => return Err(SignatureError::Shadow(name)),
                3 => return Err(SignatureError::Identifier(name)),
                4 => return Err(SignatureError::Mark(layout(1),source_spelling(ts,j))),
                5 => {
                    self.take(span as usize,Slot::Span).unwrap();
                    #[cfg(verus_keep_ghost)]
                    proof! { type_suffix(*old(self),*old(self),*self); }
                    return Ok(Field::Parameter(name));
                },
                _ => unreachable!(),
            }
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn type_result(form: TypeForm, a: Seq<u8>, b: Seq<u8>,
        binding: Option<(&[u8], u64)>, used: bool, r: Result<(usize, Type, bool), TypeError>) -> bool
    {
        let reg = matches!(form, TypeForm::Register | TypeForm::SizedRegister);
        let length = if reg { argument_value(a, binding) } else { Some(1u64) };
        let bits = match form {
            TypeForm::Natural => argument_value(a, binding),
            TypeForm::SizedRegister => argument_value(b, binding),
            _ => Some(64u64),
        };
        let seen = used || (form == TypeForm::Natural && names_width(a, binding))
            || (form == TypeForm::SizedRegister && names_width(b, binding));
        if length.is_none() || bits.is_none() { r == Err(TypeError::Literal) }
        else {
            let n = length.unwrap() as int;
            let w = bits.unwrap() as int;
            if n < 1 || n > 64 || w < 1 || w > (if reg { 64int } else { 4096int }) {
                r == Err(TypeError::Extent)
            } else {
                let t = r.unwrap().1;
                r.is_ok() && r.unwrap().2 == seen && t.reg == reg && t.bits == w
                    && r.unwrap().0 == (if form == TypeForm::U64 { 1int }
                        else if form == TypeForm::SizedRegister { 6 } else { 4 })
                    && (if reg { t.slots == n } else { 64 * (t.slots - 1) < w <= 64 * t.slots })
            }
        }
    }
}

// Number origin zero means a failed read, not a parsed zero.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires at < ts.len(),
    ensures r[0] <= 2, type_number_reply(ts@,at as int,binding,r),
))]
fn number_at(ts: &[Token<'_>], at: usize, binding: Option<(&[u8], u64)>) -> [u64; 2] {
    number_source(ts[at].raw.as_bytes(), binding)
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn type_arg(ts: Seq<Token<'_>>, i: int) -> Seq<u8> {
        if 0 <= i < ts.len() { ts[i].raw.spec_bytes() } else { Seq::empty() }
    }

    pub open spec fn source_form(ts: Seq<Token<'_>>) -> TypeForm {
        parsed_form(type_arg(ts, 0), false,
            if ts.len() > 1 { ts[1].operand } else { 0 },
            if ts.len() > 3 { ts[3].operand } else { 0 },
            if ts.len() > 5 { ts[5].operand } else { 0 })
    }

    pub open spec fn type_number_reply(ts: Seq<Token<'_>>, at: int, binding: Option<(&[u8],u64)>,
        r: [u64;2]) -> bool {
        let text = type_arg(ts,at);
        let n = argument_value(text,binding);
        &&& (r[0] != 0) == n.is_some()
        &&& n.is_some() ==> r[1] == n.unwrap()
        &&& (r[0] == 2) == names_width(text,binding)
    }

    pub(crate) open spec fn type_grammar(head: u64, stage: u64, mark: u64) -> u64 {
        if head < 2 { (head + 1) as u64 }
        else if stage == 0 { 6 }
        else if stage == 1 { if mark == 9 { 6 } else { 0 } }
        else if stage == 2 {
            if mark == 10 { (head + 1) as u64 }
            else if head == 3 && mark == 8 { 6 } else { 0 }
        } else { if mark == 10 { 5 } else { 0 } }
    }

    pub(crate) open spec fn type_event(form: u64, name: u64, len: u64, bits: u64) -> u64 {
        if form == 6 { 10 }
        else if form == 0 { 0 }
        else if form == 1 {
            if name == 3 { 7 } else if name == 0 { 3 } else { name }
        } else if form >= 4 && len == 3 { 8 }
        else if form >= 4 && len == 0 { 4 }
        else if form == 3 || form == 5 {
            if bits == 3 { 9 } else if bits == 0 { 4 } else { 5 }
        } else { 5 }
    }

    pub open spec fn type_read(ts: Seq<Token<'_>>, binding: Option<(&[u8], u64)>,
        used: bool, span: int, r: Result<(TypeUse<'_>, bool), TypeError>) -> bool {
        let form = source_form(ts);
        if ts.len() == 0 { r == Err(TypeError::Eof) }
        else if form == TypeForm::Invalid { r == Err(TypeError::Malformed) }
        else if form == TypeForm::Alias {
            if names_width(ts[0].raw.spec_bytes(), binding) { r == Err(TypeError::Shadow) }
            else if ts[0].kind != 1 || ts[0].operand == 14 { r == Err(TypeError::Identifier) }
            else { span == 1 && r == Ok((TypeUse::Alias(ts[0].raw), used)) }
        } else {
            let a = type_arg(ts, 2);
            let b = type_arg(ts, 4);
            match r {
                Ok((TypeUse::Builtin(t), seen)) =>
                    type_result(form, a, b, binding, used, Ok((span as usize, t, seen))),
                Err(e) => type_result(form, a, b, binding, used, Err(e)),
                _ => false,
            }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires head <= 3, stage <= 3, name <= 3, len <= 3, bits <= 3,
    ensures ({
        let grammar = type_grammar(head,stage,mark);
        let action = type_event(grammar,name,len,bits);
        let form = if grammar == 6 { 0u64 } else { grammar };
        &&& r[0] == action
        &&& r[1] == if action == 10 { if stage == 0 { 1u64 } else if stage == 1 { 3 } else { 5 } }
            else if action == 8 { 2 } else if action == 9 { if form == 3 { 2 } else { 4 } } else { 0 }
        &&& r[2] == if action == 10 { stage + 1 } else { 0int }
        &&& r[3] == form
        &&& r[4] == if form <= 2 { 1u64 } else if form <= 4 { 4 } else { 6 }
    }),
))]
pub(crate) fn type_reference(head: u64, stage: u64, mark: u64, name: u64, len: u64, bits: u64) -> [u64;5] {
    generated_layout::omega_type_reference([head,stage,mark,name,len,bits]).1
}

impl<'a> Cursor<'a> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).position + old(self).tokens.len() <= 4096,
            old(self).tokens.len() > 0 ==> old(self).tokens[0].operand <= 20,
        ensures
            type_read(old(self).tokens@, binding, used, final(self).position - old(self).position, r),
            r.is_err() ==> *final(self) == *old(self),
            r.is_ok() ==> {
                let n = final(self).position - old(self).position;
                &&& 1 <= n <= old(self).tokens.len()
                &&& final(self).tokens@ == old(self).tokens@.skip(n)
            },
    ))]
    pub fn read_type(&mut self, binding: Option<(&[u8], u64)>, used: bool)
        -> Result<(TypeUse<'a>, bool), TypeError>
    {
        let ts = self.tokens;
        let Some(head) = source_item(ts,0,false) else {
            return Err(TypeError::Eof);
        };
        let word = head.raw;
        let head = type_head(word.as_bytes());
        let (mut stage, mut mark, mut name) = (0u64,0u64,3u64);
        let (mut length, mut width) = ([3u64,0u64],[3u64,0u64]);
        loop {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                verus_proof_expr!(*self == *old(self) && ts == self.tokens && word == ts[0].raw),
                verus_proof_expr!(0 < ts.len() && self.position + ts.len() <= 4096 && ts[0].operand <= 20),
                head <= 3, stage <= 3, name <= 3,
                verus_proof_expr!(length[0] <= 3 && width[0] <= 3),
                verus_proof_expr!(head == builtin_mark(word.spec_bytes())),
                verus_proof_expr!(stage > 0 ==> head >= 2),
                verus_proof_expr!(stage == 1 ==> mark == head_mark(ts@,1)),
                verus_proof_expr!(stage >= 2 ==> head_mark(ts@,1) == 9),
                verus_proof_expr!(stage == 2 ==> mark == head_mark(ts@,3)),
                verus_proof_expr!(stage == 3 ==> head == 3 && head_mark(ts@,3) == 8 && mark == head_mark(ts@,5)),
                verus_proof_expr!(name < 3 ==> name == if names_width(word.spec_bytes(),binding) { 2u64 }
                    else if ts[0].kind == 1 && ts[0].operand != 14 { 1u64 } else { 0u64 }),
                verus_proof_expr!(length[0] < 3 ==> type_number_reply(ts@,2,binding,length)),
                verus_proof_expr!(width[0] < 3 ==> type_number_reply(ts@,if head == 2 { 2 } else { 4 },binding,width)),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases((3-stage,
                verus_proof_expr!((name == 3) as int + (length[0] == 3) as int + (width[0] == 3) as int)));
            let [action,at,next,form,_span] = type_reference(head,stage,mark,name,length[0],width[0]);
            #[cfg(verus_keep_ghost)]
            proof! {
                if action != 10 {
                    assert(form == source_form(ts@) as u64) by {
                        if stage == 0 {} else if stage == 1 {} else if stage == 2 {} else {}
                    }
                    assert(form >= 3 ==> _span <= ts.len());
                }
            }
            match action {
                7 => {
                    #[cfg(verus_keep_ghost)]
                    proof! { assert(at == 0); }
                    name = binding_at(ts,at as usize,binding).0;
                }
                8 => length = number_at(ts,at as usize,binding),
                9 => width = number_at(ts,at as usize,binding),
                10 => {
                    mark = read_mark(ts,at as usize,2);
                    stage = next;
                }
                0 => return Err(TypeError::Malformed),
                2 => return Err(TypeError::Shadow),
                3 => return Err(TypeError::Identifier),
                4 => return Err(TypeError::Literal),
                1 | 5 => {
                    let [slots,bits,tag,seen,commit,span] =
                        generated_layout::omega_type_storage([form,length[1],width[0],width[1],used as u64]).1;
                    let item = match commit {
                        1 => TypeUse::Alias(word),
                        5 => TypeUse::Builtin(Type { reg: tag == 1, slots: slots as usize, bits: bits as u16 }),
                        _ => return Err(TypeError::Extent),
                    };
                    self.take(span as usize,Slot::Span).unwrap();
                    return Ok((item,seen == 1));
                }
                _ => unreachable!(),
            }
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires marked_types(*old(self)), types.checked_types(),
        ensures r.is_ok() ==> marked_types(*final(self))
            && reads(*old(self),*final(self),binding,*types,used,r.unwrap().0,r.unwrap().1),
    ))]
    pub(crate) fn resolved_type(&mut self, types: &Symbols<Type>, binding: Option<(&[u8],u64)>, used: bool)
        -> Result<(Type,bool),SignatureError<'a>>
    {
        let (item,seen) = match self.read_type(binding,used) {
            Ok(pair) => pair,
            Err(e) => return Err(SignatureError::Type(e)),
        };
        let ty = match item {
            TypeUse::Builtin(ty) => ty,
            TypeUse::Alias(name) => types.alias(name).ok_or(SignatureError::Unknown)?,
        };
        #[cfg(verus_keep_ghost)]
        proof! { type_suffix(*old(self), *old(self), *self); }
        Ok((ty,seen))
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires prior <= 3, phase <= 3, reply <= 4,
    ensures r[0] == if phase == 0 { 1int } else if phase == 1 { 2 }
        else if phase == 2 { if prior <= 1 { 3int } else { 4 } }
        else if reply == 0 { 6 } else if reply == 4 { 7 } else { 5 },
        r[1] == if r[0] <= 3 { phase + 1 } else { phase as int },
))]
fn signature_row(prior: u64, phase: u64, reply: u64) -> [u64;2] {
    generated_validation::omega_signature_row([prior,phase,reply]).1
}

enum SignatureRow {
    Parameter { next: u64, seen: bool },
    Output { ty: Type, pair: bool, given: bool, seen: bool },
}

#[cfg(verus_keep_ghost)]
verus! {
    type SignatureTypeRead<'a> = spec_fn(Cursor<'a>,Cursor<'a>,Type,bool) -> bool;

    spec fn parameter_row<'a>(before: Cursor<'a>, end: Cursor<'a>, binding: Option<(&[u8],u64)>,
        types: Symbols<Type>, prior: u64, used: bool, seen: bool, next: u64,
        old_names: Seq<&'a str>, new_names: Seq<&'a str>, old_params: Seq<Type>, new_params: Seq<Type>) -> bool
    {
        &&& 1 <= next <= 3 && prior <= 1 && end.position > before.position
        &&& new_names.len() == old_names.len()+1 && new_params.len() == old_params.len()+1
        &&& new_names.drop_last() == old_names && new_params.drop_last() == old_params
        &&& exists|a:Cursor<'a>,b:Cursor<'a>| {
            &&& #[trigger] reads(a,b,binding,types,used,new_params.last(),seen)
            &&& field_start(before.tokens@,binding,prior,new_names.last())
            &&& suffix_of(before,a)
            &&& a.position == before.position + (if prior == 0 {3int} else {2})
            &&& follows(b,end,next)
        }
    }

    spec fn output_row<'a>(before: Cursor<'a>, end: Cursor<'a>, binding: Option<(&[u8],u64)>,
        types: Symbols<Type>, prior: u64, used: bool, seen: bool, ty: Type, pair: bool, given: bool) -> bool
    {
        &&& prior == (if pair {3int} else {2})
        &&& input_type(ty)
        &&& exists|b:Cursor<'a>| {
            &&& #[trigger] reads(before,b,binding,types,used,ty,seen)
            &&& witness_entry(b.tokens@,pair) == Ok(given)
            &&& suffix_of(b,end)
            &&& end.position == b.position + pair as int + 2 * given as int
        }
    }
}

impl<'a> Cursor<'a> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires marked_types(*old(self)), types.checked_types(), prior <= 3,
            old(table).valid(), old(names).len() == old(params).len() == old(table).values.len() <= old(self).position,
            old(table).formal_rows(old(names)@,old(params)@,false),
        ensures r.is_ok() ==> marked_types(*final(self)) && suffix_of(*old(self),*final(self)),
            r.is_ok() ==> final(table).valid() && final(table).formal_rows(final(names)@,final(params)@,false),
            r.is_ok() ==> final(names).len() == final(params).len() == final(table).values.len() <= final(self).position,
            match r {
                Ok(SignatureRow::Parameter { next,seen }) => parameter_row(*old(self),*final(self),binding,*types,
                    prior,used,seen,next,old(names)@,final(names)@,old(params)@,final(params)@),
                Ok(SignatureRow::Output { ty,pair,given,seen }) => output_row(*old(self),*final(self),binding,*types,
                    prior,used,seen,ty,pair,given) && final(names)@ == old(names)@ && final(params)@ == old(params)@,
                Err(_) => true,
            },
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn read_signature_row(&mut self, types: &Symbols<Type>, table: &mut Symbols<Value>,
        binding: Option<(&[u8],u64)>, used: bool, prior: u64,
        names: &mut Vec<&'a str>, params: &mut Vec<Type>,
    ) -> Result<SignatureRow,SignatureError<'a>> {
        let mut phase = 0;
        let mut reply = 0;
        let mut field = None;
        let mut typed: Option<(Type,bool)> = None;
        #[cfg(verus_keep_ghost)]
        let mut start: Ghost<Cursor<'a>> = verus_exec_expr!(Ghost(*self));
        #[cfg(verus_keep_ghost)]
        let mut tail: Ghost<Cursor<'a>> = verus_exec_expr!(Ghost(*self));
        #[cfg(verus_keep_ghost)]
        let read: Ghost<SignatureTypeRead<'a>> = verus_exec_expr!(Ghost(|a:Cursor<'a>,b:Cursor<'a>,t:Type,s:bool|
            reads(a,b,binding,*types,used,t,s)));
        loop {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                phase <= 3, reply <= 4, prior <= 3,
                verus_proof_expr!(marked_types(*old(self)) && marked_types(*self) && types.checked_types()
                    && suffix_of(*old(self),*self)),
                verus_proof_expr!((phase <= 2 || 1 <= reply <= 3) ==>
                    table.valid() && table.formal_rows(names@,params@,false)
                    && names.len() == params.len() == table.values.len() <= self.position),
                verus_proof_expr!(phase <= 2 ==> names@ == old(names)@ && params@ == old(params)@),
                verus_proof_expr!(phase == 0 ==> *self == *old(self)),
                verus_proof_expr!(phase >= 1 ==> match field {
                    Some(Field::Parameter(name)) => prior <= 1
                        && field_start(old(self).tokens@,binding,prior,name)
                        && suffix_of(*old(self),start@)
                        && start@.position == old(self).position + (if prior == 0 {3int} else {2}),
                    Some(Field::Output { at,open,pair }) => prior >= 2 && at == prior-2
                        && open == at+1 && pair == (prior == 3) && start@ == *old(self),
                    _ => false,
                }),
                verus_proof_expr!(phase == 1 ==> *self == start@),
                verus_proof_expr!(phase >= 2 ==> typed.is_some()
                    && input_type(typed.unwrap().0)
                    && read@(start@,tail@,typed.unwrap().0,typed.unwrap().1)
                    && suffix_of(start@,tail@) && tail@.position > start@.position),
                verus_proof_expr!(phase == 2 ==> *self == tail@),
                verus_proof_expr!(phase == 3 ==> prior <= 1 && match field {
                    Some(Field::Parameter(name)) => {
                        &&& 1 <= reply <= 3 ==> follows(tail@,*self,reply)
                            && names@ == old(names)@.push(name)
                            && params@ == old(params)@.push(typed.unwrap().0)
                    },
                    _ => false,
                }),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases(3-phase);
            let [action,next] = signature_row(prior,phase,reply);
            if action <= 3 && next <= phase { return Err(SignatureError::Receipt); }
            match action {
                1 => {
                    field = Some(self.field(prior,binding)?);
                    #[cfg(verus_keep_ghost)]
                    { start = verus_exec_expr!(Ghost(*self)); }
                },
                2 => {
                    typed = Some(self.resolved_type(types,binding,used)?);
                    #[cfg(verus_keep_ghost)]
                    {
                        proof! { type_suffix(*old(self),start@,*self); }
                        tail = verus_exec_expr!(Ghost(*self));
                    }
                },
                3 => {
                    let Some(Field::Parameter(name)) = field else { return Err(SignatureError::Receipt); };
                    let Some((ty,_)) = typed else { return Err(SignatureError::Receipt); };
                    let fresh = table.formal(names,params,name,ty);
                    reply = self.after_parameter(fresh);
                    #[cfg(verus_keep_ghost)]
                    proof! { type_suffix(*old(self),tail@,*self); }
                },
                4 => {
                    let Some(Field::Output { at,open,pair }) = field else { return Err(SignatureError::Receipt); };
                    let Some((ty,seen)) = typed else { return Err(SignatureError::Receipt); };
                    let given = match self.after_result(at,open) {
                        Ok(given) => given,
                        Err((mark,i)) => return Err(SignatureError::Mark(mark,source_spelling(self.tokens,i))),
                    };
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        type_suffix(*old(self),tail@,*self);
                        assert(prior == (if pair {3int} else {2}));
                        assert(marked_types(*self) && suffix_of(*old(self),*self));
                        assert(table.valid() && table.formal_rows(names@,params@,false));
                        assert(input_type(ty) && names@ == old(names)@ && params@ == old(params)@);
                        assert(exists|b:Cursor<'a>| {
                            &&& #[trigger] reads(*old(self),b,binding,*types,used,ty,seen)
                            &&& witness_entry(b.tokens@,pair) == Ok(given)
                            &&& suffix_of(b,*self) && self.position == b.position + pair as int + 2 * given as int
                        }) by { assert(read@(start@,tail@,ty,seen)); }
                        assert(output_row(*old(self),*self,binding,*types,prior,used,seen,ty,pair,given));
                    }
                    return Ok(SignatureRow::Output { ty,pair,given,seen });
                },
                5 => {
                    let Some((_,seen)) = typed else { return Err(SignatureError::Receipt); };
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        assert(self.position > old(self).position);
                        assert(ext_equal(names@.drop_last(),old(names)@));
                        assert(ext_equal(params@.drop_last(),old(params)@));
                        assert(exists|a:Cursor<'a>,b:Cursor<'a>| {
                            &&& #[trigger] reads(a,b,binding,*types,used,params@.last(),seen)
                            &&& field_start(old(self).tokens@,binding,prior,names@.last())
                            &&& suffix_of(*old(self),a)
                            &&& a.position == old(self).position + (if prior == 0 {3int} else {2})
                            &&& follows(b,*self,reply)
                        }) by { assert(read@(start@,tail@,params@.last(),seen)); }
                        assert(parameter_row(*old(self),*self,binding,*types,prior,used,seen,reply,
                            old(names)@,names@,old(params)@,params@));
                    }
                    return Ok(SignatureRow::Parameter { next:reply, seen });
                },
                6 => return Err(SignatureError::Continuation),
                7 => return Err(SignatureError::Duplicate),
                _ => return Err(SignatureError::Receipt),
            }
            phase = next;
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires marked_types(*old(self)), types.checked_types(),
            old(table).valid(), old(table).values.len() == 0,
        ensures r.is_ok() ==> {
            let s = r.unwrap();
            &&& suffix_of(*old(self),*final(self)) && marked_types(*final(self))
            &&& s.complete(*old(self), *final(self), binding, *types, initial)
            &&& s.aligned(*final(table)) && input_type(s.output)
        },
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn read_signature(&mut self, types: &Symbols<Type>, table: &mut Symbols<Value>,
        binding: Option<(&[u8],u64)>, initial: bool) -> Result<Signature<'a>,SignatureError<'a>>
    {
        let mut names: Vec<&str> = Vec::new();
        let mut params: Vec<Type> = Vec::new();
        let mut used = initial;
        let mut prior = 0;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(signature_prefix(*self,*self,binding,types,initial,initial,names@,params@,0)) by {
                reveal(signature_prefix);
            }
        }
        loop {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                verus_proof_expr!(marked_types(*old(self)) && marked_types(*self) && suffix_of(*old(self),*self)),
                verus_proof_expr!(names.len() == params.len() == table.values.len() <= self.position),
                verus_proof_expr!(types.checked_types() && table.valid()),
                verus_proof_expr!((names.len() == 0 && prior == 0) || (names.len() > 0 && 1 <= prior <= 3)),
                verus_proof_expr!(signature_prefix(*old(self),*self,binding,types,initial,used,names@,params@,prior)),
                verus_proof_expr!(table.formal_rows(names@,params@,false)),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases(self.tokens.len());
            #[cfg(verus_keep_ghost)]
            let before = *self;
            let row = self.read_signature_row(types,table,binding,used,prior,&mut names,&mut params)?;
            match row {
                SignatureRow::Parameter { next,seen } => {
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        let name = names@.last();
                        let ty = params@.last();
                        let (start,tail) = choose|a:Cursor<'a>,b:Cursor<'a>| {
                            &&& #[trigger] reads(a,b,binding,*types,used,ty,seen)
                            &&& field_start(before.tokens@,binding,prior,name)
                            &&& suffix_of(before,a)
                            &&& a.position == before.position + (if prior == 0 {3int} else {2})
                            &&& follows(b,*self,next)
                        };
                        type_suffix(*old(self),before,*self);
                        assert(signature_prefix(*old(self),*self,binding,types,initial,seen,names@,params@,next)) by {
                            extend_signature(*old(self),before,start,tail,*self,binding,*types,
                                initial,used,seen,names@.drop_last(),params@.drop_last(),name,ty,prior,next);
                            assert(ext_equal(names@,names@.drop_last().push(name)));
                            assert(ext_equal(params@,params@.drop_last().push(ty)));
                        }
                    }
                    used = seen;
                    prior = next;
                }
                SignatureRow::Output { ty,pair,given,seen } => {
                    let sig = Signature { names, params, output: ty, pair, given, used: seen };
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        let tail = choose|b:Cursor<'a>| {
                            &&& #[trigger] reads(before,b,binding,*types,used,ty,seen)
                            &&& witness_entry(b.tokens@,pair) == Ok(given)
                            &&& suffix_of(b,*self) && self.position == b.position + pair as int + 2 * given as int
                        };
                        finish_signature(sig,*old(self),before,tail,*self,binding,*types,initial,used);
                        assert(table.valid());
                        assert(1 <= sig.names.len() == sig.params.len() == table.values.len() <= 4096);
                        assert(table.formal_rows(sig.names@,sig.params@,false));
                        assert(sig.aligned(*table));
                        assert(suffix_of(*old(self),*self));
                        assert(marked_types(*self));
                    }
                    return Ok(sig);
                }
            }
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires marked_types(*old(self)), types.checked_types(),
        ensures r.is_ok() ==> r.unwrap().complete(*old(self),*final(self),binding,*types,initial),
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
    pub(crate) fn read_inputs(&mut self, types: &Symbols<Type>, binding: Option<(&[u8],u64)>, initial: bool)
        -> Result<Inputs<'a>,SignatureError<'a>>
    {
        let mut symbols = symbols();
        let mut signature: Option<Signature<'a>> = None;
        let mut witness = Vec::new();
        let mut implicit = Vec::new();
        let (mut count,mut phase,mut given,mut assigned) = (0,0,false,false);
        #[cfg(verus_keep_ghost)]
        let mut split: Ghost<Cursor<'a>> = verus_exec_expr!(Ghost(*self));
        #[cfg(verus_keep_ghost)]
        let origin: Ghost<Cursor<'a>> = verus_exec_expr!(Ghost(*self));
        #[cfg(verus_keep_ghost)]
        let complete: Ghost<SignatureComplete<'a,'_>> = verus_exec_expr!(Ghost(|s:&Signature<'a>,at:Cursor<'a>|
            s.complete(origin@,at,binding,*types,initial)));
        #[cfg(verus_keep_ghost)]
        let aligned: Ghost<SignatureAligned<'a,'_>> = verus_exec_expr!(Ghost(|s:&Signature<'a>,table:&Symbols<Value>| s.aligned(*table)));
        loop {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                phase <= 2,
                verus_proof_expr!(marked_types(*old(self)) && types.checked_types()
                    && marked_types(*self) && suffix_of(*old(self),*self)),
                verus_proof_expr!(symbols.valid()),
                verus_proof_expr!(assigned == (phase == 2)),
                verus_proof_expr!(phase == 0 ==> signature.is_none() && !given
                    && *self == *old(self) && symbols.values.len() == 0),
                verus_proof_expr!(phase >= 1 ==> match &signature {
                    Some(s) => s.given == given && complete@(s,split@)
                        && input_type(s.output) && suffix_of(*old(self),split@)
                        && suffix_of(split@,*self),
                    None => false,
                }),
                verus_proof_expr!(phase == 1 ==> match &signature {
                    Some(s) => *self == split@ && aligned@(s,&symbols),
                    None => false,
                }),
                verus_proof_expr!(phase <= 1 ==> witness.len() == 0 && implicit.len() == 0),
                verus_proof_expr!(phase == 2 ==> match &signature {
                    Some(s) => symbols.formal_rows(s.names@,s.params@,true)
                        && 1 <= s.names.len() == s.params.len() == symbols.values.len() <= 4096
                        && input_list(split@,*self,s.names@,s.params@,given,binding,witness@,implicit@)
                        && (!given ==> split@.position == self.position && split@.tokens@ == self.tokens@)
                        && witness.len() == (if given { count as int } else { 0int })
                        && count == parameter_base(s.params@,s.params.len() as int),
                    None => false,
                }),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases(2-phase);
            let [action,effect,next] = header_route(false,phase,given);
            let before = self.position;
            #[cfg(verus_keep_ghost)]
            let at: Ghost<Cursor<'a>> = verus_exec_expr!(Ghost(*self));
            if action != 6 && next <= phase { return Err(SignatureError::Receipt); }
            match action {
                3 => {
                    let sig = self.read_signature(types,&mut symbols,binding,initial)?;
                    given = sig.given;
                    signature = Some(sig);
                    #[cfg(verus_keep_ghost)]
                    { split = verus_exec_expr!(Ghost(*self)); }
                },
                4 => {
                    let Some(sig) = signature.as_ref() else {
                        return Err(SignatureError::Receipt);
                    };
                    #[cfg(verus_keep_ghost)]
                    let prior: Ghost<Symbols<Value>> = verus_exec_expr!(Ghost(symbols));
                    count = match self.bind_inputs(&sig.params,&sig.names,given,binding,
                        &mut symbols.values,&mut witness,&mut implicit) {
                        Ok(n) => n,
                        Err((i,e)) => {
                            let name = source_item(&sig.names,i,false).copied().unwrap_or("");
                            return Err(SignatureError::Witness(name,e));
                        }
                    };
                    assigned = true;
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        symbols.same_index(prior@);
                        assert forall|i:int| 0 <= i < sig.params@.len() implies input_type(#[trigger] sig.params@[i])
                            && symbols.keys@[i]@ == sig.names@[i].spec_bytes()
                            && input_row(sig.params@,i,symbols.values@[i],true) by {
                                assert(input_row(sig.params@,i,symbols.values@[i],true));
                        }
                        assert(symbols.formal_rows(sig.names@,sig.params@,true));
                        assert(input_list(split@,*self,sig.names@,sig.params@,given,binding,witness@,implicit@));
                    }
                },
                6 => {
                    if !header_done(false,phase,signature.is_some(),assigned,0) {
                        return Err(SignatureError::Receipt);
                    }
                    let inputs = Inputs { sig: signature.unwrap(), symbols, count, witness, implicit };
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        let s = inputs.sig;
                        assert(s.complete(*old(self),split@,binding,*types,initial));
                        assert(input_list(split@,*self,s.names@,s.params@,s.given,binding,inputs.witness@,inputs.implicit@));
                        assert(!s.given ==> split@.position == self.position && split@.tokens@ == self.tokens@);
                        assert(inputs.complete(*old(self),*self,binding,*types,initial));
                    }
                    return Ok(inputs);
                },
                _ => return Err(SignatureError::Receipt),
            }
            #[cfg(verus_keep_ghost)]
            proof! { type_suffix(*old(self),at@,*self); }
            if !header_moved(effect,before,self.position) {
                return Err(SignatureError::Receipt);
            }
            phase = next;
        }
    }
}

#[cfg(test)]
mod statement_tests {
    use super::*;
    use crate::front::{Messages, lex};

    #[test]
    fn pair_receipts_preserve_errors_and_reject_stale_stages() {
        for count in 2..=4 {
            for pos in 0..=2 {
                let expected_action = match (count,pos) {
                    (4,0) => Some(1),
                    (2,0) | (4,1) => Some(2),
                    _ => None,
                };
                for action in 0..=3 {
                    for error in 0..=3 {
                        let matches = Some(action) == expected_action;
                        let success = if matches { [action,action,0] } else { [3,pos,0] };
                        let failure = if matches { [0,pos,error] } else { [3,pos,0] };
                        assert_eq!(expression_receipt(count,pos,action,false,error),success);
                        assert_eq!(expression_receipt(count,pos,action,true,error),failure);
                    }
                }
            }
        }
    }

    #[test]
    fn source_requests_resolve_the_actual_token_or_nothing() {
        let tokens = lex("let sample=17;").unwrap();
        let bytes = [0,1,127,128,255];
        for count in 0..=bytes.len() {
            let source = &bytes[..count];
            for slot in (0..=bytes.len()+1).chain([usize::MAX]) {
                assert_eq!(decl_byte(source,slot),source.get(slot).copied().unwrap_or(0) as u64);
            }
        }
        for count in 0..=tokens.len() {
            let ts = &tokens[..count];
            for slot in (0..=tokens.len()+1).chain([usize::MAX]) {
                for one_based in [false,true] {
                    let expected = if one_based {
                        slot.checked_sub(1).and_then(|i| ts.get(i))
                    } else {
                        ts.get(slot)
                    };
                    let actual = source_item(ts,slot,one_based);
                    assert_eq!(actual.map(|t| t.raw),expected.map(|t| t.raw));
                    assert_eq!(token_mark(actual,1),expected.map_or(0,|t| t.body));
                    assert_eq!(token_mark(actual,2),expected.map_or(0,|t| t.operand));
                    assert_eq!(token_mark(actual,3),expected.map_or(0,|t| t.header));
                }
            }
        }
    }

    #[test]
    fn incomplete_local_never_enters_the_scope() {
        let types = symbols();
        let env = EvalScope {
            types: &types, binding: None, pair: false, width: 64, prior: None, mode: 0,
        };
        let mut names = symbols();
        let mut host = node_store((Messages, 0));
        let mut used = false;
        for (source, expected) in [
            ("let prior=1;", None),
            ("let next=prior}", Some(("}", false))),
            ("let prior=prior}", Some(("}", true))),
            ("let next=prior;", None),
        ] {
            let tokens = lex(source).unwrap();
            let mut at = Cursor { tokens: &tokens, position: 0 };
            let result = at.read_statement(
                &mut names, &mut host, &mut used, statement(tokens[0].body, 0), env,
            );
            match expected {
                None => assert!(matches!(result, Ok(None)), "{source}"),
                Some((raw, false)) => {
                    assert!(matches!(result, Err(StatementError::Mark(3, got)) if got == raw));
                    assert!(names.get("next").is_none());
                    assert_eq!(at.tokens[0].raw, raw);
                }
                Some((raw, true)) => {
                    assert!(matches!(result, Err(StatementError::Reassignment)));
                    assert_eq!(at.tokens[0].raw, raw);
                }
            }
            assert_eq!(names.get("prior").unwrap().lanes, [Atom::Const(1)]);
        }
        assert_eq!(names.get("next").unwrap().lanes, [Atom::Const(1)]);
    }

    #[test]
    fn failed_block_restores_its_entry_scope() {
        let types = symbols();
        let env = EvalScope {
            types: &types, binding: None, pair: false, width: 64, prior: None, mode: 0,
        };
        let read = ReadPlan { calls: true, mode: 0, detached: false, views: false };
        let mut names = symbols();
        names.bind(b"z".to_vec(), Value { reg: false, bits: 64, lanes: vec![Atom::Param(0)] });
        names.bind(b"a".to_vec(), Value { reg: false, bits: 64, lanes: vec![Atom::Param(1)] });
        let original = names.order.clone();
        for (source, ok) in [
            ("let b=z; return b}", false),
            ("let b=z; let m=a; return m;}", true),
            ("let b=z; let m=missing; return m;}", false),
            ("let b=z; let b=b}", false),
            ("return a;}", true),
        ] {
            let tokens = lex(source).unwrap();
            let mut at = Cursor { tokens: &tokens, position: 0 };
            let mut host = node_store((Messages, 2));
            let result = at.read_block(&mut names, &mut host, &mut false, 0, read, env);
            assert_eq!(result.is_ok(), ok, "{source}");
            assert_eq!(names.order, original, "{source}");
            assert_eq!(names.get("z").unwrap().lanes, [Atom::Param(0)]);
            assert_eq!(names.get("a").unwrap().lanes, [Atom::Param(1)]);
            assert!(names.get("b").is_none() && names.get("m").is_none());
        }
    }
}

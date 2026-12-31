//! Typed SSA, exact node identities and operands shared by both halves of the compiler.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[path = "generated_word.rs"]
pub mod generated_word;
#[path = "generated_validation.rs"]
pub(crate) mod generated_validation;
#[path = "generated_rewrite.rs"]
pub(crate) mod generated_rewrite;
#[path = "generated_body.rs"]
pub mod generated_body;
#[path = "generated_operand.rs"]
pub mod generated_operand;
#[path = "generated_wiring.rs"]
pub(crate) mod generated_wiring;
#[path = "generated_ssa.rs"]
pub(crate) mod generated_ssa;
#[path = "generated_proof_bits.rs"]
pub mod generated_proof_bits;
#[path = "generated_terminal.rs"]
pub(crate) mod generated_terminal;
#[path = "generated_text.rs"]
pub mod generated_text;
use super::syntax::lexer::generated_tokens;
#[path = "generated_expr.rs"]
pub(crate) mod generated_expr;

// Shared by literal binding, SSA, validation and output passes.
// An empty suffix never reads or increments.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires first <= pos <= end,
    ensures r.is_none() == (pos == end),
        r.is_some() ==> {
            let (index,id,predicate,next) = r.unwrap();
            &&& index == pos - first
            &&& id == pos
            &&& predicate == (pos < split)
            &&& next == pos + 1
        },
))]
pub(crate) fn node_step(first: usize, pos: usize, end: usize, split: usize)
    -> Option<(usize,usize,bool,usize)>
{
    let [read,index,id,predicate,next] = generated_ssa::omega_node_step([
        first as u64, pos as u64, end as u64, split as u64,
    ]).1;
    if read == 0 { None } else { Some((index as usize,id as usize,predicate == 1,next as usize)) }
}

#[derive(Clone, Copy)]
pub(crate) enum Walk { Forward, Reverse, Roots, Expand, Path = 5, Checks }

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires done <= count,
    ensures r.is_none() == (done == count),
        r.is_some() ==> r.unwrap().0 < count && r.unwrap().1 == done + 1 &&
            (if matches!(walk, Walk::Reverse | Walk::Expand | Walk::Path) {
                r.unwrap().0 + done + 1 == count
            } else { r.unwrap().0 == done }),
))]
pub(crate) fn operand_step(count: usize, done: usize, walk: Walk) -> Option<(usize,usize)> {
    let (_, [_, next, _, pos]) = generated_operand::omega_step([count as u64, done as u64, walk as u64, 0]);
    if next == 0 { None } else { Some((pos as usize, next as usize)) }
}

// Exact keys index both local bounds and the graph of parameter premises.
#[cfg_attr(not(verus_keep_ghost), derive(PartialOrd, Ord))]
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

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures match a {
        Atom::Param(i) => r.0 == 0 && r.1 == i,
        Atom::Const(n) => r.0 == 1 && r.1 == n,
        Atom::Temp(i) => r.0 == 2 && r.1 == i,
    },
))]
pub fn key(a: Atom) -> (u64, u64) {
    match a {
        Atom::Param(i) => (0, i as u64),
        Atom::Const(n) => (1, n),
        Atom::Temp(i) => (2, i as u64),
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    pub type SearchOrder = spec_fn(usize) -> u64;

    pub open spec fn rust_key(a: Atom) -> (int, int) {
        match a {
            Atom::Param(i) => (0, i as int),
            Atom::Const(n) => (1, n as int),
            Atom::Temp(i) => (2, i as int),
        }
    }
}

// The leading words belong to the caller. Every consumer gets all four
// source/value pairs in the order supplied by the SSA node.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires header.len() >= 8,
    ensures
        forall|j:int| 0 <= j < header.len() - 8 ==> #[trigger] r[j] == header[j],
        (r[N - 8] as int, r[N - 7] as int) == rust_key(args[0]),
        (r[N - 6] as int, r[N - 5] as int) == rust_key(args[1]),
        (r[N - 4] as int, r[N - 3] as int) == rust_key(args[2]),
        (r[N - 2] as int, r[N - 1] as int) == rust_key(args[3]),
))]
pub(crate) fn operand_record<const N: usize>(header: [u64; N], args: [Atom; 4]) -> [u64; N] {
    let mut row = header;
    let mut i = 0usize;
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            i <= 4,
            header.len() >= 8,
            verus_proof_expr!(forall|j:int| 0 <= j < N-8 ==> #[trigger] row[j] == header[j]),
            verus_proof_expr!(forall|j:int| 0 <= j < i ==>
                (row[N-8 + 2*j] as int, row[N-7 + 2*j] as int) == rust_key(#[trigger] args[j])),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((4 - i,));
        let [next, slot, a, b] = generated_operand::omega_operand_pair([i as u64]).1;
        if next == 0 { return row; }
        let (source, value) = key(args[slot as usize]);
        row[N - a as usize] = source;
        row[N - b as usize] = value;
        i = next as usize;
    }
}

// Only a temporary with a definition in this prefix can address a table.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == match a {
        Atom::Temp(i) if enabled && i < size => Some(i),
        _ => None,
    },
))]
pub(crate) fn definition_index(a: Atom, enabled: bool, size: usize) -> Option<usize> {
    let (tag, i) = key(a);
    let [read] = generated_rewrite::omega_definition([enabled as u64, tag, i, size as u64]).1;
    if read == 1 { Some(i as usize) } else { None }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == (a == b)))]
pub(crate) fn same_atom(a: Atom, b: Atom) -> bool {
    let ((ta, x), (tb, y)) = (key(a), key(b));
    generated_word::omega_same_key([ta, x, tb, y]).1[0] == 1
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn input_atom(a: Atom, size: usize) -> bool {
        match a { Atom::Param(i) => i < size, _ => false }
    }
}

pub(crate) type Edge = (Atom,Atom);

pub type NodeKey = [u64; 9];

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn relative_order(equal: bool, before: bool, after: bool) -> u64 {
        if equal { 0 } else if before { 1 } else if after { 2 } else { 3 }
    }

    pub open spec fn ordered_query(side: spec_fn(usize) -> u64, end: usize) -> bool {
        forall|i:usize,j:usize| i < j < end ==>
            ((#[trigger] side(j) == 2 ==> #[trigger] side(i) == 2)
            && (side(i) == 1 ==> side(j) == 1))
    }

    #[verifier::prophetic]
    pub open spec fn search_reply<F: Fn(usize) -> u64>(
        compare: F, side: spec_fn(usize) -> u64, end: usize,
    ) -> bool {
        &&& forall|i:usize| i < end ==> #[trigger] compare.requires((i,))
        &&& forall|i:usize,r:u64| i < end && #[trigger] compare.ensures((i,),r)
            ==> r <= 2 && r == side(i)
    }
}

// The three ordered tables lend a row comparator. Omega selects which
// row to request, then closes the interval or keeps the half with the key.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires end <= 4096, ordered_query(side@,end), search_reply(compare,side@,end),
    ensures match r {
        Ok(i) => i < end && (side@)(i) == 0,
        Err(p) => p <= end && (forall|i:usize| i < p ==> #[trigger] (side@)(i) == 2)
            && (forall|i:usize| p <= i < end ==> #[trigger] (side@)(i) == 1),
    },
))]
pub(crate) fn locate_sorted<F: Fn(usize) -> u64 + Copy>(
    end: usize, tail: bool, compare: F,
    #[cfg(verus_keep_ghost)] side: Ghost<SearchOrder>,
) -> Result<usize,usize> {
    let (mut lo,mut hi) = (0usize,end);
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            lo <= hi, hi <= end, end <= 4096,
            verus_proof_expr!(ordered_query(side@,end) && search_reply(compare,side@,end)),
            verus_proof_expr!(forall|i:usize| i < lo ==> #[trigger] (side@)(i) == 2),
            verus_proof_expr!(forall|i:usize| hi <= i < end ==> #[trigger] (side@)(i) == 1),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases(hi-lo);
        let [read, row] = super::delivery::generated_delivery::omega_search_row([
            lo as u64, hi as u64, end as u64, tail as u64, ((lo+hi)/2) as u64,
        ]).1;
        let at = row as usize;
        if read == 0 { return Err(at); }
        let result = compare(at);
        #[cfg(verus_keep_ghost)]
        proof! { assert(result <= 2 && result == (side@)(at)); }
        let [left,right,hit] = super::delivery::generated_delivery::omega_probe([
            lo as u64, row, hi as u64, result,
        ]).1;
        if hit == 1 { return Ok(at); }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|i:usize| i < left implies #[trigger] (side@)(i) == 2 by {
                if lo <= i && i < at { assert((side@)(at) == 2); }
            }
            assert forall|i:usize| right <= i < end implies #[trigger] (side@)(i) == 1 by {
                if at < i && i < hi { assert((side@)(at) == 1); }
            }
        }
        lo = left as usize;
        hi = right as usize;
    }
}

// Action 3 requests the item at the returned position. A reply is
// encoded as one plus the comparison result, with zero for the initial request.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires mode <= 1, reply <= 3, reply == 1 ==> at < usize::MAX,
    ensures
        r.1 == if reply == 1 { at + 1 } else { at as int },
        r.0 == if mode == 1 && a != b { 1int }
            else if reply >= 2 { reply - 1 }
            else if r.1 >= a { if r.1 >= b { 0 } else { 1 } }
            else if r.1 >= b { 2 } else { 3 },
        r.0 == 3 ==> r.1 < a && r.1 < b,
))]
pub(crate) fn prefix_request(mode: u64, a: usize, b: usize, at: usize, reply: u64) -> (u64, usize) {
    let [action, pos] = generated_expr::omega_prefix([
        mode, a as u64, b as u64, at as u64, reply,
    ]).1;
    (action, pos as usize)
}

// Both symbol and node directories use the same ordered scan. Supply the
// actual lengths separately so a zero word cannot impersonate the end.
#[derive(Clone, Copy)]
pub enum OrderInput<'a> { Bytes(&'a [u8]), Words(&'a NodeKey) }

#[cfg(verus_keep_ghost)]
verus! {
    impl<'a> OrderInput<'a> {
        pub open spec fn length(&self) -> int {
            match *self { Self::Bytes(s) => s.len() as int, Self::Words(_) => 9 }
        }

        pub open spec fn item(&self, i: int) -> u64 {
            match *self { Self::Bytes(s) => s[i] as u64, Self::Words(s) => s[i] }
        }
    }
}

impl OrderInput<'_> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == self.length()))]
    fn len(self) -> usize {
        match self { Self::Bytes(s) => s.len(), Self::Words(s) => s.len() }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires i < self.length(),
        ensures r == self.item(i as int),
    ))]
    fn get(self, i: usize) -> u64 {
        match self {
            Self::Bytes(s) => s[i] as u64,
            Self::Words(s) => s[i],
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures ({
        let i = r.1 as int;
        &&& i <= a.length() && i <= b.length() && r.0 <= 2
        &&& forall|k: int| 0 <= k < i ==> #[trigger] a.item(k) == b.item(k)
        &&& r.0 == 0 ==> i == a.length() && i == b.length()
        &&& r.0 == 1 ==> i < b.length() && (i == a.length() || a.item(i) < b.item(i))
        &&& r.0 == 2 ==> i < a.length() && (i == b.length() || b.item(i) < a.item(i))
    }),
))]
pub(crate) fn ordered_prefix(a: OrderInput<'_>, b: OrderInput<'_>) -> (u64,usize) {
    let (m,n) = (a.len(),b.len());
    let (mut action, mut i) = prefix_request(0, m, n, 0, 0);
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            i <= m, i <= n, action <= 3,
            verus_proof_expr!(action == 3 ==> i < m && i < n),
            verus_proof_expr!(action == 0 ==> i == m && i == n),
            verus_proof_expr!(m == a.length() && n == b.length()),
            verus_proof_expr!(forall|k:int| 0 <= k < i ==> #[trigger] a.item(k) == b.item(k)),
            verus_proof_expr!(action == 1 ==> i < n && (i == m || a.item(i as int) < b.item(i as int))),
            verus_proof_expr!(action == 2 ==> i < m && (i == n || b.item(i as int) < a.item(i as int))),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((m-i, verus_proof_expr!(if action == 3 { 1int } else { 0int })));
        if action != 3 { return (action,i); }
        let cmp = generated_terminal::omega_name_order([a.get(i), b.get(i)]).1[0];
        let next = prefix_request(0, m, n, i, cmp + 1);
        action = next.0;
        i = next.1;
    }
}

// Rows follow insertion order. Only the small directory moves on insert.
// A representative can point to an earlier SSA slot, so keep its value
// separate from the row number.
pub struct NodeIndex {
    rows: Vec<(NodeKey, usize)>,
    order: Vec<u16>,
}

pub(crate) struct NodeInsertion {
    key: NodeKey,
    rank: usize,
}

#[cfg(verus_keep_ghost)]
verus! {
    impl NodeInsertion {
        pub(crate) closed spec fn ready(&self, index: &NodeIndex, node: Node) -> bool {
            index.entries().len() < 4096 && node.has_key(self.key)
                && index.gap(self.key,self.rank as int)
        }
    }

    pub open spec fn less_at(a: NodeKey, b: NodeKey, i: int) -> bool {
        0 <= i < 9 && a[i] < b[i] && forall|j: int| 0 <= j < i ==> a[j] == b[j]
    }

    pub open spec fn key_lt(a: NodeKey, b: NodeKey) -> bool {
        exists|i: int| #[trigger] less_at(a,b,i)
    }

    proof fn key_transitive(a: NodeKey, b: NodeKey, c: NodeKey)
        requires key_lt(a,b), key_lt(b,c),
        ensures key_lt(a,c),
    {
        let i = choose|i: int| less_at(a,b,i);
        let j = choose|j: int| less_at(b,c,j);
        if i <= j {
            assert(less_at(a,c,i));
        } else {
            assert(less_at(a,c,j));
        }
    }

    impl NodeIndex {
        pub closed spec fn entries(&self) -> Seq<(NodeKey,usize)> { self.rows@ }
        pub proof fn capacity(&self)
            requires self.valid(),
            ensures self.entries().len() <= 4096,
        {}
        pub closed spec fn at(&self, i: int) -> NodeKey { self.rows@[self.order@[i] as int].0 }
        closed spec fn listed(&self, i: int) -> bool {
            exists|j: int| 0 <= j < self.order.len() && #[trigger] self.order@[j] == i
        }
        pub closed spec fn valid(&self) -> bool {
            &&& self.rows.len() == self.order.len() <= 4096
            &&& forall|i: int| 0 <= i < self.order.len() ==>
                self.order@[i] < self.rows.len()
            &&& forall|i: int| 0 <= i < self.rows.len() ==> self.listed(i)
            &&& forall|i: int, j: int| 0 <= i < j < self.order.len() ==>
                key_lt(#[trigger] self.at(i), #[trigger] self.at(j))
        }

        closed spec fn gap(&self, key: NodeKey, p: int) -> bool {
            &&& 0 <= p <= self.order.len()
            &&& forall|i:int| 0 <= i < p ==> key_lt(self.at(i), key)
            &&& forall|i:int| p <= i < self.order.len() ==> key_lt(key, self.at(i))
        }

        proof fn locate(&self, n: int) -> (p: int)
            requires self.valid(), 0 <= n < self.rows.len(),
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
                assert(key_lt(self.at(i), self.at(i)));
                let k = choose|k:int| less_at(self.at(i),self.at(i),k);
            }
        }

        proof fn absent(&self, key: NodeKey, p: int)
            requires self.valid(), self.gap(key,p),
            ensures forall|i:int| 0 <= i < self.rows.len() ==> self.rows@[i].0 != key,
        {
            assert forall|i:int| 0 <= i < self.rows.len() implies self.rows@[i].0 != key by {
                let j = self.locate(i);
                if self.at(j) == key {
                    assert(key_lt(key,key));
                    let k = choose|k:int| less_at(key,key,k);
                }
            }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r <= 2, (r == 0) == (*a == *b), (r == 1) == key_lt(*a,*b),
        (r == 2) == key_lt(*b,*a),
))]
fn key_order(a: &NodeKey, b: &NodeKey) -> u64 {
    let (cmp,_i) = ordered_prefix(OrderInput::Words(a),OrderInput::Words(b));
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|k:int| 0 <= k < _i implies #[trigger] a[k] == b[k] by {
            assert(OrderInput::Words(a).item(k) == OrderInput::Words(b).item(k));
        }
        if cmp == 0 { assert(ext_equal(*a,*b)); }
        if cmp == 1 { assert(less_at(*a,*b,_i as int)); }
        if cmp == 2 { assert(less_at(*b,*a,_i as int)); }
        assert forall|j:int| less_at(*a,*b,j) implies cmp == 1 by {
            if _i < j { assert(a[_i as int] == b[_i as int]); }
        }
        assert forall|j:int| less_at(*b,*a,j) implies cmp == 2 by {
            if _i < j { assert(a[_i as int] == b[_i as int]); }
        }
    }
    cmp
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.valid(), r.entries().len() == 0,
))]
pub fn node_index() -> NodeIndex {
    NodeIndex { rows: Vec::new(), order: Vec::new() }
}

impl NodeIndex {

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.valid(),
        ensures match r {
            Ok(i) => i < self.order.len() && self.at(i as int) == *key,
            Err(p) => self.gap(*key, p as int),
        },
    ))]
    fn find(&self, key: &NodeKey) -> Result<usize, usize> {
        let compare = |i: usize| {
            #[cfg(verus_keep_ghost)]
            verus_builtin::requires([verus_proof_expr!(self.valid() && i < self.order.len())]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::ensures(|r: u64| [
                verus_proof_expr!(r <= 2 && r == relative_order(self.at(i as int) == *key,
                    key_lt(*key,self.at(i as int)),key_lt(self.at(i as int),*key)))
            ]);
            let row = self.order[i] as usize;
            key_order(key, &self.rows[row].0)
        };
        #[cfg(verus_keep_ghost)]
        let side = verus_exec_expr!(Ghost(|i:usize| relative_order(self.at(i as int) == *key,
            key_lt(*key,self.at(i as int)),key_lt(self.at(i as int),*key))));
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|i:usize,j:usize| i < j < self.order.len() implies
                ((#[trigger] (side@)(j) == 2 ==> #[trigger] (side@)(i) == 2)
                && ((side@)(i) == 1 ==> (side@)(j) == 1)) by {
                let a = self.at(i as int);
                let b = self.at(j as int);
                assert(key_lt(a,b));
                if (side@)(j) == 2 { key_transitive(a,b,*key); }
                if (side@)(i) == 1 { key_transitive(*key,a,b); }
            }
        }
        let found = locate_sorted(self.order.len(),false,compare,#[cfg(verus_keep_ghost)] side);
        #[cfg(verus_keep_ghost)]
        proof! {
            if let Err(p) = found {
                assert forall|i:int| 0 <= i < p implies key_lt(self.at(i),*key) by {
                    assert((side@)(i as usize) == 2);
                }
                assert forall|i:int| p <= i < self.order.len() implies key_lt(*key,self.at(i)) by {
                    assert((side@)(i as usize) == 1);
                }
            }
        }
        found
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires old(self).valid(), old(self).rows.len() < 4096, old(self).gap(key, p as int),
        ensures final(self).valid(), final(self).entries() == old(self).entries().push((key,slot)),
    ))]
    fn insert(&mut self, p: usize, key: NodeKey, slot: usize) {
        let n = self.rows.len();
        self.rows.push((key, slot));
        self.order.insert(p, n as u16);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|i:int| 0 <= i < self.order.len() implies
                self.order@[i] < self.rows.len() && self.at(i) == (
                    if i == p { key } else { old(self).at(if i < p { i } else { i-1 }) }
                ) by {
                if i != p {
                    let j = if i < p { i } else { i-1 };
                    assert(self.order@[i] == old(self).order@[j]);
                }
            }
            assert forall|i:int| 0 <= i < self.rows.len() implies self.listed(i) by {
                if i == n {
                    assert(self.order@[p as int] == i);
                } else {
                    let j = old(self).locate(i);
                    assert(self.order@[if j < p {j} else {j+1}] == i);
                }
            }
            assert forall|i:int,j:int| 0 <= i < j < self.order.len() implies
                key_lt(#[trigger] self.at(i), #[trigger] self.at(j)) by {
                if i != p && j != p {
                    assert(key_lt(old(self).at(if i < p { i } else { i-1 }),
                        old(self).at(if j < p { j } else { j-1 })));
                }
            }
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires old(self).valid(), old(self).rows.len() > 0,
        ensures final(self).valid(), final(self).entries() == old(self).entries().drop_last(),
    ))]
    fn pop(&mut self) {
        let n = self.rows.len()-1;
        let key = self.rows[n].0;
        let p = match self.find(&key) {
            Ok(p) => p,
            Err(_gap) => {
                #[cfg(verus_keep_ghost)]
                proof! { self.absent(key, _gap as int); }
                unreachable!()
            }
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            let j = self.locate(n as int);
            self.unique(p as int, j);
            assert(self.order@[p as int] == n);
        }
        self.order.remove(p);
        self.rows.pop();
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|i:int| 0 <= i < self.order.len() implies
                self.order@[i] < self.rows.len() && self.at(i) ==
                    old(self).at(if i < p { i } else { i+1 }) by {
                let j = if i < p { i } else { i+1 };
                assert(self.order@[i] == old(self).order@[j]);
                if self.order@[i] == n { old(self).unique(p as int,j); }
            }
            assert(self.order.len() == self.rows.len() <= 4096);
            assert forall|i:int| 0 <= i < self.order.len() implies
                self.order@[i] < self.rows.len() by {
                let j = if i < p { i } else { i+1 };
                assert(self.at(i) == old(self).at(j));
            }
            assert forall|i:int| 0 <= i < self.rows.len() implies self.listed(i) by {
                let j = old(self).locate(i);
                assert(j != p);
                assert(self.order@[if j < p {j} else {j-1}] == i);
            }
            assert forall|i:int,j:int| 0 <= i < j < self.order.len() implies
                key_lt(#[trigger] self.at(i), #[trigger] self.at(j)) by {
                assert(key_lt(old(self).at(if i < p { i } else { i+1 }),
                    old(self).at(if j < p { j } else { j+1 })));
            }
            assert(self.valid());
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.valid(),
        ensures match r {
            Ok(slot) => exists|i:int| 0 <= i < self.rows.len() && #[trigger] self.rows@[i] == (*key,slot),
            Err(p) => self.gap(*key,p as int)
                && forall|i:int| 0 <= i < self.rows.len() ==> self.rows@[i].0 != *key,
        },
    ))]
    fn lookup(&self, key: &NodeKey) -> Result<usize,usize> {
        match self.find(key) {
            Ok(p) => {
                let i = self.order[p] as usize;
                let slot = self.rows[i].1;
                #[cfg(verus_keep_ghost)]
                proof! { assert(self.rows@[i as int] == (*key,slot)); }
                Ok(slot)
            }
            Err(p) => {
                #[cfg(verus_keep_ghost)]
                proof! { self.absent(*key,p as int); }
                Err(p)
            }
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.valid(),
        ensures match r {
            Some(slot) => exists|i:int| 0 <= i < self.entries().len() && #[trigger] self.entries()[i] == (*key,slot),
            None => forall|i:int| 0 <= i < self.entries().len() ==> self.entries()[i].0 != *key,
        },
    ))]
    pub fn get(&self, key: &NodeKey) -> Option<usize> {
        match self.lookup(key) {
            Ok(slot) => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    let i = choose|i:int| 0 <= i < self.rows.len() && self.rows@[i] == (*key,slot);
                    assert(self.entries()[i] == (*key,slot));
                }
                Some(slot)
            }
            Err(_) => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert forall|i:int| 0 <= i < self.entries().len() implies
                        self.entries()[i].0 != *key by { assert(self.rows@[i].0 != *key); }
                }
                None
            }
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).valid(), old(self).entries().len() < 4096,
        ensures final(self).valid(),
            if exists|i:int| 0 <= i < old(self).entries().len() && old(self).entries()[i].0 == key {
                final(self).entries() == old(self).entries()
                && exists|i:int| 0 <= i < old(self).entries().len() && old(self).entries()[i] == (key,r)
            } else {
                r == slot && final(self).entries() == old(self).entries().push((key,slot))
            },
    ))]
    pub fn first(&mut self, key: NodeKey, slot: usize) -> usize {
        self.first_if(key, 1, slot)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).valid(), old(self).entries().len() < 4096,
        ensures final(self).valid(),
            if kind == 0 { r == slot && final(self).entries() == old(self).entries() }
            else if exists|i:int| 0 <= i < old(self).entries().len() && old(self).entries()[i].0 == key {
                final(self).entries() == old(self).entries()
                && exists|i:int| 0 <= i < old(self).entries().len() && old(self).entries()[i] == (key,r)
            } else {
                r == slot && final(self).entries() == old(self).entries().push((key,slot))
            },
    ))]
    pub(crate) fn first_if(&mut self, key: NodeKey, kind: u64, slot: usize) -> usize {
        use super::generated_program::omega_first_occurrence;
        let [request, local] = omega_first_occurrence([kind, 0, slot as u64, 0]).1;
        if request == 0 { return local as usize; }
        let (state, answer) = match self.lookup(&key) {
            Ok(first) => (1, first),
            Err(gap) => (2, gap),
        };
        let [action, selected] = omega_first_occurrence([kind, state, slot as u64, answer as u64]).1;
        if action == 2 { self.insert(answer, key, selected as usize); }
        selected as usize
    }

    // The ordinary table records the local SSA position. An equivalent
    // representative is only considered when the exact key is absent.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.valid(), self.entries().len() == nodes.len(),
            forall|i:int| 0 <= i < nodes.len() ==>
                self.entries()[i].1 == i && nodes@[i].has_key(self.entries()[i].0),
            base + nodes.len() <= 4096, body <= nodes.len(),
            old(cache).aligned(nodes@.take(body as int)),
        ensures final(cache).aligned(nodes@.take(body as int)),
            (*old(cache) is Off || nodes.len() != body) ==> *final(cache) == *old(cache),
            r.1.is_some() == (r.0 is Append),
            r.1.is_some() ==> r.1.unwrap().ready(self,node),
            match r.0 {
                Intern::Source(_) => *final(cache) is Ready && nodes.len() == body && alternate(r.0,node,nodes@),
                Intern::Reuse(i) => i < nodes.len() && (
                    nodes@[i as int] == node || nodes@[i as int] == node.exchanged()
                    || alternate(r.0,node,nodes@)),
                Intern::Full => base + nodes.len() == 4096,
                Intern::Append(i) => i == nodes.len() && base + nodes.len() < 4096,
            },
            forall|i:int| 0 <= i < nodes.len()
                && (nodes@[i] == node || nodes@[i] == node.exchanged())
                ==> r.0 == Intern::Reuse(i as usize),
    ))]
    pub(crate) fn prepare_record(&self, nodes: &[Node], node: Node, base: usize, body: usize,
                  cache: &mut WordCache) -> (Intern, Option<NodeInsertion>) {
        let key = node.lookup_key();
        let found = self.lookup(&key);
        let (earlier, gap) = match found { Ok(slot) => (slot,0), Err(gap) => (nodes.len(),gap) };
        #[cfg(verus_keep_ghost)]
        proof! {
            if let Ok(slot) = found {
                let j = choose|j:int| 0 <= j < self.rows.len() && self.rows@[j] == (key,slot);
                assert(j == slot);
                node_key_iff(node,nodes@[j],key,self.rows@[j].0);
            }
            assert forall|i:int| 0 <= i < nodes.len()
                && (nodes@[i] == node || nodes@[i] == node.exchanged()) implies earlier == i by {
                node_key_iff(node,nodes@[i],key,self.rows@[i].0);
                if let Ok(slot) = found {
                    let x = self.locate(i);
                    let y = self.locate(slot as int);
                    self.unique(x, y);
                }
            }
        }
        let (action, rank) = insertion_plan(nodes, node, base, body, earlier, gap, cache);
        let insertion = if matches!(action, Intern::Append(_)) {
            Some(NodeInsertion { key, rank })
        } else { None };
        (action, insertion)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires old(self).valid(), old(self).entries().len() == old(nodes).len(),
            insertion.ready(old(self),node),
        ensures final(self).valid(), final(nodes)@ == old(nodes)@.push(node),
            final(self).entries().len() == final(nodes).len(),
            final(self).entries().take(old(nodes).len() as int) == old(self).entries(),
            final(self).entries()[old(nodes).len() as int].1 == old(nodes).len(),
            node.has_key(final(self).entries()[old(nodes).len() as int].0),
    ))]
    pub(crate) fn commit_record(&mut self, nodes: &mut Vec<Node>, node: Node, insertion: NodeInsertion) {
        self.insert(insertion.rank, insertion.key, nodes.len());
        nodes.push(node);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(ext_equal(self.entries().take(old(nodes).len() as int), old(self).entries()));
        }
    }

    #[cfg(test)]
    pub fn record(&mut self, nodes: &mut Vec<Node>, node: Node, base: usize, body: usize,
                  cache: &mut WordCache) -> Intern {
        let (action, insertion) = self.prepare_record(nodes,node,base,body,cache);
        if let Some(insertion) = insertion {
            self.commit_record(nodes,node,insertion);
        }
        action
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires old(self).valid(), old(self).entries().len() == old(nodes).len(),
            count <= old(nodes).len(),
        ensures final(self).valid(), final(self).entries() == old(self).entries().take(count as int),
            final(nodes)@ == old(nodes)@.take(count as int),
    ))]
    pub fn rewind(&mut self, nodes: &mut Vec<Node>, count: usize) {
        let total = self.rows.len();
        loop {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                verus_proof_expr!(self.valid()),
                count <= self.rows.len(), self.rows.len() <= total,
                verus_proof_expr!(nodes@ == old(nodes)@),
                verus_proof_expr!(self.rows.len() <= old(self).entries().len()),
                verus_proof_expr!(self.entries() == old(self).entries().take(self.rows.len() as int)),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::ensures([
                verus_proof_expr!(self.valid() && nodes@ == old(nodes)@),
                verus_proof_expr!(self.entries() == old(self).entries().take(count as int)),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases((self.rows.len(),));
            let Some(_) = operand_step(total-count,total-self.rows.len(),Walk::Reverse) else { break; };
            self.pop();
        }
        nodes.truncate(count);
    }
}

#[derive(Clone, Copy, Debug, PartialEq)]
enum Lookup {
    Direct,
    Contract,
    Source(Atom),
    Equivalent(usize),
}

#[derive(Debug, PartialEq)]
pub enum Intern {
    Full,
    Source(Atom),
    Reuse(usize),
    Append(usize),
}

pub enum WordCache {
    Off,
    Pending,
    Ready(Words),
}

#[cfg(verus_keep_ghost)]
verus! {
    impl WordCache {
        pub open spec fn aligned(&self, body: Seq<Node>) -> bool {
            match self {
                Self::Ready(w) => w.valid() && w.representatives().len() == body.len()
                    && forall|read: spec_fn(Atom) -> u64| #[trigger] reads_body(body,body.len() as int,read)
                        ==> w.reflects(read),
                _ => true,
            }
        }
    }

    pub open spec fn alternate(r: Intern, n: Node, body: Seq<Node>) -> bool {
        !matches!(n, Node::Limb { .. }) && match r {
            Intern::Source(a) => forall|read: spec_fn(Atom) -> u64|
                #[trigger] reads_body(body,body.len() as int,read) ==> read(a) == word_value(n,read),
            Intern::Reuse(i) => i < body.len() && forall|read: spec_fn(Atom) -> u64|
                #[trigger] reads_body(body,body.len() as int,read) ==> read(Atom::Temp(i)) == word_value(n,read),
            _ => false,
        }
    }
}

impl WordCache {
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires body.len() <= 4096, old(self).aligned(body@),
        ensures final(self).aligned(body@),
            if *old(self) is Pending { *final(self) is Ready } else { *final(self) == *old(self) },
    ))]
    pub fn prepare(&mut self, body: &[Node]) {
        if matches!(self, Self::Pending) {
            *self = Self::Ready(words(body));
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires base + used <= 4096, earlier <= used, body <= used, gap <= used,
        match lookup { Lookup::Equivalent(i) => i < body, _ => true },
    ensures ({
        let fresh = (if base + used < 4096 { 4u64 } else { 0u64 }, used);
        (r.0,r.1) == if earlier < used { (3u64,earlier) } else if used != body || !enabled { fresh }
            else { match lookup {
                Lookup::Direct => fresh,
                Lookup::Contract => (1u64,used),
                Lookup::Source(_) => (2u64,used),
                Lookup::Equivalent(i) => (3u64,i),
            } }
    }), r.2 == if r.0 == 4 { gap } else { 0 },
))]
fn position(base: usize, used: usize, earlier: usize, body: usize, enabled: bool, lookup: Lookup,
    gap: usize) -> (u64,usize,usize)
{
    let (mode, other) = match lookup {
        Lookup::Direct => (0u64, 0usize),
        Lookup::Contract => (1, 0),
        Lookup::Source(_) => (2, 0),
        Lookup::Equivalent(i) => (3, i),
    };
    let (_, [action,slot,rank]) = generated_ssa::omega_intern([
        base as u64, used as u64, earlier as u64, body as u64, enabled as u64, mode, other as u64, gap as u64,
    ]);
    (action,slot as usize,rank as usize)
}

// Retain the exact search result across the one optional read of the
// frozen body's representatives. The directory is unchanged until append.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires base + nodes.len() <= 4096, body <= nodes.len(), earlier <= nodes.len(), gap <= nodes.len(),
        old(cache).aligned(nodes@.take(body as int)),
    ensures final(cache).aligned(nodes@.take(body as int)),
        ({
            let n = nodes.len();
            let fresh = if base + n < 4096 { Intern::Append(n as usize) } else { Intern::Full };
            if earlier < n { r.0 == Intern::Reuse(earlier) && *final(cache) == *old(cache) }
            else if n != body || *old(cache) is Off { r.0 == fresh && *final(cache) == *old(cache) }
            else { *final(cache) is Ready && (r.0 == fresh || alternate(r.0,node,nodes@)) }
        }),
        match r.0 {
            Intern::Append(i) => earlier == nodes.len() && i == nodes.len() && base + i < 4096 && r.1 == gap,
            Intern::Reuse(i) => i < nodes.len(),
            _ => true,
        },
))]
fn insertion_plan(nodes: &[Node], node: Node, base: usize, body: usize, earlier: usize,
    gap: usize, cache: &mut WordCache) -> (Intern,usize)
{
    let used = nodes.len();
    let enabled = !matches!(cache, WordCache::Off);
    let mut view = Lookup::Contract;
    let mut step = position(base, used, earlier, body, enabled, view, gap);
    if step.0 == 1 {
        #[cfg(verus_keep_ghost)]
        proof! { assert(ext_equal(nodes@.take(body as int), nodes@)); }
        cache.prepare(nodes);
        let WordCache::Ready(w) = cache else { unreachable!() };
        view = w.lookup(node);
        step = position(base, used, earlier, body, enabled, view, gap);
    }
    let (action,slot,rank) = step;
    let result = match action {
        0 => Intern::Full,
        2 => {
            let Lookup::Source(a) = view else { unreachable!() };
            Intern::Source(a)
        }
        3 => Intern::Reuse(slot),
        _ => Intern::Append(slot),
    };
    (result,rank)
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn decode_atom(tag: u64, value: u64) -> Atom {
        if tag == 0 { Atom::Param(value as usize) }
        else if tag == 1 { Atom::Const(value) }
        else { Atom::Temp(value as usize) }
    }

    pub open spec fn decode(k: NodeKey) -> Node {
        let a = decode_atom(k[1], k[2]);
        let b = decode_atom(k[3], k[4]);
        let c = decode_atom(k[5], k[6]);
        let d = decode_atom(k[7], k[8]);
        let op = if k[0] < 3 { Op::Add } else { Op::Sub };
        if k[0] == 6 { Node::Select { left: a, right: b, yes: c, no: d } }
        else if k[0] == 0 || k[0] == 3 { Node::Binary(op, a, b) }
        else { Node::Limb { op, x: a, y: b, carry: c, high: k[0] == 2 || k[0] == 5 } }
    }

    pub open spec fn valid_atom(tag: u64, value: u64) -> bool {
        tag <= 2 && (tag == 1 || value <= usize::MAX)
    }

    // Unique padding and source tags make the decoded fields lossless.
    pub open spec fn canonical(k: NodeKey) -> bool {
        &&& k[0] <= 6
        &&& valid_atom(k[1], k[2]) && valid_atom(k[3], k[4])
        &&& valid_atom(k[5], k[6]) && valid_atom(k[7], k[8])
        &&& (k[0] == 0 || k[0] == 3) ==> (k[5] == 0 && k[6] == 0)
        &&& k[0] != 6 ==> (k[7] == 0 && k[8] == 0)
        &&& k[0] <= 2 ==> (k[1] < k[3] || (k[1] == k[3] && k[2] <= k[4]))
    }

    impl Node {
        // The exact sum determines both the output word and its overflow.
        pub open spec fn sum(self, value: spec_fn(Atom) -> int) -> Option<int> {
            match self {
                Node::Binary(Op::Add, a, b) => Some(value(a) + value(b)),
                Node::Limb { op: Op::Add, x, y, carry, .. } =>
                    Some(value(x) + value(y) + value(carry)),
                _ => None,
            }
        }

        pub open spec fn exchanged(self) -> Self {
            match self {
                Node::Binary(Op::Add, a, b) => Node::Binary(Op::Add, b, a),
                Node::Limb { op: Op::Add, x, y, carry, high } =>
                    Node::Limb { op: Op::Add, x: y, y: x, carry, high },
                _ => self,
            }
        }

        pub open spec fn has_key(self, k: NodeKey) -> bool {
            canonical(k) && (decode(k) == self || decode(k) == self.exchanged())
        }
    }

    pub proof fn node_key_iff(a: Node, b: Node, p: NodeKey, q: NodeKey)
        requires a.has_key(p), b.has_key(q),
        ensures
            (p == q) == (a == b || a.exchanged() == b),
            p == q ==> forall |value: spec_fn(Atom) -> int|
                #[trigger] a.sum(value) == b.sum(value),
    {
        if a == b || a.exchanged() == b {
            assert(decode(p) == decode(q) || decode(p).exchanged() == decode(q));
            assert(p[0] == q[0]);
            assert(p[1] == q[1] && p[2] == q[2] && p[3] == q[3] && p[4] == q[4]);
            assert(p[5] == q[5] && p[6] == q[6] && p[7] == q[7] && p[8] == q[8]);
            assert(ext_equal(p, q));
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn predicate_node(n: Node) -> bool {
        match n {
            Node::Limb { op, high, .. } => op == Op::Sub && high,
            _ => false,
        }
    }

    pub open spec fn node_slots(n: Node, tag: u64, args: [Atom;4]) -> bool {
        &&& tag <= 6
        &&& match n {
            Node::Binary(op,a,b) => tag == (if op == Op::Add { 0int } else { 3int })
                && args == [a,b,Atom::Param(0),Atom::Param(0)],
            Node::Limb { op,x,y,carry,high } =>
                tag == (if op == Op::Add { 1int } else { 4int }) + high as int
                && args == [x,y,carry,Atom::Param(0)],
            Node::Select { left,right,yes,no } =>
                tag == 6 && args == [left,right,yes,no],
        }
    }
}

impl Node {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r == predicate_node(*self),
    ))]
    pub fn input_borrow(&self) -> bool {
        generated_ssa::omega_parts([self.ordered().0]).1[3] == 1
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures node_slots(self,r.0,[r.1,r.2,r.3,r.4]),
    ))]
    pub(crate) fn ordered(self) -> (u64, Atom, Atom, Atom, Atom) {
        let pad = Atom::Param(0);
        let (kind, sub, high, a, b, c, d) = match self {
            Node::Binary(op, a, b) => (0, matches!(op, Op::Sub), false, a, b, pad, pad),
            Node::Limb { op, x, y, carry, high } => (1, matches!(op, Op::Sub), high, x, y, carry, pad),
            Node::Select { left, right, yes, no } => (2, false, false, left, right, yes, no),
        };
        let tag = generated_proof_bits::omega_opcode([kind, sub as u64, high as u64]).1[0];
        (tag, a, b, c, d)
    }

    // The caller must discharge the returned zero obligation before
    // concluding that either output of a subtraction vanishes.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == match self {
                Node::Binary(Op::Sub, a, b) if a == b => Some(Atom::Const(0)),
                Node::Limb { op: Op::Sub, x, y, carry, .. } if x == y => Some(carry),
                _ => None,
            },
            r.is_some() ==> forall|v: spec_fn(Atom) -> int|
                #[trigger] v(r.unwrap()) == 0 ==> match self {
                    Node::Binary(Op::Sub, x, y) => v(x) - v(y) == 0,
                    Node::Limb { op: Op::Sub, x, y, carry, .. } =>
                        v(x) - v(y) - v(carry) == 0,
                    _ => false,
                },
    ))]
    pub fn zero_source(self) -> Option<Atom> {
        let (tag, a, b, c, _) = self.ordered();
        let ((ta, a), (tb, b)) = (key(a), key(b));
        match generated_expr::omega_sub_zero([tag, ta, a, tb, b]).1[0] {
            1 => Some(Atom::Const(0)),
            2 => Some(c),
            _ => None,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures self.has_key(r)))]
    pub fn lookup_key(self) -> NodeKey {
        let (tag, a, b, c, d) = self.ordered();
        let row = operand_record([tag, 0,0,0,0,0,0,0,0], [a,b,c,d]);
        generated_expr::omega_node_key(row).1
    }
}

enum SumNode {
    Reject,
    Keep,
    Split(Atom, Atom),
}

#[cfg(verus_keep_ghost)]
verus! {
    // read interprets the contract over naturals before any word bound is assumed.
    pub open spec fn weight(term: (Atom, u64), read: spec_fn(Atom) -> nat) -> nat {
        read(term.0) * term.1 as nat
    }

    proof fn initial_weight(a: Atom, read: spec_fn(Atom) -> nat)
        ensures weight((a,0),read) == 0, weight((a,1),read) == read(a),
    {
        let n = read(a);
        assert(n * 0 == 0 && n * 1 == n) by(nonlinear_arith);
    }

    proof fn split_weight(n: u64, x: nat, y: nat)
        ensures (x + y) * n == x * n + y * n, n > 0 ==> x + y <= (x + y) * n,
    {
        assert((x + y) * n == x * n + y * n) by(nonlinear_arith);
        if n > 0 {
            assert(x + y <= (x + y) * n) by(nonlinear_arith)
                requires n > 0;
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == (match node {
        Node::Binary(Op::Add, a, b) if (at < body && (left > 0 || right > 0))
            || (at >= body && left == 0 && right > 0) => SumNode::Split(a, b),
        _ if at < body => SumNode::Keep,
        _ => SumNode::Reject,
    }),
))]
fn sum_node(node: Node, at: usize, body: usize, left: u64, right: u64) -> SumNode {
    let (tag, a, b, _, _) = node.ordered();
    match generated_word::omega_sum_node([tag, at as u64, body as u64, left, right]).1[0] {
        2 => SumNode::Split(a, b),
        1 => SumNode::Keep,
        _ => SumNode::Reject,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r[0] == (match atom {
        Atom::Const(0) => 1u64,
        Atom::Temp(i) if i >= limit => 0,
        _ if old + count <= u64::MAX => 2,
        _ => 0,
    }), r[0] <= 2,
        r[1] == if r[0] == 2 { old + count } else { old as int },
        r[0] != 0 ==> forall|read: spec_fn(Atom) -> nat| read(Atom::Const(0)) == 0 ==>
            #[trigger] weight((atom, r[1]), read) ==
                weight((atom, old), read) + weight((atom, count), read),
))]
fn sum_reply(atom: Atom, limit: usize, old: u64, count: u64) -> [u64; 2] {
    let (tag, value) = key(atom);
    let [low, carry] = generated_word::omega_sum_count([old, 0, count, 0]).1;
    let reply = generated_word::omega_sum_source([tag, value, limit as u64, old, low, carry]).1;
    #[cfg(verus_keep_ghost)]
    proof! {
        if reply[0] == 1 {
            assert(atom == Atom::Const(0));
            assert forall|read: spec_fn(Atom) -> nat| read(Atom::Const(0)) == 0 implies
                #[trigger] weight((atom, count), read) == 0 by {
                assert(read(atom) == 0);
                assert(read(atom) * count == 0) by(nonlinear_arith)
                    requires read(atom) == 0;
            }
        } else if reply[0] == 2 {
            assert forall|read: spec_fn(Atom) -> nat|
                #[trigger] weight((atom, reply[1]), read) ==
                    weight((atom, old), read) + weight((atom, count), read) by {
                let x = read(atom);
                assert(x * (old + count) == x * old + x * count) by(nonlinear_arith);
            }
        }
    }
    reply
}

// The directory only proposes a position. Before changing a row,
// check its source against the actual SSA operand, including its tag.
type SumRow = (Atom, u64, u64);
struct SumTable {
    slots: std::collections::BTreeMap<u128, usize>,
    rows: Vec<SumRow>,
}

#[cfg(verus_keep_ghost)]
verus! {
    spec fn contribution(row: SumRow, right: bool, read: spec_fn(Atom) -> nat) -> nat {
        weight((row.0, if right { row.2 } else { row.1 }), read)
    }

    spec fn total_weight(rows: Seq<SumRow>, right: bool, read: spec_fn(Atom) -> nat) -> nat
        decreases rows.len(),
    {
        if rows.len() == 0 { 0 }
        else { contribution(rows.last(), right, read) + total_weight(rows.drop_last(), right, read) }
    }

    proof fn change_weight(rows: Seq<SumRow>, i: int, row: SumRow,
                           right: bool, read: spec_fn(Atom) -> nat)
        requires 0 <= i < rows.len(),
        ensures total_weight(rows.update(i,row), right, read) + contribution(rows[i],right,read)
            == total_weight(rows,right,read) + contribution(row,right,read),
        decreases rows.len(),
    {
        let next = rows.update(i,row);
        if i + 1 == rows.len() {
            assert(ext_equal(next.drop_last(), rows.drop_last()));
        } else {
            assert(ext_equal(next.drop_last(), rows.drop_last().update(i,row)));
            change_weight(rows.drop_last(), i, row, right, read);
            assert(next.last() == rows.last());
        }
    }

    proof fn add_weight(rows: Seq<SumRow>, next: Seq<SumRow>, i: int, prior: SumRow,
                        row: SumRow, right: bool, read: spec_fn(Atom) -> nat)
        requires
            0 <= i <= rows.len(),
            if i < rows.len() {
                rows[i] == prior && next == rows.update(i,row)
            } else {
                prior.1 == 0 && prior.2 == 0 && (next == rows.push(row)
                    || (next == rows && row.1 == 0 && row.2 == 0))
            },
        ensures total_weight(next,right,read) + contribution(prior,right,read)
            == total_weight(rows,right,read) + contribution(row,right,read),
    {
        if i < rows.len() { change_weight(rows, i, row, right, read); }
        else {
            initial_weight(prior.0, read);
            assert(contribution(prior,right,read) == 0);
            if next == rows.push(row) {
                assert(ext_equal(next.drop_last(),rows));
                assert(next.last() == row);
                assert(total_weight(next,right,read)
                    == contribution(row,right,read) + total_weight(rows,right,read));
            } else {
                initial_weight(row.0, read);
                assert(contribution(row,right,read) == 0);
            }
        }
    }

    pub open spec fn zero_read(read: spec_fn(Atom) -> nat) -> bool { read(Atom::Const(0)) == 0 }

    pub open spec fn sum_interpretation(nodes: Seq<Node>, read: spec_fn(Atom) -> nat) -> bool {
        zero_read(read) && forall|j:int| 0 <= j < nodes.len() ==>
            match #[trigger] nodes[j] {
                Node::Binary(Op::Add, x, y) => read(Atom::Temp(j as usize)) == read(x) + read(y),
                _ => true,
            }
    }

    pub open spec fn sum_bounded(nodes: Seq<Node>, from: int, body: usize,
                                  written: Atom, read: spec_fn(Atom) -> nat) -> bool {
        forall|j:int| from <= j < nodes.len() && body <= j ==>
            (match #[trigger] nodes[j] { Node::Binary(Op::Add, _, _) => true, _ => false })
            && read(Atom::Temp(j as usize)) <= read(written)
    }

    proof fn equal_sums(rows: Seq<SumRow>, read: spec_fn(Atom) -> nat)
        requires forall|j:int| 0 <= j < rows.len() ==> (#[trigger] rows[j]).1 == rows[j].2,
        ensures total_weight(rows,false,read) == total_weight(rows,true,read),
        decreases rows.len(),
    {
        if rows.len() > 0 {
            equal_sums(rows.drop_last(),read);
            assert(rows.last().1 == rows.last().2);
        }
    }

    pub closed spec fn sum_state(rows: Seq<SumRow>, ns: Seq<Node>, i: int, body: usize,
                                x: Atom, y: Atom) -> bool {
        forall|read:spec_fn(Atom) -> nat| #[trigger] sum_interpretation(ns,read) ==>
            total_weight(rows,false,read) == read(x) && total_weight(rows,true,read) == read(y)
            && sum_bounded(ns,i,body,y,read)
    }
}

impl SumTable {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r.is_some() ==> {
            let (i,l,b) = r.unwrap();
            (i == self.rows.len() && l == 0 && b == 0) ||
                (i < self.rows.len() && self.rows@[i as int] == (a,l,b))
        },
    ))]
    fn find(&self, a: Atom) -> Option<(usize, u64, u64)> {
        let (tag, id) = key(a);
        let k = ((tag as u128) << 64) | id as u128;
        let Some(&i) = self.slots.get(&k) else { return Some((self.rows.len(), 0, 0)); };
        if i >= self.rows.len() { return None; }
        let (stored, l, r) = self.rows[i];
        if !same_atom(a, stored) { return None; }
        Some((i, l, r))
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(ret =>
        ensures ret.is_none() ==> final(self).rows@ == old(self).rows@,
            ret.is_some() ==> forall|read:spec_fn(Atom) -> nat| #[trigger] zero_read(read) ==> {
            &&& total_weight(final(self).rows@, false, read)
                == total_weight(old(self).rows@, false, read) + weight((a,l), read)
            &&& total_weight(final(self).rows@, true, read)
                == total_weight(old(self).rows@, true, read) + weight((a,r), read)
        },
    ))]
    fn add(&mut self, a: Atom, limit: usize, l: u64, r: u64) -> Option<()> {
        let (i, left, right) = self.find(a)?;
        let left_reply = sum_reply(a, limit, left, l);
        let right_reply = sum_reply(a, limit, right, r);
        let [action, next_left, next_right] = generated_rewrite::omega_sum_publish([
            (i < self.rows.len()) as u64, left_reply[0], left_reply[1], right_reply[0], right_reply[1],
        ]).1;
        let row = (a, next_left, next_right);
        match action {
            0 => return None,
            1 => (),
            2 => self.rows[i] = row,
            3 => {
                let (tag, id) = key(a);
                self.slots.insert(((tag as u128) << 64) | id as u128, i);
                self.rows.push(row);
            }
            _ => unreachable!(),
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|read:spec_fn(Atom) -> nat| #[trigger] zero_read(read) implies {
                &&& total_weight(self.rows@,false,read)
                    == total_weight(old(self).rows@,false,read) + weight((a,l),read)
                &&& total_weight(self.rows@,true,read)
                    == total_weight(old(self).rows@,true,read) + weight((a,r),read)
            } by {
                add_weight(old(self).rows@, self.rows@, i as int, (a,left,right), row, false, read);
                add_weight(old(self).rows@, self.rows@, i as int, (a,left,right), row, true, read);
            }
        }
        Some(())
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(ret =>
        ensures ret.is_some() ==> {
            &&& i >= body ==> (match node { Node::Binary(Op::Add, _, _) => true, _ => false })
            &&& forall|read:spec_fn(Atom) -> nat| #[trigger] zero_read(read) &&
                (match node {
                    Node::Binary(Op::Add, a, b) => read(Atom::Temp(i)) == read(a) + read(b),
                    _ => true,
                }) ==> {
                &&& total_weight(final(self).rows@,false,read)
                    == total_weight(old(self).rows@,false,read)
                &&& total_weight(final(self).rows@,true,read)
                    == total_weight(old(self).rows@,true,read)
                &&& i >= body ==> read(Atom::Temp(i)) <= total_weight(old(self).rows@,true,read)
            }
        },
    ))]
    fn expand(&mut self, node: Node, i: usize, body: usize) -> Option<()> {
        let here = Atom::Temp(i);
        let (at, l, r) = self.find(here)?;
        match sum_node(node, i, body, l, r) {
            SumNode::Reject => None,
            SumNode::Keep => Some(()),
            SumNode::Split(a, b) => {
                self.rows[at] = (here, 0, 0);
                #[cfg(verus_keep_ghost)]
                let cleared: Ghost<Seq<SumRow>> = verus_exec_expr!(Ghost(self.rows@));
                self.add(a, i, l, r)?;
                self.add(b, i, l, r)?;
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert forall|read:spec_fn(Atom) -> nat| #[trigger] zero_read(read) &&
                        read(here) == read(a) + read(b) implies {
                        &&& total_weight(self.rows@,false,read)
                            == total_weight(old(self).rows@,false,read)
                        &&& total_weight(self.rows@,true,read)
                            == total_weight(old(self).rows@,true,read)
                        &&& i >= body ==> read(here) <= total_weight(old(self).rows@,true,read)
                    } by {
                        change_weight(old(self).rows@,at as int,(here,0,0),false,read);
                        change_weight(old(self).rows@,at as int,(here,0,0),true,read);
                        assert(total_weight(cleared@,true,read) + weight((here,r),read)
                            == total_weight(old(self).rows@,true,read));
                        assert(total_weight(self.rows@,false,read) == total_weight(cleared@,false,read)
                            + weight((a,l),read) + weight((b,l),read));
                        assert(total_weight(self.rows@,true,read) == total_weight(cleared@,true,read)
                            + weight((a,r),read) + weight((b,r),read));
                        split_weight(l,read(a),read(b));
                        split_weight(r,read(a),read(b));
                        assert(read(here) == read(a) + read(b));
                        assert(weight((here,l),read) == weight((a,l),read) + weight((b,l),read));
                        assert(weight((here,r),read) == weight((a,r),read) + weight((b,r),read));
                    }
                }
                Some(())
            }
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r ==> forall|read:spec_fn(Atom) -> nat|
            #[trigger] total_weight(self.rows@,false,read) == total_weight(self.rows@,true,read),
    ))]
    fn equal(&self) -> bool {
        let mut i = 0usize;
        loop {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                i <= self.rows.len(),
                verus_proof_expr!(forall|j:int| 0 <= j < i ==>
                    (#[trigger] self.rows@[j]).1 == self.rows@[j].2),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::ensures([
                verus_proof_expr!(forall|j:int| 0 <= j < self.rows.len() ==>
                    (#[trigger] self.rows@[j]).1 == self.rows@[j].2),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases((self.rows.len() - i,));
            let len = self.rows.len();
            let (left, right) = if i < len {
                let (_, left, right) = self.rows[i];
                (left, right)
            } else { (0, 0) };
            let [action, next] = generated_rewrite::omega_sum_equal_step([
                i as u64, len as u64, left, right,
            ]).1;
            match action {
                0 => break,
                1 => {},
                _ => return false,
            }
            i = next as usize;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|read:spec_fn(Atom) -> nat| #[trigger] total_weight(self.rows@,false,read)
                == total_weight(self.rows@,true,read) by { equal_sums(self.rows@,read); }
        }
        true
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r ==> body <= nodes.len(),
        r ==> forall|read:spec_fn(Atom) -> nat| #[trigger] sum_interpretation(nodes@, read) ==>
            read(checked) == read(written) && sum_bounded(nodes@,0,body,written,read),
))]
pub fn same_sum(nodes: &[Node], body: usize, checked: Atom, written: Atom) -> bool {
    let mut i = nodes.len();
    if body > i { return false; }
    let mut table = SumTable { slots: std::collections::BTreeMap::new(), rows: Vec::new() };
    #[cfg(verus_keep_ghost)]
    let empty: Ghost<Seq<SumRow>> = verus_exec_expr!(Ghost(table.rows@));
    if table.add(checked, body, 1, 0).is_none() { return false; }
    #[cfg(verus_keep_ghost)]
    let left: Ghost<Seq<SumRow>> = verus_exec_expr!(Ghost(table.rows@));
    if table.add(written, i, 0, 1).is_none() { return false; }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|read:spec_fn(Atom) -> nat| #[trigger] sum_interpretation(nodes@,read) implies
            total_weight(table.rows@,false,read) == read(checked)
            && total_weight(table.rows@,true,read) == read(written)
            && sum_bounded(nodes@,i as int,body,written,read) by {
            assert(zero_read(read));
            initial_weight(checked,read);
            initial_weight(written,read);
            assert(total_weight(empty@,false,read) == 0 && total_weight(empty@,true,read) == 0);
            assert(total_weight(left@,false,read) == read(checked));
            assert(total_weight(left@,true,read) == 0);
            assert(total_weight(table.rows@,false,read)
                == total_weight(left@,false,read) + weight((written,0),read));
            assert(total_weight(table.rows@,true,read)
                == total_weight(left@,true,read) + weight((written,1),read));
            assert(weight((written,1),read) == read(written));
        }
    }
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            i <= nodes.len(),
            verus_proof_expr!(sum_state(table.rows@, nodes@, i as int, body, checked, written)),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::ensures([verus_proof_expr!(sum_state(table.rows@, nodes@, 0, body, checked, written))]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((i,));
        let Some((slot, _)) = operand_step(nodes.len(), nodes.len() - i, Walk::Expand) else { break };
        i = slot;
        if table.expand(nodes[i], i, body).is_none() { return false; }
    }
    table.equal()
}

pub enum WordView {
    Exact,
    Source(Atom),
    Operation(NodeKey),
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn root_of(a: Atom, roots: Seq<Atom>) -> Atom {
        match a {
            Atom::Temp(i) if i < roots.len() => roots[i as int],
            _ => a,
        }
    }

    pub open spec fn rooted(n: Node, roots: Seq<Atom>) -> Node {
        match n {
            Node::Binary(op, x, y) => Node::Binary(op, root_of(x, roots), root_of(y, roots)),
            Node::Select { left, right, yes, no } => Node::Select {
                left: root_of(left, roots), right: root_of(right, roots),
                yes: root_of(yes, roots), no: root_of(no, roots),
            },
            _ => n,
        }
    }

    pub open spec fn word_value(n: Node, read: spec_fn(Atom) -> u64) -> int {
        match n {
            Node::Binary(Op::Add, x, y) => read(x) + read(y),
            Node::Binary(Op::Sub, x, y) => read(x) - read(y),
            Node::Select { left, right, yes, no } =>
                if read(left) <= read(right) { read(yes) as int } else { read(no) as int },
            Node::Limb { .. } => 0, // Excluded from alternate lookups.
        }
    }

    // An appended representative may point anywhere in the earlier prefix.
    pub open spec fn represents(roots: Seq<Atom>, read: spec_fn(Atom) -> u64) -> bool {
        forall|i: usize| i < roots.len() ==> read(Atom::Temp(i)) == read(#[trigger] roots[i as int])
    }

    pub proof fn root_value(a: Atom, roots: Seq<Atom>, read: spec_fn(Atom) -> u64)
        requires represents(roots, read),
        ensures read(root_of(a, roots)) == read(a),
    {
        if let Atom::Temp(i) = a {
            if i < roots.len() { assert(read(Atom::Temp(i)) == read(roots[i as int])); }
        }
    }

    // Two complete keys from different prefixes have the same decoding.
    // Only addition can have exchanged arguments.
    pub proof fn keyed_word(n: Node, roots: Seq<Atom>, k: NodeKey, read: spec_fn(Atom) -> u64)
        requires represents(roots, read), rooted(n, roots).has_key(k),
        ensures word_value(n, read) == word_value(decode(k), read),
    {
        match n {
            Node::Binary(_, x, y) => { root_value(x, roots, read); root_value(y, roots, read); },
            Node::Select { left, right, yes, no } => {
                root_value(left, roots, read); root_value(right, roots, read);
                root_value(yes, roots, read); root_value(no, roots, read);
            },
            _ => {},
        }
    }

    pub open spec fn reads_literals(read: spec_fn(Atom) -> u64) -> bool {
        forall|v:u64| #[trigger] read(Atom::Const(v)) == v
    }

    // The same interpretation is used for every prefix. Arithmetic obligations
    // are discharged by validate, including computations with a zero result.
    pub open spec fn reads_body(body: Seq<Node>, count: int, read: spec_fn(Atom) -> u64) -> bool {
        0 <= count <= body.len() && reads_literals(read) &&
        forall|i:usize| i < count && !(body[i as int] is Limb) ==>
            read(Atom::Temp(i)) == word_value(#[trigger] body[i as int],read)
    }

    pub open spec fn indexed(rows: Seq<(NodeKey,usize)>, read: spec_fn(Atom) -> u64) -> bool {
        forall|j:int| 0 <= j < rows.len() ==>
            read(Atom::Temp(#[trigger] rows[j].1)) == word_value(decode(rows[j].0),read)
    }

    impl Words {
        pub closed spec fn representatives(&self) -> Seq<Atom> { self.roots@ }
        pub closed spec fn faithful(&self, body: Seq<Node>) -> bool {
            forall|p:int,read: spec_fn(Atom) -> u64| #[trigger] reads_body(body,p,read) ==>
                if p < self.roots.len() { represents(self.roots@.take(p),read) }
                else { self.reflects(read) }
        }
        pub closed spec fn valid(&self) -> bool {
            &&& self.index.valid()
            &&& self.index.entries().len() <= self.roots.len()
            &&& forall|j:int| 0 <= j < self.index.entries().len() ==>
                self.index.entries()[j].1 < self.roots.len()
        }
        pub closed spec fn reflects(&self, read: spec_fn(Atom) -> u64) -> bool {
            represents(self.roots@,read) && indexed(self.index.entries(),read)
        }
        pub(crate) proof fn root_values(&self, read: spec_fn(Atom) -> u64)
            requires self.reflects(read),
            ensures represents(self.roots@, read),
        {}
    }

    proof fn extend_index(
        old_rows: Seq<(NodeKey,usize)>, rows: Seq<(NodeKey,usize)>, k: NodeKey,
        i: usize, slot: usize, read: spec_fn(Atom) -> u64,
    )
        requires indexed(old_rows,read), read(Atom::Temp(i)) == word_value(decode(k),read),
            (rows == old_rows && exists|j:int| 0 <= j < old_rows.len() && old_rows[j] == (k,slot))
                || (rows == old_rows.push((k,i)) && slot == i),
        ensures indexed(rows,read), read(Atom::Temp(slot)) == read(Atom::Temp(i)),
    {
        if rows == old_rows {
            let j = choose|j:int| 0 <= j < old_rows.len() && old_rows[j] == (k,slot);
            assert(read(Atom::Temp(old_rows[j].1)) == word_value(decode(old_rows[j].0),read));
        } else {
            assert forall|j:int| 0 <= j < rows.len() implies
                read(Atom::Temp(#[trigger] rows[j].1)) == word_value(decode(rows[j].0),read) by {
                if j < old_rows.len() { assert(old_rows[j] == rows[j]); }
            }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == root_of(a, roots@),
))]
pub fn word_root(a: Atom, roots: &[Atom]) -> Atom {
    match definition_index(a, true, roots.len()) {
        Some(i) => roots[i],
        None => a,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == (if root_of(x, roots@) == root_of(y, roots@) {
        (root_of(x, roots@), root_of(y, roots@))
    } else { (x, y) }),
        forall|read: spec_fn(Atom) -> u64| #[trigger] represents(roots@, read) ==>
            read(r.0) == read(x) && read(r.1) == read(y),
))]
pub fn word_equation(x: Atom, y: Atom, roots: &[Atom]) -> (Atom, Atom) {
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|read: spec_fn(Atom) -> u64| #[trigger] represents(roots@, read) implies
            read(root_of(x, roots@)) == read(x) && read(root_of(y, roots@)) == read(y) by {
            root_value(x, roots@, read);
            root_value(y, roots@, read);
        }
    }
    let (a, b) = (word_root(x, roots), word_root(y, roots));
    if same_atom(a, b) { (a, b) } else { (x, y) }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures match r {
        WordView::Source(a) => !matches!(n, Node::Limb { .. }) &&
            forall|read: spec_fn(Atom) -> u64| #[trigger] represents(roots@,read)
                && reads_literals(read) ==> read(a) == word_value(n,read),
        WordView::Exact => matches!(n, Node::Limb { .. }),
        WordView::Operation(k) => !matches!(n, Node::Limb { .. }) && rooted(n,roots@).has_key(k),
    },
))]
fn word_view(n: Node, roots: &[Atom]) -> WordView {
    let (tag, x, y, c, d) = n.ordered();
    let (left, right) = (word_root(x, roots), word_root(y, roots));
    let (a, b) = (key(left), key(right));
    let [action, slot, end] = generated_wiring::omega_neutral([tag, a.0, a.1, b.0, b.1]).1;
    let original = [x,y,c,d];
    let args = [left,right,c,d];
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|read: spec_fn(Atom) -> u64| #[trigger] represents(roots@,read)
            implies read(left) == read(x) && read(right) == read(y)
                && read(root_of(c,roots@)) == read(c) && read(root_of(d,roots@)) == read(d) by {
            root_value(x,roots@,read);
            root_value(y,roots@,read);
            root_value(c,roots@,read);
            root_value(d,roots@,read);
        }
    }
    match action {
        1 | 2 => {
            let source = args[slot as usize];
            #[cfg(verus_keep_ghost)]
            proof! { assert(source == if action == 1 { left } else { right }); }
            WordView::Source(source)
        }
        3 => {
            let end = end as usize;
            let mut mapped = args;
            let mut pos = 2usize;
            loop {
                #[cfg(verus_keep_ghost)]
                verus_builtin::invariant([
                    action == 3, tag <= 6, end == if tag == 6 { 4usize } else { 2usize },
                    2 <= pos, pos <= end,
                    verus_proof_expr!(mapped[0] == left && mapped[1] == right),
                    verus_proof_expr!(forall|j:int| 2 <= j < pos ==>
                        #[trigger] mapped[j] == root_of(original[j],roots@)),
                ]);
                #[cfg(verus_keep_ghost)]
                verus_builtin::ensures([
                    pos == end,
                    verus_proof_expr!(mapped[0] == left && mapped[1] == right),
                    verus_proof_expr!(forall|j:int| 2 <= j < end ==>
                        #[trigger] mapped[j] == root_of(original[j],roots@)),
                ]);
                #[cfg(verus_keep_ghost)]
                verus_builtin::decreases(end - pos);
                let Some((index,_,_,next)) = node_step(0,pos,end,0) else {
                    #[cfg(verus_keep_ghost)]
                    proof! { assert(pos == end); }
                    break;
                };
                mapped[index] = word_root(original[index],roots);
                pos = next;
            }
            let [a,b,c,d] = mapped;
            let canonical = decode_node(tag,a,b,c,d);
            #[cfg(verus_keep_ghost)]
            proof! {
                match n {
                    Node::Select { .. } => {
                        assert(end == 4);
                        assert(c == root_of(original[2],roots@));
                        assert(d == root_of(original[3],roots@));
                    },
                    _ => {},
                }
                assert(canonical == rooted(n,roots@));
            }
            WordView::Operation(canonical.lookup_key())
        }
        4 => WordView::Source(Atom::Const(0)),
        5 | 6 => {
            let source = word_root(original[slot as usize],roots);
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(original[slot as int] == if action == 5 { c } else { d });
                assert(source == if action == 5 { root_of(c,roots@) } else { root_of(d,roots@) });
            }
            WordView::Source(source)
        }
        _ => WordView::Exact,
    }
}

pub struct Words {
    pub(crate) roots: Vec<Atom>,
    pub(crate) index: NodeIndex,
}

impl Words {
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires old(self).valid(), old(self).roots.len() < 4096,
        ensures final(self).valid(), final(self).roots.len() == old(self).roots.len()+1,
            final(self).roots@.drop_last() == old(self).roots@,
            forall|read: spec_fn(Atom) -> u64| #[trigger] old(self).reflects(read)
                && reads_literals(read) && (!matches!(n, Node::Limb { .. }) ==>
                    read(Atom::Temp(old(self).roots.len())) == word_value(n,read))
                ==> final(self).reflects(read),
    ))]
    fn push(&mut self, n: Node) {
        let i = self.roots.len();
        let view = word_view(n, &self.roots);
        let next = match view {
            WordView::Exact => Atom::Temp(i),
            WordView::Source(a) => a,
            WordView::Operation(k) => Atom::Temp(self.index.first(k,i)),
        };
        self.roots.push(next);
        #[cfg(verus_keep_ghost)]
        proof! {
            let rows = self.index.entries();
            let before = old(self).index.entries();
            assert forall|j:int| 0 <= j < rows.len() implies rows[j].1 < self.roots.len() by {
                if j < before.len() { assert(rows[j] == before[j]); }
            }
            assert forall|read: spec_fn(Atom) -> u64| #[trigger] old(self).reflects(read)
                && reads_literals(read) && (!matches!(n, Node::Limb { .. }) ==>
                    read(Atom::Temp(i)) == word_value(n,read)) implies self.reflects(read) by {
                if let WordView::Operation(k) = view {
                    keyed_word(n,old(self).roots@,k,read);
                    let slot = match next { Atom::Temp(j) => j, _ => i };
                    extend_index(before,rows,k,i,slot,read);
                }
                assert forall|j:usize| j < self.roots.len() implies
                    read(Atom::Temp(j)) == read(#[trigger] self.roots@[j as int]) by {
                    if j < i { assert(self.roots@[j as int] == old(self).roots@[j as int]); }
                }
            }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires body.len() <= 4096,
    ensures r.valid(), r.representatives().len() == body.len(), r.roots.len() == body.len(),
        forall|p:int,read: spec_fn(Atom) -> u64| #[trigger] reads_body(body@,p,read) ==>
            represents(r.representatives().take(p),read) && (p == body.len() ==> r.reflects(read)),
))]
pub(crate) fn words(body: &[Node]) -> Words {
    let mut words = Words { roots: Vec::with_capacity(body.len()), index: node_index() };
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            words.roots.len() <= body.len(), body.len() <= 4096,
            verus_proof_expr!(words.valid()),
            verus_proof_expr!(words.faithful(body@)),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::ensures([
            words.roots.len() == body.len(), verus_proof_expr!(words.valid()),
            verus_proof_expr!(words.faithful(body@)),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((body.len()-words.roots.len(),));
        let Some((i, _)) = operand_step(body.len(), words.roots.len(), Walk::Roots) else { break };
        let node = body[i];
        words.push(node);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|p:int,read: spec_fn(Atom) -> u64| #[trigger] reads_body(body@,p,read)
                implies if p < words.roots.len() { represents(words.roots@.take(p),read) }
                else { words.reflects(read) } by {
                if p <= i {
                    let before = words.roots@.drop_last();
                    assert(ext_equal(words.roots@.take(p), before.take(p)));
                    if p == i { assert(ext_equal(before.take(p), before)); }
                } else if !matches!(node, Node::Limb { .. }) {
                    assert(read(Atom::Temp(i)) == word_value(body@[i as int],read));
                }
            }
        }
    }
    #[cfg(verus_keep_ghost)]
    proof! { assert(ext_equal(words.roots@.take(body.len() as int), words.roots@)); }
    words
}

impl Words {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.valid(),
        ensures match r {
            Lookup::Direct => true,
            Lookup::Source(a) => !matches!(n, Node::Limb { .. }) &&
                forall|read: spec_fn(Atom) -> u64| #[trigger] self.reflects(read)
                && reads_literals(read) ==> read(a) == word_value(n,read),
            Lookup::Equivalent(i) => !matches!(n, Node::Limb { .. }) && i < self.representatives().len() &&
                forall|read: spec_fn(Atom) -> u64| #[trigger] self.reflects(read)
                    ==> read(Atom::Temp(i)) == word_value(n,read),
            _ => false,
        },
    ))]
    fn lookup(&self, n: Node) -> Lookup {
        match word_view(n,&self.roots) {
            WordView::Exact => Lookup::Direct,
            WordView::Source(a) => Lookup::Source(a),
            WordView::Operation(k) => match self.index.get(&k) {
                None => Lookup::Direct,
                Some(i) => {
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        let rows = self.index.entries();
                        let j = choose|j:int| 0 <= j < rows.len() && rows[j] == (k,i);
                        assert forall|read: spec_fn(Atom) -> u64| #[trigger] self.reflects(read)
                            implies read(Atom::Temp(i)) == word_value(n,read) by {
                            keyed_word(n,self.roots@,k,read);
                            assert(read(Atom::Temp(rows[j].1)) == word_value(decode(rows[j].0),read));
                        }
                    }
                    Lookup::Equivalent(i)
                }
            },
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == prefix@.contains(pair),
))]
pub(crate) fn has_bound(prefix: &[(Atom, Atom)], pair: (Atom, Atom)) -> bool {
    let mut i = 0;
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            i <= prefix.len(),
            verus_proof_expr!(forall|j: int| 0 <= j < i ==> prefix@[j] != pair),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases(prefix.len() - i);
        let Some((slot,_,_,next)) = node_step(0,i,prefix.len(),0) else { return false; };
        if same_bound(prefix[slot], pair) { return true; }
        i = next;
    }
}

// Decode an ordered node. Only lookup_key may commute an addition.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires tag <= 6,
    ensures r == (if tag == 6 { Node::Select { left: a, right: b, yes: c, no: d } }
        else if tag == 0 || tag == 3 {
            Node::Binary(if tag == 0 { Op::Add } else { Op::Sub }, a, b)
        } else { Node::Limb { op: if tag < 3 { Op::Add } else { Op::Sub },
            x: a, y: b, carry: c, high: tag == 2 || tag == 5 } }),
))]
pub(crate) fn decode_node(tag: u64, a: Atom, b: Atom, c: Atom, d: Atom) -> Node {
    let (_, [kind,sub,high,_,_,_]) = generated_ssa::omega_parts([tag]);
    let op = if sub == 1 { Op::Sub } else { Op::Add };
    match kind {
        0 => Node::Binary(op, a, b),
        2 => Node::Select { left: a, right: b, yes: c, no: d },
        _ => Node::Limb { op, x: a, y: b, carry: c, high: high == 1 },
    }
}

pub(crate) type Conditions = Vec<(Atom, Atom)>;

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == (a.0 == b.0 && a.1 == b.1),
))]
pub(crate) fn same_bound(a: (Atom, Atom), b: (Atom, Atom)) -> bool {
    generated_body::omega_matches(operand_record([0;8], [a.0,a.1,b.0,b.1])).1[0] == 1
}

#[derive(Clone, Copy, Debug)]
pub struct Countdown {
    pub guard: u64,
    pub invariant: u64,
    pub step: u64,
    pub exit: u64,
}

pub type Compiled = Function<Vec<Check>>;

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures match a {
        Atom::Param(i) => r.1 == i && r.0 == (if i < inputs { 1int } else { 0 }),
        Atom::Const(n) => r.1 == n && r.0 == 2,
        Atom::Temp(i) => r.1 == i && r.0 == (if i < prior { 3int } else { 0 }),
    },
))]
pub(crate) fn operand_source(a: Atom, inputs: usize, prior: usize) -> (u64,u64) {
    let (tag,n) = key(a);
    let (_, [source,value]) = generated_word::omega_read_at([tag,n,inputs as u64,prior as u64,0]);
    (source,value)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires source == 1 ==> n < inputs.len(), source == 3 ==> n < prior.len(),
    ensures r == match source {
        1 => Some(inputs[n as int]),
        2 => Some(literal),
        3 => Some(prior[n as int]),
        _ => None,
    },
))]
pub(crate) fn read_source<T: Copy>(source: u64, n: u64, literal: T, inputs: &[T], prior: &[T]) -> Option<T> {
    match source {
        1 => Some(inputs[n as usize]),
        2 => Some(literal),
        3 => Some(prior[n as usize]),
        _ => None,
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn operand_code(a: Atom, inputs: int, prior: int) -> u64 {
        match a {
            Atom::Param(i) => if i < inputs { 1 } else { 0 },
            Atom::Const(_) => 2,
            Atom::Temp(i) => if i < prior { 3 } else { 0 },
        }
    }

    pub open spec fn operand_request(a: Atom, inputs: usize, prior: usize, wire: bool) -> (u64,u64) {
        let n = if wire && inputs > 1023 { 1023int } else { inputs as int };
        (operand_code(a,n,prior as int),rust_key(a).1 as u64)
    }

    pub open spec fn operand_value<T>(a: Atom, literal: T, inputs: Seq<T>, prior: Seq<T>) -> Option<T> {
        match a {
            Atom::Param(i) => if i < inputs.len() { Some(inputs[i as int]) } else { None },
            Atom::Const(_) => Some(literal),
            Atom::Temp(i) => if i < prior.len() { Some(prior[i as int]) } else { None },
        }
    }

    #[verifier::prophetic]
    pub open spec fn literal_transport<T, F: Fn(u64) -> T>(
        literal: F, source: [Atom;4], used: usize, expected: Seq<T>
    ) -> bool {
        &&& expected.len() == 4
        &&& forall|j:int| 0 <= j < used ==>
            literal.requires((rust_key(#[trigger] source[j]).1 as u64,))
        &&& forall|j:int,y:T| 0 <= j < used &&
            #[trigger] literal.ensures((rust_key(source[j]).1 as u64,), y) ==> y == expected[j]
    }
}

// Bind the checked prefix before reading any storage. Padding is never requested.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires used <= 4,
    ensures r.is_none() ==> exists|j:int| 0 <= j < used
            && operand_request(#[trigger] source[j],inputs,prior,wire).0 == 0,
        r.is_some() ==> forall|j:int| 0 <= j < used ==>
            (#[trigger] r.unwrap()[j]).0 != 0
            && r.unwrap()[j] == operand_request(source[j],inputs,prior,wire),
))]
fn operand_reads(source: [Atom;4], used: usize, inputs: usize, prior: usize, wire: bool)
    -> Option<[(u64,u64);4]>
{
    let row = operand_record([used as u64, inputs as u64, prior as u64, wire as u64, 0,0,0,0,0,0,0,0],source);
    let (_, [a,b,c,d,ok,x,y,z,w]) = generated_word::omega_operand_row(row);
    let reads = [(a,x),(b,y),(c,z),(d,w)];
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|j:int| 0 <= j < 4 implies
            #[trigger] reads[j] == (if j < used { operand_request(source[j],inputs,prior,wire) }
                else { (2u64,rust_key(source[j]).1 as u64) }) by {
            assert(j == 0 || j == 1 || j == 2 || j == 3);
            match source[j] { Atom::Param(_) | Atom::Const(_) | Atom::Temp(_) => {} }
        }
        if ok == 0 {
            let j = if a == 0 { 0int } else if b == 0 { 1 } else if c == 0 { 2 } else { 3 };
            assert(reads[j].0 == 0 && j < used);
            assert(operand_request(source[j],inputs,prior,wire).0 == 0);
        } else {
            assert forall|j:int| 0 <= j < used implies (#[trigger] reads[j]).0 != 0 by {
                assert(j == 0 || j == 1 || j == 2 || j == 3);
            }
        }
    }
    if ok == 0 { None } else { Some(reads) }
}

// Admit all live operands before selecting any storage. The caller only
// supplies the interpretation of a checked source and its address.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires used <= 4,
        forall|i:usize, req:(u64,u64)| i < used && req.0 != 0
            && req == operand_request(source[i as int],inputs,prior,wire)
            ==> #[trigger] read.requires((i,req)),
    ensures
        r.is_none() ==> exists|i:int| 0 <= i < used
            && operand_request(#[trigger] source[i],inputs,prior,wire).0 == 0,
        r.is_some() ==> forall|i:int| 0 <= i < used ==>
            #[trigger] operand_request(source[i],inputs,prior,wire).0 != 0,
        r.is_some() ==> forall|i:int| 0 <= i < used ==>
            read.ensures((i as usize,operand_request(source[i],inputs,prior,wire)),#[trigger] r.unwrap()[i]),
        r.is_some() ==> forall|i:int| used <= i < 4 ==> #[trigger] r.unwrap()[i] == padding,
))]
pub(crate) fn map_operands<T: Copy, F: Fn(usize,(u64,u64)) -> T + Copy>(
    source: [Atom;4], used: usize, inputs: usize, prior: usize, wire: bool, padding: T, read: F,
) -> Option<[T;4]> {
    let requests = operand_reads(source,used,inputs,prior,wire)?;
    let mut out = [padding;4];
    let mut i = 0usize;
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            i <= used, used <= 4,
            verus_proof_expr!(forall|j:int| 0 <= j < used ==> (#[trigger] requests[j]).0 != 0
                && requests[j] == operand_request(source[j],inputs,prior,wire)),
            verus_proof_expr!(forall|j:usize, req:(u64,u64)| j < used && req.0 != 0
                && req == operand_request(source[j as int],inputs,prior,wire)
                ==> #[trigger] read.requires((j,req))),
            verus_proof_expr!(forall|j:int| 0 <= j < i ==>
                read.ensures((j as usize,requests[j]),#[trigger] out[j])),
            verus_proof_expr!(forall|j:int| i <= j < 4 ==> #[trigger] out[j] == padding),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases(used-i);
        let Some((slot,_,_,next)) = node_step(0,i,used,0) else {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(i == used);
                assert forall|j:int| 0 <= j < used implies
                    #[trigger] operand_request(source[j],inputs,prior,wire).0 != 0 by {
                    assert(requests[j] == operand_request(source[j],inputs,prior,wire));
                }
                assert forall|j:int| 0 <= j < used implies
                    read.ensures((j as usize,operand_request(source[j],inputs,prior,wire)),#[trigger] out[j]) by {
                    assert(requests[j] == operand_request(source[j],inputs,prior,wire));
                    assert(read.ensures((j as usize,requests[j]),out[j]));
                }
            }
            return Some(out);
        };
        out[slot] = read(slot,requests[slot]);
        i = next;
    }
}

// SSA substitution and concrete proofs bind the same requests as range validation.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires 1 <= used <= 4, literal_transport(literal,source,used,expected@),
    ensures
        r.is_none() ==> exists|j:int| 0 <= j < used
            && operand_value(#[trigger] source[j],expected@[j],inputs@,prior@).is_none(),
        r.is_some() ==> forall|j:int| 0 <= j < 4 ==> if j < used {
            operand_value(#[trigger] source[j],expected@[j],inputs@,prior@) == Some(r.unwrap()[j])
        } else { r.unwrap()[j] == padding },
))]
pub(crate) fn bind_operands<T: Copy, F: Fn(u64) -> T + Copy>(
    source: [Atom;4], literal: F, used: usize, padding: T,
    inputs: &[T], prior: &[T], #[cfg(verus_keep_ghost)] expected: Ghost<Seq<T>>,
) -> Option<[T;4]> {
    let read = |index: usize, req: (u64,u64)| {
        #[cfg(verus_keep_ghost)]
        verus_builtin::requires([
            verus_proof_expr!(index < used <= 4 && req.0 != 0
                && req == operand_request(source[index as int],inputs.len(),prior.len(),false)),
            verus_proof_expr!(literal_transport(literal,source,used,expected@)),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::ensures(|out: T| [
            verus_proof_expr!(operand_value(source[index as int],expected@[index as int],inputs@,prior@) == Some(out)),
        ]);
        let _ = index;
        let (route,slot) = req;
        #[cfg(verus_keep_ghost)]
        proof! { match source[index as int] { Atom::Param(_) | Atom::Const(_) | Atom::Temp(_) => {} } }
        let value = literal(slot);
        #[cfg(verus_keep_ghost)]
        proof! { assert(value == expected@[index as int]); }
        read_source(route,slot,value,inputs,prior).unwrap()
    };
    let mapped = map_operands(source,used,inputs.len(),prior.len(),false,padding,read);
    #[cfg(verus_keep_ghost)]
    proof! {
        if mapped.is_none() {
            let j = choose|j:int| 0 <= j < used
                && operand_request(#[trigger] source[j],inputs.len(),prior.len(),false).0 == 0;
            assert(operand_value(source[j],expected@[j],inputs@,prior@).is_none());
        }
    }
    mapped
}

#[cfg_attr(not(verus_keep_ghost), derive(Default))]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Type {
    pub reg: bool,
    pub slots: usize,
    pub bits: u16,
}

#[cfg_attr(not(verus_keep_ghost), derive(Default))]
#[derive(Debug)]
pub struct Function<C> {
    pub name: String,
    pub inputs: usize,
    pub params: Vec<Type>,
    pub output: Type,
    pub checks: C,
    pub witness: Vec<u64>,
    pub requires: Conditions,
    pub guard: Conditions,
    // Initial SSA nodes evaluate only input comparisons, even on fallback.
    pub predicate_len: usize,
    pub nodes: Vec<Node>,
    pub result: Vec<Atom>,
    pub fallback: Vec<Atom>,
    pub post: Conditions,
    pub otherwise: Conditions,
    pub countdown: Option<Countdown>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Origin { Width, Index, Overflow, Underflow, Call }

impl Origin {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r == match self {
            Origin::Width => "bit width",
            Origin::Index => "register index",
            Origin::Overflow => "multiword overflow",
            Origin::Underflow => "multiword underflow",
            Origin::Call => "call precondition",
        },
    ))]
    pub fn text(self) -> &'static str {
        match self {
            Origin::Width => "bit width",
            Origin::Index => "register index",
            Origin::Overflow => "multiword overflow",
            Origin::Underflow => "multiword underflow",
            Origin::Call => "call precondition",
        }
    }
}

pub type Check = (Edge, Origin);

#[cfg(verus_keep_ghost)]
verus! {
    // Read left to right, independently of the writer's two-digit groups.
    pub open spec fn decimal_read(s: Seq<u8>, acc: int, value: int) -> bool
        decreases s.len(),
    {
        if s.len() == 0 { acc == value }
        else { 48 <= s[0] <= 57 && decimal_read(s.drop_first(), 10 * acc + s[0] - 48, value) }
    }

    pub open spec fn decimal_text(b: [u8; 40], start: int, value: int, negative: bool) -> bool {
        let sign = negative && value != 0;
        let first = if sign { start + 1 } else { start };
        0 <= start < 40 && 1 <= first < 40
            && (sign ==> b[start] == 45)
            && (value == 0 ==> first == 39 && b[first] == 48)
            && (value > 0 ==> 49 <= b[first] <= 57)
            && decimal_read(b@.subrange(first, 40), 0, value)
    }

    pub open spec fn decimal_limit(k: int) -> int
        decreases k,
    {
        if k <= 0 { 1 } else { 10 * decimal_limit(k - 1) }
    }
}

/// Write a signed magnitude into the suffix of a fixed buffer.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures decimal_text(r.0, r.1 as int, magnitude as int, negative),
))]
pub fn decimal(magnitude: u128, negative: bool) -> ([u8; 40], usize) {
    let mut out = [0u8; 40];
    let mut at = 40usize;
    let mut n = magnitude;
    #[cfg(verus_keep_ghost)]
    proof! { assert(u128::MAX < decimal_limit(39)) by(compute); }
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            2 <= at && at <= 40,
            verus_proof_expr!(n < decimal_limit(at - 1)),
            (n == 0) == (magnitude == 0),
            verus_proof_expr!(n == 0 ==> at == 40),
            verus_proof_expr!(decimal_read(out@.subrange(at as int, 40), n as int, magnitude as int)),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((at,));
        let pair = (n % 100) as u64;
        let q = n / 100;
        let (_, [lo, hi, sign, count, more]) = generated_text::omega_decimal_pair([
            (q % 18446744073709551616u128) as u64, (q / 18446744073709551616u128) as u64,
            pair / 10, pair % 10, negative as u64,
        ]);
        #[cfg(verus_keep_ghost)]
        proof! {
            reveal_with_fuel(decimal_limit, 3);
            assert(at == 2 ==> n < 10);
            assert(at == 3 ==> n < 100);
            assert((count == 1) == (n < 10));
            assert((more == 1) == (q > 0));
        }
        let [low, high, first, start] =
            generated_tokens::omega_decimal_place([at as u64, count, (sign != 0) as u64]).1;
        let (first, start) = (first as usize, start as usize);
        #[cfg(verus_keep_ghost)]
        let before = out;
        out[low as usize] = lo as u8;
        out[high as usize] = hi as u8;
        if sign != 0 {
            out[start] = sign as u8;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            reveal_with_fuel(decimal_limit, 3);
            reveal_with_fuel(decimal_read, 3);
            let suffix = out@.subrange(first as int, 40);
            let rest = before@.subrange(at as int, 40);
            if count == 1 {
                vstd::assert_seqs_equal!(suffix.drop_first(), rest);
            } else {
                vstd::assert_seqs_equal!(suffix.drop_first().drop_first(), rest);
            }
            assert(decimal_read(suffix, q as int, magnitude as int));
        }
        if more == 0 { return (out, start); }
        at = first;
        n = q;
    }
}

//! Source grammar, checked declaration stream and typed SSA shared with both backends.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[path = "generated_word.rs"]
pub mod generated_word;
#[path = "generated_decl.rs"]
pub(crate) mod generated_decl;
#[path = "generated_validation.rs"]
pub(crate) mod generated_validation;
#[path = "generated_body.rs"]
pub mod generated_body;
#[path = "generated_operand.rs"]
pub mod generated_operand;
#[path = "generated_wiring.rs"]
pub(crate) mod generated_wiring;
#[path = "generated_ssa.rs"]
pub(crate) mod generated_ssa;
#[path = "lexer.rs"]
pub mod lexer;
pub use self::lexer::*;
#[path = "generated_expr.rs"]
pub(crate) mod generated_expr;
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
    pub open spec fn input_atom(a: Atom, size: usize) -> bool {
        match a { Atom::Param(i) => i < size, _ => false }
    }
}

pub(crate) type Edge = (Atom,Atom);

pub type NodeKey = [u64; 9];

// Rows follow insertion order. Only the small directory moves on insert.
// A representative can point to an earlier SSA slot, so keep its value
// separate from the row number.
pub struct NodeIndex {
    rows: Vec<(NodeKey, usize)>,
    order: Vec<u16>,
}

#[cfg(verus_keep_ghost)]
verus! {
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
    let mut i = 0;
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            i < 9, verus_proof_expr!(forall|j:int| 0 <= j < i ==> a[j] == b[j]),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((9usize-i,));
        let cmp = generated_terminal::omega_key_order([i as u64, a[i], b[i]]).1[0];
        if cmp != 3 {
            #[cfg(verus_keep_ghost)]
            proof! {
                if cmp == 0 { assert(ext_equal(*a,*b)); }
                if cmp == 1 { assert(less_at(*a,*b,i as int)); }
                if cmp == 2 { assert(less_at(*b,*a,i as int)); }
                assert forall|j:int| less_at(*a,*b,j) implies cmp == 1 by {
                    if i < j { assert(a[i as int] == b[i as int]); }
                }
                assert forall|j:int| less_at(*b,*a,j) implies cmp == 2 by {
                    if i < j { assert(a[i as int] == b[i as int]); }
                }
            }
            return cmp;
        }
        i += 1;
    }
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
        let (mut lo, mut hi) = (0usize, self.order.len());
        while lo < hi {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                lo <= hi, hi <= self.order.len(),
                verus_proof_expr!(self.valid()),
                verus_proof_expr!(forall|i:int| 0 <= i < lo ==> key_lt(self.at(i), *key)),
                verus_proof_expr!(forall|i:int| hi <= i < self.order.len() ==> key_lt(*key, self.at(i))),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases((hi-lo,));
            let mid = (lo+hi)/2;
            let row = self.order[mid] as usize;
            let cmp = key_order(key, &self.rows[row].0);
            let [a,b,hit] = generated_terminal::omega_probe([
                lo as u64,mid as u64,hi as u64,cmp,
            ]).1;
            if hit == 1 { return Ok(mid); }
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|i:int| 0 <= i < a implies key_lt(self.at(i), *key) by {
                    if cmp == 2 && i < mid { key_transitive(self.at(i), self.at(mid as int), *key); }
                }
                assert forall|i:int| b <= i < self.order.len() implies key_lt(*key, self.at(i)) by {
                    if cmp == 1 && mid < i { key_transitive(*key, self.at(mid as int), self.at(i)); }
                }
            }
            lo = a as usize;
            hi = b as usize;
        }
        Err(lo)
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
        match self.lookup(&key) {
            Ok(first) => first,
            Err(p) => {
                self.insert(p, key, slot);
                slot
            }
        }
    }

    // The ordinary table records the local SSA position. An equivalent
    // representative is only considered when the exact key is absent.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).valid(), old(self).entries().len() == old(nodes).len(),
            forall|i:int| 0 <= i < old(nodes).len() ==>
                old(self).entries()[i].1 == i && old(nodes)@[i].has_key(old(self).entries()[i].0),
            base + old(nodes).len() <= 4096, body <= old(nodes).len(),
            old(cache).aligned(old(nodes)@.take(body as int)),
        ensures final(self).valid(), final(self).entries().len() == final(nodes).len(),
            forall|i:int| 0 <= i < final(nodes).len() ==>
                final(self).entries()[i].1 == i && final(nodes)@[i].has_key(final(self).entries()[i].0),
            base + final(nodes).len() <= 4096,
            final(cache).aligned(final(nodes)@.take(body as int)),
            final(nodes)@.take(body as int) == old(nodes)@.take(body as int),
            (*old(cache) is Off || old(nodes).len() != body) ==> *final(cache) == *old(cache),
            match r {
                Intern::Source(_) => *final(cache) is Ready && old(nodes).len() == body && alternate(r,node,old(nodes)@),
                Intern::Reuse(i) => old(nodes)@[i as int] == node || old(nodes)@[i as int] == node.exchanged()
                    || alternate(r,node,old(nodes)@),
                Intern::Full => base + old(nodes).len() == 4096,
                _ => true,
            },
            match r {
                Intern::Append(i) => i == old(nodes).len() && final(nodes)@ == old(nodes)@.push(node),
                Intern::Reuse(i) => i < old(nodes).len() && final(nodes)@ == old(nodes)@,
                _ => final(nodes)@ == old(nodes)@,
            },
            forall|i:int| 0 <= i < old(nodes).len()
                && (old(nodes)@[i] == node || old(nodes)@[i] == node.exchanged())
                ==> r == Intern::Reuse(i as usize),
    ))]
    pub fn record(&mut self, nodes: &mut Vec<Node>, node: Node, base: usize, body: usize,
                  cache: &mut WordCache) -> Intern {
        let key = node.lookup_key();
        let found = self.lookup(&key);
        let earlier = match found { Ok(slot) => slot, Err(_) => nodes.len() };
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
        let action = intern(nodes, node, base, body, earlier, cache);
        if let (Intern::Append(i), Err(p)) = (&action, found) {
            self.insert(p, key, *i);
        }
        action
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires old(self).valid(), count <= old(self).entries().len(),
        ensures final(self).valid(), final(self).entries() == old(self).entries().take(count as int),
    ))]
    pub fn rewind(&mut self, count: usize) {
        while self.rows.len() > count {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                verus_proof_expr!(self.valid()),
                count <= self.rows.len(),
                verus_proof_expr!(self.rows.len() <= old(self).entries().len()),
                verus_proof_expr!(self.entries() == old(self).entries().take(self.rows.len() as int)),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases((self.rows.len(),));
            self.pop();
        }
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
    requires base + used <= 4096, earlier <= used, body <= used,
        match lookup { Lookup::Equivalent(i) => i < body, _ => true },
    ensures ({
        let fresh = (if base + used < 4096 { 4u64 } else { 0u64 }, used);
        r == if earlier < used { (3u64,earlier) } else if used != body { fresh }
            else { match lookup {
                Lookup::Direct => fresh,
                Lookup::Contract => (1u64,used),
                Lookup::Source(_) => (2u64,used),
                Lookup::Equivalent(i) => (3u64,i),
            } }
    }),
))]
fn position(base: usize, used: usize, earlier: usize, body: usize, lookup: Lookup) -> (u64,usize) {
    let (mode, other) = match lookup {
        Lookup::Direct => (0u64, 0usize),
        Lookup::Contract => (1, 0),
        Lookup::Source(_) => (2, 0),
        Lookup::Equivalent(i) => (3, i),
    };
    let (_, [action,slot]) = generated_ssa::omega_intern([
        base as u64, used as u64, earlier as u64, body as u64, mode, other as u64,
    ]);
    (action,slot as usize)
}

// Retain the exact search result across the one optional read of the
// frozen body's representatives. The directory is unchanged until append.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires base + old(nodes).len() <= 4096, body <= old(nodes).len(), earlier <= old(nodes).len(),
        old(cache).aligned(old(nodes)@.take(body as int)),
    ensures final(cache).aligned(final(nodes)@.take(body as int)),
        final(nodes)@.take(body as int) == old(nodes)@.take(body as int),
        ({
            let n = old(nodes).len();
            let fresh = if base + n < 4096 { Intern::Append(n as usize) } else { Intern::Full };
            if earlier < n { r == Intern::Reuse(earlier) && *final(cache) == *old(cache) }
            else if n != body || *old(cache) is Off { r == fresh && *final(cache) == *old(cache) }
            else { *final(cache) is Ready && (r == fresh || alternate(r,node,old(nodes)@)) }
        }),
        match r {
            Intern::Append(i) => i == old(nodes).len() && final(nodes)@ == old(nodes)@.push(node),
            Intern::Reuse(i) => i < old(nodes).len() && final(nodes)@ == old(nodes)@,
            _ => final(nodes)@ == old(nodes)@,
        },
        base + final(nodes).len() <= 4096,
))]
pub fn intern(nodes: &mut Vec<Node>, node: Node, base: usize, body: usize,
    earlier: usize, cache: &mut WordCache) -> Intern
{
    let used = nodes.len();
    let mut view = if matches!(cache, WordCache::Off) { Lookup::Direct } else { Lookup::Contract };
    let mut step = position(base, used, earlier, body, view);
    if step.0 == 1 {
        #[cfg(verus_keep_ghost)]
        proof! { assert(ext_equal(nodes@.take(body as int), nodes@)); }
        cache.prepare(nodes);
        let WordCache::Ready(w) = cache else { unreachable!() };
        view = w.lookup(node);
        step = position(base, used, earlier, body, view);
    }
    let (action,slot) = step;
    if action == 0 { return Intern::Full; }
    if action == 2 {
        let Lookup::Source(a) = view else { unreachable!() };
        return Intern::Source(a);
    }
    if action == 3 { return Intern::Reuse(slot); }
    nodes.push(node);
    #[cfg(verus_keep_ghost)]
    proof! { assert(ext_equal(nodes@.take(body as int), old(nodes)@.take(body as int))); }
    Intern::Append(slot)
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

impl Node {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r == predicate_node(*self),
    ))]
    pub fn input_borrow(&self) -> bool {
        generated_ssa::omega_parts([self.ordered().0]).1[3] == 1
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r.0 <= 6, match self {
            Node::Binary(op, a, b) => r.0 == (if op == Op::Add { 0int } else { 3int })
                && r.1 == a && r.2 == b && r.3 == Atom::Param(0) && r.4 == Atom::Param(0),
            Node::Limb { op, x, y, carry, high } =>
                r.0 == (if op == Op::Add { 1int } else { 4int }) + high as int
                && r.1 == x && r.2 == y && r.3 == carry && r.4 == Atom::Param(0),
            Node::Select { left, right, yes, no } =>
                r.0 == 6 && r.1 == left && r.2 == right && r.3 == yes && r.4 == no,
        },
    ))]
    pub(crate) fn ordered(self) -> (u64, Atom, Atom, Atom, Atom) {
        let pad = Atom::Param(0);
        let (kind, sub, high, a, b, c, d) = match self {
            Node::Binary(op, a, b) => (0, matches!(op, Op::Sub), false, a, b, pad, pad),
            Node::Limb { op, x, y, carry, high } => (1, matches!(op, Op::Sub), high, x, y, carry, pad),
            Node::Select { left, right, yes, no } => (2, false, false, left, right, yes, no),
        };
        let tag = generated_ssa::omega_opcode([kind, sub as u64, high as u64]).1[0];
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
        let ((ta, a), (tb, b), (tc, c), (td, d)) = (key(a), key(b), key(c), key(d));
        generated_expr::omega_node_key([tag, ta, a, tb, b, tc, c, td, d]).1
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
    ensures r == (match atom {
        Atom::Const(0) => Some(old),
        Atom::Temp(i) if i >= limit => None,
        _ if old + count <= u64::MAX => Some((old + count) as u64),
        _ => None,
    }),
        r.is_some() ==> forall|read: spec_fn(Atom) -> nat| read(Atom::Const(0)) == 0 ==>
            #[trigger] weight((atom, r.unwrap()), read) ==
                weight((atom, old), read) + weight((atom, count), read),
))]
pub fn sum_source(atom: Atom, limit: usize, old: u64, count: u64) -> Option<u64> {
    let (tag, value) = key(atom);
    match generated_word::omega_sum_source([tag, value, limit as u64, old, count]).1[0] {
        1 => {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(atom == Atom::Const(0));
                assert forall|read: spec_fn(Atom) -> nat| read(Atom::Const(0)) == 0 implies
                    #[trigger] weight((atom, count), read) == 0 by {
                    assert(read(atom) == 0);
                    assert(read(atom) * count == 0) by(nonlinear_arith)
                        requires read(atom) == 0;
                }
            }
            Some(old)
        }
        2 => {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|read: spec_fn(Atom) -> nat|
                    #[trigger] weight((atom, (old + count) as u64), read) ==
                        weight((atom, old), read) + weight((atom, count), read) by {
                    let x = read(atom);
                    assert(x * (old + count) == x * old + x * count) by(nonlinear_arith);
                }
            }
            Some(old + count)
        }
        _ => None,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == (left == right)))]
fn sum_term(left: u64, right: u64) -> bool {
    generated_word::omega_sum_term([left, right]).1[0] == 1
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
        let (t, v) = key(stored);
        if generated_word::omega_same_key([tag, id, t, v]).1[0] != 1 { return None; }
        Some((i, l, r))
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(ret =>
        ensures ret.is_some() ==> forall|read:spec_fn(Atom) -> nat| #[trigger] zero_read(read) ==> {
            &&& total_weight(final(self).rows@, false, read)
                == total_weight(old(self).rows@, false, read) + weight((a,l), read)
            &&& total_weight(final(self).rows@, true, read)
                == total_weight(old(self).rows@, true, read) + weight((a,r), read)
        },
    ))]
    fn add(&mut self, a: Atom, limit: usize, l: u64, r: u64) -> Option<()> {
        let (i, left, right) = self.find(a)?;
        let row = (a, sum_source(a, limit, left, l)?, sum_source(a, limit, right, r)?);
        if i < self.rows.len() {
            self.rows[i] = row;
        } else if row.1 != 0 || row.2 != 0 {
            let (tag, id) = key(a);
            self.slots.insert(((tag as u128) << 64) | id as u128, i);
            self.rows.push(row);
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
        while i < self.rows.len() {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                i <= self.rows.len(),
                verus_proof_expr!(forall|j:int| 0 <= j < i ==>
                    (#[trigger] self.rows@[j]).1 == self.rows@[j].2),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases((self.rows.len() - i,));
            let (_, l, r) = self.rows[i];
            if !sum_term(l, r) { return false; }
            i += 1;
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
    while i > 0 {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            i <= nodes.len(),
            verus_proof_expr!(sum_state(table.rows@, nodes@, i as int, body, checked, written)),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((i,));
        i -= 1;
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
    match a {
        Atom::Temp(i) if i < roots.len() => roots[i],
        _ => a,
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
    if same_bound((a, b), (b, a)) { (a, b) } else { (x, y) }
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
    let action = generated_wiring::omega_neutral([tag, a.0, a.1, b.0, b.1]).1[0];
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
        1 => WordView::Source(left),
        2 => WordView::Source(right),
        3 => WordView::Operation(decode_node(tag, left, right,
            word_root(c, roots), word_root(d, roots)).lookup_key()),
        4 => WordView::Source(Atom::Const(0)),
        5 => WordView::Source(word_root(c, roots)),
        6 => WordView::Source(word_root(d, roots)),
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
    while words.roots.len() < body.len() {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            words.roots.len() <= body.len(), body.len() <= 4096,
            verus_proof_expr!(words.valid()),
            verus_proof_expr!(words.faithful(body@)),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((body.len()-words.roots.len(),));
        let i = words.roots.len();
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

/// Convert the generated one-based decision to a zero-based storage index.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r.is_some() == (slot <= 4096 && first <= 4096 && limit <= 4096 &&
            if bind { slot == 0 && limit < 4096 } else { first < slot <= limit }),
        r.is_some() && bind ==> r.unwrap() == limit,
        r.is_some() && !bind ==> first <= r.unwrap() < limit && r.unwrap() + 1 == slot,
))]
pub fn symbol_slot(slot: usize, first: usize, limit: usize, bind: bool) -> Option<usize> {
    if slot > 4096 || first > 4096 || limit > 4096 { return None; }
    let (_, [id]) = generated_expr::omega_symbol([
        slot as u64, first as u64, limit as u64, if bind {1} else {0},
    ]);
    if id == 0 { None } else { Some((id - 1) as usize) }
}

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
        let (mut lo, mut hi) = (0usize, self.order.len());
        while lo < hi {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                lo <= hi, hi <= self.order.len(),
                verus_proof_expr!(self.valid()),
                verus_proof_expr!(forall|i:int| 0 <= i < lo ==> precedes(self.at(i), key@)),
                verus_proof_expr!(forall|i:int| hi <= i < self.order.len() ==> precedes(key@, self.at(i))),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases((hi-lo,));
            let mid = (lo+hi)/2;
            let row = self.order[mid] as usize;
            let cmp = name_order(key, &self.keys[row]);
            let [a,b,hit] = generated_terminal::omega_probe([
                lo as u64,mid as u64,hi as u64,cmp,
            ]).1;
            if hit == 1 { return Ok(mid); }
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|i:int| 0 <= i < a implies precedes(self.at(i), key@) by {
                    if cmp == 2 && i < mid { name_transitive(self.at(i), self.at(mid as int), key@); }
                }
                assert forall|i:int| b <= i < self.order.len() implies precedes(key@, self.at(i)) by {
                    if cmp == 1 && mid < i { name_transitive(key@, self.at(mid as int), self.at(i)); }
                }
            }
            lo = a as usize;
            hi = b as usize;
        }
        Err(lo)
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
        match self.find(name.as_bytes()) {
            Ok(p) => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert forall|i:int| 0 <= i < self.keys.len()
                        && #[trigger] self.keys@[i]@ == name.spec_bytes()
                        implies self.order@[p as int] == i by {
                        let j = self.locate(i);
                        self.unique(j, p as int);
                    }
                }
                Some(self.order[p] as usize + 1)
            }
            Err(_p) => {
                #[cfg(verus_keep_ghost)]
                proof! { self.absent(name.spec_bytes(),_p as int); }
                None
            }
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.valid(),
        ensures r.is_some() == self.contains(name.spec_bytes()),
            forall|i:int| 0 <= i < self.keys.len() && #[trigger] self.keys@[i]@ == name.spec_bytes()
                ==> *r.unwrap() == self.values@[i],
    ))]
    pub(crate) fn get(&self, name: &str) -> Option<&T> {
        let slot = self.slot(name)?;
        let index = symbol_slot(slot, 0, self.values.len(), false)?;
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
        let p = match self.find(&name) {
            Ok(_) => return Err(name),
            Err(p) => p,
        };
        #[cfg(verus_keep_ghost)]
        proof! { self.absent(name@,p as int); }
        let Some(i) = symbol_slot(0, 0, self.values.len(), true) else { return Err(name) };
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
    let mut i = 0;
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            i <= a.len(), i <= b.len(),
            verus_proof_expr!(forall|j: int| 0 <= j < i ==> a@[j] == b@[j]),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((a.len() - i,));
        if i == a.len() || i == b.len() {
            let order = generated_terminal::omega_name_order([a.len() as u64, b.len() as u64]).1[0];
            #[cfg(verus_keep_ghost)]
            proof! { name_decided(a@, b@, i as int, order); }
            return order;
        }
        let order = generated_terminal::omega_name_order([a[i] as u64, b[i] as u64]).1[0];
        if order != 0 {
            #[cfg(verus_keep_ghost)]
            proof! { name_decided(a@, b@, i as int, order); }
            return order;
        }
        i += 1;
    }
}


#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires mark <= 20,
    ensures r == (if shadow { 2int } else if kind == 1 && mark != 14 { 1 } else { 0 }),
))]
pub fn identifier(kind: u64, mark: u64, shadow: bool) -> u64 {
    generated_terminal::omega_identifier([kind, mark, shadow as u64]).1[0]
}

/// Padded slots succeed even at EOF. A failed match never moves the cursor.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires pos + left <= 4096, span <= 4096,
    ensures r.0 == (if want == 0 { 1int } else if left < span { 2 }
        else if seen != want { 0 } else { 1 }),
        r.1 == (if want != 0 && r.0 == 1 { span as int } else { 0 }),
        r.1 <= left, r.2 == pos + r.1, r.2 <= 4096,
))]
fn consume(pos: usize, left: usize, span: usize, want: u64, seen: u64) -> (u64, usize, usize) {
    let (_, [event, step, next]) = generated_terminal::omega_consume([
        pos as u64, left as u64, span as u64, want, seen,
    ]);
    (event, step as usize, next as usize)
}

#[derive(Clone, Copy)]
pub struct Cursor<'a> {
    pub tokens: &'a [Token<'a>],
    pub position: usize,
}

#[derive(Clone, Copy)]
pub enum Slot<'a> {
    Span,
    Body(u64),
    Operand(u64),
    Name(&'a str),
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn padding(s: Slot<'_>) -> bool {
        match s { Slot::Body(n) | Slot::Operand(n) => n == 0, _ => false }
    }

    pub open spec fn slot_matches(s: Slot<'_>, t: Seq<Token<'_>>) -> bool {
        match s {
            Slot::Span => true,
            Slot::Body(n) => t.len() > 0 && t[0].body == n,
            Slot::Operand(n) => t.len() > 0 && t[0].operand == n,
            Slot::Name(name) => t.len() > 0 && t[0].raw.spec_bytes() == name.spec_bytes(),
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
    pub fn take(&mut self, span: usize, slot: Slot<'_>) -> Result<&'a [Token<'a>], u64> {
        let ts = self.tokens;
        let (want, seen) = match slot {
            Slot::Span => (1, 1),
            Slot::Body(n) => (n, if ts.is_empty() { 0 } else { ts[0].body }),
            Slot::Operand(n) => (n, if ts.is_empty() { 0 } else { ts[0].operand }),
            Slot::Name(name) => (1, (!ts.is_empty() &&
                name_order(ts[0].raw.as_bytes(), name.as_bytes()) == 0) as u64),
        };
        let (event, step, next) = consume(self.position, ts.len(), span, want, seen);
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
        let mut i = 0;
        while i < ts.len() {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                verus_proof_expr!(*self == *old(self)), verus_proof_expr!(ts == self.tokens),
                verus_proof_expr!(self.position + ts.len() <= 4096),
                open > 0, i <= ts.len(),
                verus_proof_expr!(forall|k: int| 0 <= k < i ==> #[trigger] ts[k].body != open),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases(ts.len() - i);
            let (event, step, next) = consume(self.position, ts.len(), i + 1, open, ts[i].body);
            if event == 1 {
                let post = Self { tokens: &ts[..i], position: self.position };
                self.tokens = &ts[step..];
                self.position = next;
                return Some(post);
            }
            i += 1;
        }
        None
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.position + self.tokens.len() <= 4096,
        ensures ({
            let start = if declaration { 1int } else { 0 };
            let n = end - self.position;
            &&& r.is_some() == (2 * start < n <= self.tokens.len())
            &&& r.is_some() ==> r.unwrap()@ == self.tokens@.subrange(start, n - start)
        }),
    ))]
    pub fn path(&self, end: usize, declaration: bool) -> Option<&'a [Token<'a>]> {
        if end <= self.position { return None; }
        let count = end - self.position;
        if count > self.tokens.len() { return None; }
        let (_, [ok, lo, hi]) = generated_terminal::omega_capture([count as u64, declaration as u64]);
        if ok == 0 { None } else { Some(&self.tokens[lo as usize..hi as usize]) }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == (a.len() == b.len() && forall|k: int| 0 <= k < a.len()
        ==> #[trigger] a[k].raw.spec_bytes() == b[k].raw.spec_bytes()),
))]
pub fn same_path(a: &[Token<'_>], b: &[Token<'_>]) -> bool {
    if a.len() != b.len() { return false; }
    let mut i = 0;
    while i < a.len() {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            a.len() == b.len(), i <= a.len(),
            verus_proof_expr!(forall|k: int| 0 <= k < i
                ==> #[trigger] a[k].raw.spec_bytes() == b[k].raw.spec_bytes()),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases(a.len() - i);
        if name_order(a[i].raw.as_bytes(), b[i].raw.as_bytes()) != 0 { return false; }
        i += 1;
    }
    true
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures ext_equal(r, [1u64,18,19,14,10,if delimiter == b'[' { 9u64 }
        else if delimiter == b']' { 10 } else if delimiter == b',' { 8 } else { 0 }]),
))]
pub fn layout(delimiter: u8) -> [u64; 6] {
    generated_terminal::omega_layout([delimiter as u64]).1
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
    let (_, [look]) = generated_scanner::omega_lead([
        word.len() as u64, decl_byte(word, 0), decl_byte(word, 1), decl_byte(word, 2),
        decl_byte(word, 3), decl_byte(word, 4), decl_byte(word, 5),
    ]);
    generated_decl::omega_step([state, look, exports as u64]).1[0]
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
        let (_, [event]) = generated_scanner::omega_probe([
            want, decl_byte(word, i), i as u64, word.len() as u64,
        ]);
        if event != 2 {
            #[cfg(verus_keep_ghost)]
            proof! {
                if event == 1 { vstd::assert_seqs_equal!(word@, declaration_text(state)); }
            }
            return event == 1;
        }
        i += 1;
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
            else if state == 4 { 10 } else if state == 9 { 11 }
            else if state == 26 || state == 27 { 12 } else { 1 }),
        r.0 == 0 ==> state <= 27,
        r.0 >= 10 ==> word.len() > 0,
        r.1 == (if r.0 == 10 { exports } else { first }), r.2 == exports,
))]
pub fn declaration_read(state: u64, word: &[u8], binder: &[u8], first: usize, exports: usize)
    -> (u64, usize, usize)
{
    let action = declaration_action(state);
    let same = match action {
        0 => declaration_matches(state, word),
        7 => !binder.is_empty() && name_order(word, binder) == 0,
        _ => true,
    };
    let (_, [read, begin, limit]) = generated_decl::omega_scope([
        state, first as u64, exports as u64, action, same as u64,
    ]);
    (read, begin as usize, limit as usize)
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
        r.0 == 6 ==> read == 6 && 1 <= r.2 <= 4096 && !seen[(r.2 - 1) as int],
        r.1 == (if r.0 == 1 || r.0 == 5 || r.0 == 6 || 10 <= r.0 <= 12 { 1int } else { 0 }),
        r.1 > 0 ==> word.len() > 0,
))]
fn declaration_advance(read: u64, word: &[u8], kind: u64, mark: u64, seen: &[bool; 4096])
    -> (u64, usize, u64)
{
    let (_, [name, check_type, width]) = generated_scanner::omega_declaration_facts([read]);
    let valid = name == 1 && identifier(kind, mark, false) == 1;
    let builtin = check_type == 1 && matches!(type_form(word, true, 0, 0, 0), TypeForm::Invalid);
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
    let duplicate = w > 0 && w <= 4096 && seen[w as usize - 1];
    let [op, step] = generated_decl::omega_advance([
        read, word.is_empty() as u64, valid as u64, builtin as u64,
        number.is_some() as u64, w, duplicate as u64,
    ]).1;
    (op, step as usize, w)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires role <= 2,
    ensures r.0 == (if !same { 0int } else if role == 0 { 1 } else { 2 }),
        r.1 == (used || (same && role == 2)),
))]
pub fn parameter(same: bool, role: u64, used: bool) -> (u64, bool) {
    let (_, [action, seen]) = generated_decl::omega_parameter([same as u64, role, used as u64]);
    (action, seen == 1)
}

pub enum Heading<'a> {
    End,
    Module(&'a [Token<'a>], usize),
    Alias(&'a str, Type),
    Group(&'a str, Vec<u64>, usize, usize),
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

    pub open spec fn pending_alias<'a>(head: Cursor<'a>, types: &Symbols<Type>, ty: Type, i: usize) -> bool {
        exists|a: Cursor<'a>, b: Cursor<'a>| {
            &&& suffix_of(head,a) && a.position == head.position + 3
            &&& #[trigger] reads(a,b,None,*types,false,ty,false)
            &&& suffix_of(head,b) && b.position == head.position + i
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
    // Resolve the type on a private cursor. Only the closing operation
    // can commit the whole alias to the declaration stream.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires first <= exports <= 4096, types.checked_types(),
            old(self).position + old(self).tokens.len() <= 4096,
            forall|k: int| 0 <= k < old(self).tokens.len() ==>
                #[trigger] old(self).tokens[k].operand <= 20
                && old(self).tokens[k].raw.spec_bytes().len() > 0,
        ensures
            r.is_err() ==> *final(self) == *old(self),
            r.is_ok() ==> {
                let n = final(self).position - old(self).position;
                let ts = old(self).tokens@;
                &&& 0 <= n <= ts.len()
                &&& final(self).tokens@ == ts.skip(n)
                &&& match r.unwrap() {
                    Heading::End => n == 0 && ts.len() == 0 && exports > 0,
                    Heading::Module(path, begin) => n >= 3 && begin == exports
                        && path@ == ts.subrange(1, n - 1)
                        && ts[n - 1].raw.spec_bytes() == seq![b';'],
                    Heading::Alias(name,ty) => n >= 5 && name == ts[1].raw
                        && ts[2].raw.spec_bytes() == seq![b'='] && input_type(ty)
                        && ts[n-1].raw.spec_bytes() == seq![b';']
                        && pending_alias(*old(self),types,ty,(n-1) as usize),
                    Heading::Group(key, widths, start, limit) => start == first && limit == exports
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
    pub(crate) fn heading(&mut self, first: usize, exports: usize, types: &Symbols<Type>)
        -> Result<Heading<'a>, StreamError<'a>>
    {
        use StreamError::{Grammar, Signature};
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
                first <= exports, exports <= 4096, i <= ts.len(),
                verus_proof_expr!(types.checked_types() && alias.is_some() == (state == 8)),
                verus_proof_expr!(state == 8 ==> i >= 4 && ts[2].raw.spec_bytes() == seq![b'=']
                    && input_type(alias.unwrap()) && pending_alias(*self,types,alias.unwrap(),i)),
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
            let (word, kind, mark) = if i == ts.len() { ("", 0, 0) }
                else { (ts[i].raw, ts[i].kind, ts[i].operand) };
            state = declaration(state, word.as_bytes(), exports);
            let (read, begin, limit) = declaration_read(state, word.as_bytes(), key.as_bytes(), first, exports);
            let (op, step, w) = declaration_advance(read, word.as_bytes(), kind, mark, &seen);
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
                    let (ty,_) = at.resolved_type(types,None,false).map_err(|e| Signature(e,word))?;
                    alias = Some(ty);
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        type_suffix(*self,start,at);
                        assert(reads(start,at,None,*types,false,ty,false));
                    }
                    i = at.position - self.position;
                    continue;
                }
                5 => key = word,
                6 => {
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        assert(!widths@.contains(w));
                        extended_widths(widths@, w);
                    }
                    seen[w as usize - 1] = true;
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
                    proof! { assert(state == 4 && i >= 2 && next == i + 1); }
                    let path = self.path(self.position + next, true).unwrap();
                    self.take(next, Slot::Span).unwrap();
                    return Ok(Heading::Module(path, begin));
                }
                11 => {
                    let ty = alias.unwrap();
                    self.take(next, Slot::Span).unwrap();
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        assert(pending_alias(*old(self),types,ty,i));
                        assert(self.position == old(self).position + i + 1);
                        assert(ts[i as int].raw.spec_bytes() == seq![b';']);
                    }
                    return Ok(Heading::Alias(ts[1].raw,ty));
                }
                12 => {
                    self.take(next, Slot::Span).unwrap();
                    return Ok(Heading::Group(key, widths, begin, limit));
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
    pub(crate) trait GroupTrace {
        spec fn spelling(&self) -> Seq<u8>;
    }
    pub open spec fn group_width(ws: Seq<u64>, i: int) -> Option<u64> {
        if ws.len() == 0 { None } else { Some(ws[i]) }
    }
}
#[cfg(not(verus_keep_ghost))]
pub(crate) trait GroupTrace {}
#[cfg(not(verus_keep_ghost))]
impl<T> GroupTrace for T {}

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
    if action == 0 { return Err(ExportError::Unused); }
    if action == 1 { return Err(ExportError::Capacity); }
    let (digits,first) = match width {
        Some(w) => decimal(w as u128,false),
        None => ([0u8;40],40usize),
    };
    let [sep,letter,offset] = generated_decl::omega_export_name([action,first as u64]).1;
    let mut key = Vec::new();
    key.extend_from_slice(name.as_bytes());
    #[cfg(verus_keep_ghost)]
    proof! { assert(ext_equal(key@,name.spec_bytes())); }
    if offset < 40 {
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

pub(crate) struct Exports<'a,T> {
    pub(crate) funcs: Symbols<T>,
    pub(crate) paths: Vec<&'a [Token<'a>]>,
    #[cfg(verus_keep_ghost)]
    pub(crate) history: Ghost<Seq<Option<u64>>>,
}

#[cfg(verus_keep_ghost)]
verus! {
    impl<'a,T:GroupTrace> Exports<'a,T> {
        pub closed spec fn widths(&self) -> Seq<Option<u64>> { self.history@ }

        pub closed spec fn aligned(&self) -> bool {
            &&& self.funcs.valid()
            &&& self.funcs.values.len() == self.paths.len() == self.widths().len()
            &&& forall|i:int| 0 <= i < self.paths.len() ==>
                #[trigger] self.funcs.keys@[i]@ == self.funcs.values@[i].spelling()
        }
    }
}

pub(crate) trait GroupHost<'a>: GroupTrace + Sized {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires prior.aligned(), base <= 4096, first <= limit <= 4096,
            old(at).position + old(at).tokens.len() <= 4096,
        ensures r.is_ok() ==> suffix_of(*old(at),*final(at))
            && final(at).position > old(at).position && r.unwrap().2 + base <= 4096,
    ))]
    fn read_body(prior: &Exports<'a,Self>, at: &mut Cursor<'a>, types: &Symbols<Type>,
        binding: Option<(&'a str,u64)>, first: usize, limit: usize, base: usize)
        -> Result<(Self,bool,usize),String>;

    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r.spec_bytes() == self.spelling(),))]
    fn name(&self) -> &str;

    #[cfg_attr(verus_keep_ghost, verus_spec(ensures final(self).spelling() == bytes@,))]
    fn rename(&mut self, bytes: &[u8]);

    fn export_error(reason: ExportError, key: &str, name: &[u8]) -> String;
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.aligned(), r.widths().len() == 0,
))]
pub(crate) fn exports<'a,T:GroupHost<'a>>() -> Exports<'a,T> {
    Exports {
        funcs: symbols(), paths: Vec::new(),
        #[cfg(verus_keep_ghost)]
        history: verus_exec_expr!(Ghost(Seq::empty())),
    }
}

impl<'a,T:GroupHost<'a>> Exports<'a,T> {

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r@ == self.funcs.values@,
    ))]
    pub(crate) fn finish(self) -> Vec<T> { self.funcs.values }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).aligned(), action <= 3,
            action == 2 ==> width.is_none(), action == 3 ==> width.is_some(),
        ensures final(self).aligned(),
            r.is_err() ==> *final(self) == *old(self),
            r.is_ok() ==> {
                let i = old(self).paths.len() as int;
                &&& action >= 2
                &&& final(self).widths() == old(self).widths().push(width)
                &&& final(self).paths@ == old(self).paths@.push(module)
                &&& final(self).funcs.values@.take(i) == old(self).funcs.values@
                &&& final(self).funcs.keys@.take(i) == old(self).funcs.keys@
                &&& named_export(item.spelling(),width,final(self).funcs.keys@[i]@)
                &&& width.is_none() ==> final(self).funcs.values@[i] == item
            },
    ))]
    pub(crate) fn export(&mut self, item: T, module: &'a [Token<'a>], key: &str,
        width: Option<u64>, action: u64) -> Result<(),String>
    {
        let bytes = match export_key(item.name(),width,action) {
            Ok(bytes) => bytes,
            Err(e) => return Err(T::export_error(e,key,item.name().as_bytes())),
        };
        let mut unit = item;
        if width.is_some() { unit.rename(&bytes); }
        if let Err(taken) = self.funcs.try_bind(bytes,unit) {
            return Err(T::export_error(ExportError::Duplicate,key,&taken));
        }
        self.paths.push(module);
        #[cfg(verus_keep_ghost)]
        proof! {
            self.history = Ghost(old(self).widths().push(width));
            let n = old(self).paths.len() as int;
            assert(ext_equal(self.funcs.values@.take(n),old(self).funcs.values@));
            assert(ext_equal(self.funcs.keys@.take(n),old(self).funcs.keys@));
            assert forall|i:int| 0 <= i < self.paths.len() implies
                #[trigger] self.funcs.keys@[i]@ == self.funcs.values@[i].spelling() by {
                if i < n { assert(old(self).funcs.keys@[i]@ == old(self).funcs.values@[i].spelling()); }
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
    requires size <= 4096, body <= 4096, copies <= 4096, base + added <= 4096,
        !named ==> copies == 0,
    ensures r.0 == (if !named { 2int } else if !used { 0 }
            else if size + copies * body > 4096 { 1 } else { 3 }),
        r.1 == size + copies * body, r.2 == base + added,
        r.0 >= 2 ==> r.1 <= 4096,
))]
fn publish(named: bool, used: bool, size: usize, copies: usize, body: usize,
    base: usize, added: usize) -> (u64,usize,usize)
{
    #[cfg(verus_keep_ghost)]
    proof! { assert(copies * body <= 16777216) by(nonlinear_arith)
        requires copies <= 4096, body <= 4096; }
    let [action,total,nodes] = generated_decl::omega_publish([
        named as u64, used as u64, size as u64, (copies * body) as u64, base as u64, added as u64,
    ]).1;
    (action,total as usize,nodes as usize)
}

impl<'a> Cursor<'a> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).position + old(self).tokens.len() <= 4096,
            old(host).aligned(), first <= limit <= 4096, ws.len() <= 4096, size <= 4096, base <= 4096,
        ensures r.is_ok() ==> {
            let n = if ws.len() == 0 { 1int } else { ws.len() as int };
            let start = old(host).widths().len();
            &&& suffix_of(*old(self),*final(self))
            &&& final(self).position > old(self).position
            &&& size <= r.unwrap().0 <= 4096 && base <= r.unwrap().1 <= 4096
            &&& final(host).aligned()
            &&& final(host).widths().len() == start + n
            &&& final(host).widths().take(start as int) == old(host).widths()
            &&& forall|j:int| 0 <= j < n ==> #[trigger] final(host).widths()[start+j] == group_width(ws@,j)
        },
    ))]
    pub(crate) fn expand_group<T: GroupHost<'a>>(&mut self, host: &mut Exports<'a,T>,
        types: &Symbols<Type>, module: &'a [Token<'a>], key: &'a str,
        ws: &[u64], first: usize, limit: usize, size: usize, base: usize) -> Result<(usize,usize),String>
    {
        let (mut i, mut total, mut nodes) = (0usize, size, base);
        loop {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                verus_proof_expr!(host.aligned()),
                first <= limit, limit <= 4096, ws.len() <= 4096,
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
            let binding = match width { Some(w) => Some((key,w)), None => None };
            let (item, used, added) = T::read_body(host,&mut end,types,binding,first,limit,nodes)?;
            let (action, charged, after) = publish(width.is_some(),used,total,copies,
                end.position - self.position,nodes,added);
            host.export(item,module,key,width,action)?;
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(ext_equal(host.widths().take(old(host).widths().len() as int),old(host).widths()));
                assert(host.widths()[old(host).widths().len()+i] == group_width(ws@,i as int));
            }
            if next == 0 {
                *self = end;
                return Ok((charged,after));
            }
            i = next;
            total = charged;
            nodes = after;
        }
    }
}

#[derive(Debug)]
pub(crate) enum StreamError<'a> {
    Grammar(DeclError<'a>),
    Signature(SignatureError<'a>, &'a str),
    Duplicate,
    Body(String),
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn marked_stream(c: Cursor<'_>) -> bool {
        &&& marked_types(c)
        &&& forall|i:int| 0 <= i < c.tokens.len() ==> #[trigger] c.tokens[i].raw.spec_bytes().len() > 0
    }

    proof fn stream_suffix(a: Cursor<'_>, b: Cursor<'_>)
        requires marked_stream(a), suffix_of(a,b),
        ensures marked_stream(b),
    {
        type_suffix(a,a,b);
        assert forall|i:int| 0 <= i < b.tokens.len() implies
            #[trigger] b.tokens[i].raw.spec_bytes().len() > 0 by {
            assert(b.tokens[i] == a.tokens[i + b.position - a.position]);
        }
    }
}

impl<'a> Cursor<'a> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires marked_stream(*old(self)), old(self).position == 0, old(host).widths().len() == 0, old(host).aligned(),
        ensures r.is_ok() ==> final(self).tokens.len() == 0
            && final(self).position == old(self).tokens.len()
            && final(host).aligned() && 0 < final(host).widths().len() <= final(self).position,
    ))]
    pub(crate) fn declarations<T: GroupHost<'a>>(&mut self, host: &mut Exports<'a,T>)
        -> Result<(),StreamError<'a>>
    {
        use StreamError::*;
        let mut types: Symbols<Type> = symbols();
        let mut module: &'a [Token<'a>] = &[];
        let (mut first, mut nodes) = (0usize,0usize);
        let mut size = self.tokens.len();
        loop {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                verus_proof_expr!(marked_stream(*self) && types.checked_types()),
                verus_proof_expr!(self.position + self.tokens.len() == old(self).tokens.len()),
                verus_proof_expr!(host.aligned() && first <= host.widths().len() <= self.position),
                size <= 4096, nodes <= 4096,
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases(self.tokens.len());
            #[cfg(verus_keep_ghost)]
            let before = *self;
            let head = self.heading(first,host.paths.len(),&types)?;
            #[cfg(verus_keep_ghost)]
            proof! { stream_suffix(before,*self); }
            #[cfg(verus_keep_ghost)]
            let rest = *self;
            match head {
                Heading::End => return Ok(()),
                Heading::Module(path,begin) => {
                    types = symbols();
                    module = path;
                    first = begin;
                }
                Heading::Alias(name,ty) => {
                    let mut key = Vec::new();
                    key.extend_from_slice(name.as_bytes());
                    if types.bind(key,ty).is_none() { return Err(Duplicate); }
                }
                Heading::Group(key,widths,start,limit) => {
                    let totals = self.expand_group(host,&types,module,key,&widths,start,limit,size,nodes)
                        .map_err(|e| Body(e))?;
                    #[cfg(verus_keep_ghost)]
                    proof! { stream_suffix(rest,*self); }
                    size = totals.0;
                    nodes = totals.1;
                }
            }
        }
    }
}

// Whole productions specify the order independently of the per-slot
// selects in the generated code. Zero is an empty instruction.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires kind <= 2,
    ensures
        kind == 0 ==> ext_equal(r, [33u64,12,0,0]),
        kind == 1 ==> ext_equal(r, [31u64,25,32,28]),
        kind == 2 ==> ext_equal(r, [31u64,25,32,0]),
))]
pub fn body_frame(kind: u64) -> [u64; 4] {
    generated_body::omega_frame([kind]).1
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == (if 1 <= n <= 64 { n as int } else { 0int }),
))]
fn range_extent(n: u64) -> usize {
    generated_body::omega_extent([n]).1[0] as usize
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
        let t = match self.take(1, Slot::Span) {
            Ok(ts) => &ts[0],
            Err(_) => return Err(SignatureError::Type(TypeError::Eof)),
        };
        #[cfg(verus_keep_ghost)]
        proof! { type_suffix(*old(self),*old(self),*self); }
        match identifier(t.kind,t.operand,bound_spelling(t.raw,binding)) {
            1 => Ok(t.raw),
            2 => Err(SignatureError::Shadow(t.raw)),
            _ => Err(SignatureError::Identifier(t.raw)),
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires marked_types(*old(self)), names.valid(),
            marks[0] == 31 && marks[1] == 25 && marks[2] == 32 && (marks[3] == 28 || marks[3] == 0),
        ensures r.is_ok() ==> {
            let (name,n) = r.unwrap();
            let ts = old(self).tokens@;
            &&& ts.len() >= (if marks[3] == 28 { 6int } else { 5 })
            &&& well_named(ts[0],binding) && ts[0].raw == name && !names.contains(name.spec_bytes())
            &&& ts[1].body == 31 && ts[2].body == 25 && ts[3].body == 32
            &&& argument_value(ts[4].raw.spec_bytes(),binding) == Some(n as u64) && 1 <= n <= 64
            &&& marks[3] == 28 ==> ts[5].body == 28
            &&& final(self).position == old(self).position + (if marks[3] == 28 { 6int } else { 5 })
            &&& suffix_of(*old(self),*final(self)) && marked_types(*final(self))
        },
    ))]
    fn read_range(&mut self, names: &Symbols<Value>, binding: Option<(&[u8],u64)>,
        marks: [u64;4]) -> Result<(&'a str,usize),HeaderError<'a>>
    {
        use HeaderError::*;
        let index = match self.binder(binding) {
            Ok(name) => name,
            Err(e) => return Err(Signature(e)),
        };
        if names.get(index).is_some() { return Err(Index(index)); }
        let [start,zero,dots,arrow] = marks;
        if self.take(1,Slot::Body(start)).is_err() { return Err(Body(start)); }
        if self.take(1,Slot::Body(zero)).is_err() { return Err(Body(zero)); }
        if self.take(1,Slot::Body(dots)).is_err() { return Err(Body(dots)); }
        let raw = match self.take(1,Slot::Span) {
            Ok(ts) => ts[0].raw,
            Err(_) => return Err(Signature(SignatureError::Type(TypeError::Eof))),
        };
        let Some(value) = number_argument(raw.as_bytes(),binding,false,false).0 else {
            return Err(Signature(SignatureError::Type(TypeError::Literal)));
        };
        let n = range_extent(value);
        if n == 0 { return Err(Extent); }
        if self.take(1,Slot::Body(arrow)).is_err() { return Err(Body(arrow)); }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(ext_equal(self.tokens@,old(self).tokens@.skip(self.position-old(self).position)));
            type_suffix(*old(self),*old(self),*self);
        }
        Ok((index,n))
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires marked_types(*old(self)), 1 <= mark <= 20,
        ensures r.is_ok() ==> suffix_of(*old(self),*final(self))
            && final(self).position == old(self).position + 1 && marked_types(*final(self))
            && old(self).tokens.len() > 0 && old(self).tokens[0].operand == mark,
    ))]
    fn fold_mark(&mut self, mark: u64) -> Result<(),HeaderError<'a>> {
        if self.take(1,Slot::Operand(mark)).is_err() {
            let got = if self.tokens.is_empty() { "" } else { self.tokens[0].raw };
            return Err(HeaderError::Signature(SignatureError::Mark(mark,got)));
        }
        #[cfg(verus_keep_ghost)]
        proof! { type_suffix(*old(self),*old(self),*self); }
        Ok(())
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires marked_types(*old(self)), src.names.valid(), src.types.checked_types(),
        ensures r.is_ok() ==> {
            let (index,n,state,ty,seen) = r.unwrap();
            let ts = old(self).tokens@;
            let last = final(self).position - old(self).position - 1;
            &&& suffix_of(*old(self),*final(self)) && marked_types(*final(self))
            &&& 10 <= last < ts.len()
            &&& ts[0].operand == 1 && ts[6].operand == 8 && ts[8].operand == 18 && ts[last].operand == 19
            &&& well_named(ts[1],src.binding) && ts[1].raw == index
            &&& well_named(ts[7],src.binding) && ts[7].raw == state
            &&& !src.names.contains(index.spec_bytes()) && !src.names.contains(state.spec_bytes())
            &&& state.spec_bytes() != index.spec_bytes()
            &&& ts[2].body == 31 && ts[3].body == 25 && ts[4].body == 32
            &&& argument_value(ts[5].raw.spec_bytes(),src.binding) == Some(n as u64) && 1 <= n <= 64
            &&& input_type(ty)
            &&& type_read(ts.skip(9),src.binding,src.used_width,last-9,Ok((TypeUse::Builtin(ty),seen)))
                || (src.types.defines(ts[9].raw.spec_bytes(),ty)
                    && type_read(ts.skip(9),src.binding,src.used_width,last-9,Ok((TypeUse::Alias(ts[9].raw),seen))))
        },
    ))]
    fn fold_header(&mut self, src: &OperandScope<'_>)
        -> Result<(&'a str,usize,&'a str,Type,bool),HeaderError<'a>>
    {
        let [open,comma,colon,equal] = operand_form(true);
        self.fold_mark(open)?;
        let (index,n) = self.read_range(src.names,src.binding,body_frame(2))?;
        self.fold_mark(comma)?;
        let state = match self.binder(src.binding) {
            Ok(name) => name,
            Err(e) => return Err(HeaderError::Signature(e)),
        };
        let alias = name_order(state.as_bytes(),index.as_bytes()) == 0;
        if !fresh_state(alias,src.names.get(state).is_some()) { return Err(HeaderError::State); }
        self.fold_mark(colon)?;
        #[cfg(verus_keep_ghost)]
        proof! { assert(ext_equal(self.tokens@,old(self).tokens@.skip(9))); }
        let (ty,seen) = match self.resolved_type(src.types,src.binding,src.used_width) {
            Ok(pair) => pair,
            Err(e) => return Err(HeaderError::Signature(e)),
        };
        self.fold_mark(equal)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(ext_equal(self.tokens@,old(self).tokens@.skip(self.position-old(self).position)));
        }
        Ok((index,n,state,ty,seen))
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires mode <= 4, look <= 33,
    ensures
        mode == 0 && look == 15 ==> ext_equal(r, [15u64,2]),
        mode == 0 && look != 15 ==> ext_equal(r, [16u64,1]),
        mode == 1 ==> ext_equal(r, [17u64,3]),
        2 <= mode <= 3 ==> r[0] == (if empty { 34int } else { 0 }) && r[1] == (if look == 17 { 3int }
            else if mode == 3 && look == 16 { 1 } else if mode == 3 && look == 15 { 2 } else { 0 }),
        mode == 4 ==> ext_equal(r, [18u64,2]),
))]
fn comparison(mode: u64, look: u64, empty: bool) -> [u64; 2] {
    generated_body::omega_comparison([mode, look, empty as u64]).1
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
    requires forall|k: int| 0 <= k < ts.len() ==>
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
    while i < ts.len() {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            i <= ts.len(), live <= 64, depth <= 64, live <= i as u64,
            !leading || (live == depth && live == i as u64),
            verus_proof_expr!(forall|k: int| 0 <= k < ts.len() ==>
                #[trigger] ts[k].body <= 33 && ts[k].raw.spec_bytes().len() > 0),
            verus_proof_expr!(forall|k: int| 0 <= k < live ==> #[trigger] ts[k].body == 5),
            verus_proof_expr!(groups(ts@, 0, true, 0, 0)
                == groups(ts@, i as int, leading, live as int, depth as int)),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases(ts.len() - i);
        let t = &ts[i];
        let (_, [left, action]) = generated_body::omega_group_scan([
            leading as u64, live, depth, t.body,
        ]);
        match action {
            1 => return Some(left),
            2 => return Some(0),
            3 => {
                if left > 64 { return None; }
                depth = left;
            }
            _ => {
                leading = false;
                depth = nesting(depth, t.raw.as_bytes()[0])?;
            }
        }
        live = left;
        i += 1;
    }
    Some(0)
}

#[derive(Debug, PartialEq, Eq)]
enum Clause {
    Finish(u64),
    Coverage,
    Close(u64),
    More,
    Read { index: Option<usize>, next: usize, strict: Option<usize> },
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires mode <= 4, n <= 64, done <= 64, depth <= 64, look <= 33, outer <= 64,
    ensures
        (r == Clause::More) == (done > 0 && mode != 4 && look == 29),
        match r {
            Clause::Close(d) => done > 0 && d + 1 == depth && (mode == 4 || look != 29),
            Clause::More => true,
            _ => (done == 0 || depth == 0) && (done == 0 || mode == 4 || look != 29)
        },
        match r {
            Clause::Read { index, next, strict } => next == done + 1 && next <= 64
                && strict == (if mode == 4 { Some(done) } else { None })
                && (strict.is_some() ==> n == guards && done < guards)
                && if n == 0 { strict.is_none() && done == 0 && index.is_none() }
                    else { done < n && index == Some(done) },
            Clause::Finish(count) => count == outer && (done == 0 || depth == 0) && done >= n && (if mode == 4 { n == guards } else { done > 0 }),
            Clause::Coverage => mode == 4 && n != guards,
            _ => true
        },
))]
fn next_clause(mode: u64, n: usize, done: usize, guards: usize, depth: u64, look: u64, outer: u64) -> Clause {
    let (_, [action, strict, next, closes]) = generated_body::omega_advance([
        mode, n as u64, done as u64, guards as u64, depth, look, outer,
    ]);
    match action {
        0 => Clause::Finish(closes),
        3 => Clause::Coverage,
        9 => Clause::Close(depth - 1),
        29 => Clause::More,
        _ => Clause::Read {
            index: if action == 1 { None } else { Some(done) },
            next: next as usize,
            strict: if strict == 1 { Some(done) } else { None },
        },
    }
}

type Conditions = Vec<(Atom, Atom)>;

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
    Host(String),
}

#[cfg(verus_keep_ghost)]
verus! {
    pub(crate) trait ClauseTrace {
        spec fn terms(&self) -> Seq<(usize,usize,Value,usize,Option<usize>,Seq<u8>)>;
        // One entry per first comparison, before clearing the strict comparison buffer.
        spec fn heads(&self) -> Seq<(Option<usize>, usize, Seq<(Atom, Atom)>, Seq<u8>)>;
    }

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

#[cfg(not(verus_keep_ghost))]
pub(crate) trait ClauseTrace {}
#[cfg(not(verus_keep_ghost))]
impl<T> ClauseTrace for T {}

pub(crate) trait ClauseHost<'a>: ClauseTrace {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires well_marked(*old(at)),
        ensures r.is_ok() ==> {
            let (v,n) = r.unwrap();
            &&& suffix_of(*old(at),*final(at)) && old(at).position < final(at).position
            &&& v.bits <= 4096 && v.lanes.len() <= 64
            &&& final(self).heads() == old(self).heads()
            &&& final(self).terms() == old(self).terms().push(
                (old(at).position,final(at).position,v,n,index,name.spec_bytes()))
        },
    ))]
    fn term(&mut self, at: &mut Cursor<'a>, width: &mut bool, name: &'a str, index: Option<usize>)
        -> Result<(Value,usize),String>;

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires p.valid(), 1 <= op <= 3, {
            let t = old(self).terms();
            let l = t[t.len()-2];
            let u = t.last();
            &&& t.len() >= 2 && l.0 == start && l.1 + 1 == u.0 && u.1 == end
            &&& l.2 == *p.left && u.2 == *p.right && l.3 == before
            &&& l.4 == index && u.4 == index && l.5 == name.spec_bytes() && l.5 == u.5
        },
        ensures r.is_ok() ==> final(self).heads() == if first {
            old(self).heads().push((index, start, final(ordered)@,name.spec_bytes()))
        } else { old(self).heads() },
    ))]
    fn submit(&mut self, p: &Pair, op: u64, before: usize, start: usize, end: usize,
        name: &'a str, index: Option<usize>, first: bool,
        equal: &mut Conditions, ordered: &mut Conditions) -> Result<(),RelationError>;
}

impl<'a> Cursor<'a> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires well_marked(*old(self)), mode <= 4,
        ensures r.is_ok() ==> {
            let mark = old(self).tokens[0].body;
            &&& old(self).tokens.len() > 0 && suffix_of(*old(self),*final(self))
            &&& final(self).position == old(self).position + 1
            &&& r.unwrap() <= 3 && (r.unwrap() == 0 ==> mode == 2 || mode == 3)
            &&& mode == 0 ==> (mark == 15 && r.unwrap() == 2 || mark == 16 && r.unwrap() == 1)
            &&& mode == 1 ==> mark == 17 && r.unwrap() == 3
            &&& mode == 4 ==> mark == 18 && r.unwrap() == 2
            &&& 2 <= mode <= 3 ==> r.unwrap() == (if mark == 17 { 3int }
                else if mode == 3 && mark == 16 { 1 } else if mode == 3 && mark == 15 { 2 } else { 0 })
        },
        r.is_err() ==> *final(self) == *old(self),
    ))]
    fn read_operator(&mut self, mode: u64) -> Result<u64,ClauseError<'a>> {
        let empty = self.tokens.is_empty();
        let look = if empty { 0 } else { self.tokens[0].body };
        let [token,op] = comparison(mode,look,empty);
        if token == 34 { return Err(ClauseError::Eof); }
        let slot = if token == 0 { Slot::Span } else { Slot::Body(token) };
        if self.take(1,slot).is_err() {
            return Err(ClauseError::Header(HeaderError::Body(token)));
        }
        Ok(op)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires well_marked(*old(self)), mode <= 4,
        ensures r.is_ok() ==> suffix_of(*old(self), *final(self))
            && old(self).position < final(self).position
            && final(host).heads() == if first {
                old(host).heads().push((index, old(self).position, final(ordered)@,name.spec_bytes()))
            } else { old(host).heads() },
    ))]
    fn read_comparison<H: ClauseHost<'a>>(&mut self, host: &mut H, width: &mut bool,
        name: &'a str, index: Option<usize>, mode: u64, first: bool,
        equal: &mut Conditions, ordered: &mut Conditions) -> Result<(),ClauseError<'a>>
    {
        let start = self.position;
        let (a,before) = match host.term(self,width,name,index) {
            Ok(v) => v,
            Err(e) => return Err(ClauseError::Host(e)),
        };
        #[cfg(verus_keep_ghost)]
        proof! { suffix_step(*old(self),*old(self),*self); }
        #[cfg(verus_keep_ghost)]
        let mark = *self;
        let op = self.read_operator(mode)?;
        #[cfg(verus_keep_ghost)]
        proof! { suffix_step(*old(self),mark,*self); }
        #[cfg(verus_keep_ghost)]
        let rhs = *self;
        let (b,_) = match host.term(self,width,name,index) {
            Ok(v) => v,
            Err(e) => return Err(ClauseError::Host(e)),
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            suffix_step(*old(self),rhs,*self);
            assert(host.terms()[host.terms().len()-2].2 == a);
            assert(host.terms().last().2 == b);
        }
        if op == 0 { return Err(ClauseError::Unsupported); }
        let p = match pair(&a,&b,64) {
            Ok(v) => v,
            Err(e) => return Err(ClauseError::Shape(e)),
        };
        match host.submit(&p,op,before,start,self.position,name,index,first,equal,ordered) {
            Ok(()) => Ok(()),
            Err(e) => Err(ClauseError::Relation(e)),
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires well_marked(*old(self)),
        ensures r.is_ok() ==> suffix_of(*old(self), *final(self))
            && final(self).position == old(self).position + r.unwrap() && r.unwrap() <= 64
            && groups(old(self).tokens@,0,true,0,0) == Some(r.unwrap() as int),
    ))]
    fn open_groups(&mut self) -> Result<u64, ClauseError<'a>> {
        let count = condition_groups(self.tokens).ok_or(ClauseError::Depth)?;
        if count > 0 {
            self.take(count as usize, Slot::Body(5)).map_err(|_| ClauseError::Depth)?;
        }
        Ok(count)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires well_marked(*old(self)), count <= 64,
        ensures r.is_ok() ==> suffix_of(*old(self), *final(self))
            && final(self).position == old(self).position + count
            && (forall|i:int| 0 <= i < count ==> #[trigger] old(self).tokens[i].body == 9),
    ))]
    fn close_groups(&mut self, count: u64) -> Result<(), ClauseError<'a>> {
        let mut i = 0;
        while i < count {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                i <= count, count <= 64, verus_proof_expr!(self.position == old(self).position + i),
                verus_proof_expr!(suffix_of(*old(self), *self) && well_marked(*old(self)) && well_marked(*self)),
                verus_proof_expr!(forall|k:int| 0 <= k < i ==> #[trigger] old(self).tokens[k].body == 9),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases(count - i);
            #[cfg(verus_keep_ghost)]
            let before = *self;
            if self.take(1, Slot::Body(9)).is_err() { return Err(ClauseError::Close); }
            #[cfg(verus_keep_ghost)]
            proof! {
                suffix_step(*old(self), before, *self);
                assert(old(self).tokens[i as int] == before.tokens[0]);
            }
            i += 1;
        }
        Ok(())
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
        let look = if self.tokens.is_empty() { 0 } else { self.tokens[0].body };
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
            let (key,count) = match self.read_range(names,binding,body_frame(frame)) {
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
        requires well_marked(*old(self)), marked_types(*old(self)), names.valid(),
            old(host).heads().len() == 0, mode <= 4,
        ensures r.is_ok() ==> {
            let ts = old(self).tokens@;
            let p = groups(ts,0,true,0,0).unwrap();
            let h = final(host).heads();
            &&& suffix_of(*old(self),*final(self)) && final(self).position > old(self).position
            &&& groups(ts,0,true,0,0).is_some() && 0 <= p < ts.len()
            &&& 1 <= h.len() <= 64
            &&& if mode == 4 || ts[p].body == 30 {
                let rest = ts.skip(p+7);
                let inner = groups(rest,0,true,0,0);
                &&& p+7 <= ts.len() && ts[p].body == if mode == 4 { 27int } else { 30 }
                &&& well_named(ts[p+1],binding) && !names.contains(ts[p+1].raw.spec_bytes())
                &&& ts[p+2].body == 31 && ts[p+3].body == 25 && ts[p+4].body == 32 && ts[p+6].body == 28
                &&& argument_value(ts[p+5].raw.spec_bytes(),binding) == Some(h.len() as u64)
                &&& inner.is_some() && h[0].1 == old(self).position+p+7+inner.unwrap()
                &&& order_ok(h,h[0].1,ts[p+1].raw.spec_bytes(),h.len() as usize,mode==4,guard@)
                &&& mode == 4 ==> h.len() == guard.len() && r.unwrap().1.len() == 0
                &&& forall|i:int| 0 <= i < p ==> #[trigger] ts[
                    final(self).position - old(self).position - p + i].body == 9
            } else {
                &&& h.len() == 1 && h[0].0.is_none() && h[0].1 == old(self).position+p
            }
        },
    ))]
    pub(crate) fn clauses<H: ClauseHost<'a>>(&mut self, host: &mut H, width: &mut bool,
        names: &Symbols<Value>, binding: Option<(&[u8],u64)>, mode: u64, guard: &[(Atom,Atom)])
        -> Result<(Conditions,Conditions), ClauseError<'a>>
    {
        let (name,n,depth,outer) = self.clause_prefix(names,binding,mode)?;
        #[cfg(verus_keep_ghost)]
        let start = *self;
        let out = self.replay_clauses(host,width,mode,name,n,guard,depth,outer)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            suffix_step(*old(self),start,*self);
            let ts = old(self).tokens;
            let h = host.heads();
            let prefix = outer as int;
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
        requires well_marked(*old(self)), old(host).heads().len() == 0,
            mode <= 4, n <= 64, mode == 4 ==> n > 0, initial <= 64, outer <= 64,
        ensures r.is_ok() ==> {
            &&& suffix_of(*old(self), *final(self))
            &&& final(self).position > old(self).position + outer
            &&& forall|k:int| 0 <= k < outer ==> #[trigger] old(self).tokens[
                final(self).position - old(self).position - outer + k].body == 9
            &&& final(host).heads().len() == (if n == 0 { 1int } else { n as int })
            &&& order_ok(final(host).heads(), old(self).position, name.spec_bytes(), n, mode == 4, guard@)
            &&& mode == 4 ==> n == guard.len() && r.unwrap().1.len() == 0
        },
    ))]
    fn replay_clauses<H: ClauseHost<'a>>(&mut self, host: &mut H, width: &mut bool,
        mode: u64, name: &'a str, n: usize, guard: &[(Atom, Atom)], initial: u64, outer: u64)
        -> Result<(Conditions, Conditions), ClauseError<'a>>
    {
        let start = *self;
        let used = *width;
        let (mut equal, mut ordered) = (Vec::new(), Vec::new());
        let (mut done, mut depth, mut lane) = (0usize, 0u64, None);
        loop {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                mode <= 4, n <= 64, initial <= 64, outer <= 64, depth <= 64,
                verus_proof_expr!(mode == 4 ==> n > 0 && ordered.len() == 0),
                verus_proof_expr!(start == *old(self) && well_marked(start)
                    && suffix_of(start, *self) && well_marked(*self)),
                verus_proof_expr!(done <= if n == 0 { 1usize } else { n }),
                verus_proof_expr!(done > 0 ==> self.position > start.position
                    && host.heads().last().0 == lane && host.heads().last().3 == name.spec_bytes()),
                verus_proof_expr!(host.heads().len() == done
                    && order_ok(host.heads(), start.position, name.spec_bytes(), n, mode == 4, guard@)),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases((64 - done, self.tokens.len()));
            let look = if self.tokens.is_empty() { 0 } else { self.tokens[0].body };
            #[cfg(verus_keep_ghost)]
            let prior = *self;
            let (first, strict) = match next_clause(mode, n, done, guard.len(), depth, look, outer) {
                Clause::Finish(count) => {
                    self.close_groups(count)?;
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        suffix_step(start, prior, *self);
                        assert forall|k:int| 0 <= k < count implies #[trigger] start.tokens[
                            self.position - start.position - count + k].body == 9 by {
                            assert(prior.tokens[k] == start.tokens[prior.position - start.position + k]);
                        }
                    }
                    return Ok((equal, ordered));
                }
                Clause::Coverage => return Err(ClauseError::Coverage),
                Clause::Close(next) => {
                    if self.take(1, Slot::Body(9)).is_err() { return Err(ClauseError::Close); }
                    #[cfg(verus_keep_ghost)]
                    proof! { suffix_step(start, prior, *self); }
                    depth = next;
                    continue;
                }
                Clause::More => {
                    if self.take(1, Slot::Body(29)).is_err() { return Err(ClauseError::Depth); }
                    #[cfg(verus_keep_ghost)]
                    proof! { suffix_step(start, prior, *self); }
                    #[cfg(verus_keep_ghost)]
                    let after = *self;
                    depth += self.open_groups()?;
                    if depth > 64 { return Err(ClauseError::Depth); }
                    #[cfg(verus_keep_ghost)]
                    proof! { suffix_step(start, after, *self); }
                    (false, None)
                }
                Clause::Read { index, next, strict } => {
                    *self = start;
                    *width = used;
                    lane = index;
                    depth = initial;
                    done = next;
                    (true, strict)
                }
            };
            #[cfg(verus_keep_ghost)]
            let at = *self;
            #[cfg(verus_keep_ghost)]
            let prior_heads: Ghost<Seq<(Option<usize>, usize, Seq<(Atom, Atom)>, Seq<u8>)>> =
                verus_exec_expr!(Ghost(host.heads()));
            self.read_comparison(host,width,name,lane,mode,first,&mut equal,&mut ordered)?;
            #[cfg(verus_keep_ghost)]
            proof! { suffix_step(start, at, *self); }
            if let Some(slot) = strict {
                if !failure_guard(guard, &ordered, slot) { return Err(ClauseError::Mismatch); }
                ordered.clear();
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                if first {
                    assert(ext_equal(host.heads().drop_last(), prior_heads@));
                    assert(host.heads().last().0 == lane);
                }
            }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        (r == 1) == (i < guards && actual == (if fail { 1usize } else { guards })),
        (r == 2) == (!fail && i == guards && actual == guards),
        r <= 2,
))]
fn guard_slot(fail: bool, guards: usize, actual: usize, i: usize) -> u64 {
    generated_body::omega_slot([fail as u64, guards as u64, actual as u64, i as u64]).1[0]
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == (a.0 == b.0 && a.1 == b.1),
))]
pub(crate) fn same_bound(a: (Atom, Atom), b: (Atom, Atom)) -> bool {
    let (x, y) = (key(a.0), key(a.1));
    let (u, v) = (key(b.0), key(b.1));
    generated_body::omega_matches([x.0, x.1, y.0, y.1, u.0, u.1, v.0, v.1]).1[0] == 1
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
        match guard_slot(false, guard.len(), actual.len(), i) {
            1 => {
                if !same_bound(guard[i], actual[i]) { return false; }
                i += 1;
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
    guard_slot(true, guard.len(), actual.len(), i) == 1 && same_bound(guard[i], actual[0])
}

#[cfg(verus_keep_ghost)]
verus! {
    spec fn statement_plan(look: u64, branch: u64, r: [u64;10]) -> bool {
        &&& r[0] <= 2
        &&& look == 14 ==> r[0] == 0
        &&& look == 1 ==> ext_equal(r, [1u64,3,1,1,40,2,8,3,if branch == 0 {10} else {3},10])
        &&& look != 1 && look != 14 ==> match branch {
            0 => ext_equal(r, [2u64,1,2,4,5,7,8,3,10,10]),
            1 => ext_equal(r, [2u64,4,3,4,5,6,8,9,3,10]),
            _ => ext_equal(r, [2u64,4,3,4,5,7,8,9,3,10]),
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

#[derive(Debug)]
pub(crate) enum StatementError<'a> {
    Mark(u64, &'a str),
    Eof,
    Invalid(&'a str),
    Shadow(&'a str),
    Reassignment,
    Loop,
    Host(String),
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn statement_match(t: Token<'_>, code: u64, binding: Option<(&[u8],u64)>) -> bool {
        if code == 40 { well_named(t,binding) } else { t.body == code }
    }

    // Each entry records the exact expression span, scope and returned value.
    pub(crate) trait LocalTrace {
        spec fn evaluations(&self) -> Seq<(usize,usize,Symbols<Value>,Value)>;
    }
}
#[cfg(not(verus_keep_ghost))]
pub(crate) trait LocalTrace {}
#[cfg(not(verus_keep_ghost))]
impl<T> LocalTrace for T {}

pub(crate) trait LocalHost<'a>: LocalTrace {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires well_marked(*old(at)), marked_types(*old(at)), names.valid(),
        ensures r.is_ok() ==> suffix_of(*old(at),*final(at)) && final(at).position > old(at).position
            && final(self).evaluations() == old(self).evaluations().push(
                (old(at).position,final(at).position,*names,r.unwrap())),
    ))]
    fn expression(&mut self, at: &mut Cursor<'a>, names: &Symbols<Value>)
        -> Result<Value,String>;
}

impl<'a> Cursor<'a> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires well_marked(*old(self)), marked_types(*old(self)),
            1 <= len <= 4, start + len <= 10,
        ensures
            r.is_err() ==> *old(self) == *final(self),
            r.is_ok() == (len <= old(self).tokens.len() && forall|i:int| 0 <= i < len ==>
                statement_match(#[trigger] old(self).tokens[i],code[start + i],binding)),
            r.is_ok() ==> suffix_of(*old(self),*final(self)) && well_marked(*final(self))
                && marked_types(*final(self)) && final(self).position == old(self).position + len,
    ))]
    fn statement_marks(&mut self, code: &[u64;10], start: usize, len: usize,
        binding: Option<(&[u8],u64)>) -> Result<(),StatementError<'a>>
    {
        use StatementError::*;
        let ts = self.tokens;
        let mut i = 0;
        while i < len {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                verus_proof_expr!(*self == *old(self) && ts == self.tokens),
                verus_proof_expr!(well_marked(*self) && marked_types(*self)),
                verus_proof_expr!(start + len <= 10), i <= ts.len(), i <= len, len <= 4,
                verus_proof_expr!(forall|j:int| 0 <= j < i ==>
                    statement_match(#[trigger] ts[j],code[start + j],binding)),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases(len - i);
            let want = code[start + i];
            if i == ts.len() {
                return Err(if want == 40 { Eof } else { Mark(want, "") });
            }
            let t = &ts[i];
            if want == 40 {
                match identifier(t.kind, t.operand, bound_spelling(t.raw,binding)) {
                    1 => {}
                    2 => return Err(Shadow(t.raw)),
                    _ => return Err(Invalid(t.raw)),
                }
            } else if t.body != want {
                return Err(Mark(want, t.raw));
            }
            i += 1;
        }
        self.take(len, Slot::Span).unwrap();
        #[cfg(verus_keep_ghost)]
        proof! {
            suffix_step(*old(self), *old(self), *self);
            type_suffix(*old(self), *old(self), *self);
        }
        Ok(())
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

    #[verifier::opaque]
    pub closed spec fn local_rows(ts: Seq<Token<'_>>, origin: int, initial: Symbols<Value>,
        rows: Seq<(usize,usize,Symbols<Value>,Value)>, names: Symbols<Value>, pos: int,
        binding: Option<(&[u8],u64)>) -> bool
        decreases rows.len()
    {
        if rows.len() == 0 { pos == origin && names == initial }
        else {
            let (start,end,before,value) = rows.last();
            let i = start - origin;
            &&& 3 <= i && start < end && end < origin + ts.len()
            &&& ts[i-3].body == 1 && well_named(ts[i-2],binding) && ts[i-1].body == 2
            &&& ts[end-origin].body == 3 && pos == end + 1
            &&& !before.contains(ts[i-2].raw.spec_bytes())
            &&& names.keys@.drop_last() == before.keys@
            &&& names.keys@.len() == before.keys.len()+1
            &&& names.keys@.last()@ == ts[i-2].raw.spec_bytes()
            &&& names.values@ == before.values@.push(value)
            &&& local_rows(ts,origin,initial,rows.drop_last(),before,start-3,binding)
        }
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
        requires well_marked(*old(self)), marked_types(*old(self)), branch <= 2, old(names).valid(),
            statement_plan(if old(self).tokens.len() == 0 { 0 } else { old(self).tokens[0].body },branch,code),
        ensures r.is_ok() ==> {
            let rows = final(host).evaluations();
            let (start,end,scope,value) = rows.last();
            let base = old(self).position;
            let ts = old(self).tokens@;
            &&& r.unwrap().is_none() == (code[0] == 1)
            &&& rows.len() > 0 && rows.drop_last() == old(host).evaluations()
            &&& suffix_of(*old(self),*final(self)) && base < final(self).position
            &&& final(names).valid() && scope == *old(names) && start < end
            &&& if r.unwrap().is_none() {
                &&& start == base+3 && final(self).position == end+1
                &&& ts.len() >= 3 && ts[0].body == 1 && well_named(ts[1],binding)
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
    fn read_statement<H: LocalHost<'a>>(&mut self, names: &mut Symbols<Value>,
        host: &mut H, code: [u64;10], branch: u64, binding: Option<(&[u8],u64)>) -> Result<Option<Value>,StatementError<'a>>
    {
        let ts = self.tokens;
        if code[0] == 0 { return Err(StatementError::Loop); }
        self.statement_marks(&code,3,code[1] as usize,binding)?;
        #[cfg(verus_keep_ghost)]
        let head: Ghost<Cursor<'a>> = verus_exec_expr!(Ghost(*self));
        let value = match host.expression(self,names) {
            Ok(value) => value,
            Err(e) => return Err(StatementError::Host(e)),
        };
        #[cfg(verus_keep_ghost)]
        let tail: Ghost<Cursor<'a>> = verus_exec_expr!(Ghost(*self));
        #[cfg(verus_keep_ghost)]
        proof! {
            suffix_step(*old(self),head@,*self);
            type_suffix(*old(self),head@,*self);
            assert(ext_equal(host.evaluations().drop_last(),old(host).evaluations()));
            assert(host.evaluations().last() == (head@.position,tail@.position,*names,value));
        }
        let result = if code[0] == 1 {
            let mut key = Vec::new();
            key.extend_from_slice(ts[1].raw.as_bytes());
            if names.bind(key,value).is_none() { return Err(StatementError::Reassignment); }
            #[cfg(verus_keep_ghost)]
            proof! { assert(ext_equal(names.keys@.drop_last(),old(names).keys@)); }
            None
        } else { Some(value) };
        self.statement_marks(&code,7,code[2] as usize,binding)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            suffix_step(*old(self),tail@,*self);
            let j = tail@.position - old(self).position;
            assert(tail@.tokens[0] == ts[j]);
            assert(host.evaluations().last().2 == *old(names));
            if code[0] == 1 {
                assert(ts[0].body == 1 && well_named(ts[1],binding) && ts[2].body == 2);
                assert(ts[j].body == 3);
                assert(names.keys@.last()@ == ts[1].raw.spec_bytes());
                assert(!old(names).contains(ts[1].raw.spec_bytes()));
                assert(names.values@ == old(names).values@.push(value));
            } else {
                assert(tail@.tokens[1] == ts[j+1]);
                if branch != 0 { assert(tail@.tokens[2] == ts[j+2]); }
                assert(block_return(ts@,branch,head@.position-old(self).position,j,
                    self.position-old(self).position));
            }
        }
        Ok(result)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires well_marked(*old(self)), marked_types(*old(self)), branch <= 2,
            old(names).valid(), old(host).evaluations().len() == 0,
        ensures r.is_ok() ==> {
            let rows = final(host).evaluations();
            let (start,end,scope,value) = rows.last();
            let base = old(self).position;
            &&& rows.len() > 0 && suffix_of(*old(self),*final(self))
            &&& final(names).valid() && final(names).keys@ == old(names).keys@
            &&& final(names).values@ == old(names).values@ && final(names).order@ == old(names).order@
            &&& value == r.unwrap()
            &&& local_rows(old(self).tokens@,base as int,*old(names),rows.drop_last(),
                scope,start - if branch == 0 { 1int } else { 4 },binding)
            &&& block_return(old(self).tokens@,branch,start-base,end-base,final(self).position-base)
        },
    ))]
    pub(crate) fn read_block<H: LocalHost<'a>>(&mut self, names: &mut Symbols<Value>,
        host: &mut H, branch: u64, binding: Option<(&[u8],u64)>) -> Result<Value,StatementError<'a>>
    {
        #[cfg(verus_keep_ghost)]
        proof! {
            reveal(local_rows);
            assert(local_rows(self.tokens@,self.position as int,*names,
                host.evaluations(),*names,self.position as int,binding));
        }
        let count = names.values.len();
        let mut saved = Vec::new();
        loop {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                verus_proof_expr!(well_marked(*old(self)) && marked_types(*old(self))),
                verus_proof_expr!(well_marked(*self) && marked_types(*self)),
                verus_proof_expr!(suffix_of(*old(self),*self)), branch <= 2,
                verus_proof_expr!(names.valid() && old(names).valid()),
                verus_proof_expr!(count == old(names).values.len() && count <= names.values.len()),
                verus_proof_expr!(names.keys@.take(count as int) == old(names).keys@),
                verus_proof_expr!(names.values@.take(count as int) == old(names).values@),
                verus_proof_expr!(if names.values.len() == count {
                    names.order@ == old(names).order@ && saved.len() == 0
                } else { saved@ == old(names).order@ }),
                verus_proof_expr!(local_rows(old(self).tokens@,old(self).position as int,old(names).snapshot(),
                    host.evaluations(),names.snapshot(),self.position as int,binding)),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases(self.tokens.len());
            #[cfg(verus_keep_ghost)]
            let entry: Ghost<Cursor<'a>> = verus_exec_expr!(Ghost(*self));
            let ts = self.tokens;
            let code = statement(if ts.is_empty() { 0 } else { ts[0].body },branch);
            let action = generated_validation::omega_block_names([
                code[0],count as u64,names.values.len() as u64,
            ]).1[0];
            if action == 1 { saved.extend_from_slice(&names.order); }
            #[cfg(verus_keep_ghost)]
            let prior: Ghost<Symbols<Value>> = verus_exec_expr!(Ghost(*names));
            let result = self.read_statement(names, host, code, branch, binding)?;
            #[cfg(verus_keep_ghost)]
            proof! {
                suffix_step(*old(self), entry@, *self);
                type_suffix(*old(self), entry@, *self);
                let i = entry@.position - old(self).position;
                let ts = entry@.tokens;
                let all = old(self).tokens;
                let j = host.evaluations().last().1 - entry@.position;
                assert(ts[0] == all[i]);
                assert(ts[j] == all[i+j]);
                if result.is_none() {
                    assert(ts[1] == all[i+1]);
                    assert(ts[2] == all[i+2]);
                    assert(names.values.len() == prior@.values.len() + 1);
                    assert(saved@ == old(names).order@);
                    assert(host.evaluations().last().2 == prior@);
                    assert(ext_equal(names.keys@.take(count as int),prior@.keys@.take(count as int)));
                    assert(ext_equal(names.values@.take(count as int),prior@.values@.take(count as int)));
                    assert(local_rows(all@,old(self).position as int,*old(names),host.evaluations(),
                        *names,self.position as int,binding)) by {
                        reveal(local_rows);
                    }
                } else {
                    let (start,end,_,_) = host.evaluations().last();
                    lift_return(*old(self),entry@,branch,start as int,end as int,self.position as int);
                }
            }
            if let Some(v) = result {
                if action == 2 {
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
                return Ok(v);
            }
        }
    }
}

pub(crate) struct Procedure {
    pub(crate) code: [u64; 33],
    pub(crate) at: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Phase {
    Matched,
    Guard,
    Block(bool, u64, bool),
    Bind,
    Countdown,
    BadCountdown,
    Clause(ContractRead),
    Finish,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct ContractRead {
    pub calls: bool,
    pub mode: u64,
    pub detached: bool,
    pub views: bool,
}

#[cfg(verus_keep_ghost)]
verus! {
    pub(crate) closed spec fn equality_clause(single: bool) -> ContractRead {
        ContractRead { calls: single, mode: if single { 2 } else { 3 }, detached: false, views: true }
    }
    pub(crate) closed spec fn complement_clause() -> ContractRead {
        ContractRead { calls: false, mode: 4, detached: false, views: false }
    }
    pub(crate) closed spec fn fallback_clause() -> ContractRead {
        ContractRead { calls: false, mode: 1, detached: true, views: false }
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
                40 => Phase::Guard,
                41 => Phase::Block(true, 1, false),
                42 => Phase::Block(false, 2, true),
                43 => Phase::Block(true, 0, false),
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
        look == 14 ==> r.code[0] == 3 && r.code[1] == 3 &&
            r.code[2] == (if !pair && !reg && same && inputs == 1 { 44int } else { 45 }),
        look != 14 && pair ==> ext_equal(r.code, [32u64,11,11,40,12,41,13,12,42,10,46,
            22,23,24,25,17,6,26,41,22,23,24,25,17,7,26,5,42,9,29,43,44,1]),
        look != 14 && !pair ==> r.code@.take(7) == seq![7u64,4,43,46,22,40,44],
))]
pub(crate) fn procedure(look: u64, pair: bool, inputs: usize, reg: bool, same: bool) -> Procedure {
    let (_, code) = generated_body::omega_procedure(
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
        if look != 14 && !pair { assert(ext_equal(code@.take(4),seq![7u64,4,43,46])); }
        if look != 14 && pair { assert(ext_equal(code@.take(11),seq![32u64,11,11,40,12,41,13,12,42,10,46])); }
    }
    Procedure { code, at: 2 }
}

impl Procedure {
    // A failed fixed token leaves the schedule and both cursors on the mismatch.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).valid(), well_marked(*old(body)), well_marked(*old(post)),
        ensures final(self).valid(), final(self).code == old(self).code,
            final(body).position + final(body).tokens.len() <= 4096,
            final(post).position + final(post).tokens.len() <= 4096,
            r == Ok(None) <==> old(self).at == old(self).code[0],
            final(self).at == old(self).at + if r.is_ok() && r.unwrap().is_some() { 1int } else { 0 },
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
        let (_, [event, saved, next]) = generated_tokens::omega_procedure_step([
            self.at as u64, self.code[0], self.code[1], op,
            if body.tokens.is_empty() { 0 } else { body.tokens[0].body },
            if post.tokens.is_empty() { 0 } else { post.tokens[0].body },
        ]);
        self.at = next as usize;
        let c = if saved == 1 { post } else { body };
        match event {
            0 => Ok(None),
            1 => Err((op, if c.tokens.is_empty() { "" } else { c.tokens[0].raw })),
            2 => {
                c.take(1, Slot::Span).unwrap();
                Ok(Some(Phase::Matched))
            }
            _ => Ok(Some(branch(saved == 1, op))),
        }
    }
}

// Only accepted requests enter the trace. The body reader supplies the
// actual width and number of nodes in the selected environment.
#[cfg(verus_keep_ghost)]
verus! {
    pub(crate) trait BodyTrace {
        spec fn explicit_rows(&self) -> Seq<(Atom,Atom)>;
        spec fn initial_nodes(&self) -> Seq<Node>;
        spec fn clause_end(&self) -> usize;
        spec fn steps(&self) -> Seq<(Phase, Option<Conditions>, Option<Value>, usize)>;
        spec fn formals(&self) -> Symbols<Value>;
        spec fn reads(&self) -> Seq<(ContractRead,Symbols<Value>,Conditions,Conditions,usize)>;
    }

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
            &&& if guarded { h[0].0 == Phase::Guard && h[0].1 == Some(guard) && h[0].3 == end && end >= prefix }
                else { guard.len() == 0 && end == prefix }
            &&& main.is_some() == read
            &&& read ==> h[j].0 == Phase::Block(true,j as u64,false) && h[j].2 == main && main.unwrap().bits <= 4096
            &&& other.is_some() == detached
            &&& detached ==> h[2].0 == Phase::Block(false,2,true) && h[2].3 == 0 && h[2].2.is_some()
                && output_words(h[2].2.unwrap(),ret,other.unwrap()) && all_available(other.unwrap().lanes@)
        }

        pub closed spec fn body_shape(&self) -> bool {
            ||| self.code[1] == 3 && self.code[0] == 3 && 44 <= self.code[2] <= 45
            ||| self.code@.take(4) == seq![7u64,4,43,46]
            ||| self.code@.take(11) == seq![32u64,11,11,40,12,41,13,12,42,10,46]
        }
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) trait BodyTrace {}
#[cfg(not(verus_keep_ghost))]
impl<T> BodyTrace for T {}

pub(crate) trait BodyHost<'a>: ContractHost<'a> + Sized {
    type Storage;

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires names.valid(), well_marked(at),
        ensures r.formals() == names, r.steps().len() == 0, r.reads().len() == 0,
    ))]
    fn begin(store: Self::Storage, at: Cursor<'a>, names: Symbols<Value>,
        binding: Option<(&'a [u8],u64)>, bits: u16, pair: bool, used: bool) -> Self;

    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r.1.valid(),))]
    fn finish(self) -> (Vec<Node>, Checks, bool);

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires well_marked(*old(at)),
        ensures r.is_ok() ==> {
            let rows = r.unwrap();
            let after = final(self).initial_nodes();
            &&& suffix_of(*old(at),*final(at))
            &&& final(self).formals() == old(self).formals() && final(self).reads() == old(self).reads()
            &&& if guard {
                &&& old(self).initial_nodes().len() <= after.len()
                &&& after.take(old(self).initial_nodes().len() as int) == old(self).initial_nodes()
                &&& final(self).steps() == old(self).steps().push(
                    (Phase::Guard,Some(rows),None,after.len() as usize))
            } else {
                &&& final(at).position == final(self).clause_end() && rows@ == final(self).explicit_rows()
                &&& final(self).steps() == old(self).steps()
            }
        },
    ))]
    fn predicate(&mut self, at: &mut Cursor<'a>, guard: bool) -> Result<Conditions,String>;

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r@ == self.initial_nodes(), r.len() <= 4096,
    ))]
    fn predicate_nodes(&self) -> &[Node];

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r == old(self).formals(), final(self).steps() == old(self).steps(),
            final(self).reads() == old(self).reads(),
    ))]
    fn seal(&mut self, size: usize) -> Symbols<Value>;

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires well_marked(*old(at)), mode <= 2, detached == (mode == 2),
        ensures r.is_ok() ==> suffix_of(*old(at),*final(at)) && r.unwrap().0.bits <= 4096
            && final(self).formals() == old(self).formals() && final(self).reads() == old(self).reads()
            && final(self).steps() == old(self).steps().push(
                (Phase::Block(calls,mode,detached),
                    None,Some(r.unwrap().0),r.unwrap().1)),
    ))]
    fn block(&mut self, at: &mut Cursor<'a>, calls: bool, mode: u64, detached: bool)
        -> Result<(Value,usize),String>;
}

enum Prepared {
    Countdown,
    Bind(Procedure, Conditions, usize, Value, Option<Value>, usize),
}

impl Procedure {
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.valid(), self.body_shape(), self.at == 2, input_type(ret),
            prefix == old(host).initial_nodes().len(),
            forall|i:int| 0 <= i < prefix ==> predicate_node(#[trigger] old(host).initial_nodes()[i]),
            well_marked(*old(body)), well_marked(*old(post)), old(host).steps().len() == 0,
        ensures r.is_ok() ==> {
            let h = final(host).steps();
            let paired = self.code[1] == 11;
            &&& final(host).formals() == old(host).formals()
            &&& final(host).reads() == old(host).reads()
            &&& *final(post) == *old(post)
            &&& suffix_of(*old(body),*final(body)) && well_marked(*final(body))
            &&& match r.unwrap() {
                Prepared::Countdown => self.code[1] == 3 && self.code[2] == 44
                    && h.len() == 0 && *final(body) == *old(body),
                Prepared::Bind(p,g,n,v,f,size) => {
                    let j = if paired { 1int } else { 0 };
                    &&& self.code[1] == if paired { 11int } else { 4 }
                    &&& p.code == self.code && p.valid() && p.at == p.code[1]
                    &&& h.len() == if paired { 3int } else { 1 }
                    &&& h[j].0 == Phase::Block(true,j as u64,false)
                    &&& h[j].3 == size && h[j].2.is_some() && output_words(h[j].2.unwrap(),ret,v)
                    &&& if paired {
                        &&& h[0].0 == Phase::Guard && Some(g) == h[0].1 && n == h[0].3 && n >= prefix
                        &&& h[2].0 == Phase::Block(false,2,true) && h[2].3 == 0
                        &&& f.is_some() && all_available(f.unwrap().lanes@)
                        &&& h[2].2.is_some() && output_words(h[2].2.unwrap(),ret,f.unwrap())
                    } else { g.len() == 0 && n == prefix && f.is_none() }
                },
            }
        },
    ))]
    fn prepare<'a,H: BodyHost<'a>>(self, body: &mut Cursor<'a>, post: &mut Cursor<'a>,
        ret: Type, prefix: usize, host: &mut H) -> Result<Prepared,ContractError<'a>>
    {
        use ContractError::*;
        let mut guard = Vec::new();
        let mut end = prefix;
        let mut main: Option<Value> = None;
        let mut size: usize = 0;
        let mut other: Option<Value> = None;
        let mut plan = Procedure { code: self.code, at: self.at };
        loop {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                verus_proof_expr!(plan.code == self.code && plan.valid() && plan.body_shape() && plan.at < plan.code[1]),
                verus_proof_expr!(host.formals() == old(host).formals() && host.reads() == old(host).reads()),
                verus_proof_expr!(input_type(ret) && *post == *old(post) && well_marked(*post)),
                verus_proof_expr!(well_marked(*old(body)) && well_marked(*body) && suffix_of(*old(body),*body)),
                verus_proof_expr!(plan.at == 2 ==> *body == *old(body)),
                verus_proof_expr!(main.is_some() ==> host.steps()[if self.code[1] == 11 { 1int } else { 0 }].3 == size),
                verus_proof_expr!(plan.body_prefix(host.steps(),prefix,ret,&guard,end,&main,&other)),
                verus_proof_expr!(host.steps().len() == 0 ==> host.initial_nodes() == old(host).initial_nodes()),
                verus_proof_expr!(prefix == old(host).initial_nodes().len()),
                verus_proof_expr!(forall|i:int| 0 <= i < prefix ==> predicate_node(#[trigger] old(host).initial_nodes()[i])),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases(32 - plan.at);
            #[cfg(verus_keep_ghost)]
            let start = *body;
            let phase = match plan.next(body,post) {
                Ok(Some(p)) => p,
                Ok(None) => return Err(Return(ReturnError::Suffix)),
                Err((code,raw)) => return Err(Mark(code,raw)),
            };
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(suffix_of(start,*body));
                suffix_step(*old(body),start,*body);
            }
            match phase {
                Phase::Matched => {}
                Phase::Guard => {
                    guard = match host.predicate(body,true) {
                        Ok(g) => g,
                        Err(e) => return Err(Host(e)),
                    };
                    let nodes = host.predicate_nodes();
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        assert forall|i:int| 0 <= i < prefix implies predicate_node(#[trigger] nodes@[i]) by {
                            assert(nodes@[i] == old(host).initial_nodes()[i]);
                        }
                    }
                    end = match predicate_end(nodes,prefix,true) {
                        Ok(n) => n,
                        Err(_) => return Err(Return(ReturnError::GuardArithmetic)),
                    };
                }
                Phase::Block(calls,mode,detached) => {
                    let (v,n) = match host.block(body,calls,mode,detached) {
                        Ok(x) => x,
                        Err(e) => return Err(Host(e)),
                    };
                    if detached {
                        other = Some(match v.returned(ret,detached,n) {
                            Ok(v) => v,
                            Err(e) => return Err(Return(e)),
                        });
                    } else {
                        main = Some(v);
                        size = n;
                    }
                }
                Phase::Countdown => return Ok(Prepared::Countdown),
                Phase::BadCountdown => return Err(Return(ReturnError::LoopShape)),
                Phase::Bind => {
                    let v = match main.unwrap().returned(ret,false,0) {
                        Ok(v) => v,
                        Err(e) => return Err(Return(e)),
                    };
                    return Ok(Prepared::Bind(plan,guard,end,v,other,size));
                }
                _ => return Err(Return(ReturnError::Suffix)),
            }
            #[cfg(verus_keep_ghost)]
            proof! { suffix_step(*old(body),start,*body); }
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub struct Countdown {
    pub guard: u64,
    pub invariant: u64,
    pub step: u64,
    pub exit: u64,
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
    ensures ext_equal(r, loop_codes(post@)),
))]
fn countdown(post: &[Token<'_>]) -> [u64; 26] {
    let look = if post.len() > 2 { post[2].body } else { 0 };
    generated_body::omega_countdown([look]).1
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires i < 26, code <= 44,
    ensures r.0 == (i >= 22), r.1 == (if code < 40 { 0int } else if code == 40 { 1 } else { 2 }),
        r.2 < 4, code > 40 ==> r.2 == code - 41,
))]
fn loop_slot(i: usize, code: u64) -> (bool, u64, usize) {
    let (_, [post, kind, field]) = generated_body::omega_loop_slot([i as u64, code]);
    (post == 1, kind, field as usize)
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
        let codes = countdown(post);
        let mut values = [0, 0, 0, 1];
        let mut i = 0;
        while i < 26 {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                verus_proof_expr!(*self == *old(self)), verus_proof_expr!(body == self.tokens),
                verus_proof_expr!(self.position + body.len() <= 4096),
                verus_proof_expr!(ext_equal(codes, loop_codes(post@))),
                i <= 26, verus_proof_expr!(i <= 22 ==> i <= body.len()),
                verus_proof_expr!(i >= 22 ==> body.len() >= 22 && i <= 22 + post.len()),
                verus_proof_expr!(forall|k: int| 0 <= k < i ==>
                    #[trigger] loop_at(body@, post@, k, name.spec_bytes(), binding).is_some()),
                verus_proof_expr!(i > 3 ==> Some(values[0]) == loop_at(body@, post@, 3, name.spec_bytes(), binding)),
                verus_proof_expr!(i > 7 ==> Some(values[1]) == loop_at(body@, post@, 7, name.spec_bytes(), binding)),
                verus_proof_expr!(i > 15 ==> Some(values[2]) == loop_at(body@, post@, 15, name.spec_bytes(), binding)),
                verus_proof_expr!(i <= 25 || post[2].body == 17 ==> values[3] == 1),
                verus_proof_expr!(i > 25 && post[2].body != 17 ==>
                    Some(values[3]) == loop_at(body@, post@, 25, name.spec_bytes(), binding)),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases((26 - i,));
            let code = codes[i];
            let (saved, kind, field) = loop_slot(i, code);
            let (ts, j) = if saved { (post, i - 22) } else { (body, i) };
            if j >= ts.len() {
                #[cfg(verus_keep_ghost)]
                proof! { assert(!loop_at(body@, post@, i as int, name.spec_bytes(), binding).is_some()); }
                return Err(if kind == 2 { LoopError::Eof } else { LoopError::Expected(code, "") });
            }
            let raw = ts[j].raw;
            if kind == 2 {
                let Some(n) = number_argument(raw.as_bytes(), binding, false, false).0
                    else { return Err(LoopError::Literal); };
                values[field] = n;
            } else {
                let ok = if kind == 1 { name_order(raw.as_bytes(), name.as_bytes()) == 0 }
                    else { ts[j].body == code };
                if !ok {
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        assert(!loop_at(body@, post@, i as int, name.spec_bytes(), binding).is_some());
                        assert(!(forall|k: int| 0 <= k < 26 ==>
                            #[trigger] loop_at(body@, post@, k, name.spec_bytes(), binding).is_some()));
                    }
                    return Err(LoopError::Expected(code, raw));
                }
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(loop_at(body@, post@, i as int, name.spec_bytes(), binding).is_some());
            }
            i += 1;
        }
        if !contract_accept(true, post.len() - 4, 0, 0) { return Err(LoopError::Suffix); }
        self.tokens = &body[22..];
        self.position += 22;
        Ok(Countdown { guard: values[0], invariant: values[1], step: values[2], exit: values[3] })
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == (expected == actual && (if finished { count == 0 } else { count > 0 })),
))]
fn contract_accept(finished: bool, count: usize, expected: usize, actual: usize) -> bool {
    generated_validation::omega_accept([finished as u64, count as u64, expected as u64, actual as u64]).1[0] == 1
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires state <= 6, symbol <= 11,
    ensures r <= 12, r == (if state == 0 {
        if symbol <= 4 { symbol as int } else if symbol == 11 { 12 } else { 0 }
    } else if symbol == 5 || symbol == 6 { symbol as int }
    else if state == 1 { 11 }
    else if (state == 2 || state == 6) && symbol == 7
        || state == 3 && (symbol == 8 || symbol == 9)
        || (state == 4 || state == 5) && symbol == 10 { symbol as int }
    else { 0 }),
))]
pub fn expression_action(state: u64, symbol: u64) -> u64 {
    generated_expr::omega_parse([state, symbol]).1[0]
}

// Operand marks are the one-based positions in the generated vocabulary.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires mark <= 20, next <= 20,
    ensures r <= 11, r == (if param { 2int } else if mark == 2 {
        if next == 1 { 4 } else { 1 }
    } else if 1 <= mark <= 9 { mark + 2 }
    else if kind == 1 || kind == 2 { kind as int } else { 0 }),
))]
pub fn operand_symbol(mark: u64, kind: u64, param: bool, next: u64) -> u64 {
    generated_operand::omega_symbol([mark, kind, param as u64, next]).1[0]
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires mark <= 20, next <= 20, third <= 20,
    ensures r == (if mark == 14 { 1int }
        else if mark == 13 && next == 1 { 2 }
        else if mark == 12 && next == 1 && third == 17 {
            if lane { 4 } else if nested { 5 } else { 3 }
        } else { 0 }),
))]
pub fn named(mark: u64, next: u64, third: u64, lane: bool, nested: bool) -> u64 {
    generated_operand::omega_named([mark, next, third, lane as u64, nested as u64]).1[0]
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == (amount < 64 && value <= (u64::MAX >> amount)),
))]
pub fn can_shift(value: u64, amount: u64) -> bool {
    let cap = u64::MAX >> (amount % 64);
    #[cfg(verus_keep_ghost)]
    proof! { assert(1 <= (u64::MAX >> (amount % 64))) by(bit_vector); }
    generated_operand::omega_shift([value, amount, cap]).1[0] == 1
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r[0] == (if !value.reg && value.bits <= 64 { 0int } else if local { 2 }
        else if index.is_none() { 1 }
        else if !value.reg || index.unwrap().reg || index.unwrap().bits > 64 { 4 }
        else if calls || mode == 3 { 3 } else { 5 }),
        (r[1] == 1) == (pos < value.slots), r[1] <= 1,
        r[2] == (if value.bits > 64 { 64int } else { value.bits as int }),
))]
fn subscript(value: Type, pos: u64, local: bool, index: Option<Type>, calls: bool, mode: u64)
    -> [u64; 3]
{
    let (vector, width) = match index { Some(i) => (i.reg, i.bits), None => (false, 0) };
    generated_operand::omega_index([
        value.reg as u64, value.bits as u64, value.slots as u64, pos, local as u64,
        index.is_some() as u64, vector as u64, width as u64, calls as u64, mode,
    ]).1
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires source <= 5,
    ensures r == match source {
        1 if !present => 10int,
        1 if !number => 6,
        1 if !fits => 11,
        3 if !project => 7,
        _ if 1 <= source <= 3 && !closed => 8,
        _ if 1 <= source <= 2 && !valid => 9,
        3 if !one => 4,
        _ => source as int,
    },
))]
fn finish_index(source: u64, valid: bool, present: bool, number: bool, fits: bool,
    project: bool, closed: bool, one: bool) -> u64 {
    generated_operand::omega_finish_index([
        source, valid as u64, present as u64, number as u64, fits as u64,
        project as u64, closed as u64, one as u64,
    ]).1[0]
}

pub(crate) enum Operand<'a,'v> {
    Read,
    Fold,
    Call(&'a str, &'a [Token<'a>]),
    Whole(&'v Value),
    Word(Atom, u16),
    Dynamic(&'v Value, Atom),
}

#[derive(Debug)]
pub(crate) enum ReferenceError<'a> {
    Unbound, Scalar, Shape, Unchecked, Eof, Literal, Overflow, Projection, Close(&'a str), Range,
}
struct Visible<'v> {
    outer: &'v Symbols<Value>,
    local: Option<(&'v str,&'v Value)>,
}

impl<'v> Visible<'v> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.valid(), mark <= 20,
        ensures match r.1 {
            Some(v) => self.binding(name.spec_bytes()) == Some(*v),
            None => self.binding(name.spec_bytes()).is_none(),
        },
        r.0 == (if axis {
            if lane { 2int } else if self.binding(name.spec_bytes()).is_some() { 7 } else { 6 }
        } else if mark == 1 { 1 }
        else if lane { if mark == 9 { 3 } else { 2 } }
        else if self.binding(name.spec_bytes()).is_none() { 5 }
        else if mark == 9 { 4 } else { 0 }),
    ))]
    fn resolve(&self, name: &str, mark: u64, axis: bool, lane: bool) -> (u64,Option<&'v Value>) {
        let state = match self.local {
            Some((key,_)) => name_order(name.as_bytes(),key.as_bytes()) == 0,
            None => false,
        };
        let outer = self.outer.get(name);
        let [action,slot] = generated_decl::omega_reference([
            mark, axis as u64, lane as u64, state as u64, outer.is_some() as u64,
        ]).1;
        let value = match slot {
            1 => Some(self.local.unwrap().1),
            2 => outer,
            _ => None,
        };
        (action,value)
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
            Operand::Dynamic(table,axis) => {
                &&& !local && index.is_some() && checked && v.reg && *table == v
                &&& !index.unwrap().reg && index.unwrap().bits <= 64
                &&& index.unwrap().lanes.len() == 1 && index.unwrap().lanes@[0] == axis
                &&& !pair || ts[1].operand != 14
            },
            _ => false,
        }
    }
}

impl<'a> Cursor<'a> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires marked_types(*old(self)), names.valid(),
            old(self).tokens.len() > 0, old(self).tokens[0].operand == 9,
        ensures r.is_err() ==> *old(self) == *final(self),
            r.is_ok() ==> suffix_of(*old(self),*final(self))
                && final(self).position == old(self).position + 3
                && indexed_value(old(self).tokens@,*names,*v,lane,binding,pair,calls || mode == 3,r.unwrap()),
    ))]
    fn read_index<'v>(&mut self, names: &Visible<'_>, v: &'v Value,
        lane: Option<(&[u8],u64)>, binding: Option<(&[u8],u64)>, pair: bool, calls: bool, mode: u64)
        -> Result<Operand<'a,'v>,ReferenceError<'a>>
    {
        use ReferenceError::*;
        let ts = self.tokens;
        let raw = if ts.len() > 1 { ts[1].raw } else { "" };
        let (kind, binding_value) = names.resolve(raw,0,true,bound_spelling(raw,lane));
        let (number,index) = match kind {
            2 => (Some(lane.unwrap().1),None),
            7 => (None,binding_value),
            _ => (number_argument(raw.as_bytes(),binding,false,false).0,None),
        };
        let i = match number { Some(n) => n, None => 0 };
        let (shape,one) = match index {
            Some(t) => (Some(t.ty()),t.lanes.len() == 1),
            None => (None,false),
        };
        let [source,valid,width] = subscript(v.ty(),i,kind == 2,shape,calls,mode);
        let marks = layout(0);
        let project = ts.len() <= 1 || ts[1].operand != marks[3] || projection(pair,false,false);
        let closed = ts.len() >= 3 && ts[2].operand == marks[4];
        let result = match finish_index(source,valid == 1,ts.len() > 1,number.is_some(),
            i <= usize::MAX as u64,project,closed,one)
        {
            0 => return Err(Scalar),
            1 | 2 => Operand::Word(v.lanes[i as usize],width as u16),
            3 => Operand::Dynamic(v,index.unwrap().lanes[0]),
            4 => return Err(Shape),
            5 => return Err(Unchecked),
            6 => return Err(Literal),
            7 => return Err(Projection),
            8 => return Err(Close(if ts.len() > 2 { ts[2].raw } else { "" })),
            10 => return Err(Eof),
            11 => return Err(Overflow),
            _ => return Err(Range),
        };
        self.take(3,Slot::Span).unwrap();
        Ok(result)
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
        let mark = if self.tokens.is_empty() { 0 } else { self.tokens[0].operand };
        let (source, base) = names.resolve(name,mark,false,bound_spelling(name,lane));
        #[cfg(verus_keep_ghost)]
        proof! { assert(suffix_of(*self,*self)); }
        match source {
            0 => Ok(Operand::Whole(base.unwrap())),
            1 => {
                self.take(1,Slot::Operand(source)).unwrap();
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
    requires mark <= 20,
    ensures r[0] == (if reg || bits > 64 { 0int } else if bits == 0 { 1 }
            else if prior != 0 && prior != bits { 2 } else { 3 }),
        r[1] == (if mark == 10 { 10int } else { 8 }),
        r[0] == 1 ==> r[2] == prior, r[0] == 3 ==> r[2] == bits,
        r[3] == (if bits == 0 && value > largest { value } else { largest }),
))]
fn register_item(
    reg: bool, bits: u16, prior: u16, mark: u64, largest: u64, value: u64,
) -> [u64; 4] {
    let next = common_width(prior, bits, 0);
    generated_operand::omega_item([
        reg as u64, bits as u64, next as u64, mark, largest, value,
    ]).1
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures fold ==> ext_equal(r, [1u64,8,18,19]),
        !fold ==> ext_equal(r, [1u64,8,31,5]),
))]
fn operand_form(fold: bool) -> [u64; 4] {
    generated_operand::omega_form([fold as u64]).1
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Child {
    Complete, InvalidComparison, Save(u64, bool), Select(bool), Lane,
    Byte, Argument, Start(u64), Update,
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires 1 <= state <= 11,
    ensures r == (if state <= 2 { Child::Complete }
        else if state <= 4 && reg { Child::InvalidComparison }
        else if state == 3 { Child::Save(4, end == 9) }
        else if state == 4 { Child::Save(5, equal) }
        else if state == 5 { Child::Save(6, equal) }
        else if state == 6 { Child::Select(equal) }
        else if state == 7 { Child::Lane }
        else if state == 8 { Child::Byte }
        else if state == 9 { Child::Argument }
        else if state == 10 { Child::Start(11) }
        else { Child::Update }),
))]
fn child(state: u64, reg: bool, end: u64, equal: bool) -> Child {
    let (_, [action, eq]) = generated_operand::omega_child([state, reg as u64, end, equal as u64]);
    match action {
        0 => Child::InvalidComparison,
        1 => Child::Complete,
        4..=6 => Child::Save(action, eq == 1),
        7 => Child::Select(eq == 1),
        8 => Child::Lane,
        9 => Child::Byte,
        10 => Child::Argument,
        11 => Child::Start(action),
        _ => Child::Update,
    }
}

// A suspended frame owns the partial register and the entire pending operation.
// Select operands live on a separate stack, shared by nested selections.
pub(crate) struct Frame<'s> {
    pub(crate) state: u64,
    pub(crate) token: usize,
    pub(crate) pending: Option<(Value, Op, usize)>,
    pub(crate) equal: bool,
    pub(crate) work: Work<'s>,
}

// A suspended call owns its actual schedule, including the remaining phases.
pub(crate) enum Work<'s> {
    Plain,
    Register(Register),
    Argument(Box<Invocation<'s>>),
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

struct Reduction {
    mode: u64,
    parent: bool,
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
        requires old(self).valid(), round < 64, started <= 64,
        ensures final(self).valid(), final(self).index == old(self).index, final(self).state == old(self).state,
            final(self).outer == old(self).outer, final(self).rows == old(self).rows, final(self).bits == old(self).bits,
            r[0] <= 2, r[0] != 0 ==> r[1] == round + 1,
            (r[0] == 1) == (r[0] != 0 && round == 0),
            (r[0] != 0) == (old(self).bits > 0 && old(self).rows < 4096 && value.bits == old(self).bits
                && value.lanes.len() > 0 && match old(self).current {
                    None => round == 0, Some((i,_)) => i + 1 == round && round == started,
                }),
            final(self).current == (if r[0] != 0 { Some((round,value)) } else { old(self).current }),
    ))]
    fn bind(&mut self, round: usize, value: Value, started: u64) -> [u64;2] {
        let [phase,width,room] = self.plan();
        if phase == 0 || value.bits != width as u16 || value.lanes.is_empty() { return [0,0]; }
        let expected = match &self.current { None => 0, Some((i,_)) => *i as u64 + 1 };
        let step = generated_expr::omega_resume([round as u64,started,expected,room]).1;
        if step[0] != 0 { self.current = Some((round,value)); }
        step
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.valid(), names.valid(),
        ensures r.0.valid(), r.0.outer == names, r.2 == (self.bits > 0),
            r.0.local.is_some() == self.current.is_some(),
            self.current.is_none() ==> r.1 == (if self.bits == 0 { lane } else { None }),
            self.current.is_some() ==> {
                &&& r.0.local.unwrap().0 == self.state && *r.0.local.unwrap().1 == self.current.unwrap().1
                &&& r.1.is_some() && r.1.unwrap().0@ == self.index.spec_bytes()
                &&& r.1.unwrap().1 == self.current.unwrap().0
            },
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
    Lookup(usize, Value, Atom),
    Select(usize, bool, [Value; 4]),
    Byte(usize, Atom, &'a [u8]),
    Inline(usize, Box<Invocation<'s>>),
}

pub(crate) trait EvalHost: WordHost + CallHost {
    #[cfg_attr(verus_keep_ghost, verus_spec(
        ensures final(self).sent().len() == 0, final(self).returned().len() == 0,
            final(self).submitted().len() == 0, final(self).failure().is_none(),
            final(self).bindings().len() == 0 && final(self).limits().len() == 0,
    ))]
    fn begin(&mut self, token: usize);

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires condition.valid(), out.valid(),
        ensures final(self).failure().is_none(), final(self).bindings().len() == 0,
            final(self).limits().len() == 0,
            r.is_some() ==> r.unwrap().len() == out.count && out.bits <= 64,
    ))]
    fn projection(&mut self, condition: &Pair, out: &Pair, equal: bool) -> Option<Vec<Atom>>;

}

#[cfg(verus_keep_ghost)]
verus! {
    impl Pair<'_> {
        pub closed spec fn typed_operands(&self, x: &Value, y: &Value, width: u16) -> bool {
            &&& self.valid() && self.left == x && self.right == y
            &&& self.bits == (if x.bits != 0 { x.bits } else if y.bits != 0 { y.bits } else { width })
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires (args.len() == 2 || args.len() == 4), 1 <= width <= 4096,
    ensures {
        let cmp = args.len() == 4;
        let first = if cmp { pair_error(&args[3],&args[2],64) } else { None };
        &&& (match r { Err(e) => Some(e), Ok(_) => None }) ==
            (if first.is_some() { first } else { pair_error(&args[1],&args[0],width) })
        &&& r.is_ok() ==> {
            let (test,out) = r.unwrap();
            &&& test.is_some() == cmp
            &&& test.is_some() ==> test.unwrap().typed_operands(&args[3],&args[2],64)
            &&& out.typed_operands(&args[1],&args[0],width)
        }
    },
))]
pub(crate) fn expression_pairs<'a>(args: &'a [Value], width: u16)
    -> Result<(Option<Pair<'a>>,Pair<'a>),u64>
{
    let mut test: Option<Pair<'a>> = None;
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            args.len() == 2 || args.len() == 4, 1 <= width, width <= 4096,
            verus_proof_expr!(match &test {
                Some(p) => args.len() == 4 && p.typed_operands(&args[3],&args[2],64)
                    && pair_error(&args[3],&args[2],64).is_none(),
                None => true,
            }),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((test.is_none() as usize,));
        let (_, [i,j,fallback,more]) = generated_wiring::omega_pair_order([
            args.len() as u64,test.is_some() as u64,width as u64,
        ]);
        let x = &args[i as usize];
        let y = &args[j as usize];
        let bits = generated_wiring::omega_pair_width([
            fallback,x.lanes.len() as u64,x.bits as u64,y.bits as u64,
        ]).1[0];
        if bits == 0 { return Err(2); }
        let p = pair(x,y,bits as u16)?;
        if more == 0 { return Ok((test,p)); }
        test = Some(p);
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires 1 <= width <= 4096, match item { EvalRequest::Inline(_,call) => call.closed(), _ => true },
    ensures match item {
        EvalRequest::Inline(_,call) => match r {
            Ok(v) => v.lanes.len() == call.schedule.sizes[4]
                && final(host).sent().len() == call.schedule.sizes[1]
                && final(host).submitted().len() == call.schedule.sizes[2] + call.schedule.sizes[3]
                && walked(final(host).sent(),final(host).returned(),final(host).submitted(),
                    call.callee.checks@,call.args@,call.callee.nodes@,call.callee.requires@,call.callee.result@,
                    v.lanes@,call.callee.nodes.len()+call.callee.requires.len()+call.callee.checks.len()+call.callee.result.len()),
            Err(_) => true,
        },
        _ => true,
    },
    match r { Ok(v) => v.lanes.len() > 0 && v.bits <= 4096, Err(_) => true },
))]
fn lower_request<'s,H: EvalHost>(item: EvalRequest<'_,'s>, host: &mut H, width: u16)
    -> Result<Value,ExprError<'s>>
{
    use EvalRequest::*;
    let (token,table,axis) = match item {
        Apply(at,op,parts) => {
            host.begin(at);
            let operands = match expression_pairs(&parts,width) {
                Ok((_,pair)) => pair,
                Err(code) => return Err(ExprError::Pair(code)),
            };
            return match operands.arithmetic(op,host) {
                Ok(v) => Ok(v),
                Err(e) => Err(ExprError::Host(e)),
            };
        }
        Select(at,eq,parts) => {
            host.begin(at);
            let (condition,out) = match expression_pairs(&parts,width) {
                Ok((test,out)) => (test.unwrap(),out),
                Err(code) => return Err(ExprError::Pair(code)),
            };
            let cached = host.projection(&condition,&out,eq);
            return match condition.choose(eq,&out,cached,host) {
                Ok(v) => Ok(v),
                Err(e) => Err(ExprError::Host(e)),
            };
        }
        Inline(at,call) => {
            host.begin(at);
            if !call.callee.aligned(call.args.len(),call.schedule.sizes) {
                return Err(ExprError::InvalidCall);
            }
            return match call.expand(host) {
                Ok(v) => Ok(v),
                Err(InlineError::Invalid) => Err(ExprError::InvalidCall),
                Err(InlineError::Host(e)) => Err(ExprError::Host(e)),
            };
        }
        Byte(at,i,text) => {
            if text.len() > 128 { return Err(ExprError::Text); }
            (at,Table::Text(text),i)
        }
        Lookup(at,ref v,i) => {
            if v.lanes.is_empty() || v.lanes.len() > 64 || v.bits > 64 { return Err(ExprError::Scalar); }
            (at,Table::Register(&v.lanes,v.bits),i)
        }
    };
    host.begin(token);
    match table.read(axis,width,host) {
        Ok((word,bits)) => {
            let mut lanes = Vec::new();
            lanes.push(word);
            Ok(Value { reg: false, bits, lanes })
        }
        Err(TableError::Literal) => Err(ExprError::Literal),
        Err(TableError::Host(e)) => Err(ExprError::Host(e)),
    }
}

pub(crate) struct OperandScope<'v> {
    pub names: &'v Symbols<Value>,
    pub types: &'v Symbols<Type>,
    pub used_width: bool,
    pub lane: Option<(&'v [u8], u64)>,
    pub binding: Option<(&'v [u8], u64)>,
    pub pair: bool,
    pub width: u16,
    pub calls: bool,
    pub mode: u64,
}

pub(crate) trait Reader<'a,'s>: EvalHost {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r.names.valid(), r.types.checked_types(), 1 <= r.width <= 4096,
            forall|key:Seq<u8>| match #[trigger] r.names.binding(key) {
                Some(v) => v.lanes.len() > 0 && v.bits <= 4096,
                None => true,
            },
    ))]
    fn inputs(&self) -> OperandScope<'_>;

    fn used_width(&mut self, used: bool);

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r.is_some() ==> r.unwrap().ready(),
    ))]
    fn scope(&self) -> Option<Scope<'s>>;
}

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

enum ExprStep<'a,'s> {
    Resume(Value),
    Read, Apply(usize, Op, [Value; 2]), Return(Value),
    Select(usize, bool, [Value; 4]),
    Byte(usize, Atom, &'a [u8]), Argument(usize, Option<Box<Invocation<'s>>>),
    Fold(Option<usize>, Value),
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
        (raw.bits == 0 || raw.bits == ty.bits) && constants_fit(raw,ty.bits) && has_storage(raw,ty)
    }

    spec fn bound_value(raw: Value, ty: Type, v: Value) -> bool {
        &&& bindable(raw,ty)
        &&& v.bits == ty.bits && v.reg == ty.reg && v.lanes.len() == ty.slots
        &&& forall|j:int| 0 <= j < ty.slots ==> #[trigger] v.lanes@[j] == word_at(raw,j)
    }

    impl<'s> Invocation<'s> {
        spec fn signature(self) -> bool {
            &&& self.schedule.valid()
            &&& self.callee.sizes() == self.schedule.sizes
            &&& self.callee.countdown.is_none() && self.callee.fallback.len() == 0
            &&& forall|i:int| 0 <= i < self.callee.params.len() ==> input_type(#[trigger] self.callee.params[i])
        }

        spec fn waiting(self) -> bool {
            &&& self.signature() && self.schedule.phase == 1 && self.schedule.done > 0
            &&& self.args.len() == parameter_base(self.callee.params@, self.schedule.done - 1)
        }

        pub(crate) closed spec fn closed(self) -> bool {
            &&& self.signature() && self.schedule.rank() == self.callee.params.len() + 1
            &&& self.args.len() == parameter_base(self.callee.params@, self.callee.params.len() as int)
        }

        spec fn appended(self, prior: Self, raw: Value) -> bool {
            let i = prior.schedule.done - 1;
            let ty = prior.callee.params@[i];
            let base = prior.args.len() as int;
            &&& self.callee == prior.callee
            &&& self.schedule.sizes == prior.schedule.sizes && self.schedule.rank() == prior.schedule.rank()+1
            &&& self.args.len() == base + ty.slots
            &&& self.args@.take(base) == prior.args@
            &&& bindable(raw,ty)
            &&& forall|j:int| 0 <= j < ty.slots ==> #[trigger] self.args@[base+j] == word_at(raw,j)
        }
    }

    // Selection states 4, 5 and 6 own one, two and three saved operands.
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
                Work::Plain => state <= 6 || state == 8,
                Work::Register(r) => state == 7 && r.bits <= 64 && r.lanes.len() < 64,
                Work::Argument(c) => state == 9 && c.waiting(),
                Work::Fold(d,n,ty) => input_type(ty) && 1 <= n <= 64 && d <= n
                    && (if d == 0 { state == 10 } else { state == 11 }),
            }
        }
    }

    impl<'s> Frame<'s> {
        spec fn held(self) -> int {
            if 4 <= self.state <= 6 { self.state - 3 } else { 0 }
        }

        spec fn valid(self, depth: int) -> bool {
            &&& 1 <= self.state <= 11
            &&& (self.state == 1) == (depth == 0)
            &&& self.work.fits(self.state)
        }

        pub(crate) closed spec fn fresh(self, state: u64, token: usize) -> bool {
            &&& self.state == state
            &&& self.token == token
            &&& self.pending.is_none()
            &&& !self.equal
            &&& self.work.fits(state)
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires kind == 0 || 3 <= kind <= 7 || kind == 12,
        work.fits(if kind == 0 { 1 } else if kind == 3 { 2 } else if kind == 4 { 3 }
            else if kind == 12 { 7 } else if kind == 6 { 8 } else if kind == 7 { 10 } else { 9 }),
    ensures r.work == work, r.fresh(if kind == 0 { 1 } else if kind == 3 { 2 }
        else if kind == 4 { 3 } else if kind == 12 { 7 } else if kind == 6 { 8 }
        else if kind == 7 { 10 } else { 9 }, token),
))]
fn new_frame<'s>(kind: u64, token: usize, work: Work<'s>) -> Frame<'s> {
    let state = generated_terminal::omega_frame([kind]).1[0];
    Frame { state, token, pending: None, equal: false, work }
}

impl<'s> Frame<'s> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires 1 <= self.state <= 11,
        ensures r.mode == (if !ready { 7u64 } else if self.pending.is_some() { 0u64 } else if self.state <= 6 { self.state } else { 1u64 }),
            r.mode <= 7, r.parent == (self.state != 1),
    ))]
    fn reduction(&self, ready: bool) -> Reduction {
        let (_, [mode, back]) = generated_terminal::omega_reduction([self.state, self.pending.is_some() as u64, ready as u64]);
        Reduction { mode, parent: back != 0 }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(
        ensures final(saved)@ == old(saved)@.push(value),
            final(self).state == next, final(self).equal == equal,
            final(self).token == old(self).token, final(self).pending == old(self).pending,
            final(self).work == old(self).work,
    ))]
    fn save(&mut self, saved: &mut Vec<Value>, value: Value, next: u64, equal: bool) {
        self.state = next;
        self.equal = equal;
        saved.push(value);
    }
}


impl Register {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).lanes.len() < 64, old(self).bits <= 64,
            v.lanes.len() > 0, old(c).position + old(c).tokens.len() <= 4096,
            old(c).tokens.len() > 0 ==> old(c).tokens[0].operand <= 20,
        ensures r.is_ok() ==> final(self).lanes.len() < 64 && final(self).bits <= 64,
            r.is_ok() ==> old(c).tokens.len() > 0 && final(c).position == old(c).position + 1
                && final(c).tokens@ == old(c).tokens@.skip(1),
            match r {
                Err(e) => e is Scalar || e is Width || e is Comma || e is Literal || e is Capacity,
                Ok(None) => final(self).lanes@ == old(self).lanes@.push(v.lanes[0])
                    && old(c).tokens[0].operand == 8,
                Ok(Some(out)) => {
                    &&& old(c).tokens[0].operand == 10
                    &&& out.reg && out.bits == final(self).bits
                    &&& out.lanes@ == old(self).lanes@.push(v.lanes[0])
                    &&& 1 <= out.lanes.len() <= 64
                },
            },
    ))]
    fn lane<'s>(&mut self, c: &mut Cursor<'_>, v: Value) -> Result<Option<Value>, ExprError<'s>> {
        let item = v.lanes[0];
        let n = match item { Atom::Const(n) => n, _ => 0 };
        let mark = if c.tokens.is_empty() { 0 } else { c.tokens[0].operand };
        let [action, sep, next, high] = register_item(v.reg, v.bits, self.bits, mark, self.literal, n);
        match action {
            1 | 3 => {}
            2 => return Err(ExprError::Width),
            _ => return Err(ExprError::Scalar),
        }
        if c.take(1, Slot::Operand(sep)).is_err() { return Err(ExprError::Comma); }
        let bits = next as u16;
        let fits = literals_fit(0, bits, &[Atom::Const(high)]);
        let room = check_room(self.lanes.len() + 2, 64);
        let end = generated_terminal::omega_lane_end([sep, room as u64, fits as u64]).1[0];
        self.bits = bits;
        self.literal = high;
        self.lanes.push(item);
        match end {
            1 => Ok(None),
            2 => {
                let mut lanes = Vec::new();
                std::mem::swap(&mut self.lanes, &mut lanes);
                Ok(Some(Value { reg: true, bits, lanes }))
            }
            3 => Err(ExprError::Literal),
            _ => Err(ExprError::Capacity),
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r.valid(), r.frame.fresh(1,0)))]
pub(crate) fn expression<'s>() -> Expression<'s> {
    Expression { frame: new_frame(0, 0, Work::Plain), parents: Vec::new(), saved: Vec::new() }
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
        requires old(self).valid(), head is Group || head is Select || head is Register || head is Byte,
        ensures final(self).valid(), final(self).parents@ == old(self).parents@.push(old(self).frame),
            final(self).saved == old(self).saved,
            final(self).frame.fresh(match head {
                Primary::Group => 2, Primary::Select => 3, Primary::Register => 7, _ => 8,
            }, token),
            head is Register ==> match final(self).frame.work {
                Work::Register(v) => v.bits == 0 && v.literal == 0 && v.lanes.len() == 0,
                _ => false,
            },
    ))]
    pub(crate) fn enter(&mut self, head: Primary<'_>, token: usize) {
        let (kind, work) = match head {
            Primary::Group => (3, Work::Plain),
            Primary::Select => (4, Work::Plain),
            Primary::Register => (12, Work::Register(Register { bits: 0, literal: 0, lanes: Vec::new() })),
            _ => (6, Work::Plain),
        };
        self.push(new_frame(kind, token, work));
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires old(self).valid(), 1 <= count <= 64, input_type(ty),
        ensures final(self).valid(), final(self).parents@ == old(self).parents@.push(old(self).frame),
            final(self).saved == old(self).saved, final(self).frame.fresh(10, token),
            final(self).frame.work == Work::Fold(0, count, ty),
    ))]
    pub(crate) fn enter_fold(&mut self, count: usize, ty: Type, token: usize) {
        self.push(new_frame(7, token, Work::Fold(0, count, ty)));
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).valid(), call.valid(), call.rank() == 0, call.sizes == callee.sizes(),
            callee.countdown.is_none(), callee.fallback.len() == 0,
            forall|i:int| 0 <= i < callee.params.len() ==> input_type(#[trigger] callee.params[i]),
            old(c).position + old(c).tokens.len() <= 4096,
        ensures final(self).valid(), final(self).saved == old(self).saved,
            r.is_ok() == (callee.params.len() > 0 || head_mark(old(c).tokens@,0) == 5),
            match r {
                Err(n) => n == 5 && *final(c) == *old(c) && *final(self) == *old(self),
                Ok(Some(done)) => callee.params.len() == 0 && done.closed() && done.callee == callee
                    && done.schedule.sizes == call.sizes && *final(self) == *old(self)
                    && final(c).position == old(c).position + 1 && final(c).tokens@ == old(c).tokens@.skip(1),
                Ok(None) => callee.params.len() > 0 && *final(c) == *old(c)
                    && final(self).parents@ == old(self).parents@.push(old(self).frame)
                    && final(self).frame.fresh(9, token)
                    && match final(self).frame.work {
                        Work::Argument(a) => a.schedule.sizes == call.sizes && a.schedule.done == 1
                            && a.callee == callee && a.args.len() == 0,
                        _ => false,
                    },
            },
    ))]
    pub(crate) fn enter_call(&mut self, c: &mut Cursor<'_>, callee: &'s Compiled,
        mut call: Call, token: usize) -> Result<Option<Box<Invocation<'s>>>,u64>
    {
        let event = call.next();
        let invocation = Box::new(Invocation { callee, args: Vec::with_capacity(callee.inputs), schedule: call });
        match event {
            Some(CallItem::Argument(_mark, _)) => {
                #[cfg(verus_keep_ghost)]
                proof! { assert(_mark == 0); }
                self.push(new_frame(5, token, Work::Argument(invocation)));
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
        requires old(self).valid(),
            reduction.mode == (if old(self).frame.pending.is_some() { 0u64 }
                else if old(self).frame.state <= 6 { old(self).frame.state } else { 1u64 }),
            reduction.parent == (old(self).frame.state != 1),
            value.lanes.len() > 0, value.bits <= 4096,
            old(c).position + old(c).tokens.len() <= 4096,
            old(c).tokens.len() > 0 ==> old(c).tokens[0].operand <= 20,
        ensures r.is_ok() ==> final(self).valid() && suffix_of(*old(c),*final(c))
                && final(self).parents.len() <= old(self).parents.len(),
            match r {
                Err(ExprError::Argument(token,i,callee)) => {
                    &&& token == old(self).frame.token && *final(c) == *old(c)
                    &&& match old(self).frame.work {
                        Work::Argument(a) => a.callee == callee && i+1 == a.schedule.done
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
                        &&& old(self).parents.len() > 0
                        &&& final(self).frame == old(self).parents@.last()
                        &&& final(self).parents@ == old(self).parents@.drop_last()
                        &&& final(self).saved == old(self).saved
                        &&& final(c).position == old(c).position + 1
                        &&& v.lanes.len() > 0 && v.bits <= 4096
                        &&& if old(self).frame.state == 2 {
                            old(c).tokens[0].operand == 5 && v == value
                        } else {
                            &&& old(c).tokens[0].operand == 10 && v.reg
                            &&& match old(self).frame.work {
                                Work::Register(reg) => v.lanes@ == reg.lanes@.push(value.lanes[0]),
                                _ => false,
                            }
                        }
                    },
                    ExprStep::Return(v) => old(self).parents.len() == 0 && old(self).saved.len() == 0 && v == value,
                    ExprStep::Apply(pos,op,p) => old(self).frame.pending == Some((p[1],op,pos))
                        && final(self).frame.pending.is_none() && p[0] == value && *final(c) == *old(c)
                        && final(self).parents == old(self).parents && final(self).saved == old(self).saved
                        && final(self).frame.work == old(self).frame.work
                        && final(self).frame.token == old(self).frame.token,
                    ExprStep::Argument(token,next) => {
                        let ts = old(c).tokens@;
                        &&& ts.len() > 0 && final(c).position == old(c).position + 1
                        &&& final(c).tokens@ == ts.skip(1)
                        &&& token == old(self).frame.token && final(self).saved == old(self).saved
                        &&& match old(self).frame.work {
                            Work::Argument(prior) => {
                                &&& next.is_some() == (prior.schedule.done == prior.callee.params.len())
                                &&& match next {
                                    Some(done) => ts[0].operand == 5 && done.closed() && done.appended(*prior,value)
                                        && final(self).frame == old(self).parents@.last()
                                        && final(self).parents@ == old(self).parents@.drop_last(),
                                    None => ts[0].operand == 8 && final(self).parents == old(self).parents
                                        && final(self).frame.token == token
                                        && match final(self).frame.work {
                                            Work::Argument(a) => a.appended(*prior,value),
                                            _ => false,
                                        },
                                }
                            },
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
                                &&& match next {
                                    Some(j) => j == d && j < n
                                        && final(self).parents == old(self).parents
                                        && final(self).frame.work == Work::Fold((d+1) as usize,n,ty),
                                    None => final(self).frame == old(self).parents@.last()
                                        && final(self).parents@ == old(self).parents@.drop_last(),
                                }
                            },
                            _ => false,
                        }
                    },
                    ExprStep::Select(token,eq,p) => {
                        let s = old(self).saved@;
                        &&& token == old(self).frame.token && eq == old(self).frame.equal
                        &&& s.len() >= 3 && final(self).saved@ == s.take(s.len()-3)
                        &&& p[0] == value && p[1] == s[s.len()-1]
                        &&& p[2] == s[s.len()-2] && p[3] == s[s.len()-3]
                        &&& final(self).frame == old(self).parents@.last()
                        &&& final(self).parents@ == old(self).parents@.drop_last()
                    },
                    ExprStep::Byte(token,index,text) => {
                        let ts = old(c).tokens@;
                        &&& old(self).frame.state == 8 && token == old(self).frame.token
                        &&& !value.reg && value.bits <= 64 && index == value.lanes[0]
                        &&& ts.len() >= 3 && ts[0].operand == 8 && ts[2].operand == 5
                        &&& ts[1].decoded.is_some() && text@ == ts[1].decoded.unwrap()@
                        &&& final(c).position == old(c).position + 3 && final(c).tokens@ == ts.skip(3)
                        &&& final(self).frame == old(self).parents@.last()
                        &&& final(self).parents@ == old(self).parents@.drop_last()
                        &&& final(self).saved == old(self).saved
                    },
                    ExprStep::Read => final(self).parents == old(self).parents
                        && final(self).frame.token == old(self).frame.token
                        && (old(self).frame.state >= 9 ==> final(self).frame.work == old(self).frame.work),
                },
            },
    ))]
    fn reduce_child<'a>(&mut self, c: &mut Cursor<'a>, value: Value, reduction: Reduction)
        -> Result<ExprStep<'a,'s>, ExprError<'s>>
    {
        let f = &mut self.frame;
        if reduction.mode == 0 {
            let (x, op, at) = f.pending.take().unwrap();
            return Ok(ExprStep::Apply(at, op, [value, x]));
        }
        let at = c.position;
        let end = match c.infix(reduction.mode) {
            Infix::Reject => return Err(ExprError::Delimiter),
            Infix::Extend(op) => {
                f.pending = Some((value, op, at));
                return Ok(ExprStep::Read);
            }
            Infix::Return(end) => end,
        };
        let action = child(f.state, value.reg, end, f.equal);
        let step = match action {
            Child::Complete => {
                if !reduction.parent { return Ok(ExprStep::Return(value)); }
                ExprStep::Resume(value)
            }
            Child::InvalidComparison => return Err(ExprError::Comparison),
            Child::Save(next, eq) => {
                f.save(&mut self.saved, value, next, eq);
                return Ok(ExprStep::Read);
            }
            Child::Select(eq) => {
                let stack = &mut self.saved;
                ExprStep::Select(f.token, eq, [value, stack.pop().unwrap(),
                    stack.pop().unwrap(), stack.pop().unwrap()])
            }
            Child::Lane => {
                let Work::Register(reg) = &mut f.work else { unreachable!() };
                match reg.lane(c, value)? {
                    Some(register) => ExprStep::Resume(register),
                    None => return Ok(ExprStep::Read),
                }
            }
            Child::Byte => ExprStep::Byte(f.token, value.lanes[0], c.byte_tail(value.reg,value.bits)?),
            Child::Argument => {
                let mut work = Work::Plain;
                std::mem::swap(&mut f.work, &mut work);
                let Work::Argument(mut call) = work else { unreachable!() };
                let i = call.schedule.done - 1;
                let Some(v) = value.typed(call.callee.params[i]) else {
                    return Err(ExprError::Argument(f.token, i, call.callee));
                };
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
                match call.schedule.next() {
                    Some(CallItem::Argument(mark,_)) => {
                        f.work = Work::Argument(call);
                        if c.take(1,Slot::Operand(mark)).is_err() { return Err(ExprError::Mark(mark,0)); }
                        return Ok(ExprStep::Argument(f.token, None));
                    }
                    Some(CallItem::Close(mark)) => {
                        if c.take(1,Slot::Operand(mark)).is_err() { return Err(ExprError::Mark(mark,0)); }
                        ExprStep::Argument(f.token, Some(call))
                    }
                    _ => unreachable!(),
                }
            }
            Child::Start(_) | Child::Update => {
                let Work::Fold(done, count, ty) = f.work else { unreachable!() };
                let Some(value) = value.typed(ty) else {
                    return Err(if done == 0 { ExprError::Seed } else { ExprError::Update(done-1) });
                };
                let (_, [mark, slot, _, scope, _]) = generated_operand::omega_step([
                    count as u64, done as u64, 0, 3, 0,
                ]);
                if c.take(1, Slot::Operand(mark)).is_err() {
                    return Err(ExprError::Mark(mark,0));
                }
                if scope != 10 {
                    f.work = Work::Fold(slot as usize, count, ty);
                    if let Child::Start(next) = action { f.state = next; }
                    let round = (slot-1) as usize;
                    return Ok(ExprStep::Fold(Some(round), value));
                }
                ExprStep::Fold(None, value)
            }
        };
        self.restore();
        Ok(step)
    }
}

impl<'a> Cursor<'a> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).position + old(self).tokens.len() <= 4096,
        ensures {
            let ts = old(self).tokens@;
            let valid = !reg && bits <= 64;
            let comma = head_mark(ts,0) == 8;
            let text = ts.len() >= 2 && ts[1].decoded.is_some();
            let close = head_mark(ts,2) == 5;
            &&& r.is_ok() == (valid && comma && text && close)
            &&& r.is_err() ==> *final(self) == *old(self)
            &&& match r {
                Ok(bytes) => ts.len() >= 3 && bytes@ == ts[1].decoded.unwrap()@
                    && final(self).position == old(self).position + 3 && final(self).tokens@ == ts.skip(3),
                Err(ExprError::Index) => !valid,
                Err(ExprError::Text) => valid && comma && !text,
                Err(ExprError::Mark(n,i)) => valid && ((!comma && n == 8 && i == 0)
                    || (comma && text && !close && n == 5 && i == 2)),
                Err(_) => false,
            }
        },
    ))]
    fn byte_tail<'s>(&mut self, reg: bool, bits: u16) -> Result<&'a [u8],ExprError<'s>> {
        let ts = self.tokens;
        let comma = if ts.is_empty() { 0 } else { ts[0].operand };
        let text = ts.len() >= 2 && ts[1].decoded.is_some();
        let close = if ts.len() < 3 { 0 } else { ts[2].operand };
        let plan = operand_form(false);
        let code = generated_operand::omega_text_end([
            reg as u64, bits as u64, comma, text as u64, close, plan[1], plan[2], plan[3],
        ]).1[0];
        match code {
            1 => {
                self.take(3, Slot::Span).unwrap();
                Ok(ts[1].decoded.as_ref().unwrap().as_slice())
            }
            0 => Err(ExprError::Index),
            31 => Err(ExprError::Text),
            n => Err(ExprError::Mark(n, if n == 5 { 2 } else { 0 })),
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == (!alias && !known),
))]
pub fn fresh_state(alias: bool, known: bool) -> bool {
    generated_operand::omega_fresh([alias as u64, known as u64]).1[0] == 1
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires done <= count < usize::MAX,
    ensures r.is_none() == (done == count),
        r.is_some() ==> r.unwrap() < count &&
            (if reverse { r.unwrap() + done + 1 == count }
             else { r.unwrap() == done && count - (r.unwrap() + 1) < count - done }),
))]
pub fn operand_step(count: usize, done: usize, reverse: bool) -> Option<usize> {
    let (_, [_, slot, _, _, _]) = generated_operand::omega_step([count as u64, done as u64, reverse as u64, 0, 0]);
    if slot == 0 { None } else { Some((slot - 1) as usize) }
}

#[derive(Debug, PartialEq, Eq)]
pub enum CallItem {
    Argument(u64, usize), Close(u64), Node(usize), Premise(usize), Check(usize), Result(usize),
}

pub struct Call {
    pub(crate) sizes: [usize; 5],
    pub(crate) phase: u64,
    pub(crate) done: usize,
}

#[cfg(verus_keep_ghost)]
verus! {
    impl Call {
        pub closed spec fn lengths(&self) -> [usize; 5] { self.sizes }

        pub closed spec fn valid(&self) -> bool {
            &&& 1 <= self.phase <= 5
            &&& forall|k:int| 0 <= k < 5 ==> #[trigger] self.sizes[k] < usize::MAX
            &&& self.done <= self.sizes[self.phase - 1]
        }

        // The independent schedule counts the closing parenthesis as one event.
        pub closed spec fn rank(&self) -> int {
            let n = self.sizes;
            self.done as int + (if self.phase > 1 { n[0]+1 } else { 0 })
                + (if self.phase > 2 { n[1] as int } else { 0 })
                + (if self.phase > 3 { n[2] as int } else { 0 })
                + (if self.phase > 4 { n[3] as int } else { 0 })
        }

        pub closed spec fn event(&self, e: Option<CallItem>) -> bool {
            let n = self.sizes;
            let p = self.rank();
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
    requires forall|k:int| 0 <= k < 5 ==> #[trigger] sizes[k] < usize::MAX,
    ensures {
        let visible = first <= limit <= 4096 && 0 < slot <= limit &&
            if qualified { exact } else { first < slot };
        &&& r.is_ok() == (visible && !looped && fallback == 0)
        &&& (r == Err(CallError::Hidden)) == !visible
        &&& (r == Err(CallError::Shape)) == (visible && (looped || fallback > 0))
        &&& r.is_ok() ==> r.unwrap().valid() && r.unwrap().lengths() == sizes && r.unwrap().rank() == 0
    },
))]
pub(crate) fn start_call(slot: usize, first: usize, limit: usize, qualified: bool, exact: bool,
    looped: bool, fallback: usize, sizes: [usize;5]) -> Result<Call,CallError> {
    let phase = generated_operand::omega_call([
        slot as u64, first as u64, limit as u64, qualified as u64, exact as u64,
        looped as u64, fallback as u64,
    ]).1[0];
    match phase {
        0 => Err(CallError::Hidden),
        2 => Err(CallError::Shape),
        _ => Ok(Call { phase, sizes, done: 0 }),
    }
}

pub type Compiled = Function<Vec<Check>>;

#[derive(Clone,Copy)]
pub(crate) struct Scope<'s> {
    pub exports: &'s Exports<'s,Compiled>,
    pub first: usize,
    pub limit: usize,
}

#[cfg(verus_keep_ghost)]
verus! {
    impl<C> GroupTrace for Function<C> {
        closed spec fn spelling(&self) -> Seq<u8> { vstd::utf8::encode_utf8(self.name@) }
    }

    impl Compiled {
        pub closed spec fn sizes(&self) -> [usize;5] {
            [self.params.len(), self.nodes.len(), self.requires.len(), self.checks.len(), self.result.len()]
        }
    }

    impl<'s> Scope<'s> {
        pub closed spec fn ready(&self) -> bool { self.exports.ready() }
    }

    impl<'a> Exports<'a,Compiled> {
        pub closed spec fn ready(&self) -> bool {
            &&& self.aligned()
            &&& forall|i:int,k:int| 0 <= i < self.funcs.values.len() && 0 <= k < 5 ==>
                #[trigger] self.funcs.values@[i].sizes()[k] < usize::MAX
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
}

impl<'a> Exports<'a,Compiled> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.ready(),
        ensures
            !self.funcs.contains(name.spec_bytes()) ==> r == Err(CallError::Hidden),
            forall|i:int| 0 <= i < self.funcs.keys.len() && #[trigger] self.funcs.keys@[i]@ == name.spec_bytes()
                ==> {
                    let target = self.funcs.values[i];
                    let visible = accessible(self.paths@,first,limit,i,path);
                    let looped = target.countdown.is_some();
                    let paired = target.fallback.len() > 0;
                    let sizes = target.sizes();
                    &&& (r == Err(CallError::Hidden)) == !visible
                    &&& (r == Err(CallError::Shape)) == (visible && (looped || paired))
                    &&& r.is_ok() == (visible && !looped && !paired)
                    &&& r.is_ok() ==> *r.unwrap().0 == target && r.unwrap().1.lengths() == sizes
                },
            r.is_ok() ==> {
                let (f,plan) = r.unwrap();
                &&& plan.valid() && plan.rank() == 0 && plan.sizes == f.sizes()
                &&& f.countdown.is_none() && f.fallback.len() == 0
                &&& forall|j:int| 0 <= j < f.params.len() ==> input_type(#[trigger] f.params@[j])
            },
    ))]
    pub(crate) fn resolve_call(&self, first: usize, limit: usize,
        name: &str, path: &[Token<'_>]) -> Result<(&Compiled,Call),CallError>
    {
        let Some(slot) = self.funcs.slot(name) else { return Err(CallError::Hidden) };
        let index = slot - 1;
        let qualified = !path.is_empty();
        let exact = qualified && same_path(self.paths[index],path);
        let target = &self.funcs.values[index];
        let sizes = [target.params.len(),target.nodes.len(),target.requires.len(),
            target.checks.len(),target.result.len()];
        #[cfg(verus_keep_ghost)]
        proof! { assert(ext_equal(sizes,target.sizes())); }
        match start_call(slot,first,limit,qualified,exact,target.countdown.is_some(),
            target.fallback.len(),sizes) {
            Ok(schedule) => Ok((target,schedule)),
            Err(error) => Err(error),
        }
    }
}

impl Call {

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).valid(),
        ensures final(self).valid(), final(self).lengths() == old(self).lengths(), old(self).event(r),
            final(self).rank() == old(self).rank() + if r.is_some() { 1int } else { 0 },
    ))]
    pub fn next(&mut self) -> Option<CallItem> {
        loop {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                verus_proof_expr!(self.valid() && self.sizes == old(self).sizes),
                verus_proof_expr!(self.rank() == old(self).rank()),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases((6 - self.phase,));
            let count = self.sizes[(self.phase-1) as usize];
            let i = self.done;
            let (_, [mark, slot, _, action, next]) = generated_operand::omega_step([
                count as u64, i as u64, 0, 1, self.phase,
            ]);
            if action == 7 { return None; }
            self.phase = next;
            self.done = slot as usize;
            return Some(match action {
                0 => continue,
                1 => CallItem::Argument(mark, i),
                2 => CallItem::Node(i),
                3 => CallItem::Premise(i),
                4 => CallItem::Check(i),
                5 => CallItem::Result(i),
                _ => CallItem::Close(mark),
            });
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures match a {
        Atom::Param(i) => r.1 == i && r.0 == (if i < inputs { 1int } else { 0 }),
        Atom::Const(n) => r.1 == n && r.0 == 2,
        Atom::Temp(i) => r.1 == i && r.0 == (if i < prior { 3int } else { 0 }),
    },
))]
pub(crate) fn operand_source(a: Atom, inputs: usize, prior: usize) -> (u64,u64) {
    let (tag,n) = key(a);
    let (_, [source]) = generated_body::omega_source([tag,n,inputs as u64,prior as u64]);
    (source,n)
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

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == actual(atom,args@,temps@),
))]
pub fn call_source(atom: Atom, args: &[Atom], temps: &[Atom]) -> Option<Atom> {
    let (source,n) = operand_source(atom,args.len(),temps.len());
    read_source(source,n,atom,args,temps)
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
    let (lt, l) = key(x);
    let (rt, r) = key(y);
    let (_, [left, right, origin]) = generated_body::omega_obligation([
        lt, l, rt, r, args.len() as u64, temps.len() as u64, reason.is_some() as u64,
    ]);
    if origin == 0 { return None; }
    Some(((read_source(left,l,x,args,temps)?, read_source(right,r,y,args,temps)?),
        if origin == 1 { None } else { reason }))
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
    Register,
    Group,
    Select,
    Literal(u64),
    Qualified(&'a str, &'a [Token<'a>]),
    Byte,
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
        else if a == 13 && b == 1 { (6, 1) }
        else if a == 12 && b == 1 && head_mark(ts, 3) == 17 {
            (if lane { 8 } else if folding { 9 } else { 7 }, 1)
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
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == names_width(s.spec_bytes(), binding),
))]
fn bound_spelling(s: &str, binding: Option<(&[u8], u64)>) -> bool {
    match binding {
        Some((key, _)) => name_order(s.as_bytes(), key) == 0,
        None => false,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires ts.len() > 0, forall|j:int| 0 <= j < ts.len() ==> #[trigger] ts[j].operand <= 20,
    ensures (r.0 as int, r.1 as int) == prefix_at(ts@, binding, pair, lane, folding),
))]
fn opening(ts: &[Token<'_>], binding: Option<(&[u8], u64)>, pair: bool, lane: bool, folding: bool)
    -> (u64, usize)
{
    let a = ts[0].operand;
    let b = if ts.len() > 1 { ts[1].operand } else { 0 };
    let param = parameter(bound_spelling(ts[0].raw, binding), 1, false).0 == 2;
    let action = expression_action(0, operand_symbol(a, ts[0].kind, param, b));
    let path = ts.len() > 1 && declaration(2, ts[1].raw.as_bytes(), 0) == 3;
    let third = if ts.len() > 3 { ts[3].operand } else { 0 };
    let form = named(a, b, third, lane, folding);
    let [shift, dot] = generated_operand::omega_suffix([b]).1;
    let valid = projection(pair, dot != 0, ts.len() > 2 && ts[2].operand == 16);
    let (_, [kind, span]) = generated_terminal::omega_opening([
        action, path as u64, form, (shift != 0) as u64, (dot != 0) as u64, valid as u64,
    ]);
    (kind, span as usize)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires ts.len() <= 4096, colon_pair(ts@,1),
        forall|j:int| 0 <= j < ts.len() ==> #[trigger] ts[j].operand <= 20,
    ensures r.is_ok() ==> {
        let i = r.unwrap() as int;
        &&& 2 <= i && i + 1 < ts.len() && i % 2 == 0
        &&& path_prefix(ts@, binding, i)
        &&& well_named(ts[i], binding) && ts[i+1].operand == 1
    },
))]
fn call_head<'a>(ts: &'a [Token<'a>], binding: Option<(&[u8], u64)>)
    -> Result<usize, PrefixError<'a>>
{
    let mut i = 0usize;
    while i < ts.len() {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            ts.len() <= 4096, i % 2 == 0, i <= ts.len(),
            verus_proof_expr!(colon_pair(ts@,1) && path_prefix(ts@, binding, i as int)),
            verus_proof_expr!(forall|j:int| 0 <= j < ts.len() ==> #[trigger] ts[j].operand <= 20),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases(ts.len() - i);
        let name = ts[i].raw;
        let shadow = parameter(bound_spelling(name, binding), 0, false).0 == 1;
        let check = identifier(ts[i].kind, ts[i].operand, shadow);
        let next = if i+1 < ts.len() { ts[i+1].raw } else { "" };
        let more = i+1 < ts.len() && declaration(2, next.as_bytes(), 0) == 3;
        let open = i+1 < ts.len() && ts[i+1].operand == 1;
        match generated_terminal::omega_component([check, more as u64, open as u64]).1[0] {
            0 => return Err(PrefixError::Identifier(name)),
            2 => return Err(PrefixError::Shadow(name)),
            3 => return Ok(i),
            1 => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(colon_pair(ts@,i+1));
                    assert(path_prefix(ts@, binding, i+2));
                }
                i += 2;
            }
            _ => return Err(PrefixError::Open(next)),
        }
    }
    Err(PrefixError::Eof)
}

#[cfg(verus_keep_ghost)]
verus! {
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
            Primary::Group => tag == 3,
            Primary::Select => tag == 4,
            Primary::Qualified(name, path) => {
                &&& tag == 5 && n >= 4 && n % 2 == 0
                &&& name == ts[n-2].raw && ts[n-1].operand == 1
                &&& path@ == ts.take(n-3) && path_prefix(ts,binding,n-2)
                &&& well_named(ts[n-2],binding)
            },
            Primary::Byte => tag == 6,
            Primary::Fold => tag == 7,
            Primary::Register => tag == 12,
        }
    }
}

impl<'a> Cursor<'a> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).position + old(self).tokens.len() <= 4096,
            forall|i:int| 0 <= i < old(self).tokens.len() ==> #[trigger] old(self).tokens[i].operand <= 20,
        ensures match r {
            Err(_) => *final(self) == *old(self),
            Ok(v) => {
                let n = final(self).position - old(self).position;
                &&& primary_read(old(self).tokens@, binding, pair, lane, folding, n, v)
                &&& final(self).tokens@ == old(self).tokens@.skip(n)
            },
        },
    ))]
    pub fn read_primary(&mut self, binding: Option<(&[u8], u64)>, pair: bool, lane: bool, folding: bool)
        -> Result<Primary<'a>, PrefixError<'a>>
    {
        let ts = self.tokens;
        if ts.is_empty() { return Err(PrefixError::Operand); }
        let (kind, mut span) = opening(ts, binding, pair, lane, folding);
        let value = match kind {
            1 => Primary::Name(ts[0].raw),
            2 => {
                let Some(value) = number_argument(ts[0].raw.as_bytes(), binding, false, false).0
                    else { return Err(PrefixError::Literal); };
                if span == 1 { Primary::Literal(value) } else {
                    if ts.len() < 3 { return Err(PrefixError::Eof); }
                    let Some(amount) = number_argument(ts[2].raw.as_bytes(), binding, false, false).0
                        else { return Err(PrefixError::Literal); };
                    if !can_shift(value, amount) { return Err(PrefixError::Shift); }
                    Primary::Literal(value << amount)
                }
            }
            3 => Primary::Group,
            4 => Primary::Select,
            5 => {
                let i = call_head(ts, binding)?;
                span = i + 2;
                Primary::Qualified(ts[i].raw, &ts[..i-1])
            }
            6 => Primary::Byte,
            7 => Primary::Fold,
            8 => return Err(PrefixError::Range),
            9 => return Err(PrefixError::Fold),
            10 => return Err(PrefixError::Projection),
            12 => Primary::Register,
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

    spec fn requested<'a,'s>(prior: Expression<'s>, next: Expression<'s>, start: usize,
        head: Primary<'a>, mid: Cursor<'a>, end: Cursor<'a>, names: &Visible<'_>,
        lane: Option<(&[u8],u64)>, binding: Option<(&[u8],u64)>, pair: bool,
        calls: bool, mode: u64, value: Operand<'a,'_>) -> bool {
        match head {
            Primary::Name(name) => prior == next && refers(&mid,&end,name,names,lane,binding,pair,calls,mode,value),
            Primary::Literal(n) => prior == next && mid == end && value == Operand::Word(Atom::Const(n),0),
            Primary::Qualified(n,p) => prior == next && mid == end && value == Operand::Call(n,p),
            Primary::Fold => prior == next && mid == end && value == Operand::Fold,
            _ => {
                &&& value == Operand::Read
                &&& next.parents@ == prior.parents@.push(prior.frame)
                &&& next.saved == prior.saved
                &&& next.frame.fresh(match head {
                    Primary::Group => 2, Primary::Select => 3, Primary::Register => 7, _ => 8,
                },start)
                &&& if head is Byte {
                    head_mark(mid.tokens@,0) == 1 && end.position == mid.position + 1
                } else { end == mid }
            },
        }
    }
}

impl<'s> Expression<'s> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).valid(), marked_types(*old(c)), names.valid(),
        ensures r.is_err() ==> *final(self) == *old(self),
            r.is_ok() ==> {
                &&& final(self).valid() && suffix_of(*old(c),*final(c)) && marked_types(*final(c))
                &&& final(c).position > old(c).position
                &&& operand_read(*old(self),*final(self),*old(c),*final(c),names,lane,binding,pair,
                    folding,calls,mode,r.unwrap())
            },
    ))]
    fn operand<'a,'v>(&mut self, c: &mut Cursor<'a>, names: &Visible<'v>,
        lane: Option<(&[u8],u64)>, binding: Option<(&[u8],u64)>, pair: bool,
        folding: bool, calls: bool, mode: u64) -> Result<Operand<'a,'v>,OperandError<'a>>
    {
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
            _ => {
                if let Primary::Byte = h {
                    let open = operand_form(false)[0];
                    c.take(1,Slot::Operand(open)).unwrap();
                }
                self.enter(h,token);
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
        ensures r.is_ok() ==> {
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
        let (callee,schedule) = match env.exports.resolve_call(env.first,env.limit,name,path) {
            Ok(call) => call,
            Err(e) => return Err(ReadError::Call(e,name,token)),
        };
        match self.enter_call(c,callee,schedule,token) {
            Ok(call) => Ok(call),
            Err(mark) => Err(ReadError::Action(ExprError::Mark(mark,0))),
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).valid(), marked_types(*old(c)), old(scope).valid(),
        ensures final(scope).valid(), r.is_ok() ==> {
            &&& final(self).valid() && suffix_of(*old(c),*final(c)) && marked_types(*final(c))
            &&& final(c).position > old(c).position
            &&& match r {
                Ok(Some(v)) => v.lanes.len() > 0 && v.bits <= 4096,
                _ => true,
            }
        },
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn fetch<'a,H:Reader<'a,'s>>(&mut self, c: &mut Cursor<'a>, host: &mut H, scope: &mut Lexical<'a>)
        -> Result<Option<Value>,ReadError<'a,'s>>
    {
        use ReadError::Action;
        let token = c.position;
        let src = host.inputs();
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
        let item = match self.operand(c,&names,lane,src.binding,src.pair,folding,src.calls,src.mode) {
            Ok(item) => item,
            Err(e) => return Err(ReadError::Operand(e)),
        };
        #[cfg(verus_keep_ghost)]
        let mid: Ghost<Cursor<'a>> = verus_exec_expr!(Ghost(*c));
        let task = match item {
            Operand::Read => return Ok(None),
            Operand::Whole(v) => return Ok(Some(copy_value(v))),
            Operand::Word(a,bits) => {
                let mut lanes = Vec::new();
                lanes.push(a);
                return Ok(Some(Value { reg: false, bits, lanes }));
            }
            Operand::Dynamic(v,index) => EvalRequest::Lookup(token,copy_value(v),index),
            Operand::Fold => {
                let (index,count,state,ty,used) = match c.fold_header(&src) {
                    Ok(header) => header,
                    Err(e) => return Err(ReadError::Header(e)),
                };
                scope.open(index,state,ty.bits);
                host.used_width(used);
                #[cfg(verus_keep_ghost)]
                proof! { type_suffix(*old(c),mid@,*c); }
                self.enter_fold(count,ty,token);
                return Ok(None);
            }
            Operand::Call(name,path) => {
                let pending = self.read_call(c,host.scope(),name,path,token)?;
                #[cfg(verus_keep_ghost)]
                proof! { type_suffix(*old(c),mid@,*c); }
                let Some(call) = pending else { return Ok(None); };
                EvalRequest::Inline(token,call)
            }
        };
        match lower_request(task,host,scope.plan()[1] as u16) {
            Ok(v) => Ok(Some(v)),
            Err(e) => Err(Action(e)),
        }
    }
}

// The first update starts strictly beyond the previous body. Subsequent
// updates rewind to that exact token, increasing the bounded round number.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires marked_types(*old(c)),
    ensures r.is_ok() ==> suffix_of(*old(c),*final(c))
        && marked_types(*final(c)) && final(c).position > old(c).position,
))]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
pub(crate) fn evaluate_expression<'a,'s,H:Reader<'a,'s>>(c: &mut Cursor<'a>, host: &mut H)
    -> Result<Value,ReadError<'a,'s>>
{
    let base = host.inputs();
    let mut scope = lexical(base.width,base.names.values.len());
    let mut stack = expression();
    let mut body = *c;
    let mut started = 0u64;
    #[cfg(verus_keep_ghost)]
    proof! { assert(suffix_of(*old(c),*c)); }
    let mut child: Option<Value> = None;
    #[cfg(verus_keep_ghost)]
    let mut path: Ghost<Seq<Frame<'s>>> = verus_exec_expr!(Ghost(stack.parents@));
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            verus_proof_expr!(scope.valid() && stack.valid() && marked_types(*old(c)) && marked_types(*c)),
            verus_proof_expr!(suffix_of(*old(c),body) && suffix_of(*old(c),*c)),
            verus_proof_expr!(started > 0 ==> body.position > old(c).position),
            verus_proof_expr!(match &child {
                None => true,
                Some(v) => c.position > old(c).position && v.lanes.len() > 0 && v.bits <= 4096,
            }),
            verus_proof_expr!(stack.parents.len() <= path@.len()
                && stack.parents@ == path@.take(stack.parents.len() as int)),
            body.position <= c.position, started <= 64,
        ]);
        // Without reading or advancing the fold, a reduction either asks for an
        // operand, pops a frame, or finishes the pending operation in this frame.
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((body.tokens.len(),64u64-started,c.tokens.len(),
            child.is_some() as usize,stack.parents.len(),stack.frame.pending.is_some() as usize));
        #[cfg(verus_keep_ghost)]
        let before: Ghost<Cursor<'a>> = verus_exec_expr!(Ghost(*c));
        let plan = stack.frame.reduction(child.is_some());
        if plan.mode == 7 {
            child = stack.fetch(c,host,&mut scope)?;
            #[cfg(verus_keep_ghost)]
            {
                path = verus_exec_expr!(Ghost(stack.parents@));
                proof! {
                    type_suffix(*old(c),before@,*c);
                    assert(ext_equal(stack.parents@,path@.take(stack.parents.len() as int)));
                }
            }
            continue;
        }
        let step = match stack.reduce_child(c,child.take().unwrap(),plan) {
            Ok(step) => step,
            Err(e) => return Err(ReadError::Action(e)),
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            type_suffix(*old(c),before@,*c);
            assert(ext_equal(stack.parents@,path@.take(stack.parents.len() as int)));
        }
        let task = match step {
            ExprStep::Read | ExprStep::Argument(_,None) => continue,
            ExprStep::Return(v) => return Ok(v),
            ExprStep::Resume(v) => { child = Some(v); continue; }
            ExprStep::Apply(at,op,parts) => EvalRequest::Apply(at,op,parts),
            ExprStep::Select(at,eq,parts) => EvalRequest::Select(at,eq,parts),
            ExprStep::Byte(at,index,text) => EvalRequest::Byte(at,index,text),
            ExprStep::Argument(at,Some(call)) => EvalRequest::Inline(at,call),
            ExprStep::Fold(None,v) => {
                scope.close();
                child = Some(v);
                continue;
            }
            ExprStep::Fold(Some(round),v) => {
                let [mode,next] = scope.bind(round,v,started);
                if mode == 0 { return Err(ReadError::State); }
                if mode == 1 {
                    body = *c;
                } else {
                    *c = body;
                    #[cfg(verus_keep_ghost)]
                    proof! { type_suffix(*old(c),body,body); }
                }
                started = next;
                continue;
            }
        };
        child = match lower_request(task,host,scope.plan()[1] as u16) {
            Ok(v) => Some(v),
            Err(e) => return Err(ReadError::Action(e)),
        };
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Infix {
    Reject,
    Extend(Op),
    Return(u64),
}

#[cfg(verus_keep_ghost)]
verus! {
    // After a completed value, only the six punctuation marks can be consumed.
    pub(crate) closed spec fn infix_at(state: u64, t: Seq<Token<'_>>) -> Infix {
        let m = if t.len() == 0 { 0u64 } else { t[0].operand };
        if m == 3 { Infix::Extend(Op::Add) }
        else if m == 4 { Infix::Extend(Op::Sub) }
        else if state == 1 { Infix::Return(11) }
        else if (state == 2 || state == 6) && m == 5 { Infix::Return(7) }
        else if state == 3 && m == 6 { Infix::Return(8) }
        else if state == 3 && m == 7 { Infix::Return(9) }
        else if (state == 4 || state == 5) && m == 8 { Infix::Return(10) }
        else { Infix::Reject }
    }
}

impl Cursor<'_> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires 1 <= state <= 6, old(self).position + old(self).tokens.len() <= 4096,
            old(self).tokens.len() > 0 ==> old(self).tokens[0].operand <= 20,
        ensures
            r == infix_at(state, old(self).tokens@),
            if r == Infix::Reject || r == Infix::Return(11) {
                *final(self) == *old(self)
            } else {
                &&& old(self).tokens.len() > 0
                &&& final(self).position == old(self).position + 1
                &&& final(self).tokens@ == old(self).tokens@.skip(1)
            },
    ))]
    pub(crate) fn infix(&mut self, state: u64) -> Infix {
        let ts = self.tokens;
        let mark = if ts.is_empty() { 0 } else { ts[0].operand };
        let action = expression_action(state, operand_symbol(mark, 0, false, 0));
        let (_, [route, count]) = generated_operand::omega_continuation([action]);
        if count != 0 {
            self.tokens = &ts[count as usize..];
            self.position += count as usize;
        }
        match route {
            0 => Infix::Reject,
            1 => Infix::Extend(Op::Add),
            2 => Infix::Extend(Op::Sub),
            _ => Infix::Return(action),
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn parsed_form(word: Seq<u8>, bind: bool, open: u8, sep: u8, close: u8) -> TypeForm {
        if word.len() == 3 && word[0] == b'U' && word[1] == b'6' && word[2] == b'4' {
            if bind { TypeForm::Invalid } else { TypeForm::U64 }
        } else if word.len() == 3 && word[0] == b'N' && word[1] == b'a' && word[2] == b't' {
            if !bind && open == 91 && sep == 93 { TypeForm::Natural } else { TypeForm::Invalid }
        } else if word.len() == 3 && word[0] == b'R' && word[1] == b'e' && word[2] == b'g' {
            if bind || open != 91 { TypeForm::Invalid }
            else if sep == 93 { TypeForm::Register }
            else if sep == 44 && close == 93 { TypeForm::SizedRegister }
            else { TypeForm::Invalid }
        } else { TypeForm::Alias }
    }
}

/// The same byte spelling selects the type constructor or forbids its redeclaration.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == parsed_form(word@, bind, open, sep, close),
))]
pub fn type_form(word: &[u8], bind: bool, open: u8, sep: u8, close: u8) -> TypeForm {
    let (a, b, c) = if word.len() == 3 { (word[0], word[1], word[2]) } else { (0, 0, 0) };
    let (_, [head]) = generated_expr::omega_type_word([
        word.len() as u64, a as u64, b as u64, c as u64,
    ]);
    let (_, [form]) = generated_expr::omega_type_form([
        head, if bind {1} else {0}, open as u64, sep as u64, close as u64,
    ]);
    match form {
        1 => TypeForm::Alias,
        2 => TypeForm::U64,
        3 => TypeForm::Natural,
        4 => TypeForm::Register,
        5 => TypeForm::SizedRegister,
        _ => TypeForm::Invalid,
    }
}

/// Token count after a parameter. Zero rejects the signature.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == (if sep == b',' { 1int }
        else if sep != b')' || !arrow { 0int }
        else if !open { 2int }
        else if flag && comma { 5int } else { 0int }),
))]
pub fn signature(sep: u8, arrow: bool, open: bool, flag: bool, comma: bool) -> usize {
    let (_, [tokens]) = generated_expr::omega_signature([
        sep as u64, arrow as u64, open as u64, flag as u64, comma as u64,
    ]);
    tokens as usize
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == (if pair { dot && one } else { !dot }),
))]
pub fn projection(pair: bool, dot: bool, one: bool) -> bool {
    let (_, [ok]) = generated_expr::omega_projection([pair as u64, dot as u64, one as u64]);
    ok == 1
}

/// Return zero for an invalid declaration, before narrowing either dimension.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        (r != 0) == (1 <= bits && (if reg { 1 <= slots <= 64 && bits <= 64 } else { bits <= 4096 })),
        r != 0 ==> r == bits,
))]
pub fn declared_width(reg: bool, slots: u64, bits: u64) -> u16 {
    let (_, [width]) = generated_expr::omega_extent([if reg {1} else {0}, slots, bits]);
    width as u16
}

/// Register flag, token span, then length and width offsets (zero for defaults).
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires !matches!(form, TypeForm::Alias | TypeForm::Invalid),
    ensures match form {
        TypeForm::U64 => ext_equal(r, [0u64,1,0,0]),
        TypeForm::Natural => ext_equal(r, [0u64,4,0,2]),
        TypeForm::Register => ext_equal(r, [1u64,4,2,0]),
        TypeForm::SizedRegister => ext_equal(r, [1u64,6,2,4]),
        _ => false,
    },
))]
pub fn builtin(form: TypeForm) -> [u64; 4] {
    let tag = match form {
        TypeForm::U64 => 2,
        TypeForm::Natural => 3,
        TypeForm::Register => 4,
        TypeForm::SizedRegister => 5,
        _ => unreachable!(),
    };
    generated_operand::omega_builtin([tag]).1
}

/// Validate the original numbers before narrowing a count or a width.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires !reg ==> length == 1,
    ensures r.is_some() == (1 <= bits && (if reg { 1 <= length <= 64 && bits <= 64 } else { bits <= 4096 })),
        r.is_some() ==> 1 <= r.unwrap().0 <= 64 && r.unwrap().1 == bits,
        r.is_some() && reg ==> r.unwrap().0 == length,
        r.is_some() && !reg ==> 64 * (r.unwrap().0 - 1) < bits <= 64 * r.unwrap().0,
))]
pub fn storage(reg: bool, length: u64, bits: u64) -> Option<(usize, u16)> {
    let width = declared_width(reg, length, bits);
    if width == 0 { return None; }
    let (_, [words]) = generated_operand::omega_storage([reg as u64, length, bits / 64, bits % 64]);
    Some((words as usize, width))
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r.0 == (if !fresh { 4int } else if sep == b',' { 1int }
            else if sep != b')' || !arrow { 0int } else if !open { 2int }
            else if flag && comma { 3int } else { 0int }),
        1 <= r.0 <= 3 ==> r.1 == (if r.0 == 3 { 5int } else { r.0 as int }),
))]
pub fn header(fresh: bool, sep: u8, arrow: bool, open: bool, flag: bool, comma: bool) -> (u64, usize) {
    let span = signature(sep, arrow, open, flag, comma);
    let (_, [action]) = generated_operand::omega_header([span as u64, fresh as u64]);
    (action, span)
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn parameter_action(ts: Seq<Token<'_>>, fresh: bool) -> u64 {
        if !fresh { 4 }
        else if ts.len() > 0 && ts[0].look.sep == b',' { 1 }
        else if ts.len() < 2 || ts[0].look.sep != b')' || !ts[1].look.arrow { 0 }
        else if ts.len() < 3 || !ts[2].look.open { 2 }
        else if ts.len() >= 5 && ts[3].look.flag && ts[4].look.comma { 3 }
        else { 0 }
    }

    pub open spec fn witness_entry(ts: Seq<Token<'_>>, pair: bool) -> Result<bool, (u64, usize)> {
        let at = pair as int;
        if pair && (ts.len() == 0 || ts[0].operand != 5) { Err((5, 0)) }
        else if ts.len() <= at || !ts[at].look.witness { Ok(false) }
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
        let (action, span) = header(fresh, if ts.is_empty() { 0 } else { ts[0].look.sep },
            ts.len() >= 2 && ts[1].look.arrow, ts.len() >= 3 && ts[2].look.open,
            ts.len() >= 4 && ts[3].look.flag, ts.len() >= 5 && ts[4].look.comma);
        if 1 <= action && action <= 3 { self.take(span, Slot::Span).unwrap(); }
        action
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).position + old(self).tokens.len() <= 4096, at <= 1, open == at + 1,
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
    pub fn after_result(&mut self, at: usize, open: usize) -> Result<bool, (u64, usize)> {
        let ts = self.tokens;
        let closed = !ts.is_empty() && ts[0].operand == 5;
        let given = at < ts.len() && ts[at].look.witness;
        let opened = open < ts.len() && ts[open].operand == 1;
        let (_, [mark, offset, span]) = generated_operand::omega_result_header([
            at as u64, closed as u64, given as u64, opened as u64,
        ]);
        if mark != 0 { return Err((mark, offset as usize)); }
        if span != 0 { self.take(span as usize, Slot::Span).unwrap(); }
        Ok(given)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires done <= count <= 4096, mode <= 2,
    ensures
        r.0 == (if mode == 0 { 0int } else if done == count { 5 } else if done == 0 { 0 } else { 8 }),
        (r.1 == 0) == (done == count),
        r.2 == (mode == 2 && done < count),
        done < count ==> r.1 == done + 1 && r.1 <= count && count - r.1 < count - done,
))]
pub fn formal(count: usize, done: usize, mode: u64) -> (u64, usize, bool) {
    let (_, [sep, next, named, _, _]) = generated_operand::omega_step([count as u64, done as u64, 0, mode, 0]);
    (sep, next as usize, named == 1)
}

#[derive(Debug, PartialEq, Eq)]
pub enum InputError { Mark(u64), Name, Literal, Eof, Shape }

impl<'a> Cursor<'a> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).position + old(self).tokens.len() <= 4096, done <= count <= 4096,
        ensures
            final(self).position + final(self).tokens.len() == old(self).position + old(self).tokens.len(),
            r.is_ok() ==> {
                &&& input_head(*old(self),*final(self),count as int,done as int,given,name)
                &&& r.unwrap() == (if done == count { 0int } else { done + 1 })
            },
    ))]
    pub fn input_header(&mut self, count: usize, done: usize, given: bool, name: &str)
        -> Result<usize, InputError>
    {
        let (sep, next, named) = formal(count, done, if given { 2 } else { 0 });
        if self.take(1, Slot::Operand(sep)).is_err() { return Err(InputError::Mark(sep)); }
        if named {
            if self.take(1, Slot::Name(name)).is_err() { return Err(InputError::Name); }
            let assign = layout(0)[2];
            if self.take(1, Slot::Operand(assign)).is_err() { return Err(InputError::Mark(assign)); }
        }
        Ok(next)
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
        ensures r.is_ok() ==> {
            let ts = old(self).tokens@;
            let list = given && (ty.reg || ty.slots > 1);
            let used = word_span(ty,given,ty.slots as int) + list as int;
            &&& r.unwrap() == first + ty.slots
            &&& used <= ts.len()
            &&& list ==> ts[used-1].operand == 10
            &&& final(self).position == old(self).position + used
            &&& final(self).tokens@ == ts.skip(used)
            &&& final(words)@.take(old(words)@.len() as int) == old(words)@
            &&& final(limits)@.take(old(limits)@.len() as int) == old(limits)@
            &&& bound_words(ty, first as int, given, binding, ts, final(lanes)@,
                final(words)@, final(limits)@, old(limits)@.len() as int, ty.slots as int)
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
                    lanes.push(Atom::Param(index));
                    if read {
                        let Ok(word) = self.take(1, Slot::Span) else { return Err(InputError::Eof); };
                        let Some(v) = number_argument(word[0].raw.as_bytes(), binding, false, false).0
                            else { return Err(InputError::Literal); };
                        words.push(v);
                    }
                    if let Some(width) = narrow { limits.push((index,width)); }
                    pos = next;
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
            let name = if k < names.len() { names[k] } else { "" };
            let next = match self.input_header(params.len(),k,given,name) {
                Err(e) => return Err((k,e)),
                Ok(0) => {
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
            first = match self.bind_words(params[k],first,given,binding,
                &mut values[k].lanes,words,limits) {
                Err(e) => return Err((k,e)),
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
    let (_, [raw, index, next, action, bits]) = generated_decl::omega_position([
        first as u64, ty.slots as u64, pos as u64, given as u64, written as u64,
        ty.reg as u64, ty.bits as u64, (ty.bits % 64) as u64,
    ]);
    let mark = layout(raw as u8)[5];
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
    requires 1 <= bits <= 4096, pos < words <= 64,
        reg ==> bits <= 64,
        !reg ==> 64 * (words - 1) < bits <= 64 * words,
    ensures 1 <= r <= 64,
        reg ==> r == bits,
        !reg && pos + 1 < words ==> r == 64,
        !reg && pos + 1 == words ==> 64 * pos + r == bits,
))]
pub fn live_width(reg: bool, bits: u16, words: usize, pos: usize) -> u16 {
    let (_, [width]) = generated_decl::omega_live([
        reg as u64, bits as u64, (bits % 64) as u64, words as u64, pos as u64,
    ]);
    width as u16
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires bits <= 4096,
    ensures r == (bits < 64 && !known),
))]
pub fn needs_bound(bits: u16, known: bool) -> bool {
    generated_decl::omega_bound([bits as u64, known as u64]).1[0] == 1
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

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires bits <= 4096,
    ensures r == word_cap(bits),
))]
pub fn limit(bits: u16) -> u64 {
    let (_, [_, shift]) = generated_decl::omega_bound([bits as u64, 0]);
    if shift == 64 { 0 } else { u64::MAX >> shift }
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
    let args = match request {
        WordLimit::Bits(bits) => [0, bits as u64, 0],
        WordLimit::Index(n) => [1, 0, n],
        WordLimit::Exact(Op::Add) => [2, 0, 0],
        WordLimit::Exact(Op::Sub) => [3, 0, 0],
    };
    let (_, [reason, bound, shift]) = generated_decl::omega_obligation(args);
    if reason == 0 { return None; }
    let rhs = if shift < 64 { u64::MAX >> shift } else { bound };
    Some(((a, Atom::Const(rhs)), reason))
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

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == prefix@.contains(pair),
))]
pub(crate) fn has_bound(prefix: &[(Atom, Atom)], pair: (Atom, Atom)) -> bool {
    let mut i = 0;
    while i < prefix.len() {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            i <= prefix.len(),
            verus_proof_expr!(forall|j: int| 0 <= j < i ==> prefix@[j] != pair),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases(prefix.len() - i);
        if same_bound(prefix[i], pair) { return true; }
        i += 1;
    }
    false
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
    while i < widths.len() {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            i <= widths.len(), explicit <= rows.len(),
            verus_proof_expr!(explicit == old(rows)@.len()),
            verus_proof_expr!(rows@.take(explicit as int) == old(rows)@),
            verus_proof_expr!(rows@ == with_limits(old(rows)@, widths@, i as int)),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases(widths.len() - i);
        let (index, width) = widths[i];
        let pair = (Atom::Param(index), Atom::Const(limit(width as u16)));
        let known = has_bound(&rows[..explicit], pair);
        if needs_bound(width as u16, known) {
            rows.push(pair);
        }
        i += 1;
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

#[cfg_attr(not(verus_keep_ghost), derive(Default))]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Type {
    pub reg: bool,
    pub slots: usize,
    pub bits: u16,
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires target <= 4096,
    ensures r == (if source != 0 { 0int } else if target > 64 { 64 } else { target as int }),
))]
pub fn literal_width(source: u16, target: u16) -> u8 {
    generated_operand::omega_literal_width([source as u64, target as u64]).1[0] as u8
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
    let (_, [slots]) = generated_operand::omega_storage([
        left.reg as u64, left.slots as u64, (bits / 64) as u64, (bits % 64) as u64,
    ]);
    Type { reg: left.reg, slots: slots as usize, bits }
}

/// 1 keeps the storage, 2 reads an unsized scalar through limb_source.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires target.slots <= 64,
        target.bits == 0 || source.bits == 0 || source.bits == target.bits,
    ensures r <= 2,
        (r == 1) == (target.bits != 0 && source.reg == target.reg
            && source.slots == target.slots && target.slots > 0 && (!source.reg || target.bits <= 64)
            && (source.bits == target.bits || (source.reg && source.bits == 0))),
        (r == 2) == (target.bits != 0 && !source.reg && !target.reg && source.bits == 0 && source.slots == 1),
))]
fn binding(source: Type, target: Type) -> u64 {
    let exact = same_shape(source.reg, source.slots, target.reg, target.slots, target.bits > 64);
    let (_, [plan]) = generated_expr::omega_binding([
        source.bits as u64, target.bits as u64, exact as u64,
        source.reg as u64, target.reg as u64, source.slots as u64,
    ]);
    plan
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires target.slots <= 64, target.bits <= 4096,
        target.bits == 0 || left.bits == 0 || left.bits == target.bits,
        target.bits == 0 || right.bits == 0 || right.bits == target.bits,
    ensures r.0 <= 5, r.1 == target.slots,
        (r.0 == 0) == (target.bits == 0),
        (r.0 == 1) == (target.bits != 0 && !fits),
        r.0 == 2 ==> 1 <= target.bits <= 64 && fits,
        r.0 == 3 ==> target.bits > 64 && fits,
        r.0 == 4 ==> 1 <= target.bits <= 64 && fits,
        r.0 == 5 ==> target.bits > 64 && fits && !target.reg,
        (r.0 >= 4) == (fits && target.bits > 0 && target.slots > 0
            && left.reg == target.reg && right.reg == target.reg
            && (!target.reg || target.bits <= 64)
            && left.slots == (if left.bits == 0 && !left.reg { 1usize } else { target.slots })
            && right.slots == (if right.bits == 0 && !right.reg { 1usize } else { target.slots })),
        r.0 >= 4 ==> r.2 == (if left.bits == 0 && !left.reg { 2int } else { 1int }),
        r.0 >= 4 ==> r.3 == (if right.bits == 0 && !right.reg { 2int } else { 1int }),
))]
pub fn resolve(left: Type, right: Type, target: Type, fits: bool) -> (u64, usize, u64, u64) {
    let a = binding(left, target);
    let b = binding(right, target);
    let (_, [path, slots]) = generated_operand::omega_resolve([
        target.bits as u64, fits as u64, a, b, target.slots as u64,
    ]);
    (path, slots as usize, a, b)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == (match a { Atom::Const(n) => n <= cap, _ => false }),
))]
pub fn literal_fits(a: Atom, cap: u64) -> bool {
    let (origin, value) = key(a);
    let (_, [ok]) = generated_expr::omega_literal_fits([origin, value, cap]);
    ok == 1
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires bits <= 4096,
    ensures r == (source != 0 || bits == 0 ||
        forall|j: int| 0 <= j < lanes@.len() ==> match #[trigger] lanes@[j] {
            Atom::Const(n) => n <= word_cap(if bits > 64 { 64u16 } else { bits }),
            _ => false,
        }),
))]
pub fn literals_fit(source: u16, bits: u16, lanes: &[Atom]) -> bool {
    let width = literal_width(source, bits);
    if width == 0 { return true; }
    let cap = limit(width as u16);
    let mut i = 0;
    while i < lanes.len() {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            i <= lanes.len(), source == 0, bits != 0,
            verus_proof_expr!(cap == word_cap(if bits > 64 { 64u16 } else { bits })),
            verus_proof_expr!(forall|j: int| 0 <= j < i ==> match #[trigger] lanes@[j] {
                Atom::Const(n) => n <= cap, _ => false,
            }),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases(lanes.len() - i);
        if !literal_fits(lanes[i], cap) { return false; }
        i += 1;
    }
    true
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn scalar_literal(v: Value) -> bool {
        !v.reg && v.bits == 0
    }

    pub open spec fn constants_fit(v: Value, bits: u16) -> bool {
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
}

// Plan 1 reads exact storage. Plan 2 reads the low literal and supplies
// zero above it. Shape and width have already been checked by resolve.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires 1 <= plan <= 2, pos < 64, lanes.len() > 0,
        plan == 1 ==> pos < lanes.len(),
    ensures r == (if plan == 2 && pos > 0 { Atom::Const(0) } else { lanes@[pos as int] }),
))]
fn limb_source(plan: u64, lanes: &[Atom], pos: usize) -> Atom {
    match generated_expr::omega_limb_source([plan, pos as u64]).1[0] {
        1 => lanes[pos],
        _ => Atom::Const(0),
    }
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
                && constants_fit(self, ty.bits) && has_storage(self, ty)),
            r.is_some() ==> {
                let v = r.unwrap();
                &&& v.reg == ty.reg && v.bits == ty.bits && v.lanes.len() == ty.slots
                &&& forall|i: int| 0 <= i < ty.slots ==> v.lanes@[i] == word_at(self, i)
            },
    ))]
    pub fn typed(self, ty: Type) -> Option<Self> {
        let count = ty.slots;
        let fits = literals_fit(self.bits, ty.bits, &self.lanes);
        let plan = generated_expr::omega_materialize([
            self.bits as u64, self.reg as u64, self.lanes.len() as u64, ty.bits as u64,
            ty.reg as u64, count as u64, fits as u64,
        ]).1[0];
        if plan == 0 { return None; }
        let mut lanes = self.lanes;
        if plan == 2 {
            #[cfg(verus_keep_ghost)]
            let low = lanes[0];
            while lanes.len() < count {
                #[cfg(verus_keep_ghost)]
                verus_builtin::invariant([
                    plan == 2, count <= 64, 1 <= lanes.len(), lanes.len() <= count,
                    verus_proof_expr!(lanes@[0] == low),
                    verus_proof_expr!(forall|j: int| 1 <= j < lanes.len() ==> lanes@[j] == Atom::Const(0)),
                ]);
                #[cfg(verus_keep_ghost)]
                verus_builtin::decreases(count - lanes.len());
                let zero = limb_source(plan, &lanes, lanes.len());
                lanes.push(zero);
            }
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
        let fits = constants_fit(*left, bits) && constants_fit(*right, bits);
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
    requires left.lanes.len() <= 64, left.bits <= 4096, right.bits <= 4096,
        1 <= default <= 4096,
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
    let target = expression_type(left.ty(), right.ty(), default);
    let fits = literals_fit(left.bits, target.bits, &left.lanes)
        && literals_fit(right.bits, target.bits, &right.lanes);
    let (path, count, a, b) = resolve(left.ty(), right.ty(), target, fits);
    if path < 4 { return Err(path); }
    Ok(Pair { left, right, plans: (a, b), bits: target.bits, count })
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
    generated_wiring::omega_available([key(atom).0, 0]).1[0] == 1
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == (nodes == 0),
))]
pub fn fallback_path(nodes: usize) -> bool {
    generated_wiring::omega_available([0, nodes as u64]).1[1] == 1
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
        (v.bits == 0 || v.bits == ty.bits) && constants_fit(v,ty.bits) && has_storage(v,ty)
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
    let mut i = 0;
    while i < words.len() {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            i <= words.len(),
            verus_proof_expr!(forall|j:int| 0 <= j < i ==> available_word(#[trigger] words@[j])),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases(words.len() - i);
        if !fallback_source(words[i]) { return false; }
        i += 1;
    }
    true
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
        let ready = !fail || available_words(&self.lanes);
        let shaped = self.typed(ty);
        let code = generated_body::omega_returned([
            fail as u64, nodes as u64, shaped.is_some() as u64, ready as u64,
        ]).1[0];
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

// The cursor owns the first error. A failed action can only request stop.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires done <= 6,
    ensures r == (if failed { 0 } else if done == 2 && widths > 0 { 3 }
        else if done == 2 || done == 3 { if nodes > 0 { 4 } else { 5 } }
        else { done + 1 }),
        !failed ==> done < r <= 7,
))]
pub(crate) fn function_request(done: u64, widths: usize, nodes: usize, failed: bool) -> u64 {
    generated_decl::omega_entrance([done, widths as u64, nodes as u64, failed as u64]).1[0]
}

struct FunctionRead<'a,H> {
    name: &'a str,
    open: u64,
    sig: Signature<'a>,
    same: bool,
    count: usize,
    witness: Vec<u64>,
    implicit: Vec<(usize,u8)>,
    host: H,
    pre: Conditions,
    prefix: usize,
    post: Cursor<'a>,
    body: Option<Definition>,
}

#[cfg(verus_keep_ghost)]
verus! {
    impl<'a,H: BodyHost<'a>> FunctionRead<'a,H> {
        pub closed spec fn ready(&self, h: Opening<'a>, start: Cursor<'a>, at: Cursor<'a>, done: u64) -> bool {
            let i = h.input;
            let src = start.tokens@;
            let offset = self.post.position - start.position;
            let end = offset + self.post.tokens.len();
            &&& self.open == 12 && self.name == h.name && self.sig == i.sig && self.count == i.count
            &&& self.witness == i.witness && self.implicit == i.implicit && self.same == h.same
            &&& input_type(self.sig.output) && self.sig.names.len() > 0
            &&& well_marked(start) && suffix_of(start,at)
            &&& done == 1 ==> at == start
            &&& 1 <= done <= 5 ==> {
                &&& self.host.formals().valid() && self.host.steps().len() == 0 && self.host.reads().len() == 0
                &&& done == 2 ==> self.pre@ == self.host.explicit_rows()
                &&& done >= 3 ==> self.pre@ == with_limits(self.host.explicit_rows(),self.implicit@,self.implicit.len() as int)
                &&& 2 <= done < 5 ==> at.position == self.host.clause_end()
                &&& done < 4 ==> self.prefix == 0
                &&& done >= 4 ==> self.prefix == self.host.initial_nodes().len()
                    && forall|k:int| 0 <= k < self.prefix ==> predicate_node(#[trigger] self.host.initial_nodes()[k])
                &&& done == 5 ==> {
                    &&& self.post.position == self.host.clause_end() && well_marked(self.post)
                    &&& 0 <= offset <= end < src.len()
                    &&& ext_equal(self.post.tokens@,src.subrange(offset,end))
                    &&& src[end].body == 12 && at.position == start.position + end + 1
                    &&& forall|k:int| 0 <= k < self.post.tokens.len() ==> #[trigger] self.post.tokens[k].body != 12
                }
            }
            &&& done == 6 ==> {
                let d = self.body.unwrap();
                &&& self.body.is_some() && at.position > start.position
                &&& d.keep == d.countdown.is_none()
                &&& d.countdown.is_some() ==> !self.sig.pair && !self.sig.output.reg && self.same && self.count == 1
                &&& !self.sig.pair ==> d.guard.len() == 0 && d.out.fallback.len() == 0
                &&& self.host.reads().len() == (if self.sig.pair { 3int } else if d.keep { 1int } else { 0int })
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
    // The input words must be those read at the signature's own token offsets.
    impl<'a> Opening<'a> {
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

        pub(crate) closed spec fn supplies(self, f: Compiled) -> bool {
            let i = self.input;
            &&& f.name@ == self.name@
            &&& f.inputs == i.count && f.witness == i.witness
            &&& f.params == i.sig.params && f.output == i.sig.output
            &&& !i.sig.pair ==> f.guard.len() == 0 && f.fallback.len() == 0
            &&& f.countdown.is_some() ==> !i.sig.pair && !f.output.reg &&
                f.inputs == 1 && f.checks.len() == 0
        }
    }
}

impl<'a> Cursor<'a> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires well_marked(*old(self)), marked_types(*old(self)), types.checked_types(), words.valid(),
        ensures r.is_ok() ==> {
            let (f,_,n) = r.unwrap();
            &&& n == f.nodes.len()
            &&& suffix_of(*old(self),*final(self)) && well_marked(*final(self))
            &&& final(self).position > old(self).position
            &&& exists|h: Opening<'a>, at: Cursor<'a>| {
                &&& #[trigger] h.header_for(*old(self),at,binding,types)
                &&& suffix_of(at,*final(self)) && final(self).position > at.position
                &&& h.supplies(f)
            }
        },
    ))]
    pub(crate) fn read_function<H: BodyHost<'a>>(&mut self, types: &Symbols<Type>,
        binding: Option<(&'a [u8],u64)>, words: &Vocabulary, store: H::Storage)
        -> Result<(Compiled,bool,usize),DefinitionError<'a>>
    {
        use ContractError::*;
        let mut pending = Some(store);
        let mut read: Option<FunctionRead<'a,H>> = None;
        let mut done = 0;
        let mut fault = None;
        #[cfg(verus_keep_ghost)]
        let mut head: Ghost<Option<(Opening<'a>,Cursor<'a>)>> = verus_exec_expr!(Ghost(None));
        loop {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                done <= 6,
                verus_proof_expr!(well_marked(*old(self)) && marked_types(*old(self)) && types.checked_types() && words.valid()),
                verus_proof_expr!(fault.is_none() && done == 0 ==> read.is_none() && pending.is_some() && *self == *old(self)),
                verus_proof_expr!(fault.is_none() && done > 0 ==>
                    head@.is_some() && read.is_some() && well_marked(*self)
                    && head@.unwrap().0.header_for(*old(self),head@.unwrap().1,binding,types)
                    && match &read {
                        Some(f) => f.ready(head@.unwrap().0,head@.unwrap().1,*self,done),
                        None => false,
                    }),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases(if fault.is_some() { 0 } else { 7 - done });
            let (widths,nodes) = match &read {
                Some(f) if fault.is_none() => (f.implicit.len(), f.host.predicate_nodes().len()),
                _ => (0,0),
            };
            let action = function_request(done,widths,nodes,fault.is_some());
            match action {
                0 => return Err(fault.unwrap()),
                1 => match self.opening(types,binding,false) {
                    Err(e) => fault = Some(DefinitionError::Header(e)),
                    Ok(h) => {
                        #[cfg(verus_keep_ghost)]
                        proof! {
                            suffix_step(*old(self),*self,*self);
                            assert(h.header_for(*old(self),*self,binding,types));
                        }
                        #[cfg(verus_keep_ghost)]
                        { head = verus_exec_expr!(Ghost(Some((h,*self)))); }
                        let Inputs { sig, symbols, count, witness, implicit } = h.input;
                        let host = H::begin(pending.take().unwrap(),*self,symbols,binding,
                            sig.output.bits,sig.pair,sig.used);
                        read = Some(FunctionRead { name:h.name, open:h.open, sig, same:h.same, count, witness,
                            implicit, host, pre:Vec::new(), prefix:0, post:*self, body:None });
                    },
                },
                7 => {
                    let f = read.unwrap();
                    let (nodes,checks,used) = f.host.finish();
                    let n = nodes.len();
                    let output = f.body.unwrap().assemble(f.name.to_string(), f.sig, f.count, f.witness,
                        f.pre, nodes, checks.ordered(), Vec::new());
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        let (h,start) = head@.unwrap();
                        suffix_step(*old(self),start,*self);
                        assert(h.supplies(output));
                        assert(exists|s: Opening<'a>, a: Cursor<'a>| {
                            &&& #[trigger] s.header_for(*old(self),a,binding,types)
                            &&& suffix_of(a,*self) && self.position > a.position
                            &&& s.supplies(output)
                        }) by {
                            assert(h.header_for(*old(self),start,binding,types));
                        }
                    }
                    return Ok((output,used,n));
                },
                _ => {
                    #[cfg(verus_keep_ghost)]
                    let before = *self;
                    let f = read.as_mut().unwrap();
                    let error = match action {
                        2 => match f.host.predicate(self,false) {
                            Ok(rows) => { f.pre = rows; None },
                            Err(e) => Some(Host(e)),
                        },
                        3 => { append_limits(&mut f.pre,&f.implicit); None },
                        4 => match predicate_end(f.host.predicate_nodes(),0,false) {
                            Ok(n) => { f.prefix = n; None },
                            Err(_) => Some(Return(ReturnError::Predicate)),
                        },
                        5 => match self.defer(f.open) {
                            Some(post) => {
                                #[cfg(verus_keep_ghost)]
                                proof! {
                                    assert forall|i:int| 0 <= i < post.tokens.len() implies
                                        #[trigger] post.tokens[i].body <= 33 && post.tokens[i].raw.spec_bytes().len() > 0 by {
                                        assert(post.tokens[i] == before.tokens[i]);
                                    }
                                    let start = head@.unwrap().1;
                                    let pos = post.position - start.position;
                                    assert(ext_equal(post.tokens@,start.tokens@.subrange(pos,pos + post.tokens.len())));
                                    assert(before.tokens[post.tokens.len() as int] == start.tokens[pos + post.tokens.len()]);
                                }
                                f.post = post;
                                None
                            },
                            None => Some(Return(ReturnError::Missing)),
                        },
                        _ => {
                            let key = words.word(0,layout(0)[3] as usize);
                            match definition(self,&mut f.post,f.sig.output,f.sig.pair,f.count,
                                f.same,f.prefix,f.sig.names[0],binding,key,&mut f.host) {
                                Ok(d) => { f.body = Some(d); None },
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
                                assert(with_limits(f.host.explicit_rows(),f.implicit@,0) == f.host.explicit_rows());
                            }
                        }
                    }
                },
            }
            done = action;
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
    requires well_marked(*old(body)), well_marked(*old(post)), input_type(ret),
        old(host).formals().valid(), old(host).steps().len() == 0, old(host).reads().len() == 0,
        prefix == old(host).initial_nodes().len(),
        forall|i:int| 0 <= i < prefix ==> predicate_node(#[trigger] old(host).initial_nodes()[i]),
    ensures r.is_ok() ==> {
        let d = r.unwrap();
        let h = final(host).steps();
        let rows = final(host).reads();
        let src = old(body).tokens@;
        let saved = old(post).tokens@;
        let names = old(host).formals();
        let o = d.out;
        &&& suffix_of(*old(body),*final(body))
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
            &&& final(post).tokens.len() == 0
            &&& rows.len() == h.len() && h.len() == if pair { 3int } else { 1 }
            &&& h[j].0 == Phase::Block(true,j as u64,false) && h[j].2.is_some()
            &&& output_words(h[j].2.unwrap(),ret,v) && o.result == v.lanes
            &&& rows[0].0 == equality_clause(!pair) && publishes(rows[0].1,names,key@,v)
            &&& rows[0].2 == o.post && o.post.len() > 0 && rows[0].3@ == d.guard@
            &&& if pair {
                let f = rows[1].1.values@.last();
                &&& h[0].0 == Phase::Guard && h[0].1 == Some(d.guard)
                &&& h[0].3 == d.prefix && d.prefix >= prefix
                &&& h[2].0 == Phase::Block(false,2,true) && h[2].3 == 0 && h[2].2.is_some()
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
fn definition<'a,H: BodyHost<'a>>(body: &mut Cursor<'a>, post: &mut Cursor<'a>,
    ret: Type, pair: bool, inputs: usize, same: bool, prefix: usize,
    name: &str, binding: Option<(&[u8],u64)>, key: &[u8], host: &mut H)
    -> Result<Definition,ContractError<'a>>
{
    let look = if body.tokens.is_empty() { 0 } else { body.tokens[0].body };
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
    match plan.prepare(body,post,ret,prefix,host)? {
        Prepared::Countdown => {
            #[cfg(verus_keep_ghost)]
            proof! { assert(look == 14 && !pair && !ret.reg && same && inputs == 1); }
            let c = match body.read_countdown(post.tokens,name,binding) {
                Ok(c) => c,
                Err(e) => return Err(ContractError::Loop(e)),
            };
            let mut result = Vec::new();
            result.push(Atom::Param(0));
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
            let names = host.seal(size);
            let mut result_key = Vec::new();
            result_key.extend_from_slice(key);
            let out = plan.contract(body,post,names,result_key,success,fallback,&guard,size,host)?;
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(ext_equal(result_key@,key@));
                assert(host.reads()[0].1.values@.last() == success);
                if pair {
                    assert(host.reads()[1].1.values@.last() == fallback.unwrap());
                    assert(publishes(host.reads()[1].1,old(host).formals(),key@,fallback.unwrap()));
                }
                assert(publishes(host.reads()[0].1,old(host).formals(),key@,success));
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
        pub closed spec fn contract_prefix(&self, rows: Seq<(ContractRead,Symbols<Value>,Conditions,Conditions,usize)>,
            initial: Bindings, pair: bool, done: u64, names: &Symbols<Value>, spare: &Option<Value>,
            guard: Seq<(Atom,Atom)>, equations: &Conditions, otherwise: &Conditions, observed: usize) -> bool {
            let (base,key,success,fallback) = initial;
            let names = *names;
            let equations = *equations;
            let otherwise = *otherwise;
            let limit = if pair { 3int } else { 1 };
            &&& pair == fallback.is_some() && rows.len() <= limit
            &&& rows.len() == if done == 4 { limit } else { done as int }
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

pub(crate) trait ContractHost<'a>: BodyTrace {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires well_marked(*old(at)), names.valid(),
            phase == equality_clause(true) || phase == equality_clause(false)
                || phase == complement_clause() || phase == fallback_clause(),
        ensures r.is_ok() ==> suffix_of(*old(at),*final(at))
            && final(self).steps() == old(self).steps()
            && final(self).reads() == old(self).reads().push(
                (phase,*names,r.unwrap().0,r.unwrap().1,r.unwrap().2)),
    ))]
    fn clause(&mut self, phase: ContractRead, at: &mut Cursor<'a>, names: &Symbols<Value>,
        guard: &[(Atom,Atom)]) -> Result<(Conditions,Conditions,usize), String>;
}

impl Procedure {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).valid(), old(self).at >= old(self).code[1],
            well_marked(*old(body)), well_marked(*old(post)),
        ensures r.is_ok() ==> final(self).valid() && final(self).at >= final(self).code[1]
            && *final(body) == *old(body) && well_marked(*final(post))
            && suffix_of(*old(post),*final(post))
            && match r.unwrap() {
                Phase::Clause(q) => q == equality_clause(true) || q == equality_clause(false)
                    || q == complement_clause() || q == fallback_clause(),
                Phase::Finish => true,
                _ => false,
            },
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
            let phase = match self.next(body,post) {
                Ok(Some(phase)) => phase,
                Ok(None) => return Err(ContractError::Return(ReturnError::Suffix)),
                Err((code,raw)) => return Err(ContractError::Mark(code,raw)),
            };
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(suffix_of(before,*post));
                suffix_step(*old(post),before,*post);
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
struct ClauseStep {
    next: u64,
    exchange: bool,
    table: u64,
    observe: bool,
    saved: bool,
}

// The procedure decoder admits exactly one contract read per mode.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires done <= 3,
        match phase {
            Phase::Clause(q) => q == equality_clause(true) || q == equality_clause(false)
                || q == complement_clause() || q == fallback_clause(),
            Phase::Finish => true,
            _ => false,
        },
    ensures r.next <= 4,
        r.exchange == (r.next == 2),
        r.table == if r.next == 1 { 1int } else if r.next == 3 { 2int } else { 0int },
        r.observe == (r.next == 1 || r.next == 2),
        r.saved == (r.next == 4 && pair),
        (r.next == 1) == (done == 0 && phase == Phase::Clause(equality_clause(!pair))),
        (r.next == 2) == (done == 1 && pair && phase == Phase::Clause(complement_clause())),
        (r.next == 3) == (done == 2 && pair && phase == Phase::Clause(fallback_clause())),
        (r.next == 4) == (done == (if pair { 3int } else { 1 }) && phase == Phase::Finish),
))]
fn clause_step(pair: bool, done: u64, phase: Phase) -> ClauseStep {
    let mode = match phase { Phase::Clause(q) => q.mode, _ => 0 };
    let [next,swap,table,observe,saved] = generated_tokens::omega_contract([pair as u64, done, mode]).1;
    ClauseStep { next, exchange: swap == 1, table, observe: observe == 1, saved: saved == 1 }
}


impl Procedure {
    // The only live result occupies the last row. Keep the displaced
    // success value for the output, and read both failure clauses after
    // the exchange. Ordinary returns use just the first clause.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.valid(), self.at >= self.code[1], well_marked(*old(body)),
            well_marked(*old(post)), base.valid(), old(host).reads().len() == 0,
        ensures r.is_ok() ==> {
            let o = r.unwrap();
            let rows = final(host).reads();
            &&& final(host).steps() == old(host).steps()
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
    ))]
    fn contract<'a,H: ContractHost<'a>>(mut self, body: &mut Cursor<'a>, post: &mut Cursor<'a>,
        base: Symbols<Value>, key: Vec<u8>, success: Value, fallback: Option<Value>,
        guard: &[(Atom,Atom)], size: usize, host: &mut H) -> Result<Outputs,ContractError<'a>>
    {
        use ContractError::*;
        use ReturnError::*;
        #[cfg(verus_keep_ghost)]
        let initial: Ghost<Bindings> = verus_exec_expr!(Ghost((base,key@,success,fallback)));
        let mut names = base;
        if names.bind(key,success).is_none() { return Err(Return(Duplicate)); }
        let pair = fallback.is_some();
        let mut spare = fallback;
        let mut done = 0u64;
        let mut equations = Vec::new();
        let mut otherwise = Vec::new();
        let mut observed = size;
        let mut saved = false;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(ext_equal(names.keys@.drop_last(),base.keys@));
            assert(names.keys@.last()@ == key@);
            assert(publishes(names,base,key@,success));
        }
        while done < 4 {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                verus_proof_expr!(self.valid() && self.at >= self.code[1]),
                verus_proof_expr!(*body == *old(body) && well_marked(*body) && well_marked(*post)),
                verus_proof_expr!(host.steps() == old(host).steps() && done <= 4),
                verus_proof_expr!(self.contract_prefix(host.reads(),initial@,pair,done,&names,&spare,
                    guard@,&equations,&otherwise,observed)),
                verus_proof_expr!(done == 4 ==> post.tokens.len() == 0 && size == observed && saved == pair),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases(4 - done);
            let phase = self.request(body,post)?;
            let step = clause_step(pair,done,phase);
            let action = step.next;
            if action == 0 { return Err(Return(Suffix)); }
            if action == 4 {
                if !contract_accept(true,post.tokens.len(),size,observed) { return Err(Return(Suffix)); }
                saved = step.saved;
                done = action;
                continue;
            }
            let Phase::Clause(read) = phase else { return Err(Return(Suffix)); };
            if step.exchange {
                let other = spare.take().unwrap();
                spare = Some(names.switch_result(other));
                #[cfg(verus_keep_ghost)]
                proof! {
                    let (start,k,primary,_) = initial@;
                    assert(ext_equal(start.values@.push(primary).drop_last(),start.values@));
                    assert(publishes(names,start,k,other));
                }
            }
            #[cfg(verus_keep_ghost)]
            let before = *post;
            let scope: &[(Atom,Atom)] = if read.detached { &[] } else { guard };
            let (values,enabled,nodes) = match host.clause(read,post,&names,scope) {
                Ok(v) => v,
                Err(e) => return Err(Host(e)),
            };
            #[cfg(verus_keep_ghost)]
            proof! {
                suffix_step(before,before,*post);
                assert(host.reads()[done as int].1 == names);
            }
            if step.table == 1 {
                if !contract_accept(false,values.len(),1,success_guard(guard,&enabled) as usize) {
                    return Err(Return(Guard));
                }
                #[cfg(verus_keep_ghost)]
                proof! { assert(ext_equal(enabled@,guard@)); }
                equations = values;
            } else if step.table == 2 {
                if !fallback_path(nodes) { return Err(Return(Otherwise)); }
                otherwise = values;
            }
            if step.observe { observed = nodes; }
            done = action;
        }
        let live = names.values.pop().unwrap().lanes;
        let (result,failed) = if saved {
            (spare.unwrap().lanes,live)
        } else {
            (live,Vec::new())
        };
        Ok(Outputs { result, fallback: failed, post: equations, otherwise })
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires 40 <= action <= 46,
    ensures r == operation(post,action),
))]
fn branch(post: bool, action: u64) -> Phase {
    let (_, [scope, mode, tag, detached, views]) = generated_validation::omega_branch([post as u64, action]);
    match tag {
        1 => Phase::Guard,
        2 => Phase::Block(scope == 1, mode, detached == 1),
        4 => Phase::Countdown,
        5 => Phase::BadCountdown,
        6 => Phase::Bind,
        7 => Phase::Clause(ContractRead {
            calls: scope == 1, mode,
            detached: detached == 1, views: views == 1,
        }),
        _ => Phase::Finish,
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
fn decode_node(tag: u64, a: Atom, b: Atom, c: Atom, d: Atom) -> Node {
    let (_, [kind,sub,high,_,_]) = generated_ssa::omega_parts([tag]);
    let op = if sub == 1 { Op::Sub } else { Op::Add };
    match kind {
        0 => Node::Binary(op, a, b),
        2 => Node::Select { left: a, right: b, yes: c, no: d },
        _ => Node::Limb { op, x: a, y: b, carry: c, high: high == 1 },
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires form <= 2,
    ensures r == (if form == 0 {
        Node::Binary(op, if swap { b } else { a }, if swap { a } else { b })
    } else {
        Node::Limb { op, x: if swap { b } else { a }, y: if swap { a } else { b },
                     carry, high: form == 2 }
    }),
))]
pub fn arithmetic_node(op: Op, form: u64, swap: bool, a: Atom, b: Atom, carry: Atom) -> Node {
    let sub = match op { Op::Add => 0, Op::Sub => 1 };
    let (_, [tag, x, y, c]) = generated_ssa::omega_arithmetic([sub, form, swap as u64]);
    let source = [a, b, carry];
    decode_node(tag, source[x as usize], source[y as usize], source[c as usize], Atom::Param(0))
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires 1 <= ty.slots <= 64, 1 <= ty.bits <= 4096,
    ensures r == (if ty.reg || ty.bits > 64 {
            (Atom::Const(1), Atom::Const(0), ty.slots, 64u16, !hit)
        } else { (yes, no, if hit { ty.slots } else { 0usize }, ty.bits, !hit) }),
        (r.2 == 0) == (!hit && !ty.reg && ty.bits <= 64),
))]
pub fn select_seed(ty: Type, yes: Atom, no: Atom, hit: bool) -> (Atom, Atom, usize, u16, bool) {
    let (_, [on, off, slots, width, emit]) = generated_wiring::omega_seed([
        ty.reg as u64, ty.bits as u64, ty.slots as u64, hit as u64,
    ]);
    let source = [yes, no, Atom::Const(1), Atom::Const(0)];
    (source[on as usize], source[off as usize], slots as usize, width as u16, emit == 1)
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
    requires plan <= 2,
    ensures r.0 == (if plan == 2 && shared.is_none() { direct }
        else if plan == 2 || (plan == 1 && direct.is_none()) { shared }
        else { None }),
        r.1 == (if plan != 0 && shared.is_some() && direct.is_some() {
            Some((shared.unwrap(), direct.unwrap()))
        } else { None }),
))]
pub fn reuse(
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
        ensures r ==> forall|a:Atom| self.other(a).is_none(),
    ))]
    pub fn is_empty(&self) -> bool { self.slots.is_empty() }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r == self.other(a),
    ))]
    pub fn get(&self, a: Atom) -> Option<Atom> {
        if let Atom::Temp(i) = a {
            if i < self.slots.len() && self.slots[i] != 0 {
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
    ensures r.is_none() == (p == last),
        r.is_some() ==> within_view(r.unwrap(),last) && view_rank(r.unwrap()) > view_rank(p),
        forall|q:ViewPos| #[trigger] within_view(q,last) && view_rank(q) > view_rank(p) ==>
            r.is_some() && view_rank(q) >= view_rank(r.unwrap()),
))]
fn next_view(p: ViewPos, last: ViewPos) -> Option<ViewPos> {
    let [end,a,b,c,d] = generated_terminal::omega_next_view([
        p[0],p[1],p[2],p[3],last[0],last[1],last[2],last[3],
    ]).1;
    if end == 1 {
        #[cfg(verus_keep_ghost)]
        proof! { assert(ext_equal(p,last)); }
        None
    } else {
        Some([a,b,c,d])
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
            if let Some(slot) = idx.get(&key) {
                #[cfg(verus_keep_ghost)]
                proof! {
                    let i = choose|i:int| 0 <= i < idx.entries().len() && idx.entries()[i] == (key,slot);
                    assert(self.hit(idx,a,p,i));
                    if body_slots(idx) { assert(slot == i); }
                    assert forall|read:spec_fn(Atom) -> u64| self.sound(read)
                        && #[trigger] selection_rows(idx.entries(),read) implies read(Atom::Temp(slot)) ==
                        (if read(a[0]) <= read(a[1]) { read(a[2]) } else { read(a[3]) }) by {
                        assert(read(Atom::Temp(idx.entries()[i].1)) == selected_word(decode(key),read));
                    }
                }
                return Some(Atom::Temp(slot));
            }
            let Some(next) = next_view(p,last) else {
                #[cfg(verus_keep_ghost)]
                proof! { self.skip(idx,a,p,key,16); }
                return None;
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
        ensures r.is_some() ==> node is Select && local_temp(r.unwrap())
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
        requires ssa_indexed(old(self),old(nodes)@), body <= old(nodes).len(),
            base + old(nodes).len() <= 4096, old(cache).aligned(old(nodes)@.take(body as int)),
            match width { Some(bits) => bits <= 4096, None => true },
        ensures ssa_indexed(final(self),final(nodes)@), base + final(nodes).len() <= 4096,
            final(cache).aligned(final(nodes)@.take(body as int)),
            final(nodes)@.take(body as int) == old(nodes)@.take(body as int),
            (forall|i:int| 0 <= i < old(nodes).len() && !retry
                && (old(nodes)@[i] == node || old(nodes)@[i] == node.exchanged())
                ==> r == Some((Atom::Temp(i as usize),width_key(Atom::Temp(i as usize),width)))),
            match r {
                None => final(nodes)@ == old(nodes)@ && base + old(nodes).len() == 4096 &&
                    forall|i:int| 0 <= i < old(nodes).len() ==>
                        old(nodes)@[i] != node && old(nodes)@[i] != node.exchanged(),
                Some((a,key)) => if final(nodes)@ != old(nodes)@ {
                    final(nodes)@ == old(nodes)@.push(node) && a == Atom::Temp(old(nodes).len())
                        && key == width_key(a,width)
                } else {
                    (key == None && old(nodes).len() == body &&
                        alternate(Intern::Source(a),node,old(nodes)@)) ||
                    match a {
                        Atom::Temp(i) => i < old(nodes).len() && (
                            (key == width_key(a,width) && (old(nodes)@[i as int] == node
                                || old(nodes)@[i as int] == node.exchanged()
                                || alternate(Intern::Reuse(i),node,old(nodes)@))) ||
                            (retry && node is Select && key == None &&
                                forall|read: spec_fn(Atom) -> u64| views.sound(read)
                                    && #[trigger] reads_body(old(nodes)@,old(nodes).len() as int,read)
                                    ==> read(a) == word_value(node,read))
                        ),
                        _ => false,
                    }
                },
            },
    ))]
    pub(crate) fn bind_ssa(&mut self, nodes: &mut Vec<Node>, node: Node, base: usize,
        body: usize, cache: &mut WordCache, views: &Projections, retry: bool, width: Option<u16>)
        -> Option<(Atom,Option<(Atom,Atom)>)>
    {
        if retry {
            if let Some(t) = views.probe(self,node) {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert forall|read: spec_fn(Atom) -> u64| views.sound(read)
                        && #[trigger] reads_body(nodes@,nodes.len() as int,read)
                        implies read(t) == word_value(node,read) by {
                        selections_from_body(self,nodes@,read);
                        assert(read(t) == selected_word(node,read));
                    }
                }
                return Intern::Source(t).binding(width);
            }
        }
        self.record(nodes,node,base,body,cache).binding(width)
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
    let (key, reason) = match req {
        Local::Width(Some(k)) => (k,Origin::Width),
        Local::Width(None) => return true,
        Local::Call((k,r)) => (k,match r { Some(text) => text, None => Origin::Call }),
        Local::Word(a,limit) => {
            let Some((k,code)) = obligation(a,limit) else { return true };
            let why = match code {
                1 => Origin::Width,
                2 => Origin::Index,
                3 => Origin::Overflow,
                4 => Origin::Underflow,
                _ => unreachable!(),
            };
            (k,why)
        }
    };
    register(table,key,reason)
}

#[derive(PartialEq,Debug)]
pub(crate) enum Full { Nodes, Bounds }

impl NodeIndex {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(table).valid(), ssa_indexed(old(self),old(nodes)@), body <= old(nodes).len(),
            base + old(nodes).len() <= 4096, old(cache).aligned(old(nodes)@.take(body as int)),
            match width { Some(bits) => bits <= 4096, None => true },
        ensures final(table).valid(), ssa_indexed(final(self),final(nodes)@), base + final(nodes).len() <= 4096,
            final(cache).aligned(final(nodes)@.take(body as int)),
            final(nodes)@.take(body as int) == old(nodes)@.take(body as int),
            match r {
                Err(Full::Nodes) => *final(table) == *old(table) && final(nodes)@ == old(nodes)@
                    && base + old(nodes).len() == 4096,
                Err(Full::Bounds) => *final(table) == *old(table) && old(table).reasons.len() >= 4096,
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
        let Some((a,k)) = self.bind_ssa(nodes,node,base,body,cache,views,retry,width)
            else { return Err(Full::Nodes) };
        if !apply_local(table,Local::Width(k)) { return Err(Full::Bounds); }
        Ok(a)
    }
}

// The host supplies a second view only from a complete pair returned by reuse.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == (if view == Some(left) { left } else { right }),
        forall|read: spec_fn(Atom) -> u64|
            (view.is_some() ==> read(view.unwrap()) == read(right)) ==>
                #[trigger] read(r) == read(right),
))]
pub fn bind_view(left: Atom, right: Atom, view: Option<Atom>) -> Atom {
    if let Some(other) = view {
        if same_bound((left, right), (other, right)) { return other; }
    }
    right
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
    let (i,x) = key(a.0);
    let (j,y) = key(a.1);
    let (s,u) = key(b.0);
    let (t,v) = key(b.1);
    generated_terminal::omega_edge_order([i,x,j,y,s,u,t,v]).1[0]
}

impl Checks {
    // Only 16-bit indices move during insertion. The parser freezes the rows once.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.valid(),
        ensures r@ == self.rows(),
    ))]
    pub(crate) fn ordered(&self) -> Vec<Check> {
        let mut out = Vec::with_capacity(self.order.len());
        while out.len() < self.order.len() {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                self.valid(), out.len() <= self.order.len(),
                verus_proof_expr!(forall|i:int| 0 <= i < out.len() ==> #[trigger] out@[i] == self.reasons@[self.order@[i] as int]),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases((self.order.len()-out.len(),));
            let slot = self.order[out.len()] as usize;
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
        let rows = &self.order;
        #[cfg(verus_keep_ghost)]
        let sorted: Ghost<Seq<Check>> = verus_exec_expr!(Ghost(self.rows()));
        let mut lo = 0;
        let mut hi = rows.len();
        while lo < hi {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                self.valid(), lo <= hi, hi <= rows.len(),
                verus_proof_expr!(rows@ == self.order@),
                verus_proof_expr!(sorted@ == self.rows()),
                verus_proof_expr!(forall|i:int| 0 <= i < lo ==> edge_before(#[trigger] sorted@[i].0,k)),
                verus_proof_expr!(forall|i:int| hi <= i < rows.len() ==> edge_before(k,#[trigger] sorted@[i].0)),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases((hi-lo,));
            let mid = if hi == rows.len() { hi-1 } else { (lo+hi)/2 };
            let index = rows[mid] as usize;
            let cmp = edge_order(k,self.reasons[index].0);
            let [a,b,hit] = generated_terminal::omega_probe([
                lo as u64,mid as u64,hi as u64,cmp,
            ]).1;
            if hit == 1 {
                #[cfg(verus_keep_ghost)]
                proof! { assert(self.rows()[mid as int].0 == k); }
                return None;
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|i:int| 0 <= i < a implies edge_before(#[trigger] self.rows()[i].0,k) by {
                    if cmp == 2 && i < mid { assert(edge_before(self.rows()[i].0,self.rows()[mid as int].0)); }
                }
                assert forall|i:int| b <= i < rows.len() implies edge_before(k,#[trigger] self.rows()[i].0) by {
                    if cmp == 1 && mid < i { assert(edge_before(self.rows()[mid as int].0,self.rows()[i].0)); }
                }
            }
            lo = a as usize;
            hi = b as usize;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|i:int| 0 <= i < rows.len() implies #[trigger] self.rows()[i].0 != k by {}
        }
        Some(lo)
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
    ensures r.0 == (used < 4096), r.1 == (used <= 4096),
        r.2 == vstd::math::max(prior as int,vstd::math::max(depth_needed(pair.0),depth_needed(pair.1))),
))]
pub(crate) fn registration(used: usize, prior: usize, pair: (Atom,Atom)) -> (bool,bool,usize) {
    let (_, [fresh,duplicate,prefix]) = generated_validation::omega_register([
        used as u64, prior as u64, needed(pair.0) as u64, needed(pair.1) as u64,
    ]);
    (fresh != 0,duplicate != 0,prefix as usize)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(table).valid(),
    ensures final(table).valid(), old(table).registered(final(table),(key,reason),r),
))]
pub(crate) fn register(table: &mut Checks, key: Edge, reason: Origin) -> bool {
    let (fresh, duplicate, prefix) = registration(table.reasons.len(),table.prefix,key);
    let Some(p) = table.vacancy(key) else { return duplicate; };
    if !fresh { return false; }
    table.add(p,(key,reason),prefix);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(table.rows() == old(table).rows().insert(p as int,(key,reason)));
    }
    true
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires body <= size <= 4096,
    ensures r == if !enabled || (size != body && checks > body) { None }
        else if retained(pair.0,body) { Some(pair) }
        else if retained(pair.1,body) { Some((pair.1,pair.0)) }
        else { None },
))]
fn sum_order(enabled: bool, body: usize, size: usize, checks: usize, pair: (Atom,Atom))
    -> Option<(Atom,Atom)>
{
    match generated_decl::omega_regroup([
        enabled as u64, body as u64, size as u64, checks as u64,
        needed(pair.0) as u64, needed(pair.1) as u64,
    ]).1[0] {
        1 => Some(pair),
        2 => Some((pair.1,pair.0)),
        _ => None,
    }
}

impl WordCache {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r == if *self is Off || pair.0 == pair.1 { 0u64 }
            else if after { if sum { 2u64 } else { 0u64 } }
            else if body == size { 1u64 } else { 0u64 },
    ))]
    fn equation_step(&self, after: bool, body: usize, size: usize, sum: bool, pair: (Atom,Atom)) -> u64 {
        let same = same_bound(pair, (pair.1, pair.0));
        generated_ssa::omega_equation_step([
            after as u64, body as u64, size as u64, !matches!(self, Self::Off) as u64,
            sum as u64, same as u64,
        ]).1[0]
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
        let y = bind_view(x,pair.1,view);
        if self.equation_step(false, body, nodes.len(), false, (x,y)) == 1 {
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
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(ext_equal(nodes@.take(nodes.len() as int),nodes@));
            assert(ext_equal(self.entries().take(nodes.len() as int),self.entries()));
        }
        let enabled = cache.equation_step(true, body, nodes.len(), sum, eq) == 2;
        let Some((checked,written)) = sum_order(enabled,body,nodes.len(),checks,eq) else { return eq };
        if !same_sum(nodes,body,checked,written) { return eq; }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|read:spec_fn(Atom) -> nat| #[trigger] sum_interpretation(nodes@,read) implies
                read(pair.0) == read(pair.1) && sum_bounded(nodes@,0,body,checked,read) by {
                assert(read(checked) == read(written));
            }
        }
        self.rewind(body);
        nodes.truncate(body);
        #[cfg(verus_keep_ghost)]
        proof! { assert(ext_equal(nodes@.take(body as int),nodes@)); }
        (checked,checked)
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn choice_input(idx: &NodeIndex, views: &Projections, read: spec_fn(Atom) -> u64) -> bool {
        views.sound(read) && selection_rows(idx.entries(),read)
            && read(Atom::Const(1)) == 1 && read(Atom::Const(0)) == 0
    }

    impl Pair<'_> {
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
        ensures r.is_some() ==> local_temp(r.unwrap()),
            forall|read:spec_fn(Atom) -> u64| r.is_some() && views.sound(read)
                && #[trigger] selection_rows(idx.entries(),read) ==> read(r.unwrap()) ==
                    chosen(*self.left,*self.right,read,equal,self.count as int,false,on,off),
    ))]
    fn probe_chain(&self, idx: &NodeIndex, views: &Projections,
        equal: bool, on: Atom, off: Atom) -> Option<Atom>
    {
        let (mut done, mut pending, mut prior) = (0usize, false, on);
        loop {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                verus_proof_expr!(self.valid()),
                verus_proof_expr!(body_slots(idx)),
                done <= self.count, !pending || done < self.count,
                verus_proof_expr!(done > 0 || pending ==> local_temp(prior)),
                verus_proof_expr!(self.chain_prefix(idx,views,equal,on,off,done,pending,prior)),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases((verus_proof_expr!(2*self.count - 2*done - (pending as int)),));
            let Some((next, wait, node)) = self.select_step(equal,done,pending,prior,on,off)
                else { return Some(prior); };
            let Some(t) = views.probe(idx,node) else { return None };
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
            prior = t;
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.valid(), body_slots(idx), 1 <= plan <= 2,
        ensures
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
        flag: Option<Atom>, on: Atom, off: Atom) -> Option<Atom>
    {
        let shared = match flag {
            Some(f) => views.probe(idx,result_node(f,on,off)),
            None => None,
        };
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
        ensures
            r.0.is_some() || r.1 ==> body == used && (mode == 2 || mode == 3) && out.bits <= 64,
            r.1 ==> !out.left.reg,
            r.0.is_some() ==> r.0.unwrap().len() == out.count,
            forall|read:spec_fn(Atom) -> u64| #[trigger] choice_input(idx,old(views),read)
                ==> final(views).sound(read)
                    && (r.0.is_some() ==> self.choices(out,equal,read,r.0.unwrap()@)),
    ))]
    pub(crate) fn selection(&self, out: &Pair, equal: bool, mode: u64, body: usize,
        used: usize, idx: &NodeIndex, views: &mut Projections) -> (Option<Vec<Atom>>,bool)
    {
        let ty = Type { reg: out.left.reg, bits: out.bits, slots: out.count };
        let plan = project(mode,ty,body,used);
        if plan == 0 { return (None,false); }
        let cached = self.projected(idx,views,equal,out,plan);
        let retry = generated_ssa::omega_retry([plan,(!views.is_empty()) as u64]).1[0] == 1;
        (cached,retry)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.valid(), out.valid(), body_slots(idx), 1 <= plan <= 2,
        ensures r.is_some() ==> r.unwrap().len() == out.count,
            forall|read:spec_fn(Atom) -> u64| #[trigger] choice_input(idx,old(views),read) ==>
                final(views).sound(read) && (r.is_some() ==> forall|i:int| 0 <= i < out.count ==>
                    read(#[trigger] r.unwrap()@[i]) == self.picked(out,read,equal,i)),
    ))]
    pub(crate) fn projected(&self, idx: &NodeIndex, views: &mut Projections,
        equal: bool, out: &Pair, plan: u64) -> Option<Vec<Atom>>
    {
        let flag = self.probe_chain(idx,views,equal,Atom::Const(1),Atom::Const(0));
        let mut lanes = Vec::new();
        let mut ok = true;
        loop {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                verus_proof_expr!(self.valid()), verus_proof_expr!(out.valid()),
                verus_proof_expr!(body_slots(idx)), plan >= 1, plan <= 2,
                lanes.len() <= out.count,
                verus_proof_expr!(self.projected_prefix(idx,&old(views).snapshot(),views,equal,out,flag,lanes@)),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases((out.count - lanes.len(), ok as usize));
            let (_, [action,i]) = generated_ssa::omega_walk([
                plan,out.count as u64,lanes.len() as u64,flag.is_some() as u64,ok as u64,
            ]);
            if action == 0 { return None; }
            if action == 1 { return Some(lanes); }
            let (a,b) = out.at(i as usize);
            let shared = if action == 2 { flag } else { None };
            let Some(word) = self.probe_output(idx,views,equal,plan,shared,a,b) else {
                ok = false;
                continue;
            };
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
        requires self.valid(), done <= self.count, pending ==> done < self.count,
        ensures r.is_none() == (done == self.count),
            r.is_some() ==> {
                let (next, wait, node) = r.unwrap();
                let a = word_at(*self.left, done as int);
                let b = word_at(*self.right, done as int);
                &&& next <= self.count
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
        prior: Atom, on: Atom, off: Atom) -> Option<(usize, bool, Node)>
    {
        let pos = match operand_step(self.count, done, false) {
            Some(i) => i,
            None => return None,
        };
        let (a, b) = self.at(pos);
        let (_, [next, wait, x, y, t, f]) = generated_expr::omega_order_plan([
            equal as u64, pos as u64, pending as u64,
        ]);
        let source = [a, b, prior, on, off];
        let node = Node::Select {
            left: source[x as usize], right: source[y as usize],
            yes: source[t as usize], no: source[f as usize],
        };
        Some((next as usize, wait == 1, node))
    }

}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == (if lookup {
        Node::Select { left: index, right: Atom::Const(pos), yes: lane, no: next }
    } else {
        Node::Select { left: Atom::Const(1), right: predicate, yes, no }
    }),
))]
fn select_word(
    lookup: bool, index: Atom, pos: u64, lane: Atom, next: Atom, predicate: Atom, yes: Atom, no: Atom,
) -> Node {
    let (_, [x, y, t, f]) = generated_wiring::omega_select_word([lookup as u64]);
    let source = [index, Atom::Const(pos), lane, next,
                  Atom::Const(1), predicate, yes, no];
    Node::Select { left: source[x as usize], right: source[y as usize],
                   yes: source[t as usize], no: source[f as usize] }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == (Node::Select { left: index, right: Atom::Const(pos), yes: lane, no: next }),
))]
pub fn lookup_node(index: Atom, pos: u64, lane: Atom, next: Atom) -> Node {
    let pad = Atom::Const(0);
    select_word(true, index, pos, lane, next, pad, pad, pad)
}

#[derive(Clone, Copy)]
pub enum Table<'a> {
    Register(&'a [Atom], u16),
    Text(&'a [u8]),
}

#[derive(Debug, PartialEq)]
pub(crate) enum TableError {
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
                forall|i:int| 0 <= i < t.len() ==>
                    read(#[trigger] t[i].2) == selected_word(t[i].0, read),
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
        requires self.valid(), fallback <= 4096,
        ensures r.0 == self.tests(), r.1 == self.register(), r.2 <= 64,
            r.2 == match self {
                Table::Register(_, bits) => if bits == 0 { if fallback <= 64 { fallback } else { 64u16 } } else { bits },
                Table::Text(_) => 64u16,
            },
    ))]
    fn plan(self, fallback: u16) -> (usize, bool, u16) {
        let (reg, n, width) = match self {
            Self::Register(a, bits) => (1u64, a.len(), bits),
            Self::Text(s) => (0, s.len(), 0),
        };
        let (_, [count, check, bits]) = generated_operand::omega_lookup([reg, n as u64, width as u64, fallback as u64]);
        (count as usize, check == 1, bits as u16)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.valid(), fallback <= 4096, old(host).failure().is_none(),
            old(host).bindings().len() == 0, old(host).limits().len() == 0,
        ensures match r {
            Err(TableError::Host(e)) => final(host).failure() == Some(e),
            Err(TableError::Literal) => self.register() && final(host).bindings().len() == 0,
            Ok((word,bits)) => {
                let t = final(host).bindings();
                &&& final(host).failure().is_none()
                &&& self.prefix(axis,bits,t,final(host).limits())
                &&& t.len() == self.tests() && word == self.output(t,t.len() as int)
                &&& bits == match self {
                    Table::Register(_, source) => if source == 0 { if fallback <= 64 { fallback } else { 64u16 } } else { source },
                    Table::Text(_) => 64u16,
                }
            }
        },
    ))]
    pub(crate) fn read<H: WordHost>(self, axis: Atom, fallback: u16, host: &mut H)
        -> Result<(Atom,u16), TableError>
    {
        let (count, check, bits) = self.plan(fallback);
        let mut word = if check {
            if let Err(e) = host.check(axis, WordLimit::Index(count as u64)) {
                return Err(TableError::Host(e));
            }
            if let Self::Register(lanes, source) = self {
                if !literals_fit(source, bits, lanes) { return Err(TableError::Literal); }
            }
            self.at(count)
        } else {
            Atom::Const(0)
        };
        let mut done = 0usize;
        loop {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                verus_proof_expr!(self.valid() && bits <= 64 && count == self.tests()
                    && check == self.register() && done <= count),
                verus_proof_expr!(bits == match self {
                    Table::Register(_, source) => if source == 0 { if fallback <= 64 { fallback } else { 64u16 } } else { source },
                    Table::Text(_) => 64u16,
                }),
                verus_proof_expr!(host.failure().is_none() && host.bindings().len() == done
                    && self.prefix(axis,bits,host.bindings(),host.limits())
                    && word == self.output(host.bindings(),done as int)),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases((verus_proof_expr!(count - done + 1),));
            let Some(pos) = operand_step(count, done, true) else { return Ok((word, bits)); };
            let node = lookup_node(axis, pos as u64, self.at(pos), word);
            word = match host.bind(node, None) {
                Ok(a) => a,
                Err(e) => return Err(TableError::Host(e)),
            };
            if check {
                if let Err(e) = host.check(word, WordLimit::Bits(bits)) {
                    return Err(TableError::Host(e));
                }
            }
            done += 1;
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
    let pad = Atom::Const(0);
    select_word(false, pad, 0, pad, pad, predicate, yes, no)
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

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == applied(node,args@,temps@),
))]
pub fn inline_node(node: Node, args: &[Atom], temps: &[Atom]) -> Option<Node> {
    let (tag, left, right, third, fourth) = node.ordered();
    let used = generated_ssa::omega_parts([tag]).1[4];
    let a = call_source(left,args,temps)?;
    let b = call_source(right,args,temps)?;
    let c = if used >= 3 { call_source(third,args,temps)? } else { third };
    let d = if used >= 4 { call_source(fourth,args,temps)? } else { fourth };
    Some(decode_node(tag,a,b,c,d))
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
pub(crate) trait CallHost: CallTrace {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r.is_ok() ==> final(self).sent() == old(self).sent().push(node)
            && final(self).returned() == old(self).returned().push(r.unwrap())
            && final(self).submitted() == old(self).submitted(),
    ))]
    fn intern(&mut self, node: Node) -> Result<Atom, InlineError>;

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r.is_ok() ==> final(self).sent() == old(self).sent()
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

impl Compiled {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r == (n == self.inputs && sizes[1] == self.nodes.len() && sizes[2] == self.requires.len()
            && sizes[3] == self.checks.len() && sizes[4] == self.result.len()
            && self.output.slots == self.result.len() && 1 <= self.output.slots <= 64
            && 1 <= self.output.bits <= 4096),
    ))]
    pub(crate) fn aligned(&self, n: usize, sizes: [usize;5]) -> bool {
        generated_validation::omega_aligned([
            n as u64, sizes[1] as u64, sizes[2] as u64, sizes[3] as u64, sizes[4] as u64,
            self.inputs as u64, self.nodes.len() as u64, self.requires.len() as u64,
            self.checks.len() as u64, self.result.len() as u64, self.output.slots as u64,
            self.output.bits as u64,
        ]).1[0] == 1
    }
}

impl<'s> Invocation<'s> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.closed(),
            self.args.len() == self.callee.inputs, self.schedule.sizes[1] == self.callee.nodes.len(),
            self.schedule.sizes[2] == self.callee.requires.len(), self.schedule.sizes[3] == self.callee.checks.len(),
            self.schedule.sizes[4] == self.callee.result.len(), self.callee.output.slots == self.callee.result.len(),
            1 <= self.callee.output.slots <= 64, 1 <= self.callee.output.bits <= 4096,
            old(host).sent().len() == 0, old(host).returned().len() == 0, old(host).submitted().len() == 0,
        ensures r.is_ok() ==> {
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
                verus_proof_expr!(steps.valid()),
                verus_proof_expr!(steps.sizes[0] == self.callee.params.len() && steps.sizes[1] == nodes.len()),
                verus_proof_expr!(steps.sizes[2] == pre.len() && steps.sizes[3] == source.checks.len()),
                verus_proof_expr!(steps.sizes[4] == results.len() && output.slots == results.len()),
                verus_proof_expr!(source == self.callee),
                verus_proof_expr!(nodes == &source.nodes && pre == &source.requires && results == &source.result),
                verus_proof_expr!(output == source.output && self.args.len() == source.inputs),
                verus_proof_expr!(1 <= output.slots <= 64 && 1 <= output.bits <= 4096),
                verus_proof_expr!(temps@ == host.returned()),
                verus_proof_expr!(walked(host.sent(),host.returned(),host.submitted(),
                    source.checks@,self.args@,nodes@,pre@,results@,lanes@,
                    steps.rank() - self.callee.params.len() - 1)),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases((verus_proof_expr!(nodes.len() + pre.len() + results.len()
                + steps.sizes[3] + steps.sizes[0] + 1 - steps.rank()),));
            let Some(step) = steps.next() else {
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
        requires old(self).failure().is_none(),
        ensures final(self).failure() == match r { Ok(_) => None, Err(e) => Some(e) },
                r.is_ok() ==> final(self).bindings() ==
            old(self).bindings().push((node, width, r.unwrap()))
            && final(self).equations() == old(self).equations()
            && final(self).limits() == old(self).limits(),
    ))]
    fn bind(&mut self, node: Node, width: Option<u16>) -> Result<Atom, String>;

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).failure().is_none(),
        ensures final(self).failure() == match r { Ok(_) => None, Err(e) => Some(e) },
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
        requires old(self).failure().is_none(),
        ensures final(self).equations() == old(self).equations().push((pair, sum, r)),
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

impl Pair<'_> {

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.valid(), old(host).bindings().len() == 0, old(host).limits().len() == 0,
            old(host).failure().is_none(),
        ensures final(host).failure() == match r { Ok(_) => None, Err(e) => Some(e) },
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
        let mut flag = Atom::Const(0);
        let sub = match op { Op::Add => 0, Op::Sub => 1 };
        loop {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                verus_proof_expr!(self.valid() && lanes.len() <= self.count),
                verus_proof_expr!(host.failure().is_none()),
                verus_proof_expr!(sub == if op == Op::Add { 0int } else { 1 }),
                verus_proof_expr!(chain(self.left, self.right, op, self.bits, host.bindings(), lanes@)),
                verus_proof_expr!(self.bits > 64 ==> flag == prior(host.bindings(), lanes.len() as int)),
                verus_proof_expr!(final_limits(op, self.bits, lanes.len() as int,
                    flag, lanes@.last(), host.limits())),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases((verus_proof_expr!(self.count - lanes.len() + 1),));
            let (_, next, _) = formal(self.count, lanes.len(), 0);
            if next == 0 {
                return Ok(Value { reg: self.left.reg, bits: self.bits, lanes });
            }
            let pos = next - 1;
            let (a, b) = self.at(pos);
            // Independent lanes have no offset within a wider value.
            let base = if self.left.reg { 0 } else { 64 * pos as u64 };
            let (_, [form, exact, width]) =
                generated_expr::omega_limb_plan([sub, base, self.bits as u64]);
            if form == 0 {
                let node = arithmetic_node(op, 0, false, a, b, Atom::Const(0));
                lanes.push(host.bind(node, Some(width as u16))?);
            } else {
                let carry = if form == 1 { Atom::Const(0) } else { flag };
                let low = host.bind(arithmetic_node(op, 1, false, a, b, carry), None)?;
                flag = host.bind(arithmetic_node(op, 2, false, a, b, carry), None)?;
                if exact != 0 {
                    host.check(flag, WordLimit::Exact(if exact == 1 { Op::Add } else { Op::Sub }))?;
                }
                if width != 0 {
                    host.check(low, WordLimit::Bits(width as u16))?;
                }
                lanes.push(low);
            }
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.valid(), 1 <= op <= 3, 1 <= next <= self.count,
        ensures {
            let pos = next - 1;
            let a = word_at(*self.left,pos);
            let b = word_at(*self.right,pos);
            let le = op == 1;
            if op == 3 {
                r.0 == (if !self.left.reg && self.bits == 64 && before == body { 3int } else { 2 })
                    && r.1 == (a,b)
            } else if self.bits <= 64 {
                r.0 == 1 && r.1 == (if le { (a,b) } else { (b,a) })
            } else if !input_word(self.left,pos) || !input_word(self.right,pos) {
                r.0 == 0
            } else {
                r.0 == (if next == self.count { 5int } else { 4 })
                    && r.1 == (if le { (b,a) } else { (a,b) }) && r.2 == (next > 1)
            }
        },
    ))]
    fn relation(&self, op: u64, before: usize, body: usize, next: usize) -> (u64, (Atom, Atom), bool) {
        let (a,b) = self.at(next-1);
        let (_, [action, swap, incoming]) = generated_body::omega_row([
            op, self.left.reg as u64, self.bits as u64, before as u64, body as u64,
            next as u64, self.count as u64, key(a).0, key(b).0,
        ]);
        (action, if swap == 0 { (a,b) } else { (b,a) }, incoming == 1)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.valid(), 1 <= op <= 3, old(host).bindings().len() == 0,
            old(host).equations().len() == 0, old(host).failure().is_none(),
        ensures match r {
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
            Err(RelationError::Host(e)) => final(host).failure() == Some(e),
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
            let (_, next, _) = formal(self.count, done, 0);
            if next == 0 { return Ok(()); }
            let (action, pair, incoming) = self.relation(op, before, body, next);
            match action {
                0 => return Err(RelationError::Computed),
                1 => ordered.push(pair),
                2 | 3 => equal.push(host.equation(pair, action == 3)),
                _ => {
                    let carry = if incoming { prior } else { Atom::Const(0) };
                    let high = arithmetic_node(Op::Sub, 2, false, pair.0, pair.1, carry);
                    #[cfg(verus_keep_ghost)]
                    let bindings: Ghost<Seq<(Node,Option<u16>,Atom)>> = verus_exec_expr!(Ghost(host.bindings()));
                    prior = match host.bind(high, None) {
                        Ok(word) => word,
                        Err(e) => return Err(RelationError::Host(e)),
                    };
                    if action == 5 { ordered.push((prior, Atom::Const(0))); }
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        let a = if op == 1 { self.left } else { self.right };
                        let b = if op == 1 { self.right } else { self.left };
                        extend_borrows(a,b,bindings@,high,prior);
                    }
                }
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

impl Pair<'_> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.valid(), old(host).failure().is_none(),
            old(host).bindings().len() == 0, old(host).limits().len() == 0,
        ensures match r {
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
        let (mut done, mut pending, mut prior) = (0usize, false, on);
        loop {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                verus_proof_expr!(self.valid() && host.failure().is_none()),
                done <= self.count, !pending || done < self.count,
                verus_proof_expr!(host.bindings().len() == 2*done + (pending as int)
                    - ((!equal && done > 0) as int)),
                verus_proof_expr!(!equal && done == 0 ==> !pending),
                verus_proof_expr!(checked_choices(host.bindings(),host.limits(),width)),
                verus_proof_expr!(self.predicate_prefix(host.bindings(),equal,on,off,done,pending,prior)),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases((verus_proof_expr!(2*self.count - 2*done - (pending as int)),));
            let Some((next, wait, node)) = self.select_step(equal,done,pending,prior,on,off)
                else { return Ok(prior); };
            #[cfg(verus_keep_ghost)]
            let old_rows: Ghost<Seq<(Node,Option<u16>,Atom)>> = verus_exec_expr!(Ghost(host.bindings()));
            let word = host.bind(node, None)?;
            host.check(word, WordLimit::Bits(width))?;
            #[cfg(verus_keep_ghost)]
            proof! {
                let t = host.bindings();
                let before = old_rows@;
                assert forall|read: spec_fn(Atom) -> u64| #[trigger] choice_values(t,read) implies
                    read(word) == chosen(*self.left,*self.right,read,equal,next as int,wait,on,off) by {
                    previous_choice(before,node,word,read);
                }
            }
            prior = word;
            done = next;
            pending = wait;
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    impl Pair<'_> {
        pub closed spec fn shared(&self) -> bool { self.left.reg || self.bits > 64 }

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
                let a = word_at(*self.left,i);
                let b = word_at(*self.right,i);
                let out = #[trigger] lanes[i];
                if hit {
                    checks[i] == (0int,out,WordLimit::Bits(self.bits))
                } else if shared {
                    &&& t[base+i] == (Node::Select {
                        left:Atom::Const(1), right:flag, yes:a, no:b }, None::<u16>, out)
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

impl Pair<'_> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.valid(), old(host).failure().is_none(),
            slots == if hit || self.shared() { self.count } else { 0usize },
            !hit ==> old(lanes).len() == 0,
            hit ==> old(lanes).len() == self.count && self.bits <= 64
                && old(host).bindings().len() == 0,
            old(host).limits().len() == old(host).bindings().len(),
        ensures match r {
            Err(e) => final(host).failure() == Some(e),
            Ok(()) => {
                let n = old(host).bindings().len() as int;
                &&& final(host).failure().is_none()
                &&& final(lanes).len() == self.count
                &&& final(host).bindings().take(n) == old(host).bindings()
                &&& final(host).limits().take(n) == old(host).limits()
                &&& self.produced(final(host).bindings(),final(host).limits(),final(lanes)@,
                    (if hit { Some(old(lanes)@) } else { None }),n,flag,self.count as int)
            },
        },
    ))]
    fn outputs<H: WordHost>(&self, lanes: &mut Vec<Atom>, hit: bool, flag: Atom,
        slots: usize, host: &mut H)
        -> Result<(),String>
    {
        let mut done = 0usize;
        loop {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                verus_proof_expr!(self.valid() && host.failure().is_none() && done <= self.count),
                verus_proof_expr!(old(host).limits().len() == old(host).bindings().len()),
                verus_proof_expr!(slots == if hit || self.shared() { self.count } else { 0usize }),
                verus_proof_expr!(slots == 0 ==> self.count == 1),
                verus_proof_expr!(host.bindings().take(old(host).bindings().len() as int) == old(host).bindings()),
                verus_proof_expr!(host.limits().take(old(host).limits().len() as int) == old(host).limits()),
                verus_proof_expr!(self.produced(host.bindings(),host.limits(),lanes@,
                    (if hit { Some(old(lanes)@) } else { None }),
                    old(host).bindings().len() as int,flag,done as int)),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases((verus_proof_expr!(self.count - done + 1),));
            let action = generated_expr::omega_pick_output([hit as u64,slots as u64,done as u64]).1[0];
            match action {
                0 => {
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        assert(slots == 0 ==> done > 0);
                        assert(slots > 0 ==> done == slots);
                        assert(done == self.count);
                    }
                    return Ok(());
                }
                1 => lanes.push(flag),
                2 => host.check(lanes[done], WordLimit::Bits(self.bits))?,
                _ => {
                    let (a,b) = self.at(done);
                    let width = live_width(self.left.reg, self.bits, self.count, done);
                    let word = host.bind(result_node(flag,a,b), None)?;
                    host.check(word, WordLimit::Bits(width))?;
                    lanes.push(word);
                }
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                let n = old(host).bindings().len() as int;
                assert(ext_equal(host.bindings().take(n),old(host).bindings()));
                assert(ext_equal(host.limits().take(n),old(host).limits()));
            }
            done += 1;
        }
    }
}

impl Pair<'_> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.valid(), out.valid(), old(host).failure().is_none(),
            old(host).bindings().len() == 0, old(host).limits().len() == 0,
            cached.is_some() ==> cached.unwrap().len() == out.count && out.bits <= 64,
        ensures match r {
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
        let (on,off,count,width,emit) = select_seed(ty,a,b,cached.is_some());
        let flag = if emit { self.predicate(equal,on,off,width,host)? } else { Atom::Const(0) };
        #[cfg(verus_keep_ghost)]
        let before: Ghost<(Seq<(Node,Option<u16>,Atom)>,Option<Vec<Atom>>)> =
            verus_exec_expr!(Ghost((host.bindings(),cached)));
        let mut lanes = match cached {
            Some(words) => words,
            None => Vec::with_capacity(out.count),
        };
        out.outputs(&mut lanes,!emit,flag,count,host)?;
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
                if emit {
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
        let before = out;
        out[at - 1] = lo as u8;
        out[at - 2] = hi as u8;
        let first = at - count as usize;
        #[cfg(verus_keep_ghost)]
        proof! {
            reveal_with_fuel(decimal_limit, 3);
            assert(at == 2 ==> n < 10);
            assert(at == 3 ==> n < 100);
            assert((count == 1) == (n < 10));
            assert((more == 1) == (q > 0));
        }
        let mut start = first;
        if sign != 0 {
            start -= 1;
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

/// Append one ASCII digit exactly when the whole decimal value fits.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r.is_some() == (48 <= c <= 57 && 10 * prefix + c - 48 <= u64::MAX),
        r.is_some() ==> r.unwrap() == 10 * prefix + c - 48,
))]
pub fn decimal_step(prefix: u64, c: u8) -> Option<u64> {
    let (_, parts) = generated_tokens::omega_digit_inputs([prefix, c as u64]);
    let (_, [ok, value]) = generated_tokens::omega_read_digit(parts);
    if ok == 0 { None } else { Some(value) }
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
    if s.is_empty() { return None; }
    let mut i = 0;
    let mut acc = 0u64;
    #[cfg(verus_keep_ghost)]
    proof! { vstd::assert_seqs_equal!(s@.subrange(0, s@.len() as int), s@); }
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            0 < s.len(), i <= s.len(),
            verus_proof_expr!(forall|v: u64| #[trigger] decimal_read(s@, 0, v as int)
                == decimal_read(s@.subrange(i as int, s@.len() as int), acc as int, v as int)),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((s.len() - i,));
        if i == s.len() { return Some(acc); }
        let byte = s[i];
        #[cfg(verus_keep_ghost)]
        proof! {
            let rest = s@.subrange(i as int, s@.len() as int);
            assert(rest[0] == byte);
            vstd::assert_seqs_equal!(rest.drop_first(), s@.subrange(i + 1, s@.len() as int));
        }
        acc = match decimal_step(acc, byte) {
            Some(n) => n,
            None => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert forall|v: u64| #[trigger] decimal_read(s@, 0, v as int) implies false by {
                        let rest = s@.subrange(i as int, s@.len() as int);
                        decimal_lower_bound(rest.drop_first(), 10 * acc + byte - 48, v as int);
                    }
                }
                return None;
            }
        };
        i += 1;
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
    ensures r.0 == argument_value(s@, binding),
        r.1 == (used || (width && names_width(s@, binding))),
))]
pub fn number_argument(s: &[u8], binding: Option<(&[u8], u64)>, width: bool, used: bool)
    -> (Option<u64>, bool)
{
    if let Some((name, n)) = binding {
        let (action, seen) = parameter(name_order(s, name) == 0, if width { 2 } else { 1 }, used);
        if action == 2 { return (Some(n), seen); }
    }
    let number = read_decimal(s);
    #[cfg(verus_keep_ghost)]
    proof! {
        if let Some(n) = number { assert(decimal_read(s@, 0, n as int)); }
    }
    (number, used)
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
}

pub(crate) struct Opening<'a> {
    pub name: &'a str,
    pub input: Inputs<'a>,
    pub open: u64,
    pub same: bool,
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
            &&& 1 <= s.params.len() == s.names.len() && h.input.symbols.valid()
            &&& input_type(s.output)
            &&& h.same == (s.params.len() == 1 && s.params[0] == s.output)
            &&& exists|from: Cursor<'a>, to: Cursor<'a>| {
                &&& suffix_of(*old(self),from) && from.position == old(self).position + 1
                &&& #[trigger] h.input.complete(from,to,binding,*types,initial)
                &&& to.tokens.len() > 0 && to.tokens[0].body == 33
                &&& suffix_of(to,*final(self)) && final(self).position == to.position + 1
            }
        },
    ))]
    pub(crate) fn opening(&mut self, types: &Symbols<Type>, binding: Option<(&[u8],u64)>,
        initial: bool) -> Result<Opening<'a>,HeaderError<'a>>
    {
        let name = match self.binder(binding) {
            Ok(n) => n,
            Err(e) => return Err(HeaderError::Signature(e)),
        };
        #[cfg(verus_keep_ghost)]
        let from = *self;
        let input = match self.read_inputs(types,binding,initial) {
            Ok(i) => i,
            Err(e) => return Err(HeaderError::Signature(e)),
        };
        let s = &input.sig;
        let first = s.params[0];
        let out = s.output;
        let [mark,open,_,_] = body_frame(0);
        let (_, [same]) = generated_body::omega_opening([
            s.params.len() as u64,first.reg as u64,first.slots as u64,first.bits as u64,
            out.reg as u64,out.slots as u64,out.bits as u64,
        ]);
        #[cfg(verus_keep_ghost)]
        let to = *self;
        if self.take(1,Slot::Body(mark)).is_err() { return Err(HeaderError::Body(mark)); }
        #[cfg(verus_keep_ghost)]
        proof! {
            type_suffix(*old(self),from,to);
            type_suffix(*old(self),to,*self);
            assert(input.complete(from,to,binding,*types,initial));
            assert((same == 1) == (s.params.len() == 1 && first == out));
            assert(to.tokens.len() > 0 && to.tokens[0].body == 33);
            assert(exists|a: Cursor<'a>, b: Cursor<'a>| {
                &&& suffix_of(*old(self),a) && a.position == old(self).position + 1
                &&& #[trigger] input.complete(a,b,binding,*types,initial)
                &&& b.tokens.len() > 0 && b.tokens[0].body == 33
                &&& suffix_of(b,*self) && self.position == b.position + 1
            }) by {
                assert(suffix_of(*old(self),from) && suffix_of(to,*self));
            }
        }
        let header = Opening { name, input, open, same: same == 1 };
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(header.input.complete(from,to,binding,*types,initial));
            assert(header.open == 12 && header.name == old(self).tokens[0].raw);
            assert(header.input.symbols.valid());
            assert(input_type(header.input.sig.output));
            assert(suffix_of(*old(self),*self) && marked_types(*self));
        }
        Ok(header)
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
                self.keys@.drop_last() == prior.keys@, self.values@.drop_last() == prior.values@,
                self.keys.len() == self.values.len() == params.len()+1,
                self.keys@.last()@ == name.spec_bytes(),
                self.values@.last().reg == ty.reg, self.values@.last().bits == ty.bits,
                self.values@.last().lanes.len() == 0,
            ensures self.formal_rows(names.push(name),params.push(ty),false),
        {
            let ps = params.push(ty);
            let ns = names.push(name);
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
                    assert(self.keys@[i]@ == name.spec_bytes());
                    assert(self.values@[i].lanes.len() == 0);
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

enum Field<'a> { Parameter(&'a str), Output(usize,usize) }

impl<'a> Cursor<'a> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires marked_types(*old(self)), prior <= 3,
        ensures
            r.is_err() ==> *old(self) == *final(self),
            r.is_ok() ==> suffix_of(*old(self), *final(self)) && marked_types(*final(self)),
            match r {
                Ok(Field::Parameter(name)) => field_start(old(self).tokens@,binding,prior,name)
                    && final(self).position == old(self).position + (if prior == 0 { 3int } else { 2 }),
                Ok(Field::Output(i,j)) => prior >= 2 && i == prior - 2 && j == i+1
                    && *old(self) == *final(self),
                _ => prior <= 1,
            },
    ))]
    fn field(&mut self, prior: u64, binding: Option<(&[u8],u64)>)
        -> Result<Field<'a>,SignatureError<'a>>
    {
        let ts = self.tokens;
        let [offset,second,span] = generated_decl::omega_window([prior]).1;
        let (i,j) = (offset as usize,second as usize);
        if span == 0 { return Ok(Field::Output(i,j)); }
        let marks = layout(0);
        let first = if ts.is_empty() { "" } else { ts[0].raw };
        let open = !ts.is_empty() && ts[0].operand == marks[0];
        let name = if i < ts.len() { ts[i].raw } else { "" };
        let id = if i < ts.len() {
            identifier(ts[i].kind, ts[i].operand, bound_spelling(name, binding))
        } else { 0 };
        let colon = j < ts.len() && ts[j].operand == marks[1];
        let (_, [op]) = generated_decl::omega_field([offset,open as u64,
            (i < ts.len()) as u64,id,colon as u64]);
        match op {
            0 => Err(SignatureError::Mark(marks[0], first)),
            1 => Err(SignatureError::Type(TypeError::Eof)),
            2 => Err(SignatureError::Shadow(name)),
            3 => Err(SignatureError::Identifier(name)),
            4 => Err(SignatureError::Mark(marks[1], if j < ts.len() { ts[j].raw } else { "" })),
            5 => {
                self.take(span as usize, Slot::Span).unwrap();
                #[cfg(verus_keep_ghost)]
                proof! { type_suffix(*old(self), *old(self), *self); }
                Ok(Field::Parameter(name))
            }
            _ => unreachable!(),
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

/// The cursor supplies the original token slice. The generated offsets
/// distinguish a slot count from a lane width even when both use a binder.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires !matches!(form, TypeForm::Alias | TypeForm::Invalid),
        ts.len() >= (if form == TypeForm::U64 { 1int } else if form == TypeForm::SizedRegister { 6 } else { 4 }),
    ensures type_result(form, type_arg(ts@, 2), type_arg(ts@, 4), binding, used, r),
))]
fn builtin_type(form: TypeForm, ts: &[Token<'_>], binding: Option<(&[u8], u64)>, used: bool)
    -> Result<(usize, Type, bool), TypeError>
{
    let [tag, span, len_at, width_at] = builtin(form);
    let reg = tag == 1;
    let length = if len_at == 0 { Some(1) } else {
        number_argument(ts[len_at as usize].raw.as_bytes(), binding, false, used).0
    };
    let (width, seen) = if width_at == 0 { (Some(64), used) } else {
        number_argument(ts[width_at as usize].raw.as_bytes(), binding, true, used)
    };
    let (Some(n), Some(w)) = (length, width) else { return Err(TypeError::Literal); };
    match storage(reg, n, w) {
        Some((slots, bits)) => Ok((span as usize, Type { reg, slots, bits }, seen)),
        None => Err(TypeError::Extent),
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn type_arg(ts: Seq<Token<'_>>, i: int) -> Seq<u8> {
        if 0 <= i < ts.len() { ts[i].raw.spec_bytes() } else { Seq::empty() }
    }

    pub open spec fn source_form(ts: Seq<Token<'_>>) -> TypeForm {
        parsed_form(type_arg(ts, 0), false,
            if ts.len() > 1 { ts[1].look.sep } else { 0 },
            if ts.len() > 3 { ts[3].look.sep } else { 0 },
            if ts.len() > 5 { ts[5].look.sep } else { 0 })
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
        if ts.is_empty() { return Err(TypeError::Eof); }
        let word = ts[0].raw;
        let form = type_form(word.as_bytes(), false,
            if ts.len() > 1 { ts[1].look.sep } else { 0 },
            if ts.len() > 3 { ts[3].look.sep } else { 0 },
            if ts.len() > 5 { ts[5].look.sep } else { 0 });
        let (span, item, seen) = match form {
            TypeForm::Invalid => return Err(TypeError::Malformed),
            TypeForm::Alias => {
                let same = match binding {
                    Some((key, _)) => name_order(word.as_bytes(), key) == 0,
                    None => false,
                };
                let shadow = parameter(same, 0, used).0 == 1;
                match identifier(ts[0].kind, ts[0].operand, shadow) {
                    1 => (1, TypeUse::Alias(word), used),
                    2 => return Err(TypeError::Shadow),
                    _ => return Err(TypeError::Identifier),
                }
            }
            _ => {
                let (span, ty, seen) = builtin_type(form, ts, binding, used)?;
                (span, TypeUse::Builtin(ty), seen)
            }
        };
        self.take(span, Slot::Span).unwrap();
        Ok((item, seen))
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
            let field = self.field(prior,binding)?;
            #[cfg(verus_keep_ghost)]
            let start = *self;
            let (ty,seen) = self.resolved_type(types,binding,used)?;
            #[cfg(verus_keep_ghost)]
            let tail = *self;
            #[cfg(verus_keep_ghost)]
            proof! {
                type_suffix(*old(self),before,start);
                type_suffix(*old(self),start,tail);
            }
            match field {
                Field::Parameter(name) => {
                    let fresh = table.formal(&mut names,&mut params,name,ty);
                    let action = self.after_parameter(fresh);
                    if action == 4 { return Err(SignatureError::Duplicate); }
                    if action == 0 { return Err(SignatureError::Continuation); }
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        type_suffix(*old(self),tail,*self);
                        assert(signature_prefix(*old(self),*self,binding,types,initial,seen,names@,params@,action)) by {
                            extend_signature(*old(self),before,start,tail,*self,binding,*types,
                                initial,used,seen,names@.drop_last(),params@.drop_last(),name,ty,prior,action);
                            assert(ext_equal(names@,names@.drop_last().push(name)));
                            assert(ext_equal(params@,params@.drop_last().push(ty)));
                        }
                    }
                    used = seen;
                    prior = action;
                }
                Field::Output(at,open) => {
                    let pair = at != 0;
                    let given = match self.after_result(at,open) {
                        Ok(given) => given,
                        Err((mark,i)) => return Err(SignatureError::Mark(mark,
                            if i < self.tokens.len() { self.tokens[i].raw } else { "" })),
                    };
                    #[cfg(verus_keep_ghost)]
                    proof! { type_suffix(*old(self),tail,*self); }
                    let sig = Signature { names, params, output: ty, pair, given, used: seen };
                    #[cfg(verus_keep_ghost)]
                    proof! {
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
    pub(crate) fn read_inputs(&mut self, types: &Symbols<Type>, binding: Option<(&[u8],u64)>, initial: bool)
        -> Result<Inputs<'a>,SignatureError<'a>>
    {
        let mut symbols = symbols();
        let sig = self.read_signature(types,&mut symbols,binding,initial)?;
        #[cfg(verus_keep_ghost)]
        let split = *self;
        #[cfg(verus_keep_ghost)]
        let prior: Ghost<Symbols<Value>> = verus_exec_expr!(Ghost(symbols));
        let mut witness = Vec::new();
        let mut implicit = Vec::new();
        let count = match self.bind_inputs(&sig.params,&sig.names,sig.given,binding,
            &mut symbols.values,&mut witness,&mut implicit) {
            Ok(n) => n,
            Err((i,e)) => {
                let name = if i < sig.names.len() { sig.names[i] } else { "" };
                return Err(SignatureError::Witness(name,e));
            }
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            type_suffix(*old(self),split,*self);
            assert(sig.complete(*old(self),split,binding,*types,initial));
            symbols.same_index(prior@);
            assert forall|i:int| 0 <= i < sig.params@.len() implies input_type(#[trigger] sig.params@[i])
                && symbols.keys@[i]@ == sig.names@[i].spec_bytes()
                && input_row(sig.params@,i,symbols.values@[i],true) by {
                assert(input_row(sig.params@,i,symbols.values@[i],true));
            }
            assert(symbols.formal_rows(sig.names@,sig.params@,true));
            assert(input_type(sig.output));
            assert(input_list(split,*self,sig.names@,sig.params@,sig.given,binding,witness@,implicit@));
        }
        let inputs = Inputs { sig, symbols, count, witness, implicit };
        #[cfg(verus_keep_ghost)]
        proof! {
            let s = inputs.sig;
            assert(s.complete(*old(self),split,binding,*types,initial));
            assert(input_list(split,*self,s.names@,s.params@,s.given,binding,inputs.witness@,inputs.implicit@));
            assert(!s.given ==> split.position == self.position && split.tokens@ == self.tokens@);
            assert(inputs.complete(*old(self),*self,binding,*types,initial));
        }
        Ok(inputs)
    }
}

//! Source bytes to ordered tokens. The linked control module commits each scanned span.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;
#[path = "generated_scanner.rs"]
pub(crate) mod generated_scanner;
#[path = "generated_vocabulary.rs"]
pub(crate) mod generated_vocabulary;
use super::generated_text;
use super::generated_control;
#[path = "generated_tokens.rs"]
pub(crate) mod generated_tokens;
pub use self::generated_tokens::omega_ascii_run;
#[cfg(test)]
pub use self::generated_tokens::{omega_action, omega_advance, omega_compound, omega_kind, omega_scan};
#[cfg(test)]
pub use self::generated_scanner::{omega_span, omega_block, omega_deliver};

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == (if i < word.len() { word@[i as int] as int } else { 0int }),
))]
pub(crate) fn decl_byte(word: &[u8], i: usize) -> u64 {
    match super::source_item(word,i,false) { Some(b) => *b as u64, None => 0 }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        1 <= raw.len() <= 9 ==> 7 <= r <= 1083 &&
            r == raw@[0] + 3 * raw@[raw.len() - 1] + 7 * raw.len(),
        raw.len() == 0 || raw.len() > 9 ==> r == 0,
))]
pub fn word_slot(raw: &[u8]) -> usize {
    generated_vocabulary::omega_word_slot([
        raw.len() as u64, decl_byte(raw, 0), decl_byte(raw, raw.len().saturating_sub(1)),
    ]).1[0] as usize
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == (1 <= raw.len() <= 9 && raw@ == word@),
))]
pub fn word_match(raw: &[u8], word: &[u8]) -> bool {
    let (_, [exact]) = generated_vocabulary::omega_word_match([
        raw.len() as u64, decl_byte(raw, 0), decl_byte(raw, 1), decl_byte(raw, 2),
        decl_byte(raw, 3), decl_byte(raw, 4), decl_byte(raw, 5),
        decl_byte(raw, 6), decl_byte(raw, 7), decl_byte(raw, 8),
        word.len() as u64, decl_byte(word, 0), decl_byte(word, 1), decl_byte(word, 2),
        decl_byte(word, 3), decl_byte(word, 4), decl_byte(word, 5),
        decl_byte(word, 6), decl_byte(word, 7), decl_byte(word, 8),
    ]);
    #[cfg(verus_keep_ghost)]
    proof! {
        if exact == 1 {
            assert forall|i: int| 0 <= i < raw.len() implies
                #[trigger] raw@[i] == word@[i] by {
                assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4 ||
                    i == 5 || i == 6 || i == 7 || i == 8);
            }
            vstd::assert_seqs_equal!(raw@, word@);
        }
    }
    exact == 1
}

/// The generated stream selects the fragment, ordinal and word boundary.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires g <= 3, i <= 128, 1 <= n <= 34, len <= 9,
    ensures g <= r[0] <= g + 1, r[1] <= 128, 1 <= r[2] <= 35,
        r[6] <= 3, r[6] != 0 ==> r[2] <= 34,
        r[6] >= 2 ==> n <= 33 && r[5] == 0,
        r[6] == 2 ==> r[0] <= 3,
        r[6] == 2 && r[0] > g ==> (g == 0 && n == 20 || g == 1 || g == 2 && n == 33),
        r[6] == 3 ==> g == 3 && n == 3 && r[0] == 4,
        (r[6] == 1) == (n <= 33 && r[5] != 0 && len < 9),
        r[0] == g ==> r[1] == i + 1,
        r[0] != g ==> r[1] == 0 && r[5] == 0,
        r[3] == (if g == 0 { 0int } else if g == 3 { 2 } else { 1 }),
        r[4] == n, r[5] <= 255,
        r[2] == (if r[0] > g && g != 1 { 1int } else if r[5] == 0 { n+1 } else { n as int }),
))]
fn dictionary_step(g: u64, i: u64, n: u64, len: usize) -> [u64; 7] {
    let (_, [c]) = generated_vocabulary::omega_spelling([g, i]);
    generated_vocabulary::omega_dictionary([g, i, n, c, len as u64]).1
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_some() ==> r.unwrap().valid() && r.unwrap().filled(4, 1),
))]
pub fn grammar() -> Option<Vocabulary> {
    let mut words = vocabulary(57);
    let mut buf = Vec::new();
    let (mut g, mut i, mut n) = (0, 0, 1);
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            g <= 3, i <= 128, 1 <= n, n <= 34, buf.len() <= 9,
            verus_proof_expr!(words.valid()),
            verus_proof_expr!(words.filled(g as int, n as int)),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((4 - g, 128 - i));
        let [group, at, next, table, pos, byte, action] = dictionary_step(g, i, n, buf.len());
        match action {
            1 => buf.push(byte as u8),
            2 | 3 => {
                if !words.register(&buf, table as usize, pos as usize) { return None; }
                #[cfg(verus_keep_ghost)]
                proof! { assert(words.filled(group as int, next as int)); }
                if action == 3 { return Some(words); }
                buf.clear();
            }
            _ => return None,
        }
        g = group;
        i = at;
        n = next;
    }
}

const WORD_SLOTS: usize = 1084;

pub struct Vocabulary {
    slots: [u8; WORD_SLOTS],
    entries: Vec<(Vec<u8>, [u8; 3])>,
    reverse: [u8; 102],
}

#[cfg(verus_keep_ghost)]
verus! {
    impl Vocabulary {
        // Positions preceding ordinal n in fragment g, including completed tables.
        pub closed spec fn filled(&self, g: int, n: int) -> bool {
            forall|t: int, k: int| 0 <= t < 3 && 1 <= k <=
                (if t == 0 { if g == 0 { n-1 } else { 20 } }
                else if t == 1 { if g == 0 { 0 } else if g <= 2 { n-1 } else { 33 } }
                else { if g <= 2 { 0 } else if g == 3 { n-1 } else { 3 } }) ==>
                (#[trigger] self.spelling(34*t+k)).len() > 0
        }

        pub closed spec fn valid(&self) -> bool {
            &&& 1 <= self.entries.len() <= 256
            &&& self.slots[0] == 0
            &&& self.entries@[0].0.len() == 0
            &&& self.entries@[0].1[0] == 0 && self.entries@[0].1[1] == 0 && self.entries@[0].1[2] == 0
            &&& forall|j: int| 0 <= j < 102 ==> (#[trigger] self.reverse[j]) < self.entries.len()
            &&& forall|t: int, p: int| 0 <= t < 3 && 0 <= p < 34 &&
                (#[trigger] self.reverse[34*t+p]) != 0 ==>
                p > 0 && 1 <= self.spelling(34*t+p).len() <= 9 && self.marks(self.spelling(34*t+p))[t] == p
            &&& forall|i: int| 0 <= i < 1084 ==> (#[trigger] self.slots[i]) < self.entries.len()
            &&& forall|i: int| 0 <= i < self.entries.len() ==> {
                let m = (#[trigger] self.entries@[i]).1;
                m[0] <= 20 && m[1] <= 33 && m[2] <= 3
            }
        }

        pub closed spec fn spelling(&self, k: int) -> Seq<u8> {
            self.entries@[self.reverse[k] as int].0@
        }

        pub closed spec fn marks(&self, raw: Seq<u8>) -> [u64; 3] {
            let slot = if 1 <= raw.len() <= 9 {
                raw[0] + 3 * raw[raw.len()-1] + 7 * raw.len()
            } else { 0int };
            let id = self.slots[slot];
            let (word, m) = self.entries@[id as int];
            if id != 0 && 1 <= raw.len() <= 9 && raw == word@ {
                [m[0] as u64, m[1] as u64, m[2] as u64]
            } else { [0u64,0,0] }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.valid(), forall|raw: Seq<u8>| #[trigger] r.marks(raw) == [0u64,0,0],
))]
pub fn vocabulary(capacity: usize) -> Vocabulary {
    let mut entries = Vec::with_capacity(capacity);
    entries.push((Vec::new(), [0u8; 3]));
    Vocabulary { slots: [0; WORD_SLOTS], entries, reverse: [0; 102] }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r < 102, table < 3 && pos <= 33 ==> r == table*34 + pos,
))]
fn address(table: usize, pos: usize) -> usize {
    generated_vocabulary::omega_address([table as u64, pos as u64]).1[0] as usize
}

impl Vocabulary {

    #[cfg_attr(verus_keep_ghost, verus_spec(ok =>
        requires old(self).valid(),
        ensures
            final(self).valid(),
            !ok ==> *final(self) == *old(self),
            ok ==> raw.len() > 0 && table < 3 && 0 < pos <= 33 &&
                final(self).marks(raw@)[table as int] == pos &&
                final(self).spelling(table*34 + pos) == raw@,
            ok ==> forall|j:int| 0 <= j < 102 && j != table*34 + pos ==>
                #[trigger] final(self).spelling(j) == old(self).spelling(j),
            ok ==> forall|k: int| 0 <= k < 3 && k != table ==>
                #[trigger] final(self).marks(raw@)[k] == old(self).marks(raw@)[k],
    ))]
    pub fn register(&mut self, raw: &[u8], table: usize, pos: usize) -> bool {
        let slot = word_slot(raw);
        let id = self.slots[slot] as usize;
        let current = self.entries[id].1;
        let exact = word_match(raw, &self.entries[id].0);
        let (_, [ok, a, b, c]) = generated_vocabulary::omega_register([
            table as u64, pos as u64, current[0] as u64, current[1] as u64, current[2] as u64,
        ]);
        let index = address(table, pos);
        let (_, [action, target]) = generated_vocabulary::omega_install([
            slot as u64, id as u64, self.entries.len() as u64, exact as u64, ok,
            self.reverse[index] as u64,
        ]);
        if action == 0 { return false; }
        let marks = [a as u8, b as u8, c as u8];
        let key = target as usize;
        if action == 1 {
            let mut word = Vec::new();
            word.extend_from_slice(raw);
            self.entries.push((word, marks));
            self.slots[slot] = key as u8;
        } else {
            self.entries[id].1 = marks;
        }
        self.reverse[index] = key as u8;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(old(self).marks(raw@)[table as int] == 0);
            assert(self.slots[slot as int] == key);
            assert(self.entries@[key as int].0@ == raw@);
            assert(self.entries@[key as int].1[table as int] == pos);
            assert(self.spelling(index as int) == raw@);
            assert(self.marks(raw@)[table as int] == pos);
            assert forall|t: int, p: int| 0 <= t < 3 && 0 <= p < 34 &&
                (#[trigger] self.reverse[34*t+p]) != 0 implies
                p > 0 && 1 <= self.spelling(34*t+p).len() <= 9 && self.marks(self.spelling(34*t+p))[t] == p by {
                let k = 34*t+p;
                if k != index {
                    let prev = old(self).spelling(k);
                    assert(old(self).reverse[k] != 0);
                    assert(old(self).marks(prev)[t] == p);
                    assert(self.spelling(k) == prev);
                    if prev == raw@ {
                        assert(t != table);
                    } else {
                        assert(self.marks(prev) == old(self).marks(prev));
                    }
                }
            }
        }
        true
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.valid(), table < 3, pos <= 33,
        ensures r@ == self.spelling(table*34 + pos),
            r.len() > 0 ==> self.marks(r@)[table as int] == pos,
    ))]
    pub fn word(&self, table: usize, pos: usize) -> &[u8] {
        let id = self.reverse[address(table, pos)];
        #[cfg(verus_keep_ghost)]
        proof! {
            let k = 34 * (table as int) + pos;
            assert(self.reverse[k] == id);
            if id != 0 {
                assert(self.marks(self.spelling(k))[table as int] == pos);
            }
        }
        &self.entries[id as usize].0
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.valid(),
        ensures r == self.marks(raw@), r[0] <= 20, r[1] <= 33, r[2] <= 3,
    ))]
    pub fn recognize(&self, raw: &[u8]) -> [u64; 3] {
        let id = self.slots[word_slot(raw)];
        let m = self.entries[id as usize].1;
        let hit = word_match(raw, &self.entries[id as usize].0);
        generated_vocabulary::omega_recognize([hit as u64, m[0] as u64, m[1] as u64, m[2] as u64]).1
    }
}

// Parser cursors share the original source slices collected by lex.
pub struct Token<'a> {
    pub raw: &'a str,
    pub decoded: Option<Vec<u8>>,
    pub operand: u64,
    pub body: u64,
    pub kind: u64,
    pub header: u64,
}

/// A final word flush consumes no byte. A final comment is already complete.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires mode <= 2,
    ensures r <= 2,
        (r == 0) == (size > 65535 || pos > size),
        (r == 1) == (pos <= size <= 65535 && (pos < size || mode == 1)),
        (r == 2) == (pos == size && size <= 65535 && mode != 1),
))]
pub fn cursor(size: usize, pos: usize, mode: u64) -> u64 {
    generated_tokens::omega_cursor([size as u64, pos as u64, mode]).1[0]
}

// For a fixed byte cursor the only possible handoffs are batch -> word
// -> ordinary scan -> quoted byte. A text continuation consumes a byte.
#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn scan_rank(mode: u64, phase: u64) -> int {
        if phase >= 2 { 0 } else if phase == 1 { 3 } else if mode == 1 { 2 } else { 1 }
    }

    pub open spec fn unicode_blank(c: u64) -> bool {
        c == 133 || c == 160 || c == 5760 || 8192 <= c <= 8202 ||
        c == 8232 || c == 8233 || c == 8239 || c == 8287 || c == 12288
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires x[0] <= 2, x[1] <= 255, x[2] <= 255, x[3] <= 255, x[4] <= 4294967295,
        x[1] < 128 ==> x[4] < 128,
        1 <= x[5] <= 4, x[6] <= size <= 65535, x[7] <= 65535, x[8] <= 4096,
    ensures r[0] <= 2, r[3] <= 4 || r[3] == 7,
        (r[3] == 7) == (x[6] == size && x[0] != 1), x[6] <= r[1] <= x[6] + 4,
        r[2] == (if x[0] == 0 && r[3] != 7 { x[6] } else { x[7] }),
        (r[3] == 4) == (x[6] < size && x[0] == 0 && x[8] == 4096 && !unicode_blank(x[4])
            && !(9 <= x[1] <= 13) && x[1] != 32 && !(x[1] == 47 && x[2] == 47)),
        (r[3] == 3) == (x[6] < size && x[0] == 0 && x[1] == 34 && x[8] < 4096),
        r[3] == 3 || r[3] == 2 ==> r[0] == 0,
        x[0] != 1 && (r[3] == 2 || (r[0] == 1 && r[3] == 1)) ==> x[8] < 4096,
        x[0] == 1 && x[1] == 0 ==> r[0] == 0 && r[1] == x[6] && r[3] == 2,
))]
fn scan_window(size: usize, x: [u64; 9]) -> [u64; 4] {
    generated_tokens::omega_window([
        x[0],x[1],x[2],x[3],x[4],x[5],x[6],x[7],x[8],size as u64,
    ]).1
}


/// A delimiter can remain at the cursor only after delivering a word.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires x[0] <= 2, x[1] <= 255, x[2] <= 255, x[3] <= 255, x[4] <= 4294967295,
        x[1] < 128 ==> x[4] < 128,
        1 <= x[5] <= 4, x[7] <= x[6] <= size <= 65535, x[8] <= 4096,
        x[0] == 1 ==> x[7] < x[6] && x[8] < 4096, depth <= 64,
    ensures r[0] <= 2, r[3] <= 7,
        (r[3] == 7) == (x[6] == size && x[0] != 1),
        r[4] == (if r[3] == 1 && r[1] + 8 <= size { 1int } else if r[3] == 3 { 2 } else { 0 }),
        1 <= r[3] <= 3 ==> r[1] <= size && r[5] <= 64 &&
            (x[6] < r[1] || (r[1] == x[6] && scan_rank(r[0], r[4]) < scan_rank(x[0], 0))),
        r[3] != 2 && r[3] != 6 ==> r[5] == depth,
        r[3] == 2 ==> r[5] == (if r[1] == x[6] { depth as int }
            else if x[1] == 40 || x[1] == 91 { depth + 1 }
            else if (x[1] == 41 || x[1] == 93) && depth > 0 { depth - 1 } else { depth as int }),
        r[3] == 6 ==> r[1] > x[6] && depth == 64 && (x[1] == 40 || x[1] == 91),
        r[2] == (if x[0] == 0 && r[3] != 7 { x[6] } else { x[7] }),
        r[3] == 1 ==> r[2] <= x[6] < r[1] <= size && (r[0] == 1 ==> x[8] < 4096),
        r[3] == 2 ==> r[2] < r[1] <= size && x[6] <= r[1] && x[8] < 4096 && r[0] == 0,
        r[3] == 2 && x[6] == r[1] ==> x[0] == 1 && r[0] == 0,
        r[3] == 3 ==> r[0] == 0 && r[2] == r[1] == x[6] && x[1] == 34 && x[8] < 4096,
        r[3] == 4 ==> x[8] == 4096,
        r[3] == 0 ==> r[1] == x[6],
        x[0] == 1 && x[1] == 0 ==> r[0] == 0 && r[1] == x[6] && r[3] == 2,
))]
pub fn scanner_step(size: usize, x: [u64; 9], depth: u64) -> [u64; 6] {
    let [mode, end, start, event] = scan_window(size, x);
    generated_scanner::omega_deliver([
        mode, end, start, event, x[0], x[6], size as u64, depth, x[1],
    ]).1
}

/// Even an empty ASCII prefix returns to a single window at the same byte.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires mode <= 2, start <= pos, pos + 8 <= size <= 65535, depth <= 64,
    ensures r[0] == mode, r[2] == start, r[3] == 1, r[5] == depth,
        pos <= r[1] <= pos + 8, r[1] <= size,
        r[4] == (if r[1] == pos + 8 && r[1]+8 <= size { 1int } else { 0 }),
        r[1] == pos ==> scan_rank(r[0], r[4]) < scan_rank(mode, 1),
))]
pub fn scanner_block(size: usize, pos: usize, start: usize, mode: u64, b: [u8; 8], depth: u64) -> [u64; 6] {
    let (_, [len]) = omega_ascii_run([mode, b[0] as u64, b[1] as u64, b[2] as u64, b[3] as u64,
        b[4] as u64, b[5] as u64, b[6] as u64, b[7] as u64]);
    generated_scanner::omega_block([mode, pos as u64, start as u64, len, size as u64, depth]).1
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires action <= 65,
    ensures r == (if action == 65 { None } else { Some(action) }),
))]
pub(crate) fn checked_depth(action: u64) -> Option<u64> {
    match action {
        65 => None,
        _ => Some(action),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires state <= 8,
    ensures r[0] <= 7, r[1] <= 5, c == 0 ==> r[1] == 0,
        (r[1] == 1) == (state == 0 && c == 34),
        state == 8 ==> r[0] == 0 && r[1] == (if c == 34 { 3int } else { 0 }),
        state == 6 ==> r[0] == 7 && r[1] == (if c == 92 { 3int } else { 0 }),
        state == 7 ==> r[0] == 2 && r[1] == (if c == 117 { 3int } else { 0 }),
        r[1] == 2 ==> 1 <= r[2] <= 255,
        (r[1] == 4 || r[1] == 5) == (2 <= state <= 5 &&
            (48 <= c <= 57 || 65 <= c <= 70 || 97 <= c <= 102)),
        r[1] == 4 || r[1] == 5 ==> r[2] <= 15 && (r[1] == 5) == (state == 5),
        r[1] == 4 ==> r[0] == state + 1,
))]
pub fn text_step(state: u64, c: u8) -> [u64; 3] {
    generated_text::omega_text_step([state, c as u64]).1
}

#[cfg(verus_keep_ghost)]
verus! {
    // Constraints on the first character only. Later bytes may start the
    // next character or be zero padding at the end of the source.
    pub open spec fn utf8_window(b: [u8; 4]) -> bool {
        b[0] < 128 || (
            194 <= b[0] <= 244 && 128 <= b[1] <= 191
            && (b[0] >= 224 ==> 128 <= b[2] <= 191)
            && (b[0] >= 240 ==> 128 <= b[3] <= 191)
            && (b[0] == 224 ==> b[1] >= 160)
            && (b[0] == 237 ==> b[1] < 160)
            && (b[0] == 240 ==> b[1] >= 144)
            && (b[0] == 244 ==> b[1] < 144)
        )
    }

    pub open spec fn unicode_scalar(c: int) -> bool {
        0 <= c <= 0x10ffff && !(0xd800 <= c <= 0xdfff)
    }

    // Radix weights and byte offsets define both directions independently
    // of the generated additions and choice of width.
    pub open spec fn utf8_value(b: [u8; 4], c: int, n: int) -> bool {
        unicode_scalar(c) && utf8_window(b) && (
            (n == 1 && c < 128 && c == b[0])
            || (n == 2 && 128 <= c < 2048 && 194 <= b[0] <= 223
                && c == (b[0]-192)*64 + (b[1]-128))
            || (n == 3 && 2048 <= c < 65536 && 224 <= b[0] <= 239
                && c == (b[0]-224)*4096 + (b[1]-128)*64 + (b[2]-128))
            || (n == 4 && 65536 <= c && 240 <= b[0] <= 244
                && c == (b[0]-240)*262144 + (b[1]-128)*4096 + (b[2]-128)*64 + (b[3]-128))
        )
    }
}

/// Width is bounded even before establishing a UTF-8 character boundary.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures 1 <= r.1 <= 4, bytes[0] < 128 ==> r.0 == bytes[0],
        utf8_window(bytes) ==> utf8_value(bytes, r.0 as int, r.1 as int),
))]
pub fn source_scalar(bytes: [u8; 4]) -> (u32, u64) {
    let (_, [lead, b, c, d]) = generated_text::omega_payload([
        bytes[0] as u64, bytes[1] as u64, bytes[2] as u64, bytes[3] as u64,
    ]);
    let (_, [c, width]) = generated_text::omega_source_scalar([bytes[0] as u64, lead, b, c, d]);
    (c as u32, width)
}

#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_some() == unicode_scalar(c as int),
        r.is_some() ==> utf8_value(r.unwrap().0, c as int, r.unwrap().1 as int),
        r.is_some() ==> forall|i: int| r.unwrap().1 <= i < 4 ==> r.unwrap().0[i] == 0,
))]
pub fn scalar_bytes(c: u64) -> Option<([u8; 4], usize)> {
    let (_, [width, a, b, d, top]) = generated_text::omega_encoding([c]);
    let (_, [b0, b1, b2, b3]) = generated_text::omega_scalar_bytes([
        c, width, c % a, c / a % a, c / b % a, c / d % top,
    ]);
    #[cfg(verus_keep_ghost)]
    proof! {
        // Recompose the base-64 payload before reasoning about UTF-8 tags.
        let v = c as int;
        assert(v == 64 * (v / 64) + v % 64);
        assert(v / 64 == 64 * (v / 4096) + v / 64 % 64);
        assert(v / 4096 == 64 * (v / 262144) + v / 4096 % 64);
        let bytes = [b0 as u8,b1 as u8,b2 as u8,b3 as u8];
        assert((width != 0) == unicode_scalar(v));
        if width == 4 {
            assert(65536 <= v <= 1114111);
            assert(v / 262144 % 8 == v / 262144);
            assert(b0 == 240 + v / 262144);
            assert(b1 == 128 + v / 4096 % 64 && b2 == 128 + v / 64 % 64 && b3 == 128 + v % 64);
            assert(v == (b0-240)*262144 + (b1-128)*4096 + (b2-128)*64 + (b3-128));
            assert(b0 == 240 ==> b1 >= 144);
            assert(b0 == 244 ==> b1 < 144);
            assert(utf8_value(bytes,v,4));
        } else if width == 3 {
            assert(2048 <= v < 65536);
            assert(v / 4096 % 64 == v / 4096);
            assert(b0 == 224 + v / 4096);
            assert(b1 == 128 + v / 64 % 64 && b2 == 128 + v % 64 && b3 == 0);
            assert(v == (b0-224)*4096 + (b1-128)*64 + (b2-128));
            assert(b0 == 224 ==> b1 >= 160);
            assert(b0 == 237 ==> b1 < 160);
            assert(utf8_value(bytes,v,3));
        } else if width == 2 {
            assert(128 <= v < 2048);
            assert(v / 64 % 64 == v / 64);
            assert(b0 == 192 + v / 64);
            assert(b1 == 128 + v % 64 && b2 == 0 && b3 == 0);
            assert(v == (b0-192)*64 + (b1-128));
            assert(utf8_value(bytes,v,2));
        } else if width == 1 {
            assert(b0 == v && b1 == 0 && b2 == 0 && b3 == 0);
            assert(utf8_value(bytes,v,1));
        } else {
            assert(width == 0);
        }
    }
    if width == 0 { None } else { Some(([b0 as u8, b1 as u8, b2 as u8, b3 as u8], width as usize)) }
}

/// Invalid, scalar, pending high surrogate, or embedded zero.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires high <= 65535, u <= 65535,
    ensures r.0 <= 3, r.1 <= 6, r.2 <= 65535,
        (r.0 == 2) == (high == 0 && 55296 <= u <= 56319),
        (r.0 == 3) == (high == 0 && u == 0),
        (r.0 == 1) == ((high == 0 && u > 0 && !(55296 <= u <= 57343)) ||
            (55296 <= high <= 56319 && 56320 <= u <= 57343)),
        r.0 == 2 ==> r.1 == 6 && r.2 == u,
        r.0 == 1 ==> r.1 == 0 && r.2 == 0 && 1 <= r.3 <= 1114111 &&
            r.3 == (if high == 0 { u as int } else { 65536 + (high-55296)*1024 + (u-56320) }),
))]
pub fn finish_unit(high: u64, u: u64) -> (u64, u64, u64, u64) {
    let (_, [hi]) = generated_text::omega_high_part([high]);
    let (_, [lo]) = generated_text::omega_low_part([u]);
    let (_, [event, state, pending, value]) =
        generated_text::omega_finish([high, u, hi, lo]);
    (event, state, pending, value)
}

/// Feed one byte, including the zero sentinel. The prefix never includes
/// a completed unit, even when a second surrogate must immediately follow.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires state <= 8, high <= 65535, prefix <= 4095,
        state == 2 ==> prefix == 0, state == 3 ==> prefix <= 15, state == 4 ==> prefix <= 255,
    ensures r[0] <= 7, r[1] <= 65535, r[2] <= 4095, r[3] <= 5,
        r[0] == 2 ==> r[2] == 0, r[0] == 3 ==> r[2] <= 15, r[0] == 4 ==> r[2] <= 255,
        c == 0 ==> r[3] == 0, (r[3] == 1) == (state == 0 && c == 34),
        state == 8 ==> r[3] == (if c == 34 { 3int } else { 0 }),
        r[3] == 2 ==> 1 <= r[4] <= 255,
        r[3] == 4 ==> 1 <= r[4] <= 1114111 && !(55296 <= r[4] <= 57343),
        r[3] == 5 ==> state == 5 && high == 0 && prefix == 0,
))]
pub fn decode_byte(state: u64, high: u64, prefix: u64, c: u8) -> [u64; 5] {
    let [next, event, value] = text_step(state, c);
    let (_, [unit]) = generated_text::omega_partial([event, prefix, value]);
    let (action, mode, pending, scalar) = finish_unit(high, unit);
    generated_scanner::omega_decode([event, next, high, unit, value, action, mode, pending, scalar]).1
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires event <= 5, used <= 128, 2 <= phase <= 3, next <= 7,
        event == 2 ==> 1 <= value <= 255, event == 4 ==> unicode_scalar(value as int),
    ensures ({
        let width = if event == 2 { 1int } else if event != 4 { 0 }
            else if value < 128 { 1 } else if value < 2048 { 2 }
            else if value < 65536 { 3 } else { 4 };
        let action = if event == 0 || event == 5 { event as int }
            else if event == 1 { if phase == 2 { 1 } else { 7 } }
            else if used + width > 128 { 6 } else { 2 };
        r.0[0] == action && r.0[1] == (
            if (action == 1 || action == 2 || action == 7) && pos < u64::MAX { pos + 1 } else { pos as int }
        )
            && r.0[2] == (if event == 1 { 8int } else { next as int })
            && r.0[3] == (if action == 2 { width } else { 0int })
            && (event == 2 ==> r.1[0] == value)
            && (event == 4 ==> utf8_value(r.1, value as int, width))
    }),
))]
fn quote_write(event: u64, value: u64, used: usize, phase: u64, next: u64, pos: usize)
    -> ([u64; 4], [u8; 4])
{
    let (b, width) = match scalar_bytes(value) {
        Some(pair) => pair,
        None => ([0; 4], 0),
    };
    let (_, [action, end, decoder, count, a, b, c, d]) = generated_scanner::omega_output([
        event, used as u64, width as u64, phase, next, value % 256,
        b[0] as u64, b[1] as u64, b[2] as u64, b[3] as u64, pos as u64,
    ]);
    ([action, end, decoder, count], [a as u8, b as u8, c as u8, d as u8])
}

/// One quoted input byte. Only a continuing step can append to the buffer.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires state <= 8, high <= 65535, prefix <= 4095,
        state == 2 ==> prefix == 0, state == 3 ==> prefix <= 15, state == 4 ==> prefix <= 255,
        used <= 128, 2 <= phase <= 3, pos >= size ==> c == 0,
    ensures
        r.0[0] <= 2 || 5 <= r.0[0] <= 7,
        state == 8 && r.0[0] == 2 ==> c == 34 && r.0[5] == 0,
        c == 0 ==> r.0[0] == 0,
        (r.0[0] == 1) == (state == 0 && c == 34 && phase == 2),
        (r.0[0] == 7) == (state == 0 && c == 34 && phase == 3),
        r.0[0] == 1 || r.0[0] == 2 || r.0[0] == 7 ==> pos < r.0[1] <= size && r.0[1] == pos + 1,
        r.0[0] == 0 || r.0[0] == 5 || r.0[0] == 6 ==> r.0[1] == pos,
        r.0[0] != 2 ==> r.0[5] == 0,
        r.0[5] <= 4, used + r.0[5] <= 128,
        r.0[0] == 2 ==> r.0[2] <= 7 && r.0[3] <= 65535 && r.0[4] <= 4095
            && (r.0[2] == 2 ==> r.0[4] == 0) && (r.0[2] == 3 ==> r.0[4] <= 15)
            && (r.0[2] == 4 ==> r.0[4] <= 255),
))]
pub fn quote_step(state: u64, high: u64, prefix: u64, c: u8, used: usize, phase: u64,
                  pos: usize, size: usize) -> ([u64; 6], [u8; 4]) {
    let _ = size;
    let [next, pending, digits, event, value] = decode_byte(state, high, prefix, c);
    let ([action, end, decoder, count], bytes) = quote_write(event, value, used, phase, next, pos);
    ([action, end, decoder, pending, digits, count], bytes)
}

pub enum ScanError {
    Source,
    Tokens(usize),
    Span(usize),
    Depth(usize),
    Symbol(usize, u32),
    Text(usize),
    Zero(usize),
    Full(usize),
}

/// The standalone entry may be outside the source limit or past EOF.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires phase == 2 || phase == 3,
    ensures match r {
        Ok((end, bytes)) => start + 2 <= end <= src.len() && src[start as int] == 34
            && src[end - 1] == 34 && bytes.len() <= 128,
        Err(ScanError::Text(at)) | Err(ScanError::Zero(at)) | Err(ScanError::Full(at)) => at == start,
        _ => false,
    },
))]
pub fn read_quote(src: &[u8], start: usize, phase: u64) -> Result<(usize, Vec<u8>), ScanError> {
    match scan_one(src, start, 0, 0, phase)? {
        Some(Lexeme { end, decoded: Some(bytes), .. }) => Ok((end, bytes)),
        _ => unreachable!("quoted scan has one decoded result"),
    }
}

pub struct Lexeme {
    pub start: usize,
    pub end: usize,
    pub depth: u64,
    pub decoded: Option<Vec<u8>>,
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires phase <= 3, event <= 7,
    ensures r[0] == if phase >= 2 {
        match event { 2 => 0u64, 1 | 7 => 2, 5 => 9, 6 => 10, _ => 8 }
    } else {
        match event { 1 | 3 => 0u64, 2 => 1, 7 => 3, 0 => 7, _ => event }
    },
    r[1] == if phase >= 2 { origin as u64 } else if event == 0 { pos as u64 } else { row[2] },
    r[2] == row[1], r[3] == if phase >= 2 { origin as u64 } else { row[2] },
    r[4] == if phase >= 2 { mode } else { row[0] },
    r[5] == if phase >= 2 { phase } else { row[4] },
    r[6] == if phase >= 2 { row[2] } else { 8 },
    r[7] == if phase >= 2 { row[3] } else { 0 },
    r[8] == if phase >= 2 { row[4] } else { 0 },
    r[9] == if phase >= 2 { row[5] } else { 0 },
    r[10] == if phase >= 2 { depth } else { row[5] },
))]
fn scan_commit(mode: u64, phase: u64, origin: usize, pos: usize, depth: u64, event: u64,
    row: [u64;6]) -> [u64;11]
{
    generated_scanner::omega_scan_commit([
        mode,phase,origin as u64,pos as u64,depth,event,row[0],row[1],row[2],row[3],row[4],row[5],
    ]).1
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires 4 <= action <= 10,
    ensures r == match action {
        4 => ScanError::Tokens(at),
        5 => ScanError::Span(at),
        6 => ScanError::Depth(at),
        7 => ScanError::Symbol(at, scalar),
        8 => ScanError::Text(at),
        9 => ScanError::Zero(at),
        _ => ScanError::Full(at),
    },
))]
fn scan_failure(action: u64, at: usize, scalar: u32) -> ScanError {
    match action {
        4 => ScanError::Tokens(at),
        5 => ScanError::Span(at),
        6 => ScanError::Depth(at),
        7 => ScanError::Symbol(at, scalar),
        8 => ScanError::Text(at),
        9 => ScanError::Zero(at),
        _ => ScanError::Full(at),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires pos <= src.len(), phase <= 3,
    ensures r.0 == (if phase <= 1 { phase as int } else { 2 }),
        forall|i:int| 0 <= i < 8 ==> #[trigger] r.1[i] ==
            (if pos + i < src.len() && i < (if phase == 0 { 4int } else if phase == 1 { 8 } else { 1 })
             { src@[pos+i] } else { 0u8 }),
))]
fn scan_input(src: &[u8], pos: usize, phase: u64) -> (u64,[u8;8]) {
    let size = src.len();
    let [action, width] = generated_scanner::omega_scan_input([phase,size as u64,pos as u64]).1;
    let count = width as usize;
    let mut packet = [0u8;8];
    let mut i = 0usize;
    while i < count {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            i <= count, count <= 8,
            verus_proof_expr!(size as int == src@.len() && size <= usize::MAX),
            verus_proof_expr!(pos as int + count <= size as int && count as int == width as int),
            verus_proof_expr!(forall|j:int| 0 <= j < i ==> #[trigger] packet[j] == src@[pos+j]),
            verus_proof_expr!(forall|j:int| i <= j < 8 ==> #[trigger] packet[j] == 0),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases(count - i);
        #[cfg(verus_keep_ghost)]
        proof! { assert(pos as int + i < size as int); }
        packet[i] = src[pos+i];
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|j:int| 0 <= j < 8 implies #[trigger] packet[j] ==
            (if pos + j < src.len() && j < (if phase == 0 { 4int } else if phase == 1 { 8 } else { 1 })
             { src@[pos+j] } else { 0u8 }) by {
            assert((j < count) == (pos + j < src.len() &&
                j < (if phase == 0 { 4int } else if phase == 1 { 8 } else { 1 })));
        }
    }
    (action,packet)
}

// Keep the raw span in source coordinates. Reject stale or empty replies
// before taking a slice or committing a token to the ordered table.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r[0] == if !found { 0int } else if admit && prior <= start < end <= size
        && used < 4096 && depth <= 64 { 1 } else { 2 },
        r[1] == if found { start } else { prior },
        r[2] == if r[0] == 1 { end } else { prior },
        r[3] == if r[0] == 1 { depth } else { 0 },
))]
pub(crate) fn token_delivery(found: bool, admit: bool, prior: usize, start: usize,
    end: usize, size: usize, used: usize, depth: u64) -> [u64;4]
{
    generated_control::omega_token([
        found as u64, admit as u64, prior as u64, start as u64, end as u64,
        size as u64, used as u64, depth,
    ]).1
}

// A pending word ends before its delimiter. The next scan starts at
// that byte, and the opening quote remains the origin in text phases.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires entry == 0 || 2 <= entry <= 3,
        entry == 0 ==> from <= src.len(),
        entry != 0 ==> used == 0,
        used <= 4096, depth <= 64,
    ensures if entry == 0 { match r {
        Ok(Some(t)) => from <= t.start < t.end <= src.len() <= 65535
            && used < 4096 && t.depth <= 64
            && (t.decoded.is_some() ==> t.start + 2 <= t.end && t.decoded.unwrap().len() <= 128
                && src[t.start as int] == 34 && src[t.end - 1] == 34 && t.depth == depth),
        Ok(None) => src.len() <= 65535,
        Err(ScanError::Source) => src.len() > 65535,
        Err(ScanError::Tokens(_)) => used == 4096,
        Err(ScanError::Depth(_)) => depth == 64,
        _ => true,
    } } else { match r {
        Ok(Some(t)) => t.start == from && from + 2 <= t.end <= src.len()
            && src[from as int] == 34 && src[t.end - 1] == 34
            && t.decoded.is_some() && t.decoded.unwrap().len() <= 128,
        Err(ScanError::Text(at)) | Err(ScanError::Zero(at)) | Err(ScanError::Full(at)) => at == from,
        _ => false,
    } },
))]
fn scan_one(src: &[u8], from: usize, used: usize, depth: u64, entry: u64)
    -> Result<Option<Lexeme>, ScanError>
{
    let size = src.len();
    let [admission] = generated_tokens::omega_begin_scan([size as u64, from as u64, entry]).1;
    match admission {
        1 => return Err(ScanError::Source),
        2 => return Err(ScanError::Text(from)),
        _ => {}
    }
    let (mut pos, mut start) = (from, from);
    let (mut mode, mut phase) = (0, entry);
    let (mut state, mut high, mut unit) = (8, 0, 0);
    let mut bytes = Vec::new();
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            size == src.len(), used <= 4096, depth <= 64,
            from <= start, start <= pos, pos <= size, mode <= 2, phase <= 3,
            verus_proof_expr!(entry == 0 ==> size <= 65535),
            verus_proof_expr!(entry == 0 || (2 <= entry <= 3 && phase == entry && start == from)),
            mode != 1 || (start < pos && used < 4096),
            verus_proof_expr!(phase == 1 ==> pos+8 <= size),
            verus_proof_expr!(phase >= 2 ==> used < 4096),
            verus_proof_expr!(phase <= 1 ==> bytes.len() == 0 && state == 8),
            verus_proof_expr!(phase >= 2 && pos == start ==> state == 8),
            verus_proof_expr!(phase >= 2 && pos > start ==> src[start as int] == 34),
            bytes.len() <= 128, state <= 8, high <= 65535, unit <= 4095,
            state != 2 || unit == 0, state != 3 || unit <= 15, state != 4 || unit <= 255,
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((size - pos, verus_proof_expr!(scan_rank(mode, phase))));
        let (request, packet) = scan_input(src,pos,phase);
        let (row, event, scalar, buf) = if request == 2 {
            let (row, buf) = quote_step(state, high, unit, packet[0], bytes.len(), phase, pos, size);
            (row, row[0], 0, buf)
        } else if request == 1 {
            let row = scanner_block(size, pos, start, mode, packet, depth);
            (row, row[3], 0, [0u8;4])
        } else {
            let [a,b,c,d,_,_,_,_] = packet;
            let window = [a,b,c,d];
            let (scalar, width) = source_scalar(window);
            let row = scanner_step(size, [
                mode, window[0] as u64, window[1] as u64, window[2] as u64,
                scalar as u64, width, pos as u64, start as u64, used as u64,
            ], depth);
            (row, row[3], scalar, [0u8;4])
        };
        let [action, at, end, origin, after, next, decoder, pending, prefix, count, level] =
            scan_commit(mode,phase,start,pos,depth,event,row);
        let at = at as usize;
        match action {
            0 => {
                let mut i = 0;
                loop {
                    #[cfg(verus_keep_ghost)]
                    verus_builtin::invariant([i <= count as usize, count <= 4,
                        verus_proof_expr!(bytes.len() + count - i <= 128),
                        verus_proof_expr!(next <= 1 ==> count == 0 && bytes.len() == 0)]);
                    #[cfg(verus_keep_ghost)]
                    verus_builtin::decreases((count as usize - i,));
                    if i == count as usize { break; }
                    bytes.push(buf[i]);
                    i += 1;
                }
                pos = end as usize;
                start = origin as usize;
                mode = after;
                phase = next;
                state = decoder;
                high = pending;
                unit = prefix;
            }
            1 => return Ok(Some(Lexeme { start: at, end: end as usize, depth: level, decoded: None })),
            2 => return Ok(Some(Lexeme { start: at, end: end as usize, depth: level, decoded: Some(bytes) })),
            3 => return Ok(None),
            _ => return Err(scan_failure(action, at, scalar)),
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires start < end <= src.spec_bytes().len(),
    ensures r.0 == (vstd::utf8::is_char_boundary(src.spec_bytes(), start as int)
        && vstd::utf8::is_char_boundary(src.spec_bytes(), end as int)),
        r.1 <= 5,
        (r.1 == 1) == (65 <= src.spec_bytes()[start as int] <= 90
            || 97 <= src.spec_bytes()[start as int] <= 122),
        (r.1 == 2) == (48 <= src.spec_bytes()[start as int] <= 57),
))]
fn token_span(src: &str, start: usize, end: usize) -> (bool, u64) {
    let bytes = src.as_bytes();
    let first = bytes[start];
    let after = decl_byte(bytes, end);
    let [admit, kind] = generated_tokens::omega_token_span([first as u64, after]).1;
    #[cfg(verus_keep_ghost)]
    proof! {
        use vstd::utf8::{encode_utf8_valid_utf8, is_char_boundary_iff_not_is_continuation_byte,
            is_char_boundary_start_end_of_seq};
        let s = src.spec_bytes();
        encode_utf8_valid_utf8(src@);
        is_char_boundary_iff_not_is_continuation_byte(s,start as int);
        if end < bytes.len() {
            is_char_boundary_iff_not_is_continuation_byte(s,end as int);
        } else {
            is_char_boundary_start_end_of_seq(s);
        }
    }
    (admit == 1, kind)
}

#[cfg(verus_keep_ghost)]
verus! {
    proof fn split_boundary(bytes: Seq<u8>, start: int, end: int)
        requires vstd::utf8::valid_utf8(bytes), 0 <= start < end <= bytes.len(),
            vstd::utf8::is_char_boundary(bytes,start), vstd::utf8::is_char_boundary(bytes,end),
        ensures vstd::utf8::is_char_boundary(bytes.subrange(0,end),start),
    {
        use vstd::utf8::{is_char_boundary_iff_not_is_continuation_byte, valid_utf8_split};
        valid_utf8_split(bytes,end);
        let prefix = bytes.subrange(0,end);
        assert(prefix[start] == bytes[start]);
        is_char_boundary_iff_not_is_continuation_byte(bytes,start);
        is_char_boundary_iff_not_is_continuation_byte(prefix,start);
    }

    pub open spec fn token_at(t: Token<'_>, src: Seq<u8>, start: int, end: int, words: &Vocabulary) -> bool {
        let raw = t.raw.spec_bytes();
        let m = words.marks(raw);
        &&& 0 <= start < end <= src.len()
        &&& raw == src.subrange(start, end)
        &&& raw.len() > 0
        &&& t.operand == m[0] <= 20 && t.body == m[1] <= 33
        &&& t.header == m[2] <= 3
        &&& t.kind <= 5
        &&& (t.kind == 1) == (65 <= raw[0] <= 90 || 97 <= raw[0] <= 122)
        &&& (t.kind == 2) == (48 <= raw[0] <= 57)
        &&& t.decoded.is_some() ==> raw.len() >= 2 && raw[0] == 34 && raw.last() == 34
            && t.decoded.unwrap().len() <= 128
    }

    pub open spec fn in_order(ts: Seq<Token<'_>>, src: Seq<u8>, pos: int, words: &Vocabulary) -> bool
        decreases ts.len(),
    {
        ts.len() == 0 || exists|a: int, b: int|
            b <= pos && #[trigger] token_at(ts.last(), src, a, b, words)
            && in_order(ts.drop_last(), src, a, words)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(
    requires token_at(item, src.spec_bytes(), start as int, end as int, words),
        in_order(old(tokens)@, src.spec_bytes(), start as int, words),
    ensures final(tokens)@ == old(tokens)@.push(item),
        in_order(final(tokens)@, src.spec_bytes(), end as int, words),
))]
fn push_token<'a>(tokens: &mut Vec<Token<'a>>, item: Token<'a>, src: &str, start: usize, end: usize,
                  words: &Vocabulary) {
    let _ = (src, start, end, words);
    tokens.push(item);
    #[cfg(verus_keep_ghost)]
    proof! {
        vstd::assert_seqs_equal!(tokens@.drop_last(), old(tokens)@);
        assert(token_at(tokens@.last(), src.spec_bytes(), start as int, end as int, words));
        reveal_with_fuel(in_order, 2);
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires words.valid(),
    ensures match r {
        Ok(ts) => src.spec_bytes().len() <= 65535 && ts.len() <= 4096
            && in_order(ts@, src.spec_bytes(), src.spec_bytes().len() as int, words),
        Err(ScanError::Source) => src.spec_bytes().len() > 65535,
        _ => true,
    },
))]
pub fn lex<'a>(src: &'a str, words: &Vocabulary) -> Result<Vec<Token<'a>>, ScanError> {
    let mut tokens = Vec::new();
    let (mut pos, mut depth) = (0usize, 0u64);
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            pos <= src.len(), depth <= 64, tokens.len() <= 4096,
            verus_proof_expr!(words.valid()),
            verus_proof_expr!(in_order(tokens@, src.spec_bytes(), pos as int, words)),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((src.len() - pos,));
        let scanned = scan_one(src.as_bytes(), pos, tokens.len(), depth, 0)?;
        let (start, end, level, admit, kind) = match &scanned {
            Some(t) => {
                let (admit, kind) = token_span(src, t.start, t.end);
                (t.start, t.end, t.depth, admit, kind)
            },
            None => (pos, pos, 0, false, 0),
        };
        let [action, first, last, next_depth] = token_delivery(scanned.is_some(), admit, pos,
            start, end, src.len(), tokens.len(), level);
        let t = match (action, scanned) {
            (0, None) => {
                #[cfg(verus_keep_ghost)]
                proof! { reveal_with_fuel(in_order, 2); }
                return Ok(tokens);
            },
            (1, Some(t)) => t,
            _ => return Err(ScanError::Span(first as usize)),
        };
        let (start, end) = (first as usize, last as usize);
        let (prefix, _) = src.split_at(end);
        #[cfg(verus_keep_ghost)]
        proof! {
            vstd::utf8::encode_utf8_valid_utf8(src@);
            split_boundary(src.spec_bytes(),start as int,end as int);
        }
        let (_, raw) = prefix.split_at(start);
        let bytes = raw.as_bytes();
        let [operand, body, header] = words.recognize(bytes);
        #[cfg(verus_keep_ghost)]
        proof! {
            vstd::assert_seqs_equal!(bytes@, src.spec_bytes().subrange(start as int,end as int));
            reveal_with_fuel(in_order, 2);
            assert(in_order(tokens@, src.spec_bytes(), start as int, words));
        }
        let item = Token { raw, decoded: t.decoded, operand, body, kind, header };
        push_token(&mut tokens, item, src, start, end, words);
        pos = end;
        depth = next_depth;
    }
}

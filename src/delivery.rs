//! Public artifact names decoded from the generated delivery table.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

// Host binding for public paths. The generated row determines every byte.
#[cfg(not(verus_keep_ghost))]
pub static OUTPUTS: std::sync::LazyLock<[String; 10]> = std::sync::LazyLock::new(|| {
    std::array::from_fn(|slot| {
        String::from_utf8(output_name_bytes(slot)).expect("invalid generated path")
    })
});

pub(crate) const REPLAY_DIR: usize = 0;
pub(crate) const FINITE_DIR: usize = 1;
pub(crate) const MODULE_FILE: usize = 2;
pub(crate) const DRIVER_FILE: usize = 3;
pub(crate) const IMPL_FILE: usize = 7;
pub(crate) const NATIVE_FILE: usize = 8;
pub(crate) const REPORT_FILE: usize = 9;

#[path = "generated_delivery.rs"]
pub(super) mod generated_delivery;

pub(crate) const REPLAY_ROWS: usize = 256;

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures (r == 1) == (0 < count <= REPLAY_ROWS && start + count <= usize::MAX),
        r <= 1,
))]
fn replay_span(start: usize, count: usize) -> u64 {
    generated_delivery::omega_replay_span([count as u64,(usize::MAX-start) as u64]).1[0]
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_some() == (0 < count <= REPLAY_ROWS && start + count <= usize::MAX),
        r.is_some() ==> r.unwrap() == start + count,
))]
pub(crate) fn replay_next(start: usize, count: usize) -> Option<usize> {
    if replay_span(start,count) == 1 { Some(start+count) } else { None }
}

pub(crate) enum ReplayBatchStep {
    Read,
    Send(usize,bool),
    End,
    Empty,
    Limit,
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == (if count > REPLAY_ROWS { ReplayBatchStep::Limit }
        else if count < REPLAY_ROWS && !eof { ReplayBatchStep::Read }
        else if count == 0 {
            if start == 0 { ReplayBatchStep::Empty } else { ReplayBatchStep::End }
        } else if start + count > usize::MAX { ReplayBatchStep::Limit }
        else { ReplayBatchStep::Send((start + count) as usize,eof) }),
))]
pub(crate) fn replay_batch_step(start: usize, count: usize, eof: bool) -> ReplayBatchStep {
    let valid = replay_span(start,count);
    let [action] = generated_delivery::omega_replay_batch([
        start as u64,count as u64,eof as u64,valid,
    ]).1;
    match action {
        0 => ReplayBatchStep::Read,
        1 => ReplayBatchStep::Send(start+count,false),
        2 => ReplayBatchStep::Send(start+count,true),
        3 => ReplayBatchStep::End,
        4 => ReplayBatchStep::Empty,
        _ => ReplayBatchStep::Limit,
    }
}

pub(crate) struct ReplayCursor {
    pub(crate) label: usize,
    pub(crate) next: usize,
    pub(crate) clear: bool,
    pub(crate) read: bool,
    pub(crate) retain: bool,
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires pos <= count, start + count <= usize::MAX, reply <= 2,
    ensures r.label == start + pos,
        r.next == (if pos < count && reply == 1 { pos + 1 } else { pos as int }),
        r.clear == (pos < count && reply == 1),
        r.read == (reply != 2 && r.next < count),
        r.retain == (r.next < count),
))]
pub(crate) fn replay_cursor(start: usize, pos: usize, count: usize, reply: u64) -> ReplayCursor {
    let [next,clear,read,retain] = generated_delivery::omega_replay_cursor([
        pos as u64,count as u64,reply,
    ]).1;
    ReplayCursor { label: start+pos, next: next as usize,
        clear: clear == 1, read: read == 1, retain: retain == 1 }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires start + pos <= usize::MAX,
    ensures r.0 == start + pos, r.1 == (rows > 0),
        r.2 == if rows > 0 && held > 0 { 0u64 }
            else if prefix > nodes { 1 }
            else if width[0] != width[1] { 2 }
            else if rows == 0 { 3 } else { 4 },
))]
pub(crate) fn proof_row_plan(start: usize, pos: usize, rows: usize, held: usize,
                             prefix: usize, nodes: usize, width: [usize;2]) -> (usize,bool,u64) {
    let [label,name,action] = generated_delivery::omega_proof_row([
        start as u64,0,pos as u64,0,rows as u64,held as u64,prefix as u64,nodes as u64,
        width[0] as u64,width[1] as u64,
    ]).1;
    (label as usize,name == 1,action)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires row[2] <= 2, row[3] <= 1, row[6] <= 1,
    ensures ext_equal(r, [
        row[0], row[1],
        if row[2] >= 1 { 1u64 } else { 0 },
        if row[2] >= 1 { row[3] } else { 0 },
        if row[2] >= 1 { row[4] } else { 0 },
        if row[2] >= 1 { row[5] } else { 0 },
        if row[2] == 2 { 1u64 } else { 0 },
        if row[2] == 2 { row[6] } else { 0 },
        if row[2] == 2 { row[7] } else { 0 },
        if row[2] == 2 { row[8] } else { 0 },
    ]),
))]
pub(crate) fn proof_result(row: [u64; 9]) -> [u64; 10] {
    generated_delivery::omega_proof_result(row).1
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires guard > 0,
    ensures r[0] == if guard <= x {
            if x <= inv && 0 < step <= guard { 2u64 } else { 3 }
        } else if x <= inv && x < exit { 1 } else { 0 },
        r[1] == if r[0] == 2 { x - step } else { 0 },
        r[2] == if r[0] == 2 { 2u64 } else { 1 },
        r[3] == 1, r[4] == x, r[5] == guard, r[6] == 1, r[7] == x, r[8] == step,
))]
pub(crate) fn countdown_row(guard: u64, x: u64, step: u64, inv: u64, exit: u64) -> [u64; 9] {
    generated_delivery::omega_row_loop([guard, x, 1, step, 0, inv, exit]).1
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn output_name_spec(slot: int) -> Seq<u8> {
        if slot == 0 { seq![114u8,101,112,108,97,121] }
        else if slot == 1 { seq![102u8,105,110,105,116,101] }
        else if slot == 2 { seq![109u8,111,100,117,108,101,46,114,115] }
        else if slot == 3 { seq![100u8,114,105,118,101,114,46,114,115] }
        else if slot == 4 { seq![116u8,97,114,103,101,116,46,109,109,48] }
        else if slot == 5 { seq![112u8,114,111,111,102,46,109,109,49] }
        else if slot == 6 { seq![112u8,114,111,111,102,46,109,109,98] }
        else if slot == 7 { seq![105u8,109,112,108,46,114,115] }
        else if slot == 8 { seq![110u8,97,116,105,118,101] }
        else { seq![114u8,101,112,111,114,116,46,106,115,111,110] }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires slot < 10, i <= 128,
    ensures (r != 0) == (i < output_name_spec(slot as int).len()),
        r == if i < output_name_spec(slot as int).len() {
        output_name_spec(slot as int)[i as int]
    } else { 0u8 },
))]
pub(crate) fn output_name_byte(slot: usize, i: u64) -> u8 {
    generated_delivery::omega_file_names([i]).1[slot] as u8
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires slot < 10,
    ensures r@ == output_name_spec(slot as int),
))]
pub(crate) fn output_name_bytes(slot: usize) -> Vec<u8> {
    let mut bytes = Vec::new();
    let mut i = 0;
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            slot < 10,
            verus_proof_expr!(i <= output_name_spec(slot as int).len() <= 128),
            verus_proof_expr!(bytes@ == output_name_spec(slot as int).take(i as int)),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((129-i,));
        let byte = output_name_byte(slot, i);
        if byte == 0 {
            #[cfg(verus_keep_ghost)]
            proof! { assert(ext_equal(bytes@,output_name_spec(slot as int))); }
            return bytes;
        }
        bytes.push(byte);
        i += 1;
        #[cfg(verus_keep_ghost)]
        proof! { assert(ext_equal(bytes@,output_name_spec(slot as int).take(i as int))); }
    }
}

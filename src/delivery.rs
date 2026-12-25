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
mod generated_delivery;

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

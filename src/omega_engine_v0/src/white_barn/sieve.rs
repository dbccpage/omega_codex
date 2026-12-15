//! The room after the forge.
//!
//! The measurement is `sbe_process` from archived `omega_engine_v0/sbe.rs`.
//! The same archive also holds Python wrappers, a second copy of that file,
//! and `sbe_state.rs`. `sbe_state.rs` is a search loop. It is not this room.

use super::sbe::{sbe_process, SBEProcessResult};

#[derive(Clone, Debug)]
pub struct SieveReceipt {
    pub result: SBEProcessResult,
    pub purity_is_not_correctness: bool,
}

pub fn pass(text: &str) -> SieveReceipt {
    SieveReceipt {
        result: sbe_process(text, "sieve", None),
        purity_is_not_correctness: true,
    }
}

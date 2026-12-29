//! Twelfth remainder. Calls `checks_g10::h3_discharge_twelfth`.

use checks_g10::h3_discharge_twelfth::{
    between_plain, between_tagged, no_restore_up_to, one_ident, one_plain, perform, swap, Kind,
};

#[test]
fn discharge_twelfth_calls_the_module() {
    assert!(no_restore_up_to(4));
    assert_ne!(one_ident(), one_plain());
    assert_ne!(between_tagged(), between_plain());
    assert_ne!(one_ident(), between_tagged());
    assert_ne!(perform(one_ident(), Kind::Identify), one_plain());
    assert_ne!(perform(between_tagged(), Kind::AddTerm), between_plain());
    assert_ne!(swap(one_ident()).tagged, swap(one_plain()).tagged);
    assert_ne!(swap(between_tagged()).tagged, swap(between_plain()).tagged);
    assert_eq!(swap(between_tagged()).r_mark, 0);
    assert_eq!(swap(between_tagged()).s_mark, 1);
    assert_eq!(swap(between_tagged()).tagged, true);
}

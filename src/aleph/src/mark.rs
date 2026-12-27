//! Mirrors `Aleph.PreMark` (`0.0.0.0.0.PreMark.lean`) and `Aleph.Mark` (`0.0.0.0.0.Mark.lean`).

/// Inhabited one-token mark presentation (`Unit`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct Mark;

pub const TOKEN: Mark = Mark;

/// Uninhabited empty carrier (`Empty`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EmptyCarrier {}

/// Finite reader evaluation table on `Fin n -> bool` -> `bool`, indexed by all `2^n` Boolean inputs.
///
/// A natural reader `r : Read (Fin n)` satisfies Yoneda representation:
/// `r(a) == a[slot]` for a unique `slot < n`.
pub fn find_yoneda_slot(n: usize, table: &[bool]) -> Option<usize> {
    let expected_len = u32::try_from(n).ok().and_then(|bits| 1usize.checked_shl(bits))?;
    if n == 0 || table.len() != expected_len {
        return None;
    }
    'slot: for s in 0..n {
        for (mask, &val) in table.iter().enumerate() {
            let expected = ((mask >> s) & 1) == 1;
            if val != expected {
                continue 'slot;
            }
        }
        return Some(s);
    }
    None
}

/// Checks `Aleph.PreMark.noAnonymousChoice`: for any natural reader on `Bool` (`n = 2`),
/// evaluating `Bool.not` differs from evaluating `id`.
pub fn no_anonymous_choice_bool(table: &[bool]) -> Option<bool> {
    let slot = find_yoneda_slot(2, table)?;
    // mask 0b10 corresponds to id = (false, true)
    let id_val = table[0b10];
    // mask 0b01 corresponds to not = (true, false)
    let not_val = table[0b01];
    let _ = slot;
    Some(not_val != id_val)
}


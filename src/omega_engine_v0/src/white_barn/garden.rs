//! Two doors beyond the sieve. Both swing open onto gardens.

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Gardens {
    pub left_open: bool,
    pub right_open: bool,
}

pub fn open() -> Gardens {
    Gardens {
        left_open: true,
        right_open: true,
    }
}

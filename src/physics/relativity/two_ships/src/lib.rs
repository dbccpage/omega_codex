//! Two gravitating clocks (Two Ships, section 8). Exact arithmetic, no floats.
//!
//! * `field`: `Q(√2)` and `Q(√2, i)` over big rationals.
//! * `circuit`: the four-amplitude reference simulator, pointer-triggered local
//!   pulses, itineraries, the Bell score and the two-clock invariants.
//! * `rivals`: independent clocks, measure-and-feedback, and a fixed-background
//!   entangling circuit.
//! * `records`: setting-resolved Bell records, joined by trial ID.
//! * `regge`: linearized 4D Regge action on the Freudenthal lattice, with four
//!   branch actions and their mixed difference.
//! * `scales`: the predicted interaction time in SI units.
//! * `residual`: the archived triangle's deficit and the clocks' deficit as one
//!   phase-averaging operation with different supplied measures.
//!
//! AuthorityEffect: None. The circuit results are about a circuit. Gravity enters
//! only through the supplied model stated in `regge` and `scales`.

#![forbid(unsafe_code)]

pub mod circuit;
pub mod field;
pub mod records;
pub mod regge;
pub mod residual;
pub mod rivals;
pub mod scales;

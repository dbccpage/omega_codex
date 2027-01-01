// The audited function body is copied verbatim; only its field carrier returns the exponent.
#[derive(Debug)]
pub struct Cyc24(i32);
impl Cyc24 {
    pub fn zeta24(index: i32) -> Self {
        Self(index)
    }
}
pub fn dyadic_root_of_unity(m: usize, power: i64) -> Cyc24 {
    let step = match m {
        1 => 12, // zeta_2 = zeta_{24}^12 = -1
        2 => 6,  // zeta_4 = zeta_{24}^6 = i
        3 => 3,  // zeta_8 = zeta_{24}^3
        _ => panic!("Exact dyadic roots in Cyc24 supported for m in 1..=3"),
    };
    let idx = (power * step).rem_euclid(24) as i32;
    Cyc24::zeta24(idx)
}
fn main() {
    let power = i64::MAX;
    let expected = (power.rem_euclid(8) * 3) as i32;
    match std::panic::catch_unwind(|| dyadic_root_of_unity(3, power)) {
        Ok(actual) => {
            println!(
                "power={power}, expected exponent={expected}, actual exponent={}",
                actual.0
            );
            assert_ne!(
                actual.0, expected,
                "Counterexample unexpectedly disappeared"
            );
            println!("REPRODUCED: release arithmetic returns the wrong root exponent");
        }
        Err(_) => println!("REPRODUCED: valid exponent panics with overflow checks"),
    }
}

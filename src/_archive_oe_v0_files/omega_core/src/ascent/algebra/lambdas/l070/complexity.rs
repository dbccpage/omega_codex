//! # L070 — Computational Complexity
//! status: Coal
//! P, NP, #P, PSPACE, BQP — the hierarchy of computational difficulty.
//! The Tower compiler routes problems to the right level of the complexity hierarchy.
//! Tower: down → l051 (automata = finite computation), up → l085 (abstract interpretation)

/// Complexity class membership (simplified model).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum ComplexityClass {
    P,
    NP,
    PSPACE,
    EXPTIME,
    Undecidable,
}

pub fn decision_problem_class(description: &str) -> ComplexityClass {
    match description {
        "sorting" | "primality" | "linear_programming" => ComplexityClass::P,
        "sat" | "traveling_salesman" | "hamiltonian" => ComplexityClass::NP,
        "qbf" | "othello" => ComplexityClass::PSPACE,
        "chess_general" => ComplexityClass::EXPTIME,
        "halting" | "kolmogorov_complexity" => ComplexityClass::Undecidable,
        _ => ComplexityClass::NP, // default assumption
    }
}

/// Time complexity: T(n) for an algorithm.
#[derive(Debug, Clone)]
pub enum TimeComplexity {
    O1,
    OLogN,
    ON,
    ONLogN,
    ON2,
    ON3,
    Exp2N,
    Factorial,
}

impl TimeComplexity {
    pub fn evaluate(&self, n: f64) -> f64 {
        match self {
            Self::O1 => 1.0,
            Self::OLogN => n.ln(),
            Self::ON => n,
            Self::ONLogN => n * n.ln(),
            Self::ON2 => n * n,
            Self::ON3 => n * n * n,
            Self::Exp2N => (2.0_f64).powf(n),
            Self::Factorial => {
                // Stirling approximation
                (2.0 * std::f64::consts::PI * n).sqrt() * (n / std::f64::consts::E).powf(n)
            }
        }
    }
}

/// Circuit complexity: size = number of gates. Depth = critical path.
pub struct Circuit {
    pub gates: usize,
    pub depth: usize,
}
impl Circuit {
    pub fn work(&self) -> usize {
        self.gates
    }
    pub fn is_nc1(&self, n: usize) -> bool {
        self.depth <= (n as f64).log2() as usize
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn test_sat_is_np() {
        assert_eq!(decision_problem_class("sat"), ComplexityClass::NP);
    }
    #[test]
    fn test_complexity_order() {
        assert!(ComplexityClass::P < ComplexityClass::NP);
    }
}

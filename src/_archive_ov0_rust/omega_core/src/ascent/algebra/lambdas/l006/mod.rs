pub mod asymp;

// Complexity classes (inlined from former l006_1 facade).

/// Asymptotic complexity enum for O-notation.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Complexity {
    O1,     // O(1)
    OLogN,  // O(log n)
    ON,     // O(n)
    ONLogN, // O(n log n)
    ON2,    // O(n²)
    OExp,   // O(2ⁿ)
}

impl Complexity {
    /// Is this complexity tractable for large n?
    pub fn is_tractable(self) -> bool {
        matches!(
            self,
            Complexity::O1 | Complexity::OLogN | Complexity::ON | Complexity::ONLogN
        )
    }

    /// Tower routing requires O(1). Is this eligible?
    pub fn is_o1_routable(self) -> bool {
        matches!(self, Complexity::O1)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_tractable_classes() {
        assert!(Complexity::O1.is_tractable());
        assert!(Complexity::OLogN.is_tractable());
        assert!(Complexity::ON.is_tractable());
        assert!(Complexity::ONLogN.is_tractable());
    }

    #[test]
    fn test_intractable_classes() {
        assert!(!Complexity::ON2.is_tractable());
        assert!(!Complexity::OExp.is_tractable());
    }

    #[test]
    fn test_o1_routable() {
        assert!(Complexity::O1.is_o1_routable());
        assert!(!Complexity::ON.is_o1_routable());
        assert!(!Complexity::OExp.is_o1_routable());
    }

    #[test]
    fn test_clone_eq() {
        let c = Complexity::ONLogN;
        assert_eq!(c, c.clone());
    }
}

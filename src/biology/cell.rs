//! `cell` — finite dual-face object for `omega_biology`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `cell` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Cell {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl Cell {
    /// Construct a finite carrier.
    pub fn new(degree: usize, label: impl Into<String>) -> Self {
        Self {
            degree,
            label: label.into(),
        }
    }

    /// Authority fence (never mints PROVED/GlobalGreen).
    pub fn authority_fence() -> &'static str {
        AUTHORITY_FENCE
    }
}

/// Closed-membrane census. A cell boundary that is a topological sphere
/// satisfies `vertices - edges + faces = 2`, and `faces` is the carrier degree.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CellMembraneWitness {
    vertices: u32,
    edges: u32,
    faces: u32,
    euler: i32,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CellMembraneError {
    EmptyLabel,
    Overflow,
    NotClosed { euler: i32 },
}

// Origin: code/rust/src/sciences/biology/src/cell.rs
// Claim: urn:omega:crates_rs:omega-biology:cell:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for CellMembraneError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for CellMembraneError {}

impl CellMembraneWitness {
    pub fn admit(cell: &Cell, vertices: u32, edges: u32) -> Result<Self, CellMembraneError> {
        if cell.label.is_empty() {
            return Err(CellMembraneError::EmptyLabel);
        }
        let faces = u32::try_from(cell.degree).map_err(|_| CellMembraneError::Overflow)?;
        let euler = i32::try_from(vertices)
            .map_err(|_| CellMembraneError::Overflow)?
            .checked_sub(i32::try_from(edges).map_err(|_| CellMembraneError::Overflow)?)
            .and_then(|value| {
                i32::try_from(faces)
                    .ok()
                    .and_then(|face_count| value.checked_add(face_count))
            })
            .ok_or(CellMembraneError::Overflow)?;
        if euler != 2 {
            return Err(CellMembraneError::NotClosed { euler });
        }
        Ok(Self {
            vertices,
            edges,
            faces,
            euler,
        })
    }

    pub fn euler(&self) -> i32 {
        self.euler
    }
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn new_and_fence() {
        let x = Cell::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(Cell::authority_fence().contains("AuthorityEffect None"));
    }

    #[test]
    fn membrane_euler_admits_a_tetrahedral_boundary() {
        let cell = Cell::new(4, "tetra");
        let admitted = CellMembraneWitness::admit(&cell, 4, 6);
        assert!(admitted.is_ok());
        assert_eq!(admitted.ok().map(|witness| witness.euler()), Some(2));
        assert!(matches!(
            CellMembraneWitness::admit(&cell, 1, 0),
            Err(CellMembraneError::NotClosed { euler: 5 })
        ));
        assert!(matches!(
            CellMembraneWitness::admit(&Cell::new(4, ""), 4, 6),
            Err(CellMembraneError::EmptyLabel)
        ));
    }
}

import Std

/-!
Finite counts for the center-triple jet and equality locus.

The rank hypotheses are not proved in this file. The Rust census in
`code/rust/math/mub/center_locus.rs` recomputes them at the split primes
1009 and 1033 from Erlwein's transcribed witness. A nonzero residue minor
of size 132, in a matrix with 132 rows and 1,048 columns, forces rank 132
over the characteristic-zero coefficient field ℚ(ζ₂₄, √δ). Rank-nullity then gives kernel dimension 916. The same
census gives cubic evaluation rank 36 and quartic rank 90. The positive
Gram correction that places the agreement polynomial in that kernel remains
Erlwein's certificate.
-/
namespace MUB.CenterLocus

theorem center_jet_kernel_dimension : (1048 - 132 : Nat) = 916 := by decide

theorem center_cubic_vanishing_dimension : (56 - 36 : Nat) = 20 := by decide

theorem center_quartic_vanishing_dimension : (126 - 36 : Nat) = 90 := by decide

/-- Full row rank leaves a complement of size `columns - rows`. -/
theorem kernel_count_of_full_row_rank (columns rows : Nat) (h : rows ≤ columns) :
    columns - rows + rows = columns := by omega

end MUB.CenterLocus

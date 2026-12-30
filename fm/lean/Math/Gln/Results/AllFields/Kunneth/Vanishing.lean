import Gln.Results.Clauses.Motives.CorrespondenceRing.ChowMain

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

namespace MainClauses.ArithmeticGeometry.Chow.Tensor

theorem vanish_pure (ℓ : ℕ) [prime : Fact ℓ.Prime] {e : ℕ} {Z : Scheme.{0}} {z : Z ⟶ Spec (.of CharactersWithLocalConditions.Qb)} (hz : IsPure e z) {i : ℕ} (hi : 2 * e < i) : Subsingleton (H ℓ Z i) := by
  obtain ⟨n, ι, _, rfl⟩ := hz.1
  obtain ⟨-, φ, -, -, _, -⟩ := Leaves.proj _ e n Z ι hz ⊥ (by simp)
  exact Product.vanish st_cup Leaves.space φ ℓ (Nat.cast_ne_zero.2 prime.out.ne_zero) i hi

end MainClauses.ArithmeticGeometry.Chow.Tensor

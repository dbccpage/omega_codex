import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.DivisionTower.Defs

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Curves
open ShtukaTheory.Abelian Polynomial

variable (ℓ : ℕ) [Fact ℓ.Prime] (g r : ℕ)

theorem lInjective : LInjective ℓ g r := by
  intro C d δ G h
  let _ : Algebra Qbar[X] C.A := (aeval (R := Qbar) C.t).toRingHom.toAlgebra
  have := G.domain
  have : Algebra.IsIntegral Qbar[X] C.A := ⟨h⟩
  have k : RingHom.ker C.taylor.toRingHom = ⊥ := by
    refine Ideal.eq_bot_of_under_eq_bot (R := Qbar[X]) (eq_bot_iff.2 fun P hP => ?_)
    have e : C.taylor (aeval C.t P) = 0 := hP
    rw [G.taylor_aeval] at e
    exact Polynomial.coe_eq_zero_iff.1 e
  exact (RingHom.injective_iff_ker_eq_bot C.taylor.toRingHom).2 k

end AbelianMotives.ClassicalResults₂.Curves

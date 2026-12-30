import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalLifts.Defs
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.CanonicalLifts.Defs

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.CanonicalLiftHeight
open ShtukaTheory.Abelian Matrix Polynomial

theorem hGood (un : CanonicalLifts₂.FUnram 2) (gr : CanonicalLifts₂.HGoodRed 2) (mv : CanonicalLifts₂.FMoves) (fr : SiegelFamily.SFrames) (tr : ComplexMultiplication.FTransport 2) (cj : ComplexMultiplication.ComplexMultiplicationConjugate 2) :
    HGood := by
  intro W g B p P j D e x f r w sep c hw h7
  obtain ⟨Φ, -⟩ := fr 2 g 3 _ _ _ (W.D g) (by norm_num) W.sign
  obtain ⟨y, γ, s, on, int, m⟩ := gr W g r w x e hw (show 2 + 3 + 1 ≤ r by omega) c.on
    (un g p _ P j D e x f r w B ((tr g _ B).2.2 (cj 3 W g)) sep c hw (by omega))
  have on' {z} (on : (W.family g).IsPointOfBase z) : (W.family g).IsPointOfBase (e ∘ z) := fun q hq => by
    have := congrArg e.toRatAlgHom (on q hq)
    rw [map_zero, ← AlgHom.comp_apply, MvPolynomial.comp_aeval] at this
    exact this
  have iso := (mv 2 g _ Φ ⟨_, on' c.on⟩ ⟨_, on' on⟩ γ 0 s m).1
  obtain ⟨L, hL⟩ := m.linear
  have mul (a) : intMat ℝ (s * f) *ᵥ a = intMat ℝ s *ᵥ intMat ℝ f *ᵥ a := by
    rw [mulVec_mulVec]
    exact congrArg (· *ᵥ a) (Matrix.map_mul (f := Int.castRingHom ℝ))
  refine ⟨y, s * f, ⟨on, m.unit.mul c.unit, fun a => ?_, fun a => ?_⟩, int⟩
  · rw [mul, mul, ← hL, ← hL, c.similar.complex, map_smul]
  · rw [mul, ← c.similar.length]
    exact congrArg (· ^ 2) (iso _)

end AbelianMotives.ClassicalResults₂.CanonicalLiftHeight

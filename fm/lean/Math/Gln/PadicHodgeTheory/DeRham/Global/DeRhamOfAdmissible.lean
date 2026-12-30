import Gln.PadicHodgeTheory.DeRham.Global.IntegralForms
import Gln.PadicHodgeTheory.DeRham.Global.PeriodRingComparison
import Gln.PadicHodgeTheory.DeRham.Global.Statement
import Gln.Reciprocity.FontaineMazur.Local.Periods.PeriodRing

noncomputable section

open FontaineMazurTheory FontaineMazurTheory.Local FontaineMazurTheory.Character Science.ChevalleyTensorSemisimple
open FontaineMazurTheory.Traces.Galois (inclusion)

namespace GlobalDeRham

set_option synthInstance.maxHeartbeats 200000

open FontaineMazurTheory.Local.Periods in
def FormsAreAdmissible (ℓ : ℕ) [Fact ℓ.Prime] : Prop :=
  ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] (B : AdicBase ℓ) (bad : Finset ℕ) (w r m : ℕ)
    [NeZero r] (R : Gal(Ω/ℚ) →* Matrix (Fin r) (Fin r) B.Adic), IsIntegralForm B bad w R → HasStep B m →
    ∀ (n : ℕ) (b : Module.Basis (Fin n) ℤ_[ℓ] (Matrix (Fin r) (Fin r) B.Adic)) (e : Ω →+* PadicAlgCl ℓ),
      DeRhamLocal.IsAdmissible ((leftRep R b).comp (Periods.restrict e))

set_option maxHeartbeats 800000 in
theorem formsHavePeriods_of_admissible {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] {ℓ : ℕ}
    [Fact ℓ.Prime] (adm : FormsAreAdmissible ℓ) (e : Ω →+* PadicAlgCl ℓ) :
    FormsHavePeriods (D := DeRhamPeriods ℓ) fun (σ : Gal(Ω/ℚ)) φ =>
      ∃ g : Gal(PadicAlgCl ℓ/ℚ_[ℓ]), (∀ x, e (σ x) = g (e x)) ∧ InducedBy g φ := by
  intro B bad w r m R ne form step n b
  have : NeZero r := ⟨ne⟩
  refine hasPeriodMatrix_of_isAdmissible (adm Ω B bad w r m R form step n b e)
    (p := fun g (σ : Gal(Ω/ℚ)) => ∀ x, e (σ x) = g (e x)) fun g σ h => ?_
  obtain rfl : σ = Periods.restrict e g :=
    AlgEquiv.ext fun x => e.injective ((h x).trans (Periods.restrict_apply e g x).symm)
  rfl

attribute [local instance high] DivisionRing.toRatAlgebra in
set_option maxHeartbeats 800000 in
theorem isDeRham_of_isArithmeticRep {ℓ r w : ℕ} [Fact ℓ.Prime] (adm : FormsAreAdmissible ℓ)
    {F : Type} [Field F] [NumberField F]
    {ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)}
    (ss : (ofMatrix ((Units.coeHom _).comp ρ)).IsSemisimpleRepresentation)
    (ar : Monodromy.IsArithmeticRep (inclusion (AlgebraicClosure F) F) w ((Units.coeHom _).comp ρ)) :
    IsDeRham ρ := by
  have := Monodromy.isGalois_rat F (AlgebraicClosure F)
  intro e
  have mem := (formsHavePeriods_of_admissible adm e).mem_of_isArithmeticRep Euler.inclusion_injective ss ar
  exact span_invariants_eq_top ρ (fun (g : Gal(PadicAlgCl ℓ/ℚ_[ℓ])) σ => ∀ x, e (σ x) = g (e x)) InducedBy
    (fun g σ φ hp hq => ⟨g, hp, hq⟩) mem

open Euler Traces.Galois in
theorem arithmeticRepresentationsAreDeRham_of_admissible (adm : ∀ (ℓ : ℕ) [Fact ℓ.Prime], FormsAreAdmissible ℓ) :
    ArithmeticRepresentationsAreDeRham := by
  intro F E _ _ _ _ ℓ hℓ j w r ρ S P hρ polynomials integral pure ss
  let _ : Algebra ℚ (AlgebraicClosure F) := DivisionRing.toRatAlgebra
  have := Monodromy.isGalois_rat F (AlgebraicClosure F)
  exact isDeRham_of_isArithmeticRep (w := w) (adm ℓ) (semisimple_iff.2 ss)
    ⟨_, _, HasPolynomials.isArithmetic polynomials hρ integral fun 𝔭 out e α root => by
      rw [pure 𝔭 out e α root, ← pow_residueDegree, Real.sqrt_eq_rpow, Nat.cast_pow,
        ← Real.rpow_natCast_mul (by positivity), ← Real.rpow_mul_natCast (by positivity)]
      congr 1; push_cast; ring, extendedTrace_inclusion ρ⟩

end GlobalDeRham

import Gln.Results.Clauses.PadicHodgeTheory.PeriodRingComparison.GaussRing
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodRingComparison.DeRham

set_option autoImplicit false

noncomputable section

open WittVector PeriodRingTheory Filter Topology FontaineMazurTheory.Local.Periods ReciprocityAllWeights.LocalGlobalCompatibility.Ring
open scoped Nat

namespace MainClauses.ArithmeticGeometry.Ring

variable {ℓ : ℕ} [Fact ℓ.Prime]

local notation "𝒪" => FontaineMazurTheory.DeRham.Kummer.PadicAlgClosureIntegers₄ ℓ
local notation "𝐂" => PadicComplexCompletion ℓ
local notation "𝐁" => Bmax ℓ
local notation "ι" => ιb ℓ (FontaineMazurTheory.DeRham.Kummer.PadicAlgClosureIntegers₄ ℓ) (PadicComplexCompletion ℓ)
local notation "㏒" => lg ℓ (FontaineMazurTheory.DeRham.Kummer.PadicAlgClosureIntegers₄ ℓ) (PadicComplexCompletion ℓ)
local notation "𝐃" => PeriodRingTheory.DeRhamPeriodRingPlus₂ ℓ (FontaineMazurTheory.DeRham.Kummer.PadicAlgClosureIntegers₄ ℓ)
local notation "𝐅" => PeriodRingTheory.fil ℓ (FontaineMazurTheory.DeRham.Kummer.PadicAlgClosureIntegers₄ ℓ)

namespace DeRhamPlusComparison

open GaussRingLogarithms

variable {v : PadicHodge.Fl ℓ →+* PreTilt (PadicAlgClosureIntegers₄ ℓ) ℓ}

section

variable {R : Type} [CommRing R] [Fact (¬IsUnit (ℓ : R))] {u : PadicHodge.Ainf ℓ →+* Ainf ℓ R} (bij : Function.Bijective u)
  {f : PadicHodge.BdRPlus ℓ →+* PeriodRingTheory.DeRhamPeriodRingPlus₂ ℓ R} (value : ∀ a, f (PadicHodge.aD ℓ a) = iota ℓ R (u a))
include bij value

theorem onto (y) : ∃ x, y - f x ∈ PeriodRingTheory.fil ℓ R 1 := by
  obtain ⟨k, a, near⟩ := exists_iota_approx y 1
  obtain ⟨a', e⟩ := bij.2 a
  obtain ⟨q, hq⟩ := ((PadicHodge.G.isUnit_p_bdRPlus (p := ℓ)).pow k).exists_right_inv
  refine ⟨q * PadicHodge.aD ℓ a', mem_fil_of_pow_mul (k := k) ?_⟩
  have hq' : (ℓ : PeriodRingTheory.DeRhamPeriodRingPlus₂ ℓ R) ^ k * f q = 1 := by rw [← map_natCast f, ← map_pow, ← map_mul, hq, map_one]
  rwa [mul_sub, map_mul, ← mul_assoc, hq', one_mul, value, e]

set_option maxHeartbeats 800000 in
theorem bijective (C : Type) [NormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [CharZero C] [Algebra R C] [IsC ℓ R C]
    (span : kerTheta ℓ R = Ideal.span {u (PadicHodge.xi ℓ)}) : Function.Bijective f := by
  have : IsDomain (PeriodRingTheory.DeRhamPeriodRingPlus₂ ℓ R) := isDomain_deRhamPlus C
  have B := PadicHodge.bdRPlusProperties_holds ℓ
  obtain ⟨_, _, irr⟩ := B.dom
  have := B.complete
  have one : PeriodRingTheory.fil ℓ R 1 = Ideal.span {f (PadicHodge.aD ℓ (PadicHodge.xi ℓ))} := by rw [PeriodRingTheory.fil_eq_span C span, pow_one, value]
  have ne : f (PadicHodge.aD ℓ (PadicHodge.xi ℓ)) ≠ 0 := fun zero =>
    PadicHodge.G.xi_ne (bij.1 (iota_injective C (by rw [← value, zero, map_zero, map_zero])))
  have haus := (isAdicComplete_fil (p := ℓ) (R := R) C).toIsHausdorff
  have onto := onto bij value
  rw [one] at haus onto
  exact ReciprocityAllWeights.LocalGlobalCompatibility.DeRham.bijective_of_complete f irr ne onto

end

theorem exists_equiv {A B : Type} [CommRing A] [CommRing B] {f : A →+* B} (h : Function.Bijective f) : ∃ F : A ≃+* B, ∀ x, F x = f x :=
  ⟨.ofBijective f h, fun _ => rfl⟩

theorem map_act (h : IsTilt v) (g : PadicHodge.Γ ℓ) (a) :
    WittVector.map v (PadicHodge.σA g a) = ainfMap ℓ 𝒪 (MulSemiringAction.toRingHom _ _ g) (WittVector.map v a) := WittVector.ext fun _ => h.act g _

theorem exists_isPlus (h : IsTilt v) : ∃ F, IsPlus v F := by
  obtain ⟨f, value, moves⟩ := FontaineMazurTheory.Automorphy.CMFields.Comparison.exists_positive (u := WittVector.map v) (fun a => (h.ker a).2) (map_act h)
  obtain ⟨F, hF⟩ := exists_equiv
    (bijective ⟨WittVector.map_injective v h.bij.1, WittVector.map_surjective v h.bij.2⟩ (f := f) value 𝐂 (ker_eq h))
  exact ⟨F, h, fun a => (hF _).trans (value a), fun g x => (hF _).trans ((moves g x).trans (congrArg _ (hF x).symm))⟩

end DeRhamPlusComparison

end MainClauses.ArithmeticGeometry.Ring

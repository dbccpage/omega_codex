import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalLifts.Defs
import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalThetaHeight.ComplexAutomorphisms
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.ComplexMultiplication.FrobeniusShimuraTaniyama
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Prime
import Gln.GaussianModel.Foundations.Motives.Arithmetic.FrobeniusInertia

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.CanonicalLiftHeight
open ShtukaTheory.Abelian NumberField IntermediateField

theorem exists_inert (e : Qbar →+* ℂ) {q : ℕ} (hq : q.Prime) {ρ : GalQ} (h : GaussianFoundations.Motives.InInertia q ρ) :
    ∃ σ, Inert e q σ ∧ ∀ a, σ (e a) = e (ρ a) := by
  obtain ⟨𝔓, _, m, k⟩ := h
  obtain ⟨w, rfl, l⟩ := ShtukaTheory.AlgebraicPrime.exists_of_ideal hq 𝔓 m
  obtain ⟨σ, hσ⟩ := CanonicalThetaHeight.complexAutomorphismExtension_holds.1 e (e.comp ρ.toRingEquiv.toRingHom)
  exact ⟨σ, ⟨w.abs, ρ, w.isPrimeOver hq, fun a ha => ShtukaTheory.AlgebraicPrime.abs_lt_of_pow hq
    (fun x hx => by rw [pow_one]; exact (l _).1 (k ⟨x, hx⟩)) one_ne_zero ha, hσ⟩, hσ⟩

theorem aUnram : AUnram := by
  intro k _ e q hq h d
  have le : k ≤ e.toRatAlgHom.fieldRange := fun a m =>
    (CanonicalThetaHeight.complexAutomorphismExtension_holds.2.1 e a).1 ((Algebra.IsIntegral.isIntegral (R := ℚ) (⟨a, m⟩ : k)).map k.val)
  let ι := AlgEquiv.ofInjectiveField e.toRatAlgHom
  let φ : k →ₐ[ℚ] Qbar := ι.symm.toAlgHom.comp (inclusion le)
  have hφ (a : k) : e (φ a) = a := congrArg Subtype.val (ι.apply_symm_apply (inclusion le a))
  have : FiniteDimensional ℚ φ.fieldRange := φ.toLinearMap.finiteDimensional_range
  have : IsGalois ℚ Qbar := ⟨⟩
  let E := normalClosure ℚ φ.fieldRange Qbar
  have : NumberField E := {}
  have : IsGalois ℚ E := ⟨⟩
  have fix : GaussianFoundations.Motives.inertia q ≤ φ.fieldRange.fixingSubgroup := by
    refine (GaussianFoundations.Motives.inertia_le φ.fieldRange.fixingSubgroup_isClosed).2 fun ρ i => ?_
    obtain ⟨σ, hσ, c⟩ := exists_inert e hq i
    rw [IntermediateField.mem_fixingSubgroup_iff]
    rintro _ ⟨a, rfl⟩
    refine e.injective ((c _).symm.trans ?_)
    change σ (e (φ a)) = e (φ a)
    rw [hφ]
    exact h σ hσ a a.2
  have fixE : GaussianFoundations.Motives.inertia q ≤ E.fixingSubgroup :=
    (le_iff_le _ _).1 (normalClosure_le_iff_of_normal.2 ((le_iff_le _ _).2 fix))
  let := (φ.toRingHom.codRestrict E fun a => φ.fieldRange.le_normalClosure ⟨a, rfl⟩).toAlgebra
  exact (GaussianFoundations.Motives.inertia_le_iff_not_dvd E hq).1 fixE (d.trans (discr_dvd_discr k E))

theorem aRoot : InertiaFixesRootsOfUnity₂ := by
  rintro e q n σ ζ ⟨w, ρ, hw, f, c⟩ nd hζ
  have n0 : n ≠ 0 := by rintro rfl; exact nd (dvd_zero q)
  obtain ⟨a, rfl⟩ := (CanonicalThetaHeight.complexAutomorphismExtension_holds.2.1 e ζ).1 (IsIntegral.of_pow (Nat.pos_of_ne_zero n0) (hζ ▸ isIntegral_one))
  have ha : a ^ n = 1 := e.injective (by rw [map_pow, hζ, map_one])
  have one : w a = 1 := by
    have := congrArg w ha
    rwa [map_pow, w.map_one, pow_eq_one_iff_of_nonneg (w.nonneg _) n0] at this
  have a0 : a ≠ 0 := by rintro rfl; simp at one
  rw [c, (div_eq_one_iff_eq a0).1 (ComplexMultiplication.Isog.eq_one_of_lt hw.ultra (η := ρ a / a) (m := n) ?_
    (ComplexMultiplication.Isog.not_lt_one hw ((Nat.Prime.coprime_iff_not_dvd hw.prime).2 nd)) ?_)]
  · rw [div_pow, ← map_pow, ha, map_one, div_one]
  · rw [div_sub_one a0, map_div₀, one, div_one]
    simpa using f a one.le

end AbelianMotives.ClassicalResults₂.CanonicalLiftHeight

import Mathlib
import Gln.ZilberPink.SiegelEffective.RegularZeros.RowElimination

set_option autoImplicit false

namespace SiegelEffective.AV

open ModularCurvesEffective.K ModularCurvesEffective.K.KhovanskiiArcs ModularCurvesEffective.K.ChainPolynomialAlgebra ModularCurvesEffective.K.ChainPolynomialLift Set Module MeasureTheory Filter Topology Function
open scoped ENNReal

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {κ κ0 μ ι : Type} [Fintype κ] [Fintype κ0] [Fintype μ]
  {U : Set X} {N : ℕ} {x : X}

variable [FiniteDimensional ℝ X]

theorem rolle [DecidableEq κ] {Φ : X → κ → ℝ} {ρ : X → ℝ} (hL : IsLocalDiffeomorphismOn U Φ) (hρ : ContDiffOn ℝ 1 ρ U)
    (hK : ∀ R : ℝ, IsCompact {x | x ∈ U ∧ ρ x ≤ R}) (a : κ) {m : ℝ} {y : κ → ℝ}
    (hy : y ∈ Many (U ∩ ρ ⁻¹' Iio m) Φ N) :
    ∀ᵐ R, R ∈ Ioo m (m + 1) → update y a R ∈ Many U (fun x => update (Φ x) a (ρ x)) N := by
  classical
  obtain ⟨Z, hN, hZ⟩ := hy
  obtain ⟨k1, k2, -⟩ := K4a_of X _ U Φ hL
  obtain ⟨R', r1, -, h⟩ := transversalRayLifting_of K4a_of X _ U Φ ρ (m + 1) Z (↑) (fun _ => Pi.single a 1) hL hρ hK fun i =>
    ⟨(hZ i i.2).1.1.1, ((hZ i i.2).1.1.2.trans (lt_add_one m)).le, by simp⟩
  choose T σ h2 h3 h4 h5 _ using h
  have dρ := fun x hx => (hρ.differentiableOn one_ne_zero).differentiableAt (hL.1.mem_nhds (x := x) hx)
  have dΦ := fun x hx => (hL.2.1.differentiableOn one_ne_zero).differentiableAt (hL.1.mem_nhds (x := x) hx)
  filter_upwards [compl_mem_ae_iff.2 (measure_iUnion_null fun i : Z =>
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume (s := {t | HasDerivAt (ρ ∘ σ i) 0 t})
      (fun t ht => ht.hasFDerivAt.hasFDerivWithinAt) (by simp))] with R h6 hR
  choose τ hτ h7 using fun i => intermediate_value_Ioo (h2 i).le (hρ.continuousOn.comp (h3 i).1 fun t ht =>
    ((h3 i).2 t ht).1) (⟨lt_trans (h4 i ▸ (hZ i i.2).1.1.2 : ρ (σ i 0) < m) hR.1,
      (hR.2.trans r1).trans_eq (h5 i).symm⟩ : R ∈ Ioo _ _)
  have v : ∀ i, ∀ t ∈ Icc 0 (τ i), σ i t ∈ U ∧ Φ (σ i t) = y + t • Pi.single a 1 := fun i t ht =>
    (hZ i i.2).2 ▸ (h3 i).2 t ⟨ht.1, ht.2.trans (hτ i).2.le⟩
  have w := fun i => v i _ (right_mem_Icc.2 (hτ i).1.le)
  refine ⟨Finset.univ.image fun i => σ i (τ i), hN.trans ((Finset.card_image_of_injective _ fun i j e => ?_).trans
    (Fintype.card_coe Z)).ge, fun z hz => ?_⟩
  · have e' : τ i = τ j := by simpa using congrFun ((w i).2.symm.trans ((congrArg Φ e).trans (w j).2)) a
    refine Subtype.ext (((h4 i).symm.trans (k1 0 (τ i) (σ i) (σ j) ((h3 i).1.mono (Icc_subset_Icc_right (hτ i).2.le))
      ((h3 j).1.mono (Icc_subset_Icc_right (e'.le.trans (hτ j).2.le))) (fun t ht => ⟨(v i t ht).1, (v j t (e' ▸ ht)).1,
        (v i t ht).2.trans (v j t (e' ▸ ht)).2.symm⟩) ⟨τ i, right_mem_Icc.2 (hτ i).1.le, e.trans (by rw [e'])⟩ 0
          (left_mem_Icc.2 (hτ i).1.le))).trans (h4 j))
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
  obtain ⟨ζ, h8, h9⟩ := k2 _ _ _ _ _ (h3 i) _ (hτ i)
  refine ⟨⟨(w i).1, (injective_iff_map_eq_zero _).2 fun η h => ?_⟩, funext fun k => ?_⟩
  · have r := fun k => (fd_row (Φ := fun x => update (Φ x) a (ρ x)) (differentiableAt_pi.2 fun k => by
      by_cases e : k = a
      · simpa only [e, update_self] using dρ _ (w i).1
      · simpa only [update_of_ne e] using differentiableAt_pi.1 (dΦ _ (w i).1) k) η k).symm.trans (congrFun h k)
    have e : η = fderiv ℝ Φ (σ i (τ i)) η a • ζ := (hL.2.2 _ (w i).1).1 (funext fun k => by
      rw [map_smul, h9]
      by_cases e : k = a
      · simp [e]
      · simpa [e, fd_row (dΦ _ (w i).1)] using r k)
    have r' : fderiv ℝ ρ (σ i (τ i)) η = 0 := by simpa only [update_self, Pi.zero_apply] using r a
    rw [e, map_smul, smul_eq_mul, mul_eq_zero] at r'
    rw [e, r'.resolve_right fun h => h6 (mem_iUnion.2 ⟨i, τ i,
      ((dρ _ (w i).1).hasFDerivAt.comp_hasDerivAt _ h8).congr_deriv h, h7 i⟩), zero_smul]
  · by_cases e : k = a
    · simp only [e, update_self]; exact h7 i
    · simp [e, (w i).2]

end SiegelEffective.AV

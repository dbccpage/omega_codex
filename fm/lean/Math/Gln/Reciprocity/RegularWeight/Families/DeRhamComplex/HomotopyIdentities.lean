import Gln.Reciprocity.RegularWeight.Families.Classicality.MixedTwistedModules
import Gln.Reciprocity.RegularWeight.Families.DeRhamComplex.FormMatrices
import Gln.Reciprocity.RegularWeight.Families.DistributionModules.DoubleCosetContraction

namespace PhiModuleTheory.O.PartialEulerHomotopy
open ChangeOfWeight.TateRestrictedSeries ChangeOfWeight.NullFamilyForms ChangeOfWeight.RestrictedSeriesDerivative PhiModuleTheory.O.BasisFormRows Finset

section
variable {B : Type} [CommRing B] {I : Ideal B} [IsAdicComplete I B] {ι : Type} [LinearOrder ι]
  [Fintype ι] {C β : Type} [Fintype C] [Fintype β] (P : ι → Prop) [DecidablePred P]

theorem isNull_row {tgt : C → C} {Rm : Matrix β β B} {Φ : C → (ι →₀ ℕ) → Finset ι → FormCoefficients ι B}
    {n m : ℕ} (j : PartialFormIndex C ι β P n) (hΦ : ∀ c, IsResF I (Φ c j.1.2 j.2.2.1)) :
    IsNull I (fun l : PartialFormIndex C ι β P m => PartialFormOperationMatrix tgt Rm Φ j l) :=
  (isNull_partialFormOperationMatrix_mul tgt Rm Φ j hΦ (fun _ => (1 : B))).mono fun _ _ h => by simpa using h

theorem isNull_dRow {n : ℕ} (j : PartialFormIndex C ι β P n) : IsNull I (fun l => partialDeRhamMatrix₃ (B := B) j l) := by
  obtain ⟨S, hS⟩ := partialDeRhamMatrix_finite_support (B := B) j
  exact IsNull.of_support S hS

theorem partial_homotopy_identity_succ (tgt : C → C) (Rm : Matrix β β B) (aff : C → ι → RestrictedSeriesSubalgebra I ι)
    (hblk : ∀ c k i, ¬(P k ↔ P i) → jac I (aff c) k i = 0) (g : C → RestrictedSeriesSubalgebra I ι)
    (hg : ∀ c l, MvPowerSeries.coeff l (g c : MvPowerSeries ι B) ≠ 0 → ∀ v, l v ≠ 0 → ¬P v)
    {Q : ℕ → B} {ϖ pc : B} (hQ : ∀ m : ℕ, ((m : B) + 1) * Q m = ϖ ^ (m + 1) * pc) {k : ℕ}
    (μ : PartialFormIndex C ι β P (k + 1) → B)
    (hker : ∀ m : PartialFormIndex C ι β P k, adicSum₂ I (fun l => partialDeRhamMatrix₃ m l * μ l) = 0) (j' : PartialFormIndex C ι β P (k + 1)) :
    adicSum₂ I (fun i : PartialFormIndex C ι β P (k + 1 + 1) => partialDeRhamMatrix₃ j' i * adicSum₂ I (fun l =>
      PartialFormOperationMatrix tgt Rm (fun c m K => partialHomotopy P Q (coeffs (g c • pbR I (aff c) (basisRestrictedForm m K)))) i l * μ l)) =
    pc * adicSum₂ I (fun l =>
      PartialFormOperationMatrix tgt Rm (fun c m K => rhoP P ϖ (coeffs (g c • pbR I (aff c) (basisRestrictedForm m K)))) j' l * μ l) := by
  classical
  have hR : ∀ c (m : ι →₀ ℕ) (K : Finset ι),
      IsResF I (coeffs (g c • pbR I (aff c) (basisRestrictedForm (I := I) m K))) := fun c m K => isResF_coeffs _
  rw [PhiModuleTheory.D.AdicPairingComposition.adicSum_mul_adicSum_assoc (isNull_dRow P j')
    (fun i => isNull_row P i fun c => isResF_partialHomotopy P (hR c _ _) Q) μ]
  simp_rw [partialDeRhamMatrix_mul_homotopy P tgt Rm aff hblk g hg Q j']
  have hzero := PhiModuleTheory.D.AdicPairingComposition.adicSum_mul_adicSum_assoc (I := I)
    (T := fun m => PartialFormOperationMatrix tgt Rm (fun c m K => partialHomotopy P Q (coeffs (g c • pbR I (aff c) (basisRestrictedForm m K)))) j' m)
    (K := fun m l => partialDeRhamMatrix₃ m l) (isNull_row P j' fun c => isResF_partialHomotopy P (hR c _ _) Q)
    (fun m => isNull_dRow P m) μ
  simp_rw [hker, mul_zero, operationMatrix_mul_partialDeRhamMatrix] at hzero
  rw [nsum_eq_sum_of_support_subset (∅ : Finset (PartialFormIndex C ι β P k)) (fun _ _ => rfl), Finset.sum_empty] at hzero
  have nA := isNull_partialFormOperationMatrix_mul (I := I) tgt Rm
    (fun c m K => partialHomotopy P Q (deRhamDifferential₂ (coeffs (g c • pbR I (aff c) (basisRestrictedForm m K))))) j'
    (fun c => isResF_partialHomotopy P (hR c _ _).deRhamDifferential_restricted Q) μ
  have nB := isNull_partialFormOperationMatrix_mul (I := I) tgt Rm
    (fun c m K => deRhamDifferential₂ (partialHomotopy P Q (coeffs (g c • pbR I (aff c) (basisRestrictedForm m K))))) j'
    (fun c => (isResF_partialHomotopy P (hR c _ _) Q).deRhamDifferential_restricted) μ
  have nR := isNull_partialFormOperationMatrix_mul (I := I) tgt Rm
    (fun c m K => rhoP P ϖ (coeffs (g c • pbR I (aff c) (basisRestrictedForm m K)))) j'
    (fun c => isRestrictedForm_partialRescaling P (hR c _ _) ϖ) μ
  have hsum := nsum_add_of_isNull nA nB
  rw [← hzero, add_zero] at hsum
  rw [← hsum, ← nsum_mul_left_of_isNull nR]
  congr 1
  funext l
  simp only [Pi.add_apply, PartialFormOperationMatrix]
  split_ifs
  · have hw : 0 < partialFormWeight P l.2.2.1 l.1.2 := by
      have hf : l.2.2.1.filter P = l.2.2.1 := Finset.filter_true_of_mem l.2.2.2.2
      unfold partialFormWeight
      rw [hf, l.2.2.2.1]
      omega
    have hc := cartan_partialHomotopy_dR_add_dR_of_weight_pos P hQ (coeffs (g l.1.1 • pbR I (aff l.1.1) (basisRestrictedForm j'.1.2 j'.2.2.1))) _ _ hw
    linear_combination Rm l.2.1 j'.2.1 * μ l * hc
  · ring

theorem partialHomotopy_degree_zero (tgt : C → C) (Rm : Matrix β β B) (aff : C → ι → RestrictedSeriesSubalgebra I ι)
    (hblk : ∀ c k i, ¬(P k ↔ P i) → jac I (aff c) k i = 0) (g : C → RestrictedSeriesSubalgebra I ι)
    (hg : ∀ c l, MvPowerSeries.coeff l (g c : MvPowerSeries ι B) ≠ 0 → ∀ v, l v ≠ 0 → ¬P v)
    {Q : ℕ → B} {ϖ pc : B} (hQ : ∀ m : ℕ, ((m : B) + 1) * Q m = ϖ ^ (m + 1) * pc)
    (μ : PartialFormIndex C ι β P 0 → B) (h0 : ∀ l : PartialFormIndex C ι β P 0, (∀ v, P v → l.1.2 v = 0) → μ l = 0)
    (j' : PartialFormIndex C ι β P 0) :
    adicSum₂ I (fun i : PartialFormIndex C ι β P 1 => partialDeRhamMatrix₃ j' i * adicSum₂ I (fun l =>
      PartialFormOperationMatrix tgt Rm (fun c m K => partialHomotopy P Q (coeffs (g c • pbR I (aff c) (basisRestrictedForm m K)))) i l * μ l)) =
    pc * adicSum₂ I (fun l =>
      PartialFormOperationMatrix tgt Rm (fun c m K => rhoP P ϖ (coeffs (g c • pbR I (aff c) (basisRestrictedForm m K)))) j' l * μ l) := by
  classical
  have hR : ∀ c (m : ι →₀ ℕ) (K : Finset ι),
      IsResF I (coeffs (g c • pbR I (aff c) (basisRestrictedForm (I := I) m K))) := fun c m K => isResF_coeffs _
  rw [PhiModuleTheory.D.AdicPairingComposition.adicSum_mul_adicSum_assoc (isNull_dRow P j')
    (fun i => isNull_row P i fun c => isResF_partialHomotopy P (hR c _ _) Q) μ]
  simp_rw [partialDeRhamMatrix_mul_homotopy P tgt Rm aff hblk g hg Q j']
  have nR := isNull_partialFormOperationMatrix_mul (I := I) tgt Rm
    (fun c m K => rhoP P ϖ (coeffs (g c • pbR I (aff c) (basisRestrictedForm m K)))) j'
    (fun c => isRestrictedForm_partialRescaling P (hR c _ _) ϖ) μ
  rw [← nsum_mul_left_of_isNull nR]
  congr 1
  funext l
  by_cases hl : ∀ v, P v → l.1.2 v = 0
  · rw [h0 l hl]
    ring
  · obtain ⟨v, hv, hlv⟩ : ∃ v, P v ∧ l.1.2 v ≠ 0 := by
      by_contra hc
      exact hl fun v hv => by_contra fun hn => hc ⟨v, hv, hn⟩
    have hK : l.2.2.1 = ∅ := Finset.card_eq_zero.mp l.2.2.2.1
    have hw : 0 < partialFormWeight P ∅ l.1.2 := by
      have := Finset.single_le_sum (f := fun i => l.1.2 i) (fun i _ => Nat.zero_le _)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩)
      unfold partialFormWeight
      omega
    simp only [PartialFormOperationMatrix]
    split_ifs
    · have hc := cartan_partialHomotopy_dR_add_dR_of_weight_pos P hQ (coeffs (g l.1.1 • pbR I (aff l.1.1) (basisRestrictedForm j'.1.2 j'.2.2.1))) _ _ hw
      rw [dR_apply_empty, add_zero] at hc
      rw [hK]
      linear_combination Rm l.2.1 j'.2.1 * μ l * hc
    · ring
end

end PhiModuleTheory.O.PartialEulerHomotopy

namespace PhiModuleTheory.O
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries ChangeOfWeight.NullFamilyForms ChangeOfWeight.RestrictedSeriesDerivative PhiModuleTheory.D PhiModuleTheory.O.BasisFormRows PhiModuleTheory.O.PartialEulerHomotopy

theorem torsD : PartialDeRhamHomotopy := by
  intro F _ O _ L s S D _ _ A _ ϖ 𝔪 B _ _ _ _ β _ _ R g ch p c M ε bd hF hDM hbd hch htf hP
  classical
  let _ : Fintype (Cos L s) := @Fintype.ofFinite _ hF.base.hyp.fin
  choose k0 M' hk using hch
  choose Q hQ using hP
  set P : PositiveRootVariables L S → Prop := fun v => v.1.1 ∈ D with hPdef
  have hblk : ∀ c' v w, ¬(P v ↔ P w) → algebraMap A B ϖ * M' c' v w = 0 := by
    intro c' v w h
    have hne : v.1 ≠ w.1 := by
      intro e
      apply h
      simp only [hPdef]
      rw [e]
    have hcoef : MvPowerSeries.coeff (Finsupp.single w 1)
        ((ch L.t0 c').2 v : MvPowerSeries (PositiveRootVariables L S) B) = algebraMap A B ϖ * M' c' v w := by
      rw [hk c' v, map_add, MvPowerSeries.coeff_C,
        if_neg (Finsupp.single_ne_zero.mpr one_ne_zero), zero_add, map_sum,
        Finset.sum_eq_single w]
      · rw [MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X, if_pos rfl, mul_one]
      · intro b _ hb
        rw [MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X,
          if_neg (by rw [Finsupp.single_left_inj one_ne_zero]; exact fun e => hb e.symm), mul_zero]
      · intro hw
        exact absurd (Finset.mem_univ w) hw
    by_contra hnz
    have := hF.spl L.t0 L.t0_mem c' v (Finsupp.single w 1) (by rw [hcoef]; exact hnz) w (by simp)
    exact hne this.symm
  have hg : ∀ c' l, MvPowerSeries.coeff l (g L.t0 c' : MvPowerSeries (PositiveRootVariables L S) B) ≠ 0 →
      ∀ v, l v ≠ 0 → ¬P v := fun c' l hl v hv => hF.par L.t0 L.t0_mem c' l hl v hv
  have hjb : ∀ (c' : Cos L s) k i, ¬(P k ↔ P i) → jac (Ideal.span {algebraMap A B ϖ})
      (affineSeriesMap (I := Ideal.span {algebraMap A B ϖ}) (k0 c') (blockDiagonalLinearPart P (algebraMap A B ϖ) (M' c'))) k i = 0 :=
    fun c' k i h => jac_blk P _ _ _ k i h
  have hbF : ∀ (l : PositiveRootVariables L S →₀ ℕ) (K : Finset (PositiveRootVariables L S)), bForm (B := B) L S ϖ l K =
      basisRestrictedForm (I := Ideal.span {algebraMap A B ϖ}) l K := by
    intro l K
    funext K'
    unfold bForm basisRestrictedForm
    by_cases h : K' = K
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]
  have hdMat : ∀ n (j : FxD L s S D β n) i, partialDeRhamMatrix₂ (B := B) L s S D ϖ n j i = partialDeRhamMatrix₃ (P := P) j i := by
    intro n j i
    simp only [partialDeRhamMatrix₂, partialDeRhamMatrix₃, hbF, coeff_dRes', coeffs_basisRestrictedForm]
    split_ifs <;> rfl
  have hK : ∀ n (j l : FxD L s S D β n), partialFormKernel L s S D ϖ R g ch n L.t0 j l =
      PartialFormOperationMatrix (P := P) (fun c' => (ch L.t0 c').1) (R L.t0)
        (fun c' m K => rhoP P (algebraMap A B ϖ) (coeffs (g L.t0 c' • pbR (Ideal.span {algebraMap A B ϖ})
          (affineSeriesMap (k0 c') (blockDiagonalLinearPart P (algebraMap A B ϖ) (M' c'))) (basisRestrictedForm m K)))) j l := by
    intro n j l
    simp only [partialFormKernel, PartialFormOperationMatrix, hbF]
    split_ifs
    · congr 1
      have e := coeffs_g_chart P (algebraMap A B ϖ) (k0 l.1.1) (M' l.1.1) (ch L.t0 l.1.1).2
        (hk l.1.1) (hblk l.1.1) (hg l.1.1) (basisRestrictedForm (I := Ideal.span {algebraMap A B ϖ}) j.1.2 j.2.2.1)
      exact congrFun (congrFun e l.2.2.1) l.1.2
    · rfl
  have hsm : ∀ (b : B), ((p : ℕ) : A) ^ c • b = (p : B) ^ c * b := fun b => by
    rw [Algebra.smul_def, map_pow, map_natCast]
  refine ⟨fun x hx => ?_, fun k x hx => ?_⟩
  · refine ⟨(ε 1).symm (fun i => pair ϖ (PartialFormOperationMatrix (P := P) (fun c' => (ch L.t0 c').1) (R L.t0)
      (fun c' m K => partialHomotopy P Q (coeffs (g L.t0 c' • pbR (Ideal.span {algebraMap A B ϖ})
        (affineSeriesMap (k0 c') (blockDiagonalLinearPart P (algebraMap A B ϖ) (M' c'))) (basisRestrictedForm m K)))) i) (ε 0 x)), ?_⟩
    apply (ε 0).injective
    funext j'
    rw [hbd 0 _ j', LinearEquiv.apply_symm_apply, LinearEquiv.map_smul, Pi.smul_apply, (hDM 0).act, hsm]
    unfold pair
    simp only [hdMat, hK]
    exact partialHomotopy_degree_zero P _ _ _ hjb (g L.t0) hg hQ (ε 0 x) hx j'
  · have hker : ∀ m : FxD L s S D β k, adicSum₂ (Ideal.span {algebraMap A B ϖ})
        (fun l => partialDeRhamMatrix₃ (P := P) m l * ε (k + 1) x l) = 0 := by
      intro m
      have h := hbd k x m
      rw [LinearMap.mem_ker.mp hx, map_zero] at h
      unfold pair at h
      simp only [hdMat] at h
      exact h.symm
    refine ⟨(ε (k + 1 + 1)).symm (fun i => pair ϖ (PartialFormOperationMatrix (P := P) (fun c' => (ch L.t0 c').1) (R L.t0)
      (fun c' m K => partialHomotopy P Q (coeffs (g L.t0 c' • pbR (Ideal.span {algebraMap A B ϖ})
        (affineSeriesMap (k0 c') (blockDiagonalLinearPart P (algebraMap A B ϖ) (M' c'))) (basisRestrictedForm m K)))) i) (ε (k + 1) x)), ?_⟩
    apply (ε (k + 1)).injective
    funext j'
    rw [hbd (k + 1) _ j', LinearEquiv.apply_symm_apply, LinearEquiv.map_smul, Pi.smul_apply,
      (hDM (k + 1)).act, hsm]
    unfold pair
    simp only [hdMat, hK]
    exact partial_homotopy_identity_succ P _ _ _ hjb (g L.t0) hg hQ (ε (k + 1) x) hker j'

end PhiModuleTheory.O

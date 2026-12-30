import Gln.Reciprocity.RegularWeight.Families.DeRhamComplex.CartanHomotopy
import Gln.Reciprocity.RegularWeight.Families.DeRhamComplex.WeightedBounds

namespace PhiModuleTheory.O.PartialEulerHomotopy
open ChangeOfWeight.TateRestrictedSeries ChangeOfWeight.NullFamilyForms ChangeOfWeight.RestrictedSeriesDerivative PhiModuleTheory.O.BasisFormRows Finset

section
variable {B : Type} [CommRing B] {I : Ideal B} {ι : Type} [LinearOrder ι] [Fintype ι]

noncomputable def diagonalRescaling (c : ι → B) : ι → RestrictedSeriesSubalgebra I ι :=
  fun i => ⟨MvPowerSeries.C (c i) * MvPowerSeries.X i, (isRes_C (c i)).mul (isRes_X i)⟩

def partialScaleFactor (P : ι → Prop) [DecidablePred P] (ϖ : B) : ι → B := fun v => if P v then ϖ else 1

theorem mpow_diagonalRescaling (c : ι → B) (j : ι →₀ ℕ) :
    seriesMonomial₂ (fun i => ((diagonalRescaling (I := I) c i : RestrictedSeriesSubalgebra I ι) : MvPowerSeries ι B)) j =
      MvPowerSeries.C (monomialValue₄ c j) * MvPowerSeries.monomial j 1 := by
  classical
  simp only [seriesMonomial₂, diagonalRescaling]
  simp_rw [mul_pow, ← map_pow]
  rw [Finsupp.prod_mul, ← map_finsuppProd MvPowerSeries.C j (fun i e => c i ^ e), prod_X_pow_eq_monomial₂]
  rfl

variable [IsAdicComplete I B]

theorem coeff_substA_diagonalRescaling (c : ι → B) (f : RestrictedSeriesSubalgebra I ι) (j : ι →₀ ℕ) :
    MvPowerSeries.coeff j ((substA I (diagonalRescaling c) f : RestrictedSeriesSubalgebra I ι) : MvPowerSeries ι B) =
      monomialValue₄ c j * MvPowerSeries.coeff j (f : MvPowerSeries ι B) := by
  classical
  show MvPowerSeries.coeff j (substF I (fun i => ((diagonalRescaling (I := I) c i : RestrictedSeriesSubalgebra I ι) : MvPowerSeries ι B))
    (f : MvPowerSeries ι B)) = _
  rw [coeff_substF, nsum_eq_sum_of_support_subset {j}]
  · rw [Finset.sum_singleton, mpow_diagonalRescaling, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_monomial,
      if_pos rfl]
    ring
  · intro j' hj'
    rw [mpow_diagonalRescaling, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_monomial,
      if_neg (fun e => hj' (by rw [e]; exact Finset.mem_singleton_self _))]
    ring

theorem jac_diagonalRescaling (c : ι → B) : jac I (diagonalRescaling (I := I) c) = fun k i => c k • (kron k i : RestrictedSeriesSubalgebra I ι) := by
  funext k i
  have h0 : jac I (identityCoordinates (I := I) (ι := ι)) = (kron : ι → ι → RestrictedSeriesSubalgebra I ι) := jac_identityCoordinates
  have h := congrFun (congrFun h0 k) i
  have e : diagonalRescaling (I := I) c k = c k • identityCoordinates k := by
    apply Subtype.ext
    rw [Subalgebra.coe_smul, MvPowerSeries.smul_eq_C_mul]
    rfl
  rw [← h, jac, jac, e, Derivation.map_smul]

end

section
variable {R : Type} [CommRing R] {ι : Type} [LinearOrder ι]

theorem sortedWedge_diag (c : ι → R) (K : Finset ι) :
    sortedWedge (fun k i => c k * kron k i) K = (∏ k ∈ K, c k) • (eK K : Form ι R) := by
  induction K using Finset.induction_on_min with
  | empty => rw [sortedWedge_empty, Finset.prod_empty, one_smul]
  | insert m s hm ih =>
    have hms : m ∉ s := fun h => lt_irrefl m (hm m h)
    rw [sortedWedge_insert_min _ hm, ih, wedge1_smul_left, wedge1_smul_right, wedgeOne_kronecker_basisForm hm,
      Finset.prod_insert hms, smul_smul]

theorem finsetMinor_diag (c : ι → R) (K L : Finset ι) :
    finsetMinor (fun k i => c k * kron k i) K L = if L = K then ∏ k ∈ K, c k else 0 := by
  rw [← sortedWedge_eq_finsetMinor, sortedWedge_diag]
  simp only [Pi.smul_apply, smul_eq_mul, eK]
  split_ifs <;> simp

theorem finsetMinor_blk (P : ι → Prop) {a : ι → ι → R} (ha : ∀ k i, ¬(P k ↔ P i) → a k i = 0)
    {K L : Finset ι} (hL : ∀ v ∈ L, P v) {k : ι} (hk : k ∈ K) (hnk : ¬P k) : finsetMinor a K L = 0 := by
  unfold finsetMinor
  split_ifs with h
  · have hr : k ∈ Set.range (K.orderEmbOfFin h) := by
      rw [Finset.range_orderEmbOfFin]
      exact hk
    obtain ⟨p0, hp0⟩ := hr
    refine Matrix.det_eq_zero_of_row_eq_zero p0 fun q => ?_
    simp only [Matrix.of_apply, hp0]
    exact ha _ _ fun hiff => hnk (hiff.mpr (hL _ (Finset.orderEmbOfFin_mem L rfl q)))
  · rfl
end

section
variable {B : Type} [CommRing B] {I : Ideal B} {ι : Type} [LinearOrder ι] [Fintype ι]
  [IsAdicComplete I B] (P : ι → Prop) [DecidablePred P]

theorem prod_partialScaleFactor_mul (ϖ : B) (L : Finset ι) (j : ι →₀ ℕ) :
    (∏ v ∈ L, partialScaleFactor P ϖ v) * monomialValue₄ (partialScaleFactor P ϖ) j = ϖ ^ partialFormWeight P L j := by
  unfold monomialValue₄ partialScaleFactor partialFormWeight
  rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _), Finset.prod_ite, Finset.prod_const,
    Finset.prod_const_one, mul_one]
  have e : (∏ i, (if P i then ϖ else 1) ^ j i) = ∏ i, (if P i then ϖ ^ j i else 1) :=
    Finset.prod_congr rfl fun i _ => by split_ifs <;> simp
  rw [e, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_pow_eq_pow_sum, pow_add, mul_comm]

theorem coeffs_pbR_diagonalRescaling (ϖ : B) (η : Finset ι → RestrictedSeriesSubalgebra I ι) :
    coeffs (pbR I (diagonalRescaling (partialScaleFactor P ϖ)) η) = rhoP P ϖ (coeffs η) := by
  classical
  funext L j
  show MvPowerSeries.coeff j ((pbR I (diagonalRescaling (partialScaleFactor P ϖ)) η L : RestrictedSeriesSubalgebra I ι) : MvPowerSeries ι B) =
    ϖ ^ (partialFormWeight P L j) * MvPowerSeries.coeff j ((η L : RestrictedSeriesSubalgebra I ι) : MvPowerSeries ι B)
  have hj : jac I (diagonalRescaling (I := I) (partialScaleFactor P ϖ)) = fun k i =>
      algebraMap B (RestrictedSeriesSubalgebra I ι) (partialScaleFactor P ϖ k) * (kron k i : RestrictedSeriesSubalgebra I ι) := by
    rw [jac_diagonalRescaling]
    funext k i
    rw [Algebra.smul_def]
  rw [pbR_apply_minor, hj]
  simp_rw [finsetMinor_diag]
  rw [Finset.sum_eq_single L]
  · rw [if_pos rfl, ← map_prod, Subalgebra.coe_mul, Subalgebra.coe_algebraMap,
      show (algebraMap B (MvPowerSeries ι B) _) = MvPowerSeries.C _ from rfl,
      MvPowerSeries.coeff_mul_C, coeff_substA_diagonalRescaling, ← prod_partialScaleFactor_mul P ϖ L j]
    ring
  · intro K _ hK
    rw [if_neg (Ne.symm hK), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ L) h

theorem jacobian_affineMap (k₀ : ι → B) (M : ι → ι → B) (k i : ι) :
    jac I (affineSeriesMap (I := I) k₀ M) k i = algebraMap B (RestrictedSeriesSubalgebra I ι) (M k i) := by
  have h0 : ∀ w, pdR I i (identityCoordinates (I := I) w) = kron w i := fun w =>
    congrFun (congrFun (jac_identityCoordinates (I := I) (ι := ι)) w) i
  simp only [jac, affineSeriesMap, map_add, Derivation.map_algebraMap, zero_add, map_sum, Derivation.map_smul, h0]
  simp only [kron, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Algebra.algebraMap_eq_smul_one]

def RestrictedAgreeOnPartial (ω ω' : Finset ι → RestrictedSeriesSubalgebra I ι) : Prop := ∀ K : Finset ι, (∀ v ∈ K, P v) → ω K = ω' K

theorem agreeOnPartial_coeffs {ω ω' : Finset ι → RestrictedSeriesSubalgebra I ι} (h : RestrictedAgreeOnPartial P ω ω') : AgreeOnPartialComponents P (coeffs ω) (coeffs ω') := by
  intro K hK
  funext j
  simp only [coeffs, h K hK]

theorem restrictedAgreeOnPartial_pbR {y : ι → RestrictedSeriesSubalgebra I ι} (hy : ∀ k i, ¬(P k ↔ P i) → jac I y k i = 0)
    {ω ω' : Finset ι → RestrictedSeriesSubalgebra I ι} (h : RestrictedAgreeOnPartial P ω ω') : RestrictedAgreeOnPartial P (pbR I y ω) (pbR I y ω') := by
  intro L hL
  rw [pbR_apply_minor, pbR_apply_minor]
  refine Finset.sum_congr rfl fun K _ => ?_
  by_cases hK : ∀ v ∈ K, P v
  · rw [h K hK]
  · obtain ⟨k, hk, hnk⟩ : ∃ k ∈ K, ¬P k := by
      by_contra hc
      exact hK fun v hv => by_contra fun hn => hc ⟨v, hv, hn⟩
    rw [finsetMinor_blk P hy hL hk hnk, mul_zero, mul_zero]
end

end PhiModuleTheory.O.PartialEulerHomotopy

namespace PhiModuleTheory.O.PartialEulerHomotopy
open ChangeOfWeight.TateRestrictedSeries ChangeOfWeight.NullFamilyForms ChangeOfWeight.RestrictedSeriesDerivative PhiModuleTheory.O.BasisFormRows Finset

section
variable {B : Type} [CommRing B] {I : Ideal B} {ι : Type} [LinearOrder ι] [Fintype ι]
  [IsAdicComplete I B] (P : ι → Prop) [DecidablePred P]

theorem substA_diagonalRescaling_aff (c : ι → B) (k₀ : ι → B) (M : ι → ι → B) (v : ι) :
    ((substA I (diagonalRescaling c) (affineSeriesMap k₀ M v) : RestrictedSeriesSubalgebra I ι) : MvPowerSeries ι B) =
      MvPowerSeries.C (k₀ v) + ∑ w, MvPowerSeries.C (M v w * c w) * MvPowerSeries.X w := by
  have hx : ∀ w : ι, substA I (diagonalRescaling (I := I) c) (identityCoordinates w) = diagonalRescaling c w := fun w =>
    Subtype.ext (substF_X _ w)
  simp only [affineSeriesMap, map_add, AlgHom.commutes, map_sum, map_smul, hx]
  rw [Subalgebra.coe_add, Subalgebra.coe_algebraMap, AddSubmonoidClass.coe_finsetSum]
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Subalgebra.coe_smul, MvPowerSeries.smul_eq_C_mul]
  simp only [diagonalRescaling, map_mul]
  ring

def blockDiagonalLinearPart (ϖ : B) (M' : ι → ι → B) : ι → ι → B := fun v w =>
  if (P v ↔ P w) then (if P w then M' v w else ϖ * M' v w) else 0

theorem chart_eq (ϖ : B) (k₀ : ι → B) (M' : ι → ι → B) (y : ι → RestrictedSeriesSubalgebra I ι)
    (hy : ∀ v, (y v : MvPowerSeries ι B) =
      MvPowerSeries.C (k₀ v) + ∑ w, MvPowerSeries.C (ϖ * M' v w) * MvPowerSeries.X w)
    (hblk : ∀ v w, ¬(P v ↔ P w) → ϖ * M' v w = 0) :
    y = fun v => substA I (diagonalRescaling (partialScaleFactor P ϖ)) (affineSeriesMap k₀ (blockDiagonalLinearPart P ϖ M') v) := by
  funext v
  apply Subtype.ext
  rw [hy, substA_diagonalRescaling_aff]
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  congr 2
  unfold blockDiagonalLinearPart partialScaleFactor
  by_cases h : (P v ↔ P w)
  · by_cases hw : P w
    · simp only [h, hw, if_true]
      ring
    · simp only [h, hw, if_true, if_false]
      ring
  · simp only [h, if_false, zero_mul]
    exact hblk v w h

theorem coeffs_pullback_eq_partialRescaling (ϖ : B) (k₀ : ι → B) (M' : ι → ι → B) (y : ι → RestrictedSeriesSubalgebra I ι)
    (hy : ∀ v, (y v : MvPowerSeries ι B) =
      MvPowerSeries.C (k₀ v) + ∑ w, MvPowerSeries.C (ϖ * M' v w) * MvPowerSeries.X w)
    (hblk : ∀ v w, ¬(P v ↔ P w) → ϖ * M' v w = 0) (ω : Finset ι → RestrictedSeriesSubalgebra I ι) :
    coeffs (pbR I y ω) = rhoP P ϖ (coeffs (pbR I (affineSeriesMap k₀ (blockDiagonalLinearPart P ϖ M')) ω)) := by
  rw [chart_eq P ϖ k₀ M' y hy hblk, ← pbR_comp, coeffs_pbR_diagonalRescaling]

theorem jac_blk (ϖ : B) (k₀ : ι → B) (M' : ι → ι → B) (k i : ι) (h : ¬(P k ↔ P i)) :
    jac I (affineSeriesMap (I := I) k₀ (blockDiagonalLinearPart P ϖ M')) k i = 0 := by
  rw [jacobian_affineMap]
  simp only [blockDiagonalLinearPart, h, if_false, map_zero]

variable {P}

theorem pderiv_eq_zero_of_free_of_partial_variables {g : RestrictedSeriesSubalgebra I ι}
    (hg : ∀ l, MvPowerSeries.coeff l (g : MvPowerSeries ι B) ≠ 0 → ∀ v, l v ≠ 0 → ¬P v)
    {i : ι} (hi : P i) : pdR I i g = 0 := by
  apply Subtype.ext
  ext j
  rw [coe_pdR_eq_pderiv, MvPowerSeries.coeff_pderiv]
  have h0 : MvPowerSeries.coeff (j + Finsupp.single i 1) (g : MvPowerSeries ι B) = 0 := by
    by_contra hne
    exact hg _ hne i (by simp) hi
  rw [h0, zero_mul]
  rfl

theorem restrictedAgreeOnPartial_dRes_smul {g : RestrictedSeriesSubalgebra I ι}
    (hg : ∀ l, MvPowerSeries.coeff l (g : MvPowerSeries ι B) ≠ 0 → ∀ v, l v ≠ 0 → ¬P v)
    (η : Finset ι → RestrictedSeriesSubalgebra I ι) : RestrictedAgreeOnPartial P (dRes (g • η)) (g • dRes η) := by
  intro K hK
  rw [dRes_eq_dF, dRes_eq_dF, exteriorDeriv_form_smul]
  simp only [Pi.add_apply, wedge1, grad]
  rw [Finset.sum_eq_zero fun i hi => by rw [pderiv_eq_zero_of_free_of_partial_variables hg (hK i hi), zero_mul, mul_zero], zero_add]

theorem coeff_mul_eq_pow_partialFormWeight_mul {g f f' : MvPowerSeries ι B}
    (hg : ∀ l, MvPowerSeries.coeff l g ≠ 0 → ∀ v, l v ≠ 0 → ¬P v) (ϖ : B) (K : Finset ι)
    (hf : ∀ b, MvPowerSeries.coeff b f = ϖ ^ partialFormWeight P K b * MvPowerSeries.coeff b f') (m : ι →₀ ℕ) :
    MvPowerSeries.coeff m (g * f) = ϖ ^ partialFormWeight P K m * MvPowerSeries.coeff m (g * f') := by
  rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [hf]
  by_cases hgp : MvPowerSeries.coeff p.1 g = 0
  · rw [hgp, zero_mul, zero_mul, mul_zero]
  · have hm := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have hw : partialFormWeight P K p.2 = partialFormWeight P K m := by
      unfold partialFormWeight
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← hm, Finsupp.add_apply]
      have : p.1 i = 0 := by
        by_contra h
        exact hg _ hgp i h (Finset.mem_filter.mp hi).2
      omega
    rw [hw]
    ring

variable (P)

theorem coeffs_g_chart (ϖ : B) (k₀ : ι → B) (M' : ι → ι → B) (y : ι → RestrictedSeriesSubalgebra I ι)
    (hy : ∀ v, (y v : MvPowerSeries ι B) =
      MvPowerSeries.C (k₀ v) + ∑ w, MvPowerSeries.C (ϖ * M' v w) * MvPowerSeries.X w)
    (hblk : ∀ v w, ¬(P v ↔ P w) → ϖ * M' v w = 0) {g : RestrictedSeriesSubalgebra I ι}
    (hg : ∀ l, MvPowerSeries.coeff l (g : MvPowerSeries ι B) ≠ 0 → ∀ v, l v ≠ 0 → ¬P v)
    (ω : Finset ι → RestrictedSeriesSubalgebra I ι) :
    coeffs (g • pbR I y ω) = rhoP P ϖ (coeffs (g • pbR I (affineSeriesMap k₀ (blockDiagonalLinearPart P ϖ M')) ω)) := by
  have hc := coeffs_pullback_eq_partialRescaling P ϖ k₀ M' y hy hblk ω
  funext L m
  show MvPowerSeries.coeff m (((g * pbR I y ω L : RestrictedSeriesSubalgebra I ι)) : MvPowerSeries ι B) =
    ϖ ^ partialFormWeight P L m * MvPowerSeries.coeff m (((g * pbR I (affineSeriesMap k₀ (blockDiagonalLinearPart P ϖ M')) ω L : RestrictedSeriesSubalgebra I ι)) :
      MvPowerSeries ι B)
  rw [Subalgebra.coe_mul, Subalgebra.coe_mul]
  exact coeff_mul_eq_pow_partialFormWeight_mul hg ϖ L (fun b => congrFun (congrFun hc L) b) m
end

end PhiModuleTheory.O.PartialEulerHomotopy

import Gln.Reciprocity.RegularWeight.RigidGeometry.TateSeries.Derivatives
import Gln.Reciprocity.RegularWeight.RigidGeometry.TateSeries.PoincareLemma
section

namespace PhiModuleTheory.O.BasisFormCoefficients
open ChangeOfWeight ChangeOfWeight.TateRestrictedSeries ChangeOfWeight.NullFamilyForms ChangeOfWeight.RestrictedSeriesDerivative

section
variable {B : Type} [CommRing B] {I : Ideal B} {ι : Type} [LinearOrder ι]

theorem coeff_dRes (ω : Finset ι → RestrictedSeriesSubalgebra I ι) (L : Finset ι) (n : ι →₀ ℕ) :
    MvPowerSeries.coeff n ((dRes ω L : RestrictedSeriesSubalgebra I ι) : MvPowerSeries ι B) =
      ∑ i ∈ L, insertionSign₂ i L * (((n i : B) + 1) *
        MvPowerSeries.coeff (n + Finsupp.single i 1) ((ω (L.erase i) : RestrictedSeriesSubalgebra I ι) : MvPowerSeries ι B)) :=
  rfl

theorem adicSum_eq_sum_of_support_image [IsAdicComplete I B] {J X : Type} (g : J → B) (s : Finset X) (h : X → J)
    (hi : Set.InjOn h s) (hz : ∀ j, g j ≠ 0 → ∃ x ∈ s, h x = j) :
    adicSum₂ I g = ∑ x ∈ s, g (h x) := by
  classical
  rw [nsum_eq_sum_of_support_subset (s.image h), Finset.sum_image (fun x hx y hy e => hi hx hy e)]
  intro j hj
  by_contra hne
  obtain ⟨x, hx, rfl⟩ := hz j hne
  exact hj (Finset.mem_image_of_mem h hx)

theorem isNull_image {J X : Type} (g : J → B) (s : Finset X) (h : X → J)
    (hz : ∀ j, g j ≠ 0 → ∃ x ∈ s, h x = j) : IsNull I g := by
  classical
  refine IsNull.of_support (s.image h) fun j hj => ?_
  by_contra hne
  obtain ⟨x, hx, rfl⟩ := hz j hne
  exact hj (Finset.mem_image_of_mem h hx)

variable [Fintype ι] [IsAdicComplete I B]

theorem formPullback_zero (y : ι → RestrictedSeriesSubalgebra I ι) : pbR I y (0 : Finset ι → RestrictedSeriesSubalgebra I ι) = 0 := by
  have h := pbR_smul y (0 : B) (0 : Finset ι → RestrictedSeriesSubalgebra I ι)
  rwa [zero_smul, zero_smul] at h

theorem formPullback_sum {X : Type} (y : ι → RestrictedSeriesSubalgebra I ι) (s : Finset X) (c : X → B)
    (ω : X → Finset ι → RestrictedSeriesSubalgebra I ι) :
    pbR I y (∑ x ∈ s, c x • ω x) = ∑ x ∈ s, c x • pbR I y (ω x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact formPullback_zero y
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, pbR_add, pbR_smul, ih]

omit [LinearOrder ι] [Fintype ι] [IsAdicComplete I B] in
theorem coeff_sum_form {X : Type} (s : Finset X) (c : X → B) (ω : X → Finset ι → RestrictedSeriesSubalgebra I ι)
    (L : Finset ι) (n : ι →₀ ℕ) :
    MvPowerSeries.coeff n (((∑ x ∈ s, c x • ω x) L : RestrictedSeriesSubalgebra I ι) : MvPowerSeries ι B) =
      ∑ x ∈ s, c x * MvPowerSeries.coeff n ((ω x L : RestrictedSeriesSubalgebra I ι) : MvPowerSeries ι B) := by
  rw [Finset.sum_apply, AddSubmonoidClass.coe_finsetSum, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Pi.smul_apply, Subalgebra.coe_smul, MvPowerSeries.coeff_smul]
end

end PhiModuleTheory.O.BasisFormCoefficients
end
section

namespace PhiModuleTheory.O.PartialDeRhamMatrix
open ChangeOfWeight ChangeOfWeight.TateRestrictedSeries ChangeOfWeight.NullFamilyForms ChangeOfWeight.RestrictedSeriesDerivative

section
variable {B : Type} [CommRing B] {I : Ideal B} {ι : Type} [LinearOrder ι]

omit [LinearOrder ι] in
theorem pderiv_eq_zero_of_coeff (f : RestrictedSeriesSubalgebra I ι) (u : ι)
    (h : ∀ l, MvPowerSeries.coeff l (f : MvPowerSeries ι B) ≠ 0 → l u = 0) : pdR I u f = 0 := by
  apply Subtype.ext
  refine MvPowerSeries.ext fun n => ?_
  rw [coe_pdR_eq_pderiv, MvPowerSeries.coeff_pderiv]
  show _ = MvPowerSeries.coeff n ((0 : RestrictedSeriesSubalgebra I ι) : MvPowerSeries ι B)
  rw [ZeroMemClass.coe_zero, map_zero]
  by_cases h0 : MvPowerSeries.coeff (n + Finsupp.single u 1) (f : MvPowerSeries ι B) = 0
  · rw [h0, zero_mul]
  · have := h _ h0
    rw [Finsupp.add_apply, Finsupp.single_eq_same] at this
    exact absurd this (Nat.succ_ne_zero _)

theorem dRes_mul_left (G : RestrictedSeriesSubalgebra I ι) (Ω : Finset ι → RestrictedSeriesSubalgebra I ι) (M : Finset ι)
    (hG : ∀ u ∈ M, pdR I u G = 0) : dRes (fun K => G * Ω K) M = G * dRes Ω M := by
  rw [dRes_eq_dF, dRes_eq_dF]
  unfold dF
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Derivation.leibniz, hG i hi, smul_zero, add_zero, smul_eq_mul]
  ring

theorem finsetMinor_row_zero {R : Type} [CommRing R] (a : ι → ι → R) (K M : Finset ι) (u : ι) (hu : u ∈ K)
    (h : ∀ w ∈ M, a u w = 0) : finsetMinor a K M = 0 := by
  unfold finsetMinor
  split_ifs with hc
  · have hp : K.orderEmbOfFin hc ((K.orderIsoOfFin hc).symm ⟨u, hu⟩) = u := by
      rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
    refine Matrix.det_eq_zero_of_row_eq_zero ((K.orderIsoOfFin hc).symm ⟨u, hu⟩) fun q => ?_
    rw [Matrix.of_apply, hp]
    exact h _ (Finset.orderEmbOfFin_mem M rfl q)
  · rfl

variable [Fintype ι] [IsAdicComplete I B]

theorem formPullback_single (y : ι → RestrictedSeriesSubalgebra I ι) (ω : Finset ι → RestrictedSeriesSubalgebra I ι) (K M : Finset ι)
    (hω : ∀ K', K' ≠ K → ω K' = 0) : pbR I y ω M = substA I y (ω K) * finsetMinor (jac I y) K M := by
  rw [pbR_apply_minor, Finset.sum_eq_single K]
  · intro K' _ hK'
    rw [hω K' hK', map_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ K) h
end

end PhiModuleTheory.O.PartialDeRhamMatrix
end
section

noncomputable section
namespace PhiModuleTheory.O.DominanceOrderJacobianMinor
open ChangeOfWeight.RestrictedSeriesDerivative

section
variable {ι : Type} [LinearOrder ι] {R : Type} [CommRing R]

theorem sum_orderEmbOfFin {M : Type} [AddCommMonoid M] (s : Finset ι) {k : ℕ} (h : s.card = k) (F : ι → M) :
    ∑ q : Fin k, F (s.orderEmbOfFin h q) = ∑ v ∈ s, F v := by
  conv_rhs => rw [← Finset.map_orderEmbOfFin_univ s h]
  rw [Finset.sum_map]
  rfl

theorem prod_orderEmbOfFin {M : Type} [CommMonoid M] (s : Finset ι) {k : ℕ} (h : s.card = k) (F : ι → M) :
    ∏ q : Fin k, F (s.orderEmbOfFin h q) = ∏ v ∈ s, F v := by
  conv_rhs => rw [← Finset.map_orderEmbOfFin_univ s h]
  rw [Finset.prod_map]
  rfl

theorem exists_orderEmbOfFin_eq (s : Finset ι) {k : ℕ} (h : s.card = k) {v : ι} (hv : v ∈ s) :
    ∃ q, s.orderEmbOfFin h q = v := by
  have : v ∈ Set.range (s.orderEmbOfFin h) := by
    rw [Finset.range_orderEmbOfFin]; exact hv
  exact this

theorem finsetMinor_ne {a : ι → ι → R} {K L : Finset ι} (h : finsetMinor a K L ≠ 0) :
    ∃ hc : K.card = L.card, ∃ σ : Equiv.Perm (Fin L.card),
      ∀ q, a (K.orderEmbOfFin hc (σ q)) (L.orderEmbOfFin rfl q) ≠ 0 := by
  unfold finsetMinor at h
  split_ifs at h with hc
  · refine ⟨hc, ?_⟩
    rw [Matrix.det_apply] at h
    obtain ⟨σ, -, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    refine ⟨σ, fun q hq => hσ ?_⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ q) (by simpa using hq), smul_zero]
  · exact absurd rfl h

theorem finsetMinor_card {a : ι → ι → R} {K L : Finset ι} (h : finsetMinor a K L ≠ 0) : K.card = L.card := by
  obtain ⟨hc, -⟩ := finsetMinor_ne h; exact hc

theorem finsetMinor_col {T : Type} (π : ι → T) {a : ι → ι → R} (ha : ∀ v w, a v w ≠ 0 → π v = π w)
    {K L : Finset ι} (h : finsetMinor a K L ≠ 0) : ∀ w ∈ L, ∃ v ∈ K, π v = π w := by
  obtain ⟨hc, σ, hσ⟩ := finsetMinor_ne h
  intro w hw
  obtain ⟨q, rfl⟩ := exists_orderEmbOfFin_eq L rfl hw
  exact ⟨_, Finset.orderEmbOfFin_mem K hc (σ q), ha _ _ (hσ q)⟩

theorem finsetMinor_row {T : Type} (π : ι → T) {a : ι → ι → R} (ha : ∀ v w, a v w ≠ 0 → π v = π w)
    {K L : Finset ι} (h : finsetMinor a K L ≠ 0) : ∀ v ∈ K, ∃ w ∈ L, π v = π w := by
  obtain ⟨hc, σ, hσ⟩ := finsetMinor_ne h
  intro v hv
  obtain ⟨r, rfl⟩ := exists_orderEmbOfFin_eq K hc hv
  refine ⟨_, Finset.orderEmbOfFin_mem L rfl (σ.symm r), ?_⟩
  have := ha _ _ (hσ (σ.symm r))
  simpa using this
end

section
variable {ι : Type} [LinearOrder ι] [Fintype ι] {R : Type} [CommRing R]

theorem cauchyB (a a' : ι → ι → R) (K L : Finset ι) :
    finsetMinor (fun k i => ∑ m, a k m * a' m i) K L = ∑ M : Finset ι, finsetMinor a K M * finsetMinor a' M L := by
  have h := congrFun (pullback_sortedWedge (RingHom.id R) a a' K) L
  simp only [RingHom.id_apply] at h
  rw [← sortedWedge_eq_finsetMinor, ← h, formPullback_apply]
  simp only [RingHom.id_apply, sortedWedge_eq_finsetMinor]
end

end PhiModuleTheory.O.DominanceOrderJacobianMinor

namespace PhiModuleTheory.O.DominanceOrderJacobianMinor
open ChangeOfWeight.RestrictedSeriesDerivative

section
variable {ι : Type} [LinearOrder ι] {R : Type} [CommRing R] (ω : ι → ℕ)

theorem finsetMinor_tri {a : ι → ι → R} (ha : ∀ v w, a v w ≠ 0 → v = w ∨ ω v < ω w) {K L : Finset ι}
    (h : finsetMinor a K L ≠ 0) : K = L ∨ ∑ v ∈ K, ω v < ∑ v ∈ L, ω v := by
  obtain ⟨hc, σ, hσ⟩ := finsetMinor_ne h
  have hsK : ∑ q, ω (K.orderEmbOfFin hc (σ q)) = ∑ v ∈ K, ω v := by
    rw [Equiv.sum_comp σ (fun q => ω (K.orderEmbOfFin hc q)), sum_orderEmbOfFin]
  have hsL : ∑ q, ω (L.orderEmbOfFin rfl q) = ∑ v ∈ L, ω v := sum_orderEmbOfFin L rfl _
  by_cases hall : ∀ q, K.orderEmbOfFin hc (σ q) = L.orderEmbOfFin rfl q
  · left
    symm
    refine Finset.eq_of_subset_of_card_le (fun w hw => ?_) hc.le
    obtain ⟨q, rfl⟩ := exists_orderEmbOfFin_eq L rfl hw
    rw [← hall q]; exact Finset.orderEmbOfFin_mem K hc _
  · right
    push Not at hall
    obtain ⟨q₀, hq₀⟩ := hall
    rw [← hsK, ← hsL]
    refine Finset.sum_lt_sum (fun q _ => ?_) ⟨q₀, Finset.mem_univ _, ?_⟩
    · rcases ha _ _ (hσ q) with h1 | h1
      · rw [h1]
      · exact h1.le
    · rcases ha _ _ (hσ q₀) with h1 | h1
      · exact absurd h1 hq₀
      · exact h1

theorem finsetMinor_diag {a : ι → ι → R} (ha : ∀ v w, a v w ≠ 0 → v = w ∨ ω v < ω w) (K : Finset ι) :
    finsetMinor a K K = ∏ v ∈ K, a v v := by
  unfold finsetMinor
  rw [dif_pos rfl, Matrix.det_apply, Finset.sum_eq_single (1 : Equiv.Perm (Fin K.card))]
  · simp only [Equiv.Perm.coe_one, id_eq, Equiv.Perm.sign_one, one_smul, Matrix.of_apply]
    exact prod_orderEmbOfFin K rfl (fun v => a v v)
  · intro σ _ hσ
    by_contra hne
    have hf : ∀ q, a (K.orderEmbOfFin rfl (σ q)) (K.orderEmbOfFin rfl q) ≠ 0 := by
      intro q hq
      apply hne
      rw [Finset.prod_eq_zero (Finset.mem_univ q) (by simpa using hq), smul_zero]
    apply hσ
    refine Equiv.ext fun q => ?_
    show σ q = q
    by_contra hq
    have hlt : ∑ q, ω (K.orderEmbOfFin rfl (σ q)) < ∑ q, ω (K.orderEmbOfFin rfl q) := by
      refine Finset.sum_lt_sum (fun r _ => ?_) ⟨q, Finset.mem_univ _, ?_⟩
      · rcases ha _ _ (hf r) with h1 | h1
        · rw [h1]
        · exact h1.le
      · rcases ha _ _ (hf q) with h1 | h1
        · exact absurd ((K.orderEmbOfFin rfl).injective h1) hq
        · exact h1
    rw [Equiv.sum_comp σ (fun q => ω (K.orderEmbOfFin rfl q))] at hlt
    exact lt_irrefl _ hlt
  · intro h; exact absurd (Finset.mem_univ _) h
end

section
variable {ι : Type} [LinearOrder ι] {R : Type} [CommRing R] {T : Type} (π : ι → T) (Q : T → Prop) (k : ℕ)

theorem blk_left {a : ι → ι → R} (ha : ∀ v w, a v w ≠ 0 → π v = π w) {K : Finset ι} (hK : K.card = k)
    (hKQ : ∀ v ∈ K, Q (π v)) (M : Finset ι) (y : R) (h : finsetMinor a K M * y ≠ 0) :
    M.card = k ∧ ∀ v ∈ M, Q (π v) := by
  have h0 : finsetMinor a K M ≠ 0 := left_ne_zero_of_mul h
  refine ⟨(finsetMinor_card h0).symm.trans hK, fun w hw => ?_⟩
  obtain ⟨v, hv, he⟩ := finsetMinor_col π ha h0 w hw
  rw [← he]; exact hKQ v hv

theorem blk_right {a : ι → ι → R} (ha : ∀ v w, a v w ≠ 0 → π v = π w) {L : Finset ι} (hL : L.card = k)
    (hLQ : ∀ v ∈ L, Q (π v)) (M : Finset ι) (y : R) (h : y * finsetMinor a M L ≠ 0) :
    M.card = k ∧ ∀ v ∈ M, Q (π v) := by
  have h0 : finsetMinor a M L ≠ 0 := right_ne_zero_of_mul h
  refine ⟨(finsetMinor_card h0).trans hL, fun v hv => ?_⟩
  obtain ⟨w, hw, he⟩ := finsetMinor_row π ha h0 v hv
  rw [he]; exact hLQ w hw
end

section
variable {ι : Type} [LinearOrder ι] [Fintype ι] {R : Type} [CommRing R] (P : Finset ι → Prop)

omit [LinearOrder ι] in
theorem sum_sub [Fintype (Subtype P)] (F : Finset ι → R) (hF : ∀ M, F M ≠ 0 → P M) :
    ∑ M : Finset ι, F M = ∑ M : Subtype P, F M.1 := by
  classical
  rw [← Finset.sum_filter_of_ne (p := P) (fun M _ h => hF M h)]
  exact Finset.sum_subtype _ (fun M => by simp) F

theorem cauchyBinet_subtype [Fintype (Subtype P)] (a a' : ι → ι → R) (K L : Finset ι)
    (hF : ∀ M, finsetMinor a K M * finsetMinor a' M L ≠ 0 → P M) :
    ∑ M : Subtype P, finsetMinor a K M.1 * finsetMinor a' M.1 L = finsetMinor (fun k i => ∑ m, a k m * a' m i) K L := by
  rw [cauchyB, sum_sub P _ hF]
end

end PhiModuleTheory.O.DominanceOrderJacobianMinor
end
end

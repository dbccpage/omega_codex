import Gln.Reciprocity.FontaineMazur.Cover.WeakCurve.Defs
import Gln.Reciprocity.FontaineMazur.Cover.Product.Slopes
import Gln.Reciprocity.FontaineMazur.Cover.WeakCurve.Shift

noncomputable section

open MeasureTheory Real Set Filter Topology MetricLattice

namespace FontaineMazurTheory.Cover

open Bundle

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {V : Places P law} {G : Ground Λ} {A B A' B' : ℝ} {a c : ℝ → ℝ} {D D' : Pt K → ℝ}

namespace IsFree

theorem deg_le (h : IsFree G V A B D) : deg D ≤ A :=
  let ⟨c, hc, le, hA, _⟩ := h.exists_null
  (h.isDivisor.deg_mono (isDivisor_base hc.nonneg hc.integrable) le).trans ((deg_base c).trans_le hA)

theorem degree_nonneg (h : IsFree G V A B D) : 0 ≤ A := h.isDivisor.deg_nonneg.trans h.deg_le

theorem weight_nonneg (h : IsFree G V A B D) : 0 ≤ B :=
  let ⟨_, hc, _, _, hB⟩ := h.exists_null
  (Weil.wt_nonneg hc.nonneg).trans hB

theorem mono (h : IsFree G V A B D) (hA : A ≤ A') (hB : B ≤ B') : IsFree G V A' B' D :=
  ⟨h.isDivisor, h.exists_null.imp fun _ ⟨hc, le, a, b⟩ => ⟨hc, le, a.trans hA, b.trans hB⟩,
    fun hS lt => (h.slopesGE hS (by linarith)).mono (neg_le_neg hB)⟩

theorem zero : IsFree G V 0 0 0 := by
  refine ⟨.zero, ⟨0, .zero, le_rfl, by simp, by simp⟩, fun hS _ => ?_⟩
  simpa using hS.slopesGE_null .zero

theorem inf (h : IsFree G V A B D) (h' : IsFree G V A B D') : IsFree G V A B (D ⊓ D') := by
  obtain ⟨c, hc, le, hA, hB⟩ := h.exists_null
  obtain ⟨c', hc', le', hA', _⟩ := h'.exists_null
  refine ⟨h.isDivisor.inf h'.isDivisor, ⟨c, hc, inf_le_left.trans le, hA, hB⟩, fun hS lt => ?_⟩
  rw [hS.map_inf_of_admissible h.isDivisor h'.isDivisor ⟨_, (hc.add hc').integrable,
    sup_le (le.trans (base_mono (le_add_of_nonneg_right hc'.nonneg))) (le'.trans (base_mono (le_add_of_nonneg_left hc.nonneg))),
    by rw [Weil.deg_add hc.regular hc'.regular]; linarith⟩]
  exact (h.slopesGE hS lt).sup (h'.slopesGE hS lt)

theorem of_approx (hD : IsDivisor D) (null : ∃ c, Weil.IsNullDivisor c ∧ D ≤ base c ∧ Weil.deg c ≤ A ∧ Weil.wt c ≤ B)
    (h : ∀ ε > 0, ∃ D', IsFree G V A B D' ∧ ∫ x, |D x - D' x| ≤ ε) : IsFree G V A B D := by
  refine ⟨hD, null, fun {E d S} hS lt => ?_⟩
  refine SlopesGE.isClosed.closure_subset (Metric.mem_closure_iff.2 fun ε pos => ?_)
  obtain ⟨D', h', near⟩ := h _ (mul_pos hS.pos (half_pos pos))
  exact ⟨S D', h'.slopesGE hS lt,
    (le_of_mul_le_mul_left ((hS.dist_le hD h'.isDivisor).trans near) hS.pos).trans_lt (half_lt_self pos)⟩

protected theorem right (h : IsFree G V A B D) (k : Pt K) : IsFree G V (k.freq * A) B (right k D) := by
  obtain ⟨c, hc, le, hA, hB⟩ := h.exists_null
  refine ⟨h.isDivisor.right k, ⟨_, (hc.translate (-k.u)).smul k.frequency_pos₂.le, ?_⟩, fun hS lt => ?_⟩
  · rw [← deg_base (K := K), ← wt_base (K := K), ← right_base, deg_right, wt_right, deg_base, wt_base]
    exact ⟨right_mono k le, by gcongr, hB⟩
  · simpa only [inv_inv] using h.slopesGE (hS.rightTranslate k⁻¹) (by
      rw [Pt.frequency_inv, lt_inv_mul_iff₀ k.frequency_pos₂]; linarith)

theorem slopesGE_shift (h : IsFree G V A B D) {E : Bundle Λ} {d d' : ℝ} {S : (Pt K → ℝ) → E.Sub}
    (hS : IsWeakCurveIn G V d S) (lt : d' + 2 * A < d) (a) (ha : Weil.IsNullDivisor a) (e : Weil.deg a = d') :
    SlopesGE Sub.deg ⊥ (S (base a + D)) (-B - Weil.wt a) := by
  obtain ⟨_, _, S', shift, hS'⟩ := hS.exists_shift ha (by linarith [h.degree_nonneg])
  exact (shift.slopesGE_bot_iff h.isDivisor).1 (h.slopesGE hS' (by linarith))

theorem add (h : IsFree G V A B D) (h' : IsFree G V A' B' D') : IsFree G V (A + A') (B + B') (D + D') := by
  wlog le : A' ≤ A generalizing A B A' B' D D'
  · simpa only [add_comm] using this h' h (le_of_not_ge le)
  obtain ⟨c, hc, below, hA, hB⟩ : ∃ c, Weil.IsNullDivisor c ∧ D + D' ≤ base c ∧ Weil.deg c ≤ A + A' ∧ Weil.wt c ≤ B + B' := by
    obtain ⟨c, hc, le, hA, hB⟩ := h.exists_null
    obtain ⟨c', hc', le', hA', hB'⟩ := h'.exists_null
    exact ⟨_, hc.add hc', add_le_add le le', (Weil.deg_add hc.regular hc'.regular).trans_le (add_le_add hA hA'),
      (Weil.wt_add hc.regular hc'.regular).trans_le (add_le_add hB hB')⟩
  refine ⟨h.isDivisor.add h'.isDivisor, ⟨c, hc, below, hA, hB⟩, fun {E d S} hS lt => ?_⟩
  have := h'.degree_nonneg
  obtain ⟨d', lt₁, lt₂⟩ := exists_between (by linarith : 2 * A' < d - 2 * A)
  obtain ⟨S', hS'⟩ := hS.exists_degree (by linarith : 0 < d')
  obtain ⟨T, _, ⟨t⟩⟩ := hS.exists_tensor hS'
  exact hS.slopesGE_of_product hS'.toIsWeakCurve t h.isDivisor h'.isDivisor (by linarith [h'.deg_le])
    (h.slopesGE_shift hS (by linarith)) (h'.slopesGE hS' lt₁) hc below (by linarith) hB

theorem sum {ι : Type*} {s : Finset ι} {A B : ι → ℝ} {D : ι → Pt K → ℝ} (h : ∀ i ∈ s, IsFree G V (A i) (B i) (D i)) :
    IsFree G V (∑ i ∈ s, A i) (∑ i ∈ s, B i) (∑ i ∈ s, D i) := by
  induction s using Finset.cons_induction with
  | empty => exact zero
  | cons i s _ ih =>
    rw [Finset.forall_mem_cons] at h
    simpa only [Finset.sum_cons] using h.1.add (ih h.2)

theorem _root_.FontaineMazurTheory.Cover.IsWeakCurveIn.slopesGE_of_smaller {E E' : Bundle Λ} {d d' : ℝ} {S : (Pt K → ℝ) → E.Sub}
    {S' : (Pt K → ℝ) → E'.Sub} (hS : IsWeakCurveIn G V d S) (hS' : IsWeakCurveIn G V d' S') (hD : IsDivisor D)
    (hc : Weil.IsNullDivisor c) (le : D ≤ base c) (ltD : deg D < d') (lt : d' + Weil.deg c < d) (hB : Weil.wt c ≤ B)
    (slopes : SlopesGE Sub.deg ⊥ (S' D) (-B)) : SlopesGE Sub.deg ⊥ (S D) (-B) := by
  obtain ⟨T, _, ⟨t⟩⟩ := hS.exists_tensor hS'
  simpa only [zero_add] using hS.slopesGE_of_product hS'.toIsWeakCurve t .zero hD ltD
    (zero.slopesGE_shift hS (by linarith [Weil.deg_nonneg hc.nonneg])) slopes hc (by simpa) lt (by simpa)

theorem of_slopesGE {E : Bundle Λ} {d : ℝ} {S : (Pt K → ℝ) → E.Sub} (hS : IsWeakCurveIn G V d S) (hD : IsDivisor D)
    (hc : Weil.IsNullDivisor c) (le : D ≤ base c) (adm : Admissible d D) (hd : d ≤ A) (hA : Weil.deg c ≤ A)
    (hB : Weil.wt c ≤ B) (slopes : SlopesGE Sub.deg ⊥ (S D) (-B)) : IsFree G V A B D :=
  ⟨hD, ⟨c, hc, le, hA, hB⟩, fun h lt => h.slopesGE_of_smaller hS hD hc le (adm.deg_lt hD.integrable) (by linarith) hB slopes⟩

theorem of_null_add (ha : Weil.IsNullDivisor a) (hD : IsDivisor D) (h : IsFree G V A B (base a + D)) :
    IsFree G V (2 * A) B D := by
  obtain ⟨c, hc, le, hA, hB⟩ := h.exists_null
  have A0 := h.degree_nonneg
  have sum := h.deg_le
  rw [(isDivisor_base ha.nonneg ha.integrable).deg_add hD, deg_base] at sum
  replace le := (le_add_of_nonneg_left (base_nonneg ha.nonneg)).trans le
  refine ⟨hD, ⟨c, hc, le, by linarith, hB⟩, fun {E d S} hS lt => ?_⟩
  obtain ⟨S₁, hS₁⟩ := hS.exists_degree (half_pos hS.pos)
  obtain ⟨_, _, S', shift, hS'⟩ := hS₁.exists_shift ha (by linarith [hD.deg_nonneg])
  exact hS.slopesGE_of_smaller hS' hD hc le (by linarith) (by linarith [Weil.deg_nonneg ha.nonneg]) hB
    ((shift.slopesGE_bot_iff hD).2 ((h.slopesGE hS₁ (by linarith)).mono (sub_le_self _ (Weil.wt_nonneg ha.nonneg))))

end IsFree

variable (G V) in
theorem exists_isFree_base (hc : Weil.IsSmooth c) (h0 : 0 ≤ c) :
    ∃ C > 0, ∀ u τ : ℝ, 0 ≤ τ → IsFree G V (C * τ) (C * τ * exp u) (left (.central u) (τ • base c)) := by
  obtain ⟨C, C1, hC⟩ := exists_slopesGE_base (V := V)
  obtain ⟨M, M0, hM⟩ := hc.exists_le_bell 2
  refine ⟨C * M, by positivity, fun u τ τ0 => ?_⟩
  rw [left_smul, left_base, ← base_smul, Pt.central_u]
  have null := (Weil.isNullDivisor_bell.translate u).smul (mul_nonneg M0.le τ0)
  have smooth := (hc.translate u).smul τ
  have nonneg : 0 ≤ τ • translate u c := fun _ => mul_nonneg τ0 (h0 _)
  have bound : ∀ k ≤ 2, ∀ v, |iteratedDeriv k (τ • translate u c) v| ≤ ((M * τ) • translate u Weil.bell) v := fun k hk v => by
    change |iteratedDeriv k (fun v => τ * c (v - u)) v| ≤ M * τ * Weil.bell (v - u)
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_comp_sub_const, abs_mul, abs_of_nonneg τ0]
    linarith [mul_le_mul_of_nonneg_left (hM k hk (v - u)) τ0]
  have le : M * τ ≤ C * M * τ := by nlinarith [mul_nonneg M0.le τ0]
  refine ⟨isDivisor_base nonneg smooth.regular.integrable, ⟨_, null, fun x => le_of_abs_le (bound 0 zero_le_two x.u),
    by simpa, by simpa using mul_le_mul_of_nonneg_right le (exp_pos u).le⟩, fun hS lt => ?_⟩
  simpa [mul_assoc] using hC hS.toIsPrecurve smooth nonneg null bound (by simp; linarith [mul_nonneg M0.le τ0])

end FontaineMazurTheory.Cover

import Gln.GaussianModel.QuaternionForms.GlobalCurve.Basic.Theorems

noncomputable section
namespace QuaternionForms.Twist
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory Global PowerSeries
open GaussianFoundations (Flow)
open scoped PowerSeries.WithPiTopology
variable {L k β : Type} [CField L] [OpField k] {T : Line L} (e : T.Parts) {O V W : Set (RankType (Entire L))} {ε : ℝ} {a b : Entire L}

abbrev cst (k : Type) [OpField k] : k →ᵣ k⟦X⟧ := Series.constHom Unit k

theorem cst_apply (q : k) : cst k q = C q := rfl

theorem rank_coeff_le {f : k⟦X⟧} (h : Small (cst k) ε f) (n : ℕ) : ‖coeff n f‖ ≤ (n + 1) * ε := by
  obtain ⟨q, u, w, l, rfl⟩ := h
  rw [coeff_mul, cst_apply]
  simpa using norm_sum_le_of_le (Finset.HasAntidiagonal.antidiagonal n) fun p _ => (rank_mul_le_mid (coeff p.1 u) q (coeff p.2 w)).trans l

theorem small_entire (a : Entire L) : Small (entire L).ofConst ‖(a : L)‖ a := by
  obtain ⟨p, m, h, ⟨x, d⟩, q, c, pq, qp⟩ := exists_entire_idem (a : L)
  refine ⟨.mk q c, .mk p m, a, ?_, by ext; simp [pq, h]⟩
  exact (congrArg norm qp).ge.trans ((rank_mul_le_right q p).trans (d ▸ rank_mul_le_left ..))

theorem part_empty : e ∅ = 0 := by simpa using e.add .empty .empty (by simp)
theorem part_idem (m : MeasurableSet V) : e V * e V = e V := by simp [e.mul m m]

theorem small_part (m : MeasurableSet V) (p : a ⫫ T.act) (l : ‖(a : L)‖ ≤ ε) : Small (cst _) (ε * T.fibre.spectrum.real V) (e V * T.act a) := by
  obtain ⟨q, u, w, r, rfl, d⟩ := (small_entire a).exists_apart p
  simp only [prod_apart] at d
  obtain ⟨x, i⟩ := (Series.isUnit_of_constantCoeff (f := 1 - e V + e V * C (T.fibre.event V)) (by
    change IsUnit (constantCoeff _); simp [e.constantCoeff m, Act.event_mul m m])).exists_right_inv
  have h : e V * C (T.fibre.event V) * x = e V := by simpa [← mul_assoc, mul_add, mul_sub, part_idem e m] using congrArg (e V * ·) i
  have c : Commute (e V) (C q) := T.const q d.1 ▸ e.commute V (NHom.apart _ d.1)
  refine ⟨q * T.fibre.event V, T.act u * e V, x * T.act w, ?_, ?_⟩
  · have := d.1
    grw [(Act.event_apart m (by unfold Line.fibre; apart : T.fibre ⫫ q)).symm.rank_mul, Act.rank_event m, r, l]
  · simp only [map_mul, cst_apply, T.const q d.1, ← mul_assoc, (e.commute V d.2.1).eq]
    simp only [mul_assoc (T.act u), c.eq, mul_assoc (C q), h]

section
variable (t : SimpleFunc (RankType (Entire L)) β) (m : MeasurableSet O) {φ ψ : β → (Const L)⟦X⟧}
include m

theorem piece (x) : MeasurableSet (O ∩ t ⁻¹' {x}) := m.inter (t.measurableSet_fiber x)

theorem sum_pieces {M : Type*} [AddCommMonoid M] (μ : Set (RankType (Entire L)) → M) (zero : μ ∅ = 0)
    (add : ∀ V W, MeasurableSet V → MeasurableSet W → Disjoint V W → μ V + μ W = μ (V ∪ W)) : ∑ x ∈ t.range, μ (O ∩ t ⁻¹' {x}) = μ O := by
  have (s : Finset β) : ∑ x ∈ s, μ (O ∩ t ⁻¹' {x}) = μ (O ∩ t ⁻¹' s) := by
    induction s using Finset.cons_induction with
    | empty => simp [zero]
    | cons x s n h => rw [Finset.sum_cons, h, add _ _ (piece t m x) (m.inter (t.measurableSet_preimage _)) (by simp +contextual [disjoint_left, n]), ← inter_union_distrib_left, Finset.coe_cons]; rfl
  simp [this]

theorem sum_parts : ∑ x ∈ t.range, e (O ∩ t ⁻¹' {x}) = e O := sum_pieces t m e (part_empty e) fun _ _ => e.add

theorem small_pieces {f} (h : ∀ x, Small (cst _) (ε * T.fibre.spectrum.real (O ∩ t ⁻¹' {x})) (e (O ∩ t ⁻¹' {x}) * f)) :
    Small (cst _) (ε * T.fibre.spectrum.real O) (e O * f) := by
  rw [← sum_parts e t m, ← sum_pieces t m T.fibre.spectrum.real (by simp) fun _ _ _ n d => (measureReal_union d n).symm, Finset.mul_sum, Finset.sum_mul]
  exact .sum fun x _ => h x

variable (O φ) in
def glue : (Const L)⟦X⟧ := ∑ x ∈ t.range, e (O ∩ t ⁻¹' {x}) * φ x

theorem part_glue (n : MeasurableSet V) {x} (s : V ⊆ O ∩ t ⁻¹' {x}) : e V * glue e O t φ = e V * φ x := by
  simp only [glue, Finset.mul_sum, ← mul_assoc, e.mul n (piece t m _)]
  rw [Finset.sum_eq_single x, inter_eq_left.2 s]
  · intro y _ d; rw [show V ∩ (O ∩ t ⁻¹' {y}) = ∅ from eq_empty_of_forall_notMem fun _ h => d (h.2.2.symm.trans (s h.1).2), part_empty, zero_mul]
  · intro d; simp [(t.preimage_eq_empty_iff x).2 d, part_empty]

theorem whole_glue : e O * glue e O t φ = glue e O t φ := by simp [glue, Finset.mul_sum, ← mul_assoc, e.mul m (piece t m _), ← inter_assoc]

theorem glue_mul (c : ∀ V x, Commute (e V) (φ x)) : glue e O t (fun x => φ x * ψ x) = glue e O t φ * glue e O t ψ := by
  rw [glue, glue, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [(c _ x).left_comm, (c _ x).eq, mul_assoc, part_glue e t m (piece t m x) le_rfl]

theorem small_glue (t' : SimpleFunc (RankType (Entire L)) β) {a : β → Entire L} (p : ∀ x, a x ⫫ T.act) (q : 0 ≤ ε)
    (h : ∀ z, ‖(a (t z) : L) - a (t' z)‖ ≤ ε) : Small (cst _) ε (glue e O t (fun x => T.act (a x)) - glue e O t' fun x => T.act (a x)) := by
  rw [← whole_glue e t m, ← whole_glue e t' m, ← mul_sub]
  refine (small_pieces e t m (ε := ε) fun x => small_pieces e t' (piece t m x) fun y => ?_).mono
    (mul_le_of_le_one_right q (Act.rank_event (ρ := T.fibre) m ▸ rank_le_one _))
  have n := piece t' (piece t m x) y
  obtain d | ⟨z, ⟨-, rfl⟩, rfl⟩ := (O ∩ t ⁻¹' {x} ∩ t' ⁻¹' {y}).eq_empty_or_nonempty
  · simpa [d, part_empty] using .zero le_rfl
  rw [mul_sub, part_glue e t m n inter_subset_left, part_glue e t' m n (inter_subset_inter_left _ inter_subset_left), ← mul_sub, ← map_sub]
  exact small_part e n (sub_apart (p _) (p _)) (h z)

end

theorem tendsto_copy {f : ℕ → k⟦X⟧} {x} (h : Tendsto f atTop (𝓝 x)) (g : 𝔖) : Tendsto (fun n => g • f n) atTop (𝓝 (g • x)) := by
  rw [WithPiTopology.tendsto_iff_coeff_tendsto] at h ⊢
  exact fun d => by simpa using (h d).const_smul g

theorem exists_limit {Z : Flow} (α : Translations L Z) (m : MeasurableSet O) {t : RankType (Entire L) → Z} {s : ℕ → SimpleFunc (RankType (Entire L)) Z}
    (near : ∀ (a : L) {ε : ℝ}, 0 < ε → ∀ᶠ n in atTop, ∀ z, ‖α (s n z) a - α (t z) a‖ ≤ ε) : ∃ τ : Act (Entire L) (Const L)⟦X⟧,
      ∀ a, a ⫫ T.act → a ⫫ τ → Tendsto (fun n => glue e O (s n) fun σ => T.act (α.ent σ a)) atTop (𝓝 (τ a)) := by
  have (a : Entire L) (p : a ⫫ T.act) : ∃ f, Tendsto (fun n => glue e O (s n) fun σ => T.act (α.ent σ a)) atTop (𝓝 f) := by
    have (d : ℕ) : CauchySeq fun n => coeff d (glue e O (s n) fun σ => T.act (α.ent σ a)) := Metric.cauchySeq_iff.2 fun ε q => by
      obtain ⟨δ, r, l⟩ := exists_pos_mul_lt q ((d + 1) * 2)
      obtain ⟨N, h⟩ := eventually_atTop.1 (near a r)
      refine ⟨N, fun i hi j hj => ?_⟩
      rw [dist_eq_norm, ← map_sub]
      refine (rank_coeff_le (small_glue e _ m _ (ε := δ + δ) (fun _ => NHom.apart _ p) (by positivity) fun z => ?_) d).trans_lt (by linarith)
      exact (norm_sub_le_norm_sub_add_norm_sub ..).trans (add_le_add (h i hi z) ((norm_sub_rev ..).trans_le (h j hj z)))
    choose x h using fun d => cauchySeq_tendsto_of_complete (this d)
    exact ⟨.mk x, (WithPiTopology.tendsto_iff_coeff_tendsto ..).2 (by simpa)⟩
  choose! F h using this
  obtain ⟨τ, -, -, k, -⟩ := Act.exists_of_partial (w := T.act) F apart_unit
    (fun g f a p => tendsto_nhds_unique (h _ (f ▸ p.smul g)) <| (tendsto_copy (h a p) g).congr fun n => by
      simp [glue, Finset.smul_sum, e.smul _ f, Act.smul_eq_iff.1 f])
    (fun a b p q => tendsto_nhds_unique (h _ (add_apart p q)) <| ((h a p).add (h b q)).congr (by simp [glue, mul_add, Finset.sum_add_distrib]))
    fun a b p q => tendsto_nhds_unique (h _ (mul_apart p q)) <| ((h a p).mul (h b q)).congr fun n => by
      simp only [map_mul, glue_mul e _ m fun V σ => e.commute V ((α.ent σ).apart p)]
  exact ⟨τ, fun a p q => k a p q ▸ h a p⟩

end QuaternionForms.Twist

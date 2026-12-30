import Gln.GaussianModel.Foundations.Motives.Recurrence.Conjugates
import Gln.GaussianModel.Foundations.Integers.FinitenessCriterion.Descent
import Gln.GaussianModel.Foundations.Galois.SplittingField
import Gln.GaussianModel.Foundations.Galois.Label.Extension

noncomputable section
namespace GaussianFoundations.Motives.Recurrence
open Galois Lin.Sub Filter Topology MeasureTheory Metric Set Integers.Criterion
variable {L Ω Ω' : Lin} [Tensor L] [Tensor Ω] [Tensor Ω'] [Complete L] [Complete Ω] [Complete Ω'] {K : SubField L} {S W : Set Site}
  {A : L.Sub Unit} {T : Type} [MetricSpace T] [CompactSpace T] [MeasurableSpace T] [BorelSpace T] {f : T → Ω.Sub Unit} {ε : ℝ}

omit [CompactSpace T] in
theorem exists_cell (μ : Measure T) [IsFiniteMeasure μ] (t : T) {r : ℝ} (l : r < ε) : ∃ V ∈ Label.cells μ, closedBall t r ⊆ V ∧ V ⊆ ball t ε := by
  obtain ⟨s, m, z⟩ := exists_null_frontier_thickening μ {t} l
  exact ⟨ball t s, ⟨measurableSet_ball, by simpa using z⟩, closedBall_subset_ball m.1, ball_subset_ball m.2.le⟩

theorem exists_rounding [Nonempty T] (μ : Measure T) [IsFiniteMeasure μ] (e : 0 < ε) :
    ∃ C : SimpleFunc T T, (∀ V, C ⁻¹' V ∈ Label.cells μ) ∧ ∀ t, dist t (C t) < ε := by
  classical
  have a := Label.isSetAlgebra_cells μ
  have const (t : T) V : SimpleFunc.const T t ⁻¹' V ∈ Label.cells μ := by
    show (fun _ => t) ⁻¹' V ∈ _
    rw [preimage_const]; split; exacts [a.univ_mem, a.empty_mem]
  obtain ⟨s, -, fin, cover⟩ := finite_cover_balls_of_compact (isCompact_univ (X := T)) (half_pos e)
  suffices ∃ C : SimpleFunc T T, (∀ V, C ⁻¹' V ∈ Label.cells μ) ∧ ∀ t ∈ ⋃ x ∈ s, ball x (ε / 2), dist t (C t) < ε from
    this.imp fun _ h => ⟨h.1, fun t => h.2 t (cover trivial)⟩
  clear cover
  induction s, fin using Set.Finite.induction_on with
  | empty => exact ⟨_, const (Classical.arbitrary T), by simp⟩
  | @insert x s _ _ ih =>
    obtain ⟨C, c, near⟩ := ih
    obtain ⟨V, v, l, l'⟩ := exists_cell μ x (half_lt_self e)
    refine ⟨.piecewise V v.1 (.const T x) C, fun U => ?_, fun t m => ?_⟩
    · rw [SimpleFunc.coe_piecewise, piecewise_preimage]; exact a.union_mem (a.inter_mem (const x U) v) (a.sdiff_mem (c U) v)
    rw [SimpleFunc.piecewise_apply]; rw [biUnion_insert] at m; split
    exacts [l' ‹_›, near t (m.resolve_left fun m => ‹t ∉ V› (l (ball_subset_closedBall m)))]

theorem isRoots_of_labels (Λ : Power Ω Ω') [Λ.Termwise] {K : SubField Ω} {B} (b : K B) (c : Continuous f) (off : ∀ t, On Sᶜ (f t))
    (r : ∀ t t', rk (f t) = rk (f t')) (v : ℕ → Label Ω T) (o : ∀ n, (v n).In (On S))
    (lim : Tendsto (fun n => dist ((v n).integral f) B) (hyperfilter ℕ) (𝓝 0))
    (full : ∀ t, ∀ ε > 0, ∃ c > 0, ∀ᶠ n in hyperfilter ℕ, c ≤ rk (v n (closedBall t ε))) : (star Λ K).IsRoots (range fun t => diag Λ (f t)) := by
  obtain ⟨μ, -, t⟩ := isCompact_univ.ultrafilter_le_nhds ((hyperfilter ℕ).map (β := ProbabilityMeasure T) fun n => ⟨(v n).law, (v n).prob⟩) (by simp)
  obtain ⟨u, law, cell⟩ := Label.exists_of_algebra μ.toMeasure (Label.isSetAlgebra_cells μ.toMeasure) (Label.generate_cells _) (fun V => Λ.lim (v · V))
    (fun V h W k => by simp [Label.union _ h.1 k.1]) fun V h => tendsto_nhds_unique ((Λ.tendsto_rk _).congr fun n => (v n).rk_eq h.1)
      ((ENNReal.tendsto_toReal (by simp)).comp (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' t h.2))
  have on : u.In (On S) := u.in_of_generators (Label.generate_cells μ.toMeasure) (On.closed S) fun V h => by
    rw [cell V h, cell _ ((Label.isSetAlgebra_cells _).compl_mem h)]; constructor <;> exact Λ.on_lim trivial (.of_forall fun n => o n _)
  have c' := (diag Λ).continuous.comp c
  have int := Label.hasIntegral_of_continuous c' on fun t => (diag Λ).on (off t)
  refine ⟨⟨u, ⟨fun U op ⟨t, m⟩ z => ?_⟩⟩, _, c', by simpa, .of_hasIntegral on (fun t => (diag Λ).on (off t)) int ?_, rfl⟩
  · obtain ⟨ε, e, l⟩ := Metric.isOpen_iff.1 op t m
    obtain ⟨V, h, sub, sub'⟩ := exists_cell μ.toMeasure t (half_lt_self e)
    obtain ⟨c, p, k⟩ := full t _ (half_pos e)
    have := ge_of_tendsto (Λ.tendsto_rk (v · V)) (k.mono fun n k => k.trans (rk_mono ((v n).mono h.1 sub)))
    rw [← cell V h, (u.eq_bot_iff h.1).2 (measure_mono_null (sub'.trans l) z), rk_bot] at this; linarith
  suffices u.integral _ = Λ.lim fun n => (v n).integral f from (this.trans (Λ.lim_eq_iff.2 lim)).symm ▸ star_lim Λ fun _ => b
  refine eq_of_forall_dist_le fun ε e => ?_
  have := u.nonempty
  obtain ⟨C, cells, near⟩ : ∃ C : SimpleFunc T T, (∀ V, C ⁻¹' V ∈ Label.cells μ.toMeasure) ∧ ∀ t, dist (f t) (f (C t)) < ε / 2 :=
    have ⟨δ, d, k⟩ := Metric.uniformContinuous_iff.1 (CompactSpace.uniformContinuous_of_continuous c) _ (half_pos e)
    (exists_rounding _ d).imp fun _ h => ⟨h.1, fun t => k (h.2 t)⟩
  have close {Ω : Lin} [Tensor Ω] [Complete Ω] {u : Label Ω T} {f : T → Ω.Sub Unit} (h : u.Integrand f) (l : ∀ t, dist (f t) (f (C t)) < ε / 2) :
      dist (u.integral f) (C.range.sup fun t => f t ⊓ u (C ⁻¹' {t})) ≤ ε / 2 := by
    classical
    have i : u.HasIntegral (fun t => C.range.sup fun s => f s ⊓ if t ∈ C ⁻¹' {s} then ⊤ else ⊥) (C.range.sup fun t => f t ⊓ u (C ⁻¹' {t})) := by
      induction C.range using Finset.cons_induction with
      | empty => exact .bot
      | cons t s _ i => simpa using ((Label.hasIntegral_const (h.apart t)).inf (u.hasIntegral_event (C.measurableSet_fiber t))).sup i
    rw [Label.HasIntegral.dist_eq ⟨h, rfl⟩ (i.congr (B := fun t => f (C t)) fun t => le_antisymm (Finset.sup_le fun s _ => by split <;> simp_all)
      (Finset.le_sup_of_le (C.mem_range_self t) (by simp)))]
    simpa using integral_mono_of_nonneg (μ := u.law) (.of_forall fun _ => dist_nonneg) (integrable_const _) (.of_forall fun t => (l t).le)
  refine (dist_triangle_right _ _ (Λ.lim fun n => C.range.sup fun t => f t ⊓ v n (C ⁻¹' {t}))).trans ((add_le_add ?_ ?_).trans_eq (add_halves ε))
  · simpa [cell _ (cells _), diag_apply] using close int.1 (by simpa)
  · exact le_of_tendsto' (Λ.tendsto_dist ..) fun n => close (Label.hasIntegral_of_continuous c (o n) off).1 near

theorem Imitation.Mixed.isRoots {e : Imitation K S} (h : e.Mixed W A) (pos : 0 < rk A) (Λ : Power Ω Ω') [Λ.Termwise] {β : Type*} {σ : SitedFieldEmbedding L Ω}
    {c : β → SitedFieldEmbedding L Ω} (a : ∀ b, Agree K (c b) σ) {x : β → T} (dense : DenseRange x) (iso : Isometry f) (eq : ∀ b, f (x b) = c b A)
    (all : ∀ (Ω' : Lin) [Tensor Ω'] (j : SitedFieldEmbedding Ω Ω') (τ : SitedFieldEmbedding L Ω'), Agree K τ (j.comp σ) → ∀ ε > 0, ∃ b, dist (j (c b A)) (τ A) < ε)
    {K' : SubField Ω} (k : K' (σ (e A))) : (star Λ K').IsRoots (range fun t => diag Λ (f t)) := by
  have off t : On Sᶜ (f t) := dense.induction_on t ((On.closed _ _).preimage iso.continuous) fun b => eq b ▸ (c b).on h.off
  have rank t : rk (f t) = rk A := dense.induction_on t (isClosed_eq (continuous_rk.comp iso.continuous) continuous_const) (by simp [eq])
  have label r (m : r ∈ Ioo 0 (rk A / 3)) : ∃ v : Label Ω T, v.In (On S) ∧ dist (v.integral f) (σ (e A)) ≤ 12 * r ∧
      ∀ b {ρ I O}, Ball S (e A) A ρ I O → 3 * r ≤ ρ → v (closedBall (x b) (4 * ρ))ᶜ ≤ c b O := by
    obtain ⟨s, net⟩ := isCompact_univ.elim_finite_subcover (fun b => ball (x b) (r / 2)) (fun _ => isOpen_ball)
      fun t _ => mem_iUnion.2 (dense.exists_dist_lt t (half_pos m.1))
    obtain ⟨I, O, b, top⟩ := h.exists_cover m.1 (by linarith [m.2]) a s fun Ω' _ j τ same => by
      obtain ⟨b, l⟩ := all Ω' j τ same _ (half_pos m.1)
      obtain ⟨b', m, l'⟩ := mem_iUnion₂.1 (net (mem_univ (x b)))
      rw [mem_ball', ← iso.dist_eq, eq, eq, ← j.dist_eq] at l'
      exact ⟨b', m, by linarith [dist_triangle (j (c b' A)) (j (c b A)) (τ A)]⟩
    have ball t : Ball S (σ (e A)) (c t A) (3 * r) (c t I) (c t O) := a t (e.mem h.off) ▸ b.emb (c t)
    obtain ⟨Q, -, q, sup, sum, -⟩ := Ball.exists_partition ball (e.thin σ h.off h.off) (fun t => (c t).on h.off) s
    let _ : MeasurableSpace s := ⊤
    replace sum : ∑ t : s, rk (Q t) = 1 := by rw [s.sum_coe_sort fun t => rk (Q t), sum, top]; simp
    obtain ⟨u, single⟩ := Label.exists_of_finite (fun t : s => Q t) ((s.sup_attach Q).trans (sup.trans top)) sum
    have on : u.In (On S) := Label.in_of_finite fun t => single t ▸ (q t).2.1
    have int := (Label.hasIntegral_map (f := fun t : s => x t) .of_discrete iso.continuous.stronglyMeasurable fun t V => (On.indep_compl (on V) (off t)).symm).2
      (Label.hasIntegral_finite fun t V => (On.indep_compl (on V) (off _)).symm)
    refine ⟨_, on.map (f := fun t : s => x t) (k := .of_discrete), ?_, fun t ρ I' O' b' l => ?_⟩
    · suffices exc (Finset.univ.sup fun t : s => f (x t) ⊓ (u {t}).pow Unit) (σ (e A)) ≤ ∑ t : s, 2 * (3 * r) * rk (Q t) by
        rw [← Finset.mul_sum, sum] at this
        rw [int.eq, dist_eq_two_mul_excess, int.rk_eq]; simp only [rank, integral_const, probReal_univ, one_smul, σ.rk_eq, e.rk_eq h.off]; linarith
      refine (excess_mono₃ le_rfl (Finset.sup_le fun _ _ => inf_le_left)).trans
        ((exc_finsetSup_le_sum _ _ fun t : s => σ (e A) ⊓ Q t).trans (Finset.sum_le_sum fun t _ => (excess_le_dist₂ ..).trans ?_))
      simpa [eq, single, dist_comm] using (ball t).near (q t).2 ⟨(q t).2.1, rk_inf_pow (On.indep_compl (q t).2.1 ((c t).on h.off)).symm⟩ (q t).1
    have le (V : Set s) : (∀ i ∈ V, Q i ≤ c t O') → u V ≤ c t O' := by
      induction V, V.toFinite using Set.Finite.induction_on with
      | empty => simp
      | insert _ _ i => rw [forall_mem_insert, insert_eq, u.union .of_discrete .of_discrete, single]; exact fun h => sup_le h.1 (i h.2)
    rw [Label.map_apply _ measurableSet_closedBall.compl]
    exact le _ fun i m => (q i).1.trans ((h.triangle (fun _ _ _ k => (a i k).trans (a t k).symm) b b').1 (by
      rw [← eq, ← eq, iso.dist_eq]; linarith [not_le.1 (mt mem_closedBall.2 m)]))
  obtain ⟨r, -, mem, lim⟩ := exists_seq_strictAnti_tendsto' (show 0 < rk A / 3 by positivity)
  replace lim (c : ℝ) := mul_zero c ▸ (lim.mono_left Nat.hyperfilter_le_atTop).const_mul c
  choose v on near far using fun n => label _ (mem n)
  refine isRoots_of_labels Λ k iso.continuous off (by simp [rank]) v on (squeeze_zero (fun _ => dist_nonneg) near (lim _)) fun t ε p => ?_
  obtain ⟨ρ, p, small, l⟩ := ((eventually_le_nhds pos).and (eventually_le_nhds (show 0 < ε / 5 by positivity))).exists_gt
  obtain ⟨b, d⟩ := dense.exists_dist_lt t p
  obtain ⟨I, O, ball, i⟩ := h.exists_ball p small
  refine ⟨_, i, ((lim 3).eventually_le_const p).mono fun n k => le_trans ?_
    (rk_mono ((v n).mono measurableSet_closedBall (closedBall_subset_closedBall' (x := x b) (ε₁ := 4 * ρ) (by rw [dist_comm]; linarith))))⟩
  have one {L : Lin} [Tensor L] {I O : L.Sub Unit} (c : IsCompl I O) : rk I + rk O = 1 := by simp [← rk_sup_add_inf, c.sup_eq_top, c.inf_eq_bot]
  linarith [rk_mono (far n b ball k), (c b).rk_eq O, one ball.isCompl, one ((v n).isCompl (measurableSet_closedBall (x := x b) (ε := 4 * ρ)))]

omit [Complete L] in
theorem exists_all_conjugates (h : ∀ ε > 0, ∀ {Ω : Lin} [Tensor Ω] (σ : ℕ → SitedFieldEmbedding L Ω), (∀ a b, Agree K (σ a) (σ b)) →
    ∃ a b, a ≠ b ∧ dist (σ a A) (σ b A) < ε) : ∃ (Ω : Lin) (_ : Tensor Ω) (_ : Complete Ω) (i : SitedFieldEmbedding L Ω),
      ∀ (Ω' : Lin) [Tensor Ω'] (j : SitedFieldEmbedding Ω Ω') (τ : SitedFieldEmbedding L Ω'), Agree K τ (j.comp i) → ∀ ε > 0, ∃ σ, Agree K σ i ∧ dist (j (σ A)) (τ A) < ε := by
  let F := {s : Set (ℕ × ℕ) | ∃ (Ω : Lin) (_ : Tensor Ω) (σ : ℕ × ℕ → SitedFieldEmbedding L Ω), (∀ p q, Agree K (σ p) (σ q)) ∧
    s.Pairwise fun p q => p.1 = q.1 → 1 / (p.1 + 1 : ℝ) ≤ dist (σ p A) (σ q A)}
  have fin : Order.IsOfFiniteCharacter F := fun s => ⟨fun ⟨Ω, _, σ, a, d⟩ t l _ => ⟨Ω, _, σ, a, d.mono l⟩, fun h => by
    choose Ω _ σ a d using fun n : ℕ => h (s ∩ Iic (n, n)) inter_subset_left ((finite_Iic _).inter_of_right s)
    obtain ⟨Ω', _, Λ, _⟩ := Ultra.exists_tensor (hyperfilter ℕ) Ω
    refine ⟨Ω', inferInstance, fun p => ⟨Λ.limEmb (fun n => (σ n p).toEmb) fun _ => trivial, by simp⟩,
      fun p q _ _ _ k => Λ.lim_congr (.of_forall fun n => a n p q k), fun p m q m' ne e => ge_of_tendsto (Λ.tendsto_dist ..) ?_⟩
    filter_upwards [(tendsto_atTop_diagonal.mono_left Nat.hyperfilter_le_atTop).eventually_ge_atTop (p ⊔ q)] with n l
    exact d n ⟨m, le_sup_left.trans l⟩ ⟨m', le_sup_right.trans l⟩ ne e⟩
  obtain ⟨s, -, ⟨Ω₀, _, σ, a, d⟩, max⟩ := fin.exists_maximal (x := ∅) ⟨L, _, fun _ => .id L, fun _ _ _ _ _ _ => rfl, by simp⟩
  obtain ⟨Ω, _, _, ⟨i⟩⟩ := exists_complete Ω₀
  refine ⟨Ω, _, ‹_›, i.comp (σ 0), fun Ω' _ j τ same ε e => ?_⟩
  obtain ⟨k, small⟩ := exists_nat_one_div_lt e
  obtain ⟨n, new⟩ : ∃ n, (k, n) ∉ s := by
    obtain ⟨m, n, ne, l⟩ := h (1 / (k + 1)) (by positivity) (fun n => σ (k, n)) fun _ _ => a _ _
    by_contra! all; exact l.not_ge (d (all m) (all n) (by simpa) rfl)
  by_contra! far
  replace far p := small.le.trans (far (i.comp (σ p)) fun _ _ _ k => congrArg (i ·) (a p 0 k))
  refine new (@max (insert (k, n) s) ⟨Ω', _, fun p => if p = (k, n) then τ else j.comp (i.comp (σ p)), fun p q _ _ X x => ?_, fun p m q m' ne e => ?_⟩
    (subset_insert ..) _ (mem_insert ..))
  · dsimp only; split_ifs <;> simp [same x, a p 0 x, a q 0 x]
  dsimp only; split_ifs with u v v
  exacts [(ne (u.trans v.symm)).elim, by rw [u, dist_comm]; exact far q, by rw [e, v]; exact far p, by simpa using d (m.resolve_left u) (m'.resolve_left v) ne e]

theorem exists_adjoin (K : SubField L) (A : L.Sub Unit) : ∃ (M : Lin) (_ : Tensor M) (_ : Complete M) (i : SitedFieldEmbedding M L) (A' : M.Sub Unit),
    i A' = A ∧ i.range = K ⊔ .single A ∧ K.preimage i ⊔ .single A' = ⊤ := by
  set F := K ⊔ .single A
  obtain ⟨A', e⟩ := F.exists_incl (SubField.sup_right (SubField.single_self A))
  refine ⟨_, _, inferInstance, F.incl, A', e, F.range_incl, top_unique fun _ _ X _ => (SubField.preimage_image F.incl).le ?_⟩
  refine SubField.mono (F := F) (F' := .image F.incl _) (sup_le ?_ (SubField.single_le.2 ⟨A', SubField.sup_right (by simp), e⟩)) (F.incl_mem X)
  intro ι _ X k
  obtain ⟨Y, rfl⟩ := F.exists_incl (SubField.sup_left k)
  exact ⟨Y, SubField.sup_left k, rfl⟩

omit [Complete Ω'] in
theorem hasPackings_star (Λ : Power Ω Ω') [Λ.Termwise] {K : SubField Ω} (p : K.HasPackings) : (star Λ K).HasPackings :=
  (p.image (diag Λ)).mono ((SubField.gc _ _ _).2 (preimage_star Λ).ge)

theorem exists_compact {β : Type*} {α : Type} [MetricSpace α] [CompleteSpace α] (c : β → α)
    (h : ∀ ε > 0, ∀ u : ℕ → β, ∃ a b, a ≠ b ∧ dist (c (u a)) (c (u b)) < ε) :
    ∃ (T : Type) (_ : MetricSpace T) (_ : CompactSpace T) (f : T → α) (x : β → T), Isometry f ∧ DenseRange x ∧ ∀ b, f (x b) = c b := by
  have bounded : TotallyBounded (range c) := Metric.totallyBounded_iff.2 fun ε p => by
    by_contra! no
    obtain ⟨u, -, far⟩ := exists_seq_of_forall_finset_exists (fun _ => True) (fun a b => ε ≤ dist (c a) (c b)) fun s _ => by
      obtain ⟨_, ⟨b, rfl⟩, n⟩ := not_subset.1 (no _ (s.finite_toSet.image c))
      exact ⟨b, trivial, fun a m => not_lt.1 fun l => n (mem_iUnion₂.2 ⟨_, ⟨a, m, rfl⟩, mem_ball'.2 l⟩)⟩
    obtain ⟨a, b, ne, l⟩ := h ε p u
    exact l.not_ge (ne.lt_or_gt.elim (far a b) fun l => (far b a l).trans_eq (dist_comm ..))
  exact ⟨closure (range c), inferInstance, isCompact_iff_compactSpace.1 (bounded.closure.isCompact_of_isClosed isClosed_closure), Subtype.val,
    fun b => ⟨c b, subset_closure ⟨b, rfl⟩⟩, isometry_subtype_coe, Subtype.dense_iff.2 (by rw [← range_comp]; rfl), fun _ => rfl⟩

theorem exists_galois (rich : K.Rich) (gen : K ⊔ .single A = ⊤) (pos : 0 < rk A) (sep : Interpolates K A 1 1)
    (near : ∀ η > 0, ∃ π > 0, Interpolates K A η π) :
    ∃ (Ω : Lin) (_ : Tensor Ω) (_ : Complete Ω) (i : SitedFieldEmbedding L Ω) (N : SubField Ω), IsGaloisExt (K.image i) N ∧ i.range ≤ N := by
  obtain ⟨W, cW, a⟩ := exists_on A
  obtain ⟨δ, -, mem, lim⟩ := exists_seq_strictAnti_tendsto' (show (0 : ℝ) < 1 / 4 by simp)
  replace lim := mul_zero (10 : ℝ) ▸ (lim.mono_left Nat.hyperfilter_le_atTop).const_mul 10
  choose G B f using fun n => exists_frame rich cW a pos near (mem n).1 (mem n).2.le
  obtain ⟨S, d, cS, o⟩ := On.exists_countable_family fun n => (f n).on
  rw [subset_compl_iff_disjoint_right] at d
  obtain ⟨L', _, _, Λ, _⟩ := exists_power L
  obtain ⟨M, _, _, i, A', ea, range, gen'⟩ := exists_adjoin (star Λ K) (diag Λ A)
  obtain ⟨e, eb⟩ := exists_imitation Λ f lim rich.1 cS d o a cW i ea (range ▸ le_sup_left) gen'
  have mixes {η π} (h : Interpolates K A η π) : Mixes S W (e A') A' η π := by
    simpa [← ea, ← eb, Mixes, Term.total, Term.eval_map] using h.mixes Λ f lim rich.1 cS d o a
  have h : e.Mixed W A' := ⟨cW, d, i.on_iff.1 (ea ▸ (diag Λ).on a), mixes sep, fun η p => (near η p).imp fun _ => .imp_right mixes⟩
  obtain ⟨k, ek⟩ := i.exists_lift (diag Λ) fun _ _ X => gen.ge.trans (c := i.range.preimage (diag Λ))
    (sup_le (fun _ _ _ k => range.ge (SubField.sup_left (star_lim Λ fun _ => k))) (SubField.single_le.2 ⟨A', trivial, ea⟩)) trivial
  have lift {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] (Γ : Power Ω Ω') [Γ.Termwise] : ∃ c : SitedFieldEmbedding L Ω → SitedFieldEmbedding M Ω', (∀ σ, c σ A' = diag Γ (σ A)) ∧
      (∀ {σ τ}, Agree K σ τ → Agree ((star Λ K).preimage i) (c σ) (c τ)) ∧ ∀ σ, (c σ).comp k = (diag Γ).comp σ ∧ star Γ (K.image σ) (c σ (e A')) := by
    choose c q using exists_termwise Λ Γ
    refine ⟨fun σ => (c σ).comp i, by simp [ea, diag_apply, q], fun a _ _ X k => ?_, fun σ => ⟨SitedFieldEmbedding.ext (by simp [ek, diag_apply, q]), ?_⟩⟩
    · obtain ⟨x, k, e⟩ := (star_apply Λ).1 k; simp [← e, q, a (k _)]
    · rw [SitedFieldEmbedding.comp_apply, eb, q]; exact star_lim Γ fun n => ⟨_, (f n).mem, rfl⟩
  replace pos : 0 < rk A' := by rwa [← i.rk_eq, ea, Emb.rk_eq]
  have bound ε (p : ε > 0) {Ω : Lin} [Tensor Ω] (σ : ℕ → SitedFieldEmbedding L Ω) (a : ∀ a b, Agree K (σ a) (σ b)) : ∃ a b, a ≠ b ∧ dist (σ a A) (σ b A) < ε := by
    obtain ⟨r, p, small, l⟩ := ((eventually_le_nhds pos).and (eventually_lt_nhds (show 0 < ε / 4 by positivity))).exists_gt
    obtain ⟨_, _, _, Γ, _⟩ := exists_power Ω
    obtain ⟨c, val, same, -⟩ := lift Γ
    obtain ⟨n, bound⟩ := h.exists_bound p small
    obtain ⟨b, -, a, lt, d⟩ := bound (fun n => c (σ n)) fun _ _ => same (a _ _)
    exact ⟨a, b, lt.ne, by simp [val] at d; linarith⟩
  obtain ⟨Ω, _, _, σ, all⟩ := exists_all_conjugates bound
  obtain ⟨Ω₁, _, _, Γ, _⟩ := exists_power Ω
  obtain ⟨Ω₂, _, _, Δ, _⟩ := exists_power Ω₁
  obtain ⟨c, val, same, rest⟩ := lift Γ
  obtain ⟨T, _, _, u, x, iso, dense, eq⟩ := exists_compact (fun τ : {τ // Agree K τ σ} => τ.1 A) fun ε p τ =>
    bound ε p (fun n => (τ n).1) fun a b _ _ _ k => ((τ a).2 k).trans ((τ b).2 k).symm
  borelize T
  have roots := h.isRoots pos Δ (c := fun τ : {τ // Agree K τ σ} => c τ.1) (fun τ => same τ.2) (f := fun t => diag Γ (u t)) dense
    (Isometry.of_dist_eq fun a b => by rw [Emb.dist_eq, iso.dist_eq]) (by simp [eq, val]) (fun Ω' _ j τ a ε p => by
      obtain ⟨ρ, b, l⟩ := all Ω' (j.comp (diag Γ)) (τ.comp k) (fun _ _ X x => (a (X := k X) (show star Λ K _ from ek X ▸ star_lim Λ fun _ => x)).trans
        (congrArg (fun σ : SitedFieldEmbedding L Ω₁ => j (σ X)) (rest σ).1)) ε p
      exact ⟨⟨ρ, b⟩, by rwa [val, i.eq_iff.1 (ea.trans (ek A).symm)]⟩) (rest σ).2
  have gal := isGaloisExt_of_roots ((diag Δ).comp (diag Γ)) (hasPackings_star Δ (hasPackings_star Γ (rich.1.image σ)))
    (fun _ : Unit => u) fun _ => roots
  rw [show SubField.preimage ((diag Δ).comp (diag Γ)) (star Δ (star Γ (K.image σ))) = K.image σ by
    ext; rw [SubField.preimage_apply, SitedFieldEmbedding.comp_apply, ← SubField.preimage_apply, preimage_star, ← SubField.preimage_apply, preimage_star]] at gal
  exact ⟨Ω, _, ‹_›, σ, _, gal, (SubField.gc _ _ _).2 (gen.ge.trans (sup_le (fun _ _ X k => SubField.sup_left ⟨X, k, rfl⟩) (SubField.single_le.2
    (SubField.sup_right (SubField.mem_iSup () (SubField.mem_iSup (x ⟨σ, fun _ _ _ _ => rfl⟩) (by simp [eq])))))))⟩

end GaussianFoundations.Motives.Recurrence

import Gln.GaussianModel.QuaternionForms.ValuedFieldLimits.Basic.TightFamilies

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology
open scoped ENNReal

variable {ι κ : Type} {l : Filter ι} {l' : Filter κ} {U : Ultrafilter ι} {E E' : ι → Type} [∀ i, VField (E i)] [∀ i, VField (E' i)]
  {F F' K : Type} [VField F] [VField F'] [VField K] {a b : ∀ i, E i} {a' : ∀ i, E' i} {x : F} {y : F'} {s s' r : ℝ}
  {A : Type} [Ring A] [MulSemiringAction 𝔖 A] [Nominal A] {β γ δ : Type*} [MulAction 𝔖 γ] [MulAction 𝔖 δ] {z : γ} {w : δ}

theorem Limit.exists_gt_rks_lt (h : rks s x < r) : ∃ t > s, rks t x < r :=
  (eventually_mem_nhdsWithin.and (((tendsto_rks_right s x).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)).eventually_lt_const h)).exists

theorem Limit.tendsto_rks_zero_iff : Tendsto (fun i => rks s (a i)) l (𝓝 0) ↔ ∀ ε > 0, ∀ᶠ i in l, rks s (a i) < ε :=
  tendsto_order.trans (and_iff_right fun _ p => .of_forall fun _ => p.trans_le (rks_nonneg ..))

theorem Limit.ereal_le {e f : EReal} (h : ∀ r : ℝ, r ≤ e → r ≤ f) : e ≤ f := EReal.ge_of_forall_gt_iff_ge.1 fun r p => h r p.le


theorem TendstoM.lawTo {c : ι → F} (h : TendstoM c l x) : LawTo l c x :=
  ⟨(h.rks _).eventually_lt_const, fun p k => (h.rks _).eventually_const_lt (k.trans_le (rks_mono _ p.le))⟩

namespace LawTo

theorem of_rks_eq (h : ∀ s, ∀ᶠ i in l, rks s (a i) = rks s x) : LawTo l a x :=
  ⟨fun k => (h _).mono fun _ e => e.trans_lt k, fun p k => (h _).mono fun _ e => (k.trans_le (rks_mono _ p.le)).trans_eq e.symm⟩

theorem tight (h : LawTo l a x) (k : Lies univ a := by exact Nominal.lies _) : Tight l a :=
  ⟨k, fun _ p => ((tendsto_rks_atBot x).eventually_lt_const p).exists.imp fun _ => h.lt⟩

protected theorem comp (h : LawTo l a x) {f : κ → ι} (t : Tendsto f l' l) : LawTo l' (fun j => a (f j)) x :=
  ⟨fun k => t.eventually (h.lt k), fun p k => t.eventually (h.gt p k)⟩

protected theorem mono {m : Filter ι} (h : LawTo l a x) (k : m ≤ l) : LawTo m a x := h.comp (f := id) k

protected theorem congr (h : LawTo l a x) (e : ∀ s, ∀ᶠ i in l, rks s (a' i) = rks s (a i)) (f : ∀ s, rks s y = rks s x) : LawTo l a' y :=
  ⟨fun {s _} k => ((h.lt (f s ▸ k)).and (e s)).mono (by grind), fun {s t _} p k => ((h.gt p (f s ▸ k)).and (e t)).mono (by grind)⟩

theorem eventually_lt_rank (h : LawTo l a x) (k : r < ‖x‖) : ∀ᶠ i in l, r < ‖a i‖ :=
  let ⟨s, p⟩ := ((tendsto_rks_atTop x).eventually_const_lt k).exists
  (h.gt (lt_add_one s) p).mono fun _ e => e.trans_le (rks_le_rank ..)

theorem tendsto_rks (h : LawTo l a x) (c : ContinuousAt (rks · x) s) : Tendsto (fun i => rks s (a i)) l (𝓝 (rks s x)) :=
  tendsto_order.2 ⟨fun _ p => let ⟨_, q, e⟩ := (c.tendsto.eventually_const_lt p).exists_lt; h.gt q e, fun _ => h.lt⟩

theorem ae_tendsto (h : LawTo l a x) : ∀ᵐ s, Tendsto (fun i => rks s (a i)) l (𝓝 (rks s x)) :=
  ((monotone_rks x).countable_not_continuousAt.ae_notMem _).mono fun _ c => h.tendsto_rks (not_not.1 c)

theorem exists_countable (h : LawTo l a x) : ∃ m, l ≤ m ∧ m.IsCountablyGenerated ∧ LawTo m a x := by
  let S : ℚ × ℚ ⊕ ℚ × ℚ → Set ι := Sum.elim (fun p => {i | rks p.1 (a i) < p.2}) fun p => {i | p.2 < rks p.1 (a i)}
  have k p (m : S p ∈ l) : S p ∈ generate (range S ∩ l.sets) := mem_generate_of_mem ⟨mem_range_self p, m⟩
  refine ⟨generate (range S ∩ l.sets), le_generate_iff.2 inter_subset_right, ⟨_, (countable_range S).mono inter_subset_left, rfl⟩,
    fun {s r} p => ?_, fun {s t r} p e => ?_⟩
  · obtain ⟨q, p, e⟩ := exists_rat_btwn p
    obtain ⟨t, p, o⟩ := Limit.exists_gt_rks_lt p
    obtain ⟨u, p, f⟩ := exists_rat_btwn p
    exact mem_of_superset (k (.inl (u, q)) (h.lt ((rks_mono _ f.le).trans_lt o))) fun i m => ((rks_mono _ p.le).trans_lt m).trans e
  · obtain ⟨q, e, o⟩ := exists_rat_btwn e
    obtain ⟨u, p, f⟩ := exists_rat_btwn p
    exact mem_of_superset (k (.inr (u, q)) (h.gt p o)) fun i m => (e.trans m).trans_le (rks_mono _ f.le)

theorem lintegral_le (h : LawTo l a x) {f : ℝ → ℝ} (c : Continuous f) (S : Set ℝ) :
    ∫⁻ s in S, .ofReal (f (rks s x)) ≤ liminf (fun i => ∫⁻ s in S, .ofReal (f (rks s (a i)))) l := by
  obtain rfl | n := l.eq_or_neBot
  · simp
  obtain ⟨m, p, _, h⟩ := h.exists_countable
  have := n.mono p
  refine le_trans ?_ ((MeasureTheory.lintegral_liminf_le fun i => by fun_prop).trans (liminf_le_liminf_of_le p))
  exact MeasureTheory.lintegral_mono_ae <| MeasureTheory.ae_restrict_of_ae <| h.ae_tendsto.mono fun s t =>
    (ENNReal.tendsto_ofReal ((c.tendsto _).comp t)).liminf_eq.ge

theorem tendsto_lintegral (h : LawTo l a x) {f : ℝ → ℝ} (c : Continuous f) (b : ∀ r ∈ Icc 0 1, f r ≤ 1) {S : Set ℝ} (o : MeasurableSet S)
    (k : ∀ᶠ i in l, ∀ r ∈ S, r ∉ Icc s s' → f (rks r (a i)) ≤ 0) :
    Tendsto (fun i => ∫⁻ s in S, .ofReal (f (rks s (a i)))) l (𝓝 (∫⁻ s in S, .ofReal (f (rks s x)))) := by
  obtain ⟨m, p, _, h⟩ := h.exists_countable
  refine .mono_left ?_ (le_inf p (le_principal_iff.2 k))
  refine MeasureTheory.tendsto_lintegral_filter_of_dominated_convergence ((Icc s s').indicator 1) (.of_forall fun i => by fun_prop)
    (eventually_inf_principal.2 (.of_forall fun i k => MeasureTheory.ae_restrict_of_forall_mem o fun r m => ?_))
    (ne_top_of_le_ne_top (by simp) (MeasureTheory.setLIntegral_le_lintegral ..))
    (MeasureTheory.ae_restrict_of_ae <| (h.mono inf_le_left).ae_tendsto.mono fun s t => ENNReal.tendsto_ofReal ((c.tendsto _).comp t))
  by_cases q : r ∈ Icc s s'
  · simpa [indicator_of_mem q] using b _ ⟨rks_nonneg r (a i), rks_le_one ..⟩
  · simpa [indicator_of_notMem q] using k r m q

theorem tendsto_lenTo (h : LawTo l a x) (s : ℝ) : Tendsto (fun i => lenTo s (a i)) l (𝓝 (lenTo s x)) := by
  obtain ⟨m, p, _, h⟩ := h.exists_countable
  refine (MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ => 1) (.of_forall fun i => ?_)
    (.of_forall fun i => .of_forall fun r => ?_) (MeasureTheory.integrable_const _)
    (MeasureTheory.ae_restrict_of_ae <| h.ae_tendsto.mono fun s t => t.const_sub 1)).mono_left p
  · exact ((measurable_rks _).const_sub 1).aestronglyMeasurable
  · simp [abs_of_nonneg]

theorem len_le_liminf (h : LawTo l a x) : len x ≤ liminf (fun i => len (a i)) l := h.lintegral_le (f := (1 - ·)) (by fun_prop) _

theorem pole_le_liminf (h : LawTo l a x) : pole x ≤ liminf (fun i => pole (a i)) l := h.lintegral_le continuous_id _

theorem tendsto_pole (h : LawTo l a x) (k : ∀ᶠ i in l, s ≤ v (a i)) : Tendsto (fun i => pole (a i)) l (𝓝 (pole x)) :=
  h.tendsto_lintegral (s := s) (s' := 0) continuous_id (fun _ m => m.2) measurableSet_Iio <|
    k.mono fun i k r p q => (rks_eq_zero_of_le k (by grind)).le

theorem tendsto_len (h : LawTo l a x) (k : ∀ᶠ i in l, rks s (a i) = 1) : Tendsto (fun i => len (a i)) l (𝓝 (len x)) :=
  h.tendsto_lintegral (s := 0) (s' := s) (f := (1 - ·)) (by fun_prop) (by grind) measurableSet_Ioi <|
    k.mono fun i k r p q => sub_nonpos.2 (k ▸ rks_mono _ (by grind))

theorem tendsto_rank (h : LawTo l a x) (k : ∀ᶠ i in l, rks s (a i) = ‖a i‖) : Tendsto (fun i => ‖a i‖) l (𝓝 ‖x‖) :=
  tendsto_order.2 ⟨fun _ => h.eventually_lt_rank, fun _ p => ((h.lt ((rks_le_rank s x).trans_lt p)).and k).mono (by grind)⟩

theorem tendsto_rank_idem (h : LawTo l a x) (k : ∀ᶠ i in l, a i * a i = a i) : Tendsto (fun i => ‖a i‖) l (𝓝 ‖x‖) :=
  h.tendsto_rank (k.mono fun _ k => rks_idem k le_rfl)

theorem tendsto_rank_consts (h : LawTo l a x) (k : ∀ᶠ i in l, a i ∈ consts (E i)) : Tendsto (fun i => ‖a i‖) l (𝓝 ‖x‖) :=
  h.tendsto_rank (k.mono fun _ k => rks_const k le_rfl)

variable [l.NeBot]

theorem rks_le (h : LawTo l a x) (p : s < s') (k : ∀ᶠ i in l, rks s' (a i) ≤ r) : rks s x ≤ r :=
  not_lt.1 fun q => let ⟨_, c, d⟩ := ((h.gt p q).and k).exists; c.not_ge d

theorem le_rks (h : LawTo l a x) (k : ∀ᶠ i in l, r ≤ rks s (a i)) : r ≤ rks s x :=
  not_lt.1 fun q => let ⟨_, c, d⟩ := ((h.lt q).and k).exists; c.not_ge d

theorem rks_le_rks (h : LawTo l a x) (k : LawTo l a' y) (e : ∀ r > s, ∀ᶠ i in l, rks r (a i) ≤ rks r (a' i)) : rks s x ≤ rks s y :=
  le_of_forall_gt_imp_ge_of_dense fun _ q =>
    let ⟨t, p, q⟩ := Limit.exists_gt_rks_lt q; h.rks_le p (((k.lt q).and (e t p)).mono fun _ c => c.2.trans c.1.le)

theorem rks_eq (h : LawTo l a x) (k : LawTo l a y) (s : ℝ) : rks s x = rks s y :=
  (h.rks_le_rks k (by simp)).antisymm (k.rks_le_rks h (by simp))

theorem le_v_iff (h : LawTo l a x) : s ≤ v x ↔ ∀ r < s, Tendsto (fun i => rks r (a i)) l (𝓝 0) := by
  rw [le_v_iff_rks]
  refine ⟨fun k r p => Limit.tendsto_rks_zero_iff.2 fun ε q => h.lt ((k r p).trans_lt q), fun k r p => ?_⟩
  obtain ⟨t, p, q⟩ := exists_between p
  exact (rks_nonneg ..).antisymm' (le_of_forall_gt_imp_ge_of_dense fun _ e => h.rks_le p ((k t q).eventually_le_const e))

theorem le_v (h : LawTo l a x) {e : EReal} (k : ∀ᶠ i in l, e ≤ v (a i)) : e ≤ v x :=
  Limit.ereal_le fun _ p => h.le_v_iff.2 fun _ q => tendsto_nhds_of_eventually_eq (k.mono fun _ k => rks_eq_zero_of_le (p.trans k) q)

theorem le_v_of_forall (h : LawTo l a x) (k : ∀ r < s, ∀ᶠ i in l, r ≤ v (a i)) : s ≤ v x :=
  le_v_of_forall_lt fun r p => h.le_v (k r p)

theorem eq_zero_iff (h : LawTo l a x) : x = 0 ↔ ∀ s, Tendsto (fun i => rks s (a i)) l (𝓝 0) :=
  ⟨fun e s => h.le_v_iff.1 (by simp [e]) s (lt_add_one s), fun k => eq_zero_of_forall_le_v fun _ => h.le_v_iff.2 fun r _ => k r⟩

theorem rank_le (h : LawTo l a x) (k : ∀ᶠ i in l, ‖a i‖ ≤ r) : ‖x‖ ≤ r :=
  not_lt.1 fun q => let ⟨_, c, d⟩ := ((h.eventually_lt_rank q).and k).exists; c.not_ge d

theorem len_le (h : LawTo l a x) {C : ℝ≥0∞} (k : ∀ᶠ i in l, len (a i) ≤ C) : len x ≤ C :=
  h.len_le_liminf.trans (liminf_le_of_frequently_le' k.frequently)

theorem pole_le (h : LawTo l a x) {C : ℝ≥0∞} (k : ∀ᶠ i in l, pole (a i) ≤ C) : pole x ≤ C :=
  h.pole_le_liminf.trans (liminf_le_of_frequently_le' k.frequently)

theorem v_nonneg_of_pole (h : LawTo l a x) (k : Tendsto (fun i => pole (a i)) l (𝓝 0)) : 0 ≤ v x :=
  pole_eq_zero.1 (nonpos_iff_eq_zero.1 (h.pole_le_liminf.trans k.liminf_eq.le))

theorem isUnit_iff (h : LawTo l a x) : IsUnit x ↔ ∀ r < 1, ∃ s, ∀ᶠ i in l, r < rks s (a i) := by
  rw [isUnit_iff_rank]
  refine ⟨fun e r p => ?_, fun k => (rank_le_one x).antisymm (le_of_forall_lt_imp_le_of_dense fun r p => ?_)⟩
  · obtain ⟨s, q⟩ := ((tendsto_rks_atTop x).eventually_const_lt (e ▸ p)).exists
    exact ⟨_, h.gt (lt_add_one s) q⟩
  · obtain ⟨s, q⟩ := k r p
    exact (h.le_rks (q.mono fun _ => le_of_lt)).trans (rks_le_rank ..)

theorem within_iff (h : LawTo l a x) :
    Within s s' x ↔ (∀ r < s, Tendsto (fun i => rks r (a i)) l (𝓝 0)) ∧ ∀ r > s', Tendsto (fun i => rks r (a i)) l (𝓝 1) := by
  rw [within_iff_rks, h.le_v_iff]
  refine and_congr_right' ⟨fun e r p => tendsto_order.2 ⟨fun _ q => h.gt p (e ▸ q), fun _ q => .of_forall fun _ => (rks_le_one ..).trans_lt q⟩,
    fun k => (rks_le_one ..).antisymm (le_of_forall_gt_imp_ge_of_dense fun _ q => ?_)⟩
  obtain ⟨t, p, q⟩ := Limit.exists_gt_rks_lt q
  exact le_of_tendsto (k t p) ((h.lt q).mono fun _ => le_of_lt)

theorem within_of_forall (h : LawTo l a x) (k : ∀ ε > 0, ∀ᶠ i in l, Within (s - ε) (s' + ε) (a i)) : Within s s' x :=
  h.within_iff.2 ⟨fun r p => tendsto_nhds_of_eventually_eq ((k ((s - r) / 2) (by linarith)).mono fun _ k => k.rks_eq_zero (by linarith)),
    fun r p => tendsto_nhds_of_eventually_eq ((k (r - s') (by linarith)).mono fun _ k => k.rks_eq_one (by linarith))⟩

theorem within (h : LawTo l a x) (k : ∀ᶠ i in l, Within s s' (a i)) : Within s s' x :=
  h.within_of_forall fun _ p => k.mono fun _ k => k.mono (by linarith) (by linarith)

end LawTo

end QuaternionForms

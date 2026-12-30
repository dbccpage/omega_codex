import Gln.GaussianModel.QuaternionForms.Plane.Basic.Functions

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory Metric
open scoped ENNReal
variable {E E' : Type} [VField E] [VField E'] {γ α : Type*} [MulAction 𝔖 γ] {w : γ} {s s' t t' C C' : ℝ} {S : Set Site}
variable {T T' β β' : Type*} [MeasurableSpace T] [MeasurableSpace T'] {u : Label E T} {V : Set T} {ε : ℝ}

theorem rks_tensor_le {e a : E} (p : a ⫫ e) (h : C ≤ v e) (s : ℝ) : rks s (e * a) ≤ ‖e‖ * rks (s - C) a := by
  refine ge_of_tendsto (x := 𝓝[>] rks (s - C) a) ((tendsto_id.const_mul ‖e‖).mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall fun r l => ?_)
  obtain ⟨b, ⟨k, l⟩, q⟩ := p.exists_fresh (exists_of_rks_lt l) fun g f b k => by rwa [v_smul, ← f, ← smul_sub, rank_smul]
  obtain ⟨x, x0, x1⟩ := EReal.lt_iff_exists_real_btwn.1 k
  norm_cast at x0
  grw [rks_le (b := e * b) (lt_of_lt_of_le (mod_cast by linarith) (le_v_mul h x1.le)), ← mul_sub, Apart.rank_mul (by apart), l]; rfl

@[simp] theorem conjLabel_apply (c : Eˣ) : conjLabel c u V = c * u V * ↑c⁻¹ := rfl
@[simp] theorem conjLabel_law (c : Eˣ) : (conjLabel c u).law = u.law := rfl

def stepSum (u : Label E T) (a : β → E) (f : SimpleFunc T β) : E := ∑ y ∈ f.range, u (f ⁻¹' {y}) * a y

namespace stepSum
variable {f : SimpleFunc T β} {a b : β → E}

theorem eq_sum {F : Finset β} (h : ∀ y, f y ∈ F) : stepSum u a f = ∑ y ∈ F, u (f ⁻¹' {y}) * a y :=
  Finset.sum_subset (SimpleFunc.forall_mem_range.2 h) fun y _ n => by simp [(f.preimage_eq_empty_iff y).2 n]

theorem map (g : β → β') (a : β' → E) : stepSum u a (f.map g) = stepSum u (a ∘ g) f := by
  classical
  rw [stepSum, SimpleFunc.range_map]
  refine Finset.sum_image' _ fun y _ => ?_
  rw [SimpleFunc.map_preimage_singleton, ← Finset.set_biUnion_preimage_singleton,
    ← u.sum (fun _ _ => f.measurableSet_preimage _) (pairwiseDisjoint_fiber _ _), Finset.sum_mul]
  exact Finset.sum_congr rfl (by simp +contextual)

theorem const (c : E) : stepSum u (fun _ => c) f = c := by
  rw [stepSum, ← Finset.sum_mul, u.sum (fun _ _ => f.measurableSet_preimage _) (pairwiseDisjoint_fiber _ _),
    Finset.set_biUnion_preimage_singleton]; simp

theorem sub (b : β' → E) (f' : SimpleFunc T β') : stepSum u a f - stepSum u b f' = stepSum u (fun p => a p.1 - b p.2) (f.pair f') := by
  refine (congrArg₂ _ (map (f := f.pair f') Prod.fst a) (map (f := f.pair f') Prod.snd b)).trans ?_
  simp [stepSum, mul_sub]

theorem integral (f : SimpleFunc T β) (φ : β → ℝ) : ∫ y in V, φ (f y) ∂u.law = ∑ y ∈ f.range, u.law.real (V ∩ f ⁻¹' {y}) * φ y := by
  classical
  have e y : φ (f y) = ∑ x ∈ f.range, (f ⁻¹' {x}).indicator (fun _ => φ x) y := by simp [indicator]
  simp only [e]
  rw [integral_finsetSum _ fun _ _ => (integrable_const _).indicator (f.measurableSet_preimage _)]
  simp [integral_indicator (f.measurableSet_preimage _), f.measurableSet_preimage, inter_comm]

variable [MetricSpace T] [SecondCountableTopology T]

theorem null_or (u : Label E T) (f : SimpleFunc T β) (x : β) : u (f ⁻¹' {x}) = 0 ∨ ∃ y ∈ u.law.support, f y = x := by
  rw [u.eq_zero_iff (f.measurableSet_preimage _), or_iff_not_imp_right]
  exact fun h => measure_mono_null (fun y e m => h ⟨y, m, e⟩) Measure.measure_compl_support

theorem rks_le (i : ∀ V, C ≤ v (u V)) (p : ∀ y ∈ u.law.support, a (f y) ⫫ u) (m : MeasurableSet V) (s : ℝ) :
    rks s (u V * stepSum u a f) ≤ ∫ y in V, rks (s - C) (a (f y)) ∂u.law := by
  grw [integral f fun x => rks _ (a x), stepSum, Finset.mul_sum, rks_sum_le]
  refine Finset.sum_le_sum fun x _ => ?_
  have n := f.measurableSet_preimage {x}
  rw [← mul_assoc, ← u.rank (m.inter n)]
  obtain z | ⟨y, k, rfl⟩ := null_or u f x
  · simp [z, ← u.mul m n]
  · rw [u.mul m n]; exact rks_tensor_le (by have := p y k; apart) (i _) s

theorem rks_eq (i : ∀ V, 0 ≤ v (u V)) (p : ∀ y ∈ u.law.support, a (f y) ⫫ u) (m : MeasurableSet V) (s : ℝ) :
    rks s (u V * stepSum u a f) = ∫ y in V, rks s (a (f y)) ∂u.law := by
  have n x := f.measurableSet_preimage {x}
  have o : OrthogonalIdempotents fun x => u (f ⁻¹' {x}) := ⟨fun _ => u.idem _, fun x y d => by
    simp [u.mul (n x) (n y), ← preimage_inter, (disjoint_singleton.2 d).inter_eq]⟩
  rw [integral f fun x => rks _ (a x), stepSum, Finset.mul_sum, rks_sum_of_blocks o o fun x _ => ⟨i _, i _, ?_, ?_⟩]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [← mul_assoc, ← u.rank (m.inter (n x))]
    obtain z | ⟨y, k, rfl⟩ := null_or u f x
    · simp [z, ← u.mul m (n x)]
    · rw [u.mul m (n _)]; exact rks_idem_mul (by have := p y k; apart) (u.idem _) (i _) s
  · rw [(u.commute_apply ..).left_comm, ← mul_assoc _ _ (a x), u.idem]
  · obtain z | ⟨y, k, rfl⟩ := null_or u f x
    · simp [z]
    · rw [mul_assoc, (Apart.commute (by have := p y k; apart)).right_comm, u.idem]

theorem mul (p : ∀ y ∈ u.law.support, a (f y) ⫫ u) : stepSum u a f * stepSum u b f = stepSum u (fun x => a x * b x) f := by
  rw [stepSum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x m => ?_
  obtain z | ⟨y, k, rfl⟩ := null_or u f x
  · simp [z]
  have c V : Commute (a (f y)) (u V) := Apart.commute (by have := p y k; apart)
  simp only [stepSum, Finset.mul_sum, (c _).mul_mul_mul_comm]
  rw [Finset.sum_eq_single_of_mem _ m fun x _ d => ?_, u.idem]
  simp [u.mul, f.measurableSet_preimage, ← preimage_inter, (disjoint_singleton.2 d.symm).inter_eq]

end stepSum

variable [MetricSpace T] {K : Set T}

theorem hasBasis_finePartitions : (finePartitions K).HasBasis (0 < ·) fun δ => {f | ∀ y ∈ K, f y ∈ K ∧ dist (f y) y < δ} :=
  hasBasis_biInf_principal' (fun a p b q => ⟨min a b, lt_min p q, fun _ h y m => (h y m).imp_right (by simp +contextual), fun _ h y m => (h y m).imp_right (by simp)⟩) ⟨1, one_pos⟩

theorem eventually_finePartitions {K : Set T} {p : SimpleFunc T T → Prop} :
    (∀ᶠ f in finePartitions K, p f) ↔ ∃ δ > 0, ∀ f : SimpleFunc T T, (∀ y ∈ K, f y ∈ K ∧ dist (f y) y < δ) → p f := hasBasis_finePartitions.eventually_iff

theorem eventually_fine (p : 0 < ε) : ∀ᶠ f in finePartitions K, ∀ y ∈ K, f y ∈ K ∧ dist (f y) y < ε := hasBasis_finePartitions.mem_of_mem p

instance : (finePartitions K).IsCountablyGenerated :=
  (hasBasis_finePartitions.to_hasBasis' (p' := fun _ : ℕ => True) (s' := fun n => {f : SimpleFunc T T | ∀ y ∈ K, f y ∈ K ∧ dist (f y) y < 1 / (n + 1)})
    (fun _ p => (exists_nat_one_div_lt p).imp fun _ l => ⟨trivial, fun _ h y m => (h y m).imp_right (·.trans l)⟩)
    fun _ _ => eventually_fine (by positivity)).isCountablyGenerated

theorem tendsto_finePartitions {y : T} (m : y ∈ K) : Tendsto (fun f => f y) (finePartitions K) (𝓝[K] y) :=
  nhdsWithin_basis_ball.tendsto_right_iff.2 fun _ p => (eventually_fine p).mono fun _ h => (h y m).symm

variable [SecondCountableTopology T] [BorelSpace T] [MetricSpace T'] [SecondCountableTopology T'] [BorelSpace T'] {a b : T → E} {c : E}

theorem neBot_finePartitions [Nonempty T] {K : Set T} (h : IsCompact K) : (finePartitions K).NeBot := hasBasis_finePartitions.neBot_iff.2 fun {δ} p => by
  obtain ⟨F, s, f, c⟩ := h.finite_cover_balls p
  suffices ∃ f : SimpleFunc T T, ∀ y ∈ ⋃ x ∈ F, ball x δ, f y ∈ F ∧ dist (f y) y < δ from this.imp fun f h y m => (h y (c m)).imp_left (@s _)
  clear s c
  induction F, f using Set.Finite.induction_on with
  | empty => exact ⟨.const _ ‹Nonempty T›.some, by simp⟩
  | @insert x F _ _ k =>
    obtain ⟨f, k⟩ := k
    refine ⟨.piecewise (ball x δ) measurableSet_ball (.const _ x) f, fun y m => ?_⟩
    rw [biUnion_insert] at m
    rw [SimpleFunc.piecewise_apply]; split_ifs with n
    exacts [⟨.inl rfl, mem_ball'.1 n⟩, (k y (m.resolve_left n)).imp_left .inr]

theorem integralInMeasure_eq_of_tendstoM (h : IsCompact u.law.support) (k : TendstoM (stepSum u a) (finePartitions u.law.support) c) : directIntegralInMeasure u a = c :=
  have := u.nonempty; have := neBot_finePartitions h
  TendstoM.unique (Classical.epsilon_spec (p := TendstoM (riemannSum u a) _) ⟨c, k⟩) k

theorem integralInMeasure_congr (e : EqOn a b u.law.support) : directIntegralInMeasure u a = directIntegralInMeasure u b := by
  have k : ∀ᶠ f in finePartitions u.law.support, riemannSum u a f = riemannSum u b f := (eventually_fine one_pos).mono fun f h =>
    Finset.sum_congr rfl fun x _ => by obtain z | ⟨y, m, rfl⟩ := stepSum.null_or u f x; simp [z]; rw [e (h y m).1]
  exact congrArg Classical.epsilon (funext fun c => propext ⟨(TendstoM.congr · k), (TendstoM.congr · (EventuallyEq.symm k))⟩)

theorem integralInMeasure_const (h : IsCompact u.law.support) (c : E) : directIntegralInMeasure u (fun _ => c) = c := integralInMeasure_eq_of_tendstoM h (tendstoM_const.congr (by simp [stepSum.const]))

theorem HasDirectIntegralInMeasure.add (h : HasDirectIntegralInMeasure u a) (k : HasDirectIntegralInMeasure u b) : HasDirectIntegralInMeasure u fun y => a y + b y :=
  ⟨h.1, h.2, h.cont.add k.cont, fun y m => (h.apart y m).add (k.apart y m)⟩

theorem HasDirectIntegralInMeasure.sub (h : HasDirectIntegralInMeasure u a) (k : HasDirectIntegralInMeasure u b) : HasDirectIntegralInMeasure u fun y => a y - b y :=
  ⟨h.1, h.2, h.cont.sub k.cont, fun y m => (h.apart y m).sub (k.apart y m)⟩

theorem HasDirectIntegralInMeasure.mul (h : HasDirectIntegralInMeasure u a) (k : HasDirectIntegralInMeasure u b) : HasDirectIntegralInMeasure u fun y => a y * b y :=
  ⟨h.1, h.2, h.cont.mul k.cont, fun y m => (h.apart y m).mul (k.apart y m)⟩

theorem HasDirectIntegralInMeasure.const (h : HasDirectIntegralInMeasure u a) (p : c ⫫ u) : HasDirectIntegralInMeasure u fun _ => c := ⟨h.1, h.2, continuousOn_const, fun _ _ => p⟩
theorem HasDirectIntegralInMeasure.neBot (h : HasDirectIntegralInMeasure u a) : (finePartitions u.law.support).NeBot := have := u.nonempty; neBot_finePartitions h.1

theorem stepSum.rks_le_const {f : SimpleFunc T β} {a : β → E} (i : ∀ V, C ≤ v (u V)) (p : ∀ y ∈ u.law.support, a (f y) ⫫ u ∧ rks (s - C) (a (f y)) ≤ ε) :
    rks s (stepSum u a f) ≤ ε := by
  simpa using (stepSum.rks_le i (fun y m => (p y m).1) .univ s).trans (integral_mono_of_nonneg (.of_forall (by simp)) (integrable_const ε)
    (ae_restrict_of_ae (mem_of_superset Measure.support_mem_ae fun y m => (p y m).2)))

theorem HasDirectIntegralInMeasure.tendsto_rks (h : HasDirectIntegralInMeasure u a) :
    ∀ᵐ y ∂u.law, ∀ s, Tendsto (fun f => rks s (a (f y))) (finePartitions u.law.support) (𝓝 (rks s (a y))) :=
  mem_of_superset Measure.support_mem_ae fun y m => ((tendstoM_iff.2 (h.cont y m)).comp (tendsto_finePartitions m)).rks

theorem HasDirectIntegralInMeasure.tendsto_integral (h : HasDirectIntegralInMeasure u a) (V s) :
    Tendsto (fun f => ∫ y in V, rks s (a (f y)) ∂u.law) (finePartitions u.law.support) (𝓝 (∫ y in V, rks s (a y) ∂u.law)) :=
  tendsto_integral_filter_of_dominated_convergence (fun _ => 1) (.of_forall fun f => (f.map fun y => rks s (a y)).aestronglyMeasurable)
    (by simp [abs_of_nonneg]) (integrable_const _) (ae_restrict_of_ae (h.tendsto_rks.mono fun _ h => h s))

theorem HasDirectIntegralInMeasure.integrable (h : HasDirectIntegralInMeasure u a) (s : ℝ) : Integrable (fun y => rks s (a y)) u.law :=
  have := h.neBot
  .of_bound (aestronglyMeasurable_of_tendsto_ae _ (fun f : SimpleFunc T T => (f.map fun y => rks s (a y)).aestronglyMeasurable)
    (h.tendsto_rks.mono fun _ h => h s)) 1 (by simp [abs_of_nonneg])

theorem HasDirectIntegralInMeasure.aemeasurable (h : HasDirectIntegralInMeasure u a) (ν : Measure ℝ) : AEMeasurable (fun p : ℝ × T => rks p.1 (a p.2)) (ν.prod u.law) :=
  have := h.neBot
  aemeasurable_of_tendsto_metrizable_ae _ (fun f : SimpleFunc T T => ((f.comp _ measurable_snd).measurable_bind (fun y (p : ℝ × T) => rks p.1 (a y))
    fun _ => (measurable_rks _).comp measurable_fst).aemeasurable) ((Measure.quasiMeasurePreserving_snd.ae h.tendsto_rks).mono fun p h => h p.1)

variable [VComplete E]

theorem HasDirectIntegralInMeasure.tendsto (h : HasDirectIntegralInMeasure u a) : TendstoM (riemannSum u a) (finePartitions u.law.support) (directIntegralInMeasure u a) := by
  have := h.neBot
  suffices ∃ c, TendstoM (stepSum u a) (finePartitions u.law.support) c from let ⟨c, k⟩ := this; integralInMeasure_eq_of_tendstoM h.1 k ▸ k
  refine exists_tendstoM fun s => Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε p => ?_
  obtain ⟨C, i⟩ := h.bounded
  obtain ⟨δ, q, l⟩ := exists_uniform_rks h.cont h.1 (s - C) p
  filter_upwards [(eventually_fine (half_pos q)).prod_mk (eventually_fine (half_pos q))] with f ⟨k, k'⟩
  rw [sub_zero, mem_closedBall_zero_iff, Real.norm_of_nonneg (by simp), stepSum.sub]
  exact stepSum.rks_le_const i fun y m => ⟨(h.apart _ (k y m).1).sub (h.apart _ (k' y m).1),
    l _ (k y m).1 (f.2 y) (k' y m).1 (by linarith [dist_triangle_right (f.1 y) (f.2 y) y, (k y m).2, (k' y m).2])⟩

theorem HasDirectIntegralInMeasure.rks_sub_stepSum (h : HasDirectIntegralInMeasure u a) (i : ∀ V, C ≤ v (u V)) {f : SimpleFunc T β} {b : β → E}
    (p : ∀ y ∈ u.law.support, b (f y) ⫫ u ∧ rks (s - C) (a y - b (f y)) ≤ ε) : rks s (directIntegralInMeasure u a - stepSum u b f) ≤ ε := by
  have := h.neBot
  refine le_of_forall_pos_le_add fun η q => le_of_tendsto ((h.tendsto.sub tendstoM_const).rks s) ?_
  obtain ⟨δ, q, l⟩ := exists_uniform_rks h.cont h.1 (s - C) q
  filter_upwards [eventually_fine q] with g k
  rw [show riemannSum u a g = stepSum u a g from rfl, stepSum.sub]
  refine stepSum.rks_le_const i fun y m => ⟨(h.apart _ (k y m).1).sub (p y m).1, ?_⟩
  grw [SimpleFunc.pair_apply, ← sub_add_sub_cancel' (a y), rks_add_le, (p y m).2, l _ (k y m).1 y m (k y m).2]

theorem HasDirectIntegralInMeasure.integralInMeasure_add (h : HasDirectIntegralInMeasure u a) (k : HasDirectIntegralInMeasure u b) : directIntegralInMeasure u (fun y => a y + b y) = directIntegralInMeasure u a + directIntegralInMeasure u b :=
  integralInMeasure_eq_of_tendstoM h.1 ((h.tendsto.add k.tendsto).congr (by simp [riemannSum, stepSum, mul_add, Finset.sum_add_distrib]))

theorem HasDirectIntegralInMeasure.integralInMeasure_sub (h : HasDirectIntegralInMeasure u a) (k : HasDirectIntegralInMeasure u b) : directIntegralInMeasure u (fun y => a y - b y) = directIntegralInMeasure u a - directIntegralInMeasure u b :=
  integralInMeasure_eq_of_tendstoM h.1 ((h.tendsto.sub k.tendsto).congr (by simp [riemannSum, stepSum, mul_sub]))

theorem HasDirectIntegralInMeasure.directIntegralInMeasure_mul (h : HasDirectIntegralInMeasure u a) (k : HasDirectIntegralInMeasure u b) : directIntegralInMeasure u (fun y => a y * b y) = directIntegralInMeasure u a * directIntegralInMeasure u b :=
  integralInMeasure_eq_of_tendstoM h.1 ((h.tendsto.mul k.tendsto).congr ((eventually_fine one_pos).mono fun _ l => stepSum.mul fun y m => h.apart _ (l y m).1))

theorem HasDirectIntegralInMeasure.integralInMeasure_smul (h : HasDirectIntegralInMeasure u a) (g : 𝔖) : directIntegralInMeasure (g • u) (fun y => g • a y) = g • directIntegralInMeasure u a :=
  integralInMeasure_eq_of_tendstoM h.1 ((h.tendsto.smul g).congr (by simp [riemannSum, stepSum, Finset.smul_sum]))

theorem HasDirectIntegralInMeasure.integralInMeasure_image (h : HasDirectIntegralInMeasure u a) (φ : E →ᵥ E') : directIntegralInMeasure (u.image φ.toOpHom) (fun y => φ (a y)) = φ (directIntegralInMeasure u a) :=
  integralInMeasure_eq_of_tendstoM h.1 ((h.tendsto.map φ).congr (by simp [riemannSum, stepSum]))

theorem HasDirectIntegralInMeasure.integralInMeasure_conjLabel (h : HasDirectIntegralInMeasure u a) (c : Eˣ) (k : ∀ y ∈ u.law.support, Commute (c : E) (a y)) :
    directIntegralInMeasure (conjLabel c u) a = c * directIntegralInMeasure u a * ↑c⁻¹ := by
  refine integralInMeasure_eq_of_tendstoM h.1 (((tendstoM_const.mul h.tendsto).mul tendstoM_const).congr ((eventually_fine one_pos).mono fun f l => ?_))
  rw [riemannSum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  obtain z | ⟨y, m, rfl⟩ := stepSum.null_or u f x
  · simp [z]
  · simp [mul_assoc, (k _ (l y m).1).units_inv_left.eq]

theorem eventually_riemannSum_mem {A : Subring E} (p : ∀ V, u V ∈ A) (k : ∀ y ∈ u.law.support, a y ∈ A) :
    ∀ᶠ f in finePartitions u.law.support, riemannSum u a f ∈ A :=
  (eventually_fine one_pos).mono fun f l => sum_mem fun x _ => by
    obtain z | ⟨y, m, rfl⟩ := stepSum.null_or u f x
    exacts [by simp [z], mul_mem (p _) (k _ (l y m).1)]

theorem HasDirectIntegralInMeasure.commute (h : HasDirectIntegralInMeasure u a) (p : ∀ V, Commute c (u V)) (k : ∀ y ∈ u.law.support, Commute c (a y)) : Commute c (directIntegralInMeasure u a) :=
  have := h.neBot
  ((tendstoM_const.mul h.tendsto).congr ((eventually_riemannSum_mem (A := .centralizer {c}) (fun V _ e => e ▸ p V) fun y m _ e => e ▸ k y m).mono
    fun _ h => h c rfl)).unique (h.tendsto.mul tendstoM_const)

theorem HasDirectIntegralInMeasure.commute_label (h : HasDirectIntegralInMeasure u a) (V) : Commute (u V) (directIntegralInMeasure u a) :=
  h.commute (by simp) fun y m => (Label.apply_apart (h.apart y m).symm).commute

theorem HasDirectIntegralInMeasure.lies (h : HasDirectIntegralInMeasure u a) (p : Lies S u) (k : ∀ y ∈ u.law.support, Lies S (a y)) : Lies S (directIntegralInMeasure u a) :=
  have := h.neBot; h.tendsto.lies (eventually_riemannSum_mem (A := lying E S) (Label.lies_iff.1 p) k)

theorem HasDirectIntegralInMeasure.rks_le (h : HasDirectIntegralInMeasure u a) (i : ∀ V, C ≤ v (u V)) (V) (s : ℝ) : rks s (u V * directIntegralInMeasure u a) ≤ ∫ y in V, rks (s - C) (a y) ∂u.law := by
  have := h.neBot
  by_cases m : MeasurableSet V
  · exact le_of_tendsto_of_tendsto ((tendstoM_const.mul h.tendsto).rks s) (h.tendsto_integral ..)
      ((eventually_fine one_pos).mono fun _ l => stepSum.rks_le i (fun y m => h.apart _ (l y m).1) m s)
  · simpa [u.junk m] using integral_nonneg fun _ => by simp

theorem HasDirectIntegralInMeasure.rks_eq (h : HasDirectIntegralInMeasure u a) (i : ∀ V, 0 ≤ v (u V)) (m : MeasurableSet V) (s : ℝ) : rks s (u V * directIntegralInMeasure u a) = ∫ y in V, rks s (a y) ∂u.law :=
  have := h.neBot
  tendsto_nhds_unique_of_eventuallyEq ((tendstoM_const.mul h.tendsto).rks s) (h.tendsto_integral ..)
    ((eventually_fine one_pos).mono fun _ l => stepSum.rks_eq i (fun y m => h.apart _ (l y m).1) m s)

theorem HasDirectIntegralInMeasure.le_v (h : HasDirectIntegralInMeasure u a) (i : ∀ V, 0 ≤ v (u V)) (k : ∀ y ∈ V, y ∈ u.law.support → s ≤ v (a y)) : s ≤ v (u V * directIntegralInMeasure u a) := le_v_iff_rks.2 fun r l => by
  by_cases m : MeasurableSet V
  · rw [h.rks_eq i m]
    exact setIntegral_eq_zero_of_ae_eq_zero (mem_of_superset Measure.support_mem_ae fun y p q => rks_eq_zero_of_le (k y q p) l)
  · simp [u.junk m]

theorem HasDirectIntegralInMeasure.poleAt_le (h : HasDirectIntegralInMeasure u a) (i : ∀ V, C ≤ v (u V)) (V) (s : ℝ) :
    poleAt s (u V * directIntegralInMeasure u a) ≤ ∫⁻ y in V, poleAt (s - C) (a y) ∂u.law := by
  have k := (h.aemeasurable (volume.restrict (Iio (s - C)))).mono_ac (.prod .rfl (Measure.absolutelyContinuous_restrict (s := V)))
  simp only [poleAt]
  rw [← lintegral_lintegral_swap k.ennreal_ofReal, ← (measurePreserving_add_right volume C).setLIntegral_comp_preimage_emb
    (measurableEmbedding_addRight C), preimage_add_const_Iio]
  refine lintegral_mono fun r => ?_
  grw [h.rks_le i, ofReal_integral_eq_lintegral_ofReal (h.integrable _).restrict (.of_forall (by simp)), add_sub_cancel_right]

theorem HasDirectIntegralInMeasure.rks_integralInMeasure (h : HasDirectIntegralInMeasure u a) (i : ∀ V, 0 ≤ v (u V)) (s : ℝ) : rks s (directIntegralInMeasure u a) = ∫ y, rks s (a y) ∂u.law := by
  simpa using h.rks_eq i .univ s

theorem HasDirectIntegralInMeasure.poleAt_eq (h : HasDirectIntegralInMeasure u a) (i : ∀ V, 0 ≤ v (u V)) (s : ℝ) : poleAt s (directIntegralInMeasure u a) = ∫⁻ y, poleAt s (a y) ∂u.law := by
  simp only [poleAt, h.rks_integralInMeasure i, fun r => ofReal_integral_eq_lintegral_ofReal (h.integrable r) (.of_forall (by simp))]
  exact lintegral_lintegral_swap (h.aemeasurable _).ennreal_ofReal

theorem HasDirectIntegralInMeasure.len_eq (h : HasDirectIntegralInMeasure u a) (i : ∀ V, 0 ≤ v (u V)) : len (directIntegralInMeasure u a) = ∫⁻ y, len (a y) ∂u.law := by
  refine (lintegral_congr fun r => ?_).trans (lintegral_lintegral_swap ((h.aemeasurable _).const_sub 1).ennreal_ofReal)
  rw [← ofReal_integral_eq_lintegral_ofReal (f := fun y => 1 - rks r (a y)) ((integrable_const _).sub (h.integrable r)) (.of_forall (by simp)),
    integral_sub (integrable_const _) (h.integrable r), h.rks_integralInMeasure i]; simp

end QuaternionForms

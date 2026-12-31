import Mathlib

noncomputable section
namespace GaussianFoundations.Motives
open Filter Topology MeasureTheory Set
variable {Ω Ω' E E' : Type*}

def Joint.both (g : ℕ → Ω → E) (g' : Ω' → E) (x : ℕ × (Ω ⊕ Ω')) : E := x.2.elim (g x.1) g'

@[simp] theorem Joint.both_inl (g : ℕ → Ω → E) (g' : Ω' → E) (n v) : both g g' (n, .inl v) = g n v := rfl
@[simp] theorem Joint.both_inr (g : ℕ → Ω → E) (g' : Ω' → E) (n v) : both g g' (n, .inr v) = g' v := rfl

variable [MeasurableSpace Ω] [MeasurableSpace Ω'] (𝒰 : Ultrafilter ℕ) (μ : Measure Ω) (μ' : Measure Ω')

def Joint.most : Filter (ℕ × (Ω ⊕ Ω')) := (𝒰 : Filter ℕ).curry ((ae μ).map .inl ⊔ (ae μ').map .inr)

open Joint in
structure Joint where
  finite : IsFiniteMeasure μ ∧ IsFiniteMeasure μ'
  alg : Subalgebra ℝ (ℕ × (Ω ⊕ Ω') → ℝ)
  bounded {h} : h ∈ alg → ∃ C, ∀ᶠ x in most 𝒰 μ μ', |h x| ≤ C
  closed {h} : (∀ ε > 0, ∃ k ∈ alg, ∀ᶠ x in most 𝒰 μ μ', |k x - h x| ≤ ε) → h ∈ alg
  near {h} : h ∈ alg → ∀ ε > 0, ∃ (k : ℕ → Ω → ℝ) (k' : ℕ → Ω' → ℝ), (∀ n, Integrable (k n) μ ∧ Integrable (k' n) μ') ∧
    Tendsto (fun n => ∫ v, k n v ∂μ - ∫ v, k' n v ∂μ') 𝒰 (𝓝 0) ∧
      ∀ᶠ n in 𝒰, (∀ᵐ v ∂μ, |k n v - h (n, .inl v)| ≤ ε) ∧ ∀ᵐ v ∂μ', |k' n v - h (n, .inr v)| ≤ ε

namespace Joint
variable {𝒰 μ μ'} {J : Joint 𝒰 μ μ'} {g : ℕ → Ω → E} {g' : Ω' → E} {h k : ℕ → Ω → ℝ} {h' k' : Ω' → ℝ}

theorem eventually_most {p : ℕ × (Ω ⊕ Ω') → Prop} :
    (∀ᶠ x in most 𝒰 μ μ', p x) ↔ ∀ᶠ n in 𝒰, (∀ᵐ v ∂μ, p (n, .inl v)) ∧ ∀ᵐ v ∂μ', p (n, .inr v) := .rfl

section
variable [TopologicalSpace E] [TopologicalSpace E']

structure Law (J : Joint 𝒰 μ μ') (g : ℕ → Ω → E) (g' : Ω' → E) : Prop where
  compact : ∃ K, IsCompact K ∧ ∀ᶠ x in most 𝒰 μ μ', both g g' x ∈ K
  mem {Φ : E → ℝ} : Continuous Φ → (fun x => Φ (both g g' x)) ∈ J.alg

theorem law_const (J : Joint 𝒰 μ μ') (c : E) : J.Law (fun _ _ => c) fun _ => c := by
  have e (x : ℕ × (Ω ⊕ Ω')) : both (fun _ _ => c) (fun _ => c) x = c := by rcases x with ⟨_, _ | _⟩ <;> rfl
  exact ⟨⟨{c}, by simp [e]⟩, fun _ => by simp only [e]; exact J.alg.algebraMap_mem _⟩

namespace Law

theorem comp (l : J.Law g g') {Φ : E → E'} (c : Continuous Φ) : J.Law (fun n v => Φ (g n v)) fun v => Φ (g' v) := by
  have e : both (fun n v => Φ (g n v)) (fun v => Φ (g' v)) = Φ ∘ both g g' := by ext ⟨_, _ | _⟩ <;> rfl
  obtain ⟨K, k, m⟩ := l.compact
  exact ⟨⟨_, k.image c, e ▸ m.mono fun _ => mem_image_of_mem _⟩, fun d => e ▸ l.mem (d.comp c)⟩

theorem congr {f f'} (l : J.Law g g') (e : ∀ᶠ n in 𝒰, ∀ᵐ v ∂μ, g n v = f n v) (e' : ∀ᵐ v ∂μ', g' v = f' v) : J.Law f f' := by
  have e : ∀ᶠ x in most 𝒰 μ μ', both g g' x = both f f' x := eventually_most.2 (e.mono fun _ e => ⟨e, e'⟩)
  exact ⟨l.compact.imp fun K k => ⟨k.1, (k.2.and e).mono fun _ h => h.2 ▸ h.1⟩,
    fun c => J.closed fun ε p => ⟨_, l.mem c, e.mono fun _ e => by simpa [e] using p.le⟩⟩

theorem of_separates (c : ∃ K, IsCompact K ∧ ∀ᶠ x in most 𝒰 μ μ', both g g' x ∈ K)
    (s : ∀ a b, a ≠ b → ∃ Φ : E → ℝ, Continuous Φ ∧ (fun x => Φ (both g g' x)) ∈ J.alg ∧ Φ a ≠ Φ b) : J.Law g g' := by
  refine ⟨c, fun {Φ} d => J.closed fun ε p => ?_⟩
  obtain ⟨K, k, m⟩ := c
  let pull : C(E, ℝ) →ₐ[ℝ] ℕ × (Ω ⊕ Ω') → ℝ := ⟨⟨⟨⟨fun Φ x => Φ (both g g' x), rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩, fun _ => rfl⟩
  obtain ⟨Ψ, a, l⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints (A := J.alg.comap pull)
    (fun a b n => let ⟨Ψ, c, m, n⟩ := s a b n; ⟨Ψ, ⟨⟨Ψ, c⟩, m, rfl⟩, n⟩) ⟨Φ, d⟩ k p
  exact ⟨pull Ψ, a, m.mono fun _ m => (l _ m).le⟩

theorem of_mem (m : both h h' ∈ J.alg) : J.Law h h' :=
  let ⟨C, b⟩ := J.bounded m
  of_separates ⟨Icc (-C) C, isCompact_Icc, b.mono fun _ => abs_le.1⟩ fun _ _ n => ⟨id, continuous_id, m, n⟩

theorem of_near (H : ∀ ε > 0, ∃ k k', J.Law k k' ∧ (∀ᶠ n in 𝒰, ∀ᵐ v ∂μ, |k n v - h n v| ≤ ε) ∧ ∀ᵐ v ∂μ', |k' v - h' v| ≤ ε) : J.Law h h' :=
  of_mem (J.closed fun ε p => let ⟨_, _, l, a, b⟩ := H ε p; ⟨_, l.mem continuous_id, eventually_most.2 (a.mono fun _ a => ⟨a, b⟩)⟩)

theorem prod [T35Space E] [T35Space E'] {f : ℕ → Ω → E'} {f'} (l : J.Law g g') (l' : J.Law f f') :
    J.Law (fun n v => (g n v, f n v)) fun v => (g' v, f' v) := by
  have e : both (fun n v => (g n v, f n v)) (fun v => (g' v, f' v)) = fun x => (both g g' x, both f f' x) := by ext1 ⟨_, _ | _⟩ <;> rfl
  obtain ⟨K, k, m⟩ := l.compact
  obtain ⟨K', k', m'⟩ := l'.compact
  refine of_separates ⟨_, k.prod k', e ▸ m.and m'⟩ fun a b n => ?_
  obtain n | n := not_and_or.1 (mt Prod.ext_iff.2 n) <;> obtain ⟨Φ, c, n⟩ := separatesPoints_continuous_of_t35Space n
  exacts [⟨_, Continuous.comp c continuous_fst, e ▸ l.mem c, n⟩, ⟨_, Continuous.comp c continuous_snd, e ▸ l'.mem c, n⟩]

theorem pi {I : Type*} [Finite I] {E : I → Type*} [∀ i, TopologicalSpace (E i)] [∀ i, T35Space (E i)] {g : ∀ i, ℕ → Ω → E i} {g' : ∀ i, Ω' → E i}
    (l : ∀ i, J.Law (g i) (g' i)) : J.Law (fun n v i => g i n v) fun v i => g' i v := by
  have e : both (fun n v i => g i n v) (fun v i => g' i v) = fun x i => both (g i) (g' i) x := by ext1 ⟨_, _ | _⟩ <;> rfl
  choose K k m using fun i => (l i).compact
  refine of_separates ⟨_, isCompact_pi_infinite k, e ▸ eventually_all.2 m⟩ fun a b n => ?_
  obtain ⟨i, n⟩ := Function.ne_iff.1 n
  obtain ⟨Φ, c, n⟩ := separatesPoints_continuous_of_t35Space n
  exact ⟨_, Continuous.comp c (continuous_apply i), e ▸ (l i).mem c, n⟩

theorem add (l : J.Law h h') (l' : J.Law k k') : J.Law (fun n v => h n v + k n v) fun v => h' v + k' v := (l.prod l').comp continuous_add
theorem sub (l : J.Law h h') (l' : J.Law k k') : J.Law (fun n v => h n v - k n v) fun v => h' v - k' v := (l.prod l').comp continuous_sub
theorem mul (l : J.Law h h') (l' : J.Law k k') : J.Law (fun n v => h n v * k n v) fun v => h' v * k' v := (l.prod l').comp continuous_mul
theorem const_mul (l : J.Law h h') (c : ℝ) : J.Law (fun n v => c * h n v) fun v => c * h' v := (J.law_const c).mul l

theorem sum {I : Type*} {s : Finset I} {h : I → ℕ → Ω → ℝ} {h' : I → Ω' → ℝ} (l : ∀ i ∈ s, J.Law (h i) (h' i)) :
    J.Law (fun n v => ∑ i ∈ s, h i n v) fun v => ∑ i ∈ s, h' i v := by
  induction s using Finset.cons_induction with
  | empty => exact J.law_const 0
  | cons a s _ i => rw [Finset.forall_mem_cons] at l; simpa only [Finset.sum_cons] using l.1.add (i l.2)

theorem of_tendsto {a : ℕ → ℝ} {c : ℝ} (t : Tendsto a 𝒰 (𝓝 c)) : J.Law (fun n _ => a n) fun _ => c := of_near fun ε p =>
  ⟨_, _, J.law_const c, (Metric.tendsto_nhds.1 t ε p).mono fun _ d => .of_forall fun _ => (abs_sub_comm ..).trans_le d.le, by simp [p.le]⟩

theorem select [CompactSpace E] (l : J.Law g g') {T : Type*} {τ : E → T} (c : IsLocallyConstant τ) (h : T → ℕ → Ω → ℝ) (h' : T → Ω' → ℝ)
    (H : ∀ σ, J.Law (h (τ σ)) (h' (τ σ))) : J.Law (fun n v => h (τ (g n v)) n v) fun v => h' (τ (g' v)) v := by
  classical
  simpa using sum (s := c.range_finite.toFinset) fun t m => (l.comp (c.comp fun s => if s = t then (1 : ℝ) else 0).continuous).mul
    (k := h t) (k' := h' t) (by obtain ⟨σ, rfl⟩ := c.range_finite.mem_toFinset.1 m; exact H σ)

theorem exists_compact (l : J.Law g g') : ∃ K, IsCompact K ∧ (∀ᶠ n in 𝒰, ∀ᵐ v ∂μ, g n v ∈ K) ∧ ∀ᵐ v ∂μ', g' v ∈ K :=
  l.compact.imp fun _ k => ⟨k.1, by simpa using eventually_most.1 k.2⟩

theorem integrable (l : J.Law h h') : Integrable h' μ' := by
  have := J.finite.2
  obtain ⟨K, k, -, m⟩ := l.exists_compact
  obtain ⟨C, b⟩ := k.isBounded.exists_norm_le
  refine .of_bound (AEMeasurable.aestronglyMeasurable (aemeasurable_of_unif_approx fun ε p => ?_)) C (m.mono fun _ => b _)
  obtain ⟨k, k', i, -, e⟩ := J.near (l.mem continuous_id) ε p
  obtain ⟨n, -, e⟩ := e.exists
  exact ⟨_, (i n).2.aemeasurable, e⟩

theorem eventually_integral (l : J.Law h h') {ε : ℝ} (e : 0 < ε) : ∀ᶠ n in 𝒰, ∀ u, Integrable u μ →
    (u ≤ h n → ∫ v, u v ∂μ ≤ ∫ v, h' v ∂μ' + ε) ∧ (h n ≤ u → ∫ v, h' v ∂μ' ≤ ∫ v, u v ∂μ + ε) := by
  obtain ⟨_, _⟩ := J.finite
  obtain ⟨δ, p, lt⟩ := exists_pos_mul_lt e (μ.real univ + μ'.real univ + 1)
  obtain ⟨k, k', i, t, e⟩ := J.near (l.mem continuous_id) δ p
  filter_upwards [e, Metric.tendsto_nhds.1 t δ p] with n ⟨a, b⟩ t u j
  simp only [id, both_inl, both_inr] at a b
  have b := norm_integral_le_of_norm_le_const (f := fun v => k' n v - h' v) b
  rw [integral_sub (i n).2 l.integrable, Real.norm_eq_abs, abs_le] at b
  rw [Real.dist_0_eq_abs, abs_lt] at t
  have le {f g : Ω → ℝ} (i : Integrable f μ) (j : Integrable g μ) (l : ∀ᵐ v ∂μ, f v - g v ≤ δ) : ∫ v, f v ∂μ - ∫ v, g v ∂μ ≤ μ.real univ * δ := by
    simpa only [integral_sub' i j, integral_const, smul_eq_mul] using integral_mono_ae (i.sub j) (integrable_const δ) l
  exact ⟨fun m => by linarith [le j (i n).1 (a.mono fun v a => by linarith [m v, abs_le.1 a])],
    fun m => by linarith [le (i n).1 j (a.mono fun v a => by linarith [m v, abs_le.1 a])]⟩

theorem tendsto_integral (l : J.Law h h') (m : ∀ n, AEStronglyMeasurable (h n) μ) : Tendsto (fun n => ∫ v, h n v ∂μ) 𝒰 (𝓝 (∫ v, h' v ∂μ')) := by
  have := J.finite.1
  obtain ⟨K, k, a, -⟩ := l.exists_compact
  obtain ⟨C, b⟩ := k.isBounded.exists_norm_le
  refine Metric.tendsto_nhds.2 fun ε e => ?_
  filter_upwards [a, l.eventually_integral (half_pos e)] with n a k
  obtain ⟨x, y⟩ := k _ (.of_bound (m n) C (a.mono fun _ => b _))
  exact abs_sub_lt_iff.2 ⟨by linarith [x le_rfl], by linarith [y le_rfl]⟩

variable [HasOuterApproxClosed E] {S : Set E} {c : ℝ}

private theorem tendsto_apprSeq (l : J.Law g g') (s : IsClosed S) :
    NullMeasurableSet {v | g' v ∈ S} μ' ∧ Tendsto (fun k => ∫ v, (s.apprSeq k (g' v) : ℝ) ∂μ') atTop (𝓝 (μ'.real {v | g' v ∈ S})) := by
  have := J.finite.2
  have i k := (l.comp (Φ := fun x => (s.apprSeq k x : ℝ)) (by fun_prop)).integrable
  have t v : Tendsto (fun k => (s.apprSeq k (g' v) : ℝ)) atTop (𝓝 ({v | g' v ∈ S}.indicator 1 v)) := by
    convert NNReal.tendsto_coe.2 (tendsto_pi_nhds.1 (HasOuterApproxClosed.tendsto_apprSeq s) (g' v))
    by_cases m : g' v ∈ S <;> simp [m]
  have n := (aemeasurable_indicator_const_iff (1 : ℝ)).1 (aemeasurable_of_tendsto_metrizable_ae' (fun k => (i k).aemeasurable) (.of_forall t))
  refine ⟨n, ?_⟩
  simpa [integral_indicator₀ n] using tendsto_integral_of_dominated_convergence _ (fun k => (i k).1) (integrable_const 1)
    (fun k => .of_forall fun v => by simpa using HasOuterApproxClosed.apprSeq_apply_le_one ..) (.of_forall t)

theorem eventually_lt (l : J.Law g g') (o : IsOpen S) (lt : c < μ'.real {v | g' v ∈ S}) : ∀ᶠ n in 𝒰, c < μ.real {v | g n v ∈ S} := by
  obtain ⟨_, _⟩ := J.finite
  obtain ⟨m, t⟩ := l.tendsto_apprSeq o.isClosed_compl
  obtain ⟨k, lt⟩ := ((t.const_sub (μ'.real univ)).eventually_const_lt (u := c) (by rw [← measureReal_compl₀ m]; simpa [compl_def])).exists
  have l := l.comp (Φ := fun x => (o.isClosed_compl.apprSeq k x : ℝ)) (by fun_prop)
  filter_upwards [((J.law_const 1).sub l).eventually_integral (half_pos (sub_pos.2 lt))] with n H
  have m := measurableSet_toMeasurable μ {v | g n v ∈ S}
  have := (H _ ((integrable_const 1).indicator m)).2 fun v => by
    by_cases a : g n v ∈ S
    · simp [subset_toMeasurable μ {v | g n v ∈ S} a]
    · simpa [HasOuterApproxClosed.apprSeq_apply_eq_one o.isClosed_compl k a] using indicator_nonneg (by simp) v
  simp [integral_sub (integrable_const _) l.integrable, integral_indicator m, Measure.real] at this lt ⊢; linarith

theorem eventually_gt (l : J.Law g g') (s : IsClosed S) (m : ∀ n, NullMeasurableSet {v | g n v ∈ S} μ) (lt : μ'.real {v | g' v ∈ S} < c) :
    ∀ᶠ n in 𝒰, μ.real {v | g n v ∈ S} < c := by
  have := J.finite.1
  obtain ⟨k, lt⟩ := ((l.tendsto_apprSeq s).2.eventually_lt_const lt).exists
  filter_upwards [(l.comp (Φ := fun x => (s.apprSeq k x : ℝ)) (by fun_prop)).eventually_integral (half_pos (sub_pos.2 lt))] with n H
  have := (H _ ((integrable_const 1).indicator₀ (m n))).1 fun v => by
    by_cases a : g n v ∈ S <;> simp [a, HasOuterApproxClosed.apprSeq_apply_eq_one s]
  simp [integral_indicator₀ (m n)] at this; linarith

end Law
end

theorem Law.exists_near [PseudoMetricSpace E] (l : J.Law g g') {G : Set Ω'} {c ε : ℝ} (lt : c < μ'.real G) {B : ℕ → Set Ω}
    (b : ∀ᶠ n in 𝒰, μ.real (B n) ≤ c) (e : 0 < ε) : ∃ v ∈ G, ∀ᶠ n in 𝒰, ∃ w ∉ B n, dist (g n w) (g' v) < ε := by
  obtain ⟨_, _⟩ := J.finite
  obtain ⟨K, k, -, m⟩ := l.exists_compact
  obtain ⟨t, sub, f, cover⟩ := Metric.finite_approx_of_totallyBounded (k.totallyBounded.subset (inter_subset_right (s := g' '' G))) ε e
  have := l.eventually_lt (S := ⋃ x ∈ t, Metric.ball x ε) (isOpen_biUnion fun _ _ => Metric.isOpen_ball)
    (lt.trans_le (ENNReal.toReal_mono (by simp) (measure_mono_ae (m.mono fun v m a => cover ⟨mem_image_of_mem _ a, m⟩))))
  obtain ⟨x, m, h⟩ := (𝒰.eventually_exists_mem_iff f (P := fun x n => ∃ w ∉ B n, dist (g n w) x < ε)).1 <| (this.and b).mono fun n h => by
    obtain ⟨w, a, b⟩ := not_subset.1 fun s => (h.2.trans_lt h.1).not_ge (measureReal_mono s)
    obtain ⟨x, m, d⟩ := mem_iUnion₂.1 a.out
    exact ⟨x, m, w, b, d⟩
  obtain ⟨v, a, rfl⟩ := (sub m).1
  exact ⟨v, a, h⟩

end Joint
end GaussianFoundations.Motives

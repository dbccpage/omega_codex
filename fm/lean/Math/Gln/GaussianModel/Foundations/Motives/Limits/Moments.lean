import Gln.GaussianModel.Foundations.Motives.Limits.JointLaws

noncomputable section
namespace GaussianFoundations.Motives.Joint
open Filter Topology MeasureTheory Set

theorem abs_riemann_le {T : ℝ → ℝ} (h : Antitone T) {s δ : ℝ} (p : 0 ≤ s) (l : s ≤ δ) (K : ℕ) :
    |∑ k ∈ .range K, δ * T (s + k * δ) - ∫ a in 0..K * δ, T a| ≤ δ * (T 0 - T (K * δ)) := by
  induction K with
  | zero => simp
  | succ K i =>
  rw [Finset.sum_range_succ, ← intervalIntegral.integral_add_adjacent_intervals (b := K * δ) h.intervalIntegrable h.intervalIntegrable]
  simp only [Nat.cast_succ, add_one_mul]
  have d := p.trans l
  have a := intervalIntegral.integral_mono_on (μ := volume) (le_add_of_nonneg_right (a := K * δ) d) h.intervalIntegrable intervalIntegrable_const
    fun _ m => h m.1
  have b := intervalIntegral.integral_mono_on (μ := volume) (le_add_of_nonneg_right (a := K * δ) d) intervalIntegrable_const h.intervalIntegrable
    fun _ m => h m.2
  have := mul_le_mul_of_nonneg_left (h (show K * δ ≤ s + K * δ by linarith)) d
  have := mul_le_mul_of_nonneg_left (h (show s + K * δ ≤ K * δ + δ by linarith)) d
  simp at a b; rw [abs_le] at i ⊢; constructor <;> linarith

section
variable {α : Type*} (l : Filter α) (A : Subalgebra ℝ (α → ℝ → ℝ)) {h k : α → ℝ}

def Imitated (h : α → ℝ) : Prop := ∀ ε > 0, ∀ᶠ N in atTop, ∃ M ∈ A, ∀ᶠ x in l ×ˢ 𝓝[≥] N, |M x.1 x.2 - h x.1| ≤ ε

variable {l A} (bd : ∀ M ∈ A, ∃ C, ∀ x a, |M x a| ≤ C)

theorem Imitated.of_near (H : ∀ ε > 0, ∃ k, Imitated l A k ∧ ∀ᶠ x in l, |k x - h x| ≤ ε) : Imitated l A h := fun ε e => by
  obtain ⟨k, i, d⟩ := H _ (half_pos e)
  exact (i _ (half_pos e)).mono fun N ⟨M, m, a⟩ => ⟨M, m, (a.and (d.prod_inl _)).mono fun x => by grind⟩

include bd in
theorem Imitated.bounded (i : Imitated l A h) : ∃ C, ∀ᶠ x in l, |h x| ≤ C := by
  obtain ⟨N, M, m, a⟩ := (i 1 one_pos).exists
  obtain ⟨C, b⟩ := bd M m
  exact ⟨C + 1, a.curry.mono fun x a => let ⟨t, a⟩ := a.exists; by have := b x t; grind⟩

variable (l A) in
def imitated : Subalgebra ℝ (α → ℝ) where
  carrier := {h | Imitated l A h}
  algebraMap_mem' c ε e := .of_forall fun _ => ⟨_, A.algebraMap_mem c, .of_forall fun _ => by simpa using e.le⟩
  add_mem' {h k} i j ε e := ((i _ (half_pos e)).and (j _ (half_pos e))).mono fun N ⟨⟨M, m, a⟩, M', m', a'⟩ =>
    ⟨_, add_mem m m', (a.and a').mono fun x => by simp only [Pi.add_apply]; grind⟩
  mul_mem' {h k} i j ε e := by
    obtain ⟨C, b⟩ := Imitated.bounded bd i
    obtain ⟨D, b'⟩ := Imitated.bounded bd j
    obtain ⟨δ, p, lt⟩ := exists_pos_mul_lt e (C + D + 1)
    refine ((i δ p).and (j _ (lt_min p one_pos))).mono fun N ⟨⟨M, m, a⟩, M', m', a'⟩ => ⟨_, mul_mem m m', ?_⟩
    filter_upwards [a, a', b.prod_inl _, b'.prod_inl _] with ⟨x, t⟩ a a' b b'
    rw [le_min_iff] at a'
    calc _ = |(M x t - h x) * M' x t + (M' x t - k x) * h x| := by simp only [Pi.mul_apply]; ring_nf
      _ ≤ δ * (D + 1) + δ * C := (abs_add_le ..).trans (by simp only [abs_mul]; gcongr <;> grind)
      _ ≤ ε := by linarith

theorem imitated_integral {M : α → ℝ → ℝ} (anti : ∀ x, Antitone (M x)) {C : ℝ} (b : ∀ x a, |M x a| ≤ C)
    (shift : ∀ c ≥ 0, ∃ M' ∈ A, ∀ᶠ x in l, ∀ a ≥ 0, M' x (a + c) = M x a) {Δ : ℝ} (p : 0 < Δ) : Imitated l A fun x => ∫ a in 0..Δ, M x a := by
  intro ε e
  obtain ⟨K, pos, small⟩ := ((eventually_gt_atTop 0).and
    (((tendsto_const_div_atTop_nhds_zero_nat Δ).mul_const (2 * C)).eventually_le_const (u := ε) (by simpa))).exists
  obtain ⟨δ, d, rfl⟩ : ∃ δ > 0, K * δ = Δ := ⟨Δ / K, by positivity, by field_simp⟩
  rw [mul_div_cancel_left₀ _ (by positivity)] at small
  choose! S m eq using shift
  refine (eventually_ge_atTop (K * δ)).mono fun N le => ?_
  have c k (m : k ∈ Finset.range K) : 0 ≤ N - k * δ := sub_nonneg.2 (le_trans (by gcongr; grind) le)
  refine ⟨∑ k ∈ .range K, δ • S (N - k * δ), sum_mem fun k h => A.smul_mem (m _ (c k h)) _, ?_⟩
  filter_upwards [((eventually_all_finset _).2 fun k h => eq _ (c k h)).prod_mk (Icc_mem_nhdsGE (lt_add_of_pos_right N d))] with ⟨x, a⟩ ⟨eq, a₁, a₂⟩
  refine le_of_eq_of_le ?_ ((abs_riemann_le (anti x) (sub_nonneg.2 a₁) (sub_le_iff_le_add'.2 a₂) K).trans (le_trans ?_ small))
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]; congr! 4 with k h
    rw [← eq k h _ (add_nonneg (sub_nonneg.2 a₁) (by positivity))]; ring_nf
  · gcongr; linarith [abs_le.1 (b x 0), abs_le.1 (b x (K * δ))]

end

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] (𝒰 : Ultrafilter ℕ) (μ : Measure Ω) (μ' : Measure Ω')

def balanced : Submodule ℝ (ℕ × (Ω ⊕ Ω') → ℝ) where
  carrier := {k | (∀ n, Integrable (fun v => k (n, .inl v)) μ ∧ Integrable (fun v => k (n, .inr v)) μ') ∧
    Tendsto (fun n => ∫ v, k (n, .inl v) ∂μ - ∫ v, k (n, .inr v) ∂μ') 𝒰 (𝓝 0)}
  zero_mem' := by simp
  add_mem' := fun ⟨i, s⟩ ⟨j, t⟩ => ⟨fun n => ⟨(i n).1.add (j n).1, (i n).2.add (j n).2⟩, by
    convert s.add t using 2 with n <;> simp [integral_add, i, j, add_sub_add_comm]⟩
  smul_mem' := fun c _ ⟨i, s⟩ => ⟨fun n => ⟨(i n).1.smul c, (i n).2.smul c⟩, by simpa [integral_const_mul, mul_sub] using s.const_mul c⟩

variable {𝒰 μ μ'}

theorem exists_of_tails [IsFiniteMeasure μ] [IsFiniteMeasure μ'] (S : Submonoid (ℕ × (Ω ⊕ Ω') → ℝ → ℝ)) (anti : ∀ M ∈ S, ∀ x, Antitone (M x))
    (bd : ∀ M ∈ S, ∃ C, ∀ x a, |M x a| ≤ C) (shift : ∀ M ∈ S, ∀ c ≥ 0, ∃ M' ∈ S, ∀ᶠ x in most 𝒰 μ μ', ∀ a ≥ 0, M' x (a + c) = M x a)
    (mean : ∀ M ∈ S, ∀ Δ ≥ 0, (fun x => ∫ a in 0..Δ, M x a) ∈ balanced 𝒰 μ μ') :
    ∃ J : Joint 𝒰 μ μ', ∀ M ∈ S, ∀ Δ > 0, (fun x => ∫ a in 0..Δ, M x a) ∈ J.alg := by
  let A := Algebra.adjoin ℝ (S : Set (ℕ × (Ω ⊕ Ω') → ℝ → ℝ))
  have H M (m : M ∈ A) : (∃ C, ∀ x a, |M x a| ≤ C) ∧ (∀ x s t, IntervalIntegrable (M x) volume s t) ∧
      ∀ Δ ≥ 0, (fun x => ∫ a in 0..Δ, M x a) ∈ balanced 𝒰 μ μ' := by
    rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, S.closure_eq] at m
    induction m using Submodule.span_induction with
    | mem M m => exact ⟨bd M m, fun x _ _ => (anti M m x).intervalIntegrable, mean M m⟩
    | zero => exact ⟨⟨0, by simp⟩, fun _ _ _ => .zero, fun _ _ => by simp [balanced]⟩
    | add M M' _ _ h h' =>
      obtain ⟨⟨C, b⟩, i, m⟩ := h; obtain ⟨⟨D, b'⟩, i', m'⟩ := h'
      exact ⟨⟨C + D, fun x a => (abs_add_le ..).trans (add_le_add (b x a) (b' x a))⟩, fun x s t => (i x s t).add (i' x s t),
        fun Δ p => by simpa [i, i'] using! add_mem (m Δ p) (m' Δ p)⟩
    | smul c M _ h =>
      obtain ⟨⟨C, b⟩, i, m⟩ := h
      exact ⟨⟨|c| * C, fun x a => by simp; gcongr; exact b x a⟩, fun x s t => (i x s t).smul c,
        fun Δ p => by simpa using! Submodule.smul_mem _ c (m Δ p)⟩
  have bd M m := (H M m).1
  refine ⟨⟨⟨‹_›, ‹_›⟩, imitated (most 𝒰 μ μ') A bd, Imitated.bounded bd, Imitated.of_near, fun {h} i ε e => ?_⟩, fun M m Δ p => ?_⟩
  · obtain ⟨N, pos, M, m, near⟩ := ((eventually_ge_atTop 0).and (i ε e)).exists
    obtain ⟨P, ev, Q, q, near⟩ := eventually_prod_iff.1 near
    obtain ⟨K, lt, sub⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 q
    obtain ⟨-, i, b⟩ := H M m
    let k x := (K - N)⁻¹ * ((∫ a in 0..K, M x a) - ∫ a in 0..N, M x a)
    have b : k ∈ balanced 𝒰 μ μ' := Submodule.smul_mem _ _ (sub_mem (b K (by linarith)) (b N pos))
    refine ⟨_, _, b.1, b.2, eventually_most.1 (ev.mono (q := fun x => |k x - h x| ≤ ε) fun x p => ?_)⟩
    have := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun a => M x a - h x) fun a m => near p (sub (Ioc_subset_Icc_self (uIoc_of_le lt.le ▸ m)))
    have d := sub_pos.2 lt
    rw [intervalIntegral.integral_sub (i ..) intervalIntegrable_const, Real.norm_eq_abs, ← div_le_iff₀ (by positivity), ← abs_div] at this
    convert this using 2; simp [k, intervalIntegral.integral_interval_sub_left, i]; field_simp
  · obtain ⟨C, b⟩ := bd M (Algebra.subset_adjoin m)
    exact imitated_integral (anti M m) b (fun c p => (shift M m c p).imp fun _ h => ⟨Algebra.subset_adjoin h.1, h.2⟩) p

end GaussianFoundations.Motives.Joint

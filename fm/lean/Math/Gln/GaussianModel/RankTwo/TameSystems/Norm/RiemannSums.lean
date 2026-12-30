import Gln.GaussianModel.RankTwo.TameSystems.Defs
import Gln.GaussianModel.MaassForms.Variety.Degree.Family

namespace Maass.Norms
open Filter Topology Finset Varieties
noncomputable section

variable {f g : ℝ → ℝ} {y δ p q s c w m R : ℝ} {n : ℕ}

def riemannLowerSum (y δ : ℝ) (n : ℕ) (f : ℝ → ℝ) : ℝ := 2 * y * f y + 2 * δ * ∑ k ∈ range n, f (y + (k + 1) * δ)

def Above (f : ℝ → ℝ) (y q : ℝ) : Prop := ∀ δ > 0, ∀ n, riemannLowerSum y δ n f ≤ q

def Moments (f : ℝ → ℝ) (w m q : ℝ) : Prop := ∀ y A B D : ℝ, 0 ≤ y → 0 ≤ A → (∀ s, 0 ≤ A * s ^ 2 + B * s + D) →
  (∀ s, s ^ 2 - y ^ 2 ≤ A * s ^ 2 + B * s + D) → Above f y (A * q + B * m + D * w)

structure IsTail (f : ℝ → ℝ) : Prop where
  nonneg {u} : 0 ≤ u → 0 ≤ f u
  anti {u v} : 0 ≤ u → u ≤ v → f v ≤ f u

theorem IsTail.add (a : IsTail f) (b : IsTail g) : IsTail fun u => f u + g u :=
  ⟨fun p => add_nonneg (a.1 p) (b.1 p), fun p l => add_le_add (a.2 p l) (b.2 p l)⟩

theorem riemannSum_mono (y0 : 0 ≤ y) (d : 0 ≤ δ) (h : ∀ u, y ≤ u → f u ≤ g u) : riemannLowerSum y δ n f ≤ riemannLowerSum y δ n g := by
  unfold riemannLowerSum; gcongr <;> apply h
  exacts [le_rfl, le_add_of_nonneg_right (by positivity)]

theorem riemannSum_add : riemannLowerSum y δ n (fun u => f u + g u) = riemannLowerSum y δ n f + riemannLowerSum y δ n g := by simp only [riemannLowerSum, sum_add_distrib]; ring

theorem riemannSum_div : riemannLowerSum y δ n (fun u => f u / c) = riemannLowerSum y δ n f / c := by simp only [riemannLowerSum, ← sum_div]; ring

theorem tendsto_riemannSum {J : Type*} {l : Filter J} {F : J → ℝ → ℝ} (d : 0 ≤ δ) (h : ∀ u, y ≤ u → Tendsto (F · u) l (𝓝 (f u))) :
    Tendsto (fun j => riemannLowerSum y δ n (F j)) l (𝓝 (riemannLowerSum y δ n f)) :=
  ((h y le_rfl).const_mul _).add ((tendsto_finsetSum _ fun _ _ => h _ (le_add_of_nonneg_right (by positivity))).const_mul _)

theorem Above.mono (h : Above f y p) (l : p ≤ q) : Above f y q := fun δ d n => (h δ d n).trans l

theorem Above.of_le (h : Above g y q) (y0 : 0 ≤ y) (l : ∀ u, y ≤ u → f u ≤ g u) : Above f y q := fun δ d n => (riemannSum_mono y0 d.le l).trans (h δ d n)

theorem Above.add (a : Above f y p) (b : Above g y q) : Above (fun u => f u + g u) y (p + q) :=
  fun δ d n => riemannSum_add.trans_le (add_le_add (a δ d n) (b δ d n))

theorem Above.nonneg (h : Above f 0 q) : 0 ≤ q := by simpa [riemannLowerSum] using h 1 one_pos 0

theorem Above.scale (h : Above f (y * c) q) (c0 : 0 < c) : Above (fun u => f (u * c) / (2 * c)) y (q / (2 * c ^ 2)) := fun δ d n => by
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (h (δ * c) (by positivity) n) (by positivity))
  rw [riemannSum_div]
  simp only [riemannLowerSum, add_mul y, mul_assoc]
  generalize ∑ k ∈ range n, f _ = S
  field_simp

theorem Moments.mono (h : Moments f w m p) (l : p ≤ q) : Moments f w m q := fun y A B D y0 a x z => (h y A B D y0 a x z).mono (by gcongr)

theorem Moments.above (h : Moments f w m q) : Above f 0 q := by simpa using h 0 1 0 0 le_rfl zero_le_one (by simp [sq_nonneg]) (by simp)

theorem hinge_step (d : 0 ≤ δ) (x : ℝ) : max x 0 ^ 2 - max (x - δ) 0 ^ 2 ∈ Set.Icc (2 * δ * max (x - δ) 0) (2 * δ * max x 0) := by
  obtain a | a := le_total x 0
  · simp [a, a.trans d]
  obtain b | b := le_total x δ <;> constructor <;> simp [a, b] <;> nlinarith

theorem riemannSum_posPart_add_sq_le (d : 0 ≤ δ) : riemannLowerSum y δ n (fun u => max (s - u) 0) + max (s - (y + n * δ)) 0 ^ 2 ≤ 2 * y * max (s - y) 0 + max (s - y) 0 ^ 2 := by
  induction n with
  | zero => simp [riemannLowerSum]
  | succ n h =>
    have := (hinge_step d (s - (y + n * δ))).1
    rw [show s - (y + n * δ) - δ = s - (y + (n + 1) * δ) by ring] at this
    simp only [riemannLowerSum, sum_range_succ, Nat.cast_succ] at h ⊢
    linarith

theorem sq_le_add_riemannSum_posPart (d : 0 ≤ δ) (p : 0 ≤ s) (l : s ≤ n * δ) : s ^ 2 ≤ 2 * δ * s + riemannLowerSum 0 δ n fun u => max (s - u) 0 := by
  have (n : ℕ) : s ^ 2 - max (s - n * δ) 0 ^ 2 + 2 * δ * max (s - n * δ) 0 ≤ 2 * δ * s + riemannLowerSum 0 δ n fun u => max (s - u) 0 := by
    induction n with
    | zero => simp [riemannLowerSum, p]
    | succ n h =>
      have := (hinge_step d (s - n * δ)).2
      rw [show s - n * δ - δ = s - (n + 1) * δ by ring] at this
      simp only [riemannLowerSum, sum_range_succ, Nat.cast_succ, zero_add] at h ⊢
      linarith
  simpa [l] using this n

namespace IsTail
variable (h : IsTail f)
include h

theorem integrable (a : 0 ≤ p) (b : 0 ≤ q) : IntervalIntegrable f MeasureTheory.volume p q :=
  AntitoneOn.intervalIntegrable fun _ x _ _ l => h.anti ((le_min a b).trans x.1) l

theorem integral_mem (a : 0 ≤ p) (l : p ≤ q) : ∫ u in p..q, f u ∈ Set.Icc ((q - p) * f q) ((q - p) * f p) :=
  ⟨by simpa using intervalIntegral.integral_mono_on l intervalIntegrable_const (h.integrable a (a.trans l)) fun _ x => h.anti (a.trans x.1) x.2,
    by simpa using intervalIntegral.integral_mono_on l (h.integrable a (a.trans l)) intervalIntegrable_const fun _ x => h.anti a x.1⟩

theorem integral_sub_riemannSum_mem_Icc (y0 : 0 ≤ y) (d : 0 ≤ δ) (n : ℕ) :
    2 * y * f y + 2 * (∫ u in y..y + n * δ, f u) - riemannLowerSum y δ n f ∈ Set.Icc 0 (2 * δ * (f y - f (y + n * δ))) := by
  induction n with
  | zero => simp [riemannLowerSum]
  | succ n k =>
    have a : 0 ≤ y + n * δ := by positivity
    have b := h.integral_mem a (q := y + (n + 1) * δ) (by linarith)
    rw [Nat.cast_succ, ← intervalIntegral.integral_add_adjacent_intervals (h.integrable y0 a) (h.integrable a (by positivity))]
    simp only [riemannLowerSum, sum_range_succ] at k ⊢
    constructor <;> linarith [k.1, k.2, b.1, b.2]

theorem riemannSum_le_two_mul_integral (d : 0 ≤ δ) (l : n * δ ≤ R) : riemannLowerSum 0 δ n f ≤ 2 * ∫ u in (0)..R, f u := by
  have p : 0 ≤ n * δ := by positivity
  have a := (h.integral_sub_riemannSum_mem_Icc le_rfl d n).1
  rw [zero_add] at a
  rw [← intervalIntegral.integral_add_adjacent_intervals (h.integrable le_rfl p) (h.integrable p (p.trans l))]
  linarith [(h.integral_mem p l).1, mul_nonneg (sub_nonneg.2 l) (h.nonneg (p.trans l))]

theorem squaresLe_iff : SquaresLe f q ↔ Above f 0 q := by
  refine ⟨fun k δ d n => (h.riemannSum_le_two_mul_integral d.le le_rfl).trans (k _ (by positivity)), fun k R r => ?_⟩
  obtain rfl | r := r.eq_or_lt
  · simpa using k.nonneg
  refine ge_of_tendsto (by simpa using (tendsto_const_div_atTop_nhds_zero_nat (2 * R * f 0)).const_add q) ((eventually_gt_atTop 0).mono fun n p => ?_)
  have d : 0 < R / n := by positivity
  have a := (h.integral_sub_riemannSum_mem_Icc le_rfl d.le n).2
  rw [zero_add, mul_div_cancel₀ _ (by positivity)] at a
  linear_combination a + k _ d n + 2 * mul_nonneg d.le (h.nonneg r.le)

theorem split (k : IsTail g) (l : SquaresLe (fun u => f u + g u) q) : ∃ p, Above f 0 p ∧ Above g 0 (q - p) := by
  obtain ⟨p, a, b⟩ := exists_between_of_forall_le (s := {x | ∃ δ > 0, ∃ n, riemannLowerSum 0 δ n f = x}) (t := {x | ∃ δ > 0, ∃ n, q - riemannLowerSum 0 δ n g = x})
    ⟨_, 1, one_pos, 0, rfl⟩ ⟨_, 1, one_pos, 0, rfl⟩ (by
      rintro _ ⟨δ, d, n, rfl⟩ _ ⟨ε, e, m, rfl⟩
      have r : 0 ≤ max (n * δ) (m * ε) := by positivity
      have := l _ r
      rw [intervalIntegral.integral_add (h.integrable le_rfl r) (k.integrable le_rfl r)] at this
      linarith [h.riemannSum_le_two_mul_integral d.le (le_max_left (n * δ) (m * ε)), k.riemannSum_le_two_mul_integral e.le (le_max_right (n * δ) (m * ε))])
  exact ⟨p, fun δ d n => a ⟨δ, d, n, rfl⟩, fun δ d n => le_sub_comm.1 (b ⟨δ, d, n, rfl⟩)⟩

end IsTail
end
end Maass.Norms

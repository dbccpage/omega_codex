import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Volume.Powers.Concavity
import Gln.GaussianModel.SteinbergRankThree.Frames.Degrees.Radius.MeanComparison

noncomputable section

namespace SteinbergRankThree.Hodge
open Filter Topology Set Radius MeasureTheory

variable {h : ℝ → ℝ} {a b r δ : ℝ}

theorem le_of_steps (f g : ℝ → ℝ) (l : a ≤ b) (h : ∀ x y, a ≤ x → x ≤ y → y ≤ b → f y - f x ≤ (y - x) * (g x - g y)) : f b ≤ f a := by
  have sum {δ} (d : 0 ≤ δ) (n : ℕ) (o : a + n * δ ≤ b) : f (a + n * δ) - f a ≤ δ * (g a - g (a + n * δ)) := by
    induction n with
    | zero => simp
    | succ n i =>
      push_cast at o ⊢
      linarith [i (by linarith), h (a + n * δ) _ (le_add_of_nonneg_right (by positivity)) (by linarith) o]
  refine sub_nonpos.1 (ge_of_tendsto (tendsto_const_div_atTop_nhds_zero_nat ((b - a) * (g a - g b))) ((eventually_gt_atTop 0).mono fun n p => ?_))
  have e : a + n * ((b - a) / n) = b := by field
  simpa only [e, div_mul_eq_mul_div] using sum (div_nonneg (sub_nonneg.2 l) n.cast_nonneg) n e.le

def meanRadius (h : ℝ → ℝ) (r : ℝ) : ℝ := h (r ^ 2) / (2 * r) + ∫ x in 0..r, h (x ^ 2) / (2 * x ^ 2)

@[simp] theorem meanRadius_zero : meanRadius h 0 = 0 := by simp [meanRadius]

namespace IsHull
variable (i : IsHull h)
include i

theorem mean : Mean (fun x => h (x ^ 2)) (meanRadius h) := by
  have := (i.continuousOn.comp_continuous (continuous_pow 2) sq_nonneg).measurable
  refine ⟨fun a r => (intervalIntegrable_const (c := (1 : ℝ))).mono_fun' (this.div (by fun_prop)).aestronglyMeasurable (.of_forall fun x => ?_), fun _ => rfl⟩
  have := i.nonneg (sq_nonneg x)
  exact (Real.norm_of_nonneg (by positivity)).trans_le (div_le_one_of_le₀ (by linarith [i.le (sq_nonneg x)]) (by positivity))

theorem exists_slope (z : 0 ≤ a) : ∃ σ ∈ Icc (0 : ℝ) 1, ∀ b ≥ 0, h b - h a ≤ σ * (b - a) := by
  have one (b : Ioi a) : (h b - h a) / (b - a) ≤ 1 := div_le_one_of_le₀ (by linarith [i.le_add z b.2.le]) (sub_nonneg.2 b.2.le)
  have le := le_ciSup ⟨1, forall_mem_range.2 one⟩
  refine ⟨_, ⟨le_trans (by simpa using i.mono z (by simp)) (le ⟨a + 1, by simp⟩), ciSup_le one⟩, fun b n => ?_⟩
  obtain l | rfl | l := lt_trichotomy a b
  · exact (div_le_iff₀ (sub_pos.2 l)).1 (le ⟨b, l⟩)
  · simp
  · linarith [(le_div_iff₀ (sub_pos.2 l)).1 (ciSup_le fun c : Ioi a => i.concaveOn.slope_anti_adjacent n (z.trans c.2.le) l c.2)]

theorem exists_tail : ∃ σ : ℝ → ℝ, (∀ x, σ x ∈ Icc 0 1) ∧ ∀ {x y}, 0 ≤ x → x ≤ y → σ y ≤ σ x ∧
    h (y ^ 2) - h (x ^ 2) ∈ Icc (σ y * (y ^ 2 - x ^ 2)) (σ x * (y ^ 2 - x ^ 2)) ∧
      meanRadius h y - meanRadius h x ∈ Icc (σ y * (y - x)) (σ x * (y - x)) := by
  choose σ m t using fun x : ℝ => i.exists_slope (sq_nonneg x)
  replace t (x y : ℝ) := t x _ (sq_nonneg y)
  refine ⟨σ, m, fun {x y} z l => ?_⟩
  have anti {x y} (z : 0 ≤ x) (l : x ≤ y) : σ y ≤ σ x := by
    obtain rfl | l := l.eq_or_lt
    exacts [le_rfl, le_of_mul_le_mul_right (a := y ^ 2 - x ^ 2) (by linarith [t x y, t y x]) (by nlinarith)]
  refine ⟨anti z l, ⟨by linarith [t y x], t x y⟩, i.mean.le_sub (by simp [i.zero]) z l fun u ⟨a, b⟩ => ?_,
    i.mean.sub_le (by simp [i.zero]) z l fun u _ => t x u⟩
  linarith [t u x, mul_le_mul_of_nonneg_right (anti (z.trans a) b) (show 0 ≤ u ^ 2 - x ^ 2 by nlinarith)]

theorem radius_mono (z : 0 ≤ a) (l : a ≤ b) : meanRadius h a ≤ meanRadius h b :=
  let ⟨_, m, t⟩ := i.exists_tail; sub_nonneg.1 ((mul_nonneg (m b).1 (sub_nonneg.2 l)).trans (t z l).2.2.1)

theorem le_radius (z : 0 ≤ a) (full : a ^ 2 ≤ h (a ^ 2)) : a ≤ meanRadius h a :=
  Mean.sq.mono i.mean z fun x ⟨_, _⟩ => (i.of_le full (sq_nonneg x) (by gcongr)).ge

theorem sub_le_radius (z : 0 ≤ a) (l : a ≤ b) : h (b ^ 2) - 2 * b * meanRadius h b ≤ h (a ^ 2) - 2 * b * meanRadius h a := by
  obtain ⟨σ, m, t⟩ := i.exists_tail
  refine le_of_steps (fun x => h (x ^ 2) - 2 * b * meanRadius h x) (2 * b * σ ·) l fun x y u v w => ?_
  obtain ⟨-, ⟨-, p⟩, q, -⟩ := t (z.trans u) v
  have := z.trans l
  have := mul_nonneg (m x).1 (sub_nonneg.2 v)
  linear_combination p + 2 * b * q + σ x * (y - x) * (v + 2 * w)

theorem sum_le {α : Type} {s : Finset α} {c Λ : α → ℝ} (c0 : ∀ a ∈ s, 0 ≤ c a) (l : ∀ a ∈ s, 0 ≤ Λ a) (root : ∀ u ≥ 0, ∑ a ∈ s, c a * min u (Λ a) ≤ √u)
    (le : ∀ r ≥ 0, meanRadius h r ≤ b) : ∑ a ∈ s, c a * h (Λ a) ≤ b := by
  obtain ⟨σ, m, t⟩ := i.exists_tail
  simpa using Power.sum_le_of_layers (σ := fun t => σ √t) (r := fun t => σ √t * √t + b - meanRadius h √t) c0 l root i.zero
    (fun t _ => ⟨(m _).1, by linarith [le _ t.sqrt_nonneg]⟩) fun x z y l => by
      obtain ⟨o, ⟨-, p⟩, q, -⟩ := t x.sqrt_nonneg (Real.sqrt_le_sqrt l)
      rw [Real.sq_sqrt z, Real.sq_sqrt (z.le.trans l)] at p
      exact ⟨o, by linarith, by linarith⟩

theorem radius_near (d : 0 < δ) (n : ℕ) :
    |meanRadius h (n * δ) - ∑ j ∈ .range n, (h (((j + 1) * δ) ^ 2) - h ((j * δ) ^ 2)) / ((2 * j + 1) * δ)| ≤ δ := by
  obtain ⟨σ, m, t⟩ := i.exists_tail
  refine le_trans (b := δ * (1 - σ (n * δ))) ?_ (by linear_combination δ * (m (n * δ)).1)
  induction n with
  | zero => simp [d, (m 0).2]
  | succ n i =>
    obtain ⟨-, ⟨p, q⟩, u, v⟩ := t (x := n * δ) (y := (n + 1) * δ) (by positivity) (by linarith)
    rw [show ((n + 1) * δ) ^ 2 - (n * δ) ^ 2 = δ * ((2 * n + 1) * δ) by ring, ← mul_assoc] at p q
    rw [← le_div_iff₀ (by positivity)] at p
    rw [← div_le_iff₀ (by positivity)] at q
    rw [Finset.sum_range_succ, Nat.cast_succ, abs_le]
    constructor <;> linarith [abs_le.1 i]

end IsHull

theorem tendsto_meanRadius {ι : Type*} {f : Filter ι} [f.NeBot] {g : ι → ℝ → ℝ} (i : ∀ᶠ n in f, IsHull (g n))
    (t : ∀ {Λ}, 0 ≤ Λ → Tendsto (g · Λ) f (𝓝 (h Λ))) (p : 0 < r) : Tendsto (fun n => meanRadius (g n) r) f (𝓝 (meanRadius h r)) := by
  refine Metric.tendsto_nhds.2 fun ε e => ?_
  have e3 : 0 < ε / 3 := by positivity
  obtain ⟨m, z, lt⟩ := ((eventually_gt_atTop 0).and ((tendsto_const_div_atTop_nhds_zero_nat r).eventually_lt_const e3)).exists
  obtain ⟨δ, d, lt, rfl⟩ : ∃ δ > 0, δ < ε / 3 ∧ r = m * δ := ⟨_, by positivity, lt, by field⟩
  filter_upwards [i, Metric.tendsto_nhds.1 (tendsto_finsetSum (.range m) fun (j : ℕ) _ =>
    ((t (sq_nonneg ((j + 1) * δ))).sub (t (sq_nonneg (j * δ)))).div_const ((2 * j + 1) * δ)) _ e3] with n j near
  rw [Real.dist_eq, abs_lt] at near ⊢
  constructor <;> linarith [abs_le.1 (j.radius_near d m), abs_le.1 ((isHull_of_tendsto i t).radius_near d m)]

end SteinbergRankThree.Hodge

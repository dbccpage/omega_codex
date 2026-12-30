import Gln.Reciprocity.FontaineMazur.Boxes.Tight.Defs

noncomputable section

open Finset Real CatZeroCone EuclideanCone
open scoped NNReal RealInnerProductSpace BigOperators

namespace FontaineMazurTheory.Traces.Model

variable {M : Model} {Ω Ω' : Type} [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω'] {s s' : Finset ℕ}
  {B B' X X' ε ε' r e Λ : ℝ} {z z' : ∀ p, M.Place p → M.Point Ω} {m m' η η' : M.Point Ω}

namespace Opposes

variable (h : M.Opposes s B z m ε)
include h

theorem of_dist (le : ε + (M.integral s fun p v => dist (z' p v) (z p v)) + dist m' m ≤ ε') :
    M.Opposes s B z' m' ε' := fun y c hy => by
  have near : M.gain s B z' y - M.gain s B z y ≤ ‖y‖ * M.integral s fun p v => dist (z' p v) (z p v) := by
    rw [gain, gain, ← integral_sub, ← integral_const_mul]
    exact M.integral_mono fun p _ v => (le_abs_self _).trans (Points.Pairing.abs_pair_sub_le_right ..)
  linarith [h hy, inner_sub_inner_le y m' m, mul_le_mul_of_nonneg_left le (EuclideanCone.norm_nonneg y)]

theorem mono (le : ε ≤ ε') : M.Opposes s B z m ε' := h.of_dist (by simpa)

theorem relabel (σ : Ω ≃ Ω') :
    M.Opposes s B (fun p v => M.relabel σ (z p v)) (M.relabel σ m) ε := fun y c hy => by
  obtain ⟨y, rfl⟩ := M.relabel_surjective σ y
  simpa [gain] using h (M.height_relabel hy σ.symm)

theorem norm_sq_add_inner_le (hη : M.IsBarycentre s B z η) : ‖η‖ ^ 2 + ⟪η, m⟫ ≤ ε * ‖η‖ := by
  have := h hη.height
  rw [mul_div_cancel_left₀ _ hη.pos.ne'] at this
  linarith

theorem norm_le (nonneg : 0 ≤ ε) (hη : M.IsBarycentre s B z η) : ‖η‖ ≤ ‖m‖ + ε := by
  have := M.innerPairing.neg_le_pair η m
  rw [Points.innerPairing_pair] at this
  by_contra! lt
  nlinarith [h.norm_sq_add_inner_le hη, EuclideanCone.norm_nonneg m]

theorem norm_sq_add_le (nonneg : 0 ≤ ε) (hη : M.IsBarycentre s B z η) :
    ‖η‖ ^ 2 + ‖η ∔ m‖ ^ 2 ≤ ‖m‖ ^ 2 + 2 * ε * (‖m‖ + ε) := by
  rw [norm_coneAdd_sq]
  linarith [h.norm_sq_add_inner_le hη, mul_le_mul_of_nonneg_left (h.norm_le nonneg hη) nonneg]

omit h in
theorem smul {a : ℝ≥0} (pos : 0 < a) (h : M.Opposes s (a * B) z m ε) :
    M.Opposes s B (fun p v => a • z p v) (a • m) (a * ε) := fun y c hy => by
  have eq : M.gain s B (fun p v => a • z p v) y = a * M.gain s (a * B) z y := by
    simp only [gain, pair_smul, integral_const_mul, mul_div_assoc]
  have cancel : a * (c / (a * B)) = c / B := by
    rw [← mul_div_assoc, mul_div_mul_left _ _ (mod_cast pos.ne')]
  rw [eq, EuclideanCone.inner_smul_right]
  linarith [mul_le_mul_of_nonneg_left (h hy) a.coe_nonneg]

end Opposes

theorem IsBarycentre.integral_le_inner_of_subset (h : M.IsBarycentre s B z η) (h' : M.IsBarycentre s' B' z η')
    (sub : s' ⊆ s) (le : B' ≤ B) {U : ∀ p, M.Place p → ℝ}
    (bound : ∀ p ∈ s, ∀ v, (M.atDepth v (B / p)).pair η (z p v) ≤ U p v) :
    M.integral s' U ≤ ⟪η, η'⟫ + B / B' * (M.integral s U - ‖η‖ ^ 2) := by
  have deeper : M.gain s' B z η ≤ M.gain s' B' z η := M.integral_mono fun p hp v =>
    M.pair_anti v (div_pos h'.pos (mod_cast (h'.prime p hp).pos)) (by gcongr) _ _
  have short : M.integral s' U - M.gain s' B z η ≤ M.integral s U - M.gain s B z η := by
    simp only [gain, ← integral_sub]
    exact sum_le_sum_of_subset_of_nonneg sub fun p hp _ =>
      mul_nonneg (by positivity) (expect_nonneg fun v _ => sub_nonneg.2 (bound p hp v))
  have gain : M.gain s B z η ≤ M.integral s U := M.integral_mono bound
  have test := h'.gain_le h.height
  rw [mul_div_right_comm] at test
  linarith [le_mul_of_one_le_left (sub_nonneg.2 gain) ((one_le_div h'.pos).2 le)]

private theorem window_add {θ w : ℝ} (hX : 0 < X) (hθ : 0 ≤ θ) (hw : 0 ≤ w) (f) :
    M.integral (window (w + θ) X) f = M.integral (window θ X) f + M.integral (window w (exp θ * X)) f := by
  have h₁ := le_mul_of_one_le_left hX.le (one_le_exp hθ)
  have h₂ := le_mul_of_one_le_left (hX.le.trans h₁) (one_le_exp hw)
  simp only [integral, window, sum_filter, exp_add, mul_assoc]
  exact (sum_Ico_consecutive _ (Nat.ceil_mono h₁) (Nat.ceil_mono h₂)).symm

private theorem exists_centre (z : ∀ p, M.Place p → M.Point Ω) (w X : ℝ) (pos : 0 < B) :
    ∃ η, M.IsBarycentre (window w X) B z η := M.exists_isBarycentre (fun _ h => (mem_window.1 h).1) pos z

namespace IsBoxData

variable (h : M.IsBoxData z m ε r X) (hη : M.IsBarycentre (window 1 X) B z η)
include h

theorem opposes_one (pos : 0 < B) : M.Opposes (window 1 X) B z m ε := by
  simpa using h.opposes le_rfl pos

theorem mono {r' : ℝ} (hε : ε ≤ ε') (hr : r ≤ r') (le : ε' ≤ r') : M.IsBoxData z m ε' r' X := by
  obtain ⟨a, mean, bound⟩ := h.exists_bound
  have := h.nonneg
  have := h.le
  refine ⟨h.pos, by linarith, le, h.norm_le.trans hr, fun hw pos => (h.opposes hw pos).mono hε, a,
    fun w h₀ h₁ => (mean w h₀ h₁).trans (by nlinarith), fun {B η} hη p hp v => (bound hη p hp v).trans ?_⟩
  nlinarith [EuclideanCone.norm_nonneg (η ∔ m)]

include hη

theorem norm_sq_add_le : ‖η‖ ^ 2 + ‖η ∔ m‖ ^ 2 ≤ ‖m‖ ^ 2 + 4 * ε * r := by
  linarith [(h.opposes_one hη.pos).norm_sq_add_le h.nonneg hη,
    mul_le_mul_of_nonneg_left (add_le_add h.norm_le h.le) h.nonneg]

private theorem exists_excess (le : r * (ε + ‖η ∔ m‖) ≤ e) : ∃ U : ∀ p, M.Place p → ℝ,
    (∀ p ∈ window 1 X, ∀ v, (M.atDepth v (B / p)).pair η (z p v) ≤ U p v) ∧
    M.integral (window 1 X) U - ‖η‖ ^ 2 ≤ 6 * e ∧
    ∀ θ : ℝ, 0 ≤ θ → θ ≤ 2⁻¹ → ‖m‖ ^ 2 / 2 - 2 * e ≤ M.integral (window 2⁻¹ (exp θ * X)) U := by
  obtain ⟨a, mean, bound⟩ := h.exists_bound
  have d := EuclideanCone.norm_nonneg (η ∔ m)
  have h₁ := mul_nonneg (h.nonneg.trans h.le) d
  have h₂ := mul_nonneg (h.nonneg.trans h.le) h.nonneg
  have nonneg : 0 ≤ e := by linarith
  refine ⟨fun p v => a p v + e, fun p hp v => by linarith [bound hη p hp v], ?_, fun θ lo hi => ?_⟩
  · have sq := norm_coneAdd_sq η m
    have cs := inner_le_norm_mul_norm m (m ∔ η)
    rw [inner_self_coneAdd, coneAdd_comm, EuclideanCone.inner_comm] at cs
    rw [integral_add, integral_const]
    linarith [(abs_le.1 (mean 1 zero_le_one le_rfl)).2, mul_le_mul_of_nonneg_right h.norm_le d,
      mul_le_mul_of_nonneg_right (Window.weight_le_four le_rfl h.pos) nonneg, sq_nonneg ‖η ∔ m‖]
  · rw [integral_add, integral_const]
    linarith [window_add (w := 2⁻¹) h.pos lo (by norm_num) a, (abs_le.1 (mean θ lo (by linarith))).2,
      (abs_le.1 (mean (2⁻¹ + θ) (by linarith) (by linarith))).1,
      mul_nonneg (Window.weight_nonneg (window 2⁻¹ (exp θ * X))) nonneg]

theorem heightLE (le : r * (ε + ‖η ∔ m‖) ≤ e) : M.HeightLE η (B * (6 * e)) := by
  obtain ⟨U, bound, total, -⟩ := h.exists_excess hη le
  have gain : M.gain (window 1 X) B z η ≤ M.integral _ U := M.integral_mono bound
  exact M.height_mono hη.height (mul_le_mul_of_nonneg_left (by linarith) hη.pos.le)

omit hη in
theorem isTight {d : ℝ} (nonneg : 0 ≤ d)
    (large : ∀ b > 0, ‖m‖ ^ 2 + 4 * ε * r - d ^ 2 ≤ ‖M.barycentre z 1 b X‖ ^ 2) (le : r * (ε + d) ≤ e) :
    M.IsTight z m e X := by
  refine ⟨ε, r, h, fun {B η} hη => le_trans (mul_le_mul_of_nonneg_left ?_ (h.nonneg.trans h.le)) le⟩
  have pos := div_pos hη.pos h.pos
  have other := M.isBarycentre z 1 pos h.pos
  rw [div_mul_cancel₀ _ h.pos.ne'] at other
  have := large _ pos
  rw [other.unique hη] at this
  gcongr
  exact le_of_sq_le_sq (by linarith [h.norm_sq_add_le hη]) nonneg

end IsBoxData

theorem exists_isTight_of_isBoxData (C : ℕ) (A : ℝ) : ∃ C' : ℕ, C ≤ C' ∧ ∀ {M : Model} {Ω : Type} [Finite Ω]
    [Nonempty Ω] {z : ∀ p, M.Place p → M.Point Ω} {m} {t X : ℝ}, 1 ≤ t → M.IsBoxData z m C (C * √t) X →
    (∀ b > 0, ‖m‖ ^ 2 - A * t ^ (3 / 4 : ℝ) ≤ ‖M.barycentre z 1 b X‖ ^ 2) →
    M.IsTight z m (C' * t ^ (7 / 8 : ℝ)) X := by
  obtain ⟨k, hk⟩ := exists_nat_ge √(A + 4 * C ^ 2)
  rw [sqrt_le_left k.cast_nonneg] at hk
  refine ⟨C * (C + k), (Nat.le_mul_self C).trans (by gcongr; omega), fun {M Ω _ _ z m t X} ht h large =>
    h.isTight (d := k * t ^ (3 / 8 : ℝ)) (by positivity) (fun b hb => le_trans ?_ (large b hb)) ?_⟩
  · have h₁ : √t ≤ t ^ (3 / 4 : ℝ) := sqrt_eq_rpow t ▸ rpow_le_rpow_of_exponent_le ht (by norm_num)
    have h₂ : (t ^ (3 / 8 : ℝ)) ^ 2 = t ^ (3 / 4 : ℝ) := by rw [sq, ← rpow_add (by linarith)]; norm_num
    rw [mul_pow, h₂]
    linarith [mul_le_mul_of_nonneg_left h₁ (sq_nonneg (C : ℝ)),
      mul_le_mul_of_nonneg_right hk ((sqrt_nonneg t).trans h₁)]
  · have h₁ : 1 ≤ t ^ (3 / 8 : ℝ) := one_le_rpow ht (by norm_num)
    have h₂ : t ^ (7 / 8 : ℝ) = √t * t ^ (3 / 8 : ℝ) := by
      rw [sqrt_eq_rpow, ← rpow_add (by linarith)]; norm_num
    push_cast [h₂]
    linarith [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (C : ℝ) ^ 2 * √t by positivity)]

namespace IsTight

variable (h : M.IsTight z m e X)
include h

theorem pos : 0 < X := let ⟨_, _, h, _⟩ := h; h.pos

theorem mono {e' : ℝ} (le : e ≤ e') : M.IsTight z m e' X :=
  let ⟨ε, r, h, h'⟩ := h; ⟨ε, r, h, fun hη => (h' hη).trans le⟩

private theorem exists_le : ∃ ε r, M.IsBoxData z m ε r X ∧ ε * r ≤ e := by
  obtain ⟨ε, r, h, le⟩ := h
  obtain ⟨η, hη⟩ := exists_centre z 1 X one_pos
  exact ⟨ε, r, h, by linarith [le hη, mul_nonneg (h.nonneg.trans h.le) (EuclideanCone.norm_nonneg (η ∔ m))]⟩

theorem nonneg : 0 ≤ e :=
  let ⟨_, _, h, le⟩ := h.exists_le; (mul_nonneg h.nonneg (h.nonneg.trans h.le)).trans le

variable (hη : M.IsBarycentre (window 1 X) B z η)
include hη

theorem heightLE : M.HeightLE η (B * (6 * e)) := let ⟨_, _, h, le⟩ := h; h.heightLE hη (le hη)

theorem norm_sq_le : ‖η‖ ^ 2 ≤ ‖m‖ ^ 2 + 4 * e := by
  obtain ⟨ε, r, h, le⟩ := h.exists_le
  linarith [h.norm_sq_add_le hη, sq_nonneg ‖η ∔ m‖]

theorem norm_coneAdd_sq_le : ‖η ∔ m‖ ^ 2 ≤ 3 * e := by
  obtain ⟨ε, r, h, le⟩ := h
  have : ‖η ∔ m‖ ≤ 3 * r := by
    linarith [norm_coneAdd_le η m, (h.opposes_one hη.pos).norm_le h.nonneg hη, h.norm_le, h.le]
  linarith [mul_le_mul_of_nonneg_right this (EuclideanCone.norm_nonneg (η ∔ m)), le hη,
    mul_nonneg h.nonneg (h.nonneg.trans h.le)]

theorem dist_half_le (h' : M.IsTight z m e X') (lo : log X ≤ log X') (hi : log X' - log X ≤ 2⁻¹)
    (hη' : M.IsBarycentre (window 2⁻¹ X') B' z η') (le : B' ≤ B) (ge : B ≤ 3 * B') :
    dist η ((2 : ℝ≥0) • η') ≤ 10 * √e := by
  obtain ⟨ε, r, data, small⟩ := id h
  obtain ⟨U, bound, total, half⟩ := data.exists_excess hη (small hη)
  have eq : exp (log X' - log X) * X = X' := by
    rw [exp_sub, exp_log h.pos, exp_log h'.pos, div_mul_cancel₀ _ h.pos.ne']
  replace half := half _ (sub_nonneg.2 lo) hi
  rw [eq] at half
  have inner := hη.integral_le_inner_of_subset hη' (fun p hp => by
    obtain ⟨prime, h₁, h₂⟩ := mem_window.1 hp
    refine mem_window.2 ⟨prime, ((log_le_log_iff h.pos h'.pos).1 lo).trans h₁, h₂.trans_le ?_⟩
    rw [← eq, ← mul_assoc, ← exp_add]
    exact mul_le_mul_of_nonneg_right (exp_le_exp.2 (by linarith)) h.pos.le) le bound
  obtain ⟨ε', r', data', small'⟩ := h'.exists_le
  have norm := (data'.opposes (w := 2⁻¹) (by norm_num) hη'.pos).norm_le data'.nonneg hη'
  rw [EuclideanCone.norm_smul] at norm
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [dist_sq_eq, EuclideanCone.norm_smul, EuclideanCone.inner_smul_right, mul_pow 10, sq_sqrt h.nonneg]
  push_cast at norm ⊢
  linarith [pow_le_pow_left₀ (EuclideanCone.norm_nonneg _) norm 2, h.norm_sq_le hη, h.nonneg,
    mul_le_mul_of_nonneg_left (add_le_add data'.norm_le data'.le) data'.nonneg,
    mul_le_mul_of_nonneg_left total (div_pos hη.pos hη'.pos).le,
    mul_le_mul_of_nonneg_right ((div_le_iff₀ hη'.pos).2 ge) h.nonneg]

omit h hη in
theorem dist_step_le (h : M.IsTight z m e X) (h' : M.IsTight z m e X')
    (hη : M.IsBarycentre (window 1 X) B z η) (hη' : M.IsBarycentre (window 1 X') B' z η')
    (hX : |log X - log X'| ≤ 2⁻¹) (hB : |log B - log B'| ≤ 1) : dist η η' ≤ 20 * √e := by
  wlog le : log X ≤ log X' generalizing X X' B B' η η'
  · rw [abs_sub_comm] at hX hB
    exact dist_comm η η' ▸ this h' h hη' hη hX hB (le_of_not_ge le)
  obtain ⟨ξ, hξ⟩ := exists_centre z 2⁻¹ X' (lt_min hη.pos hη'.pos)
  have ratio {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (le : log a - log b ≤ 1) : a ≤ 3 * min a b := by
    rw [← log_div ha.ne' hb.ne', log_le_iff_le_exp (div_pos ha hb)] at le
    have := (div_le_iff₀ hb).1 (le.trans exp_one_lt_three.le)
    obtain ⟨eq, -⟩ | ⟨eq, -⟩ := min_cases a b <;> linarith
  rw [abs_sub_le_iff] at hX hB
  linarith [dist_triangle_right η η' ((2 : ℝ≥0) • ξ),
    h.dist_half_le hη h' le hX.2 hξ (min_le_left ..) (ratio hη.pos hη'.pos hB.1),
    h'.dist_half_le hη' h' le_rfl (by norm_num) hξ (min_le_right ..)
      (min_comm B B' ▸ ratio hη'.pos hη.pos hB.2)]

end IsTight

theorem dist_le_of_isTight_chain {n : ℕ} (pos : 0 < n) (Y : ℕ → ℝ) (h : ∀ i ≤ n, M.IsTight z m e (Y i))
    (near : ∀ i < n, |log (Y i) - log (Y (i + 1))| ≤ 2⁻¹) (hη : M.IsBarycentre (window 1 (Y 0)) B z η)
    (hη' : M.IsBarycentre (window 1 (Y n)) B' z η') (hB : |log B - log B'| ≤ n) :
    dist η η' ≤ n * (20 * √e) := by
  have pos' : (0 : ℝ) < n := mod_cast pos
  choose ξ hξ using fun i : ℕ => exists_centre z 1 (Y i) (exp_pos (log B - i * ((log B - log B') / n)))
  have first : η = ξ 0 := hη.unique (by simpa [exp_log hη.pos] using hξ 0)
  have last : η' = ξ n := hη'.unique (by simpa [mul_div_cancel₀ _ pos'.ne', exp_log hη'.pos] using hξ n)
  rw [first, last]
  refine (dist_le_range_sum_of_dist_le (d := fun _ => 20 * √e) n fun {i} hi =>
    (h i hi.le).dist_step_le (h _ hi) (hξ _) (hξ _) (near i hi) ?_).trans (by simp)
  simpa [add_mul, abs_div, div_le_one pos'] using hB

theorem dist_le_of_isTight (h : ∀ Y ∈ Set.uIcc X X', M.IsTight z m e Y)
    (hη : M.IsBarycentre (window 1 X) B z η) (hη' : M.IsBarycentre (window 1 X') B' z η') (one_le : 1 ≤ Λ)
    (hX : |log X - log X'| ≤ Λ) (hB : |log B - log B'| ≤ 2 * Λ) : dist η η' ≤ 60 * Λ * √e := by
  obtain ⟨x, rfl⟩ : ∃ x, exp x = X := ⟨_, exp_log (h _ Set.left_mem_uIcc).pos⟩
  obtain ⟨x', rfl⟩ : ∃ x, exp x = X' := ⟨_, exp_log (h _ Set.right_mem_uIcc).pos⟩
  obtain ⟨n, lo, hi⟩ : ∃ n : ℕ, 2 * Λ ≤ n ∧ n < 2 * Λ + 1 :=
    ⟨_, Nat.le_ceil _, Nat.ceil_lt_add_one (by linarith)⟩
  have pos : (0 : ℝ) < n := by linarith
  refine (dist_le_of_isTight_chain (n := n) (mod_cast pos) (fun i => exp (x + i / n * (x' - x)))
    (fun i le => h _ (exp_monotone.mapsTo_uIcc ?_)) (fun i _ => ?_) (by simpa using hη)
    (by simpa [pos.ne'] using hη') (hB.trans lo)).trans (by nlinarith [sqrt_nonneg e])
  · exact (convex_uIcc x x').add_smul_sub_mem Set.left_mem_uIcc Set.right_mem_uIcc
      ⟨by positivity, (div_le_one pos).2 (mod_cast le)⟩
  · simp only [log_exp] at hX ⊢
    rw [show x + i / n * (x' - x) - (x + (i + 1 : ℕ) / n * (x' - x)) = (x - x') / n by push_cast; ring,
      abs_div, Nat.abs_cast, div_le_iff₀ pos]
    linarith

theorem IsTight.dist_le (h : M.IsTight z m e X) (hη : M.IsBarycentre (window 1 X) B z η)
    (hη' : M.IsBarycentre (window 1 X) B' z η') (one_le : 1 ≤ Λ) (hB : |log B - log B'| ≤ 2 * Λ) :
    dist η η' ≤ 60 * Λ * √e :=
  dist_le_of_isTight (by simpa using h) hη hη' one_le (by simp; linarith) hB

end FontaineMazurTheory.Traces.Model

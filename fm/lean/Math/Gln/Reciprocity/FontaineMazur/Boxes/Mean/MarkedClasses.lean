import Gln.Reciprocity.FontaineMazur.Boxes.Mean.GrowingSequences
import Gln.Reciprocity.FontaineMazur.Boxes.Tight.DisplacedReadings

noncomputable section

open Finset Real Filter Topology NumberField CatZeroCone EuclideanCone FontaineMazurTheory.Traces
open scoped NNReal RealInnerProductSpace BigOperators

namespace FontaineMazurTheory.Boxes

variable {Γ : Type} [Group Γ] {B : Base} {W : FrobeniusSetting Γ} {L : AdicRep Γ B} {R : L.Reader}
  {ι : InfinitePlace B.E} {β K : ℝ} {a : Γ → ℕ → ℂ} {κ : ℝ → ℂ}

theorem Mean.Run.norm_sq_add_dist_sq_le (r : Mean.Run W L) (balanced : R.IsBalanced) {θ : ℝ} (pos : 0 < θ) :
    ∀ᶠ t : ℕ in atTop, ∀ h : ℝ → Γ → B.Digits t → B.Torus,
      (∀ g, R.weight g ≠ 0 → ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ z, B.len t (h u g z) ≤ 1) →
      ‖graph R t (r.S t) h (r.x t)‖ ^ 2 + dist (graph R t (r.S t) h (r.x t)) ((r.S t).sum ((r.S t).whole _) 0) ^ 2 ≤
        L.rank * (t * B.unit) + θ * t := by
  obtain ⟨C, hC⟩ := balanced.norm_sq_add_le_displaced W
  have quarter : 0 < θ / 4 := by positivity
  filter_upwards [r.pow_le C, r.weight R, eventually_ge_atTop 1,
    eventually_le_mul (B.unit + heft R * B.carry) quarter,
    (Null.const (C + heft R * √(L.rank * B.unit) * B.modulus 1)).eventually_mul_le quarter]
    with t far total ht e₁ e₂ h small
  have level := r.coarse t
  generalize r.S t = S, r.x t = x at *
  have hη := isBarycentre_graph R t S h x
  have upper := hC S level ht le_rfl far (γ := 1) (h := fun p v => h (log p - x) (S.frob v))
    (hη.congr fun p _ v => by rw [inv_one, one_mul]; rfl)
  set y : S.Point (L.Reg t × B.Digits t) := S.sum (S.whole _) 0
  have test := hη.test (u := y) (S.constant_sum (S.height_whole _) S.height_zero)
  have each : (S.integral (window 1 (exp x)) fun _ v =>
      R.weight (S.frob v) * (t * B.unit) - R.weight (S.frob v) * (B.carry + ‖y‖ * B.modulus 1)) ≤
      S.integral (window 1 (exp x)) fun p v => ⟪y, data R t S h x p v⟫ := by
    refine S.integral_mono fun p hp v => ?_
    rw [data, AdicRep.Reader.displaced, EuclideanCone.inner_smul_right, ← mul_sub]
    obtain zero | marked := eq_or_ne (R.weight (S.frob v)) 0
    · simp [zero]
    have fills := R.fills (le_refl t) (S.frob v)
    have near := S.dist_reading_le (ε := 1) fills.comp_fst
      (R.fills_displaced le_rfl (S.frob v) (h (log p - x) (S.frob v)))
      fun w => by simpa using small _ marked _ (log_sub_mem hp) w.2
    have := (inner_sub_inner_le y _ _).trans (mul_le_mul_of_nonneg_left near (EuclideanCone.norm_nonneg _))
    rw [S.reading_comp_fst fills, S.inner_sum, S.whole_inner, EuclideanCone.inner_zero_left] at this
    gcongr
    linarith [S.le_mass_reading fills]
  have rest := integral_window_le_heft_mul R S x (c := B.carry + ‖y‖ * B.modulus 1)
    (add_nonneg (zero_le_one.trans B.one_le_carry) (mul_nonneg (EuclideanCone.norm_nonneg _) (B.modulus_nonneg _)))
    fun _ _ => le_rfl
  rw [S.integral_sub, S.integral_mul_const] at each
  have norm : ‖y‖ = √(L.rank * B.unit) * √t := by rw [S.norm_sum_zero, norm_whole_reg]
  rw [norm] at each rest
  rw [balanced.total_eq] at total
  rw [dist_sq_eq, S.norm_sum_zero, S.norm_whole_sq, L.log_card_reg, EuclideanCone.inner_comm]
  linarith [mul_le_mul_of_nonneg_left (neg_le_of_abs_le total) B.unit_pos.le,
    le_of_add_le_of_nonneg_left upper (sq_nonneg _)]

open Mean in
theorem AdicRep.Reader.IsRealVector.exists_norm_lt_of_marked (ha : R.IsRealVector W ι β a)
    (balanced : R.IsBalanced)
    (integral : R.IsIntegral W) (stages : ∀ N, ∃ S : W.Stage, S.level ≤ L.kernel N ∧ S.HasVariation)
    (hκ : IsKernel K κ) (g₁ : Γ) {m : ℝ} (pos : 0 < m) : ∃ ε > 0, ∀ᶠ x in atTop,
      (∀ g, R.weight g ≠ 0 → ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖smoothMean κ (a g) (x + u)‖ ≤ ε) →
      ‖smoothMean κ (a g₁) x‖ < m := by
  classical
  by_contra! often
  let R₁ : L.Reader := { R with
    weight g := if g * g₁⁻¹ ∈ L.coarse then 1 else 0
    weight_mul k hk g := by simp only [mul_assoc, L.coarse.mul_mem_cancel_left hk] }
  obtain ⟨θ, hθ, deficit⟩ := exists_deficit (W := W) (ι := ι) (β := β) (a := a) (R := R₁) ⟨ha.1, ha.2, ha.3⟩ K
    (g := g₁) (by simp [R₁]) pos
  obtain ⟨ε, hε, small⟩ := exists_pos_mul_lt (half_pos hθ) ((heft R₁ * √B.unit) ^ 2)
  lift ε to ℝ≥0 using hε.le
  let R' : L.Reader := { R with
    weight g := R.weight g + ε * R₁.weight g
    weight_mul k hk g := by rw [R.weight_mul k hk, R₁.weight_mul k hk] }
  have total : R'.total = L.rank + ε * R₁.total := by
    have := Fintype.ofFinite (Γ ⧸ L.coarse)
    rw [← balanced.total_eq]
    simp only [AdicRep.Reader.total, finsum_eq_sum_of_fintype, R', NNReal.coe_add, NNReal.coe_mul,
      sum_add_distrib, ← mul_sum, add_div, mul_div_assoc]
  have radius := B.radius_pos
  obtain ⟨r, hr, ⟨C, walk⟩, -⟩ := exists_run (W := W) (ι := ι) (β := β) (a := a) (R := R') ⟨ha.1, ha.2, ha.3⟩
    integral stages 0 fun t : ℕ => often (exp (‖B.radix‖ * t) * B.radius * exp |β|)⁻¹ (by positivity)
  have third : 0 < ε * θ / 3 := by positivity
  obtain ⟨t, deficit, flat, error, size, ht⟩ := ((deficit r).and ((r.norm_sq_add_dist_sq_le balanced third).and
    ((eventually_rpow_le C (by norm_num : (3 / 4 : ℝ) < 1) third).and
    ((eventually_le_mul (max B.radius 1 * K) one_pos).and (eventually_le_mul 1 third))))).exists
  set c : ℝ → Γ → ℂ := fun u g => meanSlope β κ (a g) (r.x t) u
  have hc : IsSlope β a (r.x t) K c := ⟨κ, hκ, fun _ _ => rfl⟩
  have lower : _ ≤ ‖graph R' t (r.S t) (line ι t c) (r.x t)‖ ^ 2 := walk t (fun u g z => B.seed z ι * c u g)
    (fun z => (hc.const_mul (norm_seed_apply_le ι z)).mono (by linarith)) 1 one_pos _ le_rfl
  specialize deficit c hc (by simpa [c, meanSlope] using (hr t).2)
  specialize flat (line ι t c) fun g marked u hu z => by
    have : β * u ≤ |β| := by nlinarith [le_abs_self β, abs_nonneg β, hu.1, hu.2]
    simp only [line, c, meanSlope]
    grw [len_along_le, norm_mul, norm_seed_apply_le, _root_.norm_smul, (hr t).1 g marked u hu, norm_eq_abs,
      abs_exp, this]
    exact le_of_eq (by field_simp)
  generalize line ι t c = h at *
  clear_value c
  generalize r.S t = S, r.x t = x at deficit flat lower
  have sum (p v) : data R' t S h x p v = data R t S h x p v ∔ ε • data R₁ t S h x p v := by
    simp only [data, AdicRep.Reader.displaced, ← mul_smul]
    exact (smul_coneAdd_smul ..).symm
  have gain (y p v) : ⟪y, data R' t S h x p v⟫ - ⟪y, data R t S h x p v⟫ = ε * ⟪y, data R₁ t S h x p v⟫ := by
    simp only [data, AdicRep.Reader.displaced, EuclideanCone.inner_smul_right, R', R₁]
    push_cast; ring
  have upper := norm_sq_le_perturbed (isBarycentre_graph R t S h x) (isBarycentre_graph R' t S h x)
    (height_data R t S h x) (height_data R' t S h x) (S.constant_sum (S.height_whole _) S.height_zero)
    (ε := ε * (heft R₁ * √B.unit * √t)) (by
      simp only [sum, dist_self_coneAdd, EuclideanCone.norm_smul, S.integral_const_mul]
      grw [integral_norm_data_le])
  simp only [gain, S.integral_const_mul] at upper
  rw [mul_pow, mul_pow _ √t, sq_sqrt t.cast_nonneg] at upper
  have unit := B.unit_pos
  have convex : (L.rank + 2 * ε * R₁.total) * (t * B.unit) ≤ R'.total ^ 2 * (t * B.unit) / L.rank := by
    rw [le_div_iff₀ (by exact_mod_cast R.rank_pos), total]
    linarith [show 0 ≤ (ε * R₁.total) ^ 2 * (t * B.unit) by positivity]
  rw [rpow_one] at error
  linarith [mul_le_mul_of_nonneg_left deficit hε.le,
    mul_le_mul_of_nonneg_left small.le (by positivity : (0 : ℝ) ≤ ε * t)]

end FontaineMazurTheory.Boxes

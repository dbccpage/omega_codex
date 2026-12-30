import Gln.Reciprocity.FontaineMazur.Traces.Deficiency.Descent

noncomputable section

open Finset Real Filter Topology

namespace FontaineMazurTheory.Traces.Deficiency.Spectrum

variable (S : Spectrum)

theorem exists_approximation : ∃ c : ℝ, ∀ L : ℝ, 1 ≤ L → ∀ X : ℝ, 0 < X → ∃ (m : ℕ) (τ : ℝ → ℝ),
    m ≤ c * L ∧ (fun t : ℕ × ℕ => (τ ((t.1 : ℝ) ^ t.2) : ℂ)) ∈ S.W ^ m ∧
    ∀ x, X ≤ 3 * x → x ≤ X → |1 - τ x * x ^ S.θ| ≤ exp (-L) := by
  obtain ⟨a, ⟨apos, alt⟩, K, Kpos, near⟩ :=
    (one_add_rpow_hasFPowerSeriesOnBall_zero (a := -S.θ)).uniform_geometric_approx (r' := 3 / 4)
      (ENNReal.coe_lt_one_iff.2 (by norm_num))
  generalize binomialSeries ℝ (-S.θ) = series at near
  obtain ⟨k₁, h₁⟩ := exists_pow_lt_of_lt_one (inv_pos.2 Kpos) alt
  obtain ⟨k₂, h₂⟩ := exists_pow_lt_of_lt_one (exp_pos (-1)) alt
  refine ⟨k₁ + k₂ * 2, fun L hL X Xpos => ⟨k₁ + k₂ * ⌈L⌉₊,
    fun x => (X ^ S.θ)⁻¹ * series.partialSum (k₁ + k₂ * ⌈L⌉₊) (x / X - 1), ?_, ?_, fun x ge le => ?_⟩⟩
  · push_cast
    grw [Nat.ceil_le_two_mul (by linarith)]
    nlinarith [k₁.cast_nonneg (α := ℝ)]
  · convert Submodule.smul_mem _ (((X ^ S.θ)⁻¹ : ℝ) : ℂ) (Submodule.sum_mem _
      fun k (hk : k ∈ range (k₁ + k₂ * ⌈L⌉₊)) => Submodule.smul_mem _ ((series.coeff k : ℝ) : ℂ) <|
        mem_pow_of_le S.one_mem (Submodule.pow_mem_pow _
          (sub_mem (S.W.smul_mem (X : ℂ)⁻¹ S.pow_mem) S.one_mem) k) (mem_range.1 hk).le) using 1
    ext t
    simp [FormalMultilinearSeries.partialSum, div_eq_mul_inv, mul_comm]
  · have xpos : 0 < x := by linarith
    have upper : x / X ≤ 1 := (div_le_one Xpos).2 le
    have lower : 1 / 3 ≤ x / X := by rw [le_div_iff₀ Xpos]; linarith
    have := near (x / X - 1) (by
      rw [mem_ball_zero_iff, norm_eq_abs, abs_lt]; constructor <;> push_cast <;> linarith)
      (k₁ + k₂ * ⌈L⌉₊)
    rw [zero_add, add_sub_cancel, norm_eq_abs] at this
    calc _ = |((x / X) ^ (-S.θ) - series.partialSum (k₁ + k₂ * ⌈L⌉₊) (x / X - 1)) * (x / X) ^ S.θ| := by
          rw [rpow_neg (by positivity), div_rpow xpos.le Xpos.le]
          congr 1
          generalize series.partialSum _ = f
          field_simp
      _ ≤ K * a ^ (k₁ + k₂ * ⌈L⌉₊) * 1 := by
          rw [abs_mul]
          gcongr
          rw [abs_of_nonneg (by positivity)]
          exact rpow_le_one (by positivity) upper S.θ_nonneg
      _ ≤ _ := by
          grw [pow_add, pow_mul, h₁, h₂, mul_inv_cancel_left₀ Kpos.ne', ← exp_nat_mul]
          simpa using Nat.le_ceil L

theorem prod_mem {τ : ℕ × ℕ → ℂ} {m : ℕ} (h : τ ∈ S.W ^ m) :
    (fun t => ∏ i, (1 - τ t * S.β t.1 i ^ t.2)) ∈ S.W ^ (m * Fintype.card S.I + 1) := by
  rw [pow_succ, pow_mul]
  convert Submodule.sum_mem _ fun k (hk : k ∈ range (Fintype.card S.I + 1)) => Submodule.mul_mem_mul
    (mem_pow_of_le (by simpa using Submodule.pow_mem_pow _ S.one_mem m)
      (Submodule.pow_mem_pow _ (neg_mem h) k) (mem_range_succ_iff.1 hk))
    (S.elem_mem k (mem_range_succ_iff.1 hk)) using 1
  ext t
  simp only [sub_eq_add_neg, ← neg_mul]
  rw [prod_one_add_mul, Finset.sum_apply]; rfl

variable {S}

theorem norm_mul_le {τ x η u : ℝ} {z : ℂ} (hx : 0 ≤ x) (near : |1 - τ * x| ≤ η) (hu : 0 ≤ u)
    (le : ‖z‖ ≤ u * x) : ‖τ * z‖ ≤ u * (1 + η) := by
  grw [norm_mul, le, mul_left_comm, Complex.norm_real, norm_eq_abs, ← abs_of_nonneg hx, ← abs_mul]
  gcongr
  rw [abs_le] at near ⊢
  constructor <;> linarith

theorem norm_prod_le {p : ℕ} {τ η : ℝ} (good : S.Good p) (hη : η ≤ 1)
    (near : |1 - τ * (p : ℝ) ^ S.θ| ≤ η) (large : (1 - η) * (p : ℝ) ^ S.θ ≤ S.b p) :
    ‖∏ i, (1 - τ * S.β p i)‖ ≤ 2 * η * 3 ^ Fintype.card S.I := by
  obtain ⟨i, hi⟩ := S.exists_eq p
  have pos := rpow_pos_of_pos (S.pos good) S.θ
  have le := S.le_rpow good
  refine (norm_prod_le_mul_pow (H := 3) (by simp) (fun i => ?_) i).trans ?_
  · grw [norm_sub_le, norm_mul_le pos.le near zero_le_one (by simpa using (S.norm_le p i).trans le), hη]
    norm_num
  · gcongr
    rw [hi]
    norm_cast
    obtain ⟨h₁, h₂⟩ := abs_le.1 near
    have τpos : 0 ≤ τ := by nlinarith
    rw [norm_eq_abs, abs_le]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left large τpos, sq_nonneg η]

theorem le_norm_prod {q j : ℕ} {τ ε : ℝ} (hj : 1 ≤ j) (pos : 0 ≤ ε) (hε : ε ≤ 1)
    (near : |1 - τ * ((q : ℝ) ^ j) ^ S.θ| ≤ ε / 2) (low : S.b q ≤ (1 - ε) * (q : ℝ) ^ S.θ) :
    (ε / 2) ^ Fintype.card S.I ≤ ‖∏ i, (1 - τ * S.β q i ^ j)‖ := by
  rw [norm_prod, ← card_univ, ← prod_const]
  gcongr with i
  have : ‖S.β q i ^ j‖ ≤ (1 - ε) * ((q : ℝ) ^ j) ^ S.θ := by
    grw [norm_pow, (S.norm_le q i).trans low, mul_pow, rpow_pow_comm q.cast_nonneg]
    gcongr
    exact pow_le_of_le_one (by linarith) (by linarith) (by omega)
  grw [← norm_sub_norm_le, norm_mul_le (by positivity) near (by linarith) this, norm_one]
  nlinarith

theorem eventually_mul_pow_lt_exp (K : ℝ) (n : ℕ) : ∀ᶠ y : ℝ in atTop, K * y ^ n < exp y := by
  filter_upwards [(tendsto_exp_div_pow_atTop n).eventually_gt_atTop K, eventually_gt_atTop 0] with y h pos
  rwa [lt_div_iff₀ (by positivity)] at h

theorem Nearly.few_primes_deficiency_exp (h : S.Nearly) : S.FewPrimesBelow fun y p => (1 - exp (-y)) * p ^ S.θ := by
  obtain ⟨C, predict⟩ := S.predictable
  obtain ⟨C', few⟩ := h.few_primes_deficiency_inv
  obtain ⟨c, approximate⟩ := S.exists_approximation
  obtain ⟨D, hD⟩ : ∃ D, Fintype.card S.I = D := ⟨_, rfl⟩
  have Dpos : (1 : ℝ) ≤ D := mod_cast hD ▸ Fintype.card_pos
  refine ⟨2 * C, ?_⟩
  filter_upwards [(tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (D.cast_add_one_pos))).eventually few,
    eventually_ge_atTop 2, eventually_ge_atTop ((C' : ℝ) * (D + 1) + 2),
    eventually_ge_atTop (c * (D + 1) * D + 1), eventually_mul_pow_lt_exp 1 2,
    eventually_mul_pow_lt_exp 1 (2 * C), eventually_mul_pow_lt_exp (2 * 3 ^ D * 2 ^ D) (2 * C)]
    with y few two large large' square power power'
  simp only [Function.comp, id, one_mul, pow_mul, ← exp_neg] at few square power power' ⊢
  obtain ⟨exceptions, card, predict⟩ := predict (y ^ 2) (by nlinarith)
  refine le_trans (Nat.cast_le.2 (card_le_card fun q hq => by_contra fun outside => ?_)) card
  obtain ⟨small, good, low⟩ := mem_below.1 hq
  obtain ⟨j, hj, above, below⟩ := S.exists_pow good (L := C' * ((D + 1) * y) + y) (by positivity)
  replace below : (q : ℝ) ^ j ≤ exp (y ^ 2) := below.trans (by grw [small, ← exp_add]; gcongr; nlinarith)
  have Xpos := pow_pos (S.pos good) j
  obtain ⟨m, τ, degree, mem, near⟩ := approximate ((D + 1) * y) (by nlinarith) _ Xpos
  have upper := predict (A := 2 * exp (-((D + 1) * y)) * 3 ^ Fintype.card S.I)
    (S.below (exp ((D + 1) * y)) fun p => (1 - exp (-((D + 1) * y))) * p ^ S.θ) good outside hj below
    (S.prod_mem mem) (by push_cast; grw [hD, degree]; nlinarith) (by positivity)
    (by grw [few, power, ← above, exp_add, exp_nat_mul]) fun p good' hp ge le => by
      simp only [pow_one]
      exact norm_prod_le good' (exp_le_one_iff.2 (by nlinarith)) (near _ ge le)
        (le_of_notMem hp good' (by grw [le, below, square]; gcongr; nlinarith))
  have lower := le_norm_prod hj (exp_nonneg (-y)) (exp_le_one_iff.2 (by linarith))
    ((near _ (by linarith) le_rfl).trans (by grw [exp_one_gt_two, ← exp_sub]; gcongr; nlinarith)) low.le
  have both := lower.trans upper
  rw [hD, exp_neg, exp_neg, add_one_mul, exp_add, exp_nat_mul, div_pow, inv_pow] at both
  field_simp at both
  linarith

end FontaineMazurTheory.Traces.Deficiency.Spectrum

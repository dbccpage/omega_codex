import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.TateCurve.AdditionFormulas
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Complex.Basic
namespace SteinbergRankThree.Isogeny.Jacobi
open Filter Topology Metric
section
variable {K : Type*} [NormedField K] [IsUltrametricDist K] {x y : K} {r : ℝ}

theorem norm_add_le_both (a : ‖x‖ ≤ r) (b : ‖y‖ ≤ r) : ‖x + y‖ ≤ r := (IsUltrametricDist.norm_add_le_max ..).trans (max_le a b)

theorem norm_pow_sub (a : ‖x‖ ≤ r) (b : ‖y‖ ≤ r) (n : ℕ) : ‖x ^ (n + 1) - y ^ (n + 1)‖ ≤ r ^ n * ‖x - y‖ := by
  have := (norm_nonneg x).trans a
  induction n with
  | zero => simp
  | succ n i =>
    rw [show x ^ (n + 1 + 1) - y ^ (n + 1 + 1) = x ^ (n + 1) * (x - y) + y * (x ^ (n + 1) - y ^ (n + 1)) by ring]
    exact norm_add_le_both (by grw [norm_mul, norm_pow, a]) (by grw [norm_mul, b, i, pow_succ', mul_assoc])

theorem norm_constant_sub [CompleteSpace K] (e : Bool) (a : ‖x‖ < 1) (b : ‖y‖ < 1) : ‖constant e x - constant e y‖ ≤ ‖x - y‖ := by
  rw [← ((hasSum_constant e a).sub (hasSum_constant e b)).tsum_eq]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le fun k => ?_
  cases (k ^ 2 + e.toNat * k).toNat
  · simp
  · simpa using norm_pow_sub a.le b.le _

end

theorem solve_padic {p : ℕ} [Fact p.Prime] {c : ℚ_[p]} (h : ‖c‖ = (p : ℝ)⁻¹) : ∃ ρ : ℚ_[p], ‖ρ‖ = ‖c‖ ∧ root ρ = 2 * c := by
  have P := (Fact.out : p.Prime).one_lt
  have l : ‖c‖ < 1 := h ▸ inv_lt_one_of_one_lt₀ (mod_cast P)
  have o : 0 < ‖c‖ := by rw [h]; positivity
  have t : ‖c‖ ≤ ‖(2 : ℚ_[p])‖ := not_lt.1 fun l => by
    have := Int.le_of_dvd two_pos ((Padic.norm_int_le_pow_iff_dvd (p := p) 2 2).1 ((Padic.norm_le_pow_iff_norm_lt_pow_add_one ..).2 (by simpa [h] using l)))
    nlinarith
  have k (e) {x y : ℚ_[p]} (a : ‖x‖ ≤ ‖c‖) (b : ‖y‖ ≤ ‖c‖) : ‖constant e (x ^ 4) - constant e (y ^ 4)‖ ≤ ‖c‖ * ‖x - y‖ := by
    grw [norm_constant_sub e (norm_pow_lt (a.trans_lt l) 4) (norm_pow_lt (b.trans_lt l) 4), norm_pow_sub a b 3, pow_le_of_le_one o.le l.le three_ne_zero]
  let T (x : ℚ_[p]) := c * constant false (x ^ 4) + x * (2 - constant true (x ^ 4)) / 2
  have L {x y : ℚ_[p]} (a : ‖x‖ ≤ ‖c‖) (b : ‖y‖ ≤ ‖c‖) : ‖T x - T y‖ ≤ ‖c‖ * ‖x - y‖ := by
    have k' {x y : ℚ_[p]} (a : ‖x‖ ≤ ‖c‖) (b : ‖y‖ ≤ ‖c‖) : ‖(constant true (y ^ 4) - constant true (x ^ 4)) / 2‖ ≤ ‖x - y‖ := by
      grw [norm_div, div_le_iff₀' (o.trans_le t), norm_sub_rev, k _ a b, t]
    rw [show T x - T y = c * (constant false (x ^ 4) - constant false (y ^ 4)) + y * ((constant true (y ^ 4) - constant true (x ^ 4)) / 2) +
      (constant true (0 ^ 4) - constant true (x ^ 4)) / 2 * (x - y) by simp [T]; ring]
    refine norm_add_le_both (norm_add_le_both ?_ ?_) ?_ <;> rw [norm_mul]
    · grw [(k _ a b).trans (mul_le_of_le_one_left (norm_nonneg _) l.le)]
    · grw [k' a b, b]
    · grw [k' a (by simp), sub_zero, a]
  have z {x : ℚ_[p]} (a : ‖x‖ ≤ ‖c‖) : ‖T x‖ = ‖c‖ := Padic.norm_eq_of_norm_sub_lt_right <|
    lt_of_le_of_lt (by simpa [T] using L (y := 0) a (by simp)) (mul_lt_of_lt_one_right o (a.trans_lt l))
  obtain ⟨ρ, m, e, -⟩ := ContractingWith.exists_fixedPoint' (K := ‖c‖₊) (f := T) (s := {x | ‖x‖ ≤ ‖c‖}) (x := c)
    (isClosed_le continuous_norm continuous_const).isComplete (fun _ a => (z a).le)
    ⟨l, .of_dist_le_mul fun x y => by simp only [Subtype.dist_eq, dist_eq_norm]; exact L x.2 y.2⟩ (le_refl ‖c‖) (edist_ne_top _ _)
  have n : ‖ρ‖ = ‖c‖ := by rw [← z m, e.eq]
  have d := pow_ne_zero 4 (norm_pos_iff.1 (o.trans_eq n.symm))
  refine ⟨ρ, n, div_eq_of_eq_mul (constant_false d ▸ θ_one_ne (norm_pow_lt (n.trans_lt l) 4) d) ?_⟩
  linear_combination -2 * e.eq

theorem solve_real : ∀ᶠ c : ℝ in 𝓝 0, ∃ ρ ∈ Set.Icc (0 : ℝ) 2⁻¹, root ρ ^ 2 = c ^ 2 := by
  have p : 0 ^ 2 < root (2⁻¹ : ℝ) ^ 2 := by simpa [sq_pos_iff] using root_ne (ρ := (2⁻¹ : ℝ)) (by norm_num) (by simp)
  filter_upwards [((continuous_pow 2).tendsto 0).eventually_le_const p] with c l
  refine intermediate_value_Icc (f := fun ρ : ℝ => root ρ ^ 2) (by simp) (fun x m => ?_) ⟨by simp [root, sq_nonneg], l⟩
  have l : ‖x ^ 4‖ < 1 := norm_pow_lt (by rw [Real.norm_of_nonneg m.1]; linarith [m.2]) 4
  have k (e) := (continuousAt_constant e l).comp (f := (· ^ 4)) (continuousAt_pow x 4)
  refine (((continuousAt_id.mul (k true)).div (k false) ?_).pow 2).continuousWithinAt
  obtain e | e := eq_or_ne (x ^ 4) 0
  · simp [e]
  · exact (constant_false e).trans_ne (θ_one_ne l e)

theorem ofReal_root (ρ : ℝ) : (root ρ : ℝ) = root (ρ : ℂ) := by simp [root, constant, Complex.ofReal_tsum]

end SteinbergRankThree.Isogeny.Jacobi

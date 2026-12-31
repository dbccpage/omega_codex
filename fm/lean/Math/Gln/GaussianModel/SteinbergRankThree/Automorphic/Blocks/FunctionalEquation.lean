import Gln.GaussianModel.SteinbergRankThree.Automorphic.Blocks.BlockIntegrals
import Gln.GaussianModel.SteinbergRankThree.Automorphic.Blocks.SlowGrowth

noncomputable section

namespace SteinbergRankThree.Analysis.Blocks

open NumberField Finset MeasureTheory Filter Topology Real ComplexConjugate
open Complex (I)

def eighth (Q : ℝ) : ℝ := log Q ^ ((8 : ℕ)⁻¹ : ℝ)

theorem tendsto_eighth : Tendsto eighth atTop atTop := (tendsto_rpow_atTop (by simp)).comp tendsto_log_atTop

theorem eventually_eighth : ∀ᶠ Q in atTop, 1 < Q ∧ 1 < eighth Q ∧ 1 ≤ log Q ∧ log Q = eighth Q ^ 8 := by
  filter_upwards [eventually_gt_atTop 1, tendsto_eighth.eventually_gt_atTop 1, tendsto_log_atTop.eventually_ge_atTop 1] with Q a b c
  exact ⟨a, b, c, (rpow_inv_natCast_pow (by positivity) (by simp)).symm⟩

variable {F : Type} [Field F] [NumberField F] {S : Finset (Place F)} {w x B m η : ℝ} {f : ℝ → ℝ} {q : Place F → ℕ → ℂ} (A : Series S)

def line (ψ : Hecke F) (t : ℝ) : ℂ := A.L ψ (1 / 2 + t * I)

theorem continuous_line {ψ : Hecke F} (p : ψ.Primitive) : Continuous (line A ψ) := (A.holomorphic p).continuousOn.comp_continuous (by fun_prop) (by simp)

theorem freeze (b : 0 ≤ B) : ∃ C ≥ (0 : ℝ), ∀ Q ψ, InFamily S B Q ψ → ∀ t, |t| ≤ B → ∀ L ≥ (1 : ℝ), ∀ ξ,
    ‖(A.γ ψ (t + ξ / L) - A.γ ψ t : ℂ)‖ ≤ C / L * (1 + |ξ|) ^ 2 := by
  classical
  obtain ⟨C, h⟩ := A.lipschitz 1 one_pos
  let a := ∏ v : InfinitePlace F, (2 + B) ^ v.mult
  have p : 0 ≤ a := by positivity
  refine ⟨a + |C| * (1 + 2 * B), by positivity, fun Q ψ m t l L o ξ => (h ψ m.primitive ..).trans ?_⟩
  have s : log (archSize ψ 0) ≤ a := by
    simp only [archSize, m.even, Pi.zero_apply, Int.cast_zero, abs_zero, ite_self, add_zero, zero_sub, abs_neg, abs_div, Nat.abs_cast, a]
    grw [log_le_self (by positivity)]; gcongr with v
    exact (div_le_self (abs_nonneg _) InfinitePlace.one_le_mult).trans (m.frequency v)
  have e : |ξ / L| = |ξ| / L := by rw [abs_div, abs_of_pos (a := L) (by positivity)]
  have u : 1 + |t + ξ / L| + |t| ≤ (1 + 2 * B) * (1 + |ξ|) := by grw [abs_add_le, e, div_le_self (abs_nonneg _) o, l]; nlinarith [abs_nonneg ξ]
  rw [add_sub_cancel_left, e, one_mul]
  calc _ ≤ (a * (1 + |ξ|) + |C| * ((1 + 2 * B) * (1 + |ξ|))) * ((1 + |ξ|) / L) := by
        gcongr; exacts [by nlinarith [abs_nonneg ξ], le_abs_self C, by simp]
    _ = _ := by ring

theorem Slow.likely [HasSieve F] (h : Slow q m) (b : 0 ≤ B) : ∀ᶠ z in likely S B, ‖logSum (z.1 ^ 2) q z.2.1 z.2.2‖ ≤ log (eighth z.1) := by
  obtain ⟨C, c, s⟩ := share_logSum S b
  obtain ⟨D, d⟩ := h.total
  refine likely_of_le ((tendsto_log_atTop.comp tendsto_eighth).const_div_atTop (8 * C * D)) ?_
  filter_upwards [d, eventually_eighth] with Q d ⟨o, r, _, e⟩
  grw [s Q o.le q _ (log_pos r), d, e, log_pow, Function.comp]; exact le_of_eq (by push_cast; field_simp)

variable [HasSecond F]

theorem second_shift (b : 0 ≤ B) : ∃ C ≥ (0 : ℝ), ∃ N : ℕ, ∀ Q ≥ (1 : ℝ), ∀ u,
    ∑ ψ ∈ chars S B Q, ∫ t in Set.Icc (-B) B, ‖line A ψ (t + u)‖ ^ 2 ≤ C * (1 + |u|) ^ N * Q ^ 2 * mass (Q ^ 2) A.coeff := by
  obtain ⟨C, N, h⟩ := HasSecond.out A B
  obtain ⟨n, l⟩ := exists_nat_ge (2 * B)
  refine ⟨n * |C| * (1 + B + n) ^ N, by positivity, N, fun Q o u => ?_⟩
  have : 0 ≤ mass (Q ^ 2) A.coeff := by unfold mass; positivity
  calc _ ≤ ∑ ψ ∈ chars S B Q, ∑ j ∈ range n, ∫ t in -B + u + j..-B + u + j + 1, ‖line A ψ t‖ ^ 2 := sum_le_sum fun ψ m => by
        have c := ((continuous_line A (inFamily_of_mem m).primitive).norm.fun_pow 2).intervalIntegrable (μ := volume)
        have e := intervalIntegral.sum_integral_adjacent_intervals (a := fun j => -B + u + j) (n := n) fun _ _ => c _ _
        simp only [Nat.cast_succ, ← add_assoc] at e
        rw [e, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_comp_add_right (‖line A ψ ·‖ ^ 2)]
        exact intervalIntegral.integral_mono_interval (by simp) (by linarith) (by linarith) (.of_forall (by simp)) (c _ _)
    _ ≤ ∑ j ∈ range n, |C| * ((1 + B + n) * (1 + |u|)) ^ N * Q ^ 2 * mass (Q ^ 2) A.coeff := sum_comm.trans_le <| sum_le_sum fun j m => (h Q o _).trans <| by
        gcongr; exact le_abs_self C
        grw [abs_add_three, abs_neg, abs_of_nonneg b, Nat.abs_cast, mem_range.1 m]; nlinarith [abs_nonneg u]
    _ = _ := by simp [mul_pow]; ring

variable [HasRankin F]

theorem Window.likely_mean (W : Window w f) (b : 0 ≤ B) : ∀ᶠ z in likely S B,
    (Integrable fun ξ => |f ξ| * (1 + |ξ|) ^ 2 * ‖line A z.2.1 (z.2.2 + ξ / log z.1)‖ ^ 2) ∧
      ∫ ξ, |f ξ| * (1 + |ξ|) ^ 2 * ‖line A z.2.1 (z.2.2 + ξ / log z.1)‖ ^ 2 ≤ eighth z.1 ^ 12 := by
  obtain ⟨C, c, N, h⟩ := second_shift A b
  refine likely_of_le (tendsto_eighth.const_div_atTop (C * 2 ^ (1 + 3 / 8 : ℝ) * ∫ ξ, |f ξ| * (1 + |ξ|) ^ (2 + N))) ?_
  filter_upwards [eventually_eighth, (tendsto_pow_atTop two_ne_zero).eventually (HasRankin.mass_le A (3 / 8) (by simp))] with Q ⟨o, r, l, e⟩ k
  rw [log_pow, mul_rpow (by simp) (by positivity), e, ← rpow_natCast_mul (by positivity), show (8 : ℕ) * (1 + 3 / 8 : ℝ) = (11 : ℕ) by norm_num, rpow_natCast] at k
  have := W.continuous
  refine (share_integral (G := fun ψ t ξ => |f ξ| * (1 + |ξ|) ^ 2 * ‖line A ψ (t + ξ / log Q)‖ ^ 2) (K := eighth Q ^ 12) (by positivity) (by positivity)
    ((W.moment (2 + N)).const_mul (C * 2 ^ (1 + 3 / 8 : ℝ) * eighth Q ^ 11)) (fun ψ m => by have := continuous_line A (inFamily_of_mem m).primitive; fun_prop)
    (fun _ _ _ => by positivity) (fun ξ => ?_) fun _ _ _ => And.intro).trans_eq (by rw [integral_const_mul]; field_simp)
  have u : |ξ / log Q| ≤ |ξ| := abs_div ξ _ ▸ div_le_self (abs_nonneg _) (l.trans (le_abs_self _))
  simp only [integral_const_mul, ← mul_sum]
  grw [h Q o.le, k, u]; exact le_of_eq (by push_cast; ring)

def ratio (f : ℝ → ℝ) (Q : ℝ) (q : Place F → ℕ → ℂ) (ψ : Hecke F) (t x : ℝ) : ℂ := smear f x fun ξ => Complex.exp (process Q q ψ t ξ)

theorem Window.equation [HasSieve F] [HasFormula F] (W : Window w f) (b : 0 ≤ B) (s : Slow (sums A) m) (l : x + 4 * w ≤ 2) (p : 0 < η) :
    ∀ᶠ z in likely S B, A.κ z.2.1 / log z.1 - x + 4 * w ≤ 2 → ‖ratio f z.1 (sums A) z.2.1 z.2.2 x -
      A.phase (z.1 ^ 2) z.2.1 z.2.2 * conj (ratio f z.1 (sums A) z.2.1 z.2.2 (A.κ z.2.1 / log z.1 - x))‖ ≤ η := by
  obtain ⟨C, c, h⟩ := freeze A b
  filter_upwards [W.likely_mean A b, s.likely b, likely_of_eventually (eventually_eighth.and
    ((tendsto_eighth.const_div_atTop (C * ((∫ ξ, |f ξ| * (1 + |ξ|) ^ 2) + 1))).eventually_le_const p))]
  rintro ⟨Q, ψ, t⟩ ⟨i, k⟩ s ⟨⟨⟨o, r, L, e⟩, small⟩, m, u⟩ l'
  dsimp only at *
  generalize eighth Q = R at *
  let θ := A.ε ψ * Circle.exp (-(A.κ ψ * t))
  let P := logSum (Q ^ 2) (sums A) ψ t
  let G (ξ) := R ^ 6 * (|f ξ| * (1 + |ξ|) ^ 2) + |f ξ| * (1 + |ξ|) ^ 2 * ‖line A ψ (t + ξ / log Q)‖ ^ 2 / R ^ 6
  have g : Integrable G := ((W.moment 2).const_mul _).add (i.div_const _)
  have le (ξ) : |f ξ| * (1 + |ξ|) ^ 2 * ‖line A ψ (t + ξ / log Q)‖ ≤ G ξ := by
    have (a : ℝ) : a ≤ R ^ 6 + a ^ 2 / R ^ 6 := by field_simp; nlinarith [sq_nonneg (a - R ^ 6), sq_nonneg a, sq_nonneg (R ^ 6)]
    grw [this ‖_‖]; exact le_of_eq (by ring)
  have := W.continuous; have := continuous_line A m.primitive
  have j (x) : Integrable fun ξ => f ξ * (expMulI₂ (ξ * x) * line A ψ (t + ξ / log Q)) := g.mono' (by fun_prop) <| .of_forall fun ξ => by
    grw [← le, ← abs_nonneg ξ]; simp
  have key : ‖(smear f x fun ξ => line A ψ (t + ξ / log Q)) - θ * A.γ ψ t * conj (smear f (A.κ ψ / log Q - x) fun ξ => line A ψ (t + ξ / log Q))‖ ≤ C / log Q * ∫ ξ, G ξ := by
    rw [smear, smear, ← integral_conj, ← integral_const_mul, ← integral_const_mul,
      ← integral_sub (j x) (.const_mul (by exact Complex.conjCLE.integrable_comp_iff.2 (j _)) _)]
    refine norm_integral_le_of_norm_le (g.const_mul _) (.of_forall fun ξ => ?_)
    have q : line A ψ _ = _ * conj (line A ψ _) := A.equation (t + ξ / log Q) m.primitive
    have v : θ * expMulI₂ (-(ξ * (A.κ ψ / log Q - x))) = A.ε ψ * (Circle.exp (-(A.κ ψ * (t + ξ / log Q))) * expMulI₂ (ξ * x)) := by
      simp only [θ, Circle.coe_mul, Circle.coe_exp, ← expMulI₂.eq_1, mul_assoc, ← expMulI_add₂]; ring_nf
    calc _ = ‖(f ξ : ℂ) * ((θ : ℂ) * expMulI₂ (-(ξ * (A.κ ψ / log Q - x)))) * (A.γ ψ (t + ξ / log Q) - A.γ ψ t : ℂ) * conj (line A ψ (t + ξ / log Q))‖ := by
          congr 1; simp only [map_mul, conj_additiveCharacter, Complex.conj_ofReal, Circle.coe_mul] at q ⊢
          linear_combination f ξ * expMulI₂ (ξ * x) * q - f ξ * A.γ ψ (t + ξ / log Q) * conj (line A ψ (t + ξ / log Q)) * v
      _ ≤ _ := by
          simp only [norm_mul, norm_expMulI₂, Circle.norm_coe, Complex.norm_conj, Complex.norm_real, norm_eq_abs]
          grw [h Q ψ m t u _ L, ← le]; exact le_of_eq (by ring)
  simp only [line] at key
  rw [← W.poly_L o l A m.primitive, ← W.poly_L o l' A m.primitive, W.poly_exp o l, W.poly_exp o l'] at key
  have v (a b : ℂ) : a - A.phase (Q ^ 2) ψ t * conj b = Complex.exp (-P) * (Complex.exp P * a - θ * A.γ ψ t * conj (Complex.exp P * b)) := by
    have : (Circle.exp (-(2 * P.im)) : ℂ) = conj (Complex.exp P) / Complex.exp P := by
      rw [← Complex.exp_conj, ← Complex.exp_sub, ← neg_sub, Complex.sub_conj, Circle.coe_exp]; simp
    rw [Series.phase, log_eq, Circle.coe_mul, Circle.coe_mul, this, Complex.exp_neg, map_mul]; simp only [θ]; field_simp
  rw [integral_add ((W.moment 2).const_mul _) (i.div_const _), integral_const_mul, integral_div] at key
  grw [v, norm_mul, Complex.norm_exp_le_exp_norm, norm_neg, show ‖P‖ ≤ _ from s, exp_log (by positivity), ratio, ratio, key, k, ← small, e]
  exact le_of_eq (by field_simp)

end SteinbergRankThree.Analysis.Blocks

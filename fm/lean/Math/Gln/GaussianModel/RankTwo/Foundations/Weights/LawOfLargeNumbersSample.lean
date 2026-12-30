import Gln.GaussianModel.RankTwo.Foundations.Weights.Constructions
import Gln.GaussianModel.RankTwo.Foundations.Weights.Inequalities

namespace RankTwoForms.Weight
open Filter Topology

variable {P α : Type*} (w : Weight P) [w.IsMean] (f : P → ℝ) {ε : ℝ} {n : ℕ}

theorem pow_sum : (w.pow n fun y => ∑ j, f (y j)) = n * w f := by simp [pow_eval]

theorem var_pow_sum : ((w.pow n).var fun y => ∑ j, f (y j)) = n * w.var f := by
  have e (y : Fin n → P) : ∑ j, f (y j) - n * w f = ∑ j, (f (y j) - w f) := by simp
  have h (j k : Fin n) : (w.pow n fun y => (f (y j) - w f) * (f (y k) - w f)) = if j = k then w.var f else 0 := by
    split_ifs with h
    · simp only [h, ← sq]; exact w.pow_eval (fun z => (f z - w f) ^ 2) k
    · exact (w.pow_mul_eval (f · - w f) (f · - w f) h).trans (by simp)
  rw [var, pow_sum]; simp only [e, sq, Finset.sum_mul_sum, map_sum, h]; simp

theorem prob_sample_le (e : 0 < ε) (pos : 0 < n) (b : Bdd f := by fun_prop) :
    (w.pow n).prob {y | ε ≤ |(∑ j, f (y j)) / n - w f|} ≤ w.var f / ε ^ 2 / n := by
  have p : (0 : ℝ) < n := by simpa
  refine (prob_mono _ fun y h => ?_).trans (((w.pow n).chebyshev (fun y => ∑ j, f (y j)) (mul_pos e p) (.sum _ fun _ => b.comp _)).trans_eq ?_)
  · rwa [Set.mem_ofPred, div_sub' p.ne', abs_div, abs_of_pos p, le_div_iff₀ p, ← pow_sum] at h
  · rw [var_pow_sum]; field_simp

variable [Finite α] (f : α → P → ℝ)

theorem tendsto_prob_sample (e : 0 < ε) (b : ∀ k, Bdd (f k) := by fun_prop) :
    Tendsto (fun n => (w.pow n).prob {y | ∃ k, ε ≤ |(∑ j, f k (y j)) / n - w (f k)|}) atTop (𝓝 0) := by
  have := Fintype.ofFinite α
  refine squeeze_zero' (by simp) ((eventually_gt_atTop 0).mono fun n p => ?_) (tendsto_const_div_atTop_nhds_zero_nat (∑ k, w.var (f k) / ε ^ 2))
  rw [Finset.sum_div]
  exact (prob_exists_le ..).trans (Finset.sum_le_sum fun k _ => w.prob_sample_le _ e p (b k))

theorem eventually_exists_sample {p : P → Prop} (h : ∀ᶠ z in w.ae, p z) (e : 0 < ε) (b : ∀ k, Bdd (f k) := by fun_prop) :
    ∀ᶠ n : ℕ in atTop, ∃ y : Fin n → P, (∀ j, p (y j)) ∧ ∀ k, |(∑ j, f k (y j)) / n - w (f k)| < ε :=
  ((w.tendsto_prob_sample f e b).eventually_lt_const one_pos).mono fun n k =>
    ((w.ae_pow h).and_frequently fun a => k.ne (by simpa using (ae_iff_prob _).1 a)).exists

theorem exists_sample (e : 0 < ε) (b : ∀ k, Bdd (f k) := by fun_prop) : ∃ n > 0, ∃ y : Fin n → P, ∀ k, |(∑ j, f k (y j)) / n - w (f k)| < ε := by
  simpa using ((eventually_gt_atTop 0).and (w.eventually_exists_sample f (eventually_true _) e b)).exists

end RankTwoForms.Weight

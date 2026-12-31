import Gln.GaussianModel.SteinbergRankThree.Automorphic.LargeValues.RoughIdeals
import Gln.GaussianModel.RankTwo.Automorphic.Ideals.EulerProducts

noncomputable section

namespace SteinbergRankThree.Analysis.Detect

open NumberField Filter Topology Finset Real Automorphic

variable {F : Type} [Field F] [NumberField F] {S : Finset (Place F)} {A : Series S} {ψ : Hecke F}

theorem norm_χ_le (ψ : Hecke F) (𝔫) : ‖ψ.χ 𝔫‖ ≤ 1 := by
  by_cases z : 𝔫 = 0
  · rw [z, map_zero]; simp
  by_cases c : IsCoprime 𝔫 ψ.𝔪
  exacts [(ψ.norm_eq _ z c).le, by simp [ψ.eq_zero _ c]]

private theorem tsum_sym₃ {α : Fin 3 → ℂ} {z : ℂ} (h : ∀ i, ‖α i * z‖ < 1) : ∑' k, sym₃ α k * z ^ k = ∏ i, (1 - α i * z)⁻¹ := by
  have a := hasSum_sym (h 0) (h 1)
  have b := hasSum_geometric_of_norm_lt_one (h 2)
  rw [Fin.prod_univ_three, ← a.tsum_eq, ← b.tsum_eq, ← (hasSum_sum_range_mul_of_summable_norm a.summable.norm b.summable.norm).tsum_eq]
  refine tsum_congr fun k => (sum_mul ..).trans <| sum_congr rfl fun j m => ?_
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (mem_range_succ_iff.1 m)
  rw [Nat.add_sub_cancel_left]; ring

theorem norm_α_le (h : A.IsCover) (v i) : ‖A.α v i‖ ≤ 1 := by
  by_cases m : v ∈ S
  exacts [by simp [A.zero v m], (h.tempered v m i).le]

theorem norm_trace_le (h : A.IsCover) (v) : ‖A.trace v‖ ≤ 3 := (norm_sum_le_of_le _ fun i _ => norm_α_le h v i).trans (by simp)

variable (A ψ) in
def root (v : Place F) (i : Fin 3) (s : ℂ) : ℂ := A.α v i * (ψ.χ v.asIdeal * Complex.exp (-s * log (pnorm v)))

theorem root_le (h : A.IsCover) {s : ℂ} {σ} (l : σ ≤ s.re) (v i) : ‖root A ψ v i s‖ ≤ ((pnorm v : ℝ) ^ σ)⁻¹ := by
  grw [root, norm_mul, norm_mul, norm_α_le h, norm_χ_le, Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re, ← l,
    rpow_def_of_pos (pnorm_pos v), ← exp_neg]
  ring_nf; rfl

theorem root_sq_le (h : A.IsCover) {s : ℂ} {σ} (l : σ / 2 ≤ s.re) (v i) : ‖root A ψ v i s‖ ^ 2 ≤ ((pnorm v : ℝ) ^ σ)⁻¹ := by
  grw [root_le h l, inv_pow, ← rpow_mul_natCast (by simp)]; simp

theorem root_small (h : A.IsCover) {s : ℂ} (l : 1 / 2 ≤ s.re) (v i) : ‖root A ψ v i s‖ ≤ 3 / 4 :=
  le_of_sq_le_sq (by grw [root_sq_le h l, rpow_one, ← two_le_pnorm]; norm_num) (by norm_num)

theorem le_sub_root (h : A.IsCover) {s : ℂ} (l : 1 / 2 ≤ s.re) (v i) : 1 / 4 ≤ ‖1 - root A ψ v i s‖ := by
  grw [← norm_sub_norm_le, root_small h l]; norm_num

theorem root_ne (h : A.IsCover) {s : ℂ} (l : 1 / 2 ≤ s.re) (v i) : 1 - root A ψ v i s ≠ 0 :=
  norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) (le_sub_root h l v i))

theorem hasSum_logDeriv (h : A.IsCover) (p : ψ.Primitive) : ∃ σ ≥ (2 : ℝ), ∀ s : ℂ, σ < s.re →
    HasSum (fun v => ∑ i, log (pnorm v) * root A ψ v i s / (1 - root A ψ v i s)) (-logDeriv (A.L ψ) s) := by
  obtain ⟨σ₀, H⟩ := A.hasSum
  obtain ⟨σ, o, l⟩ := exists_ge_ge 2 σ₀
  let f v s := ∑ i, Complex.log (1 - root A ψ v i s)
  have O : IsOpen {s : ℂ | σ < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have u := ((summable_pnorm F one_lt_two).mul_left (3 / 2)).mul_left 3
  have b v (s : ℂ) (m : σ < s.re) : ‖f v s‖ ≤ 3 * (3 / 2 * ((pnorm v : ℝ) ^ (2 : ℝ))⁻¹) := by
    refine (norm_sum_le_of_le _ (n := fun _ => 3 / 2 * ((pnorm v : ℝ) ^ (2 : ℝ))⁻¹) fun i _ => ?_).trans (by simp)
    have := root_le (ψ := ψ) h (o.trans m.le) v i
    grw [sub_eq_add_neg, Complex.norm_log_one_add_half_le_self (by grw [norm_neg, this, ← two_le_pnorm v]; norm_num), norm_neg, this]
  have d v (s : ℂ) (m : σ < s.re) : HasDerivAt (f v) (∑ i, log (pnorm v) * root A ψ v i s / (1 - root A ψ v i s)) s := by
    refine .fun_sum fun i _ => .clog ?_ (Complex.mem_slitPlane_of_norm_lt_one (z := -_) (by grw [norm_neg, root_small h (by linarith)]; norm_num))
    exact (((((hasDerivAt_neg' s).mul_const _).cexp.const_mul _).const_mul _).const_sub 1).congr_deriv (by unfold root; ring)
  have e (s : ℂ) (m : σ < s.re) : A.L ψ s = Complex.exp (-∑' v, f v s) := by
    have n : s ≠ 0 := Complex.ne_zero_of_re_pos (by linarith)
    have one v : sym₃ (A.α v) 0 = 1 := by simp [sym₃]
    have a : HasSum (fun 𝔫 => euler (fun v k => sym₃ (A.α v) k * ψ.χ v.asIdeal ^ k) 𝔫 / (𝔫.absNorm : ℂ) ^ s) (A.L ψ s) :=
      (H ψ p s (by linarith)).congr_fun fun 𝔫 => by
        by_cases z : 𝔫 = ⊥
        exacts [by simp [z, n], by rw [euler_twist one ψ.χ z]]
    rw [← a.tsum_eq]
    refine (hasProd_euler (by simp [one]) n a.summable).unique ((u.of_norm_bounded (b · s m)).hasSum.neg.cexp.congr_fun fun v => ?_)
    simp only [Function.comp, f, ← sum_neg_distrib, Complex.exp_sum, Complex.exp_neg, Complex.exp_log (root_ne h (s := s) (by linarith) v _)]
    simp only [mul_assoc, ← mul_pow]
    rw [Complex.cpow_def_of_ne_zero (mod_cast (pnorm_pos v).ne'), ← Complex.natCast_log, mul_comm _ (-s)]
    exact tsum_sym₃ fun i => (root_small h (by linarith) v i).trans_lt (by norm_num)
  refine ⟨σ, o, fun s m => ?_⟩
  have D v : DifferentiableOn ℂ (f v) {s | σ < s.re} := fun s m => (d v s m).differentiableAt.differentiableWithinAt
  have := ((Complex.differentiableOn_tsum_of_summable_norm u D O b).differentiableAt (O.mem_nhds m)).hasDerivAt.fun_neg.cexp
  rw [logDeriv_apply, (this.congr_of_eventuallyEq (eventually_of_mem (O.mem_nhds m) e)).deriv, e s m, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _), neg_neg]
  exact (Complex.hasSum_deriv_of_summable_norm u D O b m).congr_fun fun v => (d v s m).deriv.symm

theorem exists_continuation (h : A.IsCover) : ∀ᶠ L : ℝ in atTop, ∀ ψ : Hecke F, ψ.Primitive → ∃ D : ℂ → ℂ,
    DifferentiableOn ℂ D {s | (1 + L⁻¹) / 2 < s.re} ∧ (∀ s : ℂ, (1 + L⁻¹) / 2 < s.re → (D s).re ≤ 24 * L - (logDeriv (A.L ψ) s).re) ∧
      ∃ σ ≥ (2 : ℝ), ∀ s : ℂ, σ < s.re → HasSum (fun v => log (pnorm v) * (A.trace v * (ψ.χ v.asIdeal * Complex.exp (-s * log (pnorm v))))) (D s) := by
  filter_upwards [mertens F, eventually_ge_atTop 1] with L M o ψ p
  have i : 0 < L⁻¹ := by positivity
  let r v s := ∑ i, log (pnorm v) * root A ψ v i s ^ 2 / (1 - root A ψ v i s)
  have u := summable_of_sum_le (fun v => by dsimp; positivity) M
  have b v (s : ℂ) (m : (1 + L⁻¹) / 2 < s.re) : ‖r v s‖ ≤ 12 * (log (pnorm v) / (pnorm v : ℝ) ^ (1 + L⁻¹)) := by
    refine (norm_sum_le_of_le _ (n := fun _ => log (pnorm v) * ((pnorm v : ℝ) ^ (1 + L⁻¹))⁻¹ / (1 / 4)) fun i _ => ?_).trans
      (by rw [Fin.sum_univ_three]; ring_nf; rfl)
    grw [norm_div, norm_mul, norm_pow, Complex.norm_of_nonneg (by positivity), root_sq_le h m.le, ← le_sub_root h (by linarith)]
  obtain ⟨σ, l, H⟩ := hasSum_logDeriv h p
  refine ⟨fun s => -logDeriv (A.L ψ) s - ∑' v, r v s, .sub (.neg fun s (m : (1 + L⁻¹) / 2 < s.re) => ?_) ?_, fun s m => ?_, σ, l, fun s m => ?_⟩
  · have a := (A.holomorphic p).analyticAt (eventually_re (ρ := s) (by linarith))
    exact (a.deriv.div a fun z => by linarith [h.riemann p (by linarith) z]).differentiableWithinAt
  · refine Complex.differentiableOn_tsum_of_summable_norm (u.mul_left 12) (fun v => ?_) (isOpen_lt continuous_const Complex.continuous_re) b
    exact .fun_sum fun j _ => .div (by unfold root; fun_prop) (by unfold root; fun_prop) fun s (m : (1 + L⁻¹) / 2 < s.re) => root_ne h (by linarith) v j
  · rw [Complex.sub_re, Complex.neg_re]
    linarith [(abs_le.1 (Complex.abs_re_le_norm (∑' v, r v s))).1, tsum_of_norm_bounded (u.hasSum.mul_left 12) (b · s m), u.tsum_le_of_sum_le M]
  refine ((H s m).sub ((u.mul_left 12).of_norm_bounded (b · s (by linarith [inv_le_one_of_one_le₀ o]))).hasSum).congr_fun fun v => ?_
  rw [← sum_sub_distrib, Series.trace, sum_mul, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have := root_ne (ψ := ψ) h (s := s) (by linarith) v j
  rw [← root]; field_simp

end SteinbergRankThree.Analysis.Detect

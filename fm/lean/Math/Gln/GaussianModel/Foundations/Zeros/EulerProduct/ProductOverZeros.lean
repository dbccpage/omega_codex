import Mathlib

noncomputable section
namespace GaussianFoundations.Zeros.LFun
open Complex Filter Topology Set Metric ComplexConjugate

structure Sparse (n : ℝ → ℂ) : Prop where
  finite (T : ℝ) : {γ | |γ| ≤ T ∧ n γ ≠ 0}.Finite
  summable : Summable fun γ => ‖n γ‖ / (1 + γ ^ 2)

def Small (F : ℝ → ℂ → ℂ) : Prop :=
  ∀ R ≥ (1 : ℝ), ∃ C, ∀ γ : ℝ, 2 * R < |γ| → ∀ u : ℂ, ‖u‖ < R →
    DifferentiableAt ℂ (F γ) u ∧ ‖F γ u‖ ≤ C / γ ^ 2

variable {n : ℝ → ℂ} {F : ℝ → ℂ → ℂ} {u : ℂ} {γ : ℝ}

theorem Sparse.split (hn : Sparse n) (hF : Small F) {R : ℝ} (hR : 1 ≤ R) :
    ∃ (s : Finset ℝ) (g : ℂ → ℂ), (∀ γ ∉ s, n γ = 0 ∨ 2 * R < |γ|) ∧ DifferentiableOn ℂ g (ball 0 R) ∧
      ∀ u ∈ ball 0 R, HasSum (fun γ : {γ // γ ∉ s} => n γ * F γ u) (g u) ∧
        HasSum (fun γ : {γ // γ ∉ s} => n γ * deriv (F γ) u) (deriv g u) := by
  obtain ⟨C, hC⟩ := hF R hR
  set s := (hn.finite (2 * R)).toFinset
  have hs : ∀ γ ∉ s, n γ = 0 ∨ 2 * R < |γ| := by intro γ h; contrapose! h; simp [s, h]
  have hu := (hn.summable.mul_right (2 * |C|)).subtype {γ | γ ∉ s}
  have hd (γ : {γ // γ ∉ s}) : DifferentiableOn ℂ (fun u => n γ * F γ u) (ball 0 R) := by
    rcases hs γ γ.2 with h | h
    · simp [h]
    · exact fun u hu => ((hC γ h u (by simpa using hu)).1.const_mul _).differentiableWithinAt
  have hb (γ : {γ // γ ∉ s}) (u) (hu : u ∈ ball 0 R) : ‖n γ * F γ u‖ ≤ ‖n γ‖ / (1 + γ.1 ^ 2) * (2 * |C|) := by
    rcases hs γ γ.2 with h | h
    · simp [h]
    · have h1 : 1 ≤ γ.1 ^ 2 := by rw [← sq_abs]; nlinarith
      rw [div_mul_eq_mul_div, mul_div_assoc]
      refine norm_mul_le_of_le le_rfl ((hC γ h u (by simpa using hu)).2.trans ?_)
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith [le_abs_self C, abs_nonneg C]
  refine ⟨s, _, hs, differentiableOn_tsum_of_summable_norm hu hd isOpen_ball hb, fun u h => ⟨?_, ?_⟩⟩
  · exact (hu.of_norm_bounded (hb · u h)).hasSum
  · exact (hasSum_deriv_of_summable_norm hu hd isOpen_ball hb h).congr_fun fun γ => (deriv_const_mul_field _).symm

theorem ball_mem (u : ℂ) : ball 0 (‖u‖ + 1) ∈ 𝓝 u := isOpen_ball.mem_nhds (by simp)

theorem Sparse.summable_mul (hn : Sparse n) (hF : Small F) (u : ℂ) : Summable fun γ => n γ * F γ u := by
  obtain ⟨s, g, -, -, h⟩ := hn.split hF (R := ‖u‖ + 1) (by simp)
  exact (s.hasSum_compl_iff.1 (h u (by simp)).1).summable

theorem Sparse.hasDerivAt (hn : Sparse n) (hF : Small F) {F' : ℝ → ℂ} (hd : ∀ γ, HasDerivAt (F γ) (F' γ) u) :
    HasDerivAt (fun u => ∑' γ, n γ * F γ u) (∑' γ, n γ * F' γ) u := by
  obtain ⟨s, g, -, hg, h⟩ := hn.split hF (R := ‖u‖ + 1) (by simp)
  have h2 := (h u (by simp)).2
  simp only [(hd _).deriv] at h2
  rw [((s.hasSum_compl_iff (f := fun γ => n γ * F' γ)).1 h2).tsum_eq]
  refine ((hg.differentiableAt (ball_mem u)).hasDerivAt.fun_add
    (HasDerivAt.fun_sum fun γ _ => (hd γ).const_mul (n γ))).congr_of_eventuallyEq ?_
  filter_upwards [ball_mem u] with v hv
  exact (s.hasSum_compl_iff.1 (h v hv).1).tsum_eq

def lin (γ : ℝ) (u : ℂ) : ℂ := if γ = 0 then u else 1 - u / γ
def elem (γ : ℝ) (u : ℂ) : ℂ := lin γ u * exp (u / γ)
def logElem (γ : ℝ) (u : ℂ) : ℂ := log (lin γ u) + u / γ
def pole (γ : ℝ) (u : ℂ) : ℂ := (u - γ)⁻¹ + (γ : ℂ)⁻¹

@[fun_prop] theorem analyticAt_lin : AnalyticAt ℂ (lin γ) u := by unfold lin; split_ifs <;> fun_prop

@[fun_prop] theorem analyticAt_elem : AnalyticAt ℂ (elem γ) u := by unfold elem; fun_prop

theorem lin_mem (h : u.im ≠ 0) : lin γ u ∈ slitPlane := by
  refine .inr ?_; unfold lin; split_ifs with h0 <;> simp [*]

theorem lin_mem' (h : ‖u‖ < |γ|) : lin γ u ∈ slitPlane := by
  have h0 := (norm_nonneg u).trans_lt h
  rw [lin, ite_eq_right (abs_pos.1 h0), sub_eq_add_neg]
  exact mem_slitPlane_of_norm_lt_one (by simpa [div_lt_one h0] using h)

theorem exp_logElem (h : lin γ u ∈ slitPlane) : exp (logElem γ u) = elem γ u := by
  rw [logElem, exp_add, exp_log (slitPlane_ne_zero h), elem]

theorem sub_ne (h : u.im ≠ 0) : u - γ ≠ 0 := fun h0 => h (by simpa using congrArg im h0)

theorem hasDerivAt_logElem (h : u.im ≠ 0) (γ : ℝ) : HasDerivAt (logElem γ) (pole γ u) u := by
  have hm := lin_mem (γ := γ) h
  have hd : HasDerivAt (lin γ) (lin γ u / (u - γ)) u := by
    have := sub_ne (γ := γ) h
    unfold lin; split_ifs with h0
    · exact (hasDerivAt_id' u).congr_deriv (by simp_all)
    · have : (γ : ℂ) ≠ 0 := by exact_mod_cast h0
      exact (((hasDerivAt_id' u).div_const _).const_sub 1).congr_deriv (by field_simp; ring)
  refine ((hd.clog hm).fun_add ((hasDerivAt_id' u).div_const _)).congr_deriv ?_
  rw [div_div_cancel_left' (slitPlane_ne_zero hm), one_div, pole]

theorem norm_logElem_le (h0 : γ ≠ 0) (h : ‖u / γ‖ ≤ 1 / 2) : ‖logElem γ u‖ ≤ ‖u / γ‖ ^ 2 := by
  have := norm_log_one_add_sub_self_le (z := -(u / γ)) (by rw [norm_neg]; linarith)
  rw [norm_neg, sub_neg_eq_add, ← sub_eq_add_neg] at this
  rw [logElem, lin, ite_eq_right h0]
  have h2 : (1 - ‖u / γ‖)⁻¹ ≤ 2 := by rw [inv_le_comm₀] <;> linarith
  grw [this, h2]; simp

theorem small_logElem : Small logElem := by
  refine fun R hR => ⟨R ^ 2, fun γ hγ u hu => ⟨?_, ?_⟩⟩
  · exact (analyticAt_lin.differentiableAt.clog (lin_mem' (by linarith))).fun_add (by fun_prop)
  · have h0 : 0 < |γ| := by linarith
    have e : ‖u / γ‖ = ‖u‖ / |γ| := by simp
    grw [norm_logElem_le (abs_pos.1 h0) (by rw [e, div_le_iff₀ h0]; linarith), e, div_pow, sq_abs, hu]

theorem half_le {R : ℝ} (hγ : 2 * R < |γ|) (hu : ‖u‖ < R) : 0 < |γ| / 2 ∧ |γ| / 2 ≤ ‖u - γ‖ := by
  have := norm_sub_norm_le (γ : ℂ) u
  rw [norm_sub_rev, norm_real, Real.norm_eq_abs] at this
  constructor <;> linarith [norm_nonneg u]

theorem small_pole : Small pole := by
  refine fun R hR => ⟨2 * R, fun γ hγ u hu => ?_⟩
  obtain ⟨h0, h1⟩ := half_le hγ hu
  have h2 : u - γ ≠ 0 := norm_pos_iff.1 (h0.trans_le h1)
  have h3 : 0 < |γ| := by linarith
  have h4 : (γ : ℂ) ≠ 0 := by simpa using h3
  refine ⟨by unfold pole; fun_prop (disch := exact h2), ?_⟩
  rw [show pole γ u = u / ((u - γ) * γ) by unfold pole; field_simp; ring, norm_div, norm_mul, norm_real, Real.norm_eq_abs]
  calc _ ≤ R / (|γ| / 2 * |γ|) := by gcongr
    _ = _ := by rw [← sq_abs γ]; field_simp

theorem small_sq : Small fun γ u => ((u - γ) ^ 2)⁻¹ := by
  refine fun R hR => ⟨4, fun γ hγ u hu => ?_⟩
  obtain ⟨h0, h1⟩ := half_le hγ hu
  have h2 : (u - γ) ^ 2 ≠ 0 := pow_ne_zero _ (norm_pos_iff.1 (h0.trans_le h1))
  refine ⟨by fun_prop (disch := exact h2), ?_⟩
  rw [norm_inv, norm_pow]
  calc _ ≤ ((|γ| / 2) ^ 2)⁻¹ := by gcongr
    _ = _ := by rw [div_pow, sq_abs]; norm_num

def logProd (n : ℝ → ℂ) (u : ℂ) : ℂ := ∑' γ, n γ * logElem γ u
def poles (n : ℝ → ℂ) (u : ℂ) : ℂ := ∑' γ, n γ * pole γ u
def product (n : ℝ → ℤ) (u : ℂ) : ℂ := ∏' γ, elem γ u ^ n γ

theorem Sparse.hasDerivAt_logProd (hn : Sparse n) (h : u.im ≠ 0) : HasDerivAt (logProd n) (poles n u) u :=
  hn.hasDerivAt small_logElem (hasDerivAt_logElem h)

theorem Sparse.hasDerivAt_poles (hn : Sparse n) (h : u.im ≠ 0) :
    HasDerivAt (poles n) (∑' γ, n γ * (-1 / (u - γ) ^ 2)) u :=
  hn.hasDerivAt small_pole fun γ => (((hasDerivAt_id' u).sub_const (γ : ℂ)).fun_inv (sub_ne h)).add_const _

section Integers
variable {n : ℝ → ℤ}

theorem conj_product (n : ℝ → ℤ) (u : ℂ) : conj (product n u) = product n (conj u) := by
  rw [product, Function.LeftInverse.map_tprod _ continuous_conj continuous_conj conj_conj]
  simp [product, elem, lin, apply_ite conj, ← exp_conj]

variable (hn : Sparse fun γ => n γ)
include hn

theorem Sparse.product_eq_exp (h : u.im ≠ 0) : product n u = exp (logProd (fun γ => n γ) u) :=
  ((hn.summable_mul small_logElem u).hasSum.cexp.congr_fun fun γ => by
    simp [exp_int_mul, exp_logElem (lin_mem h)]).tprod_eq

theorem Sparse.product_local (u : ℂ) : ∃ (s : Finset ℝ) (g : ℂ → ℂ), AnalyticAt ℂ g u ∧ (g u ≠ 0 ∧ ∀ γ ∉ s, u = γ → n γ = 0) ∧
    ∀ᶠ v in 𝓝 u, HasProd (fun γ => elem γ v ^ n γ) (g v * ∏ γ ∈ s, elem γ v ^ n γ) := by
  obtain ⟨s, g, hs, hg, h⟩ := hn.split small_logElem (R := ‖u‖ + 1) (by simp)
  refine ⟨s, fun v => exp (g v), (hg.analyticAt (ball_mem u)).cexp, ⟨exp_ne_zero _, fun γ m e =>
    mod_cast (hs γ m).resolve_right (by simp [e]; linarith [abs_nonneg γ])⟩, ?_⟩
  filter_upwards [ball_mem u] with v hv
  refine HasProd.compl_mul (s := s) ((h v hv).1.cexp.congr_fun fun γ => ?_) (s.hasProd fun γ => elem γ v ^ n γ)
  rcases hs γ γ.2 with h | h
  · simp [show n γ = 0 by exact_mod_cast h]
  · have : ‖v‖ < |γ.1| := by linarith [mem_ball_zero_iff.1 hv, norm_nonneg u]
    simp [exp_int_mul, exp_logElem (lin_mem' this)]

theorem Sparse.multipliable (u : ℂ) : Multipliable fun γ => elem γ u ^ n γ := by
  obtain ⟨s, g, -, -, h⟩ := hn.product_local u
  exact h.self_of_nhds.multipliable

theorem Sparse.analyticAt_product (hu : u.im ≠ 0 ∨ ∀ γ, 0 ≤ n γ) : AnalyticAt ℂ (product n) u := by
  obtain ⟨s, g, hg, -, h⟩ := hn.product_local u
  refine (hg.fun_mul (s.analyticAt_fun_prod fun γ _ => ?_)).congr (h.mono fun v hv => hv.tprod_eq.symm)
  rcases hu with h | h
  · exact analyticAt_elem.fun_zpow (exp_logElem (lin_mem h) ▸ exp_ne_zero _)
  · exact analyticAt_elem.fun_zpow_nonneg (h γ)

omit hn in
theorem order_elem (γ t : ℝ) : analyticOrderAt (elem γ) t = if t = γ then 1 else 0 := by
  have e : elem γ = (· - (γ : ℂ)) * fun u => (if γ = 0 then 1 else -(γ : ℂ)⁻¹) * exp (u / γ) := by
    ext u; unfold elem lin; split_ifs with h
    · simp [h]
    · have := ofReal_ne_zero.2 h; rw [Pi.mul_apply]; field_simp; ring
  rw [e, analyticOrderAt_mul (by fun_prop) (by fun_prop), add_comm, analyticOrderAt_eq_zero.2 (.inr (by split_ifs <;> simp [*]))]
  split_ifs with h <;> simp [h]

end Integers

theorem Sparse.order_product {n : ℝ → ℕ} (hn : Sparse fun γ => n γ) (t : ℝ) : analyticOrderAt (product fun γ => n γ) t = n t := by
  obtain ⟨s, g, a, ⟨ne, out⟩, e⟩ := Sparse.product_local (n := fun γ => n γ) hn t
  have A (s : Finset ℝ) : AnalyticAt ℂ (∏ γ ∈ s, elem γ ^ n γ) t := s.analyticAt_prod fun _ _ => analyticAt_elem.pow _
  have (s : Finset ℝ) : analyticOrderAt (∏ γ ∈ s, elem γ ^ n γ) t = ∑ γ ∈ s, n γ • if t = γ then 1 else 0 := by
    induction s using Finset.cons_induction with
    | empty => simp [analyticOrderAt_eq_zero]
    | cons γ s _ ih =>
      rw [Finset.prod_cons, Finset.sum_cons, analyticOrderAt_mul (analyticAt_elem.pow _) (A s), ih, analyticOrderAt_pow analyticAt_elem, order_elem]
  rw [analyticOrderAt_congr (g := g * ∏ γ ∈ s, elem γ ^ n γ) (e.mono fun v h => by rw [product, h.tprod_eq]; simp), analyticOrderAt_mul a (A s),
    a.analyticOrderAt_eq_zero.2 ne, this]
  by_cases m : t ∈ s
  · simp [m]
  · simp [m, show n t = 0 from mod_cast out t m rfl]
end GaussianFoundations.Zeros.LFun

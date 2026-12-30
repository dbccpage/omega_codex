import Gln.Results.Clauses.IntegralRepresentations.FunctionalEquationStatements

set_option autoImplicit false

noncomputable section
namespace MainClauses.IntegralRep
open Filter Topology
open scoped ComplexConjugate

namespace GammaGrowth

def OrderOne (F : ℂ → ℂ) (S : Set ℂ) : Prop :=
  ∀ δ > (0 : ℝ), ∃ A ≥ (0 : ℝ), ∀ s ∈ S, ‖F s‖ ≤ Real.exp (A * (1 + ‖s‖) ^ (1 + δ))

variable {F G : ℂ → ℂ} {S T : Set ℂ} {c : ℝ}

theorem le_weight {δ : ℝ} (hδ : 0 < δ) (s : ℂ) : 1 + ‖s‖ ≤ (1 + ‖s‖) ^ (1 + δ) :=
  Real.self_le_rpow_of_one_le (by simp) (by linarith)

theorem const_le_exp {δ : ℝ} (hδ : 0 < δ) (C : ℝ) (s : ℂ) : C ≤ Real.exp (|C| * (1 + ‖s‖) ^ (1 + δ)) := by
  have h : |C| ≤ |C| * (1 + ‖s‖) ^ (1 + δ) :=
    le_mul_of_one_le_right (abs_nonneg C) (by linarith [le_weight hδ s, norm_nonneg s])
  linarith [le_abs_self C, Real.add_one_le_exp (|C| * (1 + ‖s‖) ^ (1 + δ))]

theorem absorb {A a b : ℝ} (hA : 0 ≤ A) (ha : 0 ≤ a) (hab : a < b) : ∃ C : ℝ, ∀ x ≥ (0 : ℝ), A * (1 + x) ^ a ≤ C + x ^ b := by
  obtain ⟨y, hy, h1⟩ := (((tendsto_rpow_atTop (sub_pos.2 hab)).eventually_ge_atTop (A * 2 ^ a)).and (eventually_ge_atTop 1)).exists
  refine ⟨A * (1 + y) ^ a, fun x hx => ?_⟩
  rcases le_total x y with h | h
  · exact le_add_of_le_of_nonneg (by gcongr) (by positivity)
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    calc A * (1 + x) ^ a ≤ A * (2 * x) ^ a := by gcongr; linarith
      _ = A * 2 ^ a * x ^ a := by rw [Real.mul_rpow (by norm_num) hx, mul_assoc]
      _ ≤ x ^ (b - a) * x ^ a :=
        mul_le_mul_of_nonneg_right (hy.trans (Real.rpow_le_rpow (by linarith) h (by linarith))) (by positivity)
      _ = x ^ b := by rw [← Real.rpow_add (by linarith), sub_add_cancel]

theorem orderOne_iff : OrderOne F S ↔ ∀ δ > (0 : ℝ), ∃ C : ℝ, ∀ s ∈ S, ‖F s‖ ≤ C * Real.exp (‖s‖ ^ (1 + δ)) := by
  constructor <;> intro h δ hδ
  · obtain ⟨A, hA, h⟩ := h (δ / 2) (by positivity)
    obtain ⟨C, hC⟩ := absorb (a := 1 + δ / 2) (b := 1 + δ) hA (by positivity) (by linarith)
    refine ⟨Real.exp C, fun s hs => (h s hs).trans ?_⟩
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (hC _ (norm_nonneg s))
  · obtain ⟨C, h⟩ := h δ hδ
    refine ⟨|C| + 1, by positivity, fun s hs => (h s hs).trans ?_⟩
    rw [add_mul, one_mul, Real.exp_add]
    gcongr
    · exact const_le_exp hδ C s
    · linarith

theorem growth_iff : Growth F c ↔ OrderOne F {s | c ≤ s.re} := (orderOne_iff (S := {s | c ≤ s.re})).symm

theorem OrderOne.of_bounded (C : ℝ) (h : ∀ s ∈ S, ‖F s‖ ≤ C) : OrderOne F S :=
  fun _ hδ => ⟨|C|, abs_nonneg C, fun s hs => (h s hs).trans (const_le_exp hδ C s)⟩

theorem OrderOne.of_exp {A : ℝ} (hA : 0 ≤ A) (h : ∀ s ∈ S, ‖F s‖ ≤ Real.exp (A * ‖s‖)) : OrderOne F S :=
  fun δ hδ => ⟨A, hA, fun s hs => (h s hs).trans (by gcongr; linarith [le_weight hδ s])⟩

theorem OrderOne.of_le (hF : OrderOne F S) (h : ∀ s ∈ S, ‖G s‖ ≤ ‖F s‖) : OrderOne G S := fun δ hδ =>
  let ⟨A, hA, hF⟩ := hF δ hδ
  ⟨A, hA, fun s hs => (h s hs).trans (hF s hs)⟩

theorem OrderOne.mul (hF : OrderOne F S) (hG : OrderOne G S) : OrderOne (fun s => F s * G s) S := by
  intro δ hδ
  obtain ⟨A, hA, hF⟩ := hF δ hδ
  obtain ⟨B, hB, hG⟩ := hG δ hδ
  refine ⟨A + B, by positivity, fun s hs => ?_⟩
  rw [norm_mul, add_mul, Real.exp_add]
  exact mul_le_mul (hF s hs) (hG s hs) (by positivity) (by positivity)

theorem OrderOne.union (hS : OrderOne F S) (hT : OrderOne F T) : OrderOne F (S ∪ T) := by
  intro δ hδ
  obtain ⟨A, hA, hS⟩ := hS δ hδ
  obtain ⟨B, hB, hT⟩ := hT δ hδ
  refine ⟨A + B, by positivity, ?_⟩
  rintro s (hs | hs)
  · exact (hS s hs).trans (by gcongr; linarith)
  · exact (hT s hs).trans (by gcongr; linarith)

theorem OrderOne.comp (hF : OrderOne F T) (g : ℂ → ℂ) (b : ℂ) (hg : ∀ s, ‖g s‖ ≤ ‖s‖ + ‖b‖) (h : ∀ s ∈ S, g s ∈ T) :
    OrderOne (fun s => F (g s)) S := by
  intro δ hδ
  obtain ⟨A, hA, hF⟩ := hF δ hδ
  refine ⟨A * (1 + ‖b‖) ^ (1 + δ), by positivity, fun s hs => (hF _ (h s hs)).trans ?_⟩
  rw [mul_assoc, ← Real.mul_rpow (by positivity) (by positivity)]
  gcongr
  nlinarith [hg s, mul_nonneg (norm_nonneg b) (norm_nonneg s)]

theorem orderOne_id : OrderOne (fun s => s) S :=
  .of_exp zero_le_one fun s _ => by linarith [Real.add_one_le_exp (1 * ‖s‖)]

theorem orderOne_cpow {q : ℂ} (hq : q ≠ 0) : OrderOne (fun s => q ^ s) S :=
  .of_exp (norm_nonneg (Complex.log q)) fun s _ => by
    rw [Complex.cpow_def_of_ne_zero hq, ← norm_mul]
    exact Complex.norm_exp_le_exp_norm _

theorem norm_Gamma_le {s : ℂ} (hs : 0 < s.re) : ‖Complex.Gamma s‖ ≤ Real.Gamma s.re := by
  rw [Complex.Gamma_eq_integral hs, Real.Gamma_eq_integral hs, Complex.GammaIntegral]
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans_eq
    (MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_)
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.norm_of_nonneg (Real.exp_pos _).le]
  simp

theorem factorial_le {δ : ℝ} (hδ : 0 < δ) {n : ℕ} (hn : 0 < n) : (n.factorial : ℝ) ≤ Real.exp (δ⁻¹ * (n : ℝ) ^ (1 + δ)) := by
  have h : (0 : ℝ) < n := by exact_mod_cast hn
  calc (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast n.factorial_le_pow
    _ = Real.exp (n * Real.log n) := by rw [Real.exp_nat_mul, Real.exp_log h]
    _ ≤ Real.exp (n * ((n : ℝ) ^ δ / δ)) := by gcongr; exact Real.log_le_rpow_div h.le hδ
    _ = _ := by rw [Real.rpow_add h, Real.rpow_one]; congr 1; ring

theorem orderOne_Gamma (hc : 0 < c) : OrderOne Complex.Gamma {s | c ≤ s.re} := by
  intro δ hδ
  refine ⟨|Real.Gamma c| + δ⁻¹, by positivity, fun s (hs : c ≤ s.re) => ?_⟩
  have h0 : 0 < s.re := hc.trans_le hs
  have h : Real.Gamma s.re ≤ max (Real.Gamma c) (Real.Gamma (⌈s.re⌉₊ + 1)) :=
    Real.convexOn_Gamma.le_max_of_mem_Icc hc (Set.mem_Ioi.2 (by positivity)) ⟨hs, by linarith [Nat.le_ceil s.re]⟩
  refine (norm_Gamma_le h0).trans (h.trans (max_le ?_ ?_))
  · exact (const_le_exp hδ _ s).trans (by gcongr; simp [hδ.le])
  · rw [Real.Gamma_nat_eq_factorial]
    refine (factorial_le hδ (Nat.ceil_pos.2 h0)).trans ?_
    gcongr
    · simp
    · linarith [Nat.ceil_lt_add_one h0.le, Complex.re_le_norm s]

theorem orderOne_Gammaℝ (hc : 0 < c) : OrderOne Complex.Gammaℝ {s | c ≤ s.re} := by
  refine OrderOne.mul (F := fun s => (Real.pi : ℂ) ^ (-s / 2)) (G := fun s => Complex.Gamma (s / 2)) ?_ ?_
  · exact (orderOne_cpow (S := Set.univ) (by simp)).comp (fun s => -s / 2) 0 (by simp) (by simp)
  · refine (orderOne_Gamma (half_pos hc)).comp (fun s => s / 2) 0 (by simp) fun s (hs : c ≤ s.re) => ?_
    show c / 2 ≤ (s / 2).re
    rw [Complex.div_ofNat_re]
    linarith

theorem differentiableAt_Gammaℝ {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ Complex.Gammaℝ s := by
  simpa using (Complex.differentiable_Gammaℝ_inv s).fun_inv (inv_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos hs))

structure IsFactor (c : ℝ) (F : ℂ → ℂ) : Prop where
  holomorphic : DifferentiableOn ℂ F {s | c < s.re}
  order : OrderOne F {s | c + 1 / 2 ≤ s.re}

theorem IsFactor.one : IsFactor c fun _ => 1 := ⟨differentiableOn_const _, .of_bounded _ fun _ _ => le_rfl⟩

theorem IsFactor.mul (hF : IsFactor c F) (hG : IsFactor c G) : IsFactor c fun s => F s * G s := ⟨hF.1.mul hG.1, hF.2.mul hG.2⟩

theorem IsFactor.pow (hF : IsFactor c F) (n : ℕ) : IsFactor c fun s => F s ^ n := by
  induction n with
  | zero => simpa using IsFactor.one
  | succ n ih => simpa only [pow_succ] using ih.mul hF

theorem IsFactor.prod {I : Type} (t : Multiset I) (f : I → ℂ → ℂ) (h : ∀ i ∈ t, IsFactor c (f i)) :
    IsFactor c fun s => (t.map fun i => f i s).prod := by
  induction t using Multiset.induction with
  | empty => simpa using IsFactor.one
  | cons i t ih => simpa using (h i (by simp)).mul (ih fun j hj => h j (by simp [hj]))

theorem isFactor_sub (a : ℂ) : IsFactor c fun s => s - a :=
  ⟨by fun_prop, (orderOne_id (S := Set.univ)).comp (fun s => s - a) a (fun s => norm_sub_le s a) (by simp)⟩

theorem isFactor_cpow {q : ℂ} (hq : q ≠ 0) : IsFactor c fun s => q ^ s :=
  ⟨differentiableOn_id.const_cpow (.inl hq), orderOne_cpow hq⟩

theorem isFactor_Gammaℝ {a : ℂ} (ha : a.re ≤ c) : IsFactor c fun s => Complex.Gammaℝ (s - a) := by
  constructor
  · intro s (hs : c < s.re)
    have h : 0 < (s - a).re := by rw [Complex.sub_re]; linarith
    exact ((differentiableAt_Gammaℝ h).comp s (differentiableAt_id.sub_const a)).differentiableWithinAt
  · refine (orderOne_Gammaℝ one_half_pos).comp (fun s => s - a) a (fun s => norm_sub_le s a) fun s (hs : _ ≤ s.re) => ?_
    show 1 / 2 ≤ s.re - a.re
    linarith

theorem isFactor_Gammaℝ_add_one {a : ℂ} (ha : a.re ≤ c) : IsFactor c fun s => Complex.Gammaℝ (s - a + 1) := by
  simpa only [sub_add] using isFactor_Gammaℝ (c := c) (a := a - 1) (by rw [Complex.sub_re, Complex.one_re]; linarith)

theorem isFactor_Gammaℂ {a : ℂ} (ha : a.re ≤ c) : IsFactor c fun s => Complex.Gammaℂ (s - a) := by
  simpa only [Complex.Gammaℝ_mul_Gammaℝ_add_one] using (isFactor_Gammaℝ ha).mul (isFactor_Gammaℝ_add_one ha)

theorem isFactor_gamma (D : CompletionData) (w : ℕ) (hH : ∀ h ∈ D.H, 2 * h < w) : IsFactor (w / 2) (D.gamma w) := by
  have hw : ((w : ℂ) / 2).re ≤ w / 2 := by simp
  refine (((isFactor_Gammaℝ hw).pow D.a).mul ((isFactor_Gammaℝ_add_one hw).pow D.b)).mul
    (IsFactor.prod D.H (fun (h : ℕ) s => Complex.Gammaℂ (s - h)) fun h hh => isFactor_Gammaℂ ?_)
  have : 2 * (h : ℝ) < w := by exact_mod_cast hH h hh
  rw [Complex.natCast_re]
  linarith

theorem isFactor_euler {p : ℕ} (hp : 1 < p) {x : ℂ} (hx : ‖x‖ ≤ (p : ℝ) ^ c) :
    IsFactor c (fun s => 1 - x * (p : ℂ) ^ (-s)) ∧ IsFactor c fun s => (1 - x * (p : ℂ) ^ (-s))⁻¹ := by
  have h1 : (1 : ℝ) < p := by exact_mod_cast hp
  have hb (s : ℂ) : ‖x * (p : ℂ) ^ (-s)‖ ≤ (p : ℝ) ^ (c + -s.re) := by
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos (by omega), Real.rpow_add (by linarith), Complex.neg_re]
    gcongr
  have hr : (p : ℝ) ^ (-1 / 2 : ℝ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg h1 (by norm_num)
  have hb' (s : ℂ) (hs : c + 1 / 2 ≤ s.re) : ‖x * (p : ℂ) ^ (-s)‖ ≤ (p : ℝ) ^ (-1 / 2 : ℝ) :=
    (hb s).trans (Real.rpow_le_rpow_of_exponent_le h1.le (by linarith))
  have hd : Differentiable ℂ fun s : ℂ => 1 - x * (p : ℂ) ^ (-s) :=
    ((differentiable_neg.const_cpow (.inl (Nat.cast_ne_zero.2 (by omega)))).const_mul x).const_sub 1
  refine ⟨⟨hd.differentiableOn, .of_bounded 2 fun s hs => ?_⟩, hd.differentiableOn.inv fun s (hs : c < s.re) h => ?_,
    .of_bounded (1 - (p : ℝ) ^ (-1 / 2 : ℝ))⁻¹ fun s hs => ?_⟩
  · linarith [norm_sub_le 1 (x * (p : ℂ) ^ (-s)), hb' s hs, norm_one (α := ℂ)]
  · have := (hb s).trans_lt (Real.rpow_lt_one_of_one_lt_of_neg h1 (by linarith))
    simp [← sub_eq_zero.1 h] at this
  · rw [norm_inv]
    exact inv_anti₀ (by linarith) (by linarith [norm_sub_norm_le 1 (x * (p : ℂ) ^ (-s)), hb' s hs, norm_one (α := ℂ)])

theorem isFactor_eval (R : FiniteProduct) (hR : ∀ e ∈ R.num + R.den, ‖e.2‖ ≤ (e.1 : ℝ) ^ c) : IsFactor c R.eval := by
  have hn := IsFactor.prod R.num _ fun e he => (isFactor_euler e.1.2.one_lt (hR e (by simp [he]))).1
  have hd := IsFactor.prod R.den _ fun e he => (isFactor_euler e.1.2.one_lt (hR e (by simp [he]))).2
  unfold FiniteProduct.eval
  simpa only [Multiset.prod_map_inv, div_eq_mul_inv] using hn.mul hd

theorem eqOn_halfPlane (hF : DifferentiableOn ℂ F {s | c < s.re}) (hG : DifferentiableOn ℂ G {s | c < s.re})
    (h : ∀ s : ℂ, c + 1 < s.re → F s = G s) : Set.EqOn F G {s | c < s.re} := by
  have ho (c : ℝ) : IsOpen {s : ℂ | c < s.re} := isOpen_lt continuous_const Complex.continuous_re
  exact (hF.analyticOnNhd (ho c)).eqOn_of_preconnected_of_eventuallyEq (hG.analyticOnNhd (ho c))
    (convex_halfSpace_re_gt c).isPreconnected (z₀ := c + 2) (by simp) (eventually_of_mem ((ho (c + 1)).mem_nhds (by simp)) h)

end GammaGrowth

open GammaGrowth

theorem gamma_growth : St_gamma_growth := growth_iff.2 (orderOne_Gammaℝ one_half_pos)

theorem order : St_order := by
  intro D w m ξ Φ hm hH hQ hR hξ heq hΦ hgr hprod
  have hf := (isFactor_sub (w / 2)).pow m |>.mul (isFactor_cpow (Complex.ofReal_ne_zero.2 hQ.ne')) |>.mul (isFactor_gamma D w hH)
    |>.mul (isFactor_eval D.R hR) |>.mul ⟨hΦ, by rwa [← add_div, ← growth_iff]⟩
  have he := eqOn_halfPlane hξ.differentiableOn hf.holomorphic fun s hs => by
    have h0 : (s - w / 2 - 1) ^ m ≠ 0 := pow_ne_zero _ (Complex.ne_zero_of_re_pos (by simp; linarith))
    have h1 : (s - (w / 2 : ℕ) - 1) ^ m = (s - w / 2 - 1) ^ m := by
      rcases Nat.even_or_odd w with h | h
      · rw [Nat.cast_div_charZero h.two_dvd, Nat.cast_ofNat]
      · simp [hm h]
    rw [hprod s hs, h1, mul_pow]
    generalize (s - w / 2 - 1) ^ m = z at h0
    field_simp
  have hr : OrderOne ξ {s | (w : ℝ) / 2 + 1 / 2 ≤ s.re} :=
    hf.order.of_le fun s (hs : _ ≤ s.re) => (congrArg (‖·‖) (he (show (w : ℝ) / 2 < s.re by linarith))).le
  have hl : OrderOne ξ {s | s.re ≤ (w : ℝ) / 2 + 1 / 2} := by
    refine ((OrderOne.of_bounded (F := fun _ => D.η) _ fun _ _ => le_rfl).mul
      (hr.comp (fun s => w + 1 - conj s) (w + 1) (fun s => ?_) fun s (hs : s.re ≤ _) => ?_)).of_le fun s _ => ?_
    · linarith [norm_sub_le (w + 1 : ℂ) (conj s), Complex.norm_conj s]
    · show (w : ℝ) / 2 + 1 / 2 ≤ w + 1 - s.re
      linarith
    · rw [heq s, norm_mul, norm_mul, Complex.norm_conj]
  intro δ hδ
  obtain ⟨C, hC⟩ := orderOne_iff.1 (hr.union hl) δ hδ
  exact ⟨C, fun s => hC s (le_total ((w : ℝ) / 2 + 1 / 2) s.re)⟩

end MainClauses.IntegralRep
end

set_option autoImplicit false

noncomputable section
namespace MainClauses.IntegralRep
open MeasureTheory Set

namespace BinetFormula

def numerator (s : ℂ) (ξ : ℝ) : ℂ := (s - 1) * Complex.exp (-ξ) + (Complex.exp (-s * ξ) - Complex.exp (-ξ)) / ξ

def majorant (T ξ : ℝ) : ℝ := (Ioc 0 1).indicator (fun x => (x + T⁻¹)⁻¹) ξ + Real.exp (-(1 / 2) * ξ)

variable {s : ℂ} {T ξ : ℝ}

theorem norm_numerator_le_near (hT : ‖s - 1‖ ≤ T) (hξ : 0 < ξ) (h : T * ξ ≤ 1) : ‖numerator s ξ‖ ≤ T ^ 2 * ξ := by
  have h0 : (ξ : ℂ) ≠ 0 := by exact_mod_cast hξ.ne'
  have hz : ‖-(s - 1) * ξ‖ ≤ T * ξ := by
    rw [norm_mul, norm_neg, Complex.norm_of_nonneg hξ.le]
    gcongr
  have he : numerator s ξ = Complex.exp (-ξ) * (Complex.exp (-(s - 1) * ξ) - 1 - -(s - 1) * ξ) / ξ := by
    rw [numerator, show -s * ξ = -ξ + -(s - 1) * ξ by ring, Complex.exp_add]
    field_simp
    ring
  have h1 : ‖Complex.exp (-ξ)‖ ≤ 1 := by simp [Complex.norm_exp, hξ.le]
  have h2 := (Complex.norm_exp_sub_one_sub_id_le (hz.trans h)).trans (pow_le_pow_left₀ (norm_nonneg _) hz 2)
  rw [he, norm_div, norm_mul, Complex.norm_of_nonneg hξ.le, div_le_iff₀ hξ]
  exact (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one).trans_eq (by ring)

theorem norm_numerator_le_far (hs : 1 / 2 ≤ s.re) (hT : ‖s - 1‖ ≤ T) (hξ : 0 < ξ) (h : 1 ≤ T * ξ) :
    ‖numerator s ξ‖ ≤ 3 * T * Real.exp (-(1 / 2) * ξ) := by
  have h1 : ‖Complex.exp (-ξ)‖ ≤ Real.exp (-(1 / 2) * ξ) := by
    rw [Complex.norm_exp, Real.exp_le_exp, Complex.neg_re, Complex.ofReal_re]
    linarith
  have h2 : ‖Complex.exp (-s * ξ)‖ ≤ Real.exp (-(1 / 2) * ξ) := by
    rw [Complex.norm_exp, Real.exp_le_exp, Complex.re_mul_ofReal, Complex.neg_re]
    gcongr
  have h3 : ‖(Complex.exp (-s * ξ) - Complex.exp (-ξ)) / ξ‖ ≤ 2 * T * Real.exp (-(1 / 2) * ξ) := by
    rw [norm_div, Complex.norm_of_nonneg hξ.le, div_le_iff₀ hξ]
    nlinarith [norm_sub_le_of_le h2 h1, Real.exp_pos (-(1 / 2) * ξ)]
  exact (norm_add_le_of_le (norm_mul_le_of_le hT h1) h3).trans_eq (by ring)

theorem le_norm_denominator (hξ : 0 < ξ) : min ξ 1 / 2 ≤ ‖1 - Complex.exp (-2 * ξ)‖ := by
  have h1 : ‖Complex.exp (-2 * ξ)‖ ≤ 1 / (2 * ξ + 1) := by
    rw [Complex.norm_exp, show (-2 * (ξ : ℂ)).re = -(2 * ξ) by simp, Real.exp_neg, one_div]
    exact inv_anti₀ (by positivity) (Real.add_one_le_exp _)
  have h2 : 1 / (2 * ξ + 1) ≤ 1 - min ξ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [min_le_left ξ 1, min_le_right ξ 1]
  linarith [norm_sub_norm_le 1 (Complex.exp (-2 * ξ)), norm_one (α := ℂ)]

theorem norm_kernel_le (hs : 1 / 2 ≤ s.re) (hT : ‖s - 1‖ ≤ T) (hT1 : 1 ≤ T) (hξ : 0 < ξ) :
    ‖numerator s ξ / (1 - Complex.exp (-2 * ξ))‖ ≤ 12 * T * majorant T ξ := by
  have hT0 : 0 < T := by linarith
  have he := Real.exp_pos (-(1 / 2) * ξ)
  rw [norm_div, majorant]
  refine (div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) (le_norm_denominator hξ)).trans ?_
  rcases le_or_gt ξ 1 with h1 | h1
  · rw [min_eq_left h1, indicator_of_mem (show ξ ∈ Ioc 0 1 from ⟨hξ, h1⟩), mul_add]
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    rw [show 12 * T * (ξ + T⁻¹)⁻¹ = 12 * T ^ 2 / (T * ξ + 1) by field_simp, div_le_div_iff₀ (by positivity) (by positivity)]
    rcases le_total (T * ξ) 1 with h | h
    · nlinarith [norm_numerator_le_near hT hξ h, norm_nonneg (numerator s ξ)]
    · have : ‖numerator s ξ‖ ≤ 3 * T := (norm_numerator_le_far hs hT hξ h).trans
        (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 (by linarith)))
      exact (mul_le_mul this (show T * ξ + 1 ≤ 2 * (T * ξ) by linarith) (by positivity) (by positivity)).trans_eq (by ring)
  · rw [min_eq_right h1.le, indicator_of_notMem fun h : ξ ∈ Ioc 0 1 => h1.not_ge h.2]
    linarith [norm_numerator_le_far hs hT hξ (one_le_mul_of_one_le_of_one_le hT1 h1.le), mul_pos hT0 he]

theorem integral_majorant (hT : 0 < T) :
    IntegrableOn (majorant T) (Ioi 0) ∧ ∫ ξ in Ioi 0, majorant T ξ = Real.log (T + 1) + 2 := by
  have hc : ContinuousOn (fun x : ℝ => (x + T⁻¹)⁻¹) (Icc 0 1) :=
    ContinuousOn.inv₀ (by fun_prop) fun x ⟨hx, _⟩ => by positivity
  have h1 : IntegrableOn ((Ioc 0 1).indicator fun x : ℝ => (x + T⁻¹)⁻¹) (Ioi 0) :=
    ((hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self).integrable_indicator measurableSet_Ioc).integrableOn
  have h2 := exp_neg_integrableOn_Ioi 0 (one_half_pos (α := ℝ))
  refine ⟨h1.add h2, ?_⟩
  unfold majorant
  rw [integral_add h1 h2, setIntegral_indicator measurableSet_Ioc, inter_eq_right.2 Ioc_subset_Ioi_self,
    ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_comp_add_right (fun x : ℝ => x⁻¹),
    integral_inv_of_pos (by positivity) (by positivity), integral_exp_mul_Ioi (by norm_num)]
  simp [add_mul, hT.ne']

end BinetFormula

open BinetFormula in
theorem infinity_bound : St_infinity_bound := by
  intro a B _ ha
  have hB : 0 ≤ B := (norm_nonneg _).trans (ha 0)
  refine ⟨60 * B, fun s hs => ?_⟩
  obtain ⟨hi, hv⟩ := integral_majorant (T := ‖s‖ + 1) (by positivity)
  refine (norm_integral_le_of_norm_le ((hi.const_mul (12 * (‖s‖ + 1))).const_mul B) ?_).trans ?_
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun ξ hξ => ?_
    rw [mul_div_assoc]
    exact norm_mul_le_of_le (ha ξ) (norm_kernel_le hs (by simpa using norm_sub_le s 1) (by simp) hξ)
  · have hl : 1 / 2 ≤ Real.log (2 + ‖s‖) := by
      linarith [Real.log_two_gt_d9, Real.log_le_log two_pos (show 2 ≤ 2 + ‖s‖ by simp)]
    rw [integral_const_mul, integral_const_mul, hv, show ‖s‖ + 1 + 1 = 2 + ‖s‖ by ring]
    calc _ ≤ B * (12 * (2 + ‖s‖) * (5 * Real.log (2 + ‖s‖))) := by gcongr B * (12 * ?_ * ?_) <;> linarith
      _ = _ := by ring

end MainClauses.IntegralRep

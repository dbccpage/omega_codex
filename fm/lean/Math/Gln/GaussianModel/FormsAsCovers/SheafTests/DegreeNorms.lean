import Gln.GaussianModel.FormsAsCovers.SheafTests.DivisorPolynomialAction
import Gln.GaussianModel.FormsAsCovers.SheafTests.Basic

noncomputable section
namespace FormsAsCovers.Tests
open Grand.GradedComplexes
open MvPolynomial (X C aeval)
variable {P : Type} {T : Sheaves P} {Q Q' : T.Ob → Prop} {M : T.Ob} {χ χ' : T.Ob → ℝ} {u v D : P → ℝ} {R a b c : ℝ} {x y : T.Ring} {ζ : Poly P}

theorem eq_zero_of_bounded (h : ∀ n : ℕ, |n * a| ≤ b) : a = 0 := by
  by_contra z
  obtain ⟨n, l⟩ := exists_lt_nsmul (abs_pos.2 z) b
  exact (h n).not_gt (by simpa using l)

namespace Sheaves

@[simp] theorem act_single (u : T.Div) : T.act (.single u c) χ M = c * χ (T.twist u M) := by simp [act]
theorem act_shift (h : u ∈ T.Div) : T.act (T.shift u) χ M = χ (T.twist u M) := by simp [shift, h]
theorem op_apply : T.op ζ = T.act (aeval T.log ζ) := rfl
theorem op_X : T.op (X u) = T.act (T.log u) := by simp [op_apply]
theorem op_mul {ξ} : T.op (ζ * ξ) χ = T.op ζ (T.op ξ χ) := by simp
@[simp] theorem op_C : T.op (C c) χ = c • χ := by simp
theorem shift_add (h : u ∈ T.Div) (k : v ∈ T.Div) : T.shift (u + v) = T.shift u * T.shift v := by simp [shift, h, k, add_mem h k]

theorem IsThick.act_congr (q : T.IsThick Q) (e : ∀ N, Q N → χ N = χ' N) (x) (m : Q M) : T.act x χ M = T.act x χ' M := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y a b => simp [a, b]
  | single u r => simp [e _ (q.twist _ m)]

theorem IsThick.op_congr (q : T.IsThick Q) (e : ∀ N, Q N → χ N = χ' N) (ζ) (m : Q M) : T.op ζ χ M = T.op ζ χ' M := q.act_congr e _ m

theorem IsThick.additive_act (q : T.IsThick Q) (h : T.Additive Q χ) (x) : T.Additive Q (T.act x χ) := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simpa using h.smul 0
  | add x y a b => simpa using a.add b
  | single u r => intro A B C e a b c; simp [h (T.ext_twist u e) (q.twist _ a) (q.twist _ b) (q.twist _ c), mul_add]

theorem IsThick.additive_op (q : T.IsThick Q) (h : T.Additive Q χ) (ζ) : T.Additive Q (T.op ζ χ) := q.additive_act h _

theorem IsThick.act_cone (q : T.IsThick Q) (h : T.Additive Q χ) (e : T.Eff D) (m : Q M) : T.act (1 - T.shift (-D)) χ M = χ (T.cone D M) := by
  simp [act_shift (neg_mem e.1), h (T.ext_cone e M) (q.twist _ m) m (q.cone e m)]

def NormLE (T : Sheaves P) (x : T.Ring) (a : ℝ) : Prop := ∀ ⦃Q c χ⦄, T.IsThick Q → T.IsTest Q c χ → T.IsTest Q (a * c) (T.act x χ)

theorem NormLE.mono (h : T.NormLE x a) (l : a ≤ b) : T.NormLE x b := fun _ _ _ q t => (h q t).of_le (mul_le_mul_of_nonneg_right l t.2)
theorem NormLE.add (h : T.NormLE x a) (k : T.NormLE y b) : T.NormLE (x + y) (a + b) := fun _ _ _ q t => by simpa [add_mul] using (h q t).add (k q t)
theorem NormLE.mul (h : T.NormLE x a) (k : T.NormLE y b) : T.NormLE (x * y) (a * b) := fun _ _ _ q t => by simpa [mul_assoc] using h q (k q t)
theorem normLE_const (c : ℝ) : T.NormLE (algebraMap ℝ _ c) |c| := fun _ _ _ _ t => by rw [AlgHom.commutes]; exact t.smul c

theorem normLE_shift (l : 1 ≤ R) (d : T.Dom R u) : T.NormLE (T.shift u) (T.cost R) := fun Q c χ q t =>
  ⟨q.additive_act t.1 _, mul_nonneg (cost_cut_constant_pos l).le t.2, fun {M} m => by
    rw [act_shift d.div]; nlinarith [t.le (q.twist u m), d.mass_le l M, t.2]⟩

theorem exists_normLE (x : T.Ring) : ∃ a, T.NormLE x a := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0, by simpa using normLE_const (T := T) 0⟩
  | add x y a b => exact ⟨_, a.choose_spec.add b.choose_spec⟩
  | single u r =>
    obtain ⟨R, l, d⟩ := exists_dom u.2
    exact ⟨|r| * T.cost R, by simpa [shift] using (normLE_const r).mul (normLE_shift l d)⟩

theorem IsThick.exists_act (q : T.IsThick Q) (t : T.IsTest Q c χ) (x) : ∃ a, T.IsTest Q a (T.act x χ) := ⟨_, (exists_normLE x).choose_spec q t⟩
theorem IsThick.exists_op (q : T.IsThick Q) (t : T.IsTest Q c χ) (ζ) : ∃ a, T.IsTest Q a (T.op ζ χ) := q.exists_act t _

theorem exists_power (L : Polynomial ℝ) :
    ∃ n : ℕ, ∀ {P} {T : Sheaves P} {x a}, 2 ≤ a → T.NormLE x a → T.NormLE (Polynomial.aeval x L) (a ^ n) := by
  induction L using Polynomial.induction_on with
  | C r =>
    obtain ⟨n, h⟩ := pow_unbounded_of_one_lt |r| one_lt_two
    exact ⟨n, fun l _ => by rw [Polynomial.aeval_C]; exact (normLE_const r).mono (h.le.trans (by gcongr))⟩
  | add p q h k =>
    obtain ⟨⟨n, h⟩, m, k⟩ := And.intro h k
    refine ⟨n + m + 1, fun {P T x a} l e => ?_⟩
    have o : 1 ≤ a := by linarith
    rw [map_add, pow_succ]
    exact ((h l e).add (k l e)).mono (by
      nlinarith [pow_le_pow_right₀ o (n.le_add_right m), pow_le_pow_right₀ o (m.le_add_left n), one_le_pow₀ (n := n + m) o])
  | monomial j r h =>
    obtain ⟨n, h⟩ := h
    exact ⟨n + 1, fun l e => by rw [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X]; exact (h l e).mul e⟩

def price (T : Sheaves P) (R : ℝ) : ℝ := T.cost R ^ ((exists_power ((exists_logPoly (2 * T.C)).choose.comp (1 - .X))).choose + 2)

theorem price_exists_degreeNormBound_eq_pow (C : ℕ) : ∃ n : ℕ, ∀ {P} (T : Sheaves P), T.C = C → ∀ R, T.price R = (2 * R) ^ n :=
  ⟨C * ((exists_power ((exists_logPoly (2 * C)).choose.comp (1 - .X))).choose + 2), by rintro P T rfl R; exact (pow_mul ..).symm⟩

theorem cost_price_sheavesConstant_sq_le_normConstant (l : 1 ≤ R) : T.cost R ^ 2 ≤ T.price R := pow_le_pow_right₀ (one_le_two.trans (cost_two_le_sheavesConstant l)) (by simp)
theorem cost_price_sheavesConstant_le_normConstant (l : 1 ≤ R) : T.cost R ≤ T.price R := le_self_pow₀ (one_le_two.trans (cost_two_le_sheavesConstant l)) (by simp)
theorem price_two_le_normConstant (l : 1 ≤ R) : 2 ≤ T.price R := (cost_two_le_sheavesConstant l).trans (cost_price_sheavesConstant_le_normConstant l)
theorem price_degreeNormBound_pos (l : 1 ≤ R) : 0 < T.price R := two_pos.trans_le (price_two_le_normConstant l)

theorem normLE_todd_log (l : 1 ≤ R) (d : T.Dom R u) : T.NormLE (T.todd u) (T.price R) ∧ T.NormLE (T.log u) (T.price R) := by
  have s := normLE_shift l d.neg
  have two := cost_two_le_sheavesConstant (T := T) l
  have h := (exists_power ((exists_logPoly (2 * T.C)).choose.comp (1 - .X))).choose_spec two s
  unfold price
  generalize (exists_power _).choose = n at h
  replace h : T.NormLE (T.todd u) (T.cost R ^ n) := by simpa [Polynomial.aeval_comp, todd] using h
  have k : T.NormLE (1 - T.shift (-u)) (1 + T.cost R) := by
    simpa only [map_neg, map_one, abs_neg, abs_one, one_mul, neg_mul, sub_eq_add_neg] using (normLE_const 1).add ((normLE_const (-1)).mul s)
  refine ⟨h.mono (pow_le_pow_right₀ (by linarith) (by simp)), (k.mul h).mono ?_⟩
  rw [pow_add, mul_comm]; gcongr; nlinarith

theorem IsThick.isTest_X (q : T.IsThick Q) (t : T.IsTest Q c χ) (l : 1 ≤ R) (d : T.Dom R u) : T.IsTest Q (T.price R * c) (T.op (X u) χ) := by
  rw [op_X]; exact (normLE_todd_log l d).2 q t

def triv (T : Sheaves P) : Ideal T.Ring := .span ((fun u => (1 - T.shift (-u)) ^ T.C) '' T.Nef)

theorem IsThick.act_triv (q : T.IsThick Q) (k : x ∈ T.triv) (h : T.Additive Q χ) (m : Q M) : T.act x χ M = 0 := by
  induction k using Submodule.span_induction generalizing χ with
  | zero => simp
  | add x y _ _ a b => simp [a h, b h]
  | smul y x _ a => simpa [mul_comm y] using a (q.additive_act h y)
  | mem x k =>
    obtain ⟨u, hu, rfl⟩ := k
    obtain ⟨N, rfl, z, e⟩ := T.koszul hu M
    have n (j : ℕ) : Q (N j) := j.rec m fun j m => q.ext₃ (e j) (q.twist _ m) m
    suffices ∀ j, T.act ((1 - T.shift (-u)) ^ j) χ (N 0) = χ (N j) from (this _).trans (h.zero (n _) z)
    intro j
    induction j generalizing χ with
    | zero => simp
    | succ j i =>
      rw [pow_succ, map_mul, Module.End.mul_apply, i (q.additive_act h _)]
      simp [act_shift (neg_mem (mem_div hu)), h (e j) (q.twist _ (n _)) (n _) (n _)]

theorem shift_zero : T.shift 0 = 1 := by simp [shift]; rfl

theorem pow_mem_triv (u) : (1 - T.shift u) ^ (2 * T.C) ∈ T.triv := by
  by_cases h : u ∈ T.Div
  · obtain ⟨v, a, b⟩ := mem_span_cone.1 h
    have e : 1 - T.shift u = (1 - T.shift (-v)) + -T.shift u * (1 - T.shift (-(v + u))) := by
      have := shift_add h (neg_mem (mem_div b))
      rw [show u + -(v + u) = -v by abel] at this
      linear_combination this
    rw [e]
    exact Ideal.add_pow_mem_of_pow_mem_of_le _ (m := T.C) (n := T.C) (Ideal.subset_span ⟨v, a, rfl⟩)
      (by rw [mul_pow]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨_, b, rfl⟩)) (by omega)
  · simp [shift, h, Nat.one_le_iff_ne_zero.1 T.one_le]

theorem log_add (h : u ∈ T.Div) (k : v ∈ T.Div) : T.log (u + v) - (T.log u + T.log v) ∈ T.triv := by
  let f := Ideal.Quotient.mkₐ ℝ T.triv
  have n (u) : (1 - f (T.shift u)) ^ (2 * T.C) = 0 := by simpa [f] using Ideal.Quotient.eq_zero_iff_mem.2 (pow_mem_triv (T := T) u)
  have e (u) : f (T.log u) = -nilLog (f (T.shift (-u))) := by
    have := (exists_logPoly (2 * T.C)).choose_spec _ _ (n (-u))
    rw [sub_sub_cancel] at this
    rw [this, neg_neg, log, todd, map_mul, ← Polynomial.aeval_algHom_apply, map_sub, map_one]
  have m (u) : IsNilpotent (f (T.shift u) - 1) := by simpa using IsNilpotent.neg ⟨_, n u⟩
  refine Ideal.Quotient.eq.1 (show f _ = f _ from ?_)
  rw [map_add, e, e, e, neg_add, shift_add (neg_mem h) (neg_mem k), map_mul, nilLog_mul (m _) (m _), neg_add]

namespace IsThick
variable (q : T.IsThick Q)

def kernel : Ideal T.Ring where
  carrier := {x | ∀ ⦃c χ⦄, T.IsTest Q c χ → ∀ ⦃M⦄, Q M → T.act x χ M = 0}
  zero_mem' := by simp
  add_mem' a b _ _ t _ m := by simp [a t m, b t m]
  smul_mem' y x a _ _ t _ m := by simpa [mul_comm y] using a (q.exists_act t y).choose_spec m

def null : Ideal (Poly P) := q.kernel.comap (aeval T.log)

theorem mem_null : ζ ∈ q.null ↔ ∀ ⦃c χ⦄, T.IsTest Q c χ → ∀ ⦃M⦄, Q M → T.op ζ χ M = 0 := .rfl
theorem triv_le : T.triv ≤ q.kernel := fun _ k _ _ t _ => q.act_triv k t.1

include q

theorem op_X_add (t : T.Additive Q χ) (m : Q M) (h : u ∈ T.Div) (k : v ∈ T.Div) : T.op (X (u + v)) χ M = T.op (X u) χ M + T.op (X v) χ M := by
  simpa [op_X, sub_eq_zero] using q.act_triv (log_add h k) t m

theorem op_X_smul (t : T.IsTest Q c χ) (m : Q M) (h : u ∈ T.Div) (a : ℝ) : T.op (X (a • u)) χ M = a * T.op (X u) χ M := by
  obtain ⟨R, l, d⟩ := exists_dom h
  let f : ℝ →+ ℝ := .mk' (fun a => T.op (X (a • u)) χ M - a * T.op (X u) χ M) fun a b => by
    rw [add_smul, q.op_X_add t.1 m (T.Div.smul_mem a h) (T.Div.smul_mem b h)]; ring
  refine sub_eq_zero.1 (eq_zero_of_bounded (a := f a) (b := T.price R * c * T.mass M + |T.op (X u) χ M|) fun n => ?_)
  have s : |Int.fract (n * a)| ≤ 1 := by rw [Int.abs_fract]; exact (Int.fract_lt_one _).le
  have e : n * f a = f (Int.fract (n * a)) := by
    rw [Int.fract, map_sub, ← zsmul_one, map_zsmul, show f 1 = 0 by simp [f], smul_zero, sub_zero, ← nsmul_eq_mul n a, map_nsmul, nsmul_eq_mul]
  rw [e]
  exact (abs_sub _ _).trans (add_le_add ((q.isTest_X t l (by simpa only [one_mul] using d.smul s)).le m) (by grw [abs_mul, s, one_mul]))

theorem isTest_smul (t : T.IsTest Q c χ) (l : 1 ≤ R) (d : T.Dom R u) (a : ℝ) : T.IsTest Q (|a| * (T.price R * c)) (T.op (X (a • u)) χ) :=
  have h := (q.isTest_X t l d).smul a
  ⟨q.additive_op t.1 _, h.2, fun m => by rw [q.op_X_smul t m d.div a]; exact h.le m⟩

theorem X_mem (h : u ∈ T.Div) (b : ∀ M, Q M → ∃ b, ∀ n : ℕ, T.mass (T.twist (n • -u) M) ≤ b) : X u ∈ q.null := by
  suffices ∀ j, (1 - T.shift (-u)) * (1 - T.shift (-u)) ^ j ∈ q.kernel → 1 - T.shift (-u) ∈ q.kernel by
    simpa [null, log] using Ideal.mul_mem_right (T.todd u) _ (this _ (Ideal.mul_mem_left _ _ (q.triv_le (pow_mem_triv _))))
  refine Nat.rec (by simp) fun j i k => i fun c χ t M m => ?_
  obtain ⟨⟨a, s⟩, b, hb⟩ := And.intro (q.exists_act t ((1 - T.shift (-u)) ^ j)) (b M m)
  replace k := k t
  simp only [pow_succ', map_mul, Module.End.mul_apply] at k ⊢
  generalize T.act ((1 - T.shift (-u)) ^ j) χ = g at *
  simp only [map_sub, map_one, LinearMap.sub_apply, Module.End.one_apply, Pi.sub_apply, act_shift (neg_mem h)] at k ⊢
  have e (n : ℕ) : ∀ M, Q M → n * (g M - g (T.twist (-u) M)) = g M - g (T.twist (n • -u) M) := by
    induction n with
    | zero => simp [T.twist_zero]
    | succ n i =>
      intro M m
      rw [succ_nsmul, T.twist_add (nsmul_mem (neg_mem h) n) (neg_mem h), Nat.cast_succ]
      linear_combination i _ (q.twist (-u) m) + n * k m
  exact eq_zero_of_bounded (b := |g M| + a * b) fun n => by have := s.2; grw [e n M m, abs_sub, s.le (q.twist _ m), hb]

theorem op_X_mul (e : T.Eff D) (t : T.IsTest Q c χ) (m : Q M) (z : ∀ c χ, T.IsTest Q c χ → T.op ζ χ (T.cone D M) = 0) : T.op (X D * ζ) χ M = 0 := by
  obtain ⟨a, s⟩ := q.exists_act t (T.todd D)
  rw [← z a _ s, ← q.act_cone (q.additive_op s.1 ζ) e m, op_apply, map_mul, MvPolynomial.aeval_X, log, mul_right_comm]
  simp only [map_mul, Module.End.mul_apply, op_apply]

end IsThick
end Sheaves
end FormsAsCovers.Tests

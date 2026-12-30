import Gln.Results.AllFields.ZerosAndPoles.Statement
import Gln.Results.AllFields.ZerosAndPoles.MeromorphicOrders
import Gln.Results.Clauses.LFunctions.Growth.Main

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Complex
open scoped Classical

noncomputable section
namespace MainClauses.ArithmeticGeometry.Rest.ZerosAndPoles
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory MainClauses.ArithmeticGeometry.Growth
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF Isob dualI)

variable {k : Fld} [NumberField k] {A B : Isob k} {Ξ Ξ' f f' Λ Λ' : ℂ → ℂ} {s z : ℂ} {x : ℝ}

theorem half (A : Isob k) : ∃ c : ℝ, ∀ s : ℂ, c < s.re → ∀ x ∈ exponents A, 1 - x < s.re := by
  obtain ⟨c, h⟩ := ((exponents_main k).2 A).1.bddBelow
  exact ⟨1 - c, fun s a x m => by have := h m; linarith⟩

theorem power_mem (m : normPower k z ∈ A) : z.re ∈ exponents A :=
  ⟨normPower k (z.im * I), MainClauses.ArithmeticGeometry.LFunctionPoles.twist_unitary (π := AutomorphicTensorProduct.cf (Hecke.one k).cusp one_pos) MainClauses.ArithmeticGeometry.LFunctionPoles.one_unitary _, by
    rwa [normPower, MainClauses.ArithmeticGeometry.LFunctionPoles.twist_twist, add_comm, re_add_im]⟩

theorem one_exponent {π : CF k} {y : ℝ} (a : x ∈ exponents {π}) (b : y ∈ exponents {π}) : x = y := by
  obtain ⟨c, h⟩ := (exponents_main k).1 π
  rw [h] at a b
  exact a.trans b.symm

theorem polesAt_eq (A : Isob k) (s) : polesAt A s = (allPoles A).count s + (allPoles A).count (s - 1) := by rw [count_allPoles, count_allPoles, neg_sub, polesAt]

theorem polesAt_pos (h : 0 < polesAt A s) : -s.re ∈ exponents A ∨ 1 - s.re ∈ exponents A :=
  (Nat.add_pos_iff_pos_or_pos.1 (show 0 < A.count (normPower k (-s)) + A.count (normPower k (1 - s)) from h)).imp (fun a => by simpa only [neg_re] using power_mem (Multiset.count_pos.1 a)) fun a => by
    simpa only [sub_re, one_re] using power_mem (Multiset.count_pos.1 a)

theorem ne_zero (h : ∀ x ∈ exponents A, 1 - x < s.re) : ((allPoles A).map (s - ·)).prod ≠ 0 ∧ ((allPoles A).map (s - 1 - ·)).prod ≠ 0 := by
  have a (z) (m : z ∈ allPoles A) : 1 + z.re < s.re := by
    have := h _ (power_mem (Multiset.count_pos.1 (count_allPoles A z ▸ Multiset.count_pos.2 m)))
    rwa [neg_re, sub_neg_eq_add] at this
  constructor <;> refine Multiset.prod_ne_zero fun m => ?_ <;> obtain ⟨z, m, e⟩ := Multiset.mem_map.1 m <;> have := a z m <;> have := congrArg re e <;>
    simp only [sub_re, one_re, zero_re] at this <;> linarith

theorem xi_ne (a : IsContinuation A Ξ f) (h : ∀ x ∈ exponents A, 1 - x < s.re) : Ξ s ≠ 0 := fun e => by
  obtain ⟨x, m, e⟩ := a.zeros s e
  have := h x m
  linarith

theorem xi_ne' (a : IsContinuation A Ξ f) : Ξ ≠ 0 := fun e => by
  obtain ⟨c, h⟩ := half A
  exact xi_ne a (h (c + 1 : ℝ) (by simp)) (congrFun e _)

theorem unique (a : IsContinuation A Ξ f) (b : IsContinuation A Ξ' f') : Ξ' = Ξ ∧ f' = f := by
  obtain ⟨c, h⟩ := half A
  obtain rfl : f' = f := Two.half b.finite.1 a.finite.1 c fun s hs =>
    (div_left_inj' (ne_zero (h s hs)).2).1 ((b.product s (h s hs)).2.unique (a.product s (h s hs)).2)
  exact ⟨Two.half b.complete.1 a.complete.1 c fun s hs => mul_right_cancel₀ (a.product s (h s hs)).1 ((b.gamma s).trans (a.gamma s).symm), rfl⟩

theorem add (a : IsContinuation A Ξ f) (b : IsContinuation B Ξ' f') : IsContinuation (A + B) (Ξ * Ξ') (f * f') := by
  by_cases h : A = 0
  · subst h
    obtain ⟨rfl, rfl⟩ := unique .zero a
    rwa [zero_add, one_mul, one_mul]
  · exact a.add b h

theorem complete (a : IsContinuation A Ξ f) : IsComplete A fun s => Ξ s / ((allPoles A).map fun z => (s - z) * (s - 1 - z)).prod := by
  refine ⟨fun s => (a.complete.1.analyticAt s).meromorphicAt.fun_div (order_polar _ s).1.meromorphicAt, fun s h => ⟨(a.product s h).1, ?_⟩⟩
  convert (a.product s h).2 using 1
  rw [div_mul_eq_mul_div, a.gamma, Multiset.prod_map_mul, mul_comm (f s), mul_div_mul_left _ _ (ne_zero h).1]

theorem Continues.order {L G H} (a : Continues (k := k) L G H Λ) (b : Continues L G H Λ') {c : ℝ} (h : ∀ s : ℂ, c < s.re → s ∈ H) (s) :
    meromorphicOrderAt Λ s = meromorphicOrderAt Λ' s :=
  order_congr a.1 b.1 c (fun s hs => mul_right_cancel₀ (a.2 s (h s hs)).1 ((a.2 s (h s hs)).2.unique (b.2 s (h s hs)).2)) s

def xi (A : Isob k) : ℂ → ℂ := (result.2.2.1 k A).1.choose
theorem xi_spec (A : Isob k) : ∃ f, IsContinuation A (xi A) f := (result.2.2.1 k A).1.choose_spec.imp fun _ ⟨_, _, h⟩ => h.1
theorem xi_eq (a : IsContinuation A Ξ f) : Ξ = xi A := (xi_spec A).elim fun _ b => (unique b a).1
def xiOrder (A : Isob k) (s : ℂ) : ℕ := analyticOrderNatAt (xi A) s
def ord (A : Isob k) (s : ℂ) : ℤ := xiOrder A s - polesAt A s

theorem meromorphicOrderAt_xi_eq_nul (A : Isob k) (s) : meromorphicOrderAt (xi A) s = (xiOrder A s : ℤ) ∧ (xiOrder A s = 0 ↔ xi A s ≠ 0) := (xi_spec A).elim fun _ a => order_entire a.complete.1 (xi_ne' a) s

theorem mem_exponents_of_nul_ne_zero (h : xiOrder A s ≠ 0) : 1 / 2 - s.re ∈ exponents A := by
  obtain ⟨_, a⟩ := xi_spec A
  obtain ⟨x, m, e⟩ := a.zeros s (not_not.1 (mt (meromorphicOrderAt_xi_eq_nul A s).2.2 h))
  rwa [e, sub_sub_cancel]

theorem order_eq (h : IsComplete A Λ) (s) : meromorphicOrderAt Λ s = ord A s := by
  obtain ⟨_, a⟩ := xi_spec A
  obtain ⟨c, e⟩ := half A
  rw [h.order (complete a) e, fun_meromorphicOrderAt_div (a.complete.1.analyticAt s).meromorphicAt (order_polar _ s).1.meromorphicAt, (order_polar _ s).2, ← polesAt_eq]
  erw [(meromorphicOrderAt_xi_eq_nul A s).1]
  rfl

theorem xiOrder_add (A B : Isob k) (s) : xiOrder (A + B) s = xiOrder A s + xiOrder B s := by
  obtain ⟨_, a⟩ := xi_spec A
  obtain ⟨_, b⟩ := xi_spec B
  have := (meromorphicOrderAt_xi_eq_nul (A + B) s).1
  rw [← xi_eq (add a b), meromorphicOrderAt_mul (a.complete.1.analyticAt s).meromorphicAt (b.complete.1.analyticAt s).meromorphicAt, (meromorphicOrderAt_xi_eq_nul A s).1, (meromorphicOrderAt_xi_eq_nul B s).1] at this
  exact_mod_cast this.symm

theorem ord_add (A B : Isob k) (s) : ord (A + B) s = ord A s + ord B s := by
  simp only [ord, xiOrder_add, polesAt, Multiset.count_add]
  omega

theorem exponents_part {y : ℝ} (h : y ∈ exponents (part A x)) : y = x := by
  obtain ⟨π, u, m⟩ := h
  exact one_exponent ⟨π, u, Multiset.mem_singleton_self _⟩ (Multiset.mem_filter.1 m).2

theorem ord_part (A : Isob k) (s : ℂ) : ord (part A (1 / 2 - s.re)) s = xiOrder A s := by
  have a : polesAt (part A (1 / 2 - s.re)) s = 0 := by_contra fun h => (polesAt_pos (Nat.pos_of_ne_zero h)).elim (fun m => by have := exponents_part m; linarith)
    fun m => by have := exponents_part m; linarith
  have b : xiOrder (A.filter fun π => ¬1 / 2 - s.re ∈ exponents {π}) s = 0 := by_contra fun h => by
    obtain ⟨π, u, m⟩ := mem_exponents_of_nul_ne_zero h
    exact (Multiset.mem_filter.1 m).2 ⟨π, u, Multiset.mem_singleton_self _⟩
  have := xiOrder_add (part A (1 / 2 - s.re)) (A.filter fun π => ¬1 / 2 - s.re ∈ exponents {π}) s
  rw [part, Multiset.filter_add_not, b] at this
  rw [ord, a, this, part]
  simp

theorem infinite (Z : St_zeros) (h : x ∈ exponents A) : {s | s.re = 1 / 2 - x ∧ 0 < ord A s}.Infinite := by
  obtain ⟨_, a⟩ := xi_spec (part A x)
  have ne : part A x ≠ 0 := fun e => by
    obtain ⟨π, u, m⟩ := h
    have : normTwist x π ∈ part A x := Multiset.mem_filter.2 ⟨m, π, u, Multiset.mem_singleton_self _⟩
    rw [e] at this
    exact Multiset.notMem_zero _ this
  refine (((Z _ a.complete.1 (xi_ne' a) (a.complete.2.2.2 ne)).1 a.complete.2.1).diff
    ((allPoles A).finite_toSet.union ((allPoles A).map (· + 1)).finite_toSet)).mono fun s hs => ?_
  obtain ⟨e, n⟩ := hs
  have p : xiOrder (part A x) s ≠ 0 := fun c => (meromorphicOrderAt_xi_eq_nul _ s).2.1 c e
  obtain rfl := exponents_part (mem_exponents_of_nul_ne_zero p)
  have q : polesAt A s = 0 := by
    rw [polesAt_eq, Multiset.count_eq_zero.2 fun m => n (.inl m), Multiset.count_eq_zero.2 fun m => n (.inr (Multiset.mem_map.2 ⟨_, m, sub_add_cancel _ _⟩))]
  have := xiOrder_add (part A (1 / 2 - s.re)) (A.filter fun π => ¬1 / 2 - s.re ∈ exponents {π}) s
  rw [part, Multiset.filter_add_not, ← part] at this
  exact ⟨(sub_sub_cancel _ _).symm, by rw [ord]; omega⟩

theorem apart (h : ∀ x ∈ exponents A, x + 1 / 2 ∉ exponents A) (s) (p : 0 < polesAt A s) : ord A s = -polesAt A s := by
  have : xiOrder A s = 0 := by_contra fun n => (polesAt_pos p).elim (fun m => h _ m (by convert mem_exponents_of_nul_ne_zero n using 1; ring)) fun m => h _ (mem_exponents_of_nul_ne_zero n) (by convert m using 1; ring)
  simp [ord, this]

theorem ord_dual (A : Isob k) (s) : ord (dualI A) (1 - s) = ord A s := by
  obtain ⟨⟨_, _, _, _, a, b, e⟩, -, -, C, η, -, ne, eps⟩ := result.2.2.1 k A
  obtain rfl := xi_eq a
  obtain rfl := xi_eq b
  have c0 : (C : ℂ) ≠ 0 := fun c => by
    obtain ⟨y, h⟩ := half A
    refine xi_ne a (h (max y 1 + 1 : ℝ) (by simp [lt_add_of_le_of_pos])) ?_
    rw [e, eps, c, zero_cpow fun j => ?_, mul_zero, zero_mul]
    have : (1 / 2 - (max y 1 + 1) : ℝ) = 0 := ofReal_eq_zero.1 (by rw [← j]; push_cast; rfl)
    linarith [le_max_right y 1]
  have d : Differentiable ℂ fun s : ℂ => η * (C : ℂ) ^ (1 / 2 - s) := (Differentiable.const_cpow (by fun_prop) (.inl c0)).const_mul _
  have n : xiOrder (dualI A) (1 - s) = xiOrder A s := by
    have := (meromorphicOrderAt_xi_eq_nul A s).1
    rw [show xi A = (fun s : ℂ => η * (C : ℂ) ^ (1 / 2 - s)) * (xi (dualI A) ∘ fun s => 1 - s) from funext fun s => by rw [e, eps]; rfl,
      meromorphicOrderAt_mul_of_ne_zero (d.analyticAt s) (mul_ne_zero ne (cpow_ne_zero_iff.2 (.inl c0))),
      meromorphicOrderAt_comp_of_deriv_ne_zero (by fun_prop) (by simp), (meromorphicOrderAt_xi_eq_nul _ _).1] at this
    exact_mod_cast this
  rw [ord, ord, n, polesAt_eq, polesAt_eq, ((exponents_main k).2 A).2.2.2.2.2, ← neg_sub s 1, show -(s - 1) - 1 = -s by ring,
    Multiset.count_map_eq_count' _ _ neg_injective, Multiset.count_map_eq_count' _ _ neg_injective, add_comm]

theorem ord_twist (A : Isob k) (s) (x : ℝ) : ord (A.map (normTwist x)) s = ord A (s + x) := by
  obtain ⟨_, a⟩ := xi_spec A
  obtain ⟨Λ, a⟩ : ∃ Λ, IsComplete A Λ := ⟨_, complete a⟩
  have b : IsComplete (A.map (normTwist x)) (Λ ∘ fun s => s + x) := by
    refine ⟨fun s => (a.1 (s + x)).comp_analyticAt (g := fun s : ℂ => s + x) (by fun_prop), fun s h => ?_⟩
    have F := (Grand.shift_twist A x).factors s
    simp only [F.1, F.2.2.1]
    refine a.2 (s + x) fun y ⟨π, u, m⟩ => ?_
    have := h (y + x) ⟨π, u, by rw [ofReal_add, ← MainClauses.ArithmeticGeometry.LFunctionPoles.twist_twist]; exact Multiset.mem_map_of_mem _ m⟩
    rw [add_re, ofReal_re]
    linarith
  have := order_eq b s
  rw [meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt, order_eq a] at this
  exact_mod_cast this.symm

theorem isOrder (Z : St_zeros) : IsOrder (ord (k := k)) := by
  have one (s : ℂ) : ord {normPower k (1 - s)} s = -1 := by
    have p : polesAt {normPower k (1 - s)} s = 1 := by
      rw [polesAt, Multiset.count_singleton_self, Multiset.count_singleton, if_neg fun e => one_ne_zero (α := ℂ) (by linear_combination -MainClauses.ArithmeticGeometry.LFunctionPoles.power_inj e)]
    rw [apart (fun x a b => by have := one_exponent a b; linarith) s (by omega), p]
    rfl
  have back {A : Isob k} {x : ℝ} : (∃ s : ℂ, s.re = 1 / 2 - x ∧ 0 < ord A s) → x ∈ exponents A := fun ⟨s, e, p⟩ => by
    have := mem_exponents_of_nul_ne_zero (A := A) (s := s) (by rw [ord] at p; omega)
    rwa [e, sub_sub_cancel] at this
  refine ⟨fun A => ⟨(xi_spec A).elim fun _ a => ⟨_, complete a⟩, fun _ => order_eq⟩, fun A s => ?_, ord_dual, ord_twist, fun A s => ?_,
    fun A x => ⟨⟨infinite Z, fun h => back h.nonempty⟩, fun h => (infinite Z h).nonempty, back⟩, fun _ => apart, fun π => ?_, one⟩
  · induction A using Multiset.induction_on with
    | empty => simpa using ord_add (0 : Isob k) 0 s
    | cons π A ih => rw [Multiset.map_cons, Multiset.sum_cons, ← ih, ← ord_add, Multiset.singleton_add]
  · rw [ord_part]
    exact ⟨Int.natCast_nonneg _, rfl⟩
  · obtain ⟨x, e⟩ := (exponents_main k).1 π
    refine (infinite Z (e.ge rfl)).mono fun s h => ?_
    have := ord_add {π} {normPower k (1 - s)} s
    have := h.2
    show 0 ≤ ord ({π} + {normPower k (1 - s)}) s
    have := one s
    omega

theorem orders (Z : St_zeros) : Orders := fun k _ => ⟨⟨_, isOrder Z, fun o h => funext₂ fun A s => by
    obtain ⟨Λ, a⟩ := (h.order A).1
    exact_mod_cast ((h.order A).2 Λ a s).symm.trans (order_eq a s)⟩,
  fun _ _ _ a => ⟨complete a, fun ne => (Z _ a.complete.1 (xi_ne' a) (a.complete.2.2.2 ne)).2, fun _ _ => unique a, fun _ _ _ => add a⟩⟩

end MainClauses.ArithmeticGeometry.Rest.ZerosAndPoles

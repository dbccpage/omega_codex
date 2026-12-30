import Gln.Results.Clauses.EtaleCohomology.SmoothProper.EulerCharacteristicSteps
import Mathlib.LinearAlgebra.Lagrange

set_option autoImplicit false

noncomputable section

open Function Module Polynomial
open scoped Classical

namespace MainClauses.ArithmeticGeometry.Proper

namespace Trace

variable {K A B C : Type} [Field K] [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [Module K A] [Module K B] [Module K C]
  {a : End K A} {b : End K B} {c : End K C}

theorem trace_exact [Module.Finite K B] (i : A →ₗ[K] B) (p : B →ₗ[K] C) (inj : Injective i) (ex : Exact i p) (surj : Surjective p)
    (hi : ∀ x, i (a x) = b (i x)) (hp : ∀ x, p (b x) = c (p x)) : LinearMap.trace K B b = LinearMap.trace K A a + LinearMap.trace K C c := by
  have := Module.Finite.of_injective i inj
  have := Module.Finite.of_surjective p surj
  obtain ⟨r, hr⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 inj)
  obtain ⟨s, hs⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 surj)
  have hr' (x) : r (i x) = x := LinearMap.congr_fun hr x
  have hs' (x) : p (s x) = x := LinearMap.congr_fun hs x
  have e : b = (b ∘ₗ i) ∘ₗ r + (b ∘ₗ (s - i ∘ₗ r ∘ₗ s)) ∘ₗ p := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨y, hy⟩ := (ex (x - s (p x))).1 (by rw [map_sub, hs', sub_self])
    have h : r x - r (s (p x)) = y := by rw [← map_sub, ← hy, hr']
    change b x = b (i (r x)) + b (s (p x) - i (r (s (p x))))
    rw [← map_add, ← add_sub_assoc, add_sub_right_comm, ← map_sub, h, hy, sub_add_cancel]
  have e₁ : r ∘ₗ (b ∘ₗ i) = a := LinearMap.ext fun x => show r (b (i x)) = a x by rw [← hi, hr']
  have e₂ : p ∘ₗ (b ∘ₗ (s - i ∘ₗ r ∘ₗ s)) = c := LinearMap.ext fun x => show p (b (s x - i (r (s x)))) = c x by
    rw [hp, map_sub, hs', ex.apply_apply_eq_zero, sub_zero]
  rw [← e₁, ← e₂, LinearMap.trace_comp_comm' _ r, LinearMap.trace_comp_comm' _ p, ← map_add, ← e]

def tr (a : End K A) (W : Submodule K A) : K := if h : ∀ x ∈ W, a x ∈ W then LinearMap.trace K W (a.restrict h) else 0

theorem trace_eq [Module.Finite K A] (φ : A →ₗ[K] B) (h : ∀ x, φ (a x) = b (φ x)) :
    LinearMap.trace K A a = tr a (LinearMap.ker φ) + tr b (LinearMap.range φ) := by
  have h₁ : ∀ x ∈ LinearMap.ker φ, a x ∈ LinearMap.ker φ := fun x (hx : φ x = 0) => show φ (a x) = 0 by rw [h, hx, map_zero]
  have h₂ : ∀ x ∈ LinearMap.range φ, b x ∈ LinearMap.range φ := by
    rintro _ ⟨x, rfl⟩
    exact ⟨a x, h x⟩
  rw [tr, tr, dite_eq_left h₁, dite_eq_left h₂]
  exact trace_exact (LinearMap.ker φ).subtype φ.rangeRestrict Subtype.val_injective
    (LinearMap.exact_iff.2 ((LinearMap.ker_rangeRestrict φ).trans (Submodule.range_subtype _).symm)) φ.surjective_rangeRestrict (fun _ => rfl) fun x => Subtype.ext (h x)

theorem tr_zero (W : Submodule K A) [Subsingleton W] : tr a W = 0 := by
  rw [tr]
  split_ifs with h
  · rw [Subsingleton.elim (a.restrict h) 0, map_zero]
  · rfl

end Trace

open Trace in
theorem additive : St_Additive := fun G K _ A B C _ _ _ a b δ inj h N _ g => by
  have all (n : ℕ) : euler B n g = euler A n g + euler C n g + (-1) ^ n * tr ((A n).act g) (LinearMap.ker (a n)) := by
    induction n with
    | zero =>
      rw [LinearMap.ker_eq_bot.2 inj, tr_zero]
      simp [euler]
    | succ n ih =>
      obtain ⟨m₁, m₂, m₃, e₁, e₂, e₃⟩ := h n
      rw [euler, euler, euler] at ih ⊢
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, trace_eq _ (m₁ g), trace_eq _ (m₂ g), trace_eq _ (m₃ g),
        e₁.linearMap_ker_eq, e₂.linearMap_ker_eq, e₃.linearMap_ker_eq]
      ring
  rw [all, tr_zero, mul_zero, add_zero]

theorem separate : St_Separate := fun q n A B one size h i hi => by
  have poly (p : ℂ[X]) : ∑ j ∈ Finset.range n, (-1) ^ j * ((A j).map fun z => p.eval z).sum = ∑ j ∈ Finset.range n, (-1) ^ j * ((B j).map fun z => p.eval z).sum := by
    induction p using Polynomial.induction_on' with
    | add p r hp hr => simp only [eval_add, Multiset.sum_map_add, mul_add, Finset.sum_add_distrib, hp, hr]
    | monomial e c => simp only [eval_monomial, Multiset.sum_map_mul_left, mul_left_comm _ c, ← Finset.mul_sum, h e]
  refine Multiset.ext.2 fun α => ?_
  by_cases mem : α ∈ A i + B i
  swap
  · rw [Multiset.mem_add, not_or] at mem
    rw [Multiset.count_eq_zero.2 mem.1, Multiset.count_eq_zero.2 mem.2]
  let T := (Finset.range n).biUnion fun j => (A j + B j).toFinset
  have sub (j) (hj : j < n) (z) (hz : z ∈ A j + B j) : z ∈ T := Finset.mem_biUnion.2 ⟨j, Finset.mem_range.2 hj, Multiset.mem_toFinset.2 hz⟩
  have count (M : Multiset ℂ) (hM : ∀ z ∈ M, z ∈ T) : (M.map fun z => (Lagrange.basis T id α).eval z).sum = M.count α := by
    induction M using Multiset.induction_on with
    | empty => simp
    | cons z M ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, ih fun y hy => hM y (Multiset.mem_cons_of_mem hy), Multiset.count_cons, add_comm, Nat.cast_add]
      congr 1
      split_ifs with e
      · exact e ▸ (Lagrange.eval_basis_self (v := id) (Set.injOn_id _) (sub i hi α mem)).trans Nat.cast_one.symm
      · exact (Lagrange.eval_basis_of_ne (v := id) e (hM z (Multiset.mem_cons_self _ _))).trans Nat.cast_zero.symm
  have single (M : ℕ → Multiset ℂ) (hM : ∀ j, ∀ z ∈ M j, z ∈ A j + B j) :
      ∑ j ∈ Finset.range n, (-1) ^ j * ((M j).map fun z => (Lagrange.basis T id α).eval z).sum = (-1) ^ i * (M i).count α := by
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.2 hi) fun j hj ne => ?_, count _ fun z hz => sub i hi z (hM i z hz)]
    rw [Finset.mem_range] at hj
    rw [count _ fun z hz => sub j hj z (hM j z hz), Multiset.count_eq_zero.2 fun hz => ne ?_, Nat.cast_zero, mul_zero]
    exact pow_right_injective₀ (one_pos.trans one) one.ne' ((size j hj α (hM j α hz)).symm.trans (size i hi α mem))
  have := poly (Lagrange.basis T id α)
  rw [single A fun _ _ hz => Multiset.mem_add.2 (.inl hz), single B fun _ _ hz => Multiset.mem_add.2 (.inr hz)] at this
  exact Nat.cast_injective (mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) this)

end MainClauses.ArithmeticGeometry.Proper

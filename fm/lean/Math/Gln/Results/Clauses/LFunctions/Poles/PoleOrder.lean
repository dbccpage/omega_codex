import Gln.Reciprocity.LocalLanglands.FunctionalEquations.DeligneSerre

set_option autoImplicit false

open Complex

noncomputable section
namespace MainClauses.ArithmeticGeometry.LFunctionPoles
open LocalLanglandsTheory LocalLanglandsTheory.Two

def atOne (T : Multiset ℝ) (s : ℂ) : ℂ := (T.map fun τ : ℝ => s - 1 - τ * I).prod
def atZero (T : Multiset ℝ) (s : ℂ) : ℂ := (T.map fun τ : ℝ => s - τ * I).prod

theorem atOne_diff (T : Multiset ℝ) : Differentiable ℂ (atOne T) := differentiable_multiset_prod₂ T (fun τ s => s - 1 - τ * I) fun _ _ => by fun_prop
theorem atZero_diff (T : Multiset ℝ) : Differentiable ℂ (atZero T) := differentiable_multiset_prod₂ T (fun τ s => s - τ * I) fun _ _ => by fun_prop
theorem atOne_cons (τ : ℝ) (T : Multiset ℝ) (s : ℂ) : atOne (τ ::ₘ T) s = (s - 1 - τ * I) * atOne T s := by simp [atOne]
theorem atOne_add (T T' : Multiset ℝ) (s : ℂ) : atOne (T + T') s = atOne T s * atOne T' s := by simp [atOne]
theorem R_eq (T : Multiset ℝ) (s : ℂ) : R T s = atZero T s * atOne T s := Multiset.prod_map_mul
theorem atOne_ne (T : Multiset ℝ) {s : ℂ} (hs : 1 < s.re) : atOne T s ≠ 0 := right_ne_zero_of_mul (R_eq T s ▸ R_ne T hs)
theorem atZero_ne (T : Multiset ℝ) {s : ℂ} (hs : 0 < s.re) : atZero T s ≠ 0 := by
  refine Multiset.prod_ne_zero fun h0 => ?_
  obtain ⟨x, -, e⟩ := Multiset.mem_map.1 h0
  have := congrArg re e
  simp at this
  linarith
theorem G_ne' {μ : Multiset ℂ} (h : ∀ x ∈ μ, 0 ≤ x.re) {s : ℂ} (hs : 0 < s.re) : G μ s ≠ 0 := by
  refine Multiset.prod_ne_zero fun h0 => ?_
  obtain ⟨x, hx, e⟩ := Multiset.mem_map.1 h0
  have := h x hx
  exact Gammaℝ_ne_zero_of_re_pos (s := s + x) (by rw [add_re]; linarith) (inv_eq_zero.1 e)

theorem le_of_eq {u w : ℂ → ℂ} (du : Differentiable ℂ u) (dw : Differentiable ℂ w) (T T' : Multiset ℝ) (ne : ∀ τ ∈ T, u (1 + τ * I) ≠ 0)
    (e : ∀ s, u s * atOne T' s = w s * atOne T s) : T ≤ T' := by
  induction T using Multiset.induction_on generalizing T' with
  | empty => exact Multiset.zero_le _
  | cons τ T ih =>
    have h := e (1 + τ * I)
    rw [atOne_cons, show (1 + τ * I - 1 - τ * I : ℂ) = 0 by ring, zero_mul, mul_zero] at h
    obtain ⟨x, hx, z⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 ((mul_eq_zero.1 h).resolve_left (ne τ (Multiset.mem_cons_self _ _))))
    obtain rfl : τ = x := by
      have := congrArg im z
      simp at this
      linarith
    obtain ⟨T'', rfl⟩ := Multiset.exists_cons_of_mem hx
    refine Multiset.cons_le_cons _ (ih T'' (fun y hy => ne y (Multiset.mem_cons_of_mem hy)) (congrFun ?_))
    refine half (F := fun s => u s * atOne T'' s) (G := fun s => w s * atOne T s) (du.mul (atOne_diff _)) (dw.mul (atOne_diff _)) 1 fun s hs => ?_
    have n : s - 1 - τ * I ≠ 0 := left_ne_zero_of_mul (atOne_cons τ T s ▸ atOne_ne _ hs)
    have h := e s
    rw [atOne_cons, atOne_cons] at h
    exact mul_left_cancel₀ n (by linear_combination h)

variable {K : Type} [Field K] [NumberField K] {L : RamanujanSelberg.Pl K → ℂ → ℂ} {μ : Multiset ℂ} {T T' : Multiset ℝ} {C x : ℝ} {η : ℂ} {Λ f : ℂ → ℂ}

theorem cpow_ne (hC : 0 < C) (s : ℂ) : (C : ℂ) ^ s ≠ 0 := fun h => hC.ne' (ofReal_eq_zero.1 ((cpow_eq_zero_iff _ _).1 h).1)
theorem cpow_diff (hC : 0 < C) : Differentiable ℂ fun s : ℂ => (C : ℂ) ^ (s / 2) :=
  Differentiable.const_cpow (by fun_prop) (.inl (ofReal_ne_zero.2 hC.ne'))

theorem identity (c : Completes L μ T C η Λ) (df : Differentiable ℂ f)
    (h : ∀ s : ℂ, x < s.re → ∃ a, HasProd (fun v => (L v s)⁻¹) a ∧ f s = atOne T' s * a) (s : ℂ) :
    Λ s * G μ s * atOne T' s = f s * ((C : ℂ) ^ (s / 2) * atZero T s) * atOne T s := by
  obtain ⟨-, hC, -, dΛ, -, p⟩ := c
  refine congrFun (half (F := fun s => Λ s * G μ s * atOne T' s) (G := fun s => f s * ((C : ℂ) ^ (s / 2) * atZero T s) * atOne T s)
    ((dΛ.mul (G_diff μ)).mul (atOne_diff _)) ((df.mul ((cpow_diff hC).mul (atZero_diff _))).mul (atOne_diff _)) (max x 1) fun s hs => ?_) s
  have h1 : 1 < s.re := (le_max_right _ _).trans_lt hs
  obtain ⟨a, ha, e⟩ := h s ((le_max_left _ _).trans_lt hs)
  have e' : a = Λ s * G μ s / ((C : ℂ) ^ (s / 2) * R T s) := ha.unique (p s h1)
  rw [eq_div_iff (mul_ne_zero (cpow_ne hC _) (R_ne T h1)), R_eq] at e'
  show Λ s * G μ s * atOne T' s = f s * ((C : ℂ) ^ (s / 2) * atZero T s) * atOne T s
  rw [e, ← e']
  ring

theorem eq_poles (c : Completes L μ T C η Λ) (z : ∀ s, Λ s = 0 → s.re ≠ 1) (df : Differentiable ℂ f) (ne : ∀ τ ∈ T', f (1 + τ * I) ≠ 0)
    (h : ∀ s : ℂ, x < s.re → ∃ a, HasProd (fun v => (L v s)⁻¹) a ∧ f s = atOne T' s * a) : T = T' := by
  have d1 : Differentiable ℂ fun s => Λ s * G μ s := c.2.2.2.1.mul (G_diff μ)
  have d2 : Differentiable ℂ fun s => f s * ((C : ℂ) ^ (s / 2) * atZero T s) := df.mul ((cpow_diff c.2.1).mul (atZero_diff _))
  refine le_antisymm (le_of_eq d1 d2 T T' (fun τ _ => ?_) (identity c df h)) (le_of_eq d2 d1 T' T (fun τ m => ?_) fun s => (identity c df h s).symm)
  · exact mul_ne_zero (fun e => z _ e (by simp)) (G_ne' c.1 (by simp))
  · exact mul_ne_zero (ne τ m) (mul_ne_zero (cpow_ne c.2.1 _) (atZero_ne T (by simp)))

theorem of_poles (c : Completes L μ T C η Λ) (df : Differentiable ℂ f)
    (h : ∀ s : ℂ, x < s.re → ∃ a, HasProd (fun v => (L v s)⁻¹) a ∧ f s = atOne T s * a) :
    (∀ s : ℂ, 0 < s.re → f s = 0 → Λ s = 0) ∧ ∀ s : ℂ, 1 < s.re → HasProd (fun v => (L v s)⁻¹) (f s / atOne T s) := by
  have e : ∀ s, Λ s * G μ s = f s * ((C : ℂ) ^ (s / 2) * atZero T s) :=
    congrFun (half (F := fun s => Λ s * G μ s) (G := fun s => f s * ((C : ℂ) ^ (s / 2) * atZero T s)) (c.2.2.2.1.mul (G_diff μ))
      (df.mul ((cpow_diff c.2.1).mul (atZero_diff _))) 1 fun s hs => mul_right_cancel₀ (atOne_ne T hs) (identity c df h s))
  refine ⟨fun s hs z => ?_, fun s hs => ?_⟩
  · have := e s
    rw [z, zero_mul] at this
    exact (mul_eq_zero.1 this).resolve_right (G_ne' c.1 hs)
  · have p : HasProd (fun v => (L v s)⁻¹) (Λ s * G μ s / ((C : ℂ) ^ (s / 2) * R T s)) := c.2.2.2.2.2 s hs
    rwa [e, R_eq, ← mul_assoc ((C : ℂ) ^ (s / 2)), mul_comm _ (atOne T s),
      mul_div_mul_right _ _ (mul_ne_zero (cpow_ne c.2.1 _) (atZero_ne T (by linarith)))] at p

end MainClauses.ArithmeticGeometry.LFunctionPoles

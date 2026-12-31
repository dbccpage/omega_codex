import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finsupp.SMul
import Mathlib.Analysis.Normed.Module.Basic

noncomputable section
namespace GaussianFoundations.Points.Construction
open scoped NNReal
variable {D D' I : Type*}

abbrev Mixture (D : Type*) := D →₀ ℝ≥0

def sumForms (Q : Submodule ℝ (D → ℝ)) (Q' : Submodule ℝ (D' → ℝ)) : Submodule ℝ (D ⊕ D' → ℝ) :=
  Q.comap (LinearMap.funLeft ℝ ℝ .inl) ⊓ Q'.comap (LinearMap.funLeft ℝ ℝ .inr)

namespace Mixture

def dirac (x : D) : Mixture D := .single x 1

def map (u : D → D') : Mixture D →ₗ[ℝ≥0] Mixture D' := Finsupp.lmapDomain _ _ u

def eval (P : Mixture D) : (D → ℝ) →ₗ[ℝ] ℝ := P.sum fun x c => (c : ℝ) • LinearMap.proj x

variable (P P' : Mixture D) (f : D → ℝ) (x : D) (c : ℝ≥0)

theorem eval_eq : P.eval f = ∑ x ∈ P.support, P x * f x := by simp [eval, Finsupp.sum]
@[simp] theorem eval_zero : eval 0 f = 0 := by simp [eval]
@[simp] theorem eval_add : eval (P + P') f = P.eval f + P'.eval f := by rw [eval, Finsupp.sum_add_index'] <;> simp [eval, add_smul]
@[simp] theorem eval_single : eval (.single x c) f = c * f x := by simp [eval]
@[simp] theorem eval_dirac : (dirac x).eval f = f x := by simp [dirac]

@[elab_as_elim] theorem induction {p : Mixture D → Prop} (zero : p 0) (add : ∀ P P', p P → p P' → p (P + P')) (single : ∀ x (c : ℝ≥0), p (c • dirac x)) (P) : p P :=
  Finsupp.induction_linear P zero add (by simpa [dirac] using single)

@[simp] theorem eval_smul : eval (c • P) f = c * P.eval f := by induction P using Finsupp.induction_linear <;> simp [*, mul_add, mul_assoc]
@[simp] theorem eval_sum (s : Finset I) (P : I → Mixture D) : eval (∑ i ∈ s, P i) f = ∑ i ∈ s, (P i).eval f :=
  map_sum (⟨⟨(eval · f), eval_zero f⟩, (eval_add · · f)⟩ : Mixture D →+ ℝ) P s
@[simp] theorem map_dirac (u : D → D') : map u (dirac x) = dirac (u x) := by simp [map, dirac]
@[simp] theorem eval_map (u : D → D') (f : D' → ℝ) : (map u P).eval f = P.eval fun x => f (u x) := by induction P using induction <;> simp [*]

theorem eval_fun_add (g : D → ℝ) : (P.eval fun x => f x + g x) = P.eval f + P.eval g := map_add _ f g
theorem eval_fun_sub (g : D → ℝ) : (P.eval fun x => f x - g x) = P.eval f - P.eval g := map_sub _ f g
theorem eval_fun_neg : (P.eval fun x => -f x) = -P.eval f := map_neg _ f
theorem eval_const_mul (c : ℝ) : (P.eval fun x => c * f x) = c * P.eval f := map_smul P.eval c f
theorem eval_mul_const (c : ℝ) : (P.eval fun x => f x * c) = P.eval f * c := by simp only [mul_comm _ c, eval_const_mul]
@[simp] theorem eval_fun_zero : (P.eval fun _ => 0) = 0 := map_zero P.eval
theorem eval_fun_sum (s : Finset I) (f : I → D → ℝ) : (P.eval fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, P.eval (f i) := by rw [← map_sum, Finset.sum_fn]

theorem eval_comm (P' : Mixture D') (f : D → D' → ℝ) : (P.eval fun x => P'.eval (f x)) = P'.eval fun y => P.eval (f · y) := by
  simp only [P'.eval_eq, eval_fun_sum, eval_const_mul]

@[gcongr] theorem eval_mono {f g : D → ℝ} (h : ∀ x, f x ≤ g x) : P.eval f ≤ P.eval g := by rw [eval_eq, eval_eq]; gcongr; exact h _
theorem eval_nonneg {f : D → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ P.eval f := by simpa using P.eval_mono h

variable (Q : Submodule ℝ (D → ℝ))

theorem eval_mem (P : Mixture D') {f : D' → D → ℝ} (h : ∀ y, f y ∈ Q) : (fun x => P.eval (f · x)) ∈ Q := by
  convert Q.sum_mem (t := P.support) fun y _ => Q.smul_mem (P y : ℝ) (h y) using 1
  ext; simp [eval_eq]

def Agree (P P' : Mixture D) : Prop := ∀ f ∈ Q, P.eval f = P'.eval f

def IsSummandOf (P P' : Mixture D) : Prop := ∃ R, Agree Q P' (P + R)

def Positive (P : Mixture D) : Prop := ∀ x, ∃ c : ℝ≥0, 0 < c ∧ IsSummandOf Q (c • dirac x) P

variable {Q P P' f} {R R' : Mixture D} {Q' : Submodule ℝ (D' → ℝ)}

theorem Agree.symm (h : Agree Q P P') : Agree Q P' P := fun f m => (h f m).symm
theorem Agree.trans (h : Agree Q P P') (k : Agree Q P' R) : Agree Q P R := fun f m => (h f m).trans (k f m)
theorem Agree.le (h : Agree Q P P') : IsSummandOf Q P P' := ⟨0, by simpa using h.symm⟩
protected theorem le_add_right : IsSummandOf Q P (P + P') := ⟨P', fun _ _ => rfl⟩
protected theorem le_add_left : IsSummandOf Q P (P' + P) := add_comm P P' ▸ Mixture.le_add_right
protected theorem zero_le : IsSummandOf Q 0 P := ⟨P, by simp [Agree]⟩

namespace IsSummandOf

protected theorem rfl : IsSummandOf Q P P := Agree.le fun _ _ => rfl
theorem trans (h : IsSummandOf Q P P') (k : IsSummandOf Q P' R) : IsSummandOf Q P R := let ⟨A, h⟩ := h; let ⟨B, k⟩ := k; ⟨A + B, fun f m => by simp [h f m, k f m, add_assoc]⟩
theorem add (h : IsSummandOf Q P P') (k : IsSummandOf Q R R') : IsSummandOf Q (P + R) (P' + R') := let ⟨A, h⟩ := h; let ⟨B, k⟩ := k; ⟨A + B, fun f m => by simp [h f m, k f m]; ring⟩
theorem smul (h : IsSummandOf Q P P') (c : ℝ≥0) : IsSummandOf Q (c • P) (c • P') := let ⟨A, h⟩ := h; ⟨c • A, fun f m => by simp [h f m, mul_add]⟩
theorem of_le {c c' : ℝ≥0} (h : c ≤ c') : IsSummandOf Q (c • P) (c' • P) := by obtain ⟨d, rfl⟩ := exists_add_of_le h; rw [add_smul]; exact Mixture.le_add_right

theorem sum {s : Finset I} {P P' : I → Mixture D} (h : ∀ i, IsSummandOf Q (P i) (P' i)) : IsSummandOf Q (∑ i ∈ s, P i) (∑ i ∈ s, P' i) := by
  choose R h using h
  exact ⟨∑ i ∈ s, R i, fun f m => by simp [h _ f m, Finset.sum_add_distrib]⟩

theorem map (h : IsSummandOf Q P P') {u : D → D'} (k : ∀ f ∈ Q', (fun x => f (u x)) ∈ Q) : IsSummandOf Q' (map u P) (map u P') :=
  let ⟨A, h⟩ := h; ⟨.map u A, fun f m => by simp [h _ (k f m)]⟩

theorem eval_le (h : IsSummandOf Q P P') (m : f ∈ Q) (p : ∀ x, 0 ≤ f x) : P.eval f ≤ P'.eval f := let ⟨A, h⟩ := h; by simp [h f m, A.eval_nonneg p]

end IsSummandOf

namespace Positive

theorem mono (h : Positive Q P) (l : IsSummandOf Q P P') : Positive Q P' := fun x => (h x).imp fun _ k => ⟨k.1, k.2.trans l⟩
theorem add_right (h : Positive Q P) (P') : Positive Q (P + P') := h.mono Mixture.le_add_right
theorem add_left (h : Positive Q P) (P') : Positive Q (P' + P) := h.mono Mixture.le_add_left
theorem smul (h : Positive Q P) {c : ℝ≥0} (p : 0 < c) : Positive Q (c • P) := fun x => let ⟨d, q, l⟩ := h x; ⟨c * d, mul_pos p q, by rw [mul_smul]; exact l.smul c⟩

theorem exists_le (h : Positive Q P) (R : Mixture D) : ∃ C : ℝ≥0, IsSummandOf Q R (C • P) := by
  induction R using induction with
  | zero => exact ⟨0, Mixture.zero_le⟩
  | add _ _ a b => obtain ⟨A, a⟩ := a; obtain ⟨B, b⟩ := b; exact ⟨A + B, by rw [add_smul]; exact a.add b⟩
  | single x c => obtain ⟨d, p, l⟩ := h x; exact ⟨c / d, by simpa [smul_smul, p.ne'] using l.smul (c / d)⟩

theorem _root_.GaussianFoundations.Points.Construction.Mixture.IsSummandOf.exists_smul {C : ℝ≥0} (h : IsSummandOf Q R (C • P)) : ∃ c : ℝ≥0, 0 < c ∧ IsSummandOf Q (c • R) P :=
  ⟨(C + 1)⁻¹, by positivity, by simpa using (h.trans (.of_le (le_self_add (b := 1)))).smul (C + 1)⁻¹⟩

theorem exists_smul_le (h : Positive Q P) (R : Mixture D) : ∃ c : ℝ≥0, 0 < c ∧ IsSummandOf Q (c • R) P := (h.exists_le R).choose_spec.exists_smul
theorem of_le (h : ∀ x, ∃ C : ℝ≥0, IsSummandOf Q (dirac x) (C • P)) : Positive Q P := fun x => (h x).choose_spec.exists_smul

theorem exists_bound (h : Positive Q P) (R : Mixture D) : ∃ C ≥ 0, ∀ f ∈ Q, (∀ x, 0 ≤ f x) → R.eval f ≤ C * P.eval f :=
  let ⟨C, l⟩ := h.exists_le R; ⟨C, C.2, fun f m p => by simpa using l.eval_le m p⟩

theorem map (h : Positive Q P) {u : D → D'} (s : u.Surjective) (k : ∀ f ∈ Q', (fun x => f (u x)) ∈ Q) : Positive Q' (map u P) :=
  s.forall.2 fun x => (h x).imp fun _ l => ⟨l.1, by simpa using l.2.map k⟩

theorem sum {P' : Mixture D'} (h : Positive Q P) (k : Positive Q' P') : Positive (sumForms Q Q') (.map .inl P + .map .inr P')
  | .inl x => (h x).imp fun _ l => ⟨l.1, .trans (by simpa using l.2.map (Q' := sumForms Q Q') (u := .inl) fun _ m => m.1) Mixture.le_add_right⟩
  | .inr x => (k x).imp fun _ l => ⟨l.1, .trans (by simpa using l.2.map (Q' := sumForms Q Q') (u := .inr) fun _ m => m.2) Mixture.le_add_left⟩

end Positive
end Mixture
end GaussianFoundations.Points.Construction

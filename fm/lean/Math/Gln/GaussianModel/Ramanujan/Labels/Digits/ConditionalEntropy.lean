import Gln.GaussianModel.Ramanujan.Gaussian.Defs

noncomputable section

namespace RamanujanBound.Labels.Digits
open Entropy Gauss Finset

variable {X X' : Type} [Fintype X] [Fintype X'] {P P' Q Q' : Var X} {α β ι : Type*}

def extra (P Q : Var X) : ℝ := (P ⊔ Q).H - Q.H

theorem extra_of (k : X → α) (k' : X → β) : extra (.of k) (.of k') = given k k' := (Var.given_eq k k').symm

theorem extra_eq (P Q : Var X) : extra P Q = given P.val Q.val := by simp [← extra_of]

theorem extra_nonneg (P Q : Var X) : 0 ≤ extra P Q := sub_nonneg.2 (Var.H_mono le_sup_right)

theorem extra_of_le (h : P ≤ Q) : extra P Q = 0 := by simp [extra, h]

theorem extra_le_H (P Q : Var X) : extra P Q ≤ P.H := sub_le_iff_le_add.2 (Var.H_sup_le P Q)

theorem extra_swap (P Q : Var X) : extra P Q = extra Q P + P.H - Q.H := by simp [extra, sup_comm]

theorem extra_mono (h : P ≤ P') (h' : Q' ≤ Q) : extra P Q ≤ extra P' Q' := by
  rw [extra_eq, extra_eq]; exact given_mono (fun x y _ => Var.le_def.1 h x y) fun x y => Var.le_def.1 h' x y

theorem extra_le_add (P Q R : Var X) : extra P R ≤ extra P (Q ⊔ R) + extra Q R := by
  simp only [extra]; linarith [Var.H_mono (sup_le_sup_left (le_sup_right : R ≤ Q ⊔ R) P)]

theorem extra_triangle (P Q R : Var X) : extra P R ≤ extra P Q + extra Q R :=
  (extra_le_add P Q R).trans (add_le_add (extra_mono le_rfl le_sup_left) le_rfl)

theorem extra_sup (P Q R : Var X) : extra (P ⊔ Q) R ≤ extra P R + extra Q R := by
  have := extra_mono (P := P) le_rfl (le_sup_right : R ≤ Q ⊔ R)
  simp only [extra, sup_assoc] at *; linarith

theorem extra_finsetSup {s : Finset ι} {P : ι → Var X} {η : ℝ} (h : ∀ i ∈ s, extra (P i) Q ≤ η) : extra (s.sup P) Q ≤ #s * η := by
  induction s using Finset.cons_induction with
  | empty => simp [extra]
  | cons i s _ ih =>
    rw [forall_mem_cons] at h
    rw [sup_cons, card_cons]; push_cast; linarith [extra_sup (P i) (s.sup P) Q, ih h.2, h.1]

theorem extra_sup_sup {s : Finset ι} {P Q : ι → Var X} {η : ℝ} (h : ∀ i, extra (P i) (Q i) ≤ η) : extra (s.sup P) (s.sup Q) ≤ #s * η :=
  extra_finsetSup fun i m => (extra_mono le_rfl (le_sup m)).trans (h i)

theorem extra_comap {f : X' → X} (h : Uniform f) (P Q : Var X) : extra (P.comap f) (Q.comap f) = extra P Q := by
  simp only [extra, ← Var.comap_sup, Var.H_comap h]

def Reads (A B : ℕ → Var X) (n : ℕ) (V : ℝ) (yes : Bool) (D : Var X) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (P : κ → ℕ → Var X) (o e : κ), Chains P n ∧ (P o n).H = V ∧ D = P e n ∧ (yes ↔ e = o) ∧
    ∀ i, A i = ⨆ a, P a i ∧ B i = ⨆ a, P a (if a = o then i + 1 else i)

end RamanujanBound.Labels.Digits

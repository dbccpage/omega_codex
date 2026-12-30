import Mathlib

namespace QuaternionForms.Modular
open CongruenceSubgroup
open scoped MatrixGroups

def shift (N : ℕ) : Gamma0 N := ⟨ModularGroup.T, Gamma0_mem.2 (by simp [ModularGroup.T])⟩

def heckeMatrix (q : ℕ) : Option (Fin q) → Matrix (Fin 2) (Fin 2) ℤ
  | some b => !![1, b.1; 0, q]
  | none => !![q, 0; 0, 1]

def IsHecke {N q : ℕ} (t : Gamma0 N → Option (Fin q) → Gamma0 N) : Prop :=
  ∀ γ : Gamma0 N, ∃ e : Equiv.Perm (Option (Fin q)), ∀ i, heckeMatrix q i * γ.1.1 = (t γ i).1.1 * heckeMatrix q (e i)

def classes (N : ℕ) (R : Type*) [CommRing R] : Submodule R (Gamma0 N → R) where
  carrier := {φ | (∀ γ δ, φ (γ * δ) = φ γ + φ δ) ∧ φ (shift N) = 0}
  zero_mem' := by simp
  add_mem' h k := ⟨fun γ δ => by simp only [Pi.add_apply, h.1, k.1]; ring, by simp [h.2, k.2]⟩
  smul_mem' c _ h := ⟨fun γ δ => by simp only [Pi.smul_apply, h.1, smul_add], by simp [h.2]⟩

end QuaternionForms.Modular

import Mathlib

noncomputable section

open Polynomial

namespace FontaineMazurTheory.DeRham.Jet

variable {O : Type} [CommRing O] (𝔭 : Ideal O) {α β Γ : Type}

variable (O) in
def orderSupportSubmodule (s : Set α) (n : ℕ) : Submodule O (α → O[X]) where
  carrier := {f | ∀ a j, a ∉ s ∨ j < n → (f a).coeff j = 0}
  add_mem' hf hg a j h := by simp [hf a j h, hg a j h]
  zero_mem' := by simp
  smul_mem' c f hf a j h := by simp [hf a j h]

theorem mem_orderSupportSubmodule {s : Set α} {n : ℕ} {f : α → O[X]} :
    f ∈ orderSupportSubmodule O s n ↔ ∀ a j, a ∉ s ∨ j < n → (f a).coeff j = 0 := .rfl

def relLength {M : Type} [AddCommGroup M] [Module O M] (A B : Submodule O M) : ℕ∞ :=
  Module.length O (A.map B.mkQ)

variable (β) in
def copies (Y : Submodule O (α → O[X])) : Submodule O (β × α → O[X]) :=
  ⨅ b : β, Y.comap (.funLeft O O[X] (Prod.mk b))

structure IsSystem (c Δ : ℕ) (Y : ℕ → Submodule O (α → O[X])) : Prop where
  sup_orderSupportSubmodule : ∀ {m n}, m ≤ n → Y n ⊔ orderSupportSubmodule O .univ m = Y m
  bounded : ∀ n, 𝔭 ^ (c * n) • ⊤ ≤ Y n
  shift : ∀ n t, ∃ φ : (α → O[X]) →ₗ[O] α → O[X], (Y (n + t)).comap φ = 𝔭 ^ (Δ * t) • Y n ⊔ orderSupportSubmodule O .univ n ∧
    ∀ a j, (orderSupportSubmodule O {a} j).map φ ⊔ Y (n + t) = orderSupportSubmodule O {a} (j + t) ⊔ Y (n + t)

def expand (z : Γ → O) (r : O) : O[X] →ₗ[O] Γ → O[X] :=
  .pi fun γ => (aeval (C (z γ) + C r * X)).toLinearMap

def disc (z : Γ → O) (r : O) (n : ℕ) : Submodule O (Γ → O[X]) :=
  ⨅ m : ℕ, LinearMap.range (expand z r) ⊔ orderSupportSubmodule O .univ n ⊔ 𝔭 ^ m • ⊤

def HasDifferent [Fintype Γ] [DecidableEq Γ] (z : Γ → O) (𝔡 : ℕ) : Prop :=
  ∀ γ, ∏ γ' ∈ Finset.univ.erase γ, (z γ - z γ') ∈ 𝔭 ^ 𝔡 ∧ ∏ γ' ∈ Finset.univ.erase γ, (z γ - z γ') ∉ 𝔭 ^ (𝔡 + 1)

def Covers (A : ℕ) (Y : ℕ → Submodule O (Γ → O[X])) (Y' : ℕ → Submodule O (β → O[X])) (π : Γ → β → Γ) : Prop :=
  (∀ b, Function.Bijective (π · b)) ∧ ∃ C : ℕ, ∀ n, ∃ φ : (β × Γ → O[X]) →ₗ[O] Γ × β → O[X],
    copies β (Y n) ≤ (copies Γ (Y' n)).comap φ ∧
    relLength (𝔭 ^ (A * n) • (copies Γ (Y' n)).comap φ) (copies β (Y n)) ≤ (C * n : ℕ) ∧
    ∀ g j, (orderSupportSubmodule O {i | i.2 = g} j).map φ ≤ orderSupportSubmodule O {i | π i.1 i.2 = g} j ⊔ copies Γ (Y' n) ∧
      relLength (orderSupportSubmodule O {i | π i.1 i.2 = g} j) ((orderSupportSubmodule O {i | i.2 = g} j).map φ ⊔ copies Γ (Y' n)) ≤ (C * n : ℕ)

end FontaineMazurTheory.DeRham.Jet

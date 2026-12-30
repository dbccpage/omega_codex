import Mathlib

noncomputable section

namespace FontaineMazurTheory.Character

variable {k G : Type} [Field k] [Group G]

def translates (τ : G → k) : Submodule k (G → k) := .span k (Set.range fun g x => τ (g * x))

structure IsTrace (H : Subgroup G) (τ : G → k) : Prop where
  zero : ∀ g ∉ H, τ g = 0
  exists_rep : ∃ (n : ℕ) (ρ : H →* Matrix (Fin n) (Fin n) k), ∀ h : H, τ h = (ρ h).trace

structure IsIrreducibleTrace (H : Subgroup G) (τ : G → k) : Prop where
  zero : ∀ g ∉ H, τ g = 0
  exists_rep : ∃ n > 0, ∃ ρ : H →* Matrix (Fin n) (Fin n) k,
    Submodule.span k (Set.range ρ) = ⊤ ∧ ∀ h : H, τ h = (ρ h).trace

structure IsSummand (H : Subgroup G) (τ' τ : G → k) : Prop where
  left : IsTrace H τ'
  right : IsTrace H (τ - τ')

def res (H : Subgroup G) (τ : G → k) : G → k := (H : Set G).indicator τ

def ind (H : Subgroup G) (τ : G → k) (g : G) : k := ∑ᶠ x : G ⧸ H, τ (x.out⁻¹ * g * x.out)

structure IsTransversal {ι : Type} (T S : Subgroup G) (x : ι → G) : Prop where
  le : T ≤ S
  mem : ∀ i, x i ∈ S
  existsUnique : ∀ g ∈ S, ∃! i, (x i)⁻¹ * g ∈ T

def eigenvalues (τ : G → k) (g : G) : Multiset k :=
  Classical.epsilon fun Z => ∀ i : ℕ, τ (g ^ i) = (Z.map (· ^ i)).sum

def IsNeat (Z : Multiset k) : Prop := ∀ α ∈ Z, ∀ β ∈ Z, ∀ m > 0, α ^ m = β ^ m → α = β

variable {H : Subgroup G} {τ : G → k} {g : G}

theorem translate_mem (τ : G → k) (g : G) : (fun x => τ (g * x)) ∈ translates τ :=
  Submodule.subset_span ⟨g, rfl⟩

theorem self_mem_translates (τ : G → k) : τ ∈ translates τ := by simpa using translate_mem τ 1

theorem res_of_mem (h : g ∈ H) : res H τ g = τ g := Set.indicator_of_mem h τ

theorem res_of_notMem (h : g ∉ H) : res H τ g = 0 := Set.indicator_of_notMem h τ

theorem IsIrreducibleTrace.isTrace (h : IsIrreducibleTrace H τ) : IsTrace H τ :=
  let ⟨n, _, ρ, _, e⟩ := h.exists_rep
  ⟨h.zero, n, ρ, e⟩

end FontaineMazurTheory.Character

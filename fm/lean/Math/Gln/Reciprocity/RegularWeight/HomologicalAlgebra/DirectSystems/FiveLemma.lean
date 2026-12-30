import Mathlib
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Equiv.Defs
section
noncomputable section
namespace NearbyCycles
namespace NatDirectSystemFiveLemma
universe u
structure NatDirectSystemCocone (Λ : Type) [CommRing Λ] : Type (u + 1) where
  X : ℕ → Type u
  [gX : ∀ m, AddCommGroup (X m)]
  [mX : ∀ m, Module Λ (X m)]
  Y : Type u
  [addCommGroupVertex : AddCommGroup Y]
  [mY : Module Λ Y]
  t : ∀ m m', m ≤ m' → X m →ₗ[Λ] X m'
  β : ∀ m, X m →ₗ[Λ] Y
  tc : ∀ m m' m'' (h : m ≤ m') (h' : m' ≤ m'') x, t m' m'' h' (t m m' h x) = t m m'' (h.trans h') x
  βt : ∀ m m' (h : m ≤ m') x, β m' (t m m' h x) = β m x
attribute [instance] NatDirectSystemCocone.gX NatDirectSystemCocone.mX NatDirectSystemCocone.addCommGroupVertex NatDirectSystemCocone.mY
variable {Λ : Type} [CommRing Λ]
def NatDirectSystemCocone.ColimitSurjective (P : NatDirectSystemCocone.{u} Λ) : Prop := ∀ y : P.Y, ∃ m, ∃ x : P.X m, P.β m x = y
def NatDirectSystemCocone.ColimitInjective (P : NatDirectSystemCocone.{u} Λ) : Prop :=
  ∀ m (x : P.X m), P.β m x = 0 → ∃ m', ∃ h : m ≤ m', P.t m m' h x = 0
structure NHom (P Q : NatDirectSystemCocone.{u} Λ) where
  f : ∀ m, P.X m →ₗ[Λ] Q.X m
  f₀ : P.Y →ₗ[Λ] Q.Y
  ft : ∀ m m' (h : m ≤ m') x, f m' (P.t m m' h x) = Q.t m m' h (f m x)
  fβ : ∀ m x, Q.β m (f m x) = f₀ (P.β m x)
variable {P₁ P₂ P₃ P₄ P₅ : NatDirectSystemCocone.{u} Λ}
theorem five_lemma_surjective (f₂ : NHom P₂ P₃) (f₃ : NHom P₃ P₄) (f₄ : NHom P₄ P₅)
    (e₄ : ∀ m, Function.Exact (f₃.f m) (f₄.f m)) (e₃ : Function.Exact f₂.f₀ f₃.f₀) (e₄' : Function.Exact f₃.f₀ f₄.f₀)
    (s₂ : P₂.ColimitSurjective) (s₄ : P₄.ColimitSurjective) (i₅ : P₅.ColimitInjective) : P₃.ColimitSurjective := by
  intro z
  obtain ⟨m, g, hg⟩ := s₄ (f₃.f₀ z)
  have h5 : P₅.β m (f₄.f m g) = 0 := by rw [f₄.fβ, hg]; exact (e₄' _).2 ⟨z, rfl⟩
  obtain ⟨m', hm, h0⟩ := i₅ m _ h5
  rw [← f₄.ft] at h0
  obtain ⟨s, hs⟩ := (e₄ m' _).1 h0
  have h3 : f₃.f₀ (P₃.β m' s - z) = 0 := by
    rw [map_sub, ← f₃.fβ, hs, P₄.βt, hg, sub_self]
  obtain ⟨v, hv⟩ := (e₃ _).1 h3
  obtain ⟨m'', x, hx⟩ := s₂ v
  refine ⟨max m' m'', P₃.t m' _ (le_max_left _ _) s - f₂.f _ (P₂.t m'' _ (le_max_right _ _) x), ?_⟩
  rw [map_sub, P₃.βt, f₂.fβ, P₂.βt, hx, hv, sub_sub_cancel]
theorem five_lemma_injective (f₁ : NHom P₁ P₂) (f₂ : NHom P₂ P₃) (f₃ : NHom P₃ P₄)
    (e₂ : ∀ m, Function.Exact (f₁.f m) (f₂.f m)) (e₃ : ∀ m, Function.Exact (f₂.f m) (f₃.f m))
    (e₂' : Function.Exact f₁.f₀ f₂.f₀) (s₁ : P₁.ColimitSurjective) (i₂ : P₂.ColimitInjective) (i₄ : P₄.ColimitInjective) : P₃.ColimitInjective := by
  intro m x hx
  have h4 : P₄.β m (f₃.f m x) = 0 := by rw [f₃.fβ, hx, map_zero]
  obtain ⟨m', hm, h0⟩ := i₄ m _ h4
  rw [← f₃.ft] at h0
  obtain ⟨a, ha⟩ := (e₃ m' _).1 h0
  have h2 : f₂.f₀ (P₂.β m' a) = 0 := by rw [← f₂.fβ, ha, P₃.βt, hx]
  obtain ⟨g₀, hg₀⟩ := (e₂' _).1 h2
  obtain ⟨m'', g, hg⟩ := s₁ g₀
  have hd : P₂.β (max m' m'') (P₂.t m' _ (le_max_left _ _) a - f₁.f _ (P₁.t m'' _ (le_max_right _ _) g)) = 0 := by
    rw [map_sub, P₂.βt, f₁.fβ, P₁.βt, hg, hg₀, sub_self]
  obtain ⟨M, hM, hz⟩ := i₂ _ _ hd
  refine ⟨M, hm.trans ((le_max_left m' m'').trans hM), ?_⟩
  rw [map_sub, sub_eq_zero, P₂.tc, ← f₁.ft, P₁.tc] at hz
  have e1 : P₃.t m M (hm.trans ((le_max_left m' m'').trans hM)) x =
      P₃.t m' M ((le_max_left m' m'').trans hM) (P₃.t m m' hm x) := by rw [P₃.tc]
  rw [e1, ← ha, ← f₂.ft, hz]
  exact (e₂ M (f₁.f M (P₁.t m'' M _ g))).2 ⟨_, rfl⟩
end NatDirectSystemFiveLemma
end NearbyCycles
end
end
section
noncomputable section
namespace NearbyCycles
namespace ColimitPropertyTransport
universe u v w
variable {Λ : Type u} [CommRing Λ] {A B A' B' : ℕ → Type v} {Z Z' : Type w}
  [∀ m, AddCommGroup (A m)] [∀ m, Module Λ (A m)] [∀ m, AddCommGroup (B m)] [∀ m, Module Λ (B m)]
  [∀ m, AddCommGroup (A' m)] [∀ m, Module Λ (A' m)] [∀ m, AddCommGroup (B' m)] [∀ m, Module Λ (B' m)]
  [AddCommGroup Z] [Module Λ Z] [AddCommGroup Z'] [Module Λ Z']
theorem colimit_conditions_transfer (α : ∀ m, A m →ₗ[Λ] B m) (β : ∀ m, Z →ₗ[Λ] B m) (τ : ∀ m m', m ≤ m' → A m →ₗ[Λ] A m')
    (α' : ∀ m, A' m →ₗ[Λ] B' m) (β' : ∀ m, Z' →ₗ[Λ] B' m) (τ' : ∀ m m', m ≤ m' → A' m →ₗ[Λ] A' m')
    (e : ∀ m, A m ≃ₗ[Λ] A' m) (e₀ : Z →ₗ[Λ] Z') (f : ∀ m, B m →ₗ[Λ] B' m) (hf : ∀ m, Function.Injective (f m))
    (h1 : ∀ m y, f m (α m y) = α' m (e m y)) (h2 : ∀ m z, f m (β m z) = β' m (e₀ z))
    (h3 : ∀ m m' h y, e m' (τ m m' h y) = τ' m m' h (e m y))
    (c1 : ∀ z', ∃ m, ∃ y', α' m y' = β' m z') (c2 : ∀ m y', α' m y' = 0 → ∃ m', ∃ h : m ≤ m', τ' m m' h y' = 0) :
    (∀ z, ∃ m, ∃ y, α m y = β m z) ∧ ∀ m y, α m y = 0 → ∃ m', ∃ h : m ≤ m', τ m m' h y = 0 := by
  refine ⟨fun z => ?_, fun m y hy => ?_⟩
  · obtain ⟨m, y', hy'⟩ := c1 (e₀ z)
    refine ⟨m, (e m).symm y', hf m ?_⟩
    rw [h1, h2, LinearEquiv.apply_symm_apply, hy']
  · obtain ⟨m', h, h'⟩ := c2 m (e m y) (by rw [← h1, hy, map_zero])
    refine ⟨m', h, (e m').injective ?_⟩
    rw [h3, h', map_zero]
end ColimitPropertyTransport
end NearbyCycles
end
end

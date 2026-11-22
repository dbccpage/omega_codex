/- Based identity elimination in the split set-family presentation of the fork.
   A world transition acts on a context by σ and on its displayed type by F. -/
namespace Owe200.ForkIdentity

universe u v w u' v' w' u'' v''

/-- A point of Γ, y : A, e : a = y, for a given left endpoint section a. -/
structure IdPoint {Γ : Type u} {A : Γ → Sort v} (a : (γ : Γ) → A γ) where
  base : Γ
  rhs : A base
  path : a base = rhs

variable {Γ : Type u} {A : Γ → Sort v} {a : (γ : Γ) → A γ}
variable {Δ : Type u'} {B : Δ → Sort v'} {b : (δ : Δ) → B δ}

def diagonal (a : (γ : Γ) → A γ) (γ : Γ) : IdPoint a := ⟨γ, a γ, rfl⟩

/-- Reflexivity and projection give inverse maps between Γ and the based identity context. -/
theorem diagonal_projection (s : IdPoint a) : diagonal a s.base = s := by
  obtain ⟨γ, y, e⟩ := s
  cases e
  rfl

/-- The endpoint section may commute with a world transition by a proved equality. -/
def mapPoint (σ : Δ → Γ) (F : (δ : Δ) → B δ → A (σ δ))
    (ha : ∀ δ, F δ (b δ) = a (σ δ)) (s : IdPoint b) : IdPoint a :=
  ⟨σ s.base, F s.base s.rhs, (ha s.base).symm.trans (congrArg (F s.base) s.path)⟩

theorem mapPoint_id (s : IdPoint a) :
    mapPoint id (fun _ x => x) (fun _ => rfl) s = s := rfl

theorem mapPoint_comp {Θ : Type u''} {D : Θ → Sort v''} {c : (θ : Θ) → D θ}
    (σ : Δ → Γ) (F : (δ : Δ) → B δ → A (σ δ)) (ha : ∀ δ, F δ (b δ) = a (σ δ))
    (τ : Θ → Δ) (G : (θ : Θ) → D θ → B (τ θ)) (hb : ∀ θ, G θ (c θ) = b (τ θ))
    (s : IdPoint c) :
    mapPoint σ F ha (mapPoint τ G hb s) =
      mapPoint (fun θ => σ (τ θ)) (fun θ x => F (τ θ) (G θ x))
        (fun θ => (congrArg (F (τ θ)) (hb θ)).trans (ha (τ θ))) s := rfl

/-- Extend a diagonal section to a dependent section over all identity points. -/
def eliminate (C : IdPoint a → Sort w) (d : (γ : Γ) → C (diagonal a γ))
    (s : IdPoint a) : C s :=
  cast (congrArg C (diagonal_projection s)) (d s.base)

theorem eliminate_beta (C : IdPoint a → Sort w) (d : (γ : Γ) → C (diagonal a γ))
    (γ : Γ) : eliminate C d (diagonal a γ) = d γ := rfl

/-- Agreement at reflexivity determines a section on the whole identity context. -/
theorem eliminate_unique (C : IdPoint a → Sort w) (d : (γ : Γ) → C (diagonal a γ))
    (k : (s : IdPoint a) → C s) (h : ∀ γ, k (diagonal a γ) = d γ)
    (s : IdPoint a) : k s = eliminate C d s := by
  obtain ⟨γ, y, e⟩ := s
  cases e
  exact h γ

/-- The same computation at an arbitrary loop proof in a set-valued fiber. -/
theorem eliminate_loop (C : IdPoint a → Sort w) (d : (γ : Γ) → C (diagonal a γ))
    (γ : Γ) (p : a γ = a γ) : eliminate C d ⟨γ, a γ, p⟩ = d γ := rfl

/-- Naturality of the branch on reflexivity suffices, also for dependent data motives. -/
theorem eliminate_natural (σ : Δ → Γ) (F : (δ : Δ) → B δ → A (σ δ))
    (ha : ∀ δ, F δ (b δ) = a (σ δ))
    (C₀ : IdPoint b → Sort w') (C₁ : IdPoint a → Sort w)
    (push : (s : IdPoint b) → C₀ s → C₁ (mapPoint σ F ha s))
    (d₀ : (δ : Δ) → C₀ (diagonal b δ)) (d₁ : (γ : Γ) → C₁ (diagonal a γ))
    (h : ∀ δ, push (diagonal b δ) (d₀ δ) =
      cast (congrArg C₁ (diagonal_projection (mapPoint σ F ha (diagonal b δ)))) (d₁ (σ δ)))
    (s : IdPoint b) :
    push s (eliminate C₀ d₀ s) = eliminate C₁ d₁ (mapPoint σ F ha s) := by
  obtain ⟨δ, y, e⟩ := s
  cases e
  exact h δ

/-- In a split family, substituting in an eliminator gives the same value as
    eliminating with the substituted motive and branch. -/
theorem eliminate_substitution (σ : Δ → Γ) (C : IdPoint a → Sort w)
    (d : (γ : Γ) → C (diagonal a γ)) (s : IdPoint (fun δ => a (σ δ))) :
    eliminate (fun t => C (mapPoint σ (fun _ x => x) (fun _ => rfl) t))
      (fun δ => d (σ δ)) s =
      eliminate C d (mapPoint σ (fun _ x => x) (fun _ => rfl) s) := by
  obtain ⟨δ, y, e⟩ := s
  cases e
  rfl

#print axioms diagonal_projection
#print axioms mapPoint_id
#print axioms mapPoint_comp
#print axioms eliminate
#print axioms eliminate_beta
#print axioms eliminate_unique
#print axioms eliminate_loop
#print axioms eliminate_natural
#print axioms eliminate_substitution

end Owe200.ForkIdentity

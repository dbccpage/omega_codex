import Gln.GaussianModel.FormsAsCovers.Sheaf.GoodSheaves
import Mathlib.Algebra.Polynomial.AlgebraMap

noncomputable section

namespace FormsAsCovers.Sheaf

open CategoryTheory Limits Filter Free

abbrev Ranks (P : Type*) [Category P] := ∀ ⦃V W : P⦄, (V ⟶ W) → ℝ

structure IsRank {P : Type*} [Category P] [Preadditive P] [HasFiniteBiproducts P] (ρ : Ranks P) : Prop where
  comp {U V W Z : P} (a : U ⟶ V) (f : V ⟶ W) (b : W ⟶ Z) : ρ (a ≫ f ≫ b) ≤ ρ f
  sum {ι : Type} [Fintype ι] {V W : ι → P} (f : ∀ i, V i ⟶ W i) : ρ (biproduct.map f) = ∑ i, ρ (f i)

variable {G B σ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike σ B] [AddSubgroupClass σ B] {𝒜 : G → σ} [GradedRing 𝒜]

variable (𝒜) in
structure Pencil where
  deg : G
  x : B
  y : B
  x_mem : x ∈ 𝒜 deg
  y_mem : y ∈ 𝒜 deg
  x_comm (b : B) : Commute x b
  y_comm (b : B) : Commute y b

variable (ρ : Ranks (Free 𝒜)) (Pos : Set G)

def twisted (g : G) : Ranks (Free 𝒜) := fun _ _ f => ρ ((twist 𝒜 g).map f)

def Flat (h : G) : Prop := ∀ ⦃V W : Free 𝒜⦄ (g : V ⟶ W), V.In {a | a - h ∈ Pos} → W.In {a | a - h ∈ Pos} → ∀ ε > 0,
  ∃ (N : Free 𝒜) (k : N ⟶ V), N.In Pos ∧ k ≫ g = 0 ∧ ρ (𝟙 V) ≤ ρ k + ρ g + ε

def Spans (e a : G) (𝒳 : Set (Bool → B)) (c : ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (f : cells 𝒜 ι e ⟶ cells 𝒜 Bool a), (∀ i, (mat f · i) ∈ 𝒳) → ρ f ≤ c

def Separate {A : Type*} [Ring A] (R : ℕ) (Λ : Bool → A) : Prop :=
  ∃ T : Bool → Finset ℕ, Disjoint (T true) (T false) ∧ ∀ s, T s ⊆ .Icc 1 R ∧ (∏ t ∈ T s, (.X - t) : Polynomial ℤ).aeval (Λ s) = 0

structure Graphs (h : G) (p : Pencil 𝒜) (S : Set G) (𝓓 : Set B) (E m R : ℕ) (η : ℝ) where
  pos : ∀ a ∈ S, a - m • p.deg ∈ Pos
  Λ : Bool → B
  Λ_mem (s) : Λ s ∈ 𝒜 0
  commute (s) : ∀ d ∈ 𝓓, Commute (Λ s) d
  separate : Separate R Λ
  e : Pos
  n : ℕ
  g : G → Fin n → Bool → B
  g_mem : ∀ a ∈ S, ∀ i s, g a i s ∈ 𝒜 (a - m • p.deg - e)
  onto : ∀ a ∈ S, ∀ t ∈ Set.Icc 1 E, ∀ s (f : cells 𝒜 (Fin n) e ⟶ cells 𝒜 Unit a), (∀ i, mat f () i = p.x ^ m * g a i s) →
    twisted ρ (t • h) (𝟙 (cells 𝒜 Unit a)) ≤ twisted ρ (t • h) f + η
  graph : ∀ b ∈ S, ∀ t ∈ Set.Icc 1 E, Spans (twisted ρ (t • h)) e b
    {c | ∃ a ∈ S, ∃ d ∈ 𝓓, d ∈ 𝒜 (b - a) ∧ ∃ i, ∃ j ≤ m, ∀ s, c s = (Λ s * p.y) ^ j * p.x ^ (m - j) * (d * g a i s)}
    (twisted ρ (t • h) (𝟙 (cells 𝒜 Unit b)) + η)
  graph₀ : ∀ b ∈ S, ∀ t ∈ Set.Icc 1 E, Spans (twisted ρ (t • h)) e (b - m • p.deg)
    {c | ∃ a ∈ S, ∃ d ∈ 𝓓, d ∈ 𝒜 (b - a) ∧ ∃ i, ∀ s, c s = d * g a i s} (twisted ρ (t • h) (𝟙 (cells 𝒜 Unit b)) + η)

def HasGraphs {𝒥 : Type*} (l : Filter 𝒥) (h : 𝒥 → G) (p : 𝒥 → Pencil 𝒜) : Prop :=
  ∀ S ⊆ Pos, S.Finite → ∀ 𝓓 : Set B, 𝓓.Finite → ∀ E, ∀ η > 0, ∃ R, ∀ m, ∀ᶠ J in l, Nonempty (Graphs ρ Pos (h J) (p J) S 𝓓 E m R η)

def NearGraph {P : Type*} [Category P] (ρ : Ranks P) {N V Q : P} (v : N ⟶ V) (π : V ⟶ Q) (ε : ℝ) : Prop :=
  ρ (𝟙 Q) ≤ ρ (v ≫ π) + ε ∧ ρ v ≤ ρ (𝟙 Q) + ε

def Rounds (h : G) (ν : Ranks (FreeIn 𝒜 Pos)) (E C : ℕ) : Prop := ∀ ⦃N V Q : FreeIn 𝒜 Pos⦄ (v : N ⟶ V) (π : V ⟶ Q), ∀ ε > 0,
  (∀ t ∈ Set.Icc 1 E, NearGraph (twisted ρ (t • h)) v.hom π.hom ε) → NearGraph ν v π (C * ε)

end FormsAsCovers.Sheaf

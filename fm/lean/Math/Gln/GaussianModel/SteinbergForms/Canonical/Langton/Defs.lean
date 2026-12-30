import Gln.GaussianModel.SteinbergForms.Cycles.Rounding.ChineseRemainder

noncomputable section
namespace SteinbergForms.Canonical.Langton
open CategoryTheory Round Cx Move

variable {σ : Type} {𝔅 : Bundles σ}

abbrev Window (σ : Type) := Finset (ℤ × (σ → ℝ))

def size (K : Theory 𝔅) (W : Window σ) {F G : Cx 𝔅} (f : F ⟶ G) : ℝ := ∑ p ∈ W, (K.twist p.1 p.2).ρ f
def defect (K : Theory 𝔅) (W : Window σ) (F : Cx 𝔅) : ℝ := size K {p ∈ W | p.1 ≠ 0} (𝟙 F)

def level (K : Theory 𝔅) (W : Window σ) (j : ℤ) {F G : Cx 𝔅} (f : F ⟶ G) : ℝ := ∑ p ∈ W, (K.twist j p.2).ρ f

variable (𝔅) in
structure Sides (r : ℝ) where
  ϖ : 𝔅.R
  mem {L} : 1 ∈ 𝔅.Hom L L → ϖ ∈ 𝔅.Hom L L
  fixed (g : Move) : g • ϖ = ϖ
  nil : IsNilpotent ϖ
  w : σ → ℝ
  abs_le (s) : |w s| ≤ r
  ideal : Bool → 𝔅.Line → Set 𝔅.R
  smul_mem {p L x} (g : Move) : x ∈ ideal p L → g • x ∈ ideal p (g • L)
  cover {L E x y} : x ∈ ideal true L → y ∈ ideal false E → ∃ c ∈ 𝔅.Hom (left • L * right • E) 1, left • x * right • y = ϖ * c

structure Sides.Row {r} (S : Sides 𝔅 r) (p : Bool) where
  {A : Cx 𝔅}
  x : A ⟶ 𝔅.unit
  pure : A.Pure S.w 0
  mem (j) : mat x () j ∈ S.ideal p (A.line j)

variable (𝔅) in
structure Invariant where
  val : Cx 𝔅 → ℝ
  iso {F G} : (F ≅ G) → val F = val G
  move (g) (F : Cx 𝔅) : val (F.move g) = val F
  copies (F) (a : Type) [Fintype a] [DecidableEq a] : val (F ⊠ free ⟨1, 𝔅.one_mem⟩ a 0) = Fintype.card a * val F

instance : CoeFun (Invariant 𝔅) fun _ => Cx 𝔅 → ℝ := ⟨Invariant.val⟩

structure Adds (K : Theory 𝔅) (W : Window σ) (δ : Invariant 𝔅) : Prop where
  abs_le (F) : |δ F| ≤ size K W (𝟙 F)
  cone {F G} (f : F ⟶ G) : |δ G - δ F - δ (cone f)| ≤ defect K W F + defect K W G + defect K W (cone f)

structure Gauge (K : Theory 𝔅) (W U : Window σ) (C θ : NNReal) (ψ : Invariant 𝔅) : Prop where
  abs_le (F) : |ψ F| ≤ C * level K U 0 (𝟙 F)
  sub {F G} (f : F ⟶ G) : ψ F ≤ ψ G + C * level K U (-1) (𝟙 (cone f))
  quot {F G} (f : F ⟶ G) : ψ (cone f) ≤ ψ G + θ * (size K W (𝟙 G) + size K W (𝟙 (cone f))) + C * level K U 1 (𝟙 F)

def Sides.Controls {r} (S : Sides 𝔅 r) (K : Theory 𝔅) (W : Window σ) (p : Bool) (g : Cx 𝔅 → ℝ) : Prop := ∀ (R : ℝ) (ε : NNReal), 0 < ε →
  ∃ (b : S.Row p) (U : Window σ) (C : NNReal) (ψ : Invariant 𝔅), (∀ p ∈ U, ∀ s, |p.2 s| ≤ r) ∧ Gauge K W U C ε ψ ∧
    (∀ F : Cx 𝔅, (∀ i s, 𝔅.width (F.line i) s ∈ Set.Icc 1 R) → ψ F ≤ Fintype.card F.ι * ε) ∧
      ∀ F, g F ≤ ψ F + ε * size K W (𝟙 F) + C * (defect K W F + level K W 0 (𝟙 F ⊡ b.x))

structure Balanced (K : Theory 𝔅) (W : Window σ) (δ : Invariant 𝔅) {r} (S : Sides 𝔅 r) : Prop extends Adds K W δ where
  side (p) : S.Controls K W p (|δ ·|)

def Positive (F : Cx 𝔅) : Prop := ∀ i s, 1 ≤ 𝔅.width (F.line i) s

end SteinbergForms.Canonical.Langton

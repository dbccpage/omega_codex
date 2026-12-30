import Gln.GaussianModel.FormsAsCovers.PresentedModules.Heart.TwistClass
import Gln.GaussianModel.FormsAsCovers.PresentedModules.ThickComplexes.Cuts
import Gln.GaussianModel.FormsAsCovers.ShearedStability.MapToLine

noncomputable section
namespace FormsAsCovers.Summit.Transport
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes FormsAsCovers.Language Real Finset ZeroObject
open RamanujanBound.Descent (cone)
open FormsAsCovers.Shear (tw sec)
open Language.Thick (coh)

section
variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

inductive Made (σ : Stability D) (X : D) : D → Prop
  | base : Made σ X X
  | iso {A B} : Made σ X A → (A ≅ B) → Made σ X B
  | sum {A B} : Made σ X A → Made σ X B → Made σ X (A ⊞ B)
  | sub {A E B} : Made σ X E → IsExt A E B → σ.above (-(2 * π / 3)) B → Made σ X A
  | quot {A E B} : Made σ X E → IsExt A E B → σ.below (π / 6) A → Made σ X B

def IsPart (σ : Stability D) (X E : D) : Prop := Made σ X E ∧ σ.Between (-(2 * π / 3)) (π / 6) E

end

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R]

def size (h : G) (X : 𝔸.Mod R) : ℝ := ∑ n ∈ range (r + 1), ∑' j, len ((coh j X).obj (n • h))

def loss (h g : G) (s : B) (X : 𝔸.Mod R) : ℝ := ∑ n ∈ range (r + 1), ∑' j, isoError ((coh j X).act (n • h) (n • h + g) s)

def thin (U : Set B) (h g : G) (X : 𝔸.Mod R) : ℝ := ⨆ s : {s // s ∈ U ∧ s ∈ 𝒜 g}, loss h g s.1 X

structure IsRoof (h g : G) (η : ℝ) {O X : 𝔸.Mod R} (u : O ⟶ X ⊞ X) : Prop where
  graph : size h (cone (u ≫ biprod.fst)) ≤ η
  spans : ∃ (T : 𝔸.Mod R) (k : ℕ) (γ : Fin k → (T ⟶ O)) (z : Fin k → Subring.center B), size h (cone (∑ i, γ i ≫ u ≫ sec (z i) g _)) ≤ η

variable [Module ℝ G] (A : Rich 𝔸)

def Dom (h g : G) : Prop := h + g ∈ A.nef ∧ h - g ∈ A.nef

def IsAmple (h : G) : Prop := ∃ c > (0 : ℝ), h - c • 𝔸.h ∈ A.nef

def Regular (h : G) (X : 𝔸.Mod R) : Prop := ∀ ⦃g⦄, Dom A h g → ∀ j ≠ 0, X.obj.hl g j = 0

structure IsFrame (h : G) (C : ℝ) (σ : Stability (𝔸.Mod R)) : Prop where
  one_le : 1 ≤ C
  complete : Shear.IsComplete σ
  mass_le (X) : σ.mass X ≤ C * size h X
  le_mass (X) : size h X ≤ C * σ.mass X
  turns {δ : ℝ} {g} : 0 ≤ δ → Dom A (δ • h) g → σ.Turns σ.toSlicing (tw 𝔸 R g).obj (C * δ)
  narrow {X} : Regular A h X → σ.Between (-(1 / 10)) (1 / 10) X
  cut {X Y Z θ g} {δ : ℝ} (s) : IsExt X Y Z → σ.below (θ + 2 * π / 3) X → σ.above θ Z → 0 ≤ δ → δ ≤ 1 → Dom A (δ • h) g →
    loss h g s X ≤ C * (loss h g s Y + δ * size h Y)
  moves {X : 𝔸.Mod R} {g : G} {δ : ℝ} : 0 ≤ δ → δ ≤ 1 → Dom A (δ • h) g → ‖σ.Z ((tw 𝔸 R g).obj X) - σ.Z X‖ ≤ C * δ * σ.mass X

end FormsAsCovers.Summit.Transport

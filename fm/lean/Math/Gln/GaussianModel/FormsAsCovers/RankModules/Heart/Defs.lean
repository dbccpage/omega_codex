import Gln.GaussianModel.FormsAsCovers.ShearedStability.Defs

noncomputable section
namespace FormsAsCovers.Labels
open CategoryTheory Limits Real Set RamanujanBound RamanujanBound.Slicing FormsAsCovers.Shear

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D]

structure Twists (σ : Stability D) (J : Type) (β : ℝ) (size : ℝ → ℕ) where
  T : J → D ⥤ D
  [commShift : ∀ a, (T a).CommShift ℤ]
  [triangulated : ∀ a, (T a).IsTriangulated]
  [equivalence : ∀ a, (T a).IsEquivalence]
  first : J
  last : J
  unit : T first ≅ 𝟭 D
  sec (a b : J) : AddSubgroup (T a ⟶ T b)
  divisible {n : ℤ} : n ≠ 0 → ∀ E : D, IsIso (n • 𝟙 E)
  small : β ∈ Ioc 0 (1 / 2)
  below_twist (a) {θ E} : σ.below θ E → σ.below θ ((T a).obj E)
  above_of_last (a) {θ E} : σ.above θ ((T last).obj E) → σ.above θ ((T a).obj E)
  above_last {θ E} : σ.above θ E → σ.above (θ - 1) ((T last).obj E)
  mass_twist (a E) : β * σ.mass ((T a).obj E) ≤ σ.mass E
  steep : Steep σ (fun E => Shear.rank σ ((T last).obj E)) β
  gen (a) {w : ℝ} : 0 < w → ∃ s : Fin (size w) → (T first ⟶ T a), (∀ i, s i ∈ sec first a) ∧
    ∀ {E Q} (q : (T a).obj E ⟶ Q), σ.below (π / 2 - w) E → σ.above (-(π / 2)) Q → (∀ i, (s i).app E ≫ q = 0) → q = 0
  cogen (a) {w : ℝ} : 0 < w → ∃ s : Fin (size w) → (T a ⟶ T last), (∀ i, s i ∈ sec a last) ∧
    ∀ {E Y} (y : Y ⟶ (T a).obj E), σ.above (-(π / 2) + w) ((T last).obj E) → σ.below (π / 2) Y → (∀ i, y ≫ (s i).app E = 0) → y = 0

attribute [instance] Twists.commShift Twists.triangulated Twists.equivalence

def margin (β : ℝ) : ℝ := β ^ 4 / 30

namespace Twists
variable {σ : Stability D} {J : Type} {β : ℝ} {size : ℝ → ℕ} (W : Twists σ J β size)

def tilt (l : ℝ) (E : D) : ℝ := Shear.rank σ ((W.T W.last).obj E) - l * Shear.rank σ E

structure Regular (E : D) : Prop where
  below : σ.below (π / 2) E
  above : σ.above (-(π / 2)) ((W.T W.last).obj E)

structure Good (M : D) where
  {obj quot : D}
  ι : obj ⟶ M
  p : M ⟶ quot
  tri : IsTri ι p
  below : σ.below (π / 2) obj
  above : σ.above (-(π / 2)) ((W.T W.last).obj quot)

instance (M : D) : Preorder (W.Good M) where
  le B C := ∃ f, f ≫ C.ι = B.ι
  le_refl _ := ⟨𝟙 _, by simp⟩
  le_trans _ _ _ := fun ⟨f, a⟩ ⟨g, b⟩ => ⟨f ≫ g, by simp [a, b]⟩

end Twists
end FormsAsCovers.Labels

import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Ranks.RankExtension
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Ranks.NearlyRegularQuotient

noncomputable section
namespace FormsAsCovers.Summit.Generic
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes FormsAsCovers.Language Transport Filter Topology Finset GenericFibreTheory.Rational Robustness.Ranks Grand.GradedComplexes
open Language.Thick (coh)
variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} {𝔸 : Axes 𝒜 r}
  {R : Type} [Ring R] [BigLength R]

def matrix (M : GrMod 𝒜 (ModuleCat.{0} R)) {α β : Type} [Fintype α] (a : α → G) (b : β → G) (s : α → β → B) : (∀ i, M.obj (a i)) →ₗ[R] ∀ j, M.obj (b j) :=
  .pi fun j => ∑ i, (M.act (a i) (b j) (s i j)).hom ∘ₗ .proj i

def NearCommonModule (κ : Kind 𝒜) (h : G) (N : ℕ) (M M' : GrMod 𝒜 (Spaces R)) (η : ℝ) : Prop := ∃ (Z : _) (u : Z ⟶ M) (v : Z ⟶ M'), ∀ n ∈ Icc 1 N,
  (κ.Inverts Z (n • h) ∧ κ.Inverts M (n • h) ∧ κ.Inverts M' (n • h)) ∧ isoError (u.app (n • h)) ≤ η ∧ isoError (v.app (n • h)) ≤ η

variable [Module ℝ G] (A : Rich 𝔸) (κ : Kind 𝒜) (h : G)

structure IsNear (N : ℕ) (M : GrMod 𝒜 (Spaces R)) (Q : 𝔸.Mod R) (η : ℝ) : Prop where
  has : κ.Has h Q
  roof : NearCommonModule κ h N M (coh 0 Q) η
  irreg : ∀ n ∈ Icc 1 N, Frame.irreg Q (n • h) ≤ η

variable (𝔸) in
abbrev Test := ∀ ⦃R : Type⦄ [Ring R] [Algebra ℚ R] [BigLength R], 𝔸.Mod R → ℝ

def IsDegree (t : Test 𝔸) (y : Form 𝒜) : Prop := ∃ f : G →₀ ℝ, ∀ ⦃R : Type⦄ [Ring R] [Algebra ℚ R] [BigLength R] ⦃E : 𝔸.Mod R⦄,
  κ.Has h E → Kills y (𝟙 E.obj) → t E = f.sum fun a x => x * E.obj.chi a

structure IsPiecewise (t : Test 𝔸) : Prop where
  add (R : Type) [Ring R] [Algebra ℚ R] [BigLength R] : κ.IsAdditive h (t (R := R))
  chain : ∃ z ∈ κ.kill, ∀ δ > (0 : ℝ), Dom A (δ • h) z.g → ∃ (k : ℕ) (y : ℕ → Form 𝒜) (d : ℕ → G), (∀ i, (y i).g = d (i + 1) - d i) ∧
    (∀ i ≤ k, Dom A ((2 * δ) • h) (d i)) ∧ z ∣ ∏ i ∈ range k, y i ∧ ∀ i, IsDegree κ h t (y i)

def IsNatural (t : Test 𝔸) : Prop := ∃ s : ℕ → Test 𝔸, (∀ l, IsPiecewise A κ h (s l)) ∧ ∀ ε > 0, ∃ n, ∀ ⦃R : Type⦄ [Ring R] [Algebra ℚ R] [BigLength R] ⦃E : 𝔸.Mod R⦄,
  κ.Has h E → |t E - ∑ l ∈ range n, s l E| ≤ ε * size h E

end FormsAsCovers.Summit.Generic

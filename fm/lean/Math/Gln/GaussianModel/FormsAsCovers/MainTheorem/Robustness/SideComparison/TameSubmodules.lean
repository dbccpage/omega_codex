import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SideComparison.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankFunctions.Defs

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Robustness
open Grand.Limit Set Values
open QuaternionForms (Rk)
open scoped NNReal

@[simps] def Sub.pull {G G' B B' S S' R V : Type} [AddCommGroup G] [AddCommGroup G'] [Ring B] [Ring B'] [SetLike S B] [SetLike S' B'] {𝒜 : G → S} {𝒜' : G' → S'} [Ring R]
    [AddCommGroup V] [Module R V] {φ : B →+* Module.End R V} {φ' : B' →+* Module.End R V} (A : Sub 𝒜 φ) (χ : G' → G)
    (h : ∀ ⦃a b x⦄, x ∈ 𝒜' (b - a) → ∃ y ∈ 𝒜 (χ b - χ a), φ y = φ' x) : Sub 𝒜' φ' :=
  ⟨fun D => A.row (χ D), fun _ _ _ m => let ⟨_, i, e⟩ := h m; e ▸ A.stable i⟩

namespace Join.Side
variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} (𝕋 : Summit.Near.EvenSiteBaseChange X.self) (A : Side X H 𝕋.base.Cᵐᵒᵖ) (p : Deg H)

def HasFreeCover (B : ℝ) (top : ℝ := d + 2) : Prop := ∃ (Γ : Bed H 𝕋) (M j : _) (f : M ⟶ A.G.mod A.N), Γ.R.IsRowMatrixModel M j ∧ (∀ ⦃a v : Deg H⦄, Weak.ample H a → IsConvex v.1 → Hall Γ.R a v 0) ∧
  (∀ a, Function.Surjective (f.app a)) ∧ ∀ x ∈ Icc 1 top, Γ.R.dim (x • p) ≤ B

def NearlyAnnihilatesRows (D : Set (P → ℝ)) (k R : ℕ) (η : ℝ≥0) : Prop := ∃ J ≤ A.G, (∀ j ∈ Icc 1 k, ∀ g : Deg H, g.1 ∈ D → A.G.row (j • p) ≤ J.row (j • p + g)) ∧
  Rk (J.row (R • p)) (A.N.row (R • p)) ≤ η

structure IsTame (D : Set (P → ℝ)) (k R n : ℕ) (θ B : ℝ) (δ η : ℝ≥0) : Prop where
  finite : A.G.IsFinite
  le : A.N ≤ A.G
  jump : ∀ t ∈ Icc (1 / 8 : ℝ) (2 * n + 2), Rk (A.G.row ((t + θ) • p)) (A.G.row ((t - θ) • p)) ≤ δ
  bed : A.HasFreeCover 𝕋 p B
  dies : A.NearlyAnnihilatesRows 𝕋 p D k R η

variable {p} in
structure IsRegular (am : Transport.IsAmple (X.self.all.rich H) p) (n : ℕ) (ξ s : ℝ) (η : ℝ≥0) : Prop where
  regularDefectLe : ∀ x ∈ Icc (1 / 2 : ℝ) n, Ranks.koszulHomologyLength₃ am.axes (A.G.sp A.N) (x • p) ≤ η
  len : ∀ j ∈ Icc 1 n, RamanujanBound.len ((A.G.sp A.N).obj (j • p)) ≤ s
  dense ⦃a b : ℝ⦄ : 1 / 8 ≤ a → b ∈ Icc a (a + ξ) → b ≤ n + 1 →
    Rk (A.G.row (b • p)) (A.G.row (a • p) ⊔ A.N.row (b • p)) ≤ η ∧ Rk (A.G.row (a • p) ⊓ A.N.row (b • p)) (A.N.row (a • p)) ≤ η

end Join.Side
end FormsAsCovers.Summit.Robustness

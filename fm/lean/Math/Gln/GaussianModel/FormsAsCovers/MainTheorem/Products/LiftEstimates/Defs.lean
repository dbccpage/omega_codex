import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.NearlyRegular.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.NearlyRegular.HomologyLengths
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.SecondLift.Defs

noncomputable section

namespace FormsAsCovers.Summit.Products.First

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit RamanujanBound Finset Rough
open Transport (mapRank Dom IsAmple)

variable {P κ : Type} [Divisors P] {d m C : ℕ} {X : Summit.Model P d} {Y Y₁ Y' : X.Over} {H : (convex P).Convex} {M : Y.Mod H} {M₁ : Y₁.Mod H} {M' : Y'.Mod H} {w : ℝ} {a s : Deg H}
  {ν : PolyFun (Deg H) →ₗ[ℝ] ℝ}

def copied (f : Rough.Copy w M M') (V : Submodule Y.Cᵐᵒᵖ (κ → M.obj a)) : Submodule Y'.Cᵐᵒᵖ (κ → M'.obj a) :=
  ⨆ (u : κ → M.obj a →ₗ[Y.Cᵐᵒᵖ] M.obj a) (_ : ex (LinearMap.pi u).range V = 0), (LinearMap.pi fun i => f.lim a a (u i)).range

variable [NeZero d]

def lifted {Y : X.Over} (ν : PolyFun (Deg H) →ₗ[ℝ] ℝ) (O : Y.Cx H) : Deg H → ℝ := fun a => ν (.shift a (GradedComplexes.hilbert O))

def LiesOn {Y : X.Over} (D : Deg H) (O : Y.Cx H) : Prop := ∃ k : ℕ, ((Y.all.axes H).toTwist _ (Y.all.cen (k • D) 1) (k • D)).app O.obj = 0

variable (m C s ν M₁ M') in
structure Raise where
  copy : Rough.Copy 1 M₁ M'
  hom {t : Deg H} : Shifted M₁ t → Shifted M' t
  hom_comp {α : Type} [Fintype α] {t a c : Deg H} {t₁ t₂ b : α → Deg H} (u : ∀ i, Shifted M₁ (t₁ i)) (v : ∀ i, Shifted M₁ (t₂ i))
    (w : Shifted M₁ t) : IsConvex a.1 → IsConvex c.1 → a + t = c → (∀ i, IsConvex (b i).1 ∧ a + t₁ i = b i ∧ b i + t₂ i = c) →
    (∀ D : Deg H, IsConvex D.1 → ∑ i, (v i).app (b i + D) (c + D) ∘ₗ (u i).app (a + D) (b i + D) = w.app (a + D) (c + D)) →
      ∑ i, (hom (v i)).app (b i) c ∘ₗ (hom (u i)).app a (b i) = (hom w).app a c
  cover (k : Fin m) (a : Deg H) : M'.obj (a + (k.1 + 1) • s) →ₗ[Y'.Cᵐᵒᵖ] M'.obj a
  onto {a : Deg H} : IsConvex (a - m • s).1 → ⨆ k, (cover k a).range = ((hom (.central M₁ 0 1)).app a a).range
  natural {k : Fin m} {t a b : Deg H} (u : Shifted M₁ t) : IsConvex (a - m • s).1 → IsConvex (b - m • s).1 → a + t = b →
    cover k b ∘ₗ copy.lim _ _ (u.app _ _) = (hom u).app a b ∘ₗ cover k a
  ρ : Hall.Angles.RankFn (Y₁.Cx H)
  isHeart : Near.Second.IsHeart C s ν ρ
  rank {α β : Type} [Fintype α] [Fintype β] {a : α → Deg H} {b : β → Deg H} (u : ∀ j i, Shifted M₁ (b j - a i)) (p q) :
    (∀ i, IsConvex (a i).1) → (∀ j, IsConvex (b j).1) → (mapRank fun j i => ModuleCat.ofHom ((hom (u j i)).app (a i) (b j))) =
      ρ.r (A := ⟨_, p⟩) (B := ⟨_, q⟩) (ObjectProperty.homMk (((Y₁.all.axes H).of _).map (Near.Second.matrix u)))

def Raise.row (L : Raise m C M₁ M' s ν) (f : Rough.Copy w M M₁) (Z : GradedSubmodules (power M κ)) (a : Deg H) : Submodule Y'.Cᵐᵒᵖ (κ → M'.obj a) :=
  ⨆ k : Fin m, (copied L.copy (copied f (Z.1 (a + (k.1 + 1) • s)))).map ((L.cover k a).compLeft κ)

end FormsAsCovers.Summit.Products.First

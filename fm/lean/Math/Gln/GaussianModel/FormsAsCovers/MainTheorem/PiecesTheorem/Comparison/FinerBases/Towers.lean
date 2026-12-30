import Gln.GaussianModel.FormsAsCovers.MainTheorem.MainTheorem.ChoicesExist
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Tower.GenericTowerComparison
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Tower.BaseIsCover
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.FinerBases.OverCoarseBase
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Subquotient.BaseChains

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Main
open Grand Grand.Limit FormsAsCovers.Graph FormsAsCovers.Close Filter Topology NumberField
open FormsAsCovers.Cover.ClassField (sqMap)

variable {G : Given} (X : Scene G)

structure Upper where
  surface : Total.Surface X.L G.n
  T : Total X.𝓖 X.𝓗 surface
  hom : X.T.Hom T
  full : T.IsFull
  [isCover : FormsAsCovers.Summit.Closed.IsCover surface.F]
  D : ℕ → LieCover X.Λ
  nested (i : ℕ) : ∀ᶠ j in atTop, D i ≤ D j
  exhausts : LieCover.Exhausts D surface.F
  𝓣 : surface.F.Two
  V : Set (GaussianFoundations.Laurent.Op surface.F.lin)
  B : FormsAsCovers.Near.Diagonal.Base 𝓣 V
  fixes (x : GaussianFoundations.Laurent.Op surface.F.Sq) : Prime.Yoneda.Fixes B x
  s (j : ℕ) : Set ((flow (D j).labels → ℝ) × (ℕ → InvertibleMatrixClass surface.F.Sq))
  ties : Prime.MatchesAllCovers B (D · |>.labels) s
  L : ℕ → GaussianFoundations.Lin
  [world (j : ℕ) : GaussianFoundations.World (L j)]
  [sheaves (j : ℕ) : GaussianFoundations.Sheaves (L j)]
  [places (j : ℕ) : GaussianFoundations.Places (L j)]
  R (j : ℕ) : GaussianFoundations.Integers.Realisation (D j).cover (L j)
  bands (j : ℕ) : Summit.Cover.Bands (n := Graph.base G.n) (R j) (D j).labels ∅ ((D j).q ∘ X.Fr) (Fibres.Finer.chainOf (hom.link X.target.square.full full).base)
  tights (j : ℕ) ⦃ψ : flow (D j).labels → ℝ⦄ : FormsAsCovers.Period.Profile ψ → letI W := (hom.link X.target.square.full full).base
    ∀ ε > 0, ∃ (x : ℕ → InvertibleMatrixClass surface.F.Sq) (χ : W.counted.E) (a b : ℝ), (ψ, x) ∈ s j ∧
      W.counted.monos.Mono χ (fun i => GaussianFoundations.Laurent.OpHom.ofFEmb (full.holds.restrict le_rfl 𝓣).emb (Grand.Volume.ofMap (x i).rep.1)) ∧
        Summit.Cover.IsTight (Fibres.Finer.chainOf W) (bands j).order ψ ε (fun v => -W.counted.val v χ) a b

attribute [instance] Upper.isCover Upper.world Upper.sheaves Upper.places

variable {X}

def Upper.of {F} {T : Total X.𝓖 X.𝓗 F} (g : X.T.Hom T) (target : T.IsTarget) {D} (h : LieCover.Rises X.Fr D T (Prime.AreTied X.L G.n)) : Upper X := by
  have := target.isCover; have full := target.square.full
  choose exhausts s tied all using h
  choose 𝓣 V B fixes ties using tied exhausts.le F.two
  choose L _ _ _ R bands near using fun j => all j (P := (g.link X.target.square.full full).base.Place) (·.1) (Fibres.Finer.isChains_link ..) (Fibres.Finer.isLow_link ..).extra
  refine { surface := F, T, hom := g, full, D, nested := exhausts.nested, exhausts, 𝓣, V, B, fixes, s := _, ties, L, R, bands, tights := fun j ψ prof ε pos => ?_ }
  obtain ⟨x, χ, a, b, mem, names, tight⟩ := near j ψ prof ε pos
  refine ⟨_, _, a, b, ⟨_, mem, rfl⟩, g.mono_equation X.target.square.full full le_rfl 𝓣 (χ := χ) (by simpa only [← InvertibleMatrixClass.emb_comp, Total.sqMap_comp] using names), ?_⟩
  convert tight using 2 with v
  exact neg_eq_iff_eq_neg.2 ((g.val_square _ full 0 χ v).trans (by simp))

variable {S : Finset (GaussianFoundations.Ideles.Place (Fld G.n))} {tower : Tower X S} (h : tower.Rises (Prime.AreTied X.L G.n))

def Tower.Rises.upper : Upper X := .of (.refl X.T) X.target h.own

theorem Tower.Rises.upper_D : h.upper.D = tower.towerLevels.C := rfl
theorem Tower.Rises.upper_T : h.upper.T = X.T := rfl

include h in
theorem Tower.Rises.exists_cofinal_seq_finer_bases : ∃ U : ℕ → Upper X, ∀ C : LieCover X.Λ, ∀ᶠ k in atTop, C.cover.field ≤ (U k).surface.F.field := by
  obtain ⟨C, -, cofinal⟩ := LieCover.exists_cofinal X.Λ
  choose F T g D rises le target using fun k => h.finer (C k)
  exact ⟨fun k => .of (g k) (target k) (rises k), fun C => (cofinal C).mono fun k l => (LieCover.le_iff_field.1 l).trans (le k)⟩

end FormsAsCovers.Summit.Main

import Gln.GaussianModel.FormsAsCovers.MainTheorem.MainTheorem.LiftPlaces
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Conclusion.MeanValue

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Main
open Filter Topology Choices GaussianFoundations.Laurent
open GaussianFoundations (Lin Site)
open Grand.Limit (IsConvex majorant)
open Grand (IsPolytope)
open Prime.Term (TestConstants Query)
open Prime.Interior (Sited Numbers)
open Products.Lat (grid Dir)

variable {G : Given} {C : Choices G} [C.HasGrids] {Q H} {F : C.Frame Q H}

variable (C) in
structure Choices.ExtraPolytope (D : C.T.P → ℝ) where
  (R B : C.T.P → ℝ)
  polytope : ∃ n U, IsPolytope U ∧ R = U ∘ C.total.val n
  mem : R ∈ Set.Icc 0 majorant
  round : IsConvex (B - D) ∧ R ≤ B
  edge : ℕ → C.T.P → ℝ
  plus (l : ℕ) : IsConvex (edge l) ∧ 0 ≤ edge l

structure Choices.ExtraPolytope.FactorPolytopeData {D} (P : C.ExtraPolytope D) (F : C.Frame Q H) (i : Fin 2) (p : Products.Lat.Point) where
  (D : Deg H) (z v : F.ι → Deg H)
  eq : D.1 = (P.B - P.R) ∘ C.place i
  spare (n : F.ι) : (∃ l, (z n).1 = P.edge l ∘ C.place i) ∧ 0 ≤ v n ∧ C.top.Negligible C.poles (v n) ∧ IsConvex (z n - v n).1 ∧ IsConvex (F.frame.deg p n - (z n - v n)).1

def liftWeight (d : ℕ) [NeZero d] (k : Fin (d + 1)) : ℝ := ((Far.Lift.numbers d).z k).re / (Far.Lift.huge d * (2 * (d + 1)))

namespace AssembledFrameData.Placing
open Grand Grand.Variety GaussianFoundations QuaternionForms

variable {𝔸 : C.base.counted.Atlas} {g : 𝔸.model.Hom C.total C.base.pull} {κ a π size letters y K ε cost η} {𝔅 : AssembledFrameData F g κ a π size letters y K ε cost η} {δ : Dials} {m : ℝ}
  (P : 𝔅.Placing δ m) (S : C.Shared 𝔸) (s : ℚ) (r : ℝ) (w : Prime.Weight C.Λ)

structure Follows {I D₁ D₂ z₁ z₂} (Z : ∀ x : 𝔅.𝒬.Spot, Sited I π D₁ D₂ z₁ z₂ F.L x) : Prop where
  place : P.place = fun x => (Z x).place
  padded (x) : F.IsPadded (Z x).f.ν
  row : P.k = fun x => I.A * 2 ^ π.Δ.i + (Z x).f.s
  twist : P.o = fun x n => (I.A * 2 ^ π.Δ.i) • (F.frame.deg (Products.Steps.tick .one π.q 1) n + (Z x).place.e n)

def HasWeightedLifts (B : ℝ) : Prop := ∀ {rows shared : Set Site} (count : (rows ∪ shared).Countable) (apart : Disjoint rows shared) [Algebra ℚ (Op (𝔅.home.tame w.zone count apart).L)]
  [∀ (c : (𝔅.home.ground w.zone count apart).Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)], rows.Infinite → shared.Infinite → ∀ x : Query.Task P.place, x.A ≤ cost → ∀ κ > 0, ∀ μ R D b j,
    (C.tower.towerLevels.C j).Carries w.ψ → ∀ᶠ n in F.frame.𝒰, ∀ (t : 𝔅.stand.TestedTerm w count apart x R) (fixed pos), t.n = n ∧ t.D = D ∧ t.b = b → P.Aimed S s r t →
      ∀ ⦃V⦄ ⦃σ : ℝ⦄, x.Rounds κ μ t.n V → |σ| = 1 → letI X := 𝔅.𝒬.site x.r x.g; letI mean X k := w.mean 𝔅.home.hosts (F.solution a X k j t.n V ∘ (C.tower.towerLevels.C j).q)
        t.LiftGrowthAndTest fixed pos j (liftWeight C.dim) (π.lift * σ) (fun N => mean (X.add (Dir.one.by 1)) (some 0) N - 𝔅.𝒬.M.l * mean X (some 0) N)
          (mean (X.add (Dir.one.by (P.place x.toSpot).later)) none) (ε * π.α / (256 * π.k) + 𝔅.stand.gap w B j ·) (π.α / 256 + 𝔅.stand.gap w B j ·)

end AssembledFrameData.Placing
end FormsAsCovers.Summit.Main

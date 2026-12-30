import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Walls.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Walls.Polarisations
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.Polarisation.BaseCoordinates

noncomputable section
namespace FormsAsCovers.Summit.Total
open Grand Grand.Limit FormsAsCovers.Graph Filter NumberField
open GaussianFoundations (Lin World)
open _root_.FormsAsCovers.Summit.Exact (IsBase Positions moved)
open FormsAsCovers.Near.Line (pt)
open Twin (π)

variable {n : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] {L : Lin} [World L] [Arith L] {𝓖 : Grand.Setting L n}
  {𝓗 : Grand.Setting L (Graph.base n)} {S : Surface L n} (T : Total 𝓖 𝓗 S)

def wall {P : Type} {k : ℕ} (Z : Positions P k × ℝ → ℝ) (s : ℝ) (x : P × ℝ) : ℝ := Real.exp (-s) * Z (Exact.place k (-s) x.1, Real.exp s * x.2)

abbrev withLine {P : Type} {r : ℕ} (s : Fin r → P → ℝ) : Fin (r + 1) → P × ℝ → ℝ := Matrix.vecCons pt (s · ∘ Prod.fst)

local notation "𝔷" => fun p => Chain.z (Pair.det (Prod.fst (place T p)))
local notation "𝔷′" => fun p => Chain.z (Chain.mirror (Pair.det (Prod.fst (place T p))))

theorem eventually_grids : ∀ᶠ A in T.counted.models, A.model.line.IsGrid (𝔷 ∘ Prod.fst) (withLine ![𝔷′]) ∧
    ∀ {h : T.HasSquare} {B} (k : h.Above A B), k.model.line.line.IsGrid (𝔷 ∘ π 0 ∘ Prod.fst ∘ Prod.fst) (withLine (withLine ![𝔷′ ∘ π 0])) :=
  T.eventually_isGrid.mono fun _ G => ⟨G.1.1.line, fun k => (G.2 k).1.line.line⟩

theorem eventually_areWalls : ∀ᶠ o in atTop, ∀ {k} {Z : Positions T.P k × ℝ → ℝ}, IsBase o (fun x : _ × ℝ => (moved k (T.place · |>.1) x.1).det) Prod.snd Z →
    IsConvex Z → 0 ≤ Z → ∀ A : T.counted.Atlas, (letI s := withLine ![𝔷′]; A.model.line.AreWalls (𝔷 ∘ Prod.fst) (s 1) s (wall Z)) ∧
      ∀ {h : T.HasSquare} {B} (k : h.Above A B), letI s := withLine (withLine ![𝔷′ ∘ π (b := T.under) 0])
        k.model.line.line.AreWalls (𝔷 ∘ π 0 ∘ Prod.fst ∘ Prod.fst) (s 2) s fun l x => wall Z l (π 0 x.1.1, x.1.2) + wall Z l (π 1 x.1.1, x.2) := by
  filter_upwards [T.eventually_isWall] with o h k Z base c z A
  obtain ⟨K, C, pos, walls⟩ := h base c z
  refine ⟨.of_line 0 pos.le (walls A), fun {h B} k => ?_⟩
  refine Model.AreWalls.add (W := fun l (x : (_ × ℝ) × ℝ) => wall Z l (π 0 x.1.1, x.1.2)) (W' := fun l x => wall Z l (π 1 x.1.1, x.2))
    (.of_line 1 pos.le fun l => (walls A l).imp fun t => .imp_right fun w => ?_) (.of_line 0 pos.le fun l => (walls A l).imp fun t => .imp_right fun w => ?_)
  · exact (w.pull (k.over.hom 0).line).pull k.model.line.toLine
  · exact ((w.pull (k.over.hom 1).line).pull k.model.toLine.line).mono fun x =>
      (congrArg (fun b => C * (Real.exp (-l) * b.1.z + b.1.mirror.z)) (x.1.1.base 1 0)).le

end FormsAsCovers.Summit.Total

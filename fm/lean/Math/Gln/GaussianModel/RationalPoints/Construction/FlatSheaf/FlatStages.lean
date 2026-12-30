import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Ensemble
import Gln.GaussianModel.RationalPoints.Construction.RegularSheaves.Defs

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat
open Lin.Sub Filter Topology
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] {U I ι : Type} [AddCommGroup U] [Module ℝ U]
  [ShiftRightModule c.spectrum U] [FiniteDimensional ℝ U] [Finite ι]

structure Member.Regular (m : Member c U ι) : Prop where
  regular : m.vars.Regular m.bot m.top
  χ_eq (x v) : m.χ x v = m.vars.euler m.top (m.probe x) (m.probe v) - m.vars.euler m.bot (m.probe x) (m.probe v)

structure Stage.Cover.Good {W : Stage c U} (E : W.Cover) (S : Set Site) (q : Form U) : Prop extends E.Small q where
  regular (m) : (E.member m).Regular
  on (m) : (E.member m).IsChainOnSites S
  centre (x) : W.sum (fun j => (W j).size * ((W j).form x - E.chern j x) ^ 2) ≤ q x ^ 2

def Stage.Cover.Moments {W : Stage c U} (E : W.Cover) (g : Form U) : Prop :=
  ∃ centre : E.M → Form U, ∀ x, W.sum (fun j => (W j).size * ((W j).form x - centre (E.index j).1 x) ^ 4) ≤ g x ^ 4

structure Stages.IsFlat (W : Stages c U I) (𝒰 : Ultrafilter I) (B : ℝ≥0∞) : Prop where
  size : Tendsto (fun n => (W n).size) 𝒰 (𝓝 1)
  moments : ∃ g : Form U, ∀ q : Form U, q.PosDef → ∀ᶠ n in 𝒰, ∃ E : (W n).Cover, E.Good W.sites q ∧ .ofReal E.size ≤ B ∧ E.Moments g

theorem Stages.IsFlat.cover {W : Stages c U I} {𝒰 B} (h : W.IsFlat 𝒰 B) (q : Form U) (p : q.PosDef) :
    ∀ᶠ n in 𝒰, ∃ E : (W n).Cover, E.Good W.sites q ∧ .ofReal E.size ≤ B := h.moments.elim fun _ k => (k q p).mono fun _ => .imp fun _ => .imp_right And.left

end GaussianFoundations.Points.Construction.Flat

import Gln.GaussianModel.RationalPoints.Construction.BellInequality.Defs
import Gln.GaussianModel.RationalPoints.Construction.BellInequality.GradedSheaves.Refinement

noncomputable section
namespace GaussianFoundations.Points.Construction
open Lin.Sub Filter Topology MeasureTheory Galois Poincare

namespace Flat.Stages
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.spectrum.Growth] {U I : Type} [AddCommGroup U] [Module ℝ U]
  [ShiftRightModule c.spectrum U] [FiniteDimensional ℝ U] (k : Type) [Field k] [Module k L.M] [Scalars k L]

structure Marked (W : Stages c U I) (𝒰 : Ultrafilter I) where
  lin : Lin
  [ranked : Ranked lin]
  [complete : Complete lin]
  [module : Module k lin.M]
  [linear : Linear k lin]
  limit : W.Limit 𝒰 k lin
  sheaf : FlatSheaf k U lin
  gives : limit.Gives sheaf
  chern (n : I) : (W n).J → Chern
  label : Label lin Chern
  labels : limit.Labels chern label

attribute [instance] Marked.ranked Marked.complete Marked.module Marked.linear
variable {k} {W₀ W : Stages c U I} {𝒰 : Ultrafilter I}

structure Link (R₀ : W₀.Marked k 𝒰) (R : W.Marked k 𝒰) (x v : U) (e : c.spectrum.N) extends Degeneration W₀ W where
  flat₀ : ∃ B : ℝ, W₀.IsFlat 𝒰 (.ofReal B)
  flat : ∃ B : ℝ, W.IsFlat 𝒰 (.ofReal B)
  centred₀ : W₀.Centred 𝒰 R₀.chern (fun n j => (V n (over₀ n j)).form) x v e
  centred : W.Centred 𝒰 R.chern (fun n j => (V n (over₁ n j)).form) x v e
  spec : Spec R₀.lin R.lin
  to_gr {ι : Type} [Finite ι] {X : W₀.Family ι} {Y} : R₀.limit.To X Y → R.limit.To (toDegeneration.gr X) (spec Y)

structure Regrading {W' : Stages c U I} (R : W.Marked k 𝒰) (R' : W'.Marked k 𝒰) extends Refinement W W' where
  flat : ∃ B : ℝ, W'.IsFlat 𝒰 (.ofReal B)
  chern (n j) : R'.chern n j = R.chern n (over₁ n j)
  law : R'.label.law = R.label.law
  spec : Spec R.lin R'.lin
  to_gr {ι : Type} [Finite ι] {X : W.Family ι} {Y} : R.limit.To X Y → R'.limit.To (toRefinement.gr X) (spec Y)

end Flat.Stages
end GaussianFoundations.Points.Construction

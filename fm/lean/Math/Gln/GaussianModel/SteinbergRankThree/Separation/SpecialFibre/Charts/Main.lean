import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Charts.Gauges
import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Charts.Tiles
import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Charts.Thickness

noncomputable section
namespace SteinbergRankThree.Separation.Coords
open GaussianFoundations

variable [Datum] {K : Lin} [Tensor K] [Complete K] {𝒞 : Coords K} (al : 𝒞.IsAlgebraic) (ι : Type) [Fintype ι] [Nonempty ι]

def IsAlgebraic.bezoutWitnessCostOfAlgebraic : 𝒞.BezoutWitnessCost ι := Classical.choice <|
  have ⟨C, p, k, V, Q, c, u, b⟩ := al.bezout ι
  ⟨⟨C, k, V, Q, p, c, u, b⟩⟩

def IsAlgebraic.charts : 𝒞.Charts ι where
  Sep := (al.bezoutWitnessCostOfAlgebraic ι).Sep
  zero _ _ _ := .zero
  mono h := h.mono
  add h := h.add
  bezout := ⟨_, (al.bezoutWitnessCostOfAlgebraic ι).pos, fun h => h.bezout⟩
  test a _ := (al.bezoutWitnessCostOfAlgebraic ι).sep_test a
  tiles F H _ := (al.bezoutWitnessCostOfAlgebraic ι).tiles F H

def IsAlgebraic.denominators : Denominators (al.charts Unit) where
  apart a _ := (al.bezoutWitnessCostOfAlgebraic Unit).sep_single a
  Deep P y c κ a b r := (al.bezoutWitnessCostOfAlgebraic Unit).Deep P (fun _ => y) c κ a b fun u u' => r (u ()) (u' ())
  zero _ _ _ _ := .zero
  mono h s e := h.mono s fun _ _ => e _ _
  add h := h.add
  cost h := h.cost
  bezout := ⟨_, (al.bezoutWitnessCostOfAlgebraic Unit).pos, fun h l s o n u e => by simpa using h.bezout l.le s o n (fun i _ => u i) e⟩
  test a s _ := (al.bezoutWitnessCostOfAlgebraic Unit).deep_test a s

theorem IsAlgebraic.thick : (al.charts ι).Thick := fun a => (al.bezoutWitnessCostOfAlgebraic ι).thick a

end SteinbergRankThree.Separation.Coords

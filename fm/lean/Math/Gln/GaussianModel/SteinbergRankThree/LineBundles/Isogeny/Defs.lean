import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.IsogenyMatrices
noncomputable section
namespace SteinbergRankThree.Isogeny
open GaussianFoundations GaussianFoundations.Laurent Equiv
variable {L : Lin} [Sited L]

structure Over (F : Class L) (t : ℚ) where
  site : Site
  (param i : Op L)
  u : Coeffs (Op L)
  param_mul : param * t.den = t.num
  mem : ∀ a ∈ {param, i} ∪ u.entries, F a.graph
  on_param : On ∅ param.graph
  on_i : On ∅ i.graph
  on_u : ∀ a ∈ u.entries, On {site} a.graph
  areCopies {ι : Type} [Fintype ι] [DecidableEq ι] (g : ι → Perm Site) : (g · site).Injective → AreCopies param i fun j => u.map (g j • ·)

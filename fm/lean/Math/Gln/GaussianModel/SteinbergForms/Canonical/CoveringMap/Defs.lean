import Gln.GaussianModel.SteinbergForms.Crossing.Sections.FibreSplitting
import Gln.GaussianModel.SteinbergForms.Crossing.Stokes.Defs
import Gln.GaussianModel.SteinbergForms.HodgeMetric.Lengths.Main
import Gln.GaussianModel.SteinbergForms.HodgeMetric.Lengths.VarietyAxioms

noncomputable section
namespace SteinbergForms.Sections.Covering
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Filter Topology Filling Cover
variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P : Type} [MulAction G P] {S : Variety Ω G P} {v : S.Var}

attribute [instance] Covering.group Covering.action Covering.generating

structure Pulls {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} (C : Covering v Y) (Φ : Width →L[ℝ] Width) : Prop where
  pulls {𝒜} (h : C.var.IsForms (hyperfilter ℕ) 𝒜) : Lengths.Pulls C.φ h C.ergodic Φ
  framed : ∃ F : Framed Y C.V C.φ.pt, ∀ w, F.width (Φ w) = w

def Joined {K : Fin 2 → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] {Y : ∀ i, Fibre n (K i)} (𝒜 : Annulus Y) (C : ∀ i, Covering v (Y i)) (w : Width) : Prop :=
  ∃ᶠ ψ in G.thin, ∃ r, ∀ η > 0, ∃ (α : Type) (_ : Fintype α) (B : Fin 2 → α → SteinbergForms.Frame Ω G P) (Q : ∀ i, Partition (K i) α),
    (∀ i k, B i k ∈ v.frames ∧ (B i k).width = w ∧ (B i k).unit = r ∧ Disjoint (Y i).sites (B i k).sites ∧ On ((Y i).sites ∪ ⋃ l, (B i l).sites)ᶜ (Q i k)) ∧
      𝒜.Meets (fun i y => (Q i).mix fun k => ((C i).hom.frame (B i k)).K ((C i).φ.pt y) ψ) η

end SteinbergForms.Sections.Covering

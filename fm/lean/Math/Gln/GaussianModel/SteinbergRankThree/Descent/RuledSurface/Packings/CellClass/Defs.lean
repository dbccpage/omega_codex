import Gln.GaussianModel.SteinbergRankThree.Surface.Variety

noncomputable section
namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology
variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} (v : S.Var) [v.Pointed]

def IsCellClass (x : P) (ζ : Profile G) (e : v.variety.Cl) : Prop := ∃ C, ∀ T ∈ v.frames, ∀ t : ℝ, 0 ≤ t → C * t ≤ T.width →
  Tendsto (fun α => v.variety.cls (sys (T.K x (t • ζ)) (T.K v.pt α))) (thin G) (𝓝 (T.width • v.H - t • e))

def cell (x : P) (ζ : Profile G) : v.variety.Cl := Classical.epsilon (v.IsCellClass x ζ)

end SteinbergRankThree.Surface.Var

import Gln.GaussianModel.SteinbergForms.Canonical.Twins.FormsToJets

namespace SteinbergForms.Canonical.PairedFactors
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filling
open Cover.Lengths (value)
variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {ι : Type} [Fintype ι]

structure Window (Y : Fibre n K) (σ : Scales) (D θ γ δ : ℝ) (w : Width) (B : Y.Pt → K.Sub ι) where
  sites : Set Site
  H : Y.Pt → K.Mod ι
  J : K.Mod ι
  M : K.Mod (ι × Fin (Y.dim (σ.div fun _ => δ)))
  countable : sites.Countable
  off : Disjoint Y.sites sites
  weighs : Weighs Y H J
  on (y) : Lies sites (H y)
  le : M ≤ (lat (Y.frame _)).right ι
  jets (E) : ((Y.gauss.jet _ E).right ι).act M ≤ J.left _
  near : (Y.gauss.mean fun y => dep D (H y) (sub (B y))) ≤ γ * θ
  long : ∀ v ≥ w + fun _ => δ, θ * (rk (Y.frame (σ.div w)) - γ * rk (Y.frame (σ.div v))) ≤
    dep (D + θ) (((Y.gauss.jet _ (σ.div v)).right ι).act M) ((sub (value Y B)).left _)

end SteinbergForms.Canonical.PairedFactors

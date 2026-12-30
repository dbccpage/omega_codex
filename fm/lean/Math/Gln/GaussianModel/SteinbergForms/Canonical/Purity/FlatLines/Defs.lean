import Gln.GaussianModel.SteinbergForms.Canonical.Purity.Lech.Defs
import Gln.GaussianModel.SteinbergForms.Canonical.Twins.LengthsAtDepth

namespace SteinbergForms.Canonical.Folding.Flats
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology Filling Lin.Sub
open SteinbergRankThree (Bop)

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo]

structure Corners {K : Lin} [Tensor K] [ValuedField K] (Y : Fibre n K) (B : Y.Pt → K.Sub Unit) (a w : Fin 2 → ℝ) (δ : ℝ)
    (c : (Fin 2 → Fin n) → Y.Pt → Bop K) : Prop where
  integral (J) : Y.gauss.Integral (.corner a J - .std n w) (c J)
  agree (J) : (Y.gauss.mean fun y => exc (Bop.val (c 0 y - c J y)).range (B y)) ≤ δ

variable {G : DimGroup} {Φ : Type} [Group Φ] [TopologicalSpace Φ] {E Ω : Lin} [Tensor E] [Complete E] [Tensor Ω] [Complete Ω] [IsRich Ω] {𝓕 : Functions G Φ E Ω}
  (𝓜 : 𝓕.Framed) [𝓜.S.Smooth] {I : Type} (𝒰 : Ultrafilter I) {K : I → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)]
  {Y : ∀ i, Fibre n (K i)} (C : ∀ i, Sections.Covering 𝓜.v (Y i)) (M : I → ℝ) (Ψ : Width →L[ℝ] Width)

def Tight (T : SteinbergForms.Frame Ω G 𝓜.P) (ℛ : Filter ℝ) : Prop := ∀ Z, 𝓜.v.const Z → IsCompl T.space Z → ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ ψ in G.thin, ∃ a, ∃ θ > 0,
  ∀ᶠ r in ℛ, ∀ δ > 0, ∀ᶠ i in 𝒰, ∃ c,
    letI B y := Map.point (C i) y (𝓕.act (𝓕.Fr fun _ => r) (T.K 𝓜.v.pt ψ ⊔ Z))
    letI t := θ * Real.exp r * M i
    Corners (Y i) B (Real.exp r • a) ((Real.exp r * (1 - ε)) • Ψ T.width) δ c ∧
      (1 - ε) * (T.unit * ψ.area) * t ≤ (Y i).gauss.mean fun y => PairedFactors.dep t (c 0 y).lattice (sub (B y))

end SteinbergForms.Canonical.Folding.Flats

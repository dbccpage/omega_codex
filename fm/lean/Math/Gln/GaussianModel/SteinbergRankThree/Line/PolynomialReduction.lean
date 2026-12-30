import Gln.GaussianModel.SteinbergRankThree.Line.PoleFrames
import Gln.GaussianModel.MaassForms.Line.ReducedFrames

noncomputable section
namespace SteinbergRankThree.Line
open GaussianFoundations Maass Adic Filter Topology Polynomial
variable {K : Type} [Field K] [NumberField K] {v : Ideles.Place K} {σ : Scale} {E : Type} [NormedField E] (F : Embedding v E) {k : Lin} [Tensor k] (𝒜 : Adic σ E k)

export Maass.Line (Coords multiples mem_multiples)

structure Reduces (B : Coords σ E) (r : σ → ℤ) (mark : σ → Shift v) (d : σ → ℕ) (T : Frame k (Shift v) (Away v)) : Prop where
  le_range : ∀ᶠ i in σ.𝒰, degreeLT E (d i) ≤ LinearMap.range (B.poly i)
  tendsto : Tendsto (fun i => d i / ((Ideles.pnorm v : ℝ) ^ r i * σ.N i)) σ.𝒰 (𝓝 T.width)
  sites : T.sites = B.chart.sites
  K_eq (D) : T.K D = B.red 𝒜 fun i => multiples (F.zeros (orders (r i) (σ.N i) (mark i • D))) (d i)

end SteinbergRankThree.Line

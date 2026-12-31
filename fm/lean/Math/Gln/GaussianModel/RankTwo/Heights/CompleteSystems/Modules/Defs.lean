import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.SystemModule
import Gln.GaussianModel.RankTwo.Heights.LimitLinearSeries.FinitePrecisionModules
import Gln.GaussianModel.RankTwo.Congruence.Defs

noncomputable section
namespace RankTwoForms.Heights.Complete
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Component Points Filter Topology MeasureTheory Set

variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K}

structure Pads (S : GenericSurface Ω) where
  sites : Set Site
  countable : sites.Countable
  kernel : ℕ → Ω.Sub Unit
  lt (n) : kernel n < ⊤
  on (n) : On sites (kernel n)
  price : ℕ → ℝ
  pos (n) : 0 < price n

variable (𝔭 : Pads S) (Q : Sample S f) {𝓢 : Surface K Q.P}

def Pads.sys (n : ℕ) : Sys Ω := Maass.sys ⊤ (𝔭.kernel n)

variable (𝓢) in
structure Pads.At (σ : ℝ) (n : ℕ) (V : Space K Q.P) : Prop extends V.Valid where
  sites : V.sites = 𝔭.sites
  source : V.source = ⊤
  rank : V.rank = (𝔭.sys n).rank
  values : (Q.near σ).Values (𝓢.w + 𝓢.g) (fnOver S (nearEmb S f σ) (𝔭.kernel n)) V.kernel

structure Choice (𝓕 : Frames 𝓢) (φ : Lattices.Lat → ℝ) (v : ℝ) (θ₀ : ℕ → ℝ) (cheap : ℕ → ℝ → ℝ → ℝ → (ℕ → K.Sub (Unit ⊕ Unit)) → Prop) extends Congruence.Kinds φ where
  r_eq (k) : r k = k + 1
  (θ μ cost : ℕ → ℝ)
  θ_mem (k) : θ k ∈ Ioc 0 1
  tendsto : Tendsto θ atTop (𝓝 0)
  deep : θ₀ ≤ᶠ[atTop] θ
  vol : ∀ᶠ k in atTop, (toKinds.kind k).Valid ∧ 𝓕.vol (toKinds.kind k) = μ k * r k ^ 2 ∧ μ k ∈ Icc v 2
  thin : ∀ ε > 0, ∀ᶠ k in atTop, letI τ := toKinds.kind k; τ.k ≤ ε * r k ^ 2 ∧ ∫ Λ, τ.m Λ ∈ Icc (τ.k - 1) τ.k
  raise : ∀ ε > 0, ∀ᶠ k in atTop, 𝓕.vol ((toKinds.kind k).raise (θ k)) ≤ (μ k + ε) * r k ^ 2
  add : ∀ ε > 0, ∀ᶠ ζ in 𝓝[>] 0, ∀ᶠ k in atTop, 𝓕.vol ((toKinds.kind k + ⟨ζ * r k ^ 2, ζ, 0, ζ⟩).raise (θ k)) ≤ (μ k + ε) * r k ^ 2
  V : ℕ → ℕ → Space K Q.P
  pads (k n) : 𝔭.At Q 𝓢 (r k ^ 2) n (V k n)
  Λ : ℕ → ℕ → ℝ
  price (k n) : Λ k n ∈ Icc (𝔭.price n) (2 * 𝔭.price n)
  Ψ : ℕ → ℕ → K.Sub (Unit ⊕ Unit)
  alike (m : ℕ) : ∀ ε > 0, ∀ᶠ k in atTop, ∀ᶠ y in 𝓕.complete (toKinds.kind k), Disjoint 𝔭.sites y.1.sites → Lies y.1.sites y.2 →
    letI l := (toKinds.kind k).k + θ k
    letI R := y.1.rel 𝓢 l (4 * r k ^ 2) y.2
    FinModule.Alike 𝔭.sites (ε * θ k * (μ k * r k ^ 2))
      ⟨y.2, fun n : Option (Fin m) => n.elim R fun n => (V k n • y.1).rel 𝓢 l (Λ k n * r k ^ 2) ((V k n).lat * y.2) ⊔ R, y.1.κ * y.1.rank⟩
      (.presented (θ k) (μ k * r k ^ 2) fun n => n.elim ⊥ (Ψ k ·))
  eventuallyBound (m : ℕ) : ∀ ε > 0, ∀ᶠ k in atTop, cheap m (θ k) ε (cost k) (Ψ k)
  cost_le : ∀ ε > (0 : ℝ), ∀ᶠ k in atTop, cost k ≤ r k ^ (2 + ε)

end RankTwoForms.Heights.Complete

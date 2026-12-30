import Gln.GaussianModel.Foundations.Statement.Nullstellensatz.MeanField

noncomputable section
namespace GaussianFoundations.Nullstellensatz
open Galois Equiv Filter Topology Set MeasureTheory

structure Mixture (P : Spins) (K : Lin) [Sited K] where
  T : Type
  [topology : TopologicalSpace T]
  [compact : CompactSpace T]
  [t2 : T2Space T]
  [measurable : MeasurableSpace T]
  [borel : BorelSpace T]
  μ : Measure T
  [prob : IsProbabilityMeasure μ]
  [full : μ.IsOpenPosMeasure]
  E : T → Extension K
  ρ (t : T) : RankOneConstantFlag (E t).Ω
  flat (t) : FlatExt (E t).j
  state (t) : IsState (P.sites {0}) (ρ t)
  continuous_entropy : Continuous fun t => entropy (ρ t)
  continuous_pair {d} {C : RankOneConstantFlag K} : P.IsTest d C → Continuous fun t => Flag.pair (P.statePower (ρ t) d) (img (E t).j.toEmb C)

attribute [instance] Mixture.topology Mixture.compact Mixture.t2 Mixture.measurable Mixture.borel Mixture.prob Mixture.full

structure Spins.Exchangeable (P : Spins) {K : Lin} [Sited K] (a b : ℝ) (m : ℕ) (σ : RankOneConstantFlag K) : Prop where
  state : IsState (P.sites (Iio m)) σ
  positive : ∃ ε > 0, σ.LawSupportedIn (Ici ε)
  symmetric (π : Perm (Fin m)) : img (P.shuffle π) σ = σ
  bounds : ∃ v < m, ∃ τ, IsState (P.sites (Iio m \ {v})) τ ∧ a • τ ≤ σ ∧ σ ≤ b • τ

def DeFinettiForSubspaces : Prop := ∀ (K : Lin) [Tensor K] [Complete K], Rich K → ∀ (P : Spins) (a b : ℝ) (σ : ℕ → RankOneConstantFlag K) (𝒰 : Ultrafilter ℕ),
  0 < a → a ≤ b → ↑𝒰 ≤ (atTop : Filter ℕ) → (∀ᶠ m in 𝒰, P.Exchangeable a b m (σ m)) → ∃ M : Mixture P K,
    ((∃ Θ, ∀ X : K.Sub Unit, turn Θ X = P.copy 1 X) → ∀ t, (M.E t).IsFlat) ∧
    (∀ t, (M.ρ t).LawSupportedIn (Icc (a / b) (b / a))) ∧
    (∃ h ≤ ∫ t, entropy (M.ρ t) ∂M.μ, Tendsto (fun m => entropy (σ m) / m) 𝒰 (𝓝 h)) ∧
    (∀ d C, P.IsTest d C → ∃ c ≤ ∫ t, Flag.pair (P.statePower (M.ρ t) d) (img (M.E t).j.toEmb C) ∂M.μ,
      Tendsto (fun m => Flag.pair (σ m) C) 𝒰 (𝓝 c)) ∧
    ∃ r : M.T → ℝ, Integrable r M.μ ∧ (∀ t, (M.ρ t).LawSupportedIn (Icc 0 (r t))) ∧ ∫ t, r t ∂M.μ ≤ b

end GaussianFoundations.Nullstellensatz

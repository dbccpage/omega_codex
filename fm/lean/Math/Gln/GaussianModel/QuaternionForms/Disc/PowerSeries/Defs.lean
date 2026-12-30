import Gln.GaussianModel.QuaternionForms.Disc.Defs

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory
open scoped ENNReal PowerSeries

variable {F E ι : Type} [VField F] [VField E]

def LevelLE (I J : RIdeal (MvPowerSeries ι (𝒪 E))) : Prop := ∀ (N : ℕ) (s : ℝ), SLen I (J ⊔ deep s ⊔ ⨆ i, img (MvPowerSeries.X i ^ N)) = 0

def LevelClosed (J : RIdeal (MvPowerSeries ι (𝒪 E))) : Prop := ∀ I, LevelLE I J → I ≤ J

def ConstReduction (K : RIdeal (𝒪 F)⟦X⟧) : Prop := ∃ f, img f = K ∧ ∀ m, ∃ c ∈ consts F, rks 0 ((PowerSeries.coeff m f : 𝒪 F) - c : F) = 0

def DefinedOver (L : ConstSubfield F) (K : RIdeal (𝒪 F)⟦X⟧) : Prop :=
  ∀ φ : (Const F)⟦X⟧, ∃ a ∈ L, ∀ b : 𝒪 F, (𝒪.ofConst F).series φ * PowerSeries.C b ∈ K ↔ a * b = 0

def SeriesSpace.measure (T : SeriesSpace F) (K : RIdeal (𝒪 F)⟦X⟧) : Measure (Pt (Pair F)) := Classical.epsilon fun μ =>
  μ.Regular ∧ (∀ᵐ p ∂μ, (ConfigurationRing.var F 1).depthAt p = 1) ∧ ∀ a, a ⫫ T.frames → a ⫫ K → SLen ⊤ (K ⊔ img (T.pair a)) = ∫⁻ p, p.len a ∂μ

def PreDisc.Generated {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] [VComplete F] {S : Scaling F D} (Δ : PreDisc S) : Prop :=
  ∀ L : ConstSubfield F, (∀ P, DefinedOver L (Δ.K P)) → ∀ (a : F) (s : ℝ), ∀ ε > 0, ∃ b ∈ L, rks s (a - b) < ε

end QuaternionForms

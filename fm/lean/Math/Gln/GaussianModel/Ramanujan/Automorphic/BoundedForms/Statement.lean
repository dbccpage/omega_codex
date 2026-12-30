import Gln.GaussianModel.Ramanujan.Statement

noncomputable section
namespace RamanujanBound.Statement
open NumberField IsDedekindDomain MeasureTheory Matrix
open scoped AdeleRing
variable {n : ℕ} {E : Type} [Field E] [NumberField E]

def HasModerateGrowth (φ : GL (Fin n) 𝔸[E] → ℂ) : Prop :=
  ∀ C : Set (GL (Fin n) (FiniteAdeleRing (𝓞 E) E)), IsCompact C → ∃ (A : ℝ) (N : ℕ), ∀ g : GL (Fin n) 𝔸[E],
    GeneralLinearGroup.map (R := 𝔸[E]) (RingHom.snd _ _) g ∈ C →
      ∀ R ≥ 1, (∀ w i j, ‖(g i j).1 w‖ ≤ R ∧ ‖(g⁻¹ i j).1 w‖ ≤ R) → ‖φ g‖ ≤ A * R ^ N

def ModerateGrowthSuffices (n : ℕ) : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] (v : HeightOneSpectrum (𝓞 E)) (φ : GL (Fin n) 𝔸[E] → ℂ) (α : Fin n → ℂ),
    φ ≠ 0 → Continuous φ → HasModerateGrowth φ → (∀ γ g, φ (GeneralLinearGroup.map (algebraMap E 𝔸[E]) γ * g) = φ g) →
    IsCuspidal φ → HasCentralCharacter φ → HasSatake v φ α → ∃ ψ : GL (Fin n) 𝔸[E] → ℂ, IsCuspForm ψ ∧ HasSatake v ψ α

variable (n E) in
def centreMulRational : Subgroup (GL (Fin n) 𝔸[E]) :=
  (GeneralLinearGroup.scalar (Fin n)).range ⊔ (GeneralLinearGroup.map (algebraMap E 𝔸[E])).range

structure IsL2Eigenform [MeasurableSpace (GL (Fin n) 𝔸[E])] [MeasurableSpace (_ ⧸ centreMulRational n E)]
    (μ : Measure (GL (Fin n) 𝔸[E])) (ν : Measure (_ ⧸ centreMulRational n E))
    (v : HeightOneSpectrum (𝓞 E)) (φ : GL (Fin n) 𝔸[E] → ℂ) (α : Fin n → ℂ) : Prop where
  ne_zero : ¬φ =ᵐ[μ] 0
  measurable : Measurable φ
  square : ∃ F : _ ⧸ centreMulRational n E → ℝ, Measurable F ∧ MemLp F 2 ν ∧ ∀ᵐ g ∂μ, ‖φ g‖ = F (QuotientGroup.mk g⁻¹)
  left (γ : GL (Fin n) E) : ∀ᵐ g ∂μ, φ (GeneralLinearGroup.map (algebraMap E 𝔸[E]) γ * g) = φ g
  cuspidal [MeasurableSpace (AdeleClass E)] [BorelSpace (AdeleClass E)] (m : Measure (Fin n → Fin n → AdeleClass E)) [m.IsAddHaarMeasure] :
    ∀ k, 0 < k → k < n → ∀ᵐ g ∂μ, ∫ x, φ (unipotent k (fun i j => (x i j).out) * g) ∂m = 0
  unramified : ∀ k ∈ maximalCompact n v, ∀ᵐ g ∂μ, φ (g * matrixAt v k) = φ g
  hecke (ϖ : (v.adicCompletion E)ˣ) : Valued.v ϖ.1 = WithZero.exp (-1 : ℤ) → ∀ j, 1 ≤ j → j ≤ n → ∀ᵐ g ∂μ,
    ∑ᶠ x ∈ MulAction.orbit (maximalCompact n v) (QuotientGroup.mk (heckeMatrix ϖ j) : _ ⧸ maximalCompact n v), φ (g * matrixAt v x.out) =
      (√(v.asIdeal.absNorm : ℝ) : ℝ) ^ (j * (n - j)) * (∑ s ∈ Finset.univ.powersetCard j, ∏ i ∈ s, α i) * φ g

def SquareIntegrableSuffices (n : ℕ) : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [MeasurableSpace (GL (Fin n) 𝔸[E])] [BorelSpace (GL (Fin n) 𝔸[E])]
    (μ : Measure (GL (Fin n) 𝔸[E])) [μ.IsHaarMeasure] [MeasurableSpace (_ ⧸ centreMulRational n E)] [BorelSpace (_ ⧸ centreMulRational n E)]
    (ν : Measure (_ ⧸ centreMulRational n E)) [NeZero ν] [SigmaFinite ν] [SMulInvariantMeasure (GL (Fin n) 𝔸[E]) _ ν]
    (v : HeightOneSpectrum (𝓞 E)) (φ : GL (Fin n) 𝔸[E] → ℂ) (α : Fin n → ℂ),
    IsL2Eigenform μ ν v φ α → ∃ ψ : GL (Fin n) 𝔸[E] → ℂ, IsCuspForm ψ ∧ HasSatake v ψ α

end RamanujanBound.Statement

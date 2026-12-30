import Gln.Functoriality.SmallRank.Statements.CuspForms.Statement

open NumberField IsDedekindDomain Filter

namespace FontaineMazurTheory.Automorphy

variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω]

def HasFrobeniusValue (ψ : Gal(Ω/F) →* ℂˣ) (w : HeightOneSpectrum (𝓞 F)) (c : ℂ) : Prop :=
  ∀ 𝔓 : Ideal (𝓞 Ω), 𝔓.IsMaximal → 𝔓.LiesOver w.asIdeal → (∀ σ ∈ 𝔓.inertia Gal(Ω/F), ψ σ = 1) ∧
    ∀ σ : Gal(Ω/F), (∀ x : 𝓞 Ω, σ • x - x ^ Ideal.absNorm w.asIdeal ∈ 𝔓) → ψ σ⁻¹ = c

noncomputable def inducedAt (Z : HeightOneSpectrum (𝓞 F) → Multiset ℂ) (v : HeightOneSpectrum (𝓞 ℚ)) : Multiset ℂ :=
  ∑ᶠ w ∈ {w : HeightOneSpectrum (𝓞 F) | w.under (𝓞 ℚ) = v}, (Z w).bind (Polynomial.nthRoots (w.asIdeal.inertiaDeg ℤ))

variable (F Ω) in
def InductionCriterion : Prop :=
  ∀ (N n : ℕ) (Z : HeightOneSpectrum (𝓞 F) → Multiset ℂ), 0 < N → discr F ∣ N → 0 < n →
    (∀ w : HeightOneSpectrum (𝓞 F), (N : 𝓞 F) ∉ w.asIdeal → (Z w).card = n ∧ 0 ∉ Z w) →
    (∀ ψ : Gal(Ω/F) →* ℂˣ, IsOpen (ψ.ker : Set Gal(Ω/F)) → ∃ π : RamanujanSelberg.RealIsobaricSum ℚ, π.Unitary ∧
      ∀ v : HeightOneSpectrum (𝓞 ℚ), (N : 𝓞 ℚ) ∉ v.asIdeal → ∀ c : HeightOneSpectrum (𝓞 F) → ℂ,
        (∀ w : HeightOneSpectrum (𝓞 F), w.under (𝓞 ℚ) = v → HasFrobeniusValue ψ w (c w)) →
        π.HasIsobaricSatakeParameters v (inducedAt (fun w => (Z w).map (c w * ·)) v)) →
    ∃ π : RamanujanSelberg.RealIsobaricSum F, π.Unitary ∧ ∀ᶠ w in cofinite, π.HasIsobaricSatakeParameters w (Z w)

end FontaineMazurTheory.Automorphy

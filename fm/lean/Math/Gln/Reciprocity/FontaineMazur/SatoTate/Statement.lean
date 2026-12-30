import Mathlib

noncomputable section

open NumberField IsDedekindDomain Polynomial Matrix Filter Topology MeasureTheory

namespace FontaineMazurTheory

namespace SatoTate

section Matrices

variable {n : Type} [Fintype n] [DecidableEq n]

def coordinates (M : Matrix n n ℂ) (t : ℂ) : Option (n × n) → ℂ
  | some (i, j) => M i j
  | none => t

def IsMaximalCompact (G : Set (GL n ℂ)) (K : Subgroup (GL n ℂ)) : Prop :=
  Maximal (fun C : Subgroup (GL n ℂ) => (C : Set (GL n ℂ)) ⊆ G ∧ IsCompact (C : Set (GL n ℂ))) K

def IsUnitaryPart (M s : Matrix n n ℂ) : Prop :=
  ∀ (α : ℂ) (k : ℕ) (v : n → ℂ), (M - α • 1) ^ k *ᵥ v = 0 → s *ᵥ v = (α / ‖α‖) • v

end Matrices

variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] {ℓ r : ℕ} [Fact ℓ.Prime]

variable (F) in
def primesUpTo (X : ℕ) : Set (HeightOneSpectrum (𝓞 F)) := {𝔭 | Ideal.absNorm 𝔭.asIdeal ≤ X}

def HasNaturalMean (a : HeightOneSpectrum (𝓞 F) → ℂ) (m : ℂ) : Prop :=
  Tendsto (fun X => (∑ᶠ 𝔭 ∈ primesUpTo F X, a 𝔭) / (primesUpTo F X).ncard) atTop (𝓝 m)

def IsEquidistributed {K : Type} [Group K] [TopologicalSpace K] (x : HeightOneSpectrum (𝓞 F) → K) : Prop :=
  letI := borel K
  ∃ μ : Measure K, μ.IsHaarMeasure ∧ IsProbabilityMeasure μ ∧ ∀ f : K → ℂ, Continuous f →
    (∀ g k, f (g * k * g⁻¹) = f k) → HasNaturalMean (fun 𝔭 => f (x 𝔭)) (∫ k, f k ∂μ)

def IsFrobenius (𝔭 : HeightOneSpectrum (𝓞 F)) (φ : Gal(Ω/F)) : Prop :=
  ∃ 𝔓 : Ideal (𝓞 Ω), 𝔓.IsMaximal ∧ 𝔓.LiesOver 𝔭.asIdeal ∧
    ∀ x : 𝓞 Ω, φ⁻¹ • x - x ^ Ideal.absNorm 𝔭.asIdeal ∈ 𝔓

variable (ℓ) in
def cyclotomic (σ : Gal(Ω/F)) : PadicAlgCl ℓ :=
  algebraMap ℤ_[ℓ] (PadicAlgCl ℓ) (cyclotomicCharacter Ω ℓ σ.toRingEquiv)

variable (ι : PadicAlgCl ℓ →+* ℂ) (ρ : Gal(Ω/F) →* GL (Fin r) (PadicAlgCl ℓ))

def IsUnramified (𝔭 : HeightOneSpectrum (𝓞 F)) : Prop :=
  ∀ 𝔓 : Ideal (𝓞 Ω), 𝔓.IsMaximal → 𝔓.LiesOver 𝔭.asIdeal → ∀ σ ∈ 𝔓.inertia Gal(Ω/F), ρ σ = 1

def algebraicGroup : Set (GL (Fin r) ℂ) :=
  {g | ∀ f : MvPolynomial (Option (Fin r × Fin r)) ℂ,
    (∀ σ, f.eval (coordinates ((ρ σ).val.map ι) (ι (cyclotomic ℓ σ))) = 0) → f.eval (coordinates g.val 1) = 0}

def Represents (φ : Gal(Ω/F)) (k : GL (Fin r) ℂ) : Prop :=
  ∃ g ∈ algebraicGroup ι ρ, IsUnitaryPart ((ρ φ).val.map ι) (g * k * g⁻¹).val

def AreFrobeniusClasses {K : Subgroup (GL (Fin r) ℂ)} (x : HeightOneSpectrum (𝓞 F) → K) : Prop :=
  ∀ 𝔭, (ℓ : 𝓞 F) ∉ 𝔭.asIdeal → IsUnramified ρ 𝔭 → ∀ φ, IsFrobenius 𝔭 φ →
    ∀ k : K, Represents ι ρ φ k ↔ IsConj (x 𝔭) k

structure Law : Prop where
  exists_group : ∃ K, IsMaximalCompact (algebraicGroup ι ρ) K
  conjugate : ∀ K K', IsMaximalCompact (algebraicGroup ι ρ) K → IsMaximalCompact (algebraicGroup ι ρ) K' →
    ∃ g ∈ algebraicGroup ι ρ, ∀ k, k ∈ K ↔ g * k * g⁻¹ ∈ K'
  equidistributed : ∀ K, IsMaximalCompact (algebraicGroup ι ρ) K →
    ∃ x : HeightOneSpectrum (𝓞 F) → K, AreFrobeniusClasses ι ρ x ∧ IsEquidistributed x

end SatoTate

def SatoTateForPureRepresentations : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] (ℓ : ℕ) [Fact ℓ.Prime]
    (j : E →+* PadicAlgCl ℓ) (ι : PadicAlgCl ℓ →+* ℂ) (w r : ℕ)
    (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ))
    (S : Finset (HeightOneSpectrum (𝓞 F))) (P : HeightOneSpectrum (𝓞 F) → E[X]),
    Continuous ρ →
    (∀ 𝔭 ∉ S, ∀ 𝔓 : Ideal (𝓞 (AlgebraicClosure F)), 𝔓.IsMaximal → 𝔓.LiesOver 𝔭.asIdeal →
      (∀ σ ∈ 𝔓.inertia Gal(AlgebraicClosure F/F), ρ σ = 1) ∧
      ∀ σ : Gal(AlgebraicClosure F/F),
        (∀ x : 𝓞 (AlgebraicClosure F), σ • x - x ^ Ideal.absNorm 𝔭.asIdeal ∈ 𝔓) →
        (ρ σ⁻¹).val.charpoly = (P 𝔭).map j) →
    (∀ 𝔭 ∉ S, ∀ n, IsIntegral ℤ ((P 𝔭).coeff n)) →
    (∀ 𝔭 ∉ S, ∀ e : E →+* ℂ, ∀ α ∈ ((P 𝔭).map e).roots,
      ‖α‖ = (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ ((w : ℝ) / 2)) →
    SatoTate.Law ι ρ

def SatoTateForIntegralRepresentations : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] (ℓ : ℕ) [Fact ℓ.Prime]
    (j : E →+* PadicAlgCl ℓ) (ι : PadicAlgCl ℓ →+* ℂ) (C r : ℕ)
    (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ))
    (S : Finset (HeightOneSpectrum (𝓞 F))) (P : HeightOneSpectrum (𝓞 F) → E[X]),
    Continuous ρ →
    (∀ 𝔭 ∉ S, ∀ 𝔓 : Ideal (𝓞 (AlgebraicClosure F)), 𝔓.IsMaximal → 𝔓.LiesOver 𝔭.asIdeal →
      (∀ σ ∈ 𝔓.inertia Gal(AlgebraicClosure F/F), ρ σ = 1) ∧
      ∀ σ : Gal(AlgebraicClosure F/F),
        (∀ x : 𝓞 (AlgebraicClosure F), σ • x - x ^ Ideal.absNorm 𝔭.asIdeal ∈ 𝔓) →
        (ρ σ⁻¹).val.charpoly = (P 𝔭).map j) →
    (∀ 𝔭 ∉ S, ∀ n, IsIntegral ℤ ((P 𝔭).coeff n)) →
    (∀ 𝔭 ∉ S, ∀ e : E →+* ℂ, ∀ α ∈ ((P 𝔭).map e).roots, ‖α‖ ≤ (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ C) →
    SatoTate.Law ι ρ

def SatoTateForPolynomials : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] (ℓ : ℕ) [Fact ℓ.Prime]
    (j : E →+* PadicAlgCl ℓ) (ι : E →+* ℂ) (w r : ℕ)
    (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ))
    (S : Finset (HeightOneSpectrum (𝓞 F))) (P : HeightOneSpectrum (𝓞 F) → E[X]),
    Continuous ρ →
    (∀ 𝔭 ∉ S, ∀ 𝔓 : Ideal (𝓞 (AlgebraicClosure F)), 𝔓.IsMaximal → 𝔓.LiesOver 𝔭.asIdeal →
      (∀ σ ∈ 𝔓.inertia Gal(AlgebraicClosure F/F), ρ σ = 1) ∧
      ∀ σ : Gal(AlgebraicClosure F/F),
        (∀ x : 𝓞 (AlgebraicClosure F), σ • x - x ^ Ideal.absNorm 𝔭.asIdeal ∈ 𝔓) →
        (ρ σ⁻¹).val.charpoly = (P 𝔭).map j) →
    (∀ 𝔭 ∉ S, ∀ n, IsIntegral ℤ ((P 𝔭).coeff n)) →
    (∀ 𝔭 ∉ S, ∀ e : E →+* ℂ, ∀ α ∈ ((P 𝔭).map e).roots,
      ‖α‖ = (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ ((w : ℝ) / 2)) →
    ∃ K : Subgroup (unitaryGroup (Fin r) ℂ), IsClosed (K : Set (unitaryGroup (Fin r) ℂ)) ∧
      ∃ x : HeightOneSpectrum (𝓞 F) → K, SatoTate.IsEquidistributed x ∧
        ∀ 𝔭 ∉ S, (ℓ : 𝓞 F) ∉ 𝔭.asIdeal → (x 𝔭).val.val.charpoly.roots =
          ((P 𝔭).map ι).roots.map fun α : ℂ => α / ((Ideal.absNorm 𝔭.asIdeal : ℝ) ^ ((w : ℝ) / 2) : ℝ)

end FontaineMazurTheory

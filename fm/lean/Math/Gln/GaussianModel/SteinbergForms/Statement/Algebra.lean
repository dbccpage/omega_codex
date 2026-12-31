import Gln.GaussianModel.SteinbergForms.Statement.Forms

noncomputable section
namespace SteinbergForms.Statement
open NumberField IsDedekindDomain WithZero
open SteinbergRankThree.Statement (Adeles adeleAt)

variable (n ℓ : ℕ) (F : Type) [Field F] [NumberField F] (D : Type) [DivisionRing D] [Algebra F D]

structure Presentation [IsCMField F] where
  prime : ℓ.Prime
  M : Type
  [field : Field M]
  [numberField : NumberField M]
  [abelian : IsAbelianGalois ℚ M]
  [algebra : Algebra F M]
  ι : M →ₐ[F] D
  degree : Module.finrank F M = n
  σ : M ≃ₐ[F] M
  order : orderOf σ = n
  frobenius (x : M) : IsIntegral ℤ x → IsIntegral ℤ ((σ x - x ^ ℓ) / ℓ)
  j : D
  a : F
  j_mul (x) : j * ι x = ι (σ x) * j
  j_pow : j ^ n = algebraMap F D a
  ramified (v : HeightOneSpectrum (𝓞 F)) : (ℓ : 𝓞 F) ∈ v.asIdeal → v.valuation F a = exp 1 ∨ v.valuation F a = exp (-1)
  opposite (v : HeightOneSpectrum (𝓞 F)) : (ℓ : 𝓞 F) ∈ v.asIdeal → v.valuation F (a * IsCMField.complexConj F a) = 1
  split (v : HeightOneSpectrum (𝓞 F)) : (ℓ : 𝓞 F) ∉ v.asIdeal → Nonempty (Splitting n v D)

structure Admissible : Prop where
  three_le : 3 ≤ n
  central : Algebra.IsCentral F D
  finrank : Module.finrank F D = n ^ 2
  cm : IsCMField F
  abelian : IsAbelianGalois ℚ F
  imaginary : ∃ (x : F) (d : ℕ), d ≠ 0 ∧ x ^ 2 = -d
  degree : 2 < Module.finrank ℚ F
  cyclic : ∃ ℓ, Nonempty (Presentation n ℓ F D)

variable {n F D} in
structure Eigenform.IsSteinberg (f : Eigenform n F D) : Prop where
  central : f.ω = 1
  character (v : HeightOneSpectrum (𝓞 F)) : IsEmpty (Splitting n v D) →
    ∀ k : (Adeles F D)ˣ, adeleAt v 1 • (k.1 - 1) = k.1 - 1 → ∃ c : ℂ, ∀ g, f.φ (g * k) = c * f.φ g
  wang (T : Finset (HeightOneSpectrum (𝓞 F))) : 8 ∣ n → (∀ v, v ∈ T ↔ 2 ∈ v.asIdeal) → (∀ v ∈ T, IsEmpty (Splitting n v D)) → ∀ k : (Adeles F D)ˣ,
    (∑ v ∈ T, adeleAt v 1) • (k.1 - 1) = k.1 - 1 → (∑ v ∈ T, adeleAt v 1) • (k.1 ^ 2 - 2) = 0 → ∀ g, f.φ (g * k) = f.φ g

end SteinbergForms.Statement

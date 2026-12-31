import Mathlib

noncomputable section
namespace Weights.Statement
open NumberField Filter Polynomial Topology TensorProduct

section
variable {k G V U : Type} [Field k] [Group G] [AddCommGroup V] [Module k V] [AddCommGroup U] [Module k U]

def IsContinuous [TopologicalSpace G] [TopologicalSpace k] (ρ : Representation k G V) : Prop :=
  ∀ (v : V) (l : V →ₗ[k] k), Continuous fun σ => l (ρ σ v)

end

def DensityOne {ι : Type} (N : ι → ℕ) (P : ι → Prop) : Prop :=
  Tendsto (fun x : ℕ => (Nat.card {i // N i ≤ x ∧ P i} / Nat.card {i // N i ≤ x} : ℝ)) atTop (𝓝 1)

variable (ℓ : ℕ) [Fact ℓ.Prime]

section
variable (K : Type) [Field K] [NumberField K]

abbrev NumberFieldGaloisGroup := Gal(AlgebraicClosure K/K)

abbrev Place := IsDedekindDomain.HeightOneSpectrum (𝓞 K)

variable {ℓ K} {k V : Type} [Field k] [TopologicalSpace k] [AddCommGroup V] [Module k V]

def ResidueFieldSize (v : Place K) : ℕ := Ideal.absNorm v.asIdeal

def IsFrobeniusAt (v : Place K) (σ : NumberFieldGaloisGroup K) : Prop :=
  ∃ P : Ideal (𝓞 (AlgebraicClosure K)), P.IsPrime ∧ P.LiesOver v.asIdeal ∧ ∀ x, σ • x - x ^ ResidueFieldSize v ∈ P

def IsInertiaAt (v : Place K) (σ : NumberFieldGaloisGroup K) : Prop :=
  ∃ P : Ideal (𝓞 (AlgebraicClosure K)), P.IsPrime ∧ P.LiesOver v.asIdeal ∧ ∀ x, σ • x - x ∈ P

structure IsNumberFieldGaloisRepresentation (ρ : Representation k (NumberFieldGaloisGroup K) V) : Prop where
  continuous : IsContinuous ρ
  unramified : ∀ᶠ v : Place K in cofinite, ∀ σ, IsInertiaAt v σ → ρ σ = 1

end

abbrev Reps (K M : Type) [Field K] [Field M] (d : ℕ) :=
  (M →+* PadicAlgCl ℓ) → Representation (PadicAlgCl ℓ) (NumberFieldGaloisGroup K) (Fin d → PadicAlgCl ℓ)

section
variable {ℓ} {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] {d : ℕ}

def rootsIn (e : M →+* ℂ) (Q : M[X]) : Multiset ℂ := (Q.map e).roots

structure IsSystem (Q : Place K → M[X]) (ρ : Reps ℓ K M d) : Prop where
  galois (ι) : IsNumberFieldGaloisRepresentation (ρ ι)
  charpoly (ι) : ∀ᶠ v in cofinite, ∀ σ, IsFrobeniusAt v σ → (ρ ι σ).charpoly = (Q v).map ι
  small : ∃ C : ℕ, ∀ᶠ v in cofinite, ∀ i,
    IsIntegral ℤ ((Q v).coeff i) ∧ ∀ e : M →+* ℂ, ‖e ((Q v).coeff i)‖ ≤ (ResidueFieldSize v : ℝ) ^ C

end

end Weights.Statement

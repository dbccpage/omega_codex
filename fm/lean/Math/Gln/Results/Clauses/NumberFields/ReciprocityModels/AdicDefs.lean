import Gln.Reciprocity.FontaineMazur.DeRham.Statement

set_option autoImplicit false

open NumberField

namespace MainClauses.ArithmeticGeometry.Model
variable {K F : Type} [Field K] [Field F] {ℓ r : ℕ} [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ) (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ))

structure Geometric : Prop where
  continuous : Continuous ρ
  ramified : {𝔭 : Ideal (𝓞 F) | ∃ 𝔓 : Ideal (𝓞 (AlgebraicClosure F)), 𝔓.IsMaximal ∧ 𝔓.LiesOver 𝔭 ∧
    ∃ g ∈ 𝔓.inertia Gal(AlgebraicClosure F/F), ρ g ≠ 1}.Finite
  deRham : FontaineMazurTheory.IsDeRham ρ

def Eigenvalues [NumberField F] (𝔭 : Ideal (𝓞 F)) (b : Multiset ℂ) : Prop :=
  ∀ 𝔓 : Ideal (𝓞 (AlgebraicClosure F)), 𝔓.IsMaximal → 𝔓.LiesOver 𝔭 → ∀ g : Gal(AlgebraicClosure F/F),
    (∀ x : 𝓞 (AlgebraicClosure F), g • x - x ^ Ideal.absNorm 𝔭 ∈ 𝔓) → ((ρ g⁻¹).val.charpoly.map ι.toRingHom).roots = b

def IsTransport (σ : K ≃+* F) (θ : Gal(AlgebraicClosure K/K) ≃* Gal(AlgebraicClosure F/F)) : Prop :=
  ∃ J : AlgebraicClosure K ≃+* AlgebraicClosure F, (∀ a, J (algebraMap K _ a) = algebraMap F _ (σ a)) ∧ ∀ g z, θ g (J z) = J (g z)

end MainClauses.ArithmeticGeometry.Model

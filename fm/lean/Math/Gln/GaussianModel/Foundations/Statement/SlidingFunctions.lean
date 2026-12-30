import Gln.GaussianModel.Foundations.Statement.Coherence
import Gln.GaussianModel.Foundations.Statement.FieldOfIntegers

noncomputable section
namespace GaussianFoundations.SlidingFunctions
open GaussianFoundations.Motives Filter Topology MeasureTheory Set
open Integers (PrimePlace placesOver Cover)
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {ℓ s : ℕ} [Fact ℓ.Prime]
  {k : IntermediateField ℚ Qbar} [NumberField k] {S : System k ℓ} {ι : ℚ_[ℓ] →+* ℂ} {R : Digits L ℓ}

structure Extension (Θ : Integers.Theta L) (F : Frobenii Θ.primes) (Z : Flow) extends Cover Θ Z, Frobenius Θ.primes Z where
  period (p) : ∀ᵐ v ∂placesOver Θ.primes p, θ (p, v) ∈ act.periods v
  galois_θ (p) : ∀ᵐ v ∂placesOver Θ.primes p, galois (θ (p, v)) = F (p, v)
  exists_div (p) {U} : MeasurableSet U → ∃ V : L.Div, 0 ≤ V ∧ ∀ᵐ v, Places.order V v = {v | θ (p, v) ∈ U}.indicator (Θ.primes.ord p) v

structure System.IsBasis (S : System k ℓ) (b : GalQ → Fin s → ℤ_[ℓ]) : Prop where
  independent : LinearIndependent ℤ_[ℓ] fun i σ => (b σ i : ℚ_[ℓ])
  span : Submodule.span ℤ_[ℓ] (range fun i σ => (b σ i : ℚ_[ℓ])) = S.module

namespace Frobenius
variable (T : Frobenius D Z)

variable (k) in
def above : Subgroup Z := Z.ker ⊓ k.fixingSubgroup.comap T.galois.toMonoidHom

structure Realises (U : Motive S ι) (w : ℤ) (π : T.above k →ₜ* Matrix.unitaryGroup (Fin U.d) ℂ) : Prop where
  weight : U.HasWeight w
  irreducible : IsIrreducible fun g => (π g).1
  roots : ∀ᶠ p in cofinite, ∀ᵐ v ∂placesOver D p, ∀ (n : ℕ) (g : T.above k) (σ : k.fixingSubgroup),
    g = Z.phase (T.θ (p, v) ^ n) → σ = T.galois (T.θ (p, v) ^ n) →
      (π g).1.charpoly.roots = (U.ρ σ).charpoly.roots.map (· / ((((p : ℝ) ^ n) ^ ((w : ℝ) / 2) : ℝ) : ℂ))

def Selects (ω : PrimePlace L) (𝔭 : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers k)) (g : T.above k) : Prop :=
  ∃ n, IsLeast {n : ℕ | 0 < n ∧ T.galois (T.θ ω ^ n) ∈ k.fixingSubgroup} n ∧ normOf 𝔭 = ω.1 ^ n ∧ g = Z.phase (T.θ ω ^ n) ∧
    ∃ σ, IsFrobAt 𝔭 σ ∧ σ.1⁻¹ * T.galois (T.θ ω ^ n) ∈ inertia ω.1

variable (k) in
structure ForIdeals : Prop where
  onto (σ : k.fixingSubgroup) : ∃ g : T.above k, T.galois g = σ
  place : ∀ᶠ p in cofinite, ∀ᵐ v ∂placesOver D p, ∃ 𝔭, ∃ g : T.above k, T.Selects (p, v) 𝔭 g
  ideal : ∀ᶠ 𝔭 in cofinite, ∃ p, ∃ᵐ v ∂placesOver D p, ∃ g : T.above k, T.Selects (p, v) 𝔭 g
  roots {ℓ : ℕ} [Fact ℓ.Prime] {S : System k ℓ} {ι : ℚ_[ℓ] →+* ℂ} {U : Motive S ι} {w π} : T.Realises U w π →
    ∀ᶠ p in cofinite, ∀ᵐ v ∂placesOver D p, ∀ 𝔭 g σ, T.Selects (p, v) 𝔭 g → IsFrobAt 𝔭 σ →
      (π g).1.charpoly.roots = (U.ρ σ).charpoly.roots.map (· / (((normOf 𝔭 : ℝ) ^ ((w : ℝ) / 2) : ℝ) : ℂ))

structure HasCoherence (c : Lead R) (b : Z → Fin s → ℤ_[ℓ]) (N : ℕ) : Prop where
  limits {κ δ} : IsNarrow κ δ → ∃ a : ℕ → ℝ, Tendsto a atTop (𝓝 (T.coherence c b N κ δ)) ∧
    ∀ᶠ n in atTop, Tendsto (fun ξ => ∫ z in unitBand Z ξ, T.energy c b N κ δ n z) atTop (𝓝 (a n))
  pointwise {κ δ} : IsNarrow κ δ → (∀ᵐ ζ, ContinuousAt κ ζ ∧ ContinuousAt δ ζ) → ∃ a : ℕ → ℝ, Tendsto a atTop (𝓝 (T.coherence c b N κ δ)) ∧
    ∀ᶠ n in atTop, Tendsto (T.energy c b N κ δ n) (comap Z.pos atTop) (𝓝 (a n))
  continuous {κ δ} {κ' : ℕ → Z → ℝ} {δ' : ℕ → Z → Controls ℓ → UnitAddCircle} (B : ℝ) : IsNarrow κ δ → (∀ i, IsNarrow (κ' i) (δ' i)) →
    (∀ i ζ, κ' i ζ ≤ B ∧ (κ' i ζ ≠ 0 → |Z.pos ζ| ≤ B)) → (∀ᵐ ζ, Tendsto (κ' · ζ) atTop (𝓝 (κ ζ)) ∧ TendstoUniformly (δ' · ζ) (δ ζ) atTop) →
      Tendsto (fun i => T.coherence c b N (κ' i) (δ' i)) atTop (𝓝 (T.coherence c b N κ δ))
  dense {κ : Z → ℝ} {δ : Z → Controls ℓ → UnitAddCircle} : IsNarrow κ δ → ∃ (κ' : ℕ → Z → ℝ) (δ' : ℕ → Z → Controls ℓ → UnitAddCircle) (B : ℝ),
    (∀ i, IsNarrow (κ' i) (δ' i) ∧ Continuous (κ' i) ∧ Continuous (δ' i)) ∧ (∀ i ζ, κ' i ζ ≤ B ∧ (κ' i ζ ≠ 0 → |Z.pos ζ| ≤ B)) ∧
      ∀ᵐ ζ, Tendsto (κ' · ζ) atTop (𝓝 (κ ζ)) ∧ TendstoUniformly (δ' · ζ) (δ ζ) atTop

variable (S) in
structure SlidingFunctionCoherence (c : Lead R) (b : Z → Fin s → ℤ_[ℓ]) : Prop where
  coherence : ∀ N > 0, T.HasCoherence c b N
  real : ∃ 𝒮 : Submodule ℝ C(Z, ℝ), FiniteDimensional ℝ 𝒮 ∧
    Module.finrank ℝ 𝒮 = Module.finrank ℚ_[ℓ] (Submodule.span ℚ_[ℓ] (range fun (i : Fin S.r × Fin S.r) σ => S.ρ σ i.1 i.2)) ∧
    ∀ φ : Z → ℝ, Measurable φ → IsLocallyBounded φ → (T.Slides c b φ ↔ ∃ ψ ∈ 𝒮, φ =ᵐ[volume] ψ)
  complex (ι : ℚ_[ℓ] →+* ℂ) (w : Motive S ι → ℤ) (π : ∀ U : Motive S ι, T.above k →ₜ* Matrix.unitaryGroup (Fin U.d) ℂ) (t : Motive S ι → Z → ℂ) :
    (∀ U, T.Realises U (w U) (π U)) → (∀ U ξ (g : T.above k), t U (Z.real ξ * g) = Real.exp (w U * ξ / 2) * (π U g).1.trace) →
      ∀ φ : Z → ℂ, Measurable φ → IsLocallyBounded φ → (T.Slides c b (fun ζ => (φ ζ).re) ∧ T.Slides c b (fun ζ => (φ ζ).im) ↔
        ∃ ψ ∈ Submodule.span ℂ {ψ : Z → ℂ | ∃ U z, ψ = fun ζ => t U (ζ * z)}, φ =ᵐ[volume] ψ)

structure Theorems : Prop where
  one {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ : ℕ} [Fact ℓ.Prime] {S : System k ℓ} {ι} (U : Motive S ι) : ∃ w π, T.Realises U w π
  two {ℓ s : ℕ} [Fact ℓ.Prime] (S : System ⊥ ℓ) {R : Digits L ℓ} (c : Lead R) {b : GalQ → Fin s → ℤ_[ℓ]} : 0 < S.r → S.IsBasis b →
    T.SlidingFunctionCoherence S c fun ζ => b (T.galois ζ)

end Frobenius

structure FrobeniusSystemProperties (Θ : Integers.Theta L) (F : Frobenii Θ.primes) : Prop where
  extensions : ∃ (Z₀ : Flow) (M₀ : Cover Θ Z₀), ∀ (Z : Flow) (M : Cover Θ Z), M₀.field ≤ M.field →
    (∃ E : Extension Θ F Z, E.toCover = M) ∧ ∀ E : Extension Θ F Z, E.toCover = M → E.Theorems
  ideals {Z : Flow} (E : Extension Θ F Z) (k : IntermediateField ℚ Qbar) [NumberField k] : E.ForIdeals k
  marks (ℓ : ℕ) [Fact ℓ.Prime] : Nonempty (Digits L ℓ) ∧ ∀ R : Digits L ℓ, Nonempty (Lead R)
  basis {ℓ : ℕ} [Fact ℓ.Prime] (S : System ⊥ ℓ) : 0 < S.r → ∃ (s : ℕ) (b : GalQ → Fin s → ℤ_[ℓ]), S.IsBasis b
  colours {Z : Flow} (E : Extension Θ F Z) : Function.Bijective fun x : ℝ × E.above ⊥ => Z.real x.1 * x.2

end GaussianFoundations.SlidingFunctions

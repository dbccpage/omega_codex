import Gln.GaussianModel.Foundations.Statement.GaloisSystems

noncomputable section
namespace GaussianFoundations.SlidingFunctions
open NumberField IsDedekindDomain Polynomial Filter Topology Matrix
export Motives (Qbar GalQ)

section
variable {G K : Type*} [Field K] {n : ℕ} (ρ : G → Matrix (Fin n) (Fin n) K)

def IsStable (V : Submodule K (Fin n → K)) : Prop := ∀ g, ∀ x ∈ V, ρ g *ᵥ x ∈ V

def IsSemisimple : Prop := ∀ V, IsStable ρ V → ∃ V', IsStable ρ V' ∧ IsCompl V V'

def IsIrreducible : Prop := 0 < n ∧ ∀ V, IsStable ρ V → V = ⊥ ∨ V = ⊤

end

section
variable {k : Type*} [Field k] [NumberField k]

def normOf (𝔭 : HeightOneSpectrum (𝓞 k)) : ℕ := 𝔭.asIdeal.absNorm

def DensityOne (s : Set (HeightOneSpectrum (𝓞 k))) : Prop :=
  Tendsto (fun x : ℕ => ({𝔭 ∈ s | normOf 𝔭 ≤ x}.ncard / {𝔭 : HeightOneSpectrum (𝓞 k) | normOf 𝔭 ≤ x}.ncard : ℝ)) atTop (𝓝 1)

end

instance : NumberField (⊥ : IntermediateField ℚ Qbar) := .of_ringEquiv ℚ _ (IntermediateField.botEquiv ℚ Qbar).symm.toRingEquiv

variable {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ : ℕ} [Fact ℓ.Prime]

def IsFrobAt (𝔭 : HeightOneSpectrum (𝓞 k)) (σ : k.fixingSubgroup) : Prop :=
  ∃ 𝔓 : Ideal (𝓞 Qbar), 𝔓.IsPrime ∧ 𝔓.LiesOver 𝔭.asIdeal ∧ ∀ x, σ.1 • x - x ^ normOf 𝔭 ∈ 𝔓

def InInertiaAt (𝔭 : HeightOneSpectrum (𝓞 k)) (σ : k.fixingSubgroup) : Prop :=
  ∃ 𝔓 : Ideal (𝓞 Qbar), 𝔓.IsPrime ∧ 𝔓.LiesOver 𝔭.asIdeal ∧ ∀ x, σ.1 • x - x ∈ 𝔓

def SmallTraces {r : ℕ} (ρ : k.fixingSubgroup → Matrix (Fin r) (Fin r) ℚ_[ℓ]) (β : ℝ) : Prop :=
  ∃ C : ℝ, DensityOne {𝔭 | ∀ σ, IsFrobAt 𝔭 σ → ∃ a : ℤ, (ρ σ).trace = a ∧ |(a : ℝ)| ≤ C * (normOf 𝔭 : ℝ) ^ β}

variable (k ℓ) in
structure System where
  r : ℕ
  ρ : k.fixingSubgroup →ₜ* Matrix (Fin r) (Fin r) ℚ_[ℓ]
  semisimple : IsSemisimple ρ
  unramified : ∀ᶠ 𝔭 in cofinite, ∀ σ, InInertiaAt 𝔭 σ → ρ σ = 1
  small : ∃ β, SmallTraces ρ β

structure System.Good (S : System k ℓ) (p : ℕ) : Prop where
  prime : p.Prime
  ne : p ≠ ℓ
  unramified {σ} : Motives.InInertia p σ → ∃ h : σ ∈ k.fixingSubgroup, S.ρ ⟨σ, h⟩ = 1

def System.GoodAt (S : System k ℓ) (𝔭 : HeightOneSpectrum (𝓞 k)) : Prop := ∃ p, S.Good p ∧ (p : 𝓞 k) ∈ 𝔭.asIdeal

open Classical in
def System.f (S : System k ℓ) (σ : GalQ) : ℚ_[ℓ] := if h : σ ∈ k.fixingSubgroup then (S.ρ ⟨σ, h⟩).trace else 0

def System.module (S : System k ℓ) : Submodule ℤ_[ℓ] (GalQ → ℚ_[ℓ]) := .span _ (Set.range fun g σ => S.f (σ * g))

structure Motive (S : System k ℓ) (ι : ℚ_[ℓ] →+* ℂ) where
  d : ℕ
  ρ : k.fixingSubgroup →* Matrix (Fin d) (Fin d) ℂ
  irreducible : IsIrreducible ρ
  piece : ∃ A : Matrix (Fin S.r) (Fin d) ℂ, A ≠ 0 ∧ ∀ σ, (S.ρ σ).map ι * A = A * ρ σ

def cyclo (ι : ℚ_[ℓ] →+* ℂ) (σ : GalQ) : ℂ := ι (cyclotomicCharacter Qbar ℓ σ.toRingEquiv).1

namespace Motive
variable {S S' : System k ℓ} {ι : ℚ_[ℓ] →+* ℂ} (U : Motive S ι)

def HasWeight (w : ℤ) : Prop :=
  ∀ 𝔭 σ, S.GoodAt 𝔭 → IsFrobAt 𝔭 σ → ∀ z ∈ (U.ρ σ).charpoly.roots, ‖z‖ = (normOf 𝔭 : ℝ) ^ ((w : ℝ) / 2)

def IsPower : Prop := ∃ j : ℤ, ∀ σ, U.ρ σ = cyclo ι σ ^ j • 1

def IsTwist (U' : Motive S' ι) : Prop :=
  ∃ (j : ℤ) (A : Matrix (Fin U'.d) (Fin U.d) ℂ), A ≠ 0 ∧ ∀ σ, U'.ρ σ * A = cyclo ι σ ^ j • (A * U.ρ σ)

end Motive

structure Basics : Prop where
  embedding (ℓ : ℕ) [Fact ℓ.Prime] : Nonempty (ℚ_[ℓ] →+* ℂ)
  semisimplify (k : IntermediateField ℚ Qbar) [NumberField k] (ℓ r : ℕ) [Fact ℓ.Prime] (ρ : k.fixingSubgroup →ₜ* Matrix (Fin r) (Fin r) ℚ_[ℓ]) :
    (∀ᶠ 𝔭 in cofinite, ∀ σ, InInertiaAt 𝔭 σ → ρ σ = 1) → (∃ β, SmallTraces ρ β) →
      ∃ S : System k ℓ, S.r = r ∧ ∀ σ, (S.ρ σ).trace = (ρ σ).trace ∧ (S.ρ σ).charpoly = (ρ σ).charpoly ∧ (ρ σ = 1 → S.ρ σ = 1)
  good (k : IntermediateField ℚ Qbar) [NumberField k] (ℓ : ℕ) [Fact ℓ.Prime] (S : System k ℓ) :
    (∀ᶠ p : ℕ in atTop, p.Prime → S.Good p) ∧ (∀ᶠ 𝔭 in cofinite, S.GoodAt 𝔭) ∧ ∀ 𝔭, ∃ σ : k.fixingSubgroup, IsFrobAt 𝔭 σ
  motives (k : IntermediateField ℚ Qbar) [NumberField k] (ℓ : ℕ) [Fact ℓ.Prime] (S : System k ℓ) (ι : ℚ_[ℓ] →+* ℂ) :
    ∃ s : Multiset (Motive S ι), ∀ σ, ι (S.ρ σ).trace = (s.map fun U => (U.ρ σ).trace).sum

def IntegerTraces : Prop := ∀ (k : IntermediateField ℚ Qbar) [NumberField k] (ℓ : ℕ) [Fact ℓ.Prime] (S : System k ℓ) (𝔭), S.GoodAt 𝔭 →
  ∃ Q : ℤ[X], (∀ σ, IsFrobAt 𝔭 σ → (S.ρ σ).charpoly = Q.map (Int.castRingHom _)) ∧
    ∀ β, SmallTraces S.ρ β → ∀ z ∈ Q.aroots ℂ, ‖z‖ ≤ (normOf 𝔭 : ℝ) ^ β

def TraceFields : Prop := ∀ (k : IntermediateField ℚ Qbar) [NumberField k] (ℓ : ℕ) [Fact ℓ.Prime] (S : System k ℓ) (ι) (U : Motive S ι),
  ∃ E : Subfield ℂ, NumberField E ∧ (∀ 𝔭 σ, S.GoodAt 𝔭 → IsFrobAt 𝔭 σ → (U.ρ σ).trace ∈ E) ∧
    ∀ τ : E →+* ℂ, ∃ U' : Motive S ι, ∀ 𝔭 σ, S.GoodAt 𝔭 → IsFrobAt 𝔭 σ → ∀ t : E, t = (U.ρ σ).trace → τ t = (U'.ρ σ).trace

def Purity : Prop := ∀ (k : IntermediateField ℚ Qbar) [NumberField k] (ℓ : ℕ) [Fact ℓ.Prime] (S : System k ℓ) (ι) (U : Motive S ι),
  ∃ w, U.HasWeight w ∧ ∀ 𝔭 σ, S.GoodAt 𝔭 → IsFrobAt 𝔭 σ → ∀ z ∈ (U.ρ σ).charpoly.roots,
    IsIntegral ℤ z ∧ ∀ z' ∈ (minpoly ℚ z).aroots ℂ, ‖z'‖ = ‖z‖

end GaussianFoundations.SlidingFunctions

import Gln.GaussianModel.Foundations.Flow.HaarVolume

noncomputable section
namespace GaussianFoundations.Zeros
open MeasureTheory Filter Topology
variable {Z : Flow}

def mass (A : Z → ℝ) : ℝ := ∫ σ, A σ

def comass (A : Z → ℝ) : ℝ := ∫ σ, Z.exp σ * A σ

def transpose (A : Z → ℝ) (σ : Z) : ℝ := (Z.exp σ)⁻¹ * A σ⁻¹

def shift (z : Z) (A : Z → ℝ) (σ : Z) : ℝ := A (σ * z⁻¹)

def conv (A B : Z → ℝ) (z : Z) : ℝ := ∫ y, A (z * y⁻¹) * B y

structure IsOpenProfile (A : Z → ℝ) : Prop where
  nonneg : 0 ≤ A
  lsc : LowerSemicontinuous A
  bdd : BddAbove (Set.range A)
  compact : HasCompactSupport A

structure Energy (Z : Flow) where
  Fin : (Z → ℝ) → Prop
  E : (Z → ℝ) → ℝ
  profile {A} : Fin A → IsOpenProfile A
  nonneg {A} : Fin A → 0 ≤ E A
  smul {A} {t : ℝ} : Fin A → 0 ≤ t → Fin (t • A) ∧ E (t • A) = t ^ 2 * E A
  add {A B} : Fin A → Fin B → Fin (A + B) ∧ √(E (A + B)) ≤ √(E A) + √(E B)
  transpose {A} : Fin A → Fin (Zeros.transpose A) ∧ E (Zeros.transpose A) = E A
  shift {A} (z) : Fin A → Fin (Zeros.shift z A) ∧ E (Zeros.shift z A) = Z.exp z * E A
  lattice {A B} : Fin A → Fin B → Fin (A ⊔ B) ∧ Fin (A ⊓ B) ∧
    (E (A ⊔ B) - mass (A ⊔ B) * comass (A ⊔ B)) + (E (A ⊓ B) - mass (A ⊓ B) * comass (A ⊓ B)) ≤
      (E A - mass A * comass A) + (E B - mass B * comass B)
  lsc {A : ℕ → Z → ℝ} {B M : Z → ℝ} {c : ℝ} : IsOpenProfile B → IsOpenProfile M → (∀ n, Fin (A n) ∧ E (A n) ≤ c ∧ A n ≤ M) →
    Tendsto (fun n => ∫ σ, |A n σ - B σ|) atTop (𝓝 0) → Fin B ∧ E B ≤ c
  bump {U} : U ∈ 𝓝 (1 : Z) → ∃ A, Fin A ∧ Continuous A ∧ 0 < A 1 ∧ tsupport A ⊆ U
  cancel {A} : Fin A → Continuous A → ∀ ε > 0, ∃ δ > 0, ∀ R, Fin R → Continuous R → E R ≤ δ → E A ≤ E (A + R) + ε
  conv {A B} : Fin A → Continuous A → Fin B → Continuous B → Fin (Zeros.conv A B) ∧ E (Zeros.conv A B) ≤ E A * E B

structure Energy.Tame (𝓔 : Energy Z) (A : Z → ℝ) : Prop where
  fin : 𝓔.Fin A
  continuous : Continuous A

def Energy.len (𝓔 : Energy Z) (A B C : Z → ℝ) : ℝ :=
  mass B * comass C + comass B * mass C - (𝓔.E (A + B + C) - 𝓔.E (A + B) - 𝓔.E (A + C) + 𝓔.E A)

structure Energy.Crosses (𝓔 : Energy Z) (κ : Measure Z) : Prop where
  one : κ {1} = 0
  finite {K} : IsCompact K → 1 ∉ K → κ K < ⊤
  conj (g : Z) : κ.map (fun z => g * z * g⁻¹) = κ
  inv : κ.map (·⁻¹) = κ.withDensity fun z => .ofReal (Z.exp z)⁻¹
  len {A B C} : 𝓔.Tame A → 𝓔.Tame B → 𝓔.Tame C → Disjoint (tsupport B) (tsupport C) →
    𝓔.len A B C = ∫ z, (∫ σ, Z.exp σ * B σ * C (σ * z)) ∂κ

end GaussianFoundations.Zeros

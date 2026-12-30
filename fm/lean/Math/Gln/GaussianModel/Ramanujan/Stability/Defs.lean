import Gln.GaussianModel.Ramanujan.Stability.Triangle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace RamanujanBound
open CategoryTheory Limits Real Set Filter Topology

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {D' : Type*} [Category D'] [Preadditive D'] [HasZeroObject D'] [HasShift D' ℤ] [∀ n : ℤ, (shiftFunctor D' n).Additive] [Pretriangulated D']

variable (D) in
@[ext] structure Slicing where
  below : ℝ → D → Prop
  above : ℝ → D → Prop
  below_iff {θ : ℝ} {A : D} : below θ A ↔ ∀ B, above θ B → Perp A B
  above_iff {θ : ℝ} {B : D} : above θ B ↔ ∀ A, below θ A → Perp A B
  below_mono {θ θ' : ℝ} {A : D} : below θ A → θ ≤ θ' → below θ' A
  below_shift_one {θ : ℝ} {A : D} : below θ (A⟦(1 : ℤ)⟧) ↔ below (θ + π) A
  exists_cut (θ : ℝ) (E : D) : ∃ A B, IsExt A E B ∧ below θ A ∧ above θ B
  exists_below (E : D) : ∃ θ, below θ E
  exists_above (E : D) : ∃ θ, above θ E

def TriAdditive {M : Type*} [Add M] (Z : D → M) : Prop := ∀ ⦃A B C : D⦄, IsExt A B C → Z B = Z A + Z C

variable (D) in
structure Stability extends Slicing D where
  Z : D → ℂ
  additive : TriAdditive Z
  sector {θ θ' : ℝ} {E : D} : above θ E → below θ' E → θ' ≤ θ + π → ¬ IsZero E →
    ∃ m > (0 : ℝ), ∃ t ∈ Ioc θ θ', Z E = m * Complex.exp (t * Complex.I)

instance : Coe (Stability D) (Slicing D) := ⟨Stability.toSlicing⟩

namespace Slicing

def Raises (σ : Slicing D) (τ : Slicing D') (F : D → D') (ε : ℝ) : Prop := ∀ ⦃θ E⦄, σ.below θ E → τ.below (θ + ε) (F E)

def Lowers (σ : Slicing D) (τ : Slicing D') (F : D → D') (ε : ℝ) : Prop := ∀ ⦃θ E⦄, σ.above θ E → τ.above (θ - ε) (F E)

structure Turns (σ : Slicing D) (τ : Slicing D') (F : D → D') (ε : ℝ) : Prop where
  below : σ.Raises τ F ε
  above : σ.Lowers τ F ε

end Slicing

structure IsNorm (μ : D → ℝ) : Prop where
  le_add {A B C : D} : IsExt A B C → μ B ≤ μ A + μ C
  shift_one (A : D) : μ (A⟦(1 : ℤ)⟧) = μ A
  eq_zero {A : D} : μ A = 0 ↔ IsZero A

def ConeLE (μ : D → ℝ) {A B : D} (f : A ⟶ B) (δ : ℝ) : Prop := ∃ (C : D) (g : B ⟶ C), IsTri f g ∧ μ C ≤ δ

def Slicing.Bounded (σ : Slicing D) {ι : Type*} (A : ι → D) : Prop := ∃ θ θ', ∀ n, σ.above θ (A n) ∧ σ.below θ' (A n)

structure Slicing.Complete (σ : Slicing D) (μ : D → ℝ) : Prop extends IsNorm μ where
  colimit (A : ℕ → D) (f : ∀ n, A n ⟶ A (n + 1)) {δ : ℕ → ℝ} : σ.Bounded A → Summable δ → (∀ n, ConeLE μ (f n) (δ n)) →
    ∃ (L : D) (i : ∀ n, A n ⟶ L), (∀ n, f n ≫ i (n + 1) = i n) ∧ (∀ ε > 0, ∀ᶠ n in atTop, ConeLE μ (i n) ε) ∧
      ∀ (E : D) (u : ∀ n, A n ⟶ E), (∀ n, f n ≫ u (n + 1) = u n) → ∃ v : L ⟶ E, ∀ n, i n ≫ v = u n
  limit (A : ℕ → D) (f : ∀ n, A (n + 1) ⟶ A n) {δ : ℕ → ℝ} : σ.Bounded A → Summable δ → (∀ n, ConeLE μ (f n) (δ n)) →
    ∃ (L : D) (p : ∀ n, L ⟶ A n), (∀ n, p (n + 1) ≫ f n = p n) ∧ (∀ ε > 0, ∀ᶠ n in atTop, ConeLE μ (p n) ε) ∧
      ∀ (E : D) (u : ∀ n, E ⟶ A n), (∀ n, u (n + 1) ≫ f n = u n) → ∃ v : E ⟶ L, ∀ n, v ≫ p n = u n

end RamanujanBound

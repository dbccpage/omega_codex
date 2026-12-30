import Gln.GaussianModel.RankTwo.SecondReduction.PascalLine.Defs
import Gln.GaussianModel.MaassForms.Reduction.ValuationRanks.ElementaryDivisors

noncomputable section
namespace RankTwoForms.Integers.Pascal.Matching
open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Places Maass Planes Filter MeasureTheory Set Real
open GaussianFoundations.Moduli (Rough)
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} (κ : Type) [Finite κ]

def clamp (t : ℝ) : ℝ := max 0 (min t (Nat.card κ))

def line {M : Width τ} (F : Frame W M) (c : ℝ) : Rough L κ where
  zero := ⊥
  unit := c
  A t := F.kernel κ (clamp κ (c * t)) 0 0
  x a := F.kernel κ (Nat.card κ) 0 (clamp κ (c * a))
  m a := F.kernel κ (Nat.card κ) 1 (clamp κ (c * a))

variable (W) in
class IsLine [Sheaves L] [Places L] (D : PrimeDivisors L RayPrime) : Prop where
  close : ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ ⦃M M' : Width τ⦄ [M.Linear] [M'.Linear] (F : Frame W M) (F' : Frame W M') (κ κ' : Type) [Finite κ] [Finite κ'] ⦃c c' : ℝ⦄,
    0 < M.scale → 0 < M'.scale → c ∈ Ioc 0 (δ * Nat.card κ) → c' ∈ Ioc 0 (δ * Nat.card κ') → |log (c * M.scale) - log (c' * M'.scale)| ≤ δ →
      (line κ F c).Close ε (line κ' F' c')
  near {M : Width τ} [M.Linear] (F : Frame W M) (κ : Type) [Finite κ] {p v} : 0 < Maass.Reduction.ValuationRanks.Valuations.ord (D.div p) v →
    ∀ ε > (0 : ℝ), ∀ c ∈ Ioc 0 (ε * Nat.card κ), ((line κ F c).map (val v ·)).Near ε
  period (Λ : Levels W) {l : ℝ} (p : RayPrime) : 0 < l → ∀ᵐ v ∂placesOver D p,
    ∀ c, (line Unit (Λ.frame ((p : ℕ) * l)) c).map (val v ·) = (line Unit (Λ.frame l) c).map (val v ·)
  starts {M : Width τ} [M.Linear] (F : Frame W M) (κ : Type) [Finite κ] [Nonempty κ] : ∃ i, Starts (line κ F 1) i ∧ ∀ t ∈ Icc (0 : ℝ) 1,
    ((line κ F 1).A t).comap (coord i) = step F none t ∧ ((line κ F 1).x t).comap (coord i) = step F (some 0) t ∧
      ((line κ F 1).m t).comap (coord i) = step F (some 1) t

end RankTwoForms.Integers.Pascal.Matching

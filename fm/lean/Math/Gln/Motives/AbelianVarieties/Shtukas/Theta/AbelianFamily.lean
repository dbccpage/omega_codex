import Gln.Motives.AbelianVarieties.Shtukas.PrimesAndReadings.AlgebraicPrimes

noncomputable section
namespace ShtukaTheory.Theta
open MeasureTheory Filter

def Mild {Pt : Type} (h : Pt → ℝ) (f : Pt → AlgebraicPrime → ℝ) : Prop :=
  ∃ k : ℕ, ∀ x, ∀ t ≥ (2 : ℝ), volume {v : AlgebraicPrime | v.p = 0 ∧ (t * h x) ^ k < f x v} ≤ .ofReal t⁻¹

variable (ℓ : ℕ) [Fact ℓ.Prime] (ι : Type) [Fintype ι] [DecidableEq ι]

variable {ℓ ι} in
def padicMatrixToZModPow {κ : Type} (n : ℕ) (A : Matrix κ ι ℤ_[ℓ]) : Matrix κ ι (ZMod (ℓ ^ n)) := A.map (PadicInt.toZModPow n)

structure Family where
  two_le : 2 ≤ Fintype.card ι
  Pt : Type
  h : Pt → ℝ
  one_le_h (x) : 1 ≤ h x
  betti : Pt → AlgebraicPrime → GL ι ℤ_[ℓ]
  locConst_betti (x n) : AlgebraicPrime.LocConst fun v => padicMatrixToZModPow n (betti x v).val
  skew : Pt → AlgebraicPrime → ℝ
  one_le_skew (x v) : 1 ≤ skew x v
  mild_skew : Mild h skew
  Good : Pt → AlgebraicPrime → Prop
  Cong : AlgebraicPrime → ℝ → Pt → Pt → Prop
  carry : AlgebraicPrime → Pt → Pt → GL ι ℤ_[ℓ]
  prime {x v} : Good x v → v.p.Prime
  good {v e x x'} : 0 < e → Cong v e x x' → Good x v ∧ Good x' v
  cong_open {v e x x'} (n) : 0 < e → Cong v e x x' →
    ∃ H : OpenSubgroup GalQ, ∀ g ∈ H, Cong (g • v) e x x' ∧ padicMatrixToZModPow n (carry (g • v) x x').val = padicMatrixToZModPow n (carry v x x').val

namespace Family
variable {ℓ ι} {ι' : Type} [Fintype ι'] [DecidableEq ι'] (X : Family ℓ ι) (X' : Family ℓ ι')

def HasMatrix (x : X.Pt) (x' : X'.Pt) (v : AlgebraicPrime) (f : Matrix ι' ι ℤ_[ℓ]) (A : Matrix ι' ι ℤ) : Prop :=
  f * (X.betti x v).val = (X'.betti x' v).val * A.map (Int.cast : ℤ → ℤ_[ℓ])

def IsHom (x : X.Pt) (x' : X'.Pt) (f : Matrix ι' ι ℤ_[ℓ]) (c : ℝ) : Prop :=
  ∀ v : AlgebraicPrime, v.p = 0 → ∃ A, X.HasMatrix X' x x' v f A ∧ ∀ i j, |(A i j : ℝ)| ≤ c * X.skew x v * X'.skew x' v

end Family
end ShtukaTheory.Theta

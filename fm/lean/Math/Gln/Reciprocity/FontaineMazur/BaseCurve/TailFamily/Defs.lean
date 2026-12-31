import Gln.Reciprocity.FontaineMazur.BaseCurve.GaussianStairs.Basic
import Gln.Reciprocity.FontaineMazur.BaseCurve.Tail.Defs

noncomputable section

open Filter Topology Real MeasureTheory MetricLattice CatZeroCone EuclideanCone FontaineMazurTheory.Weil
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.FirstCurve

variable {Λ : DepthSpace}

def Vanishes {E : Bundle Λ} (P : PrimeDepths Λ) (A : ℝ → E.Sub) (M : E.Sub) (u s e : ℝ) : Prop :=
  ∀ e' > e, ∀ᶠ p : ℕ in atTop, p.Prime →
    lengthMod ((s * exp u) • P p) (A (u + log p)) M ≤ e' * (s * exp u * log p)

def width (L : ℕ) : ℝ := ((L : ℝ) ^ 24)⁻¹

def weight (L : ℕ) : ℝ≥0 := (L : ℝ≥0) ^ 49

def cutoff (L : ℕ) : ℝ := 8 ^ L

def kappa (L : ℕ) (F : Finset ℕ) : ℝ := F.card * (weight L * (width L ^ 3 / 2))

structure IsLong (L : ℕ) (F : Finset ℕ) : Prop where
  zero : 0 ∉ F
  le_card : 2 ^ L ≤ F.card
  card_le : F.card ≤ 4 ^ L

namespace Stairs

variable {G : Ground Λ} {P : PrimeDepths Λ} (S : Stairs G.toBundle P) (L : ℕ) (F : Finset ℕ) (u : ℝ)

def long : RealFiltration G.Sub := weight L • S.thin (width L) u

def short : RealFiltration G.Sub :=
  (weight L * 2 ^ L) • S.stairs (width L) (u + L * log 2) (u + L * log 2 + width L / 4 ^ L)

def profile (i : ℕ) : RealFiltration G.Sub := if i = 0 then S.short L u else S.long L u

def profileSum : RealFiltration G.Sub := G.copySum F (S.profile L u)

def tails : G.Sub := tail G (cutoff L) (S.profileSum L (insert 0 F) u)

end Stairs

end FontaineMazurTheory.FirstCurve

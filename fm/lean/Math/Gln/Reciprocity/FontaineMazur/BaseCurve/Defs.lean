import Gln.Reciprocity.FontaineMazur.Ground.Bundle
import Gln.Reciprocity.FontaineMazur.WeilPairing.Defs

noncomputable section

open MeasureTheory Real MetricLattice

namespace FontaineMazurTheory

open Weil

variable {Λ : DepthSpace} {E : Bundle Λ}

namespace BaseCurve

structure IsDivisor (D : ℝ → ℝ) : Prop where
  nonneg : 0 ≤ D
  integrable : Integrable D

def Dominates (a δ : ℝ) (D D' : ℝ → ℝ) : Prop :=
  ∀ u, 0 < D' u → D' u + δ / min (exp u) (exp (u + a)) ≤ D (u + a)

def Apart (p : ℕ) (D D' : ℝ → ℝ) : Prop := ∀ u (j : ℤ), D u = 0 ∨ D' (u + j * log p) = 0

structure RochBelow (S : (ℝ → ℝ) → E.Sub) (M : ℝ → ℝ) : Prop where
  val_eq : ∀ {D}, IsDivisor D → D ≤ M → val (S D) = max (E.dim - deg D) 0
  map_sup : ∀ {D D'}, IsDivisor D → IsDivisor D' → D ≤ M → D' ≤ M → S (D ⊔ D') = S D ⊓ S D'

def FermatBelow (ϖ : Λ) (p : ℕ) (S : (ℝ → ℝ) → E.Sub) (M : ℝ → ℝ) : Prop :=
  ∀ ⦃L D D' : ℝ → ℝ⦄ ⦃j : ℤ⦄ ⦃δ : ℝ⦄, IsDivisor L → IsDivisor D → IsDivisor D' → L + D ≤ M → L + D' ≤ M →
    j ≠ 0 → 0 < δ → Dominates (j * log p) δ D D' → (S (L + D)).red (δ • ϖ) ≤ (S (L + D')).red (δ • ϖ)

def UnramifiedBelow (ϖ : Λ) (p : ℕ) (S : (ℝ → ℝ) → E.Sub) (M : ℝ → ℝ) : Prop :=
  ∀ ⦃L D D' : ℝ → ℝ⦄ ⦃δ : ℝ⦄, IsDivisor L → IsDivisor D → IsDivisor D' → L + D + D' ≤ M →
    0 < δ → Apart p D D' → contact (δ • ϖ) (S (L + D)) (S (L + D')) = 0

structure IsFirstCurve (P : PrimeDepths Λ) (c b : ℝ) (S : (ℝ → ℝ) → E.Sub) : Prop where
  cap_pos : 0 < c
  scale_pos : 0 < b
  isNeutral : E.IsNeutral
  dim_eq : E.dim = 1
  roch : RochBelow S fun _ => c
  fermat : ∀ {p M}, p.Prime → Regular M → (∀ u, fold p M u ≤ c / log p) → (∀ u, M u ≤ c) →
    FermatBelow (b • P p) p S M
  unramified : ∀ {p M}, p.Prime → Regular M → (∀ u, fold p M u ≤ c / log p) → (∀ u, M u ≤ c) →
    UnramifiedBelow (b • P p) p S M
  degGE : ∀ {ν}, IsBalanced ν → IsSmooth ν → 0 ≤ ν → (∀ u, ν u ≤ c) → deg ν < 1 →
    (S ν).DegGE (-(b * ((1 - deg ν) * wt ν)))

def exactHeight (d : ℝ) (D : ℝ → ℝ) : ℝ := (d - deg D) * wt D + Q D

def fibreSlope (d : ℝ) (D : ℝ → ℝ) (u : ℝ) : ℝ := d * exp u - Weil.pairing D u

end BaseCurve

open BaseCurve in
structure IsBaseCurve (P : PrimeDepths Λ) (S : (ℝ → ℝ) → E.Sub) : Prop where
  isNeutral : E.IsNeutral
  val_eq : ∀ {D}, IsDivisor D → val (S D) = max (E.dim - deg D) 0
  map_sup : ∀ {D D'}, IsDivisor D → IsDivisor D' → S (D ⊔ D') = S D ⊓ S D'
  fermat : ∀ {p : ℕ} {L D D'} {j : ℤ} {δ : ℝ}, p.Prime → IsDivisor L → IsDivisor D → IsDivisor D' →
    j ≠ 0 → 0 < δ → Dominates (j * log p) δ D D' →
    (S (L + D)).red (δ • P p) ≤ (S (L + D')).red (δ • P p)
  unramified : ∀ {p : ℕ} {L D D'} {δ : ℝ}, p.Prime → IsDivisor L → IsDivisor D → IsDivisor D' →
    0 < δ → Apart p D D' → contact (δ • P p) (S (L + D)) (S (L + D')) = 0
  rough : ∃ K, ∀ D, IsTest D → 0 ≤ D → deg D < E.dim → (S D).DegGE (-((E.dim - deg D) * wt D + K * Q D))

end FontaineMazurTheory

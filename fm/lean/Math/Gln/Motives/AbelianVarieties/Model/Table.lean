import Gln.Motives.AbelianVarieties.Shtukas.Scaling.StageLattice
import Gln.Motives.AbelianVarieties.Model.Average.SmallHeightSections
import Gln.Motives.AbelianVarieties.Model.PrimeDivisors
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace ShtukaTheory.ModelOverPrimes
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Real Scaling
open GaussianFoundations (Lin Sheaves Places PrimeDivisors On Bdl)
open GaussianFoundations.Flag (extendedHeight)
open GaussianFoundations.Motives (Aut Loc redAt)
open GaussianFoundations.Integers (PrimePlace placesOver)
open FiniteCoverTheory.DivisibilityMarkings.Host (IsEmb IsProd)
variable {L : Lin} [GaussianFoundations.World L] [Sheaves L] [Places L] {G : Type} [Group G] [Fintype G]

variable (L G) in
structure Table where
  fil : Nat.Primes → ℝ → L.Sub Unit
  ker : Strip G → L.Sub Unit
  curve : AlgebraicPrime → ℝ → L.Sub Unit

namespace Table
variable (T : Table L G)

structure Generic (r : GalQ →* G) (A : Finset ℕ) (cost : ℝ) : Prop where
  ht_fil {p : Nat.Primes} {w} : p.val ∈ A → 0 ≤ w → w ≤ 1 → extendedHeight (T.fil p w) = 0
  len_fil {p : Nat.Primes} {w} : p.val ∈ A → 0 ≤ w → w ≤ 1 → GaussianFoundations.rk (T.fil p w) = w
  fil_mono {p : Nat.Primes} {w w'} : p.val ∈ A → 0 ≤ w → w ≤ w' → w' ≤ 1 → T.fil p w ≤ T.fil p w'
  isBundleKer {B} : B.Ok → Bdl (T.ker B)
  ker_anti {B B' : Strip G} : B.Ok → B'.Ok → B.σ = B'.σ → B.lo ≤ B'.lo → B'.hi ≤ B.hi → B'.h ≤ B.h → T.ker B ≤ T.ker B'
  len_ker {p : Nat.Primes} {B w} : p.val ∈ A → B.Ok → B.mass ≤ w → w ≤ 1 → GaussianFoundations.rk (T.ker B ⊓ T.fil p w) = w - B.mass
  ht_ker {B} : B.Ok → B.h * (B.hi - B.lo) ≤ 1 → extendedHeight (T.ker B) ≤ .ofReal (B.comass * (1 + cost * B.h * log (2 / (B.hi - B.lo))))
  ht_curve {v : AlgebraicPrime} (a) : v.p ∈ A → extendedHeight (T.curve v a) = 0
  curve_anti {v : AlgebraicPrime} : v.p ∈ A → Antitone (T.curve v)
  len_curve {v : AlgebraicPrime} {a} : v.p ∈ A → 0 ≤ a → 1 - localDegree r v * a ≤ GaussianFoundations.rk (T.curve v a)
  gentle {p : Nat.Primes} {B : Strip G} {w} : p.val ∈ A → B.Ok → B.lo < B.hi → B.h * logPrime p ≤ w → w ≤ 1 →
    Gentle (T.ker B ⊓ T.fil p w) (T.fil p w) (w * exp B.lo)
      (B.mass * exp B.lo * (2 * (B.hi - B.lo + B.h * (cost * log (2 / (B.hi - B.lo)) + logPrime p))))

structure At (Z : Zones L) (r : GalQ →* G) (A : Finset ℕ) (ω : PrimePlace L) : Prop where
  cross {q : Nat.Primes} {φ B B' Δ} : q.val ∈ A → (Z.pri ω).p = q → (Z.pri ω).IsFrob φ → 0 < Δ →
    Motives.Strip.Covers B B' q (r φ) Δ → B'.h * logPrime q ≤ 1 → redTo Z.D ω Δ (T.ker B) ≤ redTo Z.D ω Δ (T.ker B')
  cross_fil {p : Nat.Primes} {φ B B' Δ w} : p.val ∈ A → (Z.pri ω).p = p → (Z.pri ω).IsFrob φ → 0 < Δ →
    Motives.Strip.Covers B B' p (r φ) Δ → B.h * logPrime p ≤ w → w ≤ 1 →
    redTo Z.D ω Δ (T.ker B ⊓ T.fil p w) ≤ redTo Z.D ω Δ (T.ker B' ⊓ T.fil p w)
  vanish {p : Nat.Primes} {B Δ w w'} : p.val ∈ A → (Z.pri ω).p = p → B.Ok → 0 < Δ → 0 ≤ w' → w ≤ 1 →
    Δ ≤ (w - w' - B.h * logPrime p) * exp B.lo → redTo Z.D ω Δ (T.fil p w') ≤ redTo Z.D ω Δ (T.ker B ⊓ T.fil p w)
  unit {p q : Nat.Primes} {B Δ w} : p.val ∈ A → q.val ∈ A → p ≠ q → (Z.pri ω).p = q → B.Ok → 0 < Δ →
    B.h * logPrime q ≤ w → w ≤ 1 → redTo Z.D ω Δ (T.fil p w) ⊔ redTo Z.D ω Δ (T.ker B) = ⊤
  onto {p : Nat.Primes} {ι : Type} {s : Finset ι} {B : ι → Strip G} {Δ w} : p.val ∈ A → (Z.pri ω).p = p → 0 < Δ →
    Motives.Strip.Family s B → Motives.Strip.InPeriod s B p w → 0 ≤ w → w ≤ 1 →
    GaussianFoundations.exc (redTo Z.D ω Δ (T.fil p w)) (s.inf fun i => redTo Z.D ω Δ (T.ker (B i) ⊓ T.fil p w)) = ∑ i ∈ s, (B i).mass
  curve_vanish {v : AlgebraicPrime} {g B a Δ} : v.p ∈ A → B.Ok → r g = B.σ → g • v = Z.pri ω → B.h * log v.p ≤ 1 → 0 < Δ →
    Δ ≤ (a - B.h * log v.p) * exp B.lo → redTo Z.D ω Δ (T.curve v a) ≤ redTo Z.D ω Δ (T.ker B)

end Table

def HasTables (Z : Zones L) : Prop := ∃ c : ℝ, ∀ (K : Level) (A : Finset ℕ), (∀ q ∈ A, K.Good q) →
  ∃ (G : Type) (_ : Group G) (_ : Fintype G) (r : GalQ →* G) (cost : ℝ) (T : Table L G), Function.Surjective r ∧ (∀ g, r g = 1 ↔ g ∈ K.H) ∧
    0 ≤ cost ∧ cost ≤ c * (1 + K.cost) ∧ T.Generic r A cost ∧ ∀ᵐ ω ∂allPlaces Z.D, T.At Z r A ω

end ShtukaTheory.ModelOverPrimes

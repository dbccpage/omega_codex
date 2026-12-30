import Gln.GaussianModel.Foundations.Statement.GaloisExtensions
import Gln.GaussianModel.Foundations.Motives.Reductions.Main
import Gln.GaussianModel.Foundations.Motives.ClassicalTheorems.Main
import Gln.GaussianModel.Foundations.Motives.Reductions.Measurable
import Gln.GaussianModel.Foundations.Integers.LocalDistance
import Gln.GaussianModel.Foundations.Integers.Covers
import Gln.GaussianModel.Foundations.CompactLieGroups.Basic
import Gln.GaussianModel.Foundations.CompactLieGroups.Exponential

namespace GaussianFoundations.Motives.Tests
open Filter Topology MeasureTheory Set
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow}

theorem frob_unique {Θ : Integers.Theta L} {N : Integers.Cover Θ Z} {c c' : Curve Θ.primes Z} (b : c.BelongsTo N) (b' : c'.BelongsTo N) {p}
    (g : p ∈ c.good) (g' : p ∈ c'.good) : ∀ᵐ v ∂Integers.placesOver Θ.primes p, c.frob (p, v) = c'.frob (p, v) := by
  filter_upwards [b.periods p g, b'.periods p g'] with v e e'
  obtain ⟨n, h⟩ := Subgroup.mem_zpowers_iff.1 ((e'.symm.trans e).le (Subgroup.mem_zpowers _))
  have k := congrArg Z.pos h
  rw [Z.pos_zpow, c.pos_frob, c'.pos_frob] at k
  obtain rfl : n = 1 := by exact_mod_cast (mul_eq_right₀ (Integers.log_prime_pos p).ne').1 k
  simpa using h

theorem apart_reduced {v : L.Place} (r : RegularPlace v) {a : ℝ} (p : 0 < a) (X Y : L.Sub Unit) (h : Places.val v X ⊔ Places.val v Y = ⊤) : 1 ≤ rk (redAt v a X ⊔ redAt v a Y) := by
  have := Integers.le_locDist v a X Y
  rw [r.locDist_eq p, dist_eq_two_mul_excess, dist_eq_two_mul_excess, exc, exc, h] at this
  simp at this; linarith

theorem recurs_measurable (A : ℝ → L.Sub Unit) (Ξ : Finset ℝ) (h ε : ℝ) :
    MeasurableSet {ω : Integers.PrimePlace L | ∀ ξ ∈ Ξ, Integers.thickDist D ω h (A ξ) (A (ξ - Real.log ω.1)) ≤ ε} := by
  have k (ξ) : Measurable fun ω : Integers.PrimePlace L => Integers.thickDist D ω h (A ξ) (A (ξ - Real.log ω.1)) :=
    measurable_from_prod_countable_right fun p => by have := Places.measurable_order (D.div p); simp only [Integers.thickDist]; fun_prop
  convert Ξ.measurableSet_biInter fun ξ _ => measurableSet_le (k ξ) (measurable_const (a := ε))
  ext; simp

theorem most_false : ¬Integers.HoldsForMostPlaces D fun _ => False := fun h =>
  (ENNReal.ofReal_pos.2 one_pos).ne' <| tendsto_nhds_unique (PrimeWeights.tendsto_window D zero_le_one) (by simpa using h 1)

open scoped Matrix.Norms.Frobenius in
theorem lie_iff_matrices : Z.Lie ↔ ∃ (n : ℕ) (ρ : Z.ker →* Matrix (Fin n) (Fin n) ℂ), Continuous ρ ∧ Function.Injective ρ :=
  Integers.lie_iff.trans ⟨fun h => have : Lie.IsLie Z.ker := ⟨h⟩; let ⟨n, ρ, c, _, i⟩ := Lie.exists_faithful (G := Z.ker); ⟨n, ρ, c, i⟩,
    fun ⟨_, ρ, c, i⟩ => Galois.noSmallSubgroups_of_injective ρ c i⟩

end GaussianFoundations.Motives.Tests

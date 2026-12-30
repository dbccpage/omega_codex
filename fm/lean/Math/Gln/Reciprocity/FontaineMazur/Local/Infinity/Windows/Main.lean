import Gln.Reciprocity.FontaineMazur.Local.Infinity.Windows.AboveDepth
import Gln.Reciprocity.FontaineMazur.Local.Infinity.Windows.BlindLowDigits
import Gln.Reciprocity.FontaineMazur.Local.Infinity.Windows.ProgressionBarycentres
import Gln.Reciprocity.FontaineMazur.Local.WeilGroups.InfinitePlaces

open Filter Topology CatZeroCone EuclideanCone FontaineMazurTheory.Traces FontaineMazurTheory.Fine FontaineMazurTheory.Window FontaineMazurTheory.Registers
open Real (exp log)
open FontaineMazurTheory.Local.Infinity.Poles (Ball)
open FontaineMazurTheory.Local.Lattice (levels)
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace FontaineMazurTheory.Local.Infinity.Legs

variable {Λ : DepthSpace} {G : Ground Λ} [Registers G] {P : PrimeDepths Λ} {V : FieldDepths P ℚ} {X : FiltrationCone ℚ}
  (W : ReceivesPaths X G V) {Ω Ω' : Type} [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']

variable {K L : Type} [Group K] [TowerGroup K] [Field L] [CharZero L] [IsGalois ℚ L] {T : Tower K L G} {𝒱 : Set T.Place}

omit [Registers G] in
open MeasureTheory in
theorem depth_inf_primes (band : Poles.IsBoundedBelowRealPlaces T 𝒱) (t : ℝ) (pos : 0 < t) (p : ℕ) : t • T.depth 𝒱 ⊓ T.primes p = 0 := by
  by_cases prime : p.Prime
  · have finite := (ENNReal.toReal_pos_iff.1 band.pos).2.ne
    obtain ⟨_, -, real⟩ := band.real
    rw [Sites.depth, ← T.chart.indicator_const band.measurable finite, ← T.chart_prime prime]
    refine T.chart.inf_eq_zero ((integrableOn_const finite).integrable_indicator band.measurable)
      ((integrableOn_const (C := (1 : ℝ)) (s := {v | T.prime v = p}) (by simp [T.volume_prime prime])).integrable_indicator
        (T.measurable_prime (measurableSet_singleton p))) (funext fun v => ?_)
    by_cases mem : v ∈ 𝒱
    · simp [mem, T.prime_eq_zero (real v mem).1.pos, prime.ne_zero.symm, pos.le]
    · simp [mem, Set.indicator_nonneg]
  · rw [T.primes.eq_zero prime, inf_eq_right]
    exact smul_nonneg pos.le (Principle.IsBand.depth_pos ⟨band.measurable, band.pos⟩).le

theorem exists_ideals [IsAlgClosed L] {M : Models} (windows : HasWindows G T.places M) :
    ∃ 𝔞 : Poles.Ideals G T.primes, ∀ 𝒱, Poles.IsBoundedBelowRealPlaces T 𝒱 → 𝔞.Collapse (T.depth 𝒱) := by
  obtain ⟨W⟩ := windows ℚ (algebraMap ℚ _)
  have eq : T.places.primes = T.primes := T.places_primes
  rw [← eq]
  exact ⟨ideals W, fun 𝒱 band => ((hasWindowTests_depth W eq band).isBlind_of_hasTests eq band).collapse
    (Principle.IsBand.depth_pos ⟨band.measurable, band.pos⟩) (eq ▸ depth_inf_primes band)⟩

end FontaineMazurTheory.Local.Infinity.Legs

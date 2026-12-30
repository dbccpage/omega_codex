import Gln.GaussianModel.MaassForms.RemoteFields.Depth.RegularPlaces
import Gln.GaussianModel.MaassForms.RemoteFields.Field.LiouvilleEmbedding
import Gln.GaussianModel.RankTwo.Arithmetic.PositionBoxes
import Gln.GaussianModel.RankTwo.BaseField.Covers.Periods
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.MeanOverPlaces

noncomputable section
namespace RankTwoForms.Arithmetic.ArithmeticSynthesis
open GaussianFoundations GaussianFoundations.Places GaussianFoundations.Integers Maass Filter Topology Set MeasureTheory
open Maass.Reduction.ValuationRanks.Valuations (ord)
open scoped ENNReal

variable {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {ℓ s c : ℝ} {δ : ℝ≥0∞}

variable (Q : Square Θ) [Q.Crossings]

structure Sound (c : ℝ) (x : PrimePlace L) : Prop where
  pos : 0 < c
  regular : Motives.RegularPlace x.2
  order_pos : 0 < order (Θ.primes.div x.1) x.2
  ord_eq : ord (Θ.primes.div x.1) x.2 = order (Θ.primes.div x.1) x.2
  le : c * (Real.log x.1 * order (Θ.primes.div x.1) x.2) ≤ Q.unit x

theorem exists_sound (e : 0 < δ) : ∃ c, ∀ᶠ s in atTop, window Θ.primes 1 s {x | ¬Sound Q c x} ≤ δ := by
  obtain ⟨c, pos, h⟩ := Square.Crossings.comparable (Q := Q) (δ / .ofReal (fldDeg * Real.log 4 * Real.exp 1)) (ENNReal.div_pos e.ne' ENNReal.ofReal_ne_top)
  refine ⟨c, (eventually_primesIn h 1).mono fun s h => (window_le fun p m => le_trans (measure_mono_ae ?_) (h p m)).trans ENNReal.mul_div_le⟩
  filter_upwards [Remote.ae_regular Θ.primes p, (placesOver_ac Θ.primes p).ae_le (ae_ord_eq_order (Θ.primes.div p))] with v ⟨r, o⟩ e n k
  exact n ⟨pos, r, o, e, (le_div_iff₀ (mul_pos (log_prime_pos p) o)).1 k.1⟩

variable {Q}

theorem Sound.unit_pos {x} (s : Sound Q c x) : 0 < Q.unit x := (mul_pos s.pos (mul_pos (log_prime_pos _) s.order_pos)).trans_le s.le

end RankTwoForms.Arithmetic.ArithmeticSynthesis

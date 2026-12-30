import Gln.GaussianModel.RankTwo.Points.Blocks.VanishingMeanErrors
import Gln.GaussianModel.RankTwo.Points.RandomPoints.TypicalPrimes
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.VaryingPlaces
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.PrimePowers

noncomputable section
namespace RankTwoForms.Points.Knives.Short
open GaussianFoundations Maass Planes Filter Finset MeasureTheory Real
open Maass.Reduction.ValuationRanks.Valuations (ord)
variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {ι : Type} [Finite ι] {t c c' e θ : ℝ} {P P' : RayPrime → L.Place → Prop}

variable (W) in
def Usually (t c : ℝ) (P : RayPrime → L.Place → Prop) : Prop := window W.primes 1 t {x | ¬P x.1 x.2} ≤ .ofReal c

theorem exp_le_prime {p} (m : p ∈ primesIn 1 t) : exp t ≤ p.1 := (le_log_iff_exp_le (prime_pos p)).1 (mem_primesIn.1 m).1

theorem weight_le {p} (m : p ∈ primesIn 1 t) (h : 1 ≤ c * exp t) : log p.1 / p.1 ≤ c * log p.1 := by
  have o : 0 < c := pos_of_mul_pos_left (one_pos.trans_le h) (exp_pos t).le
  grw [exp_le_prime m] at h
  rw [div_le_iff₀ (prime_pos p)]; nlinarith [log_prime_pos p]

theorem testAt_one (p v) {κ : Type} [Finite κ] (f : Mat ι κ) (X) : testAt (power W p 1) v θ f X = testAt (W.primes.div p) v (θ * log p.1 / classDeg) f X := by
  rw [testAt_power W p v θ f X]; congr 1; ring

namespace Usually

theorem mono (h : Usually W t c P) (l : c ≤ c') (k : ∀ p ∈ primesIn 1 t, ∀ v, 0 < ord (power W p 1) v → P p v → P' p v) : Usually W t c' P' := by
  refine le_trans (measure_mono_ae ?_) (h.trans (ENNReal.ofReal_le_ofReal l))
  rw [window_eq_primePlaces]
  refine (ae_primePlaces _).2 fun p m => (placeLaw _ p).ae_ord_pos.mono fun v o => mt (k p (by_contra fun n => by simp only [n] at m; simp at m) v ?_)
  exact (ord_power_pos W p).2 o

theorem of_forall (h : ∀ p v, P p v) : Usually W t c P := by simp [Usually, h]

theorem and (h : Usually W t c P) (k : Usually W t c' P') : Usually W t (|c| + |c'|) fun p v => P p v ∧ P' p v := by
  simp only [Usually, not_and_or, Set.ofPred_or] at h k ⊢
  grw [measure_union_le, h, k, ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _), ← le_abs_self, ← le_abs_self]

theorem all {P : ℕ → RayPrime → L.Place → Prop} {a : ℕ → ℝ} (h : ∀ n, Usually W t (a n) (P n)) (o : ∀ n, 0 ≤ a n) (s : HasSum a c) :
    Usually W t c fun p v => ∀ n, P n p v := by
  simp only [Usually, not_forall, Set.ofPred_exists] at h ⊢
  grw [measure_iUnion_le, ENNReal.tsum_le_tsum h, ← ENNReal.ofReal_tsum_of_nonneg o s.summable, s.tsum_eq]

theorem dist {X Y : RayPrime → L.Sub ι} (p : 0 < θ) (o : 0 < e) (h : ∑ p ∈ primesIn 1 t, log p.1 / p.1 * distAt (power W p θ) (X p) (Y p) ≤ c) :
    Usually W t (c / e) fun p v => (testAt (power W p 1) v).dist θ (X p) (Y p) ≤ e := by
  rw [Usually, window_eq_primePlaces]
  refine le_trans (measure_mono fun x n => ?_) (primePlaces_dist_le _ (X := X) (Y := Y) (fun q _ => div_pos (mul_pos p (log_prime_pos q)) (Nat.cast_pos.2 classDeg_pos)) o fun s _ => le_trans ?_ h)
  · simpa only [Tests.dist, Tests.exc, testAt_one, Set.mem_ofPred_eq] using (not_le.1 n).le
  simp only [ite_mul, zero_mul, sum_ite_mem, ← power_eq]
  exact sum_le_sum_of_subset_of_nonneg inter_subset_right fun q _ _ => mul_nonneg (weight_pos q).le (distAt_nonneg (modulus_power p).toPosDiv ..)

theorem loss {X Y : L.Sub ι} (x : Bdl X) (y : Bdl Y) (p : 0 < c) (o : 0 < e) (h : 1 ≤ c * θ * exp t) :
    Usually W t (c * (classDeg * (ht X + ht Y)) / e) fun p v => exc X Y - (testAt (power W p 1) v).exc θ X Y ≤ e := by
  have := classDeg_pos
  rw [Usually, window_eq_primePlaces, ← ht_prod x y, ← mul_assoc]
  refine le_trans (measure_mono fun z n => ?_) (primePlaces_loss_le (.fst + .snd) _ (θ := fun p => θ * log p.1 / classDeg) (Bdl.prod x y) (by positivity) (fun q m => ?_) o)
  · have n := (not_le.1 n).le
    simpa [Tests.exc, testAt_one, exc, ← Lin.Sub.sup_eq_map] using n
  split_ifs at m ⊢ with k
  exacts [(weight_le k h).trans_eq (by field), m.false.elim]

end Usually
end RankTwoForms.Points.Knives.Short

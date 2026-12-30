import Gln.GaussianModel.Foundations.Motives.ClassicalTheorems.Main

noncomputable section
namespace GaussianFoundations.SlidingFunctions
open Filter Topology Real
open Integers (primesIn mem_primesIn eventually_primesIn weight_pos)
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

def PrimeMean (a : Nat.Primes → E) (m : E) : Prop :=
  ∀ len ≥ (0 : ℝ), Tendsto (fun P => ∑ p ∈ primesIn len P, (log p / p) • a p) atTop (𝓝 (len • m))

namespace PrimeMean
variable {a b : Nat.Primes → E} {m n : E}

theorem const (m : E) : PrimeMean (fun _ => m) m := fun _ l => by
  simpa only [Finset.sum_smul] using (Motives.PrimeWeights.tendsto_sum l).smul_const m

theorem add (h : PrimeMean a m) (k : PrimeMean b n) : PrimeMean (fun p => a p + b p) (m + n) := fun len l => by
  simpa only [smul_add, Finset.sum_add_distrib] using (h len l).add (k len l)

theorem map (h : PrimeMean a m) (f : E →L[ℝ] F) : PrimeMean (fun p => f (a p)) (f m) := fun len l => by
  simpa only [Function.comp_def, map_sum, map_smul] using (f.continuous.tendsto _).comp (h len l)

theorem const_mul {K : Type*} [RCLike K] {a : Nat.Primes → K} {m} (h : PrimeMean a m) (c : K) : PrimeMean (fun p => c * a p) (c * m) :=
  h.map (.mul ℝ K c)

theorem congr (h : PrimeMean a m) (e : ∀ᶠ p in cofinite, a p = b p) : PrimeMean b m := fun len l =>
  (h len l).congr' ((eventually_primesIn e len).mono fun _ k => Finset.sum_congr rfl fun p i => by rw [k p i])

theorem sum {I : Type*} (s : Finset I) {a : I → Nat.Primes → E} {m : I → E} (h : ∀ i ∈ s, PrimeMean (a i) (m i)) :
    PrimeMean (fun p => ∑ i ∈ s, a i p) (∑ i ∈ s, m i) := fun len l => by
  simpa only [Finset.smul_sum, Finset.sum_comm (t := s)] using tendsto_finsetSum s fun i k => h i k len l

theorem unique (h : PrimeMean a m) (k : PrimeMean a n) : m = n := by
  simpa using tendsto_nhds_unique (h 1 zero_le_one) (k 1 zero_le_one)

theorem mono {a b : Nat.Primes → ℝ} {m n} (h : PrimeMean a m) (k : PrimeMean b n) (l : ∀ᶠ p in cofinite, a p ≤ b p) : m ≤ n := by
  simpa using le_of_tendsto_of_tendsto (h 1 zero_le_one) (k 1 zero_le_one) ((eventually_primesIn l 1).mono fun _ k =>
    Finset.sum_le_sum fun p i => mul_le_mul_of_nonneg_left (k p i) (weight_pos p).le)

open Classical in
theorem share {a : Nat.Primes → ℝ} {m B t : ℝ} (h : PrimeMean a m) (le : ∀ᶠ p in cofinite, a p ≤ B) (lt : t < m) {len : ℝ} (l : 0 < len) :
    ∃ c > 0, ∀ᶠ P in atTop, c ≤ ∑ p ∈ primesIn len P with t < a p, log p / p := by
  have b : 0 < B - t := by linarith [h.mono (const B) le]
  have d : 0 < len * (m + -t) := mul_pos l (by linarith)
  refine ⟨len * (m + -t) / 2 / (B - t), by positivity, ?_⟩
  filter_upwards [(h.add (const (-t)) len l.le).eventually_const_le (half_lt_self d), eventually_primesIn le len] with P k le
  rw [div_le_iff₀ b, Finset.sum_filter, Finset.sum_mul]
  refine k.trans (Finset.sum_le_sum fun p i => ?_)
  rw [smul_eq_mul]
  split_ifs <;> nlinarith [le p i, weight_pos p]

end GaussianFoundations.SlidingFunctions.PrimeMean

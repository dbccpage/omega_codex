import Gln.GaussianModel.RankTwo.Square.Boxes
import Gln.GaussianModel.RankTwo.BaseField.Basic
import Gln.GaussianModel.RankTwo.Square.Tilings

noncomputable section
namespace RankTwoForms.Square
open GaussianFoundations Filter Topology MeasureTheory Set Real

variable {s t : Posn} {ℓ ℓ' : ℝ} {p : RayPrime} {i j : ℕ}

@[simps] def rowAt (ℓ : ℝ) (j : ℕ) : Posn := (j * sideOf ℓ, 0)

theorem disjoint_rowAt (n : i ≠ j) : Disjoint (boxAt (s + rowAt ℓ i) ℓ) (boxAt (s + rowAt ℓ j) ℓ) := by
  have k {i j : ℕ} (l : i < j) : (s + rowAt ℓ i).1 + sideOf ℓ ≤ (s + rowAt ℓ j).1 := by
    have : (i + 1 : ℝ) ≤ j := mod_cast l
    simp only [Prod.fst_add, rowAt_fst]; nlinarith [sideOf_nonneg ℓ]
  exact disjoint_boxAt (n.lt_or_gt.imp k k)

def roomOf (ℓ ℓ' : ℝ) : ℝ := volOf (sideOf ℓ - sideOf ℓ')

@[fun_prop] theorem continuous_roomOf : Continuous fun x : ℝ × ℝ => roomOf x.1 x.2 := by unfold roomOf; fun_prop
theorem roomOf_zero (n : 0 ≤ ℓ) : roomOf ℓ 0 = ℓ := by simp [roomOf, volOf_sideOf n]

def crossingPrimes (s : Posn) (ℓ ℓ' : ℝ) (t : Posn) : Finset RayPrime :=
  Set.Finite.toFinset (s := {p | t - p.frob ∈ boxAt s (volOf (max (sideOf ℓ - sideOf ℓ') 0))})
    ((eventually_cofinite.1 (tendsto_log_prime.eventually_ge_atTop (t.1 - s.1))).subset fun p h => (lt_sub_comm.1 (h.1.1 : s.1 < t.1 - log p)).not_ge)

theorem mem_crossingPrimes : p ∈ crossingPrimes s ℓ ℓ' t ↔ t - p.frob ∈ boxAt s (volOf (max (sideOf ℓ - sideOf ℓ') 0)) := Set.Finite.mem_toFinset _

theorem crossingPrimes_subset (m : p ∈ crossingPrimes s ℓ ℓ' t) : boxAt (t - p.frob) ℓ' ⊆ boxAt s ℓ := fun σ k => by
  rw [mem_crossingPrimes] at m
  have l : sideOf ℓ' < sideOf ℓ := by simpa [sideOf_volOf] using m.1.1.trans m.1.2
  have := add_mem_boxAt_add m k
  rw [add_comm _ σ, add_mem_boxAt, max_eq_left (sub_nonneg.2 l.le), sideOf_volOf (sub_nonneg.2 l.le), sub_add_cancel] at this
  simpa only [mem_boxAt, sideOf_volOf (sideOf_nonneg ℓ)] using this

theorem crossingPrimes_mem (m : p ∈ crossingPrimes s ℓ ℓ' t) : t - p.frob ∈ boxAt s ℓ := by
  refine boxAt_subset le_rfl ?_ ?_ ?_ (mem_crossingPrimes.1 m) <;> simp [sideOf_volOf, sideOf_nonneg]

theorem crossingPrimes_lt (m : p ∈ crossingPrimes s ℓ ℓ' t) : s.1 < t.1 - log p ∧ t.1 - log p < s.1 + sideOf ℓ := (crossingPrimes_mem m).1
theorem crossingPrimes_norm (m : p ∈ crossingPrimes s ℓ ℓ' t) : ‖t - p.frob - s‖ < sideOf ℓ := norm_lt_of_mem_boxAt (crossingPrimes_mem m)

theorem crossingPrimes_inj (a : p ∈ crossingPrimes (s + rowAt ℓ i) ℓ ℓ' t) (b : p ∈ crossingPrimes (s + rowAt ℓ j) ℓ ℓ' t) : i = j :=
  by_contra fun n => disjoint_left.1 (disjoint_rowAt n) (crossingPrimes_mem a) (crossingPrimes_mem b)

theorem eventually_crossingPrimes {Q : RayPrime → Prop} (h : ∀ᶠ p in cofinite, Q p) (s ℓ ℓ') : ∀ᶠ t in Posn.atTop, ∀ p ∈ crossingPrimes s ℓ ℓ' t, Q p := by
  filter_upwards [(eventually_cofinite.1 h).eventually_all.2 fun p _ => Posn.eventually_ge_atTop (s.1 + sideOf ℓ + log p)] with t k p m
  exact by_contra fun n => by linarith [k p n, (crossingPrimes_lt m).2]

theorem tendsto_crossingPrimes (s) (l : ℓ' ≤ ℓ) : Tendsto (fun t => ∑ p ∈ crossingPrimes s ℓ ℓ' t, log p / p) Posn.atTop (𝓝 (roomOf ℓ ℓ')) := by
  have n := sub_nonneg.2 (sideOf_mono l)
  refine ((Motives.PrimeWeights.tendsto_box (volOf_nonneg n)).comp (Posn.tendsto_add_atTop (-s - (sideOf (roomOf ℓ ℓ'), 0)))).congr fun t =>
    Finset.sum_congr (Finset.ext fun p => ?_) fun _ _ => rfl
  rw [mem_primesInBox, ← roomOf]; beta_reduce
  rw [add_comm t, ← sub_mem_boxAt, ← neg_mem_boxAt, neg_sub, mem_crossingPrimes, roomOf, max_eq_left n]

end RankTwoForms.Square

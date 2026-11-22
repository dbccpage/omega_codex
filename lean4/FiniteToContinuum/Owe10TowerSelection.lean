import WitnessedDifference.DyadicThreadTopologyPrices

namespace FiniteToContinuum.Owe10TowerSelection

open WitnessedDifference.DyadicPresentation (order)
open DyadicDualThreads (Thread intThread thirdThread)

theorem dyadic_orders_iff (M : Nat → Nat) :
    (M 0 = 1 ∧ ∀ n, M (n+1) = 2 * M n) ↔ ∀ n, M n = 2^n := by
  constructor
  · rintro ⟨base, step⟩ n
    induction n with
    | zero => exact base
    | succ n ih => rw [step, ih, Nat.pow_succ, Nat.mul_comm]
  · intro h
    exact ⟨h 0, fun n => by rw [h (n+1), h n, Nat.pow_succ, Nat.mul_comm]⟩

/-- Sending the coarse cyclic generator to twice the named fine generator
must kill its period N, i.e. M divides 2N. Strict growth fixes M. -/
theorem proper_generator_square_forces_double (N M : Nat)
    (pos : 0 < N) (growth : N < M) (period : M ∣ 2*N) : M = 2*N := by
  obtain ⟨k, hk⟩ := period
  cases k with
  | zero => simp at hk; omega
  | succ k =>
    cases k with
    | zero => simpa using hk.symm
    | succ k =>
      have bound := Nat.mul_le_mul_left M (show 2 ≤ k+1+1 by omega)
      omega

/-- In the cyclic presentations of orders N and qN with ordinary reduction,
even the exact two-element fiber over zero determines the multiplier. -/
theorem binary_zero_fiber_iff (q N : Nat) (pos : 0 < N) :
    (∀ r : Nat, (r < q*N ∧ r % N = 0) ↔ r = 0 ∨ r = N) ↔ q = 2 := by
  constructor
  · intro fiber
    have above := ((fiber N).mpr (Or.inr rfl)).1
    have lower : 1 < q := by
      apply Nat.lt_of_not_ge
      intro small
      have := Nat.mul_le_mul_right N small
      simp only [Nat.one_mul] at this
      omega
    by_cases large : 2 < q
    · have inside := Nat.mul_lt_mul_of_pos_right large pos
      have bad := (fiber (2*N)).mp ⟨inside, by simp⟩
      omega
    · omega
  · rintro rfl r
    constructor
    · rintro ⟨bound, zero⟩
      simpa using
        (WitnessedDifference.DyadicPresentation.restriction_fiber N 0 r pos bound).mp zero
    · rintro (rfl | rfl) <;> exact ⟨by omega, by simp⟩

/-- Keep the first L inclusions of the source. Triple the order thereafter. -/
def multiplier (L n : Nat) := if n < L then 2 else 3
def mixed (L : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => multiplier L n * mixed L n

theorem mixed_prefix (L n : Nat) (within : n ≤ L) : mixed L n = order n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have before : n < L := by omega
    simp only [mixed, multiplier, if_pos before, order, ih (Nat.le_of_lt before)]

/-- Reduction composes and the injection respects addition and the finite
pairing, for any multiplier. These identities apply at *every* mixed step. -/
theorem multiplier_laws (q N x y k : Nat) :
    (x % (q*N)) % N = x % N ∧
    (q*x + q*y) % (q*N) = q*((x+y)%N) ∧
    (k*(q*x)) % (q*N) = q*(((k%N)*x)%N) := by
  refine ⟨Nat.mod_mod_of_dvd x ⟨q, Nat.mul_comm _ _⟩, ?_, ?_⟩
  · rw [← Nat.mul_add, Nat.mul_mod_mul_left]
  · rw [Nat.mul_left_comm k q, Nat.mul_mod_mul_left, Nat.mod_mul_mod]

theorem mixed_first_extra_branch (L a : Nat) (ha : a < order L) :
    mixed L (L+1) = 3 * order L ∧
    a + 2 * order L < mixed L (L+1) ∧
    (a + 2 * order L) % mixed L L = a ∧
    a + 2 * order L ≠ a ∧ a + 2 * order L ≠ a + order L := by
  have pos := WitnessedDifference.DyadicPresentation.order_positive L
  have base := mixed_prefix L L (Nat.le_refl _)
  have next : mixed L (L+1) = 3 * order L := by simp [mixed, multiplier, base]
  refine ⟨next, by rw [next]; omega, ?_, by omega, by omega⟩
  rw [base, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]

/-- The same construction of all compatible sequences works on any supplied
schedule. It does not impose a growth rate on that schedule. -/
def Compatible (M s : Nat → Nat) : Prop :=
  (∀ n, s n < M n) ∧ ∀ n, s (n+1) % M n = s n

theorem all_families_limit (M : Nat → Nat) {X : Type u} (c : X → Nat → Nat)
    (ok : ∀ x, Compatible M (c x)) :
    ∃ f : X → {s // Compatible M s}, (∀ x n, (f x).val n = c x n) ∧
      ∀ g : X → {s // Compatible M s}, (∀ x n, (g x).val n = c x n) → g = f := by
  exact ⟨fun x => ⟨c x, ok x⟩, fun _ _ => rfl,
    fun _ agrees => funext fun x => Subtype.ext (funext (agrees x))⟩

/-- The existence part of the cone property on a singleton already tests
whether a proposed carrier realizes every compatible family. -/
theorem singleton_cones_iff_onto {X : Type u} (read : X → Thread) :
    (∀ c : Unit → Thread, ∃ f : Unit → X, ∀ u n, (read (f u)).t n = (c u).t n) ↔
    Function.Surjective read := by
  constructor
  · intro cones t
    obtain ⟨f, eq⟩ := cones (fun _ => t)
    exact ⟨f (), WitnessedDifference.DyadicThreadTopologyPrices.Thread.ext (eq ())⟩
  · intro onto c
    obtain ⟨x, hx⟩ := onto (c ())
    exact ⟨fun _ => x, fun u n => by cases u; rw [hx]⟩

private theorem prefix_integer (t : Thread) (j n : Nat) (hj : j ≤ n) :
    (intThread (t.t n)).t j = t.t j := by
  change (((t.t n : Int) % (2 : Int)^j).toNat) = t.t j
  have cast : (↑(t.t n % 2^j) : Int) = (t.t n : Int) % (2 : Int)^j := by
    simp only [Int.natCast_emod, Int.natCast_pow, Int.cast_ofNat_Int]
  rw [← cast, Int.toNat_natCast, DyadicDualThreads.prefix_agrees_with_natural t n j hj]

/-- The image contains limits of sequences of its elements whenever each
finite coordinate eventually agrees with the corresponding limit coordinate. -/
def ClosedUnderPrefixLimits {X : Type u} (read : X → Thread) : Prop :=
  ∀ (seq : Nat → Thread) (t : Thread), (∀ n, ∃ x, read x = seq n) →
    (∀ j, ∃ N, ∀ n, N ≤ n → (seq n).t j = t.t j) → ∃ x, read x = t

theorem closed_iff_onto {X : Type u} (read : X → Thread)
    (naturals : ∀ k : Nat, ∃ x, read x = intThread k) :
    ClosedUnderPrefixLimits read ↔ Function.Surjective read := by
  constructor
  · intro closed t
    apply closed (fun n => intThread (t.t n)) t (fun n => naturals (t.t n))
    exact fun j => ⟨j, fun n hj => prefix_integer t j n hj⟩
  · exact fun onto _ t _ _ => onto t

/-- Integers give every finite prefix of every thread, and the coordinates
separate all integers. The inverse-of-three thread still has no integer. -/
theorem integer_control :
    (∀ (t : Thread) (n : Nat), ∃ m : Int, ∀ j, j ≤ n → (intThread m).t j = t.t j) ∧
    Function.Injective intThread ∧ ¬ Function.Surjective intThread ∧
    ¬ ClosedUnderPrefixLimits intThread := by
  have misses : ¬ Function.Surjective intThread := by
    intro onto
    obtain ⟨m, hm⟩ := onto thirdThread
    exact DyadicDualThreads.third_thread_not_integer m (congrArg Thread.t hm)
  exact ⟨fun t n => ⟨t.t n, fun j hj => prefix_integer t j n hj⟩,
    fun _ _ h => WitnessedDifference.DyadicThreadTopologyPrices.intThread_injective h,
    misses, fun h => misses ((closed_iff_onto intThread (fun k => ⟨k, rfl⟩)).mp h)⟩

/-- Given a stabilization time for each coordinate, the stabilized readings
form a thread. The times do not have to be increasing. -/
theorem stable_coordinates_have_limit (s : Nat → Thread) (time : Nat → Nat)
    (stable : ∀ j n, time j ≤ n → (s n).t j = (s (time j)).t j) :
    ∃ t : Thread, ∀ j n, time j ≤ n → (s n).t j = t.t j := by
  refine ⟨{ t := fun j => (s (time j)).t j,
            lt := fun j => (s (time j)).lt j, compat := ?_ }, stable⟩
  intro j
  let k := max (time j) (time (j+1))
  have lo := stable j k (Nat.le_max_left _ _)
  have hi := stable (j+1) k (Nat.le_max_right _ _)
  exact (congrArg (fun a => a % 2^j) hi.symm).trans (((s k).compat j).trans lo)

/-- This single sequence of ordinary integers converges in the full thread
space and has no limit in the integers with their inherited prefix topology. -/
theorem inverse_three_prefix_limit :
    let s := fun n : Nat => intThread (thirdThread.t n)
    (∀ j n, j ≤ n → (s n).t j = thirdThread.t j) ∧
    ¬ ∃ m : Int, ∀ j, ∃ N, ∀ n, N ≤ n → (s n).t j = (intThread m).t j := by
  dsimp only
  refine ⟨fun j n h => prefix_integer thirdThread j n h, ?_⟩
  rintro ⟨m, hm⟩
  apply DyadicDualThreads.third_thread_not_integer m
  funext j
  obtain ⟨N, hN⟩ := hm j
  exact (hN (max j N) (Nat.le_max_right j N)).symm.trans
    (prefix_integer thirdThread j (max j N) (Nat.le_max_left j N))

#print axioms dyadic_orders_iff
#print axioms proper_generator_square_forces_double
#print axioms binary_zero_fiber_iff
#print axioms mixed_prefix
#print axioms multiplier_laws
#print axioms mixed_first_extra_branch
#print axioms all_families_limit
#print axioms singleton_cones_iff_onto
#print axioms closed_iff_onto
#print axioms integer_control
#print axioms stable_coordinates_have_limit
#print axioms inverse_three_prefix_limit

end FiniteToContinuum.Owe10TowerSelection

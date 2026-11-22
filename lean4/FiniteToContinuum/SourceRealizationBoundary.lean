import FiniteToContinuum.Owe10TowerSelection
import FiniteToContinuum.RetainedSourceRepair

/-!
OWE-10. Separate a supplied operation for observable growth from a larger
carrier named in a type. For realization on an original carrier, test even
certificates whose finite observation depth depends on the missing thread.
-/

namespace FiniteToContinuum.SourceRealizationBoundary

open FiniteToContinuum.DyadicDualThreads (Thread intThread thirdThread)
open FiniteToContinuum.Owe10TowerSelection (integer_control)

/-- Each step is an operation on stages supplied by the source system.
Old readings persist and a new occupant has a reading outside the old image. -/
structure FreshSteps (O : Type u) where
  V : Nat → Type v
  read : (n : Nat) → V n → O
  seed : V 0
  keep : (n : Nat) → V n → V (n+1)
  newPoint : (n : Nat) → V (n+1)
  preserves : ∀ n x, read (n+1) (keep n x) = read n x
  fresh : ∀ n x, read (n+1) (newPoint n) ≠ read n x

def FreshSteps.points {O : Type u} (s : FreshSteps O) :
    (n : Nat) → Fin (n+1) → s.V n
  | 0 => fun _ => s.seed
  | n+1 => Fin.cases (s.newPoint n) (fun i => s.keep n (s.points n i))

theorem FreshSteps.readings_injective {O : Type u} (s : FreshSteps O) (n : Nat) :
    Function.Injective (fun i => s.read n (s.points n i)) := by
  induction n with
  | zero => intro i j _; exact Fin.ext ((Nat.lt_one_iff.mp i.isLt).trans (Nat.lt_one_iff.mp j.isLt).symm)
  | succ n ih =>
    intro i j
    refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
    · intro _; rfl
    · simp [FreshSteps.points, s.preserves, s.fresh]
    · intro eq
      have bad : s.read (n+1) (s.newPoint n) = s.read n (s.points n a) := by
        simpa [FreshSteps.points, s.preserves] using eq.symm
      exact (s.fresh n _ bad).elim
    · intro eq
      exact congrArg Fin.succ (ih (by simpa [FreshSteps.points, s.preserves] using eq))

/-- Faithful old readings turn observational preservation into injection on
the whole old carrier. Without this term only the selected readings persist. -/
theorem FreshSteps.keep_injective {O : Type u} (s : FreshSteps O) (n : Nat)
    (faithful : Function.Injective (s.read n)) : Function.Injective (s.keep n) := by
  intro x y eq
  apply faithful
  rw [← s.preserves n x, ← s.preserves n y, eq]

theorem observable_extension_can_identify_old :
    (∀ x : Bool, id ((fun _ : Bool => false) x) = (fun _ : Bool => false) x) ∧
    (∀ x : Bool, id true ≠ (fun _ : Bool => false) x) ∧
    ¬ Function.Injective (fun _ : Bool => false) := by
  refine ⟨fun _ => rfl, fun _ => (by decide : true ≠ false), ?_⟩
  intro inj
  have bad : true = false := @inj true false rfl
  cases bad

/-- Agreement on the finite observations through depth n, including n. -/
def Prefix (n : Nat) (s t : Thread) : Prop := ∀ j, j ≤ n → s.t j = t.t j

/-- A missing state can be certified from a bounded prefix. The bound may
depend on the thread; different candidates may demand different tests. -/
def FiniteRefutation {X : Type u} (read : X → Thread) : Prop :=
  ∀ t, (¬ ∃ x, read x = t) → ∃ n, ∀ x, ¬ Prefix n (read x) t

/-- On a prefix-dense image, a finite refutation principle gives double
negation of realization. Extracting a realizer costs an additional step. -/
theorem dense_refutation_iff_double_neg {X : Type u} (read : X → Thread)
    (dense : ∀ t n, ∃ x, Prefix n (read x) t) :
    FiniteRefutation read ↔ ∀ t, ¬¬ ∃ x, read x = t := by
  constructor
  · intro reject t missing
    obtain ⟨n, excludes⟩ := reject t missing
    obtain ⟨x, agree⟩ := dense t n
    exact excludes x agree
  · intro realized t missing
    exact (realized t missing).elim

/-- With decidable image membership the preceding result upgrades to
surjectivity without introducing classical choice. -/
theorem finiteRefutation_iff_onto {X : Type u} (read : X → Thread)
    (dense : ∀ t n, ∃ x, Prefix n (read x) t)
    (membership : ∀ t, Decidable (∃ x, read x = t)) :
    FiniteRefutation read ↔ Function.Surjective read := by
  constructor
  · intro reject t
    cases membership t with
    | isTrue h => exact h
    | isFalse h => exact ((dense_refutation_iff_double_neg read dense).mp reject t h).elim
  · intro onto t missing
    exact (missing (onto t)).elim

/-- This direction needs no conversion from double negation into existence. -/
theorem no_finite_refutation_at_inverse_three :
    (¬ ∃ m : Int, intThread m = thirdThread) ∧
    (∀ n, ∃ m : Int, Prefix n (intThread m) thirdThread) ∧
    ¬ FiniteRefutation intThread := by
  have missing : ¬ ∃ m : Int, intThread m = thirdThread := by
    rintro ⟨m, h⟩
    exact DyadicDualThreads.third_thread_not_integer m (congrArg Thread.t h)
  have approx := integer_control.1 thirdThread
  refine ⟨missing, approx, ?_⟩
  intro reject
  obtain ⟨n, excludes⟩ := reject thirdThread missing
  obtain ⟨m, agree⟩ := approx n
  exact excludes m agree

/-- A finite list either contains a state with the specified thread or can
be ruled out at one common depth. Comparing all coordinates is classical. -/
private theorem listed_survivor_or_cutoff {X : Type u} (read : X → Thread) (t : Thread)
    (candidates : List X) :
    (∃ x ∈ candidates, read x = t) ∨
      ∃ d, ∀ x ∈ candidates, ¬ Prefix d (read x) t := by
  classical
  induction candidates with
  | nil => exact Or.inr ⟨0, by simp⟩
  | cons x xs ih =>
    rcases ih with ⟨y, member, eq⟩ | ⟨d, excludes⟩
    · exact Or.inl ⟨y, List.mem_cons_of_mem x member, eq⟩
    · by_cases agrees : ∀ j, (read x).t j = t.t j
      · exact Or.inl ⟨x, List.mem_cons_self, WitnessedDifference.DyadicThreadTopologyPrices.Thread.ext agrees⟩
      · obtain ⟨j, different⟩ := Classical.not_forall.mp agrees
        refine Or.inr ⟨max j d, ?_⟩
        intro y member agreement
        rcases List.mem_cons.mp member with rfl | tail
        · exact different (agreement j (Nat.le_max_left j d))
        · exact excludes y tail (fun k hk => agreement k (Nat.le_trans hk (Nat.le_max_right j d)))

/-- For one thread t, a finite cover of its actual depth-N fibre suffices.
The list may contain duplicates and extra states. Only t's finite prefixes
need witnesses. The conclusion is an existence in Prop over the original X. -/
theorem realized_of_listed_prefix_fiber {X : Type u} (read : X → Thread) (t : Thread)
    (N : Nat) (candidates : List X)
    (covers : ∀ x, Prefix N (read x) t → x ∈ candidates)
    (possible : ∀ n, ∃ x, Prefix n (read x) t) :
    ∃ x ∈ candidates, read x = t := by
  rcases listed_survivor_or_cutoff read t candidates with survivor | ⟨d, excludes⟩
  · exact survivor
  · obtain ⟨x, agreement⟩ := possible (max N d)
    have listed := covers x (fun j hj => agreement j (Nat.le_trans hj (Nat.le_max_left N d)))
    exact (excludes x listed (fun j hj => agreement j (Nat.le_trans hj (Nat.le_max_right N d)))).elim

/-- No finite list can cover even a single prefix fibre on the integers.
For any proposed list take the requested residue plus a sufficiently large
multiple of its modulus. This works for every thread, including one third. -/
theorem integer_prefix_outside_list (t : Thread) (n : Nat) (candidates : List Int) :
    ∃ m : Int, Prefix n (intThread m) t ∧ m ∉ candidates := by
  have bound : ∃ b : Nat, ∀ z ∈ candidates, z.toNat < b := by
    induction candidates with
    | nil => exact ⟨0, by simp⟩
    | cons z zs ih =>
      obtain ⟨b, tail⟩ := ih
      refine ⟨max (z.toNat + 1) b, ?_⟩
      intro y member
      rcases List.mem_cons.mp member with rfl | inside
      · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left _ _)
      · exact Nat.lt_of_lt_of_le (tail y inside) (Nat.le_max_right _ _)
  obtain ⟨b, exceeds⟩ := bound
  let a := t.t n + b * 2^n
  have last : (intThread (a : Int)).t n = t.t n := by
    change ((a : Int) % (2 : Int)^n).toNat = t.t n
    have cast : ((a % 2^n : Nat) : Int) = (a : Int) % (2 : Int)^n := by
      simp only [Int.natCast_emod, Int.natCast_pow, Int.cast_ofNat_Int]
    rw [← cast, Int.toNat_natCast]
    exact (Nat.add_mul_mod_self_right _ _ _).trans (Nat.mod_eq_of_lt (t.lt n))
  refine ⟨(a : Int), ?_, ?_⟩
  · intro j hj
    rw [← DyadicDualThreads.prefix_agrees_with_natural (intThread (a : Int)) n j hj, last]
    exact DyadicDualThreads.prefix_agrees_with_natural t n j hj
  · intro member
    have small : a < b := by simpa using exceeds _ member
    have lower := Nat.le_mul_of_pos_right b (Nat.two_pow_pos n)
    dsimp [a] at small
    omega

/-- Two possible fine stages over a bit. Both projections have exactly two
lifts over each bit, but the doubling operation distinguishes the groups. -/
def squareAdd (a b : Bool × Bool) : Bool × Bool := (a.1 ^^ b.1, a.2 ^^ b.2)

theorem square_fibers (a : Bool) (x : Bool × Bool) :
    x.1 = a ↔ x = (a,false) ∨ x = (a,true) := by
  cases a <;> rcases x with ⟨b,c⟩ <;> cases b <;> cases c <;> decide

theorem cyclic_fibers : ∀ (a : Fin 2) (x : Fin 4),
    x.val % 2 = a.val ↔ x.val = a.val ∨ x.val = a.val + 2 := by decide

theorem no_square_to_cyclic_additive_surjection :
    ¬ ∃ f : (Bool × Bool) → Fin 4, Function.Surjective f ∧
      f (false,false) = 0 ∧ ∀ a b, f (squareAdd a b) = f a + f b := by
  rintro ⟨f, onto, zero, add⟩
  obtain ⟨x, hx⟩ := onto 1
  have twice := add x x
  have xx : squareAdd x x = (false,false) := by
    rcases x with ⟨a,b⟩; cases a <;> cases b <;> rfl
  rw [xx, zero, hx] at twice
  exact (by decide : (0 : Fin 4) ≠ 1 + 1) twice

/-- At stage n the representative a denotes the turn a / 2^n. This is
the integral comparison for circular distance from zero < 1 / 2^k. -/
private def InArc (k n a : Nat) : Prop := min a (2^n - a) * 2^k < 2^n

private theorem raw_arc_under_doubling (k n a : Nat) : InArc k (n+1) (2*a) ↔ InArc k n a := by
  have cap : 2^(n+1) = 2 * 2^n := by rw [Nat.pow_succ, Nat.mul_comm]
  simp only [InArc, cap, ← Nat.mul_sub, Nat.mul_min_mul_left, Nat.mul_assoc]
  constructor
  · intro h
    apply Nat.lt_of_not_ge
    intro le
    exact (Nat.not_lt_of_ge (Nat.mul_le_mul_left 2 le)) h
  · exact fun h => Nat.mul_lt_mul_of_pos_left h (by decide)

/-- The radius 2^-n isolates zero when restricted to stage n. -/
private theorem raw_arc_isolates_in_stage (n a : Nat) (inside : a < 2^n) :
    InArc n n a ↔ a = 0 := by
  constructor
  · intro h
    by_cases zero : a = 0
    · exact zero
    · have lower : 1 ≤ min a (2^n-a) :=
        Nat.le_min.mpr ⟨by omega, by omega⟩
      have bound := Nat.mul_le_mul_right (2^n) lower
      simp only [Nat.one_mul] at bound
      exact (Nat.not_lt_of_ge bound h).elim
  · rintro rfl
    simp [InArc, Nat.two_pow_pos]

/-- Every proposed isolating arc on the union contains a nonzero point
from a later finite stage. -/
private theorem raw_arc_fails_to_isolate_union (k : Nat) : 0 < (1 : Nat) ∧
    1 < 2^(k+1) ∧ InArc k (k+1) 1 := by
  have pos := Nat.two_pow_pos k
  have cap : 2^(k+1) = 2^k * 2 := Nat.pow_succ 2 k
  refine ⟨by decide, by omega, ?_⟩
  have bound := Nat.mul_le_mul_right (2^k) (Nat.min_le_left 1 (2^(k+1)-1))
  simp only [Nat.one_mul] at bound
  unfold InArc
  omega

/-- The public reading takes a canonical residue. -/
def stageArc (k n : Nat) (a : Fin (2^n)) : Prop := InArc k n a.val

def includeStage (n : Nat) (a : Fin (2^n)) : Fin (2^(n+1)) :=
  ⟨2 * a.val, by rw [Nat.pow_succ]; have := a.isLt; omega⟩

theorem arc_under_doubling (k n : Nat) (a : Fin (2^n)) :
    stageArc k (n+1) (includeStage n a) ↔ stageArc k n a :=
  raw_arc_under_doubling k n a.val

theorem arc_isolates_in_stage (n : Nat) (a : Fin (2^n)) :
    stageArc n n a ↔ a.val = 0 := raw_arc_isolates_in_stage n a.val a.isLt

theorem arc_fails_to_isolate_union (k : Nat) :
    ∃ a : Fin (2^(k+1)), a.val ≠ 0 ∧ stageArc k (k+1) a := by
  obtain ⟨_, bounded, inside⟩ := raw_arc_fails_to_isolate_union k
  exact ⟨⟨1, bounded⟩, (by decide : (1 : Nat) ≠ 0), inside⟩

#print axioms arc_under_doubling
#print axioms arc_isolates_in_stage
#print axioms arc_fails_to_isolate_union
#print axioms FreshSteps.readings_injective
#print axioms FreshSteps.keep_injective
#print axioms observable_extension_can_identify_old
#print axioms dense_refutation_iff_double_neg
#print axioms finiteRefutation_iff_onto
#print axioms no_finite_refutation_at_inverse_three
#print axioms realized_of_listed_prefix_fiber
#print axioms integer_prefix_outside_list
#print axioms square_fibers
#print axioms cyclic_fibers
#print axioms no_square_to_cyclic_additive_surjection

end FiniteToContinuum.SourceRealizationBoundary

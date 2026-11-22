import FiniteToContinuum.Owe10TowerSelection

/-! OWE-10. A source repair consumes a stream of original states and its
coordinate-Cauchy evidence. It receives no target thread. The retained
coordinates of one returned source state can then be compared with a target.
An explicit lift of natural readings supplies the approximating states. -/
namespace FiniteToContinuum.RetainedSourceRepair

open DyadicDualThreads (Thread intThread thirdThread)

/-- At each readout two sufficiently late source states agree. -/
def CoordCauchy {X : Type u} (read : X → Thread) (xs : Nat → X) : Prop :=
  ∀ j, ∃ N, ∀ a b, N ≤ a → N ≤ b → (read (xs a)).t j = (read (xs b)).t j

def TendsTo {X : Type u} (read : X → Thread) (xs : Nat → X) (t : Thread) : Prop :=
  ∀ j, ∃ N, ∀ m, N ≤ m → (read (xs m)).t j = t.t j

theorem cauchy_of_tends {X : Type u} {read : X → Thread} {xs : Nat → X} {t : Thread}
    (h : TendsTo read xs t) : CoordCauchy read xs := by
  intro j
  obtain ⟨N, stable⟩ := h j
  exact ⟨N, fun a b ha hb => (stable a ha).trans (stable b hb).symm⟩

/-- Each coordinate of the single repaired state recurs arbitrarily late.
The law mentions the source stream, its returned state, and a coordinate only. -/
structure Repair {X : Type u} (read : X → Thread) where
  repair : (xs : Nat → X) → CoordCauchy read xs → X
  retains : ∀ xs c j N, ∃ m, N ≤ m ∧ (read (repair xs c)).t j = (read (xs m)).t j

/-- For coordinate-Cauchy streams even cofinal retention recovers the entire
eventual coordinate, including every sufficiently late reading. -/
theorem eventual_retention {X : Type u} {read : X → Thread} (op : Repair read)
    (xs : Nat → X) (c : CoordCauchy read xs) (j : Nat) :
    ∃ N, ∀ m, N ≤ m → (read (op.repair xs c)).t j = (read (xs m)).t j := by
  obtain ⟨N, stable⟩ := c j
  obtain ⟨i, hi, retained⟩ := op.retains xs c j N
  exact ⟨N, fun m hm => retained.trans (stable i m hi hm)⟩

theorem repair_realizes_limit {X : Type u} {read : X → Thread} (op : Repair read)
    (xs : Nat → X) (t : Thread) (conv : TendsTo read xs t) :
    read (op.repair xs (cauchy_of_tends conv)) = t := by
  apply WitnessedDifference.DyadicThreadTopologyPrices.Thread.ext
  intro j
  obtain ⟨N, stable⟩ := conv j
  obtain ⟨m, hm, retained⟩ := op.retains xs (cauchy_of_tends conv) j N
  exact retained.trans (stable m hm)

/-- A source representative for every ordinary natural reading, supplied as
data. For thread t choose its level-m residue as the natural approximation. -/
theorem lifted_naturals_tend {X : Type u} {read : X → Thread} (lift : Nat → X)
    (reads : ∀ k, read (lift k) = intThread k) (t : Thread) :
    TendsTo read (fun m => lift (t.t m)) t := by
  intro j
  refine ⟨j, fun m hm => ?_⟩
  rw [reads]
  change (((t.t m : Int) % (2 : Int)^j).toNat) = t.t j
  have cast : ((t.t m % 2^j : Nat) : Int) = (t.t m : Int) % (2 : Int)^j := by
    simp only [Int.natCast_emod, Int.natCast_pow, Int.cast_ofNat_Int]
  rw [← cast, Int.toNat_natCast]
  exact DyadicDualThreads.prefix_agrees_with_natural t m j hm

/-- A right inverse valued in the original X. The repair sees only the lifted
sequence and Cauchy evidence; the caller uses the target to build that sequence. -/
def liftThread {X : Type u} {read : X → Thread} (op : Repair read) (lift : Nat → X)
    (reads : ∀ k, read (lift k) = intThread k) (t : Thread) : X :=
  op.repair (fun m => lift (t.t m)) (cauchy_of_tends (lifted_naturals_tend lift reads t))

theorem liftThread_spec {X : Type u} {read : X → Thread} (op : Repair read) (lift : Nat → X)
    (reads : ∀ k, read (lift k) = intThread k) (t : Thread) :
    read (liftThread op lift reads t) = t :=
  repair_realizes_limit op _ t (lifted_naturals_tend lift reads t)

theorem onto_of_retained_repair {X : Type u} {read : X → Thread} (op : Repair read)
    (lift : Nat → X) (reads : ∀ k, read (lift k) = intThread k) : Function.Surjective read :=
  fun t => ⟨liftThread op lift reads t, liftThread_spec op lift reads t⟩

/-- The particular inverse-three approximants meet the convergence requirement
but a single integer return with retained coordinates is impossible. -/
theorem inverse_three_excludes_integer_repair :
    TendsTo intThread (fun m => (thirdThread.t m : Int)) thirdThread ∧
      ¬ Nonempty (Repair intThread) := by
  have conv := lifted_naturals_tend (X := Int) (read := intThread) (fun k => (k : Int))
    (fun _ => rfl) thirdThread
  refine ⟨conv, ?_⟩
  rintro ⟨op⟩
  have impossible := repair_realizes_limit op _ thirdThread conv
  exact DyadicDualThreads.third_thread_not_integer _ (congrArg Thread.t impossible)

#print axioms cauchy_of_tends
#print axioms eventual_retention
#print axioms repair_realizes_limit
#print axioms lifted_naturals_tend
#print axioms liftThread_spec
#print axioms onto_of_retained_repair
#print axioms inverse_three_excludes_integer_repair

end FiniteToContinuum.RetainedSourceRepair

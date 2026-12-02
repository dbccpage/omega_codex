import computation.FiniteRelabelingCongruence
import computation.PresentationTransportBoundary
import WitnessedDifference.ReachCheckerAsReach

/-! OWE-350. An interpretation of the fixed DER-702 swap, a characterization of
finite swap equations by DER-14901 point tests, and a finite-wire obstruction
on one explicit set-valued presentation. -/
namespace OmegaCodex.Computation.R7NativeBoundary

open WitnessedDifference.FamilyClosureNaturality (DiffObs Bij PresIso)
open WitnessedDifference.PresentationIdentity (Pres)
open WitnessedDifference.WitnessedIdentityGroupoid (WPath)
open Rewriting (Reach inRules)
open WitnessedDifference.ReachCheckerAsReach (checkerRules encodeCheckerWord
  checker_accept_of_check_true reachChecker_iff_check)
open FiniteRelabelingWords (Word program pointRules decode)
open FiniteRelabelingCongruence (Rel)
abbrev Wire := ReachCertificate.Word

/-- The paired readout retains the names of both presented marks. -/
def namedMarks (s : Wire) : Pres where
  X := {a : Nat // a ∈ s}
  R := Nat × Nat
  obs := {
    delta := fun x y => (x.val, y.val)
    Zero := fun p => p.1 = p.2
    zero_refl := fun _ => rfl
    zero_symm := Eq.symm
    zero_trans := Eq.trans }

private theorem swap_step_names {s t : Wire}
    (h : Rewriting.Step (inRules ReachCertificate.swapRules) s t) (a : Nat) :
    a ∈ s ↔ a ∈ t := by
  obtain ⟨pre, post, l, r, hr, rfl, rfl⟩ := h
  have pair : (l,r) = ([1,2], [2,1]) := List.mem_singleton.mp hr
  cases pair
  simp [or_left_comm, or_assoc, or_comm]

theorem swap_reach_names {s t : Wire} (h : Reach (inRules ReachCertificate.swapRules) s t)
    (a : Nat) : a ∈ s ↔ a ∈ t := by
  induction h with
  | refl => exact Iff.rfl
  | tail _ step ih => exact ih.trans (swap_step_names step a)

/-- Check acceptance in the fixed 278-rule DER-14901 machine. The internal
rule list is still part of the encoded input. -/
def NativeAccept (rules : ReachCertificate.Rules) (s t : Wire)
    (c : List ReachCertificate.Move) : Prop :=
  Reach (inRules checkerRules) (encodeCheckerWord rules s t c) [.acceptMark]

/-- On this supplied denotation, the already-owned swap transports each
retained mark at its own name, in every left/right context. -/
def swapTransport {s t : Wire} {c : List ReachCertificate.Move}
    (accepted : NativeAccept ReachCertificate.swapRules s t c) :
    WPath (namedMarks s) (namedMarks t) :=
  let names := swap_reach_names (ReachCertificate.check_sound ((reachChecker_iff_check ..).mp accepted))
  { car := {
      fwd := fun x => ⟨x.val, (names x.val).mp x.property⟩
      bwd := fun x => ⟨x.val, (names x.val).mpr x.property⟩
      fwd_bwd := fun _ => rfl
      bwd_fwd := fun _ => rfl }
    res := Bij.rfl' _
    delta_transport := fun _ _ => rfl
    zero_transport := fun _ => Iff.rfl }

theorem swapTransport_unique {s t : Wire} {c : List ReachCertificate.Move}
    (accepted : NativeAccept ReachCertificate.swapRules s t c)
    (K : WPath (namedMarks s) (namedMarks t))
    (rawReadout : ∀ p, K.res.fwd p = p) : K = swapTransport accepted := by
  apply WitnessedDifference.PresentationIdentity.PresIso.ext
  · funext x
    apply Subtype.ext
    have names := K.delta_transport x x
    rw [rawReadout] at names
    exact (congrArg Prod.fst names).symm
  · funext p
    exact rawReadout p

theorem swapTransport_comp {s m t : Wire} {c d : List ReachCertificate.Move}
    (left : NativeAccept ReachCertificate.swapRules s m c)
    (right : NativeAccept ReachCertificate.swapRules m t d) :
    ∃ h : NativeAccept ReachCertificate.swapRules s t (c ++ d),
      swapTransport h = (swapTransport left).trans (swapTransport right) := by
  have combined := PresentationTransportBoundary.append_accepted
    ((reachChecker_iff_check ..).mp left) ((reachChecker_iff_check ..).mp right)
  let h := checker_accept_of_check_true combined
  exact ⟨h, (swapTransport_unique h _ (fun _ => rfl)).symm⟩

private def rename (a : Nat) : Nat := if a = 1 then 2 else if a = 2 then 1 else a

private theorem rename_twice (a : Nat) : rename (rename a) = a := by
  by_cases h : a = 1
  · subst a; rfl
  by_cases k : a = 2
  · subst a; rfl
  · simp [rename, h, k]

private def renamePair (p : Nat × Nat) : Nat × Nat := (rename p.1, rename p.2)

private theorem renamePair_twice (p : Nat × Nat) : renamePair (renamePair p) = p := by
  cases p
  simp [renamePair, rename_twice]

private def renameSwap : WPath (namedMarks [1,2]) (namedMarks [2,1]) where
  car := {
    fwd := fun x => ⟨rename x.val, by
      rcases List.mem_cons.mp x.property with h | h
      · rw [h]; decide
      · rw [List.mem_singleton.mp h]; decide⟩
    bwd := fun x => ⟨rename x.val, by
      rcases List.mem_cons.mp x.property with h | h
      · rw [h]; decide
      · rw [List.mem_singleton.mp h]; decide⟩
    fwd_bwd := fun x => Subtype.ext (rename_twice x.val)
    bwd_fwd := fun x => Subtype.ext (rename_twice x.val) }
  res := ⟨renamePair, renamePair, renamePair_twice, renamePair_twice⟩
  delta_transport := fun _ _ => rfl
  zero_transport := fun p => ⟨congrArg rename, fun e => by
    have h := congrArg rename e
    exact (rename_twice p.1).symm.trans (h.trans (rename_twice p.2))⟩

/-- One previously owned primitive has two structure-preserving transports
unless the interpretation fixes the names in the paired readout. -/
theorem fixed_swap_two_actions :
    ∃ (h : NativeAccept ReachCertificate.swapRules [1,2] [2,1] [(0,0)])
      (K : WPath (namedMarks [1,2]) (namedMarks [2,1])),
        K.res.fwd (1,2) = (2,1) ∧ K ≠ swapTransport h := by
  refine ⟨checker_accept_of_check_true rfl, renameSwap, rfl, ?_⟩
  intro agree
  have bad := congrArg (fun K : WPath (namedMarks [1,2]) (namedMarks [2,1]) =>
    (K.res.fwd (1,2)).1) agree
  change (2 : Nat) = 1 at bad
  contradiction

/-- The same machine tests the short loop against different inner tables. -/
theorem inner_table_control :
    NativeAccept PresentationTransportBoundary.loopRules [0] [0] [(0,0)] ∧
    ¬ NativeAccept ReachCertificate.swapRules [0] [0] [(0,0)] := by
  constructor
  · exact checker_accept_of_check_true rfl
  · intro accepted
    have h := (reachChecker_iff_check ..).mp accepted
    change false = true at h
    contradiction

/-- Native evidence has a certificate at the claimed point and output under
one fixed point schema. The test retains the input, not only its terminal. -/
def PointTest (w : Word n) (x y : Fin n) : Prop :=
  ∃ c, NativeAccept (pointRules n) (program w x) [0,y.val] c

theorem pointTest_iff (w : Word n) (x y : Fin n) :
    PointTest w x y ↔ (decode w).fwd x = y := by
  rw [← FiniteRelabelingWords.checked_point_iff]
  apply exists_congr
  intro c
  rw [ReachCertificate.checkWord_encodeInput]
  exact reachChecker_iff_check ..

/-- Covers every generator and both directions of the generated congruence. -/
theorem rel_iff_point_tests (u v : Word n) :
    Rel u v ↔ ∀ x y, PointTest u x y ↔ PointTest v x y := by
  rw [FiniteRelabelingCongruence.rel_iff_maps]
  constructor
  · intro agree x y
    rw [pointTest_iff, pointTest_iff, agree x]
  · intro tests x
    exact (pointTest_iff u x _).mp ((tests x _).mpr ((pointTest_iff v x _).mpr rfl))

def twice : Word 4 := .snoc (.snoc .empty 1 2) 1 2

/-- Cancellation lifts at every point; explicit certificates for x=1 have
different lengths, so they cannot be identified by equality of move lists. -/
theorem cancel_native :
    Rel twice .empty ∧
    NativeAccept (pointRules 4) (program twice 1) [0,1] [(25,2),(26,0)] ∧
    NativeAccept (pointRules 4) (program (.empty : Word 4) 1) [0,1] [] ∧
    ([(25,2),(26,0)] : List ReachCertificate.Move) ≠ [] := by
  exact ⟨.cancel .empty 1 2, checker_accept_of_check_true rfl,
    checker_accept_of_check_true rfl, by decide⟩

def backwards : Word 4 := .snoc (.snoc .empty 2 3) 1 2

private theorem point_irreducible (x : Fin n) :
    Rewriting.Irreducible (inRules (pointRules n)) [0,x.val] := by
  rintro t ⟨pre,post,l,r,mem,source,_⟩
  obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp mem
  obtain ⟨b,_,hb⟩ := List.mem_flatMap.mp ha
  obtain ⟨z,_,hz⟩ := List.mem_map.mp hb
  cases hz
  have len := congrArg List.length source
  simp at len
  omega

theorem empty_point_certificate {x y : Fin n} {c : List ReachCertificate.Move}
    (h : NativeAccept (pointRules n) (program .empty x) [0,y.val] c) : c = [] := by
  have ran := (ReachCertificate.check_true_iff ..).mp ((reachChecker_iff_check ..).mp h)
  cases c with
  | nil => rfl
  | cons m ms =>
    cases move : ReachCertificate.applyMove (pointRules n) (program .empty x) m with
    | none => simp [ReachCertificate.run, move] at ran
    | some t => exact (point_irreducible x t (ReachCertificate.applyMove_sound move)).elim

theorem cancellation_has_no_shared_certificate :
    ¬ ∃ c, NativeAccept (pointRules 4) (program twice 1) [0,1] c ∧
      NativeAccept (pointRules 4) (program (.empty : Word 4) 1) [0,1] c := by
  rintro ⟨c,h,k⟩
  have empty := empty_point_certificate (x := (1 : Fin 4)) (y := 1) k
  subst c
  have bad := (reachChecker_iff_check (pointRules 4) (program twice 1) [0,1] []).mp h
  change false = true at bad
  contradiction

/-- The two orders have the same native answer at 0. Point 1 separates them. -/
theorem one_point_misses_order :
    (∀ y, PointTest FiniteRelabelingWords.spareSwaps 0 y ↔ PointTest backwards 0 y) ∧
    PointTest FiniteRelabelingWords.spareSwaps 1 3 ∧
    ¬ PointTest backwards 1 3 ∧ ¬ Rel FiniteRelabelingWords.spareSwaps backwards := by
  refine ⟨fun y => ?_, (pointTest_iff ..).mpr rfl, ?_, ?_⟩
  · rw [pointTest_iff, pointTest_iff]
    exact Iff.rfl
  · rw [pointTest_iff]
    decide
  · intro rel
    have h := (FiniteRelabelingCongruence.rel_iff_maps ..).mp rel 1
    change (3 : Fin 4) = 2 at h
    contradiction

/-- A single observer with a distinct pair of carrier points at every finite
wire. The readout is constant and zero everywhere. -/
def pairedWires : Pres where
  X := Wire × Bool
  R := Unit
  obs := {
    delta := fun _ _ => ()
    Zero := fun _ => True
    zero_refl := fun _ => trivial
    zero_symm := fun _ => trivial
    zero_trans := fun _ _ => trivial }

private theorem le_sum_of_mem {k : Nat} {xs : List Nat} (mem : k ∈ xs) : k ≤ xs.sum := by
  induction xs with
  | nil => cases mem
  | cons a tail ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp mem with rfl | here
    · omega
    · have := ih here
      omega

/-- This carrier itself lacks every enumeration by Fin n. -/
theorem no_finite_carrier (n : Nat) : ¬ Nonempty (Bij (Fin n) pairedWires.X) := by
  rintro ⟨K⟩
  change Bij (Fin n) (Wire × Bool) at K
  let lengths := (List.finRange n).map fun i => (K.fwd i).1.length
  let fresh : Wire × Bool := (List.replicate (lengths.sum+1) 0,false)
  let i := K.bwd fresh
  have covered : (K.fwd i).1.length ∈ lengths :=
    List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
  have bound := le_sum_of_mem covered
  change (K.fwd (K.bwd fresh)).1.length ≤ lengths.sum at bound
  rw [K.fwd_bwd] at bound
  simp [fresh] at bound
  omega

/-- Flip exactly the pairs selected by the function. Each such action satisfies
both inverse equations and all fields of presentation preservation. -/
def pairAction (f : Wire → Bool) : WPath pairedWires pairedWires :=
  let flip := fun (p : Wire × Bool) => (p.1, p.2 ^^ f p.1)
  let invol : ∀ p, flip (flip p) = p := by
    rintro ⟨w,b⟩
    cases h : f w <;> cases b <;> simp [flip, h]
  { car := ⟨flip, flip, invol, invol⟩
    res := Bij.rfl' _
    delta_transport := fun _ _ => rfl
    zero_transport := fun _ => Iff.rfl }

/-- Against an arbitrary partial decoder, flip the Boolean it produces on
its own input wire. Even unrestricted decoding misses one full action. -/
theorem wire_decoder_misses (D : Wire → Option (WPath pairedWires pairedWires)) :
    ∃ K : WPath pairedWires pairedWires, ∀ w, D w ≠ some K := by
  let f (w : Wire) : Bool :=
    match D w with
    | none => false
    | some K => !((K.car.fwd (w,false)).2)
  refine ⟨pairAction f, ?_⟩
  intro w equal
  have bad : f w = !(f w) := by
    have evaluate : ((pairAction f).car.fwd (w,false)).2 = f w := by
      change (false ^^ f w) = f w
      cases f w <;> rfl
    exact (show f w = !((pairAction f).car.fwd (w,false)).2 by simp [f, equal]).trans
      (congrArg Bool.not evaluate)
  cases h : f w <;> simp [h] at bad

theorem no_wire_roundtrip :
    ¬ ∃ (E : WPath pairedWires pairedWires → Wire)
        (D : Wire → Option (WPath pairedWires pairedWires)),
        ∀ K, D (E K) = some K := by
  rintro ⟨E,D,roundtrip⟩
  obtain ⟨K,missed⟩ := wire_decoder_misses D
  exact missed (E K) (roundtrip K)

#print axioms swap_reach_names
#print axioms swapTransport
#print axioms swapTransport_unique
#print axioms swapTransport_comp
#print axioms fixed_swap_two_actions
#print axioms inner_table_control
#print axioms pointTest_iff
#print axioms rel_iff_point_tests
#print axioms cancel_native
#print axioms empty_point_certificate
#print axioms cancellation_has_no_shared_certificate
#print axioms one_point_misses_order
#print axioms no_finite_carrier
#print axioms wire_decoder_misses
#print axioms no_wire_roundtrip

end OmegaCodex.Computation.R7NativeBoundary

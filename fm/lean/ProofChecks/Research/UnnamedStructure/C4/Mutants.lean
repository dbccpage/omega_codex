import Aleph.«1.1.0.0.199.QuantumFork»
import Aleph.«1.2.0.0.54.LocalDifference»

namespace Aleph.Unpointed.QuantumFork.C4Mutants

open Aleph.Unpointed.LocalDifference
open scoped WitnessedDifference.DropOneImports
open WitnessedDifference.DropOneImports (M2 halfStep1 scaledSwapG scaledSwapZ rational_swap_no_square_root M2.mul)
open WitnessedDifference.ShadowPhaseBlindDescent (fnSum mu2 dconj)
open WitnessedDifference.ContextParityCertificates (MargAB MargBC MargCA specker_needs_nonneg)

def M01 : Prop := ∃ r : boolModel.H → boolModel.H, ∀ x, r (r x) = boolModel.ends.swap x
example (h : M01) : False := no_internal_half_exchange boolModel h

def M02 : Prop := ∀ b, fourCycle (fourCycle (diagonalBit b)) = diagonalBit b
example (h : M02) : False := Bool.noConfusion (congrArg Prod.fst (h false))

def M03 : Prop := ∃ a b c d : Unit, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d
example (h : M03) : False := by
  obtain ⟨⟨⟩, ⟨⟩, _, _, ab, _⟩ := h
  exact ab rfl

def M04 : Prop := ((0 : Int) - 0) * (0 - 0) = -1
example : ¬ M04 := by unfold M04; decide

def M05 : Prop := ((1 : Int) - 0) * (1 - 0) = -1
example : ¬ M05 := by unfold M05; decide

def M06 : Prop := ∃ a b : Int, a * a + b * b = 0 ∧ a * b + b * a = 1
example (h : M06) : False := by
  obtain ⟨a, b, hz, ho⟩ := h
  apply rational_swap_no_square_root (⟨a, b, b, a⟩ : M2 Int) 1 (by decide)
  change (⟨a * a + b * b, a * b + b * a, b * a + a * b, b * b + a * a⟩ : M2 Int) =
    ⟨0, 1, 1, 0⟩
  rw [Int.add_comm (b * a) (a * b), Int.add_comm (b * b) (a * a), hz, ho]

def M07 : Prop :=
  ∃ a b c d : Int, a * a + b * c = 0 ∧ a * b + b * d = 1 ∧ c * a + d * c = 1 ∧ c * b + d * d = 0
example (h : M07) : False := by
  obtain ⟨a, b, c, d, h0, h1, h2, h3⟩ := h
  apply rational_swap_no_square_root (⟨a, b, c, d⟩ : M2 Int) 1 (by decide)
  change (⟨a * a + b * c, a * b + b * d, c * a + d * c, c * b + d * d⟩ : M2 Int) =
    ⟨0, 1, 1, 0⟩
  rw [h0, h1, h2, h3]

def M08 : Prop := halfStep1 * halfStep1 = scaledSwapG 1
example : ¬ M08 := by unfold M08; decide

def swapMass (p : MassPair) : MassPair :=
  ⟨p.b, p.a, p.nonnegB, p.nonnegA, (Int.add_comm _ _).trans p.total⟩
def concentrated : MassPair := ⟨2, 0, by decide, by decide, rfl⟩

def M09 : Prop := swapMass ∘ dephase ∘ embed = id
example (h : M09) : False := by
  have contra := congrFun h concentrated
  exact (by decide : (0 : Int) ≠ 2) (congrArg MassPair.a contra)

def M10 : Prop :=
  fnSum mu2.elems 2 (fun g => (dconj g (density phasePlus) 0 1).im) =
    4 * (density phasePlus 0 1).im
example : ¬ M10 := by unfold M10; decide

def M11 : Prop := phasePlus = phaseMinus
example (h : M11) : False := phase_lost.2 h

def M12 : Prop := ∃ recover : MassPair → HermitianMass, ∀ q, recover (dephase q) = q
example (h : M12) : False := no_full_recovery_from_retraction dephase (fun _ => rfl) h

def M13 : Prop := IsClassical specker
example (h : M13) : False := specker_no_section ((classical_iff_glues specker).mp h)

def M14 : Prop := ∃ (f : boolModel.H → Unit) (g : Unit → boolModel.H), ∀ x, g (f x) = x
example (h : M14) : False := by
  obtain ⟨f, g, inv⟩ := h
  exact Bool.noConfusion ((inv false).symm.trans (inv true))

def M15 : Prop :=
  ∃ a b : Unit, (fun _ => false) a = (fun _ => true) b
example (h : M15) : False := by
  obtain ⟨_, _, e⟩ := h
  exact Bool.noConfusion e

-- Two contexts with two independent overlap constraints.
def doubleCover : Cover := ⟨Bool, Bool, fun _ => false, fun _ => true⟩
def conflicting : Presheaf doubleCover :=
  ⟨fun _ => boolModel, fun _ => boolModel,
    fun _ => identityMap boolModel,
    fun | false => identityMap boolModel | true => ⟨Bool.not, fun _ => rfl⟩⟩
def M16 : Prop := Nonempty (Section conflicting)
example (h : M16) : False := by
  obtain ⟨⟨s, ok⟩⟩ := h
  have h0 : s false = s true := ok false
  have h1 : s false = Bool.not (s true) := ok true
  exact boolModel.ends.free (s true) (h1.symm.trans h0)

def allIdentity : Presheaf triangle :=
  ⟨fun _ => boolModel, fun _ => boolModel,
    fun _ => identityMap boolModel, fun _ => identityMap boolModel⟩
def M17 : Prop := ¬ Nonempty (Section allIdentity)
example (h : M17) : False := h ⟨⟨fun _ => false, fun _ => rfl⟩⟩

def M18 : Prop := ¬ ∃ a b c d e f g h : Int,
  MargAB a b c d e f g h ∧ MargBC a b c d e f g h ∧ MargCA a b c d e f g h
example (h : M18) : False := h specker_needs_nonneg

-- The left table has zero mass while the right table has one unit in
-- every cell. Removing overlap compatibility would permit these inputs.
def M19 : Prop := ∃ W : Bool → Bool → Bool → Int,
  (∀ a b c, 0 ≤ W a b c) ∧
  (∀ a b, W a b false + W a b true = 0) ∧
  (∀ b c, W false b c + W true b c = 1)
example (h : M19) : False := by
  obtain ⟨W, nonneg, rows, cols⟩ := h
  have h0 := rows false false
  have h1 := rows true false
  have h2 := cols false false
  have h3 := nonneg false false true
  have h4 := nonneg true false true
  omega

end Aleph.Unpointed.QuantumFork.C4Mutants

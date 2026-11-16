import BookedPhase.SupportAware

/-!
# Booked-phase Round 6: affine booking beats coordinate booking (e3 witness)

Core Lean only. e3 on four variables: coordinate k = 2, affine k ≤ 1 via e3 = σ1σ2 over F2.
(Referee note: e3 on 4 variables is GL(4,2)-equivalent to one CCZ; minimality not claimed.)
-/

namespace BookedPhase.Round6
open BookedPhase.Kernel BookedPhase.AQEval BookedPhase.Clifford BookedPhase.AffineBook

def e3 : Pres := ⟨4, [], [(2, [0, 1, 2]), (2, [0, 1, 3]), (2, [0, 2, 3]), (2, [1, 2, 3])]⟩

def e3perm (p : List Nat) : Pres :=
  ⟨4, [], e3.phase.map (fun t => (t.1, t.2.map (fun i => p.getD i 0)))⟩

theorem e3_coordinate_k2 :
    bookedAQ 1 e3 = false ∧ bookedAQ 2 e3 = true ∧
    bookedAQ 1 (e3perm [1, 0, 2, 3]) = false ∧ bookedAQ 1 (e3perm [2, 1, 0, 3]) = false ∧
    bookedAQ 1 (e3perm [3, 1, 2, 0]) = false := by decide

def ell : Form := ⟨false, [true, true, true, true]⟩

def e3CQ : CQ := ⟨⟨0, [], [], []⟩, [ell],
  [(0, unitF 0, unitF 1), (0, unitF 0, unitF 2), (0, unitF 0, unitF 3),
   (0, unitF 1, unitF 2), (0, unitF 1, unitF 3), (0, unitF 2, unitF 3)]⟩

theorem e3_affine_k1 :
    e3CQ.book.length = 1 ∧ cqAmp 4 e3CQ = amp e3 ∧ bookedEvalCQ 4 e3CQ = amp e3 ∧
    amp e3 = (8, 0) := by decide

theorem e3_pointwise : ∀ y, y ∈ allVecs 4 →
    (pval e3CQ.aq y + cubicVal e3CQ.book e3CQ.cubic y) % 4 = peval e3.phase y % 4 := by decide

end BookedPhase.Round6

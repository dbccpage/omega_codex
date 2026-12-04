/-! Source slices and target mappings are recorded in the companion proof table. -/
namespace Reasoning.ClosedTriangleEvidence

def iabs (n : Int) : Int :=
  if n < 0 then -n else n

theorem iabs_neg (n : Int) : iabs (-n) = iabs n := by
  unfold iabs
  split
  · next h =>
    split
    · next h2 => omega
    · next h2 => omega
  · next h =>
    split
    · next h2 => omega
    · next h2 => omega

theorem iabs_add (a b : Int) : iabs (a + b) ≤ iabs a + iabs b := by
  unfold iabs
  split
  · next h =>
    split
    · next ha =>
      split
      · next hb => omega
      · next hb => omega
    · next ha =>
      split
      · next hb => omega
      · next hb => omega
  · next h =>
    split
    · next ha =>
      split
      · next hb => omega
      · next hb => omega
    · next ha =>
      split
      · next hb => omega
      · next hb => omega

theorem iabs_three (a b c : Int) : iabs (a + b + c) ≤ iabs a + iabs b + iabs c := by
  have h1 : iabs (a + b) ≤ iabs a + iabs b := iabs_add a b
  have h2 : iabs (a + b + c) ≤ iabs (a + b) + iabs c := iabs_add (a + b) c
  omega

def face (x01 x12 x02 : Int) : Int :=
  x01 + x12 - x02

def l1 (x01 x12 x02 : Int) : Int :=
  iabs x01 + iabs x12 + iabs x02

theorem l1_ge_face (a b c : Int) : iabs (face a b c) ≤ l1 a b c := by
  have hineq : iabs (a + b + (-c)) ≤ iabs a + iabs b + iabs (-c) :=
    iabs_three a b (-c)
  rw [iabs_neg c] at hineq
  have hface : face a b c = a + b + (-c) := by
    unfold face
    omega
  unfold l1
  rw [hface]
  exact hineq

theorem distance_at_least (h01 h12 h02 f0 f1 f2 : Int) :
    iabs (face h01 h12 h02) ≤
      l1 (h01 - (f1 - f0)) (h12 - (f2 - f1)) (h02 - (f2 - f0)) := by
  have hface : face (h01 - (f1 - f0)) (h12 - (f2 - f1)) (h02 - (f2 - f0))
      = face h01 h12 h02 := by
    unfold face
    omega
  have hineq :=
    l1_ge_face (h01 - (f1 - f0)) (h12 - (f2 - f1)) (h02 - (f2 - f0))
  rw [hface] at hineq
  exact hineq

theorem meet_neg (h01 h12 h02 : Int) (_hs : face h01 h12 h02 < 0) :
    l1 0 0 (-(face h01 h12 h02)) = iabs (face h01 h12 h02) := by
  unfold l1
  rw [iabs_neg]
  have z : iabs 0 = 0 := by
    unfold iabs
    decide
  rw [z]
  omega

theorem meet_nonneg (h01 h12 h02 : Int) (hs : ¬ face h01 h12 h02 < 0) :
    l1 (face h01 h12 h02) 0 0 = iabs (face h01 h12 h02) := by
  unfold l1
  have z : iabs 0 = 0 := by
    unfold iabs
    decide
  have hn : iabs (face h01 h12 h02) = face h01 h12 h02 := by
    unfold iabs
    split
    · next h => exact absurd h hs
    · next h => rfl
  rw [z, hn]
  omega

def absInt (a : Int) : Int :=
  if a ≥ 0 then a else -a

def triangleD0 (x0 x1 x2 : Int) : Int × Int × Int :=
  (x1 - x0, x2 - x1, x2 - x0)

def triangleL1Residual (h0 h1 h2 x0 x1 x2 : Int) : Int :=
  absInt (h0 - (x1 - x0)) + absInt (h1 - (x2 - x1)) + absInt (h2 - (x2 - x0))

def filledTriangleD1 (e : Int × Int × Int) : Int :=
  e.1 + e.2.1 - e.2.2

theorem filled_triangle_closure_vs_budget_exactness :
    (∀ x0 x1 x2 : Int, filledTriangleD1 (triangleD0 x0 x1 x2) = 0) ∧
    filledTriangleD1 (1, 1, 1) = 1 ∧
    triangleD0 0 1 2 = (1, 1, 2) ∧
    triangleL1Residual 1 1 2 0 1 2 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x0 x1 x2
    dsimp [filledTriangleD1, triangleD0]
    omega
  · decide
  · decide
  · decide

end Reasoning.ClosedTriangleEvidence

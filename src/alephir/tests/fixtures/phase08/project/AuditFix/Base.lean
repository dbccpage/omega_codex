/-! Phase 08 adversarial audit fixture, base module. AuthorityEffect: None. -/

-- (d) genuine duplicate theorems: the same statement, different proofs.
theorem add_zero_eq (n : Nat) : n + 0 = n := rfl
theorem add_zero_eq' (n : Nat) : n + 0 = n := Nat.add_zero n

-- (b) a duplicate pair where one member is @[simp] and used by simp in Use.lean,
-- and a duplicate pair where the @[simp] member has no user in the corpus.
def double (n : Nat) : Nat := n + n
@[simp] theorem double_eq (n : Nat) : double n = 2 * n := by unfold double; omega
theorem double_eq' (n : Nat) : double n = 2 * n := by unfold double; omega
def triple (n : Nat) : Nat := n + n + n
@[simp] theorem triple_eq (n : Nat) : triple n = 3 * n := by unfold triple; omega
theorem triple_eq' (n : Nat) : triple n = 3 * n := by unfold triple; omega

-- a duplicate pair whose second member becomes @[simp] only in Use.lean.
theorem quad_eq (n : Nat) : n + n + n + n = 4 * n := by omega
theorem quad_eq' (n : Nat) : n + n + n + n = 4 * n := by omega

-- an instance and a coercion with duplicate statements
structure Wrap where
  val : Nat
instance instInhabitedWrap : Inhabited Wrap := ⟨⟨0⟩⟩
def defaultWrap : Inhabited Wrap := ⟨⟨0⟩⟩
@[coe] def Wrap.toNat (w : Wrap) : Nat := w.val
def Wrap.toNat' (w : Wrap) : Nat := w.val

-- (c) universe-specialized false duplicate: Sort u versus Type.
theorem idEq.{u} (α : Sort u) (a : α) : id a = a := rfl
theorem idEqType (α : Type) (a : α) : id a = a := rfl

-- universe-swapped true duplicate (equal at L2a, permuted parameters).
theorem pairEq.{u, v} (α : Sort u) (β : Sort v) (a : α) (_b : β) : a = a := rfl
theorem pairEq'.{v, u} (α : Sort u) (β : Sort v) (a : α) (_b : β) : a = a := rfl

-- equal statements, different definitions: never duplicates.
def f1 (n : Nat) : Nat := n + 1
def f2 (n : Nat) : Nat := n + 2

-- (a) hidden transitive native_decide, start of a chain continued in Use.lean.
theorem nd0 : 123 * 7 = 861 := by native_decide

-- a sorry duplicate of a clean theorem: replay must not promote it.
theorem s0 : 2 + 2 = 4 := sorry
theorem s0clean : 2 + 2 = 4 := rfl

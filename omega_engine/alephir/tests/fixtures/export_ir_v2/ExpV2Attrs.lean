/-! Export-IR v2 fixture: attributes, kinds, mutual groups, private declarations. -/
namespace ExpV2Attrs
def double (n : Nat) : Nat := n + n
@[simp] theorem double_zero : double 0 = 0 := rfl
@[simp 1234] theorem double_one : double 1 = 2 := rfl
@[simp] def unfoldMe (n : Nat) : Nat := n

structure Box where
  val : Nat

class Pointed (α : Type) where
  pt : α

instance instPointedNat : Pointed Nat := ⟨0⟩
@[instance 50] def instPointedBool : Pointed Bool := ⟨true⟩

def Box.toNat (b : Box) : Nat := b.val
@[coe] def boxOf (n : Nat) : Box := ⟨n⟩

@[ext] structure Pair where
  a : Nat
  b : Nat

@[reducible] def redDef : Nat := 1
@[irreducible] def irredDef : Nat := 2
abbrev abbrevDef : Nat := 3

/-- polymorphic declaration (two universe parameters) -/
def polyConst.{u, v} {α : Sort u} {β : Sort v} (a : α) (_b : β) : α := a

inductive Tree where
  | leaf : Tree
  | node : Tree → Tree → Tree

mutual
inductive Even : Nat → Prop
  | zero : Even 0
  | succ : Odd n → Even (n + 1)
inductive Odd : Nat → Prop
  | succ : Even n → Odd (n + 1)
end

mutual
def isEven : Nat → Bool
  | 0 => true
  | n + 1 => isOdd n
def isOdd : Nat → Bool
  | 0 => false
  | n + 1 => isEven n
end

def countLeaves : Tree → Nat
  | .leaf => 1
  | .node l r => countLeaves l + countLeaves r

def quotOfNat (n : Nat) : Quot (fun a b : Nat => a = b) := Quot.mk _ n

opaque opaqueConst : Nat

private theorem secret : 2 + 2 = 4 := rfl
theorem usesSecret : 2 + 2 = 4 := secret
end ExpV2Attrs

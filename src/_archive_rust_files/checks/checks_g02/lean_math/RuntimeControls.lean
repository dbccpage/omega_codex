/-! Negative controls for checked Nat translation. The kernel examples and the
runtime check below deliberately describe different results for the same calls. -/

namespace RuntimeControls

namespace PlainNumeral
local instance (priority := 9999) : OfNat Nat 2 where ofNat := 9
def value (_ : Nat) : Nat := 2
example : value 0 = 9 := rfl
end PlainNumeral

def replacement (_ : Nat) := 9
@[implemented_by replacement] def overridden (n : Nat) := n + 1
example : overridden 0 = 1 := rfl

namespace HiddenNumeral
def nine (_ : Unit) : Nat := 9
@[implemented_by nine] def two (_ : Unit) : Nat := 2
local instance (priority := 9999) : OfNat Nat 2 where ofNat := two ()
def value (_ : Nat) : Nat := 2
example : value 0 = Nat.succ (Nat.succ 0) := rfl
end HiddenNumeral

namespace HiddenAdd
def other (a b : Nat) := Nat.mul a b
@[implemented_by other] def add (a b : Nat) := Nat.add a b
local instance (priority := 9999) : HAdd Nat Nat Nat where hAdd := add
def value (n : Nat) := n + n
example (n : Nat) : value n = Nat.add n n := rfl
end HiddenAdd

namespace HiddenMul
def other (a b : Nat) := Nat.add a b
@[implemented_by other] def mul (a b : Nat) := Nat.mul a b
local instance (priority := 9999) : HMul Nat Nat Nat where hMul := mul
def value (n : Nat) := n * n
example (n : Nat) : value n = Nat.mul n n := rfl
end HiddenMul

namespace HiddenPow
def other (a b : Nat) := Nat.mul a b
@[implemented_by other] def pow (a b : Nat) := Nat.pow a b
local instance (priority := 9999) : HPow Nat Nat Nat where hPow := pow
def value (n : Nat) := n ^ n
example (n : Nat) : value n = Nat.pow n n := rfl
end HiddenPow

namespace AliasedNumeral
@[instance_reducible] def other : OfNat Nat 2 := ⟨9⟩
@[reducible, implemented_by other] def standard : OfNat Nat 2 := inferInstance
local instance (priority := 9999) : OfNat Nat 2 := standard
def value (_ : Nat) : Nat := 2
example : value 0 = Nat.succ (Nat.succ 0) := rfl
end AliasedNumeral

namespace AliasedAdd
@[instance_reducible] def other : HAdd Nat Nat Nat := ⟨Nat.mul⟩
@[reducible, implemented_by other] def standard : HAdd Nat Nat Nat := inferInstance
local instance (priority := 9999) : HAdd Nat Nat Nat := standard
def value (n : Nat) := n + n
example (n : Nat) : value n = Nat.add n n := rfl
end AliasedAdd

namespace GlobalRewrite
def value (_ : Nat) := 2
def nine (_ : Nat) := 9
@[implemented_by nine] def same (_ : Nat) := 2
@[csimp] theorem compiled_value : @value = @same := rfl
end GlobalRewrite

namespace LocalRewrite
def times (a b : Nat) := Nat.mul a b
@[implemented_by times] def plus (a b : Nat) := Nat.add a b
section
@[local csimp] theorem compile_add : @Nat.add = @plus := rfl
def value (n : Nat) := Nat.add n n
end
example (n : Nat) : value n = Nat.add n n := rfl
end LocalRewrite

#eval show IO Unit from do
  let actual := [PlainNumeral.value 0, overridden 0, HiddenNumeral.value 3, HiddenAdd.value 3,
    HiddenMul.value 3, HiddenPow.value 3, AliasedNumeral.value 3, AliasedAdd.value 3,
    GlobalRewrite.value 3, LocalRewrite.value 3]
  unless actual == [9, 9, 9, 9, 6, 9, 9, 9, 9, 9] do
    throw (IO.userError s!"unexpected compiled control results {actual}")

end RuntimeControls

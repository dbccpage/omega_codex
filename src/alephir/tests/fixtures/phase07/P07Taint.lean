theorem h1 : 1 = 1 := sorry
theorem h2 : 1 = 1 := h1
def h3 : 1 = 1 := h2
theorem h4 : 1 = 1 := h3
theorem top : 1 = 1 := h4
theorem n1 : 10 + 10 = 20 := by native_decide
theorem n2 : 10 + 10 = 20 := n1
theorem n3 : 10 + 10 = 20 := n2
theorem n4 : 10 + 10 = 20 := n3
theorem ntop : 10 + 10 = 20 := n4
axiom myAx : False
theorem usesAx : 2 = 3 := myAx.elim
theorem clean : 2 = 2 := rfl
theorem cl (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩
universe u v
def a.{x,y} (α : Sort x) (β : Sort y) : Sort (max 1 x y) := PProd α β
def b.{y,x} (α : Sort x) (β : Sort y) : Sort (max 1 x y) := PProd α β
def c.{x,y} (α : Sort x) (β : Sort y) : Sort (max 1 y x) := PProd α β
def d.{x,y} (α : Sort x) (β : Sort y) : Sort (max 1 x) := PProd α (PLift β) |> fun _ => PUnit
def fstOf (p : Nat × Nat) : Nat := p.1
def sndOf (p : Nat × Nat) : Nat := p.2
theorem fstT (p : Nat × Nat) : p.1 = p.1 := rfl
theorem sndT (p : Nat × Nat) : p.2 = p.2 := rfl

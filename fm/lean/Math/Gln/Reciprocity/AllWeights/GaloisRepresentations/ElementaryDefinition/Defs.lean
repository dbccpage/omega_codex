import Gln.AutomorphicForms.GeneralLinear.BridgeTransfers.Statement

noncomputable section
namespace ReciprocityAllWeights.RankinSelbergTransfers
open GeneralLinearForms.RamanujanBridge GeneralLinearForms.AdelicTransferComparison

section
variable {T : Type} [Ops T]
def monic (x : T) : List T → T := List.rec 1 fun c _ y => c + x * y
def Integral (A : T → Prop) (x : T) : Prop := ∃ l : List T, (∀ c, List.Mem c l → A c) ∧ monic x l = 0
def Whole (x : T) : Prop := ∃ m, x = int m
def skip {n : Nat} (j : Fin (n + 1)) (i : Fin n) : Fin (n + 1) := if i.val < j.val then i.castSucc else i.succ
def det : ∀ n : Nat, Mat n T → T := Nat.rec (fun _ => 1) fun n d g =>
  sum (List.ofFn fun j : Fin (n + 1) => pow (-1) j.val * g ⟨0, Nat.succ_pos n⟩ j * d fun a b => g a.succ (skip j b))
structure IsAdic (ℓ : Nat) (A : T → Prop) : Prop where
  two : 2 ≤ ℓ
  prime : ∀ a b, Nat.mul a b = ℓ → a = 1 ∨ b = 1
  whole : ∀ x, Whole x → A x
  add : ∀ x y, A x → A y → A (x + y)
  mul : ∀ x y, A x → A y → A (x * y)
  nonunit : ∀ y, A y → nat ℓ * y ≠ 1
  dense : ∀ x m, A x → ∃ a y, A y ∧ x = int a + pow (nat ℓ) m * y
  separated : ∀ x, (∀ m, ∃ y, A y ∧ x = pow (nat ℓ) m * y) → x = 0
  complete : ∀ a : Nat → Int, (∀ m, ∃ b, (int (a (m + 1)) : T) = int (a m) + pow (nat ℓ) m * int b) →
    ∃ x, ∀ m, ∃ y, A y ∧ x = int (a m) + pow (nat ℓ) m * y
  algebraic : ∀ x, Integral (fun c => ∃ m, A (pow (nat ℓ) m * c)) x
end

variable {E Ω C : Type} [Ops E] [Ops Ω] [Ops C] (κ : E → Ω) {n d : Nat}
structure IsClosure : Prop extends IsRing Ω, IsHom κ where
  ne : (1 : Ω) ≠ 0
  inv : ∀ x : Ω, x ≠ 0 → ∃ y, x * y = 1
  closed : ∀ (c : Ω) l, ∃ x, monic x (c :: l) = 0
  algebraic : ∀ x, Integral (fun c => ∃ a, c = κ a) x
def Aut (g : Ω → Ω) : Prop := IsHom g ∧ ∀ a, g (κ a) = κ a
structure Over (p : E → Prop) (P : Ω → Prop) : Prop where
  integral : ∀ x, P x → Integral Whole x
  zero : P 0
  add : ∀ x y, P x → P y → P (x + y)
  mul : ∀ x y, Integral Whole x → P y → P (x * y)
  ne : ¬ P 1
  max : ∀ x, Integral Whole x → ¬ P x → ∃ y, Integral Whole y ∧ P (y * x + -1)
  lies : ∀ a, Integral Whole (κ a) → (p a ↔ P (κ a))
variable (ρ : (Ω → Ω) → Mat n C)
structure IsRep (ℓ : Nat) (A : C → Prop) : Prop where
  one : ρ (fun x => x) = diagonalMatrix fun _ => 1
  mul : ∀ g h, Aut κ g → Aut κ h → ρ (fun x => g (h x)) = mul (ρ g) (ρ h)
  cont : ∀ m, ∃ l : List Ω, ∀ g, Aut κ g → (∀ x, List.Mem x l → g x = x) → ∀ a b, ∃ y, Integral A y ∧ ρ g a b = diagonalMatrix (fun _ => 1) a b + pow (nat ℓ) m * y
variable [TopologicalSpace C]
def Weil (t γ : C) : Prop := ∃ l : List C, (∀ c, List.Mem c l → Whole c) ∧ monic γ l = 0 ∧
  ∀ δ, monic δ l = 0 → ∃ u, δ = t * u ∧ ¬ Small u ∧ ∀ v, u * v = 1 → ¬ Small v
structure AtPlace (β : Fin d → C) (p : E → Prop) (q : Nat) (t : C) (γ : Fin n → C) : Prop where
  unramified : ∀ P g, Over κ p P → Aut κ g → (∀ x, Integral Whole x → P (g x + -x)) → ρ g = diagonalMatrix fun _ => 1
  frobenius : ∀ P g h, Over κ p P → Aut κ g → Aut κ h → (∀ x, g (h x) = x) → (∀ x, Integral Whole x → P (g x + -pow x q)) →
    ∀ X, det n (fun a b => diagonalMatrix (fun _ => X) a b + -ρ h a b) = prod fun i => X + -γ i
  rational : ∃ l : List C, (∀ c, List.Mem c l → Box β 0 c) ∧ ∀ X, monic X l = prod fun i => X + -γ i
  weil : ∀ i, Weil t (γ i)

def HasRep {T : Type} [Ops T] [TopologicalSpace T] {ι : E → T} (ε : T) (f : Form C ι) (ℓ : Nat) (A : C → Prop) : Prop :=
  ∃ (w d : Nat) (β : Fin d → C) (ρ : (Ω → Ω) → Mat f.n C) (l : Nat) (s : Fin l → T), (∀ i, Integral Whole (β i)) ∧ IsRep κ ρ ℓ A ∧
    ∀ e q, IsPlace e ε q → (∀ i, e ≠ s i) → ∃ α r, f.Sat e q α ∧ r * r = nat q ∧ Nonneg r ∧
      AtPlace κ ρ β (fun a => Small (e * ι a)) q (pow r w) fun i => pow r w * α i

end ReciprocityAllWeights.RankinSelbergTransfers

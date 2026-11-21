import Std

namespace Reasoning.GradeOne.FiniteAlgebra

/-- The state and test element live in an associative algebra with a cyclic additive trace.
Completeness of the projections is expressed by summing their right actions. -/
-- OWE-4707
theorem pinched_trace {A W : Type} (mul add : A → A → A) (zero : A)
    (tr : A → W) (plus : W → W → W) (a ρ : A) (ps : List A)
    (assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z))
    (cyclic : ∀ x y, tr (mul x y) = tr (mul y x))
    (linear : ∀ x y, tr (add x y) = plus (tr x) (tr y))
    (distrib : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z))
    (central : ∀ p ∈ ps, mul p a = mul a p)
    (idem : ∀ p ∈ ps, mul p p = p)
    (complete : ps.foldr (fun p z => add (mul ρ p) z) zero = ρ) :
    tr (mul a (ps.foldr (fun p z => add (mul (mul p ρ) p) z) zero)) = tr (mul a ρ) := by
  have one (p : A) (hp : p ∈ ps) :
      tr (mul a (mul (mul p ρ) p)) = tr (mul a (mul ρ p)) := by
    calc
      _ = tr (mul (mul a (mul p ρ)) p) := congrArg tr (assoc a (mul p ρ) p).symm
      _ = tr (mul p (mul a (mul p ρ))) := cyclic _ _
      _ = tr (mul (mul p a) (mul p ρ)) := by rw [assoc]
      _ = tr (mul a (mul (mul p p) ρ)) := by rw [central p hp,assoc,assoc]
      _ = tr (mul a (mul p ρ)) := by rw [idem p hp]
      _ = tr (mul (mul a p) ρ) := by rw [assoc]
      _ = tr (mul p (mul a ρ)) := by rw [← central p hp, assoc]
      _ = tr (mul (mul a ρ) p) := cyclic _ _
      _ = _ := by rw [assoc]
  have sum (l : List A) (hl : ∀ p ∈ l, p ∈ ps) :
      tr (mul a (l.foldr (fun p z => add (mul (mul p ρ) p) z) zero)) =
      tr (mul a (l.foldr (fun p z => add (mul ρ p) z) zero)) := by
    induction l with
    | nil => rfl
    | cons p t ih =>
      simp only [List.foldr_cons,distrib,linear]
      rw [one p (hl p List.mem_cons_self),ih (fun q h => hl q (List.mem_cons_of_mem _ h))]
  exact (sum ps (fun _ h => h)).trans (congrArg (fun z => tr (mul a z)) complete)

/-- The coefficient of degree two in the product of two Taylor polynomials. -/
def convolution2 {A : Type} (add mul : A → A → A)
    (a a1 a2 b b1 b2 : A) : A := add (add (mul a2 b) (mul a1 b1)) (mul a b2)

-- OWE-4838
theorem second_order_product {A : Type} (add mul : A → A → A)
    [Std.Associative add] [Std.Commutative add]
    (rd : ∀ x y z, mul (add x y) z = add (mul x z) (mul y z))
    (ld : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z))
    (a a1 a2 b b1 b2 : A) :
    let c := convolution2 add mul a a1 a2 b b1 b2
    add c c = add (add (mul (add a2 a2) b) (add (mul a1 b1) (mul a1 b1)))
      (mul a (add b2 b2)) := by
  simp only [convolution2, rd, ld]
  ac_rfl

/-- A sign bit is true for a negative eigenvalue. YY is the negative of XX times ZZ. -/
def yy (xx zz : Bool) := !(xx ^^ zz)
def energy (xx zz : Bool) := xx.toNat + zz.toNat + (yy xx zz).toNat

def xxAct (i : Fin 4) : Fin 4 := ⟨3-i.val, by omega⟩
def zzNegative (i : Fin 4) := i.val == 1 || i.val == 2
def yyNegative (i : Fin 4) := i.val == 0 || i.val == 3

-- OWE-4795
theorem pauli_ground :
    (∀ i : Fin 4, yyNegative i = !zzNegative i ∧ (xxAct i).val = 2*(!i.val.testBit 1).toNat + (!i.val.testBit 0).toNat ∧
      yyNegative i = !(i.val.testBit 1 ^^ i.val.testBit 0)) ∧
    ([energy false false,energy false true,energy true false,energy true true] : List Nat) =
      [1,1,1,3] := by decide

end Reasoning.GradeOne.FiniteAlgebra

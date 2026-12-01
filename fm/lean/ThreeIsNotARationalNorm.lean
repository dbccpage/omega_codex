namespace SpineGram
set_option maxRecDepth 8192 in
private theorem residue_table : ∀ a b c : Fin 9,
    (a.val*a.val + b.val*b.val)%9 = (3*(c.val*c.val))%9 →
    a.val%3=0 ∧ b.val%3=0 ∧ c.val%3=0 := by decide
theorem triple_divisible (a b c : Nat) (h : a*a+b*b = 3*(c*c)) :
    a%3=0 ∧ b%3=0 ∧ c%3=0 := by
  have l : ((a%9)*(a%9) + (b%9)*(b%9))%9 = (a*a+b*b)%9 := by
    rw [Nat.add_mod ((a%9)*(a%9)) ((b%9)*(b%9)), ←Nat.mul_mod a a, ←Nat.mul_mod b b, ←Nat.add_mod]
  have r : (3*((c%9)*(c%9)))%9 = (3*(c*c))%9 := by
    rw [Nat.mul_mod 3 ((c%9)*(c%9)), ←Nat.mul_mod c c, ←Nat.mul_mod]
  have e := residue_table ⟨a%9, by omega⟩ ⟨b%9, by omega⟩ ⟨c%9, by omega⟩ (l.trans ((congrArg (fun n => n%9) h).trans r.symm))
  change (a%9)%3=0 ∧ (b%9)%3=0 ∧ (c%9)%3=0 at e
  omega
theorem no_positive_denominator (c : Nat) : ∀ a b : Nat, 0 < c → a*a+b*b ≠ 3*(c*c) := by
  induction c using Nat.strongRecOn with
  | ind c ih =>
    intro a b hc eqn
    obtain ⟨ha,hb,hd⟩ := triple_divisible a b c eqn
    have divcase (x : Nat) (e : x%3=0) : x=3*(x/3) := by omega
    have small : c/3<c := by omega
    have pos : 0<c/3 := by omega
    apply ih (c/3) small (a/3) (b/3) pos
    have mul3 (x y z : Nat) (h : (3*x)*(3*x)+(3*y)*(3*y)=3*((3*z)*(3*z))) :
        x*x+y*y=3*(z*z) := by grind
    apply mul3
    rwa [←divcase a ha, ←divcase b hb, ←divcase c hd]
#print axioms no_positive_denominator
#print axioms triple_divisible
end SpineGram
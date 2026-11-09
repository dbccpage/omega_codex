import WitnessedDifference.DaggerObserverPairing

/-!
# Finite rational Hermitianization from a supplied complex structure

The previous finite spine constructs signed additive carriers, an algebraic
tensor, a declared dagger and observer-induced positive forms. Those data do
not choose complex scalars. This file starts only after a rational carrier and
a checked endomorphism `J` with `J² = -I` have been supplied.

It constructs a self-contained constructive rational field `Rat` (`Q`) with
zero `Classical.choice`, the Gaussian-rational scalar action, and the Hermitian form

`h(x,y) = g(x,y) + i g(Jx,y)`

from a symmetric rational bilinear form for which `J` is skew-adjoint. It
proves conjugate symmetry, sesquilinearity, positivity on the diagonal, and
equality of the real and Hermitian radicals. A concrete rational plane proves
the hypotheses are inhabited. Reversing the orientation of `J` retains the
same positive real form but changes the Hermitian form, so positivity does not
select the complex orientation. Lean core only, zero Classical.choice.
-/

namespace WitnessedDifference.FiniteHermitianization

set_option linter.checkUnivs false
set_option linter.unusedSimpArgs false

macro "int_ring" : tactic =>
  `(tactic| (simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
    Int.mul_neg, Int.neg_mul, Int.neg_neg, Int.sub_eq_add_neg,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm,
    Int.one_mul, Int.mul_one, Int.zero_mul, Int.mul_zero,
    Int.add_zero, Int.zero_add]; try omega))

universe u

/-! ## Constructive rational field `Rat` (`0 Classical.choice`) -/

theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  if hx : 0 ≤ x then
    exact Int.mul_nonneg hx hx
  else
    have hn : 0 ≤ -x := by omega
    have hp := Int.mul_nonneg hn hn
    have heq : (-x) * (-x) = x * x := by int_ring
    rw [← heq]
    exact hp

theorem int_sq_pos {x : Int} (hx : x ≠ 0) : 0 < x * x := by
  if hp : 0 < x then
    have h1 : 1 * 1 ≤ x * x := Int.mul_le_mul hp hp (by decide) (by omega)
    omega
  else
    have hn : 1 ≤ -x := by omega
    have h1 : 1 * 1 ≤ (-x) * (-x) := Int.mul_le_mul hn hn (by decide) (by omega)
    have heq : (-x) * (-x) = x * x := by int_ring
    omega

theorem int_sq_eq_zero {x : Int} (h : x * x = 0) : x = 0 := by
  if hx : x = 0 then exact hx
  else
    have hp := int_sq_pos hx
    omega

theorem int_eq_of_pos_mul_eq {c x y : Int} (hc : 0 < c) (h : c * x = c * y) : x = y := by
  if hxy : x = y then exact hxy
  else if hgt : y < x then
    have hp : 1 * 1 ≤ c * (x - y) := Int.mul_le_mul hc (by omega) (by decide) (by omega)
    have hd : c * (x - y) = c * x - c * y := by int_ring
    omega
  else
    have hp : 1 * 1 ≤ c * (y - x) := Int.mul_le_mul hc (by omega) (by decide) (by omega)
    have hd : c * (y - x) = c * y - c * x := by int_ring
    omega

theorem int_le_of_pos_mul_le {c x y : Int} (hc : 0 < c) (h : c * x ≤ c * y) : x ≤ y := by
  if hxy : x ≤ y then exact hxy
  else
    have hgt : 1 ≤ x - y := by omega
    have hp : 1 * 1 ≤ c * (x - y) := Int.mul_le_mul hc hgt (by decide) (by omega)
    have hd : c * (x - y) = c * x - c * y := by int_ring
    omega

theorem int_mul_eq_zero {a b : Int} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  if ha : a = 0 then exact Or.inl ha
  else if hb : b = 0 then exact Or.inr hb
  else
    have ha2 := int_sq_pos ha
    have hb2 := int_sq_pos hb
    have hp : 1 * 1 ≤ (a * a) * (b * b) := Int.mul_le_mul ha2 hb2 (by decide) (by omega)
    have hsq : (a * a) * (b * b) = (a * b) * (a * b) := by int_ring
    rw [h] at hsq
    omega

structure RawRat where
  num : Int
  den : Int
  den_pos : 0 < den

namespace RawRat

def equiv (a b : RawRat) : Prop := a.num * b.den = b.num * a.den

instance (a b : RawRat) : Decidable (equiv a b) :=
  inferInstanceAs (Decidable (a.num * b.den = b.num * a.den))

theorem equiv_refl (a : RawRat) : equiv a a := rfl
theorem equiv_symm {a b : RawRat} (h : equiv a b) : equiv b a := h.symm

theorem equiv_trans {a b c : RawRat} (hab : equiv a b) (hbc : equiv b c) : equiv a c := by
  dsimp [equiv] at *
  apply int_eq_of_pos_mul_eq b.den_pos
  calc b.den * (a.num * c.den)
    _ = (a.num * b.den) * c.den := by int_ring
    _ = (b.num * a.den) * c.den := by rw [hab]
    _ = (b.num * c.den) * a.den := by int_ring
    _ = (c.num * b.den) * a.den := by rw [hbc]
    _ = b.den * (c.num * a.den) := by int_ring

instance setoid : Setoid RawRat where
  r := equiv
  iseqv := ⟨equiv_refl, equiv_symm, equiv_trans⟩

def ofInt (n : Int) : RawRat := ⟨n, 1, by decide⟩
def add (a b : RawRat) : RawRat :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩
def neg (a : RawRat) : RawRat := ⟨-a.num, a.den, a.den_pos⟩
def sub (a b : RawRat) : RawRat :=
  ⟨a.num * b.den - b.num * a.den, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩
def mul (a b : RawRat) : RawRat :=
  ⟨a.num * b.num, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩
def inv (a : RawRat) : RawRat :=
  if h : a.num = 0 then ⟨0, 1, by decide⟩
  else ⟨a.num * a.den, a.num * a.num, int_sq_pos h⟩
def le (a b : RawRat) : Prop := a.num * b.den ≤ b.num * a.den
def lt (a b : RawRat) : Prop := a.num * b.den < b.num * a.den

instance (a b : RawRat) : Decidable (le a b) :=
  inferInstanceAs (Decidable (a.num * b.den ≤ b.num * a.den))
instance (a b : RawRat) : Decidable (lt a b) :=
  inferInstanceAs (Decidable (a.num * b.den < b.num * a.den))

theorem add_resp {a1 a2 b1 b2 : RawRat} (ha : equiv a1 a2) (hb : equiv b1 b2) :
    equiv (add a1 b1) (add a2 b2) := by
  dsimp [equiv, add] at *
  calc (a1.num * b1.den + b1.num * a1.den) * (a2.den * b2.den)
    _ = (a1.num * a2.den) * (b1.den * b2.den) + (b1.num * b2.den) * (a1.den * a2.den) := by int_ring
    _ = (a2.num * a1.den) * (b1.den * b2.den) + (b2.num * b1.den) * (a1.den * a2.den) := by rw [ha, hb]
    _ = (a2.num * b2.den + b2.num * a2.den) * (a1.den * b1.den) := by int_ring

theorem neg_resp {a1 a2 : RawRat} (ha : equiv a1 a2) : equiv (neg a1) (neg a2) := by
  dsimp [equiv, neg] at *; int_ring

theorem sub_resp {a1 a2 b1 b2 : RawRat} (ha : equiv a1 a2) (hb : equiv b1 b2) :
    equiv (sub a1 b1) (sub a2 b2) := by
  dsimp [equiv, sub] at *
  calc (a1.num * b1.den - b1.num * a1.den) * (a2.den * b2.den)
    _ = (a1.num * a2.den) * (b1.den * b2.den) - (b1.num * b2.den) * (a1.den * a2.den) := by int_ring
    _ = (a2.num * a1.den) * (b1.den * b2.den) - (b2.num * b1.den) * (a1.den * a2.den) := by rw [ha, hb]
    _ = (a2.num * b2.den - b2.num * a2.den) * (a1.den * b1.den) := by int_ring

theorem mul_resp {a1 a2 b1 b2 : RawRat} (ha : equiv a1 a2) (hb : equiv b1 b2) :
    equiv (mul a1 b1) (mul a2 b2) := by
  dsimp [equiv, mul] at *
  calc (a1.num * b1.num) * (a2.den * b2.den)
    _ = (a1.num * a2.den) * (b1.num * b2.den) := by int_ring
    _ = (a2.num * a1.den) * (b2.num * b1.den) := by rw [ha, hb]
    _ = (a2.num * b2.num) * (a1.den * b1.den) := by int_ring

theorem inv_resp {a b : RawRat} (h : equiv a b) : equiv (inv a) (inv b) := by
  dsimp [equiv] at h
  dsimp [inv]
  by_cases ha : a.num = 0
  · have hb : b.num = 0 := by
      have h1 : 0 * b.den = b.num * a.den := by rw [← ha, h]
      have h2 : a.den * b.num = a.den * 0 := by int_ring
      exact int_eq_of_pos_mul_eq a.den_pos h2
    rw [dif_pos ha, dif_pos hb]
    rfl
  · have hb : b.num ≠ 0 := by
      intro hb0
      have h1 : a.num * b.den = 0 * a.den := by rw [← hb0, ← h]
      have h2 : b.den * a.num = b.den * 0 := by int_ring
      exact ha (int_eq_of_pos_mul_eq b.den_pos h2)
    rw [dif_neg ha, dif_neg hb]
    dsimp [equiv]
    calc (a.num * a.den) * (b.num * b.num)
      _ = a.num * b.num * (b.num * a.den) := by int_ring
      _ = a.num * b.num * (a.num * b.den) := by rw [← h]
      _ = (b.num * b.den) * (a.num * a.num) := by int_ring

theorem le_iff {a1 a2 b1 b2 : RawRat} (ha : equiv a1 a2) (hb : equiv b1 b2) :
    le a1 b1 ↔ le a2 b2 := by
  dsimp [equiv, le] at *
  constructor
  · intro h
    apply int_le_of_pos_mul_le (Int.mul_pos a1.den_pos b1.den_pos)
    have hpos : 0 ≤ a2.den * b2.den := Int.le_of_lt (Int.mul_pos a2.den_pos b2.den_pos)
    have hm := Int.mul_le_mul_of_nonneg_right h hpos
    have hL : (a1.den * b1.den) * (a2.num * b2.den) = (a1.num * b1.den) * (a2.den * b2.den) := by
      calc (a1.den * b1.den) * (a2.num * b2.den)
        _ = (a2.num * a1.den) * (b1.den * b2.den) := by int_ring
        _ = (a1.num * a2.den) * (b1.den * b2.den) := by rw [← ha]
        _ = (a1.num * b1.den) * (a2.den * b2.den) := by int_ring
    have hR : (a1.den * b1.den) * (b2.num * a2.den) = (b1.num * a1.den) * (a2.den * b2.den) := by
      calc (a1.den * b1.den) * (b2.num * a2.den)
        _ = (b2.num * b1.den) * (a1.den * a2.den) := by int_ring
        _ = (b1.num * b2.den) * (a1.den * a2.den) := by rw [← hb]
        _ = (b1.num * a1.den) * (a2.den * b2.den) := by int_ring
    omega
  · intro h
    apply int_le_of_pos_mul_le (Int.mul_pos a2.den_pos b2.den_pos)
    have hpos : 0 ≤ a1.den * b1.den := Int.le_of_lt (Int.mul_pos a1.den_pos b1.den_pos)
    have hm := Int.mul_le_mul_of_nonneg_right h hpos
    have hL : (a2.den * b2.den) * (a1.num * b1.den) = (a2.num * b2.den) * (a1.den * b1.den) := by
      calc (a2.den * b2.den) * (a1.num * b1.den)
        _ = (a1.num * a2.den) * (b1.den * b2.den) := by int_ring
        _ = (a2.num * a1.den) * (b1.den * b2.den) := by rw [ha]
        _ = (a2.num * b2.den) * (a1.den * b1.den) := by int_ring
    have hR : (a2.den * b2.den) * (b1.num * a1.den) = (b2.num * a2.den) * (a1.den * b1.den) := by
      calc (a2.den * b2.den) * (b1.num * a1.den)
        _ = (b1.num * b2.den) * (a1.den * a2.den) := by int_ring
        _ = (b2.num * b1.den) * (a1.den * a2.den) := by rw [hb]
        _ = (b2.num * a2.den) * (a1.den * b1.den) := by int_ring
    omega

theorem lt_iff {a1 a2 b1 b2 : RawRat} (ha : equiv a1 a2) (hb : equiv b1 b2) :
    lt a1 b1 ↔ lt a2 b2 := by
  have hle1 := (le_iff hb ha).mp
  have hle2 := (le_iff hb ha).mpr
  dsimp [lt, le] at hle1 hle2 ⊢
  constructor
  · intro h
    if h2 : b2.num * a2.den ≤ a2.num * b2.den then
      have h1 := hle2 h2
      omega
    else
      omega
  · intro h
    if h1 : b1.num * a1.den ≤ a1.num * b1.den then
      have h2 := hle1 h1
      omega
    else
      omega

end RawRat

abbrev Q := Quotient RawRat.setoid
notation (priority := high) "Rat" => Q

namespace Q

abbrev mk (a : RawRat) : Q := Quotient.mk RawRat.setoid a
def ofInt (n : Int) : Q := mk (RawRat.ofInt n)
instance (n : Nat) : OfNat Q n := ⟨ofInt (Int.ofNat n)⟩
instance : Coe Int Q := ⟨ofInt⟩

def add : Q → Q → Q :=
  Quotient.lift₂ (fun a b => mk (RawRat.add a b)) (fun _ _ _ _ ha hb => Quotient.sound (RawRat.add_resp ha hb))
def neg : Q → Q :=
  Quotient.lift (fun a => mk (RawRat.neg a)) (fun _ _ ha => Quotient.sound (RawRat.neg_resp ha))
def sub : Q → Q → Q :=
  Quotient.lift₂ (fun a b => mk (RawRat.sub a b)) (fun _ _ _ _ ha hb => Quotient.sound (RawRat.sub_resp ha hb))
def mul : Q → Q → Q :=
  Quotient.lift₂ (fun a b => mk (RawRat.mul a b)) (fun _ _ _ _ ha hb => Quotient.sound (RawRat.mul_resp ha hb))
def inv : Q → Q :=
  Quotient.lift (fun a => mk (RawRat.inv a)) (fun _ _ ha => Quotient.sound (RawRat.inv_resp ha))
def div (a b : Q) : Q := mul a (inv b)
def le : Q → Q → Prop :=
  Quotient.lift₂ RawRat.le (fun _ _ _ _ ha hb => propext (RawRat.le_iff ha hb))
def lt : Q → Q → Prop :=
  Quotient.lift₂ RawRat.lt (fun _ _ _ _ ha hb => propext (RawRat.lt_iff ha hb))

instance : Add Q := ⟨add⟩
instance : Neg Q := ⟨neg⟩
instance : Sub Q := ⟨sub⟩
instance : Mul Q := ⟨mul⟩
instance : Inv Q := ⟨inv⟩
instance : Div Q := ⟨div⟩
instance : LE Q := ⟨le⟩
instance : LT Q := ⟨lt⟩

instance : DecidableEq Q :=
  fun q1 q2 => Quotient.recOnSubsingleton₂ q1 q2 fun a b =>
    if h : RawRat.equiv a b then isTrue (Quotient.sound h)
    else isFalse (fun heq => h (Quotient.exact heq))

instance (q1 q2 : Q) : Decidable (q1 ≤ q2) :=
  Quotient.recOnSubsingleton₂ q1 q2 fun a b =>
    inferInstanceAs (Decidable (RawRat.le a b))

instance (q1 q2 : Q) : Decidable (q1 < q2) :=
  Quotient.recOnSubsingleton₂ q1 q2 fun a b =>
    inferInstanceAs (Decidable (RawRat.lt a b))

theorem mk_add (a b : RawRat) : mk a + mk b = mk (RawRat.add a b) := rfl
theorem mk_sub (a b : RawRat) : mk a - mk b = mk (RawRat.sub a b) := rfl
theorem mk_mul (a b : RawRat) : mk a * mk b = mk (RawRat.mul a b) := rfl
theorem mk_neg (a : RawRat) : -mk a = mk (RawRat.neg a) := rfl
theorem mk_inv (a : RawRat) : (mk a)⁻¹ = mk (RawRat.inv a) := rfl
theorem mk_div (a b : RawRat) : mk a / mk b = mk (RawRat.mul a (RawRat.inv b)) := rfl
theorem mk_ofNat (n : Nat) : (OfNat.ofNat n : Q) = mk (RawRat.ofInt (Int.ofNat n)) := rfl
theorem mk_le (a b : RawRat) : (mk a ≤ mk b) ↔ RawRat.le a b := Iff.rfl
theorem mk_lt (a b : RawRat) : (mk a < mk b) ↔ RawRat.lt a b := Iff.rfl

macro "raw_law" : tactic =>
  `(tactic| (
    simp only [Q.mk_add, Q.mk_sub, Q.mk_mul, Q.mk_neg, Q.mk_ofNat, Q.ofInt]
    apply Quotient.sound
    change RawRat.equiv _ _
    dsimp [RawRat.equiv, RawRat.add, RawRat.sub, RawRat.mul, RawRat.neg, RawRat.ofInt]
    int_ring))

theorem add_comm (a b : Q) : a + b = b + a := by induction a using Quotient.ind; induction b using Quotient.ind; raw_law
theorem add_assoc (a b c : Q) : a + b + c = a + (b + c) := by induction a using Quotient.ind; induction b using Quotient.ind; induction c using Quotient.ind; raw_law
theorem add_left_comm (a b c : Q) : a + (b + c) = b + (a + c) := by rw [← add_assoc, add_comm a b, add_assoc]
theorem add_zero (a : Q) : a + 0 = a := by induction a using Quotient.ind; raw_law
theorem zero_add (a : Q) : 0 + a = a := by induction a using Quotient.ind; raw_law
theorem add_neg_cancel (a : Q) : a + -a = 0 := by induction a using Quotient.ind; raw_law
theorem neg_add_cancel (a : Q) : -a + a = 0 := by induction a using Quotient.ind; raw_law
theorem add_neg_cancel_left (a b : Q) : a + (-a + b) = b := by rw [← add_assoc, add_neg_cancel, zero_add]
theorem neg_add_cancel_left (a b : Q) : -a + (a + b) = b := by rw [← add_assoc, neg_add_cancel, zero_add]
theorem cancel_1 (a b : Q) : a + (b + -a) = b := by rw [add_left_comm, add_neg_cancel, add_zero]
theorem cancel_1b (a b c : Q) : a + (b + (-a + c)) = b + c := by rw [add_left_comm, add_neg_cancel_left]
theorem cancel_2 (a b c : Q) : a + (b + (c + -a)) = b + c := by rw [add_left_comm, cancel_1]
theorem cancel_2b (a b c d : Q) : a + (b + (c + (-a + d))) = b + (c + d) := by rw [add_left_comm, cancel_1b]
theorem cancel_3 (a b c d : Q) : a + (b + (c + (d + -a))) = b + (c + d) := by rw [add_left_comm, cancel_2]
theorem cancel_3b (a b c d e : Q) : a + (b + (c + (d + (-a + e)))) = b + (c + (d + e)) := by rw [add_left_comm, cancel_2b]
theorem cancel_4 (a b c d e : Q) : a + (b + (c + (d + (e + -a)))) = b + (c + (d + e)) := by rw [add_left_comm, cancel_3]
theorem cancel_4b (a b c d e f : Q) : a + (b + (c + (d + (e + (-a + f))))) = b + (c + (d + (e + f))) := by rw [add_left_comm, cancel_3b]
theorem cancel_5 (a b c d e f : Q) : a + (b + (c + (d + (e + (f + -a))))) = b + (c + (d + (e + f))) := by rw [add_left_comm, cancel_4]
theorem cancel_5b (a b c d e f g : Q) : a + (b + (c + (d + (e + (f + (-a + g)))))) = b + (c + (d + (e + (f + g)))) := by rw [add_left_comm, cancel_4b]
theorem cancel_6 (a b c d e f g : Q) : a + (b + (c + (d + (e + (f + (g + -a)))))) = b + (c + (d + (e + (f + g)))) := by rw [add_left_comm, cancel_5]
theorem cancel_6b (a b c d e f g h : Q) : a + (b + (c + (d + (e + (f + (g + (-a + h))))))) = b + (c + (d + (e + (f + (g + h))))) := by rw [add_left_comm, cancel_5b]
theorem sub_eq_add_neg (a b : Q) : a - b = a + -b := by induction a using Quotient.ind; induction b using Quotient.ind; raw_law
theorem neg_neg (a : Q) : - -a = a := by induction a using Quotient.ind; raw_law
theorem neg_zero : -(0 : Q) = 0 := rfl
theorem neg_add (a b : Q) : -(a + b) = -a + -b := by induction a using Quotient.ind; induction b using Quotient.ind; raw_law
theorem mul_comm (a b : Q) : a * b = b * a := by induction a using Quotient.ind; induction b using Quotient.ind; raw_law
theorem mul_assoc (a b c : Q) : a * b * c = a * (b * c) := by induction a using Quotient.ind; induction b using Quotient.ind; induction c using Quotient.ind; raw_law
theorem mul_left_comm (a b c : Q) : a * (b * c) = b * (a * c) := by rw [← mul_assoc, mul_comm a b, mul_assoc]
theorem one_mul (a : Q) : 1 * a = a := by induction a using Quotient.ind; raw_law
theorem mul_one (a : Q) : a * 1 = a := by induction a using Quotient.ind; raw_law
theorem zero_mul (a : Q) : 0 * a = 0 := by induction a using Quotient.ind; raw_law
theorem mul_zero (a : Q) : a * 0 = 0 := by induction a using Quotient.ind; raw_law
theorem mul_add (a b c : Q) : a * (b + c) = a * b + a * c := by induction a using Quotient.ind; induction b using Quotient.ind; induction c using Quotient.ind; raw_law
theorem add_mul (a b c : Q) : (a + b) * c = a * c + b * c := by induction a using Quotient.ind; induction b using Quotient.ind; induction c using Quotient.ind; raw_law
theorem mul_sub (a b c : Q) : a * (b - c) = a * b - a * c := by induction a using Quotient.ind; induction b using Quotient.ind; induction c using Quotient.ind; raw_law
theorem sub_mul (a b c : Q) : (a - b) * c = a * c - b * c := by induction a using Quotient.ind; induction b using Quotient.ind; induction c using Quotient.ind; raw_law
theorem mul_neg (a b : Q) : a * -b = -(a * b) := by induction a using Quotient.ind; induction b using Quotient.ind; raw_law
theorem neg_mul (a b : Q) : -a * b = -(a * b) := by induction a using Quotient.ind; induction b using Quotient.ind; raw_law
theorem two_mul (a : Q) : 2 * a = a + a := by
  have h2 : (2 : Q) = 1 + 1 := rfl
  rw [h2, add_mul, one_mul]
theorem mul_two (a : Q) : a * 2 = a + a := by rw [mul_comm, two_mul]

theorem mk_eq_zero_iff (a : RawRat) : mk a = 0 ↔ a.num = 0 := by
  constructor
  · intro h
    have heq := Quotient.exact h
    change a.num * 1 = 0 * a.den at heq
    have hd := a.den_pos
    omega
  · intro h
    apply Quotient.sound
    change a.num * 1 = 0 * a.den
    rw [h]
    int_ring

theorem eq_of_sub_eq_zero {a b : Q} (h : a - b = 0) : a = b := by
  have h1 : a - b + b = 0 + b := congrArg (· + b) h
  rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero, zero_add] at h1
  exact h1

theorem sub_self (a : Q) : a - a = 0 := by
  rw [sub_eq_add_neg, add_neg_cancel]

theorem div_def (a b : Q) : a / b = a * b⁻¹ := rfl

theorem mul_inv_cancel (a : Q) (ha : a ≠ 0) : a * a⁻¹ = 1 := by
  induction a using Quotient.ind with
  | _ a =>
    have hnum : a.num ≠ 0 := fun h0 => ha ((mk_eq_zero_iff a).mpr h0)
    apply Quotient.sound
    change (RawRat.mul a (RawRat.inv a)).num * 1 = 1 * (RawRat.mul a (RawRat.inv a)).den
    dsimp [RawRat.mul, RawRat.inv]
    rw [dif_neg hnum]
    dsimp
    int_ring

theorem inv_mul_cancel (a : Q) (ha : a ≠ 0) : a⁻¹ * a = 1 := by
  rw [mul_comm, mul_inv_cancel a ha]

theorem div_mul_cancel {a b : Q} (hb : b ≠ 0) : a / b * b = a := by
  rw [div_def, mul_assoc, inv_mul_cancel b hb, mul_one]

theorem mul_div_cancel {a b : Q} (hb : b ≠ 0) : b * (a / b) = a := by
  rw [mul_comm, div_mul_cancel hb]

theorem div_self {a : Q} (ha : a ≠ 0) : a / a = 1 :=
  mul_inv_cancel a ha

theorem inv_zero : (0 : Q)⁻¹ = 0 := rfl

theorem inv_mul_rev (a b : Q) : (a * b)⁻¹ = b⁻¹ * a⁻¹ := by
  induction a using Quotient.ind with
  | _ a =>
    induction b using Quotient.ind with
    | _ b =>
      apply Quotient.sound
      change RawRat.equiv (RawRat.inv (RawRat.mul a b)) (RawRat.mul (RawRat.inv b) (RawRat.inv a))
      dsimp [RawRat.inv, RawRat.mul]
      by_cases ha : a.num = 0
      · have hab : a.num * b.num = 0 := by rw [ha, Int.zero_mul]
        rw [dif_pos hab, dif_pos ha]
        dsimp [RawRat.equiv]
        int_ring
      · by_cases hb : b.num = 0
        · have hab : a.num * b.num = 0 := by rw [hb, Int.mul_zero]
          rw [dif_pos hab, dif_pos hb]
          dsimp [RawRat.equiv]
          int_ring
        · have hab : a.num * b.num ≠ 0 := fun h =>
            (int_mul_eq_zero h).elim ha hb
          rw [dif_neg hab, dif_neg hb, dif_neg ha]
          dsimp [RawRat.equiv]
          int_ring

theorem mul_eq_zero {a b : Q} : a * b = 0 ↔ a = 0 ∨ b = 0 := by
  induction a using Quotient.ind with
  | _ a =>
    induction b using Quotient.ind with
    | _ b =>
      change (mk (RawRat.mul a b) = 0) ↔ (mk a = 0 ∨ mk b = 0)
      rw [mk_eq_zero_iff, mk_eq_zero_iff, mk_eq_zero_iff]
      dsimp [RawRat.mul]
      constructor
      · exact int_mul_eq_zero
      · rintro (h | h)
        · rw [h, Int.zero_mul]
        · rw [h, Int.mul_zero]

theorem mul_ne_zero {a b : Q} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h
  rcases mul_eq_zero.mp h with rfl | rfl
  · exact ha rfl
  · exact hb rfl

theorem add_nonneg {a b : Q} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  induction a using Quotient.ind with
  | _ a =>
    induction b using Quotient.ind with
    | _ b =>
      change 0 * a.den ≤ a.num * 1 at ha
      change 0 * b.den ≤ b.num * 1 at hb
      change 0 * (a.den * b.den) ≤ (a.num * b.den + b.num * a.den) * 1
      have had := a.den_pos
      have hbd := b.den_pos
      have h1 : 0 ≤ a.num * b.den := Int.mul_nonneg (by omega) (Int.le_of_lt hbd)
      have h2 : 0 ≤ b.num * a.den := Int.mul_nonneg (by omega) (Int.le_of_lt had)
      have h0 : 0 * (a.den * b.den) = 0 := Int.zero_mul _
      omega

theorem mul_nonneg {a b : Q} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  induction a using Quotient.ind with
  | _ a =>
    induction b using Quotient.ind with
    | _ b =>
      change 0 * a.den ≤ a.num * 1 at ha
      change 0 * b.den ≤ b.num * 1 at hb
      change 0 * (a.den * b.den) ≤ (a.num * b.num) * 1
      have h1 : 0 ≤ a.num * b.num := Int.mul_nonneg (by omega) (by omega)
      have h0 : 0 * (a.den * b.den) = 0 := Int.zero_mul _
      omega

theorem mul_pos {a b : Q} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  induction a using Quotient.ind with
  | _ a =>
    induction b using Quotient.ind with
    | _ b =>
      change 0 * a.den < a.num * 1 at ha
      change 0 * b.den < b.num * 1 at hb
      change 0 * (a.den * b.den) < (a.num * b.num) * 1
      have h1 : 0 < a.num * b.num := Int.mul_pos (by omega) (by omega)
      have h0 : 0 * (a.den * b.den) = 0 := Int.zero_mul _
      omega

theorem inv_pos {a : Q} : 0 < a⁻¹ ↔ 0 < a := by
  induction a using Quotient.ind with
  | _ a =>
    change (0 * (RawRat.inv a).den < (RawRat.inv a).num * 1) ↔ (0 * a.den < a.num * 1)
    dsimp [RawRat.inv]
    by_cases ha : a.num = 0
    · rw [dif_pos ha]
      dsimp
      have h0 : 0 * a.den = 0 := Int.zero_mul _
      constructor <;> intro h <;> omega
    · rw [dif_neg ha]
      dsimp
      have hd := a.den_pos
      have h0L : 0 * (a.num * a.num) = 0 := Int.zero_mul _
      have h0R : 0 * a.den = 0 := Int.zero_mul _
      constructor
      · intro h
        if hp : 0 < a.num then omega
        else
          have hn : a.num ≤ 0 := by omega
          have hm : a.num * a.den ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hn (Int.le_of_lt hd)
          omega
      · intro h
        have hp : 0 < a.num * a.den := Int.mul_pos (by omega) hd
        omega

theorem pos_of_nonneg_of_ne_zero {a : Q} (hge : 0 ≤ a) (hne : a ≠ 0) : 0 < a := by
  induction a using Quotient.ind with
  | _ a =>
    have hnum : a.num ≠ 0 := fun h0 => hne ((mk_eq_zero_iff a).mpr h0)
    change 0 * a.den ≤ a.num * 1 at hge
    change 0 * a.den < a.num * 1
    have h0 : 0 * a.den = 0 := Int.zero_mul _
    omega

theorem ne_of_gt {a b : Q} (h : b < a) : a ≠ b := by
  induction a using Quotient.ind with
  | _ a =>
    induction b using Quotient.ind with
    | _ b =>
      change b.num * a.den < a.num * b.den at h
      intro heq
      have he := Quotient.exact heq
      change a.num * b.den = b.num * a.den at he
      omega

theorem le_of_mul_le_mul_left {a b c : Q} (h : a * b ≤ a * c) (ha : 0 < a) : b ≤ c := by
  induction a using Quotient.ind with
  | _ a =>
    induction b using Quotient.ind with
    | _ b =>
      induction c using Quotient.ind with
      | _ c =>
        change 0 * a.den < a.num * 1 at ha
        change (a.num * b.num) * (a.den * c.den) ≤ (a.num * c.num) * (a.den * b.den) at h
        change b.num * c.den ≤ c.num * b.den
        have h0 : 0 * a.den = 0 := Int.zero_mul _
        have hapos : 0 < a.num * a.den := Int.mul_pos (by omega) a.den_pos
        apply int_le_of_pos_mul_le hapos
        have hL : (a.num * a.den) * (b.num * c.den) = (a.num * b.num) * (a.den * c.den) := by int_ring
        have hR : (a.num * a.den) * (c.num * b.den) = (a.num * c.num) * (a.den * b.den) := by int_ring
        omega

theorem le_of_mul_le_mul_right {a b c : Q} (h : a * c ≤ b * c) (hc : 0 < c) : a ≤ b := by
  rw [mul_comm a c, mul_comm b c] at h
  exact le_of_mul_le_mul_left h hc

theorem le_iff_sub_nonneg (a b : Q) : a ≤ b ↔ 0 ≤ b - a := by
  induction a using Quotient.ind with
  | _ a =>
    induction b using Quotient.ind with
    | _ b =>
      change (a.num * b.den ≤ b.num * a.den) ↔ (0 * (b.den * a.den) ≤ (b.num * a.den - a.num * b.den) * 1)
      have h0 : 0 * (b.den * a.den) = 0 := Int.zero_mul _
      constructor <;> intro h <;> omega

theorem div_mul_div (a b c d : Q) : (a / b) * (c / d) = (a * c) / (b * d) := by
  simp only [div_def, inv_mul_rev, mul_assoc, mul_comm, mul_left_comm]

theorem add_div (a b c : Q) : a / c + b / c = (a + b) / c := by
  simp only [div_def, add_mul]

theorem sub_div (a b c : Q) : a / c - b / c = (a - b) / c := by
  simp only [div_def, sub_mul]

theorem neg_div (a b : Q) : (-a) / b = -(a / b) := by
  simp only [div_def, neg_mul]

theorem zero_div (a : Q) : 0 / a = 0 := by
  simp only [div_def, zero_mul]

theorem div_one (a : Q) : a / 1 = a := by
  have h1 : (1 : Q)⁻¹ = 1 := rfl
  rw [div_def, h1, mul_one]

theorem div_eq_iff {a b c : Q} (hb : b ≠ 0) : a / b = c ↔ a = c * b := by
  constructor
  · intro h
    rw [← h, div_mul_cancel hb]
  · intro h
    rw [h, div_def, mul_assoc, mul_inv_cancel b hb, mul_one]

theorem eq_div_iff {a b c : Q} (hc : c ≠ 0) : a = b / c ↔ a * c = b := by
  constructor
  · intro h
    rw [h, div_mul_cancel hc]
  · intro h
    exact ((div_eq_iff hc).mpr h.symm).symm

end Q

macro "rat_ring" : tactic =>
  `(tactic| simp only [
    Q.sub_eq_add_neg, Q.two_mul, Q.mul_two,
    Q.mul_add, Q.add_mul, Q.mul_sub, Q.sub_mul,
    Q.mul_neg, Q.neg_mul,
    Q.neg_add, Q.neg_neg, Q.neg_zero,
    Q.one_mul, Q.mul_one, Q.zero_mul, Q.mul_zero,
    Q.add_zero, Q.zero_add,
    Q.mul_assoc, Q.mul_comm, Q.mul_left_comm,
    Q.add_assoc, Q.add_comm, Q.add_left_comm,
    Q.add_neg_cancel, Q.neg_add_cancel,
    Q.add_neg_cancel_left, Q.neg_add_cancel_left,
    Q.cancel_1, Q.cancel_1b, Q.cancel_2, Q.cancel_2b,
    Q.cancel_3, Q.cancel_3b, Q.cancel_4, Q.cancel_4b,
    Q.cancel_5, Q.cancel_5b, Q.cancel_6, Q.cancel_6b])

/-! ## Exact Gaussian-rational scalars -/

/-- A self-contained presentation of `ℚ(i)`. -/
structure GaussianRat where
  re : Rat
  im : Rat
  deriving DecidableEq

theorem gaussian_ext {z w : GaussianRat} (hre : z.re = w.re)
    (him : z.im = w.im) : z = w := by
  cases z
  cases w
  simp only [GaussianRat.mk.injEq] at hre him ⊢
  exact ⟨hre, him⟩

def gzero : GaussianRat := ⟨0, 0⟩
def gone : GaussianRat := ⟨1, 0⟩
def gi : GaussianRat := ⟨0, 1⟩
def gadd (z w : GaussianRat) : GaussianRat := ⟨z.re + w.re, z.im + w.im⟩
def gneg (z : GaussianRat) : GaussianRat := ⟨-z.re, -z.im⟩
def gmul (z w : GaussianRat) : GaussianRat :=
  ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩
def gconj (z : GaussianRat) : GaussianRat := ⟨z.re, -z.im⟩
def gnorm (z : GaussianRat) : Rat := z.re * z.re + z.im * z.im

theorem gmul_assoc (x y z : GaussianRat) :
    gmul (gmul x y) z = gmul x (gmul y z) := by
  cases x
  cases y
  cases z
  apply gaussian_ext <;> simp only [gmul] <;> rat_ring

theorem gone_mul (z : GaussianRat) : gmul gone z = z := by
  cases z
  apply gaussian_ext <;> simp only [gmul, gone] <;> rat_ring

theorem gmul_one (z : GaussianRat) : gmul z gone = z := by
  cases z
  apply gaussian_ext <;> simp only [gmul, gone] <;> rat_ring

theorem gi_square : gmul gi gi = gneg gone := by
  decide

theorem gconj_involutive (z : GaussianRat) : gconj (gconj z) = z := by
  cases z
  apply gaussian_ext <;> simp only [gconj] <;> try rat_ring

theorem gconj_mul (z w : GaussianRat) :
    gconj (gmul z w) = gmul (gconj z) (gconj w) := by
  cases z
  cases w
  apply gaussian_ext <;> simp only [gconj, gmul] <;> rat_ring

theorem rat_square_nonnegative (x : Rat) : 0 ≤ x * x := by
  induction x using Quotient.ind with
  | _ a =>
    change 0 * (a.den * a.den) ≤ (a.num * a.num) * 1
    have h := int_sq_nonneg a.num
    have h0 : 0 * (a.den * a.den) = 0 := Int.zero_mul _
    omega

theorem rat_two_squares_zero (x y : Rat) (h : x * x + y * y = 0) :
    x = 0 ∧ y = 0 := by
  induction x using Quotient.ind with
  | _ a =>
    induction y using Quotient.ind with
    | _ b =>
      change Q.mk (RawRat.add (RawRat.mul a a) (RawRat.mul b b)) = 0 at h
      change Q.mk a = 0 ∧ Q.mk b = 0
      rw [Q.mk_eq_zero_iff] at h
      rw [Q.mk_eq_zero_iff, Q.mk_eq_zero_iff]
      dsimp [RawRat.add, RawRat.mul] at h
      have h1 : 0 ≤ (a.num * a.num) * (b.den * b.den) :=
        Int.mul_nonneg (int_sq_nonneg a.num) (int_sq_nonneg b.den)
      have h2 : 0 ≤ (b.num * b.num) * (a.den * a.den) :=
        Int.mul_nonneg (int_sq_nonneg b.num) (int_sq_nonneg a.den)
      have ha0 : (a.num * a.num) * (b.den * b.den) = 0 := by omega
      have hb0 : (b.num * b.num) * (a.den * a.den) = 0 := by omega
      have hbpos := b.den_pos
      have hapos := a.den_pos
      have hbd : b.den * b.den ≠ 0 := by have := int_sq_pos (by omega : b.den ≠ 0); omega
      have had : a.den * a.den ≠ 0 := by have := int_sq_pos (by omega : a.den ≠ 0); omega
      have han : a.num * a.num = 0 := (int_mul_eq_zero ha0).resolve_right hbd
      have hbn : b.num * b.num = 0 := (int_mul_eq_zero hb0).resolve_right had
      exact ⟨int_sq_eq_zero han, int_sq_eq_zero hbn⟩

theorem gnorm_nonnegative (z : GaussianRat) : 0 ≤ gnorm z :=
  Q.add_nonneg (rat_square_nonnegative z.re) (rat_square_nonnegative z.im)

theorem gnorm_eq_zero_iff (z : GaussianRat) : gnorm z = 0 ↔ z = gzero := by
  constructor
  · intro h
    rcases rat_two_squares_zero z.re z.im h with ⟨hre, him⟩
    cases z
    simp only [gzero, GaussianRat.mk.injEq]
    exact ⟨hre, him⟩
  · intro h
    rw [h]
    rfl

theorem gnorm_mul (z w : GaussianRat) :
    gnorm (gmul z w) = gnorm z * gnorm w := by
  rcases z with ⟨a, b⟩
  rcases w with ⟨c, d⟩
  simp only [gnorm, gmul]
  rat_ring

/-! ## A supplied rational complex structure -/

abbrev QVec (ι : Type u) := ι → Rat

def vzero {ι : Type u} : QVec ι := fun _ => 0
def vadd {ι : Type u} (x y : QVec ι) : QVec ι := fun i => x i + y i
def vneg {ι : Type u} (x : QVec ι) : QVec ι := fun i => -x i
def vsmul {ι : Type u} (r : Rat) (x : QVec ι) : QVec ι := fun i => r * x i

/-- The extra datum needed to pass from a rational carrier to a complex one. -/
structure ComplexStructure (ι : Type u) where
  J : QVec ι → QVec ι
  map_add : ∀ x y, J (vadd x y) = vadd (J x) (J y)
  map_smul : ∀ r x, J (vsmul r x) = vsmul r (J x)
  square : ∀ x, J (J x) = vneg x

/-- Scalar multiplication by `a+ib` is `aI+bJ`. -/
def complexSmul {ι : Type u} (C : ComplexStructure ι)
    (z : GaussianRat) (x : QVec ι) : QVec ι :=
  vadd (vsmul z.re x) (vsmul z.im (C.J x))

theorem complexSmul_one {ι : Type u} (C : ComplexStructure ι) (x : QVec ι) :
    complexSmul C gone x = x := by
  funext i
  simp only [complexSmul, gone, vadd, vsmul]
  rat_ring

theorem complexSmul_i {ι : Type u} (C : ComplexStructure ι) (x : QVec ι) :
    complexSmul C gi x = C.J x := by
  funext i
  simp only [complexSmul, gi, vadd, vsmul]
  rat_ring

theorem complexSmul_add_scalar {ι : Type u} (C : ComplexStructure ι)
    (z w : GaussianRat) (x : QVec ι) :
    complexSmul C (gadd z w) x =
      vadd (complexSmul C z x) (complexSmul C w x) := by
  funext i
  simp only [complexSmul, gadd, vadd, vsmul]
  rat_ring

theorem complexSmul_add_vector {ι : Type u} (C : ComplexStructure ι)
    (z : GaussianRat) (x y : QVec ι) :
    complexSmul C z (vadd x y) =
      vadd (complexSmul C z x) (complexSmul C z y) := by
  rw [complexSmul, C.map_add]
  funext i
  simp only [complexSmul, vadd, vsmul]
  rat_ring

theorem complexSmul_mul {ι : Type u} (C : ComplexStructure ι)
    (z w : GaussianRat) (x : QVec ι) :
    complexSmul C (gmul z w) x =
      complexSmul C z (complexSmul C w x) := by
  simp only [complexSmul]
  rw [C.map_add, C.map_smul, C.map_smul, C.square]
  funext i
  simp only [gmul, complexSmul, vadd, vsmul, vneg]
  rat_ring

/-! ## Compatible real forms and Hermitianization -/

/-- A positive-semidefinite real rational form compatible with `J`. -/
structure CompatibleForm {ι : Type u} (C : ComplexStructure ι) where
  form : QVec ι → QVec ι → Rat
  add_left : ∀ x y z, form (vadd x y) z = form x z + form y z
  smul_left : ∀ r x y, form (vsmul r x) y = r * form x y
  symmetric : ∀ x y, form x y = form y x
  J_skew : ∀ x y, form (C.J x) y = -form x (C.J y)
  nonnegative : ∀ x, 0 ≤ form x x

theorem form_add_right {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (x y z : QVec ι) :
    F.form x (vadd y z) = F.form x y + F.form x z := by
  calc
    F.form x (vadd y z) = F.form (vadd y z) x := F.symmetric _ _
    _ = F.form y x + F.form z x := F.add_left _ _ _
    _ = F.form x y + F.form x z := by rw [F.symmetric y x, F.symmetric z x]

theorem form_smul_right {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (r : Rat) (x y : QVec ι) :
    F.form x (vsmul r y) = r * F.form x y := by
  calc
    F.form x (vsmul r y) = F.form (vsmul r y) x := F.symmetric _ _
    _ = r * F.form y x := F.smul_left _ _ _
    _ = r * F.form x y := by rw [F.symmetric y x]

theorem form_neg_left {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (x y : QVec ι) :
    F.form (vneg x) y = -F.form x y := by
  have hv : vneg x = vsmul (-1) x := by
    funext i
    simp only [vneg, vsmul]
    rat_ring
  rw [hv, F.smul_left]
  rat_ring

theorem form_neg_right {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (x y : QVec ι) :
    F.form x (vneg y) = -F.form x y := by
  have hv : vneg y = vsmul (-1) y := by
    funext i
    simp only [vneg, vsmul]
    rat_ring
  rw [hv, form_smul_right]
  rat_ring

/-- Skew-adjointness plus `J²=-I` makes `J` an isometry. -/
theorem form_J_isometry {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (x y : QVec ι) :
    F.form (C.J x) (C.J y) = F.form x y := by
  rw [F.J_skew, C.square, form_neg_right]
  rat_ring

/-- The Hermitian form with real part `g` and imaginary part `g(J-, -)`. -/
def hermitian {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (x y : QVec ι) : GaussianRat :=
  ⟨F.form x y, F.form (C.J x) y⟩

theorem hermitian_conjugate_symmetry {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (x y : QVec ι) :
    hermitian F y x = gconj (hermitian F x y) := by
  apply gaussian_ext
  · exact F.symmetric y x
  · simp only [hermitian, gconj]
    rw [F.J_skew y x, F.symmetric y (C.J x)]

theorem hermitian_add_left {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (x y z : QVec ι) :
    hermitian F (vadd x y) z = gadd (hermitian F x z) (hermitian F y z) := by
  apply gaussian_ext
  · exact F.add_left x y z
  · simp only [hermitian, gadd]
    rw [C.map_add, F.add_left]

theorem hermitian_add_right {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (x y z : QVec ι) :
    hermitian F x (vadd y z) = gadd (hermitian F x y) (hermitian F x z) := by
  apply gaussian_ext
  · exact form_add_right F x y z
  · exact form_add_right F (C.J x) y z

/-- The first slot is conjugate linear. -/
theorem hermitian_smul_left {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (z : GaussianRat) (x y : QVec ι) :
    hermitian F (complexSmul C z x) y =
      gmul (gconj z) (hermitian F x y) := by
  apply gaussian_ext
  · simp only [hermitian, complexSmul, gmul, gconj]
    rw [F.add_left, F.smul_left, F.smul_left]
    rat_ring
  · simp only [hermitian, complexSmul, gmul, gconj]
    rw [C.map_add, C.map_smul, C.map_smul, C.square,
      F.add_left, F.smul_left, F.smul_left, form_neg_left]
    rat_ring

/-- The second slot is linear. -/
theorem hermitian_smul_right {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (z : GaussianRat) (x y : QVec ι) :
    hermitian F x (complexSmul C z y) =
      gmul z (hermitian F x y) := by
  apply gaussian_ext
  · simp only [hermitian, complexSmul, gmul]
    have hright : F.form x (C.J y) = -F.form (C.J x) y := by
      have hs := F.J_skew x y
      have h1 : -F.form (C.J x) y = - -F.form x (C.J y) := congrArg Neg.neg hs
      rw [Q.neg_neg] at h1
      exact h1.symm
    rw [form_add_right, form_smul_right, form_smul_right, hright]
    rat_ring
  · simp only [hermitian, complexSmul, gmul]
    rw [form_add_right, form_smul_right, form_smul_right, form_J_isometry]

theorem hermitian_self_im_zero {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (x : QVec ι) : (hermitian F x x).im = 0 := by
  simp only [hermitian]
  have hs := F.J_skew x x
  have hsym := F.symmetric (C.J x) x
  rw [hsym] at hs
  have h2 : 2 * F.form x (C.J x) = 0 := by
    calc 2 * F.form x (C.J x)
      _ = F.form x (C.J x) + F.form x (C.J x) := Q.two_mul _
      _ = F.form x (C.J x) + -F.form x (C.J x) := by rw [← hs]
      _ = 0 := Q.add_neg_cancel _
  have h2ne : (2 : Rat) ≠ 0 := by decide
  have h0 := (Q.mul_eq_zero.mp h2).resolve_left h2ne
  rw [hsym, h0]

theorem hermitian_self {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (x : QVec ι) :
    hermitian F x x = ⟨F.form x x, 0⟩ := by
  apply gaussian_ext
  · rfl
  · exact hermitian_self_im_zero F x

theorem hermitian_self_nonnegative {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (x : QVec ι) :
    0 ≤ (hermitian F x x).re := F.nonnegative x

theorem hermitian_self_zero_iff_form_self_zero {ι : Type u}
    {C : ComplexStructure ι} (F : CompatibleForm C) (x : QVec ι) :
    hermitian F x x = gzero ↔ F.form x x = 0 := by
  rw [hermitian_self]
  constructor
  · intro h
    exact congrArg GaussianRat.re h
  · intro h
    simp [gzero, h]

def FormRadical {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (x : QVec ι) : Prop :=
  ∀ y, F.form x y = 0

def HermitianRadical {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (x : QVec ι) : Prop :=
  ∀ y, hermitian F x y = gzero

/-- Hermitianization changes scalars but does not change the radical. -/
theorem hermitian_radical_iff_form_radical {ι : Type u}
    {C : ComplexStructure ι} (F : CompatibleForm C) (x : QVec ι) :
    HermitianRadical F x ↔ FormRadical F x := by
  constructor
  · intro h y
    exact congrArg GaussianRat.re (h y)
  · intro h y
    apply gaussian_ext
    · exact h y
    · simp only [hermitian, gzero]
      rw [F.J_skew, h (C.J y), Q.neg_zero]

/-! ## A constructive finite model and the orientation counterexample -/

abbrev Plane := QVec Bool

def planeJ (x : Plane) (i : Bool) : Rat :=
  match i with
  | false => -x true
  | true => x false

def oppositePlaneJ (x : Plane) (i : Bool) : Rat :=
  match i with
  | false => x true
  | true => -x false

def planeComplex : ComplexStructure Bool where
  J := planeJ
  map_add := by
    intro x y
    funext i
    cases i <;> (dsimp [planeJ, vadd]; try rat_ring)
  map_smul := by
    intro r x
    funext i
    cases i <;> (dsimp [planeJ, vsmul]; try rat_ring)
  square := by
    intro x
    funext i
    cases i <;> (dsimp [planeJ, vneg]; try rat_ring)

def oppositePlaneComplex : ComplexStructure Bool where
  J := oppositePlaneJ
  map_add := by
    intro x y
    funext i
    cases i <;> (dsimp [oppositePlaneJ, vadd]; try rat_ring)
  map_smul := by
    intro r x
    funext i
    cases i <;> (dsimp [oppositePlaneJ, vsmul]; try rat_ring)
  square := by
    intro x
    funext i
    cases i <;> (dsimp [oppositePlaneJ, vneg]; try rat_ring)

def planeForm (x y : Plane) : Rat :=
  x false * y false + x true * y true

def planeCompatible : CompatibleForm planeComplex where
  form := planeForm
  add_left := by
    intro x y z
    simp only [planeForm, vadd]
    rat_ring
  smul_left := by
    intro r x y
    simp only [planeForm, vsmul]
    rat_ring
  symmetric := by
    intro x y
    simp only [planeForm]
    rat_ring
  J_skew := by
    intro x y
    dsimp [planeForm, planeComplex, planeJ]
    rat_ring
  nonnegative := by
    intro x
    exact Q.add_nonneg (rat_square_nonnegative (x false))
      (rat_square_nonnegative (x true))

def oppositePlaneCompatible : CompatibleForm oppositePlaneComplex where
  form := planeForm
  add_left := planeCompatible.add_left
  smul_left := planeCompatible.smul_left
  symmetric := planeCompatible.symmetric
  J_skew := by
    intro x y
    dsimp [planeForm, oppositePlaneComplex, oppositePlaneJ]
    rat_ring
  nonnegative := planeCompatible.nonnegative

theorem plane_form_zero_iff_vector_zero (x : Plane) :
    planeForm x x = 0 ↔ x = vzero := by
  constructor
  · intro h
    rcases rat_two_squares_zero (x false) (x true) h with ⟨hfalse, htrue⟩
    funext i
    cases i <;> simp [vzero, hfalse, htrue]
  · intro h
    rw [h]
    rfl

def planeToGaussian (x : Plane) : GaussianRat := ⟨x false, x true⟩

theorem plane_complex_action_is_multiplication (z : GaussianRat) (x : Plane) :
    planeToGaussian (complexSmul planeComplex z x) =
      gmul z (planeToGaussian x) := by
  apply gaussian_ext <;>
    (dsimp [planeToGaussian, complexSmul, planeComplex, planeJ, gmul, vadd, vsmul]; try rat_ring)

theorem plane_hermitian_is_standard (x y : Plane) :
    hermitian planeCompatible x y =
      gmul (gconj (planeToGaussian x)) (planeToGaussian y) := by
  apply gaussian_ext <;>
    (dsimp [hermitian, planeCompatible, planeForm, gmul, gconj, planeToGaussian, planeComplex, planeJ]; try rat_ring)

def realBasis : Plane
  | false => 1
  | true => 0

def imaginaryBasis : Plane
  | false => 0
  | true => 1

/-- The same positive real form admits opposite complex orientations, and the
resulting Hermitian pairings differ. Positivity does not choose `J`. -/
theorem positive_form_does_not_select_complex_orientation :
    planeForm realBasis realBasis = 1 ∧
      planeForm imaginaryBasis imaginaryBasis = 1 ∧
      hermitian planeCompatible realBasis imaginaryBasis = gi ∧
      hermitian oppositePlaneCompatible realBasis imaginaryBasis = gneg gi ∧
      hermitian planeCompatible realBasis imaginaryBasis ≠
        hermitian oppositePlaneCompatible realBasis imaginaryBasis := by
  decide

end WitnessedDifference.FiniteHermitianization

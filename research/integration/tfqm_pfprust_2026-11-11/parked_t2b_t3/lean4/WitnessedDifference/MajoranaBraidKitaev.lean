import WitnessedDifference.PauliStrings
import WitnessedDifference.CarJordanWigner
import WitnessedDifference.TsirelsonOperatorSOS
import WitnessedDifference.WeylHeisenbergWigner

/-!
DOCSTRING
-/

set_option linter.unusedSimpArgs false

namespace WitnessedDifference.MajoranaBraidKitaev

open WitnessedDifference.ClassicalCorner
open WitnessedDifference.TsirelsonOperatorSOS (StarRingLaws Mat2)
open WitnessedDifference.PauliStrings (Pauli Sized dot xorL length_xorL_eq sized_mul)
open WitnessedDifference.CarJordanWigner (jw jw_sized jw_mul_self jw_anticomm jw_hermitian unitG)
open WitnessedDifference.TsirelsonOperatorSOS.StarRingLaws
open WitnessedDifference.WeylHeisenbergWigner (Reachable run closed_exploration_exact)

/-! ## A. `Z[i]` as a ring with involution -/

macro "gauss_ring" : tactic =>
  `(tactic| (simp only [GaussInt.mk.injEq, GaussInt.mul, GaussInt.conj, Int.mul_add, Int.add_mul,
    Int.mul_neg, Int.neg_mul, Int.neg_neg, Int.neg_add, Int.mul_assoc, Int.one_mul, Int.mul_one, Int.zero_mul, Int.mul_zero, Int.add_zero,
    Int.zero_add, Int.sub_eq_add_neg, Int.neg_zero, and_true, true_and] <;>
    first | (refine ⟨?_, ?_⟩ <;> omega) | omega))

/-- Sum in `Z[i]`. -/
def gadd (a b : GaussInt) : GaussInt := ⟨a.re + b.re, a.im + b.im⟩
/-- Negative in `Z[i]`. -/
def gneg (a : GaussInt) : GaussInt := ⟨-a.re, -a.im⟩

theorem g_add_assoc (a b c : GaussInt) : gadd (gadd a b) c = gadd a (gadd b c) := by
  cases a; cases b; cases c; simp only [gadd]; gauss_ring
theorem g_add_comm (a b : GaussInt) : gadd a b = gadd b a := by
  cases a; cases b; simp only [gadd]; gauss_ring
theorem g_zero_add (a : GaussInt) : gadd ⟨0, 0⟩ a = a := by
  cases a; simp only [gadd]; gauss_ring
theorem g_neg_add_cancel (a : GaussInt) : gadd (gneg a) a = ⟨0, 0⟩ := by
  cases a; simp only [gadd, gneg]; gauss_ring
theorem g_mul_assoc (a b c : GaussInt) :
    GaussInt.mul (GaussInt.mul a b) c = GaussInt.mul a (GaussInt.mul b c) := by
  cases a; cases b; cases c; gauss_ring
theorem g_one_mul (a : GaussInt) : GaussInt.mul ⟨1, 0⟩ a = a := by cases a; gauss_ring
theorem g_mul_one (a : GaussInt) : GaussInt.mul a ⟨1, 0⟩ = a := by cases a; gauss_ring
theorem g_mul_add (a b c : GaussInt) :
    GaussInt.mul a (gadd b c) = gadd (GaussInt.mul a b) (GaussInt.mul a c) := by
  cases a; cases b; cases c; simp only [gadd]; gauss_ring
theorem g_add_mul (a b c : GaussInt) :
    GaussInt.mul (gadd a b) c = gadd (GaussInt.mul a c) (GaussInt.mul b c) := by
  cases a; cases b; cases c; simp only [gadd]; gauss_ring
theorem g_star_add (a b : GaussInt) :
    GaussInt.conj (gadd a b) = gadd (GaussInt.conj a) (GaussInt.conj b) := by
  cases a; cases b; simp only [gadd]; gauss_ring
theorem g_star_mul (a b : GaussInt) :
    GaussInt.conj (GaussInt.mul a b) = GaussInt.mul (GaussInt.conj b) (GaussInt.conj a) := by
  cases a; cases b
  simp only [GaussInt.conj, GaussInt.mul, GaussInt.mk.injEq, Int.mul_neg, Int.neg_mul,
    Int.neg_neg, Int.sub_eq_add_neg, Int.neg_add]
  rename_i p q r t
  rw [Int.mul_comm r p, Int.mul_comm t q, Int.mul_comm t p, Int.mul_comm r q]
  exact ⟨rfl, Int.add_comm _ _⟩

/-- `Z[i]` with complex conjugation as the involution. -/
instance gaussStarRing : StarRingLaws GaussInt where
  add := gadd
  mul := GaussInt.mul
  neg := gneg
  zero := ⟨0, 0⟩
  one := ⟨1, 0⟩
  star := GaussInt.conj
  add_assoc := g_add_assoc
  add_comm := g_add_comm
  zero_add := g_zero_add
  neg_add_cancel := g_neg_add_cancel
  mul_assoc := g_mul_assoc
  one_mul := g_one_mul
  mul_one := g_mul_one
  mul_add := g_mul_add
  add_mul := g_add_mul
  star_add := g_star_add
  star_mul := g_star_mul
  star_one := rfl

/-! ## B. Signed permutations of Majorana labels, for every count -/

/-- A signed map of labels: `k ↦ (s, m)` reads `γ_k ↦ (-1)^s γ_m`. -/
abbrev SMap := Nat → Bool × Nat

/-- Apply a signed map to a signed label. -/
def sapp (f : SMap) (s : Bool × Nat) : Bool × Nat := ((f s.2).1 ^^ s.1, (f s.2).2)

/-- `scomp f g` is `f` after `g`. -/
def scomp (f g : SMap) : SMap := fun k => sapp f (g k)

/-- The identity map. -/
def sid : SMap := fun k => (false, k)

/-- The elementary braid on labels `j, j + 1` (0-based): `γ_j ↦ γ_(j+1)`, `γ_(j+1) ↦ -γ_j`. -/
def sigma (j : Nat) : SMap := fun k =>
  if k = j then (false, j + 1) else if k = j + 1 then (true, j) else (false, k)

/-- The inverse braid: `γ_j ↦ -γ_(j+1)`, `γ_(j+1) ↦ γ_j`. -/
def sigmaInv (j : Nat) : SMap := fun k =>
  if k = j then (true, j + 1) else if k = j + 1 then (false, j) else (false, k)

theorem sigma_self (j : Nat) : sigma j j = (false, j + 1) := by simp [sigma]
theorem sigma_succ (j : Nat) : sigma j (j + 1) = (true, j) := by
  simp only [sigma, Nat.succ_ne_self, if_false, if_true]
theorem sigma_other {j k : Nat} (h0 : k ≠ j) (h1 : k ≠ j + 1) : sigma j k = (false, k) := by
  simp only [sigma, h0, h1, if_false]
theorem sigmaInv_self (j : Nat) : sigmaInv j j = (true, j + 1) := by simp [sigmaInv]
theorem sigmaInv_succ (j : Nat) : sigmaInv j (j + 1) = (false, j) := by
  simp only [sigmaInv, Nat.succ_ne_self, if_false, if_true]
theorem sigmaInv_other {j k : Nat} (h0 : k ≠ j) (h1 : k ≠ j + 1) :
    sigmaInv j k = (false, k) := by
  simp only [sigmaInv, h0, h1, if_false]

/-- Evaluate signed maps on labels, discharging label comparisons by arithmetic. -/
macro "label_eval" : tactic =>
  `(tactic| simp (disch := omega) only [scomp, sapp, sid, sigma_self, sigma_succ, sigma_other,
    sigmaInv_self, sigmaInv_succ, sigmaInv_other, Bool.xor_false, Bool.false_xor,
    Bool.xor_true, Bool.true_xor, Bool.not_true, Bool.not_false])

theorem sigma_braid (j : Nat) :
    scomp (sigma j) (scomp (sigma (j + 1)) (sigma j)) =
      scomp (sigma (j + 1)) (scomp (sigma j) (sigma (j + 1))) := by
  funext k
  by_cases h0 : k = j
  · subst h0; label_eval
  · by_cases h1 : k = j + 1
    · subst h1; label_eval
    · by_cases h2 : k = j + 2
      · subst h2; label_eval
      · label_eval

theorem sigma_far (i j : Nat) (h : i + 2 ≤ j) :
    scomp (sigma i) (sigma j) = scomp (sigma j) (sigma i) := by
  funext k
  by_cases a0 : k = i
  · subst a0; label_eval
  · by_cases a1 : k = i + 1
    · subst a1; label_eval
    · by_cases b0 : k = j
      · subst b0; label_eval
      · by_cases b1 : k = j + 1
        · subst b1; label_eval
        · label_eval

theorem sigma_inverse (j : Nat) :
    scomp (sigma j) (sigmaInv j) = sid ∧ scomp (sigmaInv j) (sigma j) = sid := by
  constructor <;> funext k <;>
  · by_cases h0 : k = j
    · subst h0; label_eval
    · by_cases h1 : k = j + 1
      · subst h1; label_eval
      · label_eval

theorem sigma_sq (j : Nat) :
    scomp (sigma j) (sigma j) =
      (fun k => if k = j ∨ k = j + 1 then (true, k) else (false, k)) := by
  funext k
  by_cases h0 : k = j
  · subst h0; label_eval; simp
  · by_cases h1 : k = j + 1
    · subst h1; label_eval; simp
    · label_eval; simp [h0, h1]

/-- `σ_j` has order 4: its square negates `γ_j` and `γ_(j+1)` and fixes the rest. -/
theorem sigma_order (j : Nat) :
    scomp (sigma j) (scomp (sigma j) (scomp (sigma j) (sigma j))) = sid ∧
    scomp (sigma j) (sigma j) ≠ sid := by
  refine ⟨?_, ?_⟩
  · funext k
    by_cases h0 : k = j
    · subst h0; label_eval
    · by_cases h1 : k = j + 1
      · subst h1; label_eval
      · label_eval
  · intro h
    have h1 := congrArg Prod.fst (congrFun h j)
    rw [sigma_sq] at h1
    simp only [sid, true_or, if_true] at h1
    exact Bool.noConfusion h1

/-- The braid action keeps labels below `m` when `j + 1 < m`. -/
theorem sigma_bounded (j m k : Nat) (hj : j + 1 < m) (hk : k < m) :
    (sigma j k).2 < m ∧ (sigmaInv j k).2 < m := by
  by_cases h0 : k = j
  · subst h0; rw [sigma_self, sigmaInv_self]; exact ⟨hj, hj⟩
  · by_cases h1 : k = j + 1
    · subst h1; rw [sigma_succ, sigmaInv_succ]; exact ⟨by omega, by omega⟩
    · rw [sigma_other h0 h1, sigmaInv_other h0 h1]; exact ⟨hk, hk⟩

/-! ## C. Braid operators of a Clifford family in a ring with involution -/

section Algebra
variable {R : Type} [StarRingLaws R]

/-- A Clifford family of `m` members: each squares to `1`, distinct members anticommute. -/
def Clifford (γ : Nat → R) (m : Nat) : Prop :=
  ∀ k, k < m → ∀ l, l < m → (k = l → γ k * γ l = one) ∧ (k ≠ l → γ k * γ l = -(γ l * γ k))

/-- Every member is self-adjoint. -/
def SelfAdjoint (γ : Nat → R) (m : Nat) : Prop := ∀ k, k < m → star (γ k) = γ k

/-- The unnormalised braid operator `V_a = 1 + γ_(a+1) γ_a`. -/
def bv (γ : Nat → R) (a : Nat) : R := one + γ (a + 1) * γ a

/-- `(-1)^s γ_m` for a signed label `(s, m)`. -/
def sval (γ : Nat → R) (s : Bool × Nat) : R := if s.1 then -(γ s.2) else γ s.2

theorem neg_zero_eq : -(zero : R) = zero := neg_eq_of_add_eq_zero (zero_add zero)

theorem add_cancel_mid (x y : R) : x + -y + (y + x) = x + x := by
  calc x + -y + (y + x) = x + x + (y + -y) := by ac_rfl
    _ = x + x := by rw [add_neg_cancel, add_zero]

/-- Moving `x` past `y` inside a right-nested product. -/
theorem anti_push {x y : R} (h : x * y = -(y * x)) (X : R) : x * (y * X) = -(y * (x * X)) := by
  rw [← mul_assoc, h, neg_mul, mul_assoc]

theorem inv_push {x : R} (h : x * x = one) (X : R) : x * (x * X) = X := by
  rw [← mul_assoc, h, one_mul]

/-- An element anticommuting with `g` and `h` commutes with `h g`. -/
theorem comm_bilinear {x g h : R} (hg : x * g = -(g * x)) (hh : x * h = -(h * x)) :
    x * (h * g) = h * g * x := by
  rw [← mul_assoc, hh, neg_mul, mul_assoc, hg, mul_neg, neg_neg, mul_assoc]

theorem comm_mul {x a b : R} (ha : x * a = a * x) (hb : x * b = b * x) :
    x * (a * b) = a * b * x := by
  rw [← mul_assoc, ha, mul_assoc, hb, mul_assoc]

theorem comm_add {x a b : R} (ha : x * a = a * x) (hb : x * b = b * x) :
    x * (a + b) = (a + b) * x := by
  rw [mul_add, add_mul, ha, hb]

section Family
variable {γ : Nat → R} {m : Nat}

theorem cl_sq (hc : Clifford γ m) {k : Nat} (hk : k < m) : γ k * γ k = one :=
  (hc k hk k hk).1 rfl

theorem cl_anti (hc : Clifford γ m) {k l : Nat} (hk : k < m) (hl : l < m) (h : k ≠ l) :
    γ k * γ l = -(γ l * γ k) := (hc k hk l hl).2 h

/-- `e_a = γ_(a+1) γ_a` squares to `-1`. -/
theorem bilinear_sq (hc : Clifford γ m) {a : Nat} (ha : a + 1 < m) :
    γ (a + 1) * γ a * (γ (a + 1) * γ a) = -one := by
  rw [mul_assoc, anti_push (cl_anti hc (by omega) ha (by omega)), cl_sq hc (by omega),
    mul_one, mul_neg, cl_sq hc ha]

/-- `e_a` is anti-self-adjoint. -/
theorem bilinear_star (hc : Clifford γ m) (hs : SelfAdjoint γ m) {a : Nat} (ha : a + 1 < m) :
    star (γ (a + 1) * γ a) = -(γ (a + 1) * γ a) := by
  rw [star_mul, hs a (by omega), hs (a + 1) ha]
  exact cl_anti hc (by omega) ha (by omega)

theorem bv_star (hc : Clifford γ m) (hs : SelfAdjoint γ m) {a : Nat} (ha : a + 1 < m) :
    star (bv γ a) = one + -(γ (a + 1) * γ a) := by
  rw [bv, star_add, (StarRingLaws.star_one : star (one : R) = one), bilinear_star hc hs ha]

/-- `V_a V_a* = V_a* V_a = 2`. -/
theorem bv_unitary (hc : Clifford γ m) (hs : SelfAdjoint γ m) {a : Nat} (ha : a + 1 < m) :
    bv γ a * star (bv γ a) = one + one ∧ star (bv γ a) * bv γ a = one + one := by
  rw [bv_star hc hs ha, bv]
  have hsq := bilinear_sq hc ha
  constructor
  · rw [mul_add, mul_one, mul_neg, add_mul, one_mul, hsq, neg_add, neg_neg]
    calc _ = one + one + (γ (a + 1) * γ a + -(γ (a + 1) * γ a)) := by ac_rfl
      _ = _ := by rw [add_neg_cancel, add_zero]
  · rw [mul_add, mul_one, add_mul, one_mul, neg_mul, hsq, neg_neg]
    calc _ = one + one + (γ (a + 1) * γ a + -(γ (a + 1) * γ a)) := by ac_rfl
      _ = _ := by rw [add_neg_cancel, add_zero]

/-- `V_a² = 2 e_a`. -/
theorem bv_sq (hc : Clifford γ m) {a : Nat} (ha : a + 1 < m) :
    bv γ a * bv γ a = γ (a + 1) * γ a + γ (a + 1) * γ a := by
  rw [bv, mul_add, add_mul, add_mul, one_mul, one_mul, mul_one, bilinear_sq hc ha]
  calc one + γ (a + 1) * γ a + (γ (a + 1) * γ a + -one)
      = γ (a + 1) * γ a + γ (a + 1) * γ a + (one + -one) := by ac_rfl
    _ = _ := by rw [add_neg_cancel, add_zero]

/-- `V_a⁴ = -4`. -/
theorem bv_fourth (hc : Clifford γ m) {a : Nat} (ha : a + 1 < m) :
    bv γ a * bv γ a * (bv γ a * bv γ a) = -(one + one + (one + one)) := by
  rw [bv_sq hc ha]
  simp only [mul_add, add_mul, bilinear_sq hc ha, neg_add]

/-- The Artin relation for two elements with `e² = f² = -1` and `e f = -f e`. -/
theorem artin_value {e f : R} (he : e * e = -one) (hef : e * f = -(f * e)) :
    (one + e) * (one + f) * (one + e) = e + e + (f + f) := by
  have hefe : e * (f * e) = f := by
    rw [← mul_assoc, hef, neg_mul, mul_assoc, he, mul_neg, mul_one, neg_neg]
  simp only [mul_add, add_mul, one_mul, mul_one, mul_assoc, hefe, he]
  rw [hef]
  calc _ = e + e + (f + f) + ((one + -one) + (f * e + -(f * e))) := by ac_rfl
    _ = _ := by rw [add_neg_cancel, add_neg_cancel, add_zero, add_zero]

theorem sq_neg_push {x : R} (h : x * x = -one) (X : R) : x * (x * X) = -X := by
  rw [← mul_assoc, h, neg_mul, one_mul]

theorem add_left_cancel_eq {x y z : R} (h : x + y = x + z) : y = z := by
  apply add_right_cancel (c := x)
  rw [add_comm y x, add_comm z x]; exact h

/-- Adjacent bilinears anticommute: `e_a e_(a+1) = -e_(a+1) e_a`. -/
theorem bilinear_adjacent (hc : Clifford γ m) {a : Nat} (ha : a + 2 < m) :
    γ (a + 1) * γ a * (γ (a + 2) * γ (a + 1)) =
      -(γ (a + 2) * γ (a + 1) * (γ (a + 1) * γ a)) := by
  have gk := cl_anti hc (k := a) (l := a + 2) (by omega) ha (by omega)
  have gh := cl_anti hc (k := a) (l := a + 1) (by omega) (by omega) (by omega)
  have hk := cl_anti hc (k := a + 1) (l := a + 2) (by omega) ha (by omega)
  have hh := cl_sq hc (k := a + 1) (by omega)
  rw [mul_assoc, anti_push gk, gh, mul_neg, mul_neg, mul_neg, neg_neg, anti_push hk,
    inv_push hh, mul_assoc, inv_push hh]

/-- Bilinears on disjoint label pairs commute. -/
theorem bilinear_far (hc : Clifford γ m) {a b : Nat} (hab : a + 1 < b) (hb : b + 1 < m) :
    γ (a + 1) * γ a * (γ (b + 1) * γ b) = γ (b + 1) * γ b * (γ (a + 1) * γ a) := by
  have hl := comm_bilinear (x := γ (b + 1)) (g := γ a) (h := γ (a + 1))
    (cl_anti hc (k := b + 1) (l := a) hb (by omega) (by omega))
    (cl_anti hc (k := b + 1) (l := a + 1) hb (by omega) (by omega))
  have hk := comm_bilinear (x := γ b) (g := γ a) (h := γ (a + 1))
    (cl_anti hc (k := b) (l := a) (by omega) (by omega) (by omega))
    (cl_anti hc (k := b) (l := a + 1) (by omega) (by omega) (by omega))
  rw [← mul_assoc, ← hl, mul_assoc, ← hk, ← mul_assoc]

/-- The Artin relation `V_a V_(a+1) V_a = V_(a+1) V_a V_(a+1)`. -/
theorem bv_artin (hc : Clifford γ m) {a : Nat} (ha : a + 2 < m) :
    bv γ a * bv γ (a + 1) * bv γ a = bv γ (a + 1) * bv γ a * bv γ (a + 1) := by
  have hef := bilinear_adjacent hc ha
  have hfe : γ (a + 2) * γ (a + 1) * (γ (a + 1) * γ a) =
      -(γ (a + 1) * γ a * (γ (a + 2) * γ (a + 1))) := by rw [hef, neg_neg]
  unfold bv
  rw [artin_value (bilinear_sq hc (by omega)) hef, artin_value (bilinear_sq hc ha) hfe]
  ac_rfl

/-- Far commutation `V_a V_b = V_b V_a` for `a + 1 < b`. -/
theorem bv_far (hc : Clifford γ m) {a b : Nat} (hab : a + 1 < b) (hb : b + 1 < m) :
    bv γ a * bv γ b = bv γ b * bv γ a := by
  unfold bv
  simp only [mul_add, add_mul, one_mul, mul_one]
  rw [bilinear_far hc hab hb]
  ac_rfl

/-- Adjacent braid operators do not commute, in any ring where `1 + 1 ≠ 0`. -/
theorem bv_adjacent_noncomm (hc : Clifford γ m) (two : one + one ≠ (zero : R)) {a : Nat}
    (ha : a + 2 < m) : bv γ a * bv γ (a + 1) ≠ bv γ (a + 1) * bv γ a := by
  intro H
  unfold bv at H
  simp only [mul_add, add_mul, one_mul, mul_one] at H
  have H2 : (one + γ (a + 1) * γ a + γ (a + 2) * γ (a + 1)) +
        γ (a + 1) * γ a * (γ (a + 2) * γ (a + 1)) =
      (one + γ (a + 1) * γ a + γ (a + 2) * γ (a + 1)) +
        γ (a + 2) * γ (a + 1) * (γ (a + 1) * γ a) := by
    calc _ = one + γ (a + 1) * γ a +
          (γ (a + 2) * γ (a + 1) + γ (a + 1) * γ a * (γ (a + 2) * γ (a + 1))) := by ac_rfl
      _ = _ := H
      _ = _ := by ac_rfl
  have hc1 := add_left_cancel_eq H2
  rw [bilinear_adjacent hc ha] at hc1
  have hz : γ (a + 2) * γ (a + 1) * (γ (a + 1) * γ a) +
      γ (a + 2) * γ (a + 1) * (γ (a + 1) * γ a) = zero := by
    calc _ = -(γ (a + 2) * γ (a + 1) * (γ (a + 1) * γ a)) +
          γ (a + 2) * γ (a + 1) * (γ (a + 1) * γ a) :=
          congrArg (· + γ (a + 2) * γ (a + 1) * (γ (a + 1) * γ a)) hc1.symm
      _ = zero := neg_add_cancel _
  have hm := congrArg (· * (γ (a + 1) * γ a * (γ (a + 2) * γ (a + 1)))) hz
  simp only [add_mul, zero_mul] at hm
  have hone : γ (a + 2) * γ (a + 1) * (γ (a + 1) * γ a) *
      (γ (a + 1) * γ a * (γ (a + 2) * γ (a + 1))) = one := by
    rw [mul_assoc (γ (a + 2) * γ (a + 1)) (γ (a + 1) * γ a),
      sq_neg_push (bilinear_sq hc (by omega)), mul_neg, bilinear_sq hc ha, neg_neg]
  rw [hone] at hm
  exact two hm

/-- `V_a` commutes with every member other than `γ_a`, `γ_(a+1)`. -/
theorem bv_comm_other (hc : Clifford γ m) {a c : Nat} (ha : a + 1 < m) (hcm : c < m)
    (h0 : c ≠ a) (h1 : c ≠ a + 1) : bv γ a * γ c = γ c * bv γ a := by
  have hx := comm_bilinear (x := γ c) (cl_anti hc hcm (by omega) h0) (cl_anti hc hcm ha h1)
  unfold bv
  rw [add_mul, one_mul, mul_add, mul_one, hx]

/-- The adjoint action of `V_a` is the signed permutation `σ_a`, doubled:
`V_a γ_k V_a* = 2 (σ_a γ_k)`. -/
theorem bv_adjoint (hc : Clifford γ m) (hs : SelfAdjoint γ m) {a k : Nat} (ha : a + 1 < m)
    (hk : k < m) : bv γ a * γ k * star (bv γ a) = sval γ (sigma a k) + sval γ (sigma a k) := by
  have gg := cl_sq hc (k := a) (by omega)
  have hh := cl_sq hc ha
  have gh := cl_anti hc (k := a) (l := a + 1) (by omega) ha (by omega)
  by_cases h0 : k = a
  · subst h0
    rw [bv_star hc hs ha]
    simp only [sigma, sval, if_true, Bool.false_eq_true, if_false, bv]
    simp only [add_mul, mul_add, one_mul, mul_one, mul_neg, neg_mul, neg_neg, mul_assoc,
      anti_push gh, gh, inv_push gg, inv_push hh, gg, hh, neg_add]
    calc _ = γ (k + 1) + γ (k + 1) + (γ k + -(γ k)) := by ac_rfl
      _ = _ := by rw [add_neg_cancel, add_zero]
  · by_cases h1 : k = a + 1
    · subst h1
      rw [bv_star hc hs ha]
      have e : ¬ (a + 1 = a) := by omega
      simp only [sigma, sval, e, if_true, if_false, bv]
      simp only [add_mul, mul_add, one_mul, mul_one, mul_neg, neg_mul, neg_neg, mul_assoc,
        anti_push gh, gh, inv_push gg, inv_push hh, gg, hh, neg_add]
      calc _ = -(γ a) + -(γ a) + (γ (a + 1) + -(γ (a + 1))) := by ac_rfl
        _ = _ := by rw [add_neg_cancel, add_zero]
    · simp only [sigma, sval, h0, h1, if_false, Bool.false_eq_true]
      rw [bv_comm_other hc ha hk h0 h1, mul_assoc, (bv_unitary hc hs ha).1, mul_add, mul_one]

/-- The adjoint action of `V_a*` is the inverse signed permutation, doubled. -/
theorem bv_adjoint_inv (hc : Clifford γ m) (hs : SelfAdjoint γ m) {a k : Nat} (ha : a + 1 < m)
    (hk : k < m) :
    star (bv γ a) * γ k * bv γ a = sval γ (sigmaInv a k) + sval γ (sigmaInv a k) := by
  have gg := cl_sq hc (k := a) (by omega)
  have hh := cl_sq hc ha
  have gh := cl_anti hc (k := a) (l := a + 1) (by omega) ha (by omega)
  by_cases h0 : k = a
  · subst h0
    rw [bv_star hc hs ha]
    simp only [sigmaInv, sval, if_true, bv]
    simp only [add_mul, mul_add, one_mul, mul_one, mul_neg, neg_mul, neg_neg, mul_assoc,
      anti_push gh, gh, inv_push gg, inv_push hh, gg, hh, neg_add]
    calc _ = -(γ (k + 1)) + -(γ (k + 1)) + (γ k + -(γ k)) := by ac_rfl
      _ = _ := by rw [add_neg_cancel, add_zero]
  · by_cases h1 : k = a + 1
    · subst h1
      rw [bv_star hc hs ha]
      have e : ¬ (a + 1 = a) := by omega
      simp only [sigmaInv, sval, e, if_true, if_false, Bool.false_eq_true, bv]
      simp only [add_mul, mul_add, one_mul, mul_one, mul_neg, neg_mul, neg_neg, mul_assoc,
        anti_push gh, gh, inv_push gg, inv_push hh, gg, hh, neg_add]
      calc _ = γ a + γ a + (γ (a + 1) + -(γ (a + 1))) := by ac_rfl
        _ = _ := by rw [add_neg_cancel, add_zero]
    · simp only [sigmaInv, sval, h0, h1, if_false, Bool.false_eq_true]
      have hx := comm_bilinear (x := γ k) (cl_anti hc hk (by omega) h0) (cl_anti hc hk ha h1)
      have hstar : star (bv γ a) * γ k = γ k * star (bv γ a) := by
        rw [bv_star hc hs ha, add_mul, one_mul, mul_add, mul_one, neg_mul, mul_neg, hx]
      rw [hstar, mul_assoc, (bv_unitary hc hs ha).2, mul_add, mul_one]

/-- Conjugation by `V_a` acts on signed labels through `σ_a`. -/
theorem bv_adjoint_signed (hc : Clifford γ m) (hs : SelfAdjoint γ m) {a : Nat} (ha : a + 1 < m)
    (x : Bool × Nat) (hx : x.2 < m) :
    bv γ a * sval γ x * star (bv γ a) = sval γ (sapp (sigma a) x) + sval γ (sapp (sigma a) x) := by
  obtain ⟨b, k⟩ := x
  have h := bv_adjoint hc hs ha hx
  cases b
  · simp only [sval, sapp, Bool.xor_false, Bool.false_eq_true, if_false] at h ⊢
    exact h
  · simp only [sval, sapp, Bool.xor_true, if_true] at h ⊢
    rw [mul_neg, neg_mul, h, neg_add]
    cases (sigma a k).1 <;> simp [neg_neg]

/-- A braid word of two letters acts on labels by the composite signed permutation:
`(V_a V_b) γ_k (V_a V_b)* = 4 (σ_a σ_b γ_k)`. -/
theorem bv_adjoint_pair (hc : Clifford γ m) (hs : SelfAdjoint γ m) {a b k : Nat}
    (ha : a + 1 < m) (hb : b + 1 < m) (hk : k < m) :
    bv γ a * bv γ b * γ k * star (bv γ a * bv γ b) =
      sval γ (scomp (sigma a) (sigma b) k) + sval γ (scomp (sigma a) (sigma b) k) +
        (sval γ (scomp (sigma a) (sigma b) k) + sval γ (scomp (sigma a) (sigma b) k)) := by
  have hb' := bv_adjoint hc hs hb hk
  have hbd := (sigma_bounded b m k hb hk).1
  have hy := bv_adjoint_signed hc hs ha (sigma b k) hbd
  have e : bv γ a * bv γ b * γ k * star (bv γ a * bv γ b) =
      bv γ a * ((bv γ b * γ k * star (bv γ b)) * star (bv γ a)) := by
    rw [star_mul]; simp only [mul_assoc]
  rw [e, hb', add_mul, mul_add, ← mul_assoc, hy]
  rfl

end Family
end Algebra

/-! ## D. Dense operators from Pauli strings, for every number of sites -/

/-- Dense operators on `n` qubits: `Op 0 = Z[i]`, `Op (n + 1) = M_2(Op n)` (site 0 outermost). -/
def Op : Nat → Type
  | 0 => GaussInt
  | n + 1 => Mat2 (Op n)

instance opRing : (n : Nat) → StarRingLaws (Op n)
  | 0 => gaussStarRing
  | n + 1 => @Mat2.instStarRing (Op n) (opRing n)

instance opDecEq : (n : Nat) → DecidableEq (Op n)
  | 0 => inferInstanceAs (DecidableEq GaussInt)
  | n + 1 => @WitnessedDifference.TsirelsonOperatorSOS.instDecidableEqMat2 (Op n) (opDecEq n)

section Site
variable {R : Type} [StarRingLaws R]

/-- `X^x Z^z ⊗ A`, with `Z = diag(1, -1)` and `X` the swap. -/
def siteOp (x z : Bool) (A : R) : Mat2 R :=
  if x then ⟨zero, if z then -A else A, A, zero⟩ else ⟨A, zero, zero, if z then -A else A⟩

private theorem mat_neg_a (M : Mat2 R) : (-M).a = -M.a := rfl
private theorem mat_neg_b (M : Mat2 R) : (-M).b = -M.b := rfl
private theorem mat_neg_c (M : Mat2 R) : (-M).c = -M.c := rfl
private theorem mat_neg_d (M : Mat2 R) : (-M).d = -M.d := rfl

theorem siteOp_neg (x z : Bool) (A : R) : siteOp x z (-A) = -(siteOp x z A) := by
  cases x <;> cases z <;> apply Mat2.mat2_ext <;>
    simp only [siteOp, if_true, if_false, Bool.false_eq_true] <;>
    first | rfl | exact neg_zero_eq.symm

theorem siteOp_mul (x z x' z' : Bool) (A B : R) :
    siteOp x z A * siteOp x' z' B =
      if (z && x') then -(siteOp (x ^^ x') (z ^^ z') (A * B))
      else siteOp (x ^^ x') (z ^^ z') (A * B) := by
  cases x <;> cases z <;> cases x' <;> cases z' <;> apply Mat2.mat2_ext <;>
    simp only [siteOp, if_true, if_false, Bool.false_eq_true, Bool.and_true, Bool.and_false,
      Bool.true_and, Bool.false_and, Bool.xor_true, Bool.xor_false, Bool.not_true,
      Bool.not_false, Mat2.mul_a, Mat2.mul_b, Mat2.mul_c, Mat2.mul_d] <;>
    simp only [zero_mul, mul_zero, add_zero, zero_add, neg_mul, mul_neg, neg_neg, neg_zero_eq,
      mat_neg_a, mat_neg_b, mat_neg_c, mat_neg_d]

theorem siteOp_star (x z : Bool) (A : R) :
    star (siteOp x z A) =
      if (x && z) then -(siteOp x z (star A)) else siteOp x z (star A) := by
  cases x <;> cases z <;> apply Mat2.mat2_ext <;>
    simp only [siteOp, if_true, if_false, Bool.false_eq_true, Bool.and_true, Bool.and_false,
      Bool.true_and, Bool.false_and, Mat2.star_a, Mat2.star_b, Mat2.star_c, Mat2.star_d,
      star_zero, star_neg, neg_neg, neg_zero_eq, mat_neg_a, mat_neg_b, mat_neg_c, mat_neg_d]

end Site

/-- The dense operator `i^k ⊗_j X^(x_j) Z^(z_j)` of a phase and two bit lists. -/
def emb : (n : Nat) → Fin 4 → List Bool → List Bool → Op n
  | 0, k, _, _ => unitG k
  | n + 1, k, a :: as, b :: bs => siteOp a b (emb n k as bs)
  | _ + 1, _, _, _ => zero

theorem unitG_mul : ∀ k k' : Fin 4, GaussInt.mul (unitG k) (unitG k') = unitG (k + k') := by
  decide
theorem unitG_neg : ∀ k : Fin 4, gneg (unitG k) = unitG (k + 2) := by decide
theorem unitG_conj : ∀ k : Fin 4, GaussInt.conj (unitG k) = unitG (-k) := by decide

theorem emb_neg : ∀ (n : Nat) (k : Fin 4) (x z : List Bool), x.length = n → z.length = n →
    -(emb n k x z) = emb n (k + 2) x z
  | 0, k, _, _, _, _ => unitG_neg k
  | n + 1, k, a :: as, b :: bs, hx, hz => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hx hz
      show -(siteOp a b (emb n k as bs)) = siteOp a b (emb n (k + 2) as bs)
      rw [← emb_neg n k as bs hx hz, siteOp_neg]

theorem emb_mul : ∀ (n : Nat) (k k' : Fin 4) (x z x' z' : List Bool), x.length = n →
    z.length = n → x'.length = n → z'.length = n →
    emb n k x z * emb n k' x' z' =
      emb n (k + k' + PauliStrings.sgn (dot z x')) (xorL x x') (xorL z z')
  | 0, k, k', x, z, x', z', _, hz, _, _ => by
      have : z = [] := List.eq_nil_of_length_eq_zero hz
      subst this
      show GaussInt.mul (unitG k) (unitG k') = unitG (k + k' + PauliStrings.sgn false)
      have h0 : ∀ k k' : Fin 4, k + k' + PauliStrings.sgn false = k + k' := by decide
      rw [unitG_mul, h0]
  | n + 1, k, k', a :: as, b :: bs, a' :: as', b' :: bs', hx, hz, hx', hz' => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hx hz hx' hz'
      show siteOp a b (emb n k as bs) * siteOp a' b' (emb n k' as' bs') =
        siteOp (a ^^ a') (b ^^ b') (emb n (k + k' + PauliStrings.sgn ((b && a') ^^ dot bs as'))
          (xorL as as') (xorL bs bs'))
      rw [siteOp_mul, emb_mul n k k' as bs as' bs' hx hz hx' hz']
      have hp : ∀ (u v : Bool) (k k' : Fin 4), k + k' + PauliStrings.sgn (u ^^ v) =
          (if u then k + k' + PauliStrings.sgn v + 2 else k + k' + PauliStrings.sgn v) := by
        decide
      rw [hp]
      cases (b && a')
      · rfl
      · show -(siteOp _ _ _) = _
        rw [← siteOp_neg, emb_neg n _ _ _ (length_xorL_eq hx hx') (length_xorL_eq hz hz')]
        rfl

theorem emb_star : ∀ (n : Nat) (k : Fin 4) (x z : List Bool), x.length = n → z.length = n →
    star (emb n k x z) = emb n (-k + PauliStrings.sgn (dot x z)) x z
  | 0, k, x, _, hx, _ => by
      have : x = [] := List.eq_nil_of_length_eq_zero hx
      subst this
      show GaussInt.conj (unitG k) = unitG (-k + PauliStrings.sgn false)
      have h0 : ∀ k : Fin 4, -k + PauliStrings.sgn false = -k := by decide
      rw [unitG_conj, h0]
  | n + 1, k, a :: as, b :: bs, hx, hz => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hx hz
      show star (siteOp a b (emb n k as bs)) =
        siteOp a b (emb n (-k + PauliStrings.sgn ((a && b) ^^ dot as bs)) as bs)
      rw [siteOp_star, emb_star n k as bs hx hz]
      have hp : ∀ (u v : Bool) (k : Fin 4), -k + PauliStrings.sgn (u ^^ v) =
          (if u then -k + PauliStrings.sgn v + 2 else -k + PauliStrings.sgn v) := by decide
      rw [hp]
      cases (a && b)
      · rfl
      · show -(siteOp _ _ _) = _
        rw [← siteOp_neg, emb_neg n _ _ _ hx hz]
        rfl

theorem emb_ident : ∀ n : Nat,
    emb n 0 (List.replicate n false) (List.replicate n false) = (one : Op n)
  | 0 => rfl
  | n + 1 => by
      show siteOp false false (emb n 0 (List.replicate n false) (List.replicate n false)) =
        (one : Mat2 (Op n))
      rw [emb_ident n]
      rfl

/-- The dense operator of a Pauli string. -/
def rep (n : Nat) (p : Pauli) : Op n := emb n p.phase p.x p.z

/-- `rep` is multiplicative on strings of length `n`. -/
theorem rep_mul {n : Nat} {p q : Pauli} (hp : Sized n p) (hq : Sized n q) :
    rep n (PauliStrings.mul p q) = rep n p * rep n q :=
  (emb_mul n p.phase q.phase p.x p.z q.x q.z hp.1 hp.2 hq.1 hq.2).symm

theorem rep_neg {n : Nat} {p : Pauli} (hp : Sized n p) :
    rep n (PauliStrings.neg p) = -(rep n p) :=
  (emb_neg n p.phase p.x p.z hp.1 hp.2).symm

/-- `rep` takes the string adjoint to the conjugate transpose. -/
theorem rep_adj {n : Nat} {p : Pauli} (hp : Sized n p) :
    rep n (PauliStrings.adj p) = star (rep n p) :=
  (emb_star n p.phase p.x p.z hp.1 hp.2).symm

theorem rep_ident (n : Nat) : rep n (PauliStrings.ident n) = one := emb_ident n

/-- The dense Jordan-Wigner Majorana `γ_a` on `n` modes (0-based; `γ_(2n)` is the parity). -/
def gam (n a : Nat) : Op n := rep n (jw n a)

/-- The dense Majoranas and the parity form a Clifford family of `2n + 1` members, for every
`n`: the Pauli-string relations of `CarJordanWigner.jw_clifford`, carried through `rep`. -/
theorem fock_clifford (n : Nat) : Clifford (gam n) (2 * n + 1) := by
  intro k hk l hl
  constructor
  · intro h
    subst h
    rw [gam, ← rep_mul (jw_sized n k) (jw_sized n k), jw_mul_self, rep_ident]
  · intro h
    rw [gam, gam, ← rep_mul (jw_sized n k) (jw_sized n l),
      jw_anticomm n l k (by omega) (by omega) (Ne.symm h),
      rep_neg (sized_mul (jw_sized n l) (jw_sized n k)), rep_mul (jw_sized n l) (jw_sized n k)]

theorem fock_selfAdjoint (n : Nat) : SelfAdjoint (gam n) (2 * n + 1) := by
  intro k _
  rw [gam, ← rep_adj (jw_sized n k), jw_hermitian]

theorem op_two_ne_zero : ∀ n : Nat, (one + one : Op n) ≠ zero
  | 0 => by
      show gadd ⟨1, 0⟩ ⟨1, 0⟩ ≠ ⟨0, 0⟩
      decide
  | n + 1 => by
      intro h
      exact op_two_ne_zero n (congrArg Mat2.a h)

/-! ## E. Majorana braid operators on the Fock carrier, for every number of modes -/

/-- For every `n` and `a + 1 < 2n`: `V_a V_a* = V_a* V_a = 2`, `V_a² = 2 γ_(a+1) γ_a`,
`V_a⁴ = -4`, and `V_a` commutes with the parity `γ_(2n) = Z^n`. -/
theorem fock_braid_unitary (n a : Nat) (ha : a + 1 < 2 * n) :
    bv (gam n) a * star (bv (gam n) a) = one + one ∧
    star (bv (gam n) a) * bv (gam n) a = one + one ∧
    bv (gam n) a * bv (gam n) a = gam n (a + 1) * gam n a + gam n (a + 1) * gam n a ∧
    bv (gam n) a * bv (gam n) a * (bv (gam n) a * bv (gam n) a) = -(one + one + (one + one)) ∧
    bv (gam n) a * gam n (2 * n) = gam n (2 * n) * bv (gam n) a :=
  ⟨(bv_unitary (fock_clifford n) (fock_selfAdjoint n) (by omega)).1,
   (bv_unitary (fock_clifford n) (fock_selfAdjoint n) (by omega)).2,
   bv_sq (fock_clifford n) (by omega), bv_fourth (fock_clifford n) (by omega),
   bv_comm_other (fock_clifford n) (by omega) (by omega) (by omega) (by omega)⟩

/-- For every `n` and `a + 2 < 2n`: the Artin relation holds and the two operators do not
commute. -/
theorem fock_artin (n a : Nat) (ha : a + 2 < 2 * n) :
    bv (gam n) a * bv (gam n) (a + 1) * bv (gam n) a =
      bv (gam n) (a + 1) * bv (gam n) a * bv (gam n) (a + 1) ∧
    bv (gam n) a * bv (gam n) (a + 1) ≠ bv (gam n) (a + 1) * bv (gam n) a :=
  ⟨bv_artin (fock_clifford n) (by omega),
   bv_adjacent_noncomm (fock_clifford n) (op_two_ne_zero n) (by omega)⟩

theorem fock_far (n a b : Nat) (hab : a + 1 < b) (hb : b + 1 < 2 * n) :
    bv (gam n) a * bv (gam n) b = bv (gam n) b * bv (gam n) a :=
  bv_far (fock_clifford n) hab (by omega)

/-- For every `n`, `a + 1 < 2n` and `k < 2n`: the Fock adjoint actions of `V_a` and `V_a*`
are the signed permutations `σ_a` and `σ_a⁻¹`, doubled. -/
theorem fock_adjoint (n a k : Nat) (ha : a + 1 < 2 * n) (hk : k < 2 * n) :
    bv (gam n) a * gam n k * star (bv (gam n) a) =
      sval (gam n) (sigma a k) + sval (gam n) (sigma a k) ∧
    star (bv (gam n) a) * gam n k * bv (gam n) a =
      sval (gam n) (sigmaInv a k) + sval (gam n) (sigmaInv a k) :=
  ⟨bv_adjoint (fock_clifford n) (fock_selfAdjoint n) (by omega) (by omega),
   bv_adjoint_inv (fock_clifford n) (fock_selfAdjoint n) (by omega) (by omega)⟩

/-- On the Fock carrier, two-letter braid words act by the composite signed permutation. -/
theorem fock_adjoint_pair (n a b k : Nat) (ha : a + 1 < 2 * n) (hb : b + 1 < 2 * n)
    (hk : k < 2 * n) :
    bv (gam n) a * bv (gam n) b * gam n k * star (bv (gam n) a * bv (gam n) b) =
      sval (gam n) (scomp (sigma a) (sigma b) k) + sval (gam n) (scomp (sigma a) (sigma b) k) +
        (sval (gam n) (scomp (sigma a) (sigma b) k) +
          sval (gam n) (scomp (sigma a) (sigma b) k)) :=
  bv_adjoint_pair (fock_clifford n) (fock_selfAdjoint n) (by omega) (by omega) (by omega)

/-! ## F. The Kitaev chain at the sweet spot -/

section Kitaev
variable {R : Type} [StarRingLaws R]

/-- The bond sum `Σ_(j < L-1) γ_(2j+1) γ_(2j+2)` (0-based labels). -/
def bonds (γ : Nat → R) (L : Nat) : R :=
  (List.range (L - 1)).foldr (fun j acc => γ (2 * j + 1) * γ (2 * j + 2) + acc) zero

/-- The sweet-spot chain `H = s Σ_j γ_(2j+1) γ_(2j+2)`; on the Fock carrier `s = i`. -/
def kit (γ : Nat → R) (s : R) (L : Nat) : R := s * bonds γ L

theorem foldr_comm (x : R) (f : Nat → R) :
    ∀ l : List Nat, (∀ j ∈ l, x * f j = f j * x) →
      x * l.foldr (fun j acc => f j + acc) zero = l.foldr (fun j acc => f j + acc) zero * x
  | [], _ => by rw [List.foldr_nil, mul_zero, zero_mul]
  | j :: l, h => by
      rw [List.foldr_cons]
      exact comm_add (h j (List.mem_cons_self ..)) (foldr_comm x f l
        (fun i hi => h i (List.mem_cons_of_mem j hi)))

theorem foldr_star (f : Nat → R) :
    ∀ l : List Nat, (∀ j ∈ l, star (f j) = -(f j)) →
      star (l.foldr (fun j acc => f j + acc) zero) = -(l.foldr (fun j acc => f j + acc) zero)
  | [], _ => by rw [List.foldr_nil, star_zero, neg_zero_eq]
  | j :: l, h => by
      rw [List.foldr_cons, star_add, h j (List.mem_cons_self ..),
        foldr_star f l (fun i hi => h i (List.mem_cons_of_mem j hi)), neg_add]

/-- At the sweet spot, for every chain length `L ≥ 1`: `H` is self-adjoint and commutes with
`γ_c` for `c = 0` (the left end), `c = 2L - 1` (the right end) and `c = 2L` (the parity), in
any ring with involution where the labels form a self-adjoint Clifford family of `2L + 1`
members and `s` is an anti-self-adjoint scalar commuting with them. -/
theorem kitaev_sweet_spot {γ : Nat → R} {s : R} {L : Nat} (hc : Clifford γ (2 * L + 1))
    (hs : SelfAdjoint γ (2 * L + 1)) (hsc : ∀ k, k < 2 * L + 1 → s * γ k = γ k * s)
    (hss : star s = -s) :
    star (kit γ s L) = kit γ s L ∧
    ∀ c, c < 2 * L + 1 → (c = 0 ∨ 2 * L - 1 ≤ c) → kit γ s L * γ c = γ c * kit γ s L := by
  have hmem : ∀ j ∈ List.range (L - 1), 2 * j + 2 < 2 * L + 1 := by
    intro j hj; have := List.mem_range.mp hj; omega
  have hsB : s * bonds γ L = bonds γ L * s :=
    foldr_comm s _ _ (fun j hj => comm_mul (hsc _ (by have := hmem j hj; omega))
      (hsc _ (hmem j hj)))
  constructor
  · have hB : star (bonds γ L) = -(bonds γ L) :=
      foldr_star _ _ (fun j hj => by
        rw [star_mul, hs _ (hmem j hj), hs _ (by have := hmem j hj; omega)]
        exact cl_anti hc (hmem j hj) (by have := hmem j hj; omega) (by omega))
    rw [kit, star_mul, hB, hss, neg_mul, mul_neg, neg_neg, ← hsB]
  · intro c hc1 hc2
    have hcB : γ c * bonds γ L = bonds γ L * γ c :=
      foldr_comm (γ c) _ _ (fun j hj => by
        have := List.mem_range.mp hj
        exact comm_bilinear (cl_anti hc hc1 (hmem j hj) (by omega))
          (cl_anti hc hc1 (by omega) (by omega)))
    rw [kit, mul_assoc, ← hcB, ← mul_assoc, hsc c hc1, mul_assoc]

end Kitaev

/-- The scalar `i` on `n` sites, as the string `i · I`. -/
def iString (n : Nat) : Pauli := ⟨1, List.replicate n false, List.replicate n false⟩

/-- The dense scalar `i`. -/
def iI (n : Nat) : Op n := rep n (iString n)

theorem iI_comm (n k : Nat) : iI n * gam n k = gam n k * iI n := by
  have hs : Sized n (iString n) := by simp [Sized, iString]
  have hsym : PauliStrings.symp (jw n k) (iString n) = false := by
    simp only [PauliStrings.symp, iString, PauliStrings.dot_zero_right, Bool.xor_self]
  rw [iI, gam, ← rep_mul hs (jw_sized n k), ← rep_mul (jw_sized n k) hs,
    PauliStrings.commute_of_symp_false hsym]

theorem iI_star (n : Nat) : star (iI n) = -(iI n) := by
  have hs : Sized n (iString n) := by simp [Sized, iString]
  rw [iI, ← rep_adj hs, ← rep_neg hs]
  congr 1
  simp only [PauliStrings.adj, PauliStrings.neg, iString, PauliStrings.dot_zero_left]
  rfl

/-- The sweet-spot Kitaev chain on the Fock carrier of `L` modes: `H = i Σ_j γ_(2j+1) γ_(2j+2)`
(1-based: `i Σ_(j=1)^(L-1) γ_(2j) γ_(2j+1)`) is self-adjoint and commutes with the end
Majoranas and the parity, for every `L`. -/
theorem fock_kitaev (L : Nat) :
    star (kit (gam L) (iI L) L) = kit (gam L) (iI L) L ∧
    kit (gam L) (iI L) L * gam L 0 = gam L 0 * kit (gam L) (iI L) L ∧
    kit (gam L) (iI L) L * gam L (2 * L - 1) = gam L (2 * L - 1) * kit (gam L) (iI L) L ∧
    kit (gam L) (iI L) L * gam L (2 * L) = gam L (2 * L) * kit (gam L) (iI L) L := by
  have h := kitaev_sweet_spot (fock_clifford L) (fock_selfAdjoint L)
    (fun k _ => iI_comm L k) (iI_star L)
  refine ⟨h.1, h.2 0 (by omega) (Or.inl rfl), ?_, h.2 (2 * L) (by omega) (Or.inr (by omega))⟩
  by_cases hL : L = 0
  · subst hL
    exact h.2 0 (by omega) (Or.inl rfl)
  · exact h.2 (2 * L - 1) (by omega) (Or.inr (Nat.le_refl _))

/-! ## G. Closed exploration: the braid image on three labels has 24 elements -/

/-- A signed map on labels `0, ..., m - 1` as its table of images. -/
abbrev STab := List (Bool × Nat)

def tab (m : Nat) (f : SMap) : STab := (List.range m).map f

/-- Table product: the image of `A` followed by `B`. -/
def tmul (A B : STab) : STab :=
  A.map (fun s => ((B.getD s.2 (false, 0)).1 ^^ s.1, (B.getD s.2 (false, 0)).2))

/-- Tables multiply as the maps compose: `tab (g ∘ f) = tab f · tab g` when `f` keeps the
labels below `m`. -/
theorem tab_scomp (m : Nat) (f g : SMap) (hf : ∀ k, k < m → (f k).2 < m) :
    tab m (scomp g f) = tmul (tab m f) (tab m g) := by
  simp only [tab, tmul, List.map_map]
  apply List.map_congr_left
  intro k hk
  have hk' := hf k (List.mem_range.mp hk)
  simp only [Function.comp, scomp, sapp, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hk', Option.map_some, Option.getD_some]

def tone : STab := tab 3 sid
def s0 : STab := tab 3 (sigma 0)
def s1 : STab := tab 3 (sigma 1)

/-- The 24 tables reached from the identity by right multiplication with `s0`, `s1`. -/
def imageTables : List STab :=
  [[(false, 0), (false, 1), (false, 2)], [(false, 1), (true, 0), (false, 2)],
   [(false, 0), (false, 2), (true, 1)], [(true, 0), (true, 1), (false, 2)],
   [(false, 2), (true, 0), (true, 1)], [(false, 1), (false, 2), (false, 0)],
   [(false, 0), (true, 1), (true, 2)], [(true, 1), (false, 0), (false, 2)],
   [(true, 0), (true, 2), (true, 1)], [(false, 2), (true, 1), (false, 0)],
   [(true, 1), (true, 0), (true, 2)], [(true, 0), (false, 2), (false, 1)],
   [(false, 1), (false, 0), (true, 2)], [(false, 0), (true, 2), (false, 1)],
   [(true, 2), (false, 0), (true, 1)], [(true, 1), (true, 2), (false, 0)],
   [(true, 0), (false, 1), (true, 2)], [(false, 2), (false, 0), (false, 1)],
   [(true, 2), (true, 0), (false, 1)], [(true, 1), (false, 2), (true, 0)],
   [(false, 1), (true, 2), (true, 0)], [(true, 2), (false, 1), (false, 0)],
   [(false, 2), (false, 1), (true, 0)], [(true, 2), (true, 1), (true, 0)]]

/-- One generator word for each table, in the order of `imageTables`. -/
def imageWords : List (List STab) :=
  [[], [s0], [s1], [s0, s0], [s0, s1], [s1, s0], [s1, s1], [s0, s0, s0], [s0, s0, s1],
   [s0, s1, s0], [s0, s1, s1], [s1, s0, s0], [s1, s1, s0], [s1, s1, s1], [s0, s0, s0, s1],
   [s0, s0, s1, s0], [s0, s0, s1, s1], [s0, s1, s0, s0], [s0, s1, s1, s1], [s1, s0, s0, s0],
   [s1, s1, s1, s0], [s0, s0, s0, s1, s0], [s0, s1, s0, s0, s0], [s0, s1, s1, s1, s0]]

/-- All 48 signed permutations of three labels. -/
def signedTables3 : List STab :=
  [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]].flatMap fun p =>
    [false, true].flatMap fun a => [false, true].flatMap fun b => [false, true].map fun c =>
      [(a, p.getD 0 0), (b, p.getD 1 0), (c, p.getD 2 0)]

/-- Number of inversions of the label list. -/
def inversions : List Nat → Nat
  | [] => 0
  | x :: xs => (xs.filter (fun y => decide (y < x))).length + inversions xs

/-- Determinant `+1`: an even number of negative signs plus inversions. -/
def evenDet (t : STab) : Bool :=
  ((t.filter (fun s => s.1)).length + inversions (t.map Prod.snd)) % 2 == 0

theorem image_census :
    s0 = [(false, 1), (true, 0), (false, 2)] ∧ s1 = [(false, 0), (false, 2), (true, 1)] ∧
    imageTables.length = 24 ∧ imageTables.Nodup ∧ signedTables3.length = 48 ∧
    signedTables3.Nodup ∧ (∀ t ∈ signedTables3, evenDet t = true ↔ t ∈ imageTables) ∧
    (∀ t ∈ imageTables, t ∈ signedTables3) := by decide

theorem image_words :
    imageWords.map (run tmul tone) = imageTables ∧ ∀ w ∈ imageWords, ∀ a ∈ w, a ∈ [s0, s1] := by
  decide

theorem image_closed :
    tone ∈ imageTables ∧ ∀ x ∈ imageTables, ∀ a ∈ [s0, s1], tmul x a ∈ imageTables := by
  decide

theorem image_sound : ∀ x ∈ imageTables, Reachable tmul tone [s0, s1] x := by
  intro x hx
  rw [← image_words.1] at hx
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
  exact ⟨w, image_words.2 w hw, rfl⟩

/-- The braid generators `σ_0`, `σ_1` on three Majorana labels generate exactly the 24 signed
permutations of determinant `+1` (closed exploration is exact by `closed_exploration_exact`). -/
theorem braid_image_three (t : STab) :
    Reachable tmul tone [s0, s1] t ↔ (t ∈ signedTables3 ∧ evenDet t = true) := by
  rw [← closed_exploration_exact tmul tone [s0, s1] imageTables image_closed.1 image_closed.2
    image_sound t]
  constructor
  · intro h
    have hs := image_census.2.2.2.2.2.2.2 t h
    exact ⟨hs, (image_census.2.2.2.2.2.2.1 t hs).2 h⟩
  · intro h
    exact (image_census.2.2.2.2.2.2.1 t h.1).1 h.2

/-! ## H. The even sector of two modes: the Ising braid matrices -/

/-- The even-parity block (basis `|00⟩`, `|11⟩`) of a two-mode operator. -/
def evenBlock (X : Op 2) : Op 1 :=
  let Y : Mat2 (Mat2 GaussInt) := X
  (⟨Y.a.a, Y.b.b, Y.c.c, Y.d.d⟩ : Mat2 GaussInt)

/-- The eight entries between the parity sectors vanish. -/
def CrossFree (X : Op 2) : Prop :=
  let X : Mat2 (Mat2 GaussInt) := X
  X.a.b = ⟨0, 0⟩ ∧ X.b.a = ⟨0, 0⟩ ∧ X.c.d = ⟨0, 0⟩ ∧ X.d.c = ⟨0, 0⟩ ∧
  X.a.c = ⟨0, 0⟩ ∧ X.b.d = ⟨0, 0⟩ ∧ X.c.a = ⟨0, 0⟩ ∧ X.d.b = ⟨0, 0⟩

instance (X : Op 2) : Decidable (CrossFree X) := by
  unfold CrossFree; infer_instance

/-- `R = diag(1, i)`, the integer Hadamard `H = [[1, 1], [1, -1]]`, scalars. -/
def isingR : Op 1 := ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩⟩
def hadamard : Op 1 := ⟨⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨-1, 0⟩⟩
def scal (c : GaussInt) : Op 1 := ⟨c, ⟨0, 0⟩, ⟨0, 0⟩, c⟩

/-- On the even sector of two modes, `V_1 = V_3 = (1 - i) R` and `2 V_2 = (1 - i) H R H`, so
`U_a = ((1 + i)/2) V_a` restricts to `R`, `F R F = (1/2) H R H`, `R`; the braid operators have
no entries between the parity sectors. -/
theorem ising_even_sector :
    evenBlock (bv (gam 2) 0) = scal ⟨1, -1⟩ * isingR ∧
    (one + one) * evenBlock (bv (gam 2) 1) = scal ⟨1, -1⟩ * (hadamard * isingR * hadamard) ∧
    evenBlock (bv (gam 2) 2) = evenBlock (bv (gam 2) 0) ∧
    CrossFree (bv (gam 2) 0) ∧ CrossFree (bv (gam 2) 1) ∧ CrossFree (bv (gam 2) 2) := by
  decide

/-- The Ising braid relation `R (F R F) R = (F R F) R (F R F)`, cleared of the `1/2` in
`F R F = (1/2) K`, `K = H R H`: `2 R K R = K R K`; also `H² = 2`. -/
theorem ising_braid :
    (one + one) * (isingR * (hadamard * isingR * hadamard) * isingR) =
      hadamard * isingR * hadamard * isingR * (hadamard * isingR * hadamard) ∧
    hadamard * hadamard = one + one := by decide

/-! ## I. The two-Majorana base case -/

/-- `γ₁ = Z`, `γ₂ = X` on one qubit and `B = 1 + γ₁ γ₂` (the source's `√2 B`):
`γ₁γ₂` squares to `-1`, `B² = 2 γ₁ γ₂`, `B γ₁ = -γ₂ B`, `B B* = 2`, `B γ₁ B* = -2 γ₂`,
`B γ₂ B* = 2 γ₁`. -/
theorem two_majorana_braid :
    let g1 : Op 1 := rep 1 ⟨0, [false], [true]⟩
    let g2 : Op 1 := rep 1 ⟨0, [true], [false]⟩
    let B : Op 1 := one + g1 * g2
    g1 * g1 = one ∧ g2 * g2 = one ∧ g1 * g2 = -(g2 * g1) ∧ g1 * g2 * (g1 * g2) = -one ∧
    B * B = g1 * g2 + g1 * g2 ∧ B * g1 = -(g2 * B) ∧ B * star B = one + one ∧
    B * g1 * star B = -(g2 + g2) ∧ B * g2 * star B = g1 + g1 := by decide

/-! ## J. Dense fixtures of the sweet-spot chain for two and three modes -/

/-- Two modes: `H = i γ₂ γ₃` (1-based) squares to `1`, and the two inner Majoranas do not
commute with it. -/
theorem kitaev_two_modes :
    kit (gam 2) (iI 2) 2 * kit (gam 2) (iI 2) 2 = one ∧
    kit (gam 2) (iI 2) 2 * gam 2 1 ≠ gam 2 1 * kit (gam 2) (iI 2) 2 ∧
    kit (gam 2) (iI 2) 2 * gam 2 2 ≠ gam 2 2 * kit (gam 2) (iI 2) 2 := by decide

/-- Three modes: `H = i (γ₂ γ₃ + γ₄ γ₅)` (1-based) satisfies `H³ = 4 H` and `H ≠ 0`, and the
four inner Majoranas do not commute with it. -/
theorem kitaev_three_modes :
    kit (gam 3) (iI 3) 3 * (kit (gam 3) (iI 3) 3 * kit (gam 3) (iI 3) 3) =
      kit (gam 3) (iI 3) 3 + kit (gam 3) (iI 3) 3 +
        (kit (gam 3) (iI 3) 3 + kit (gam 3) (iI 3) 3) ∧
    kit (gam 3) (iI 3) 3 ≠ zero ∧
    (∀ k ∈ [1, 2, 3, 4], kit (gam 3) (iI 3) 3 * gam 3 k ≠ gam 3 k * kit (gam 3) (iI 3) 3) := by
  decide +kernel

end WitnessedDifference.MajoranaBraidKitaev

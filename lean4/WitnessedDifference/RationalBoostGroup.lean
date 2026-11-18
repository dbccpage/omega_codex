import WitnessedDifference.RationalLorentzBoost

/-!
# Rational boosts form a group, labelled by the Doppler factor

DER-12600 (Milestone 6, sub-derivation 1). DER-9708 shows that a rational boost with
supplied `a² - b² = 1` keeps `t² - x²`. Here the boosts themselves are the object:

* composing two boosts is the boost with coefficients `(ac + bd, ad + bc)`;
* that pair is again normalized, the composition is commutative, `(1, 0)` is the identity
  and `(a, -b)` undoes `(a, b)`;
* the Doppler factor `k = a + b` multiplies under composition, and `a - b = k⁻¹`;
* every nonzero rational `k` gives exactly one normalized pair, namely
  `((k + k⁻¹)/2, (k - k⁻¹)/2)`; so the normalized rational boosts are the multiplicative
  group of nonzero rationals, and the composition law is multiplication of `k`;
* positive `k` gives positive `a` (time direction kept), and positive `k` are closed under
  product.

Terms (kept, not derived here): the interval `t² - x²` with `c = 1`, the rational
coefficient host, and the boost form `(at - bx, ax - bt)` are supplied as in DER-9708.
Nothing here derives the interval, the clock law or the value of `c`.
-/

namespace WitnessedDifference.RationalBoostGroup

open WitnessedDifference.FiniteHermitianization
open WitnessedDifference.RationalLorentzBoost

/-- The supplied normalization of boost coefficients. -/
def Normalized (a b : Q) : Prop := a * a - b * b = 1

/-- Coefficients of the composite boost: first `(c, d)`, then `(a, b)`. -/
def compose (a b c d : Q) : Q × Q := (a * c + b * d, a * d + b * c)

/-- Composing two boosts is the boost with the composed coefficients. -/
theorem boost_comp (a b c d t x : Q) :
    boost a b (boost c d t x).1 (boost c d t x).2 =
      boost (compose a b c d).1 (compose a b c d).2 t x := by
  simp only [boost, compose, Prod.mk.injEq]
  constructor <;> rat_ring

/-- The normalization factor multiplies under composition. -/
theorem compose_norm (a b c d : Q) :
    (compose a b c d).1 * (compose a b c d).1 - (compose a b c d).2 * (compose a b c d).2 =
      (a * a - b * b) * (c * c - d * d) := by
  simp only [compose]
  rat_ring

/-- Normalized boosts are closed under composition. -/
theorem normalized_compose {a b c d : Q} (hab : Normalized a b) (hcd : Normalized c d) :
    Normalized (compose a b c d).1 (compose a b c d).2 := by
  unfold Normalized at *
  rw [compose_norm, hab, hcd, Q.one_mul]

/-- Composition of boost coefficients is commutative. -/
theorem compose_comm (a b c d : Q) : compose a b c d = compose c d a b := by
  simp only [compose, Prod.mk.injEq]
  constructor <;> rat_ring

/-- Composition of boost coefficients is associative. -/
theorem compose_assoc (a b c d e f : Q) :
    compose (compose a b c d).1 (compose a b c d).2 e f =
      compose a b (compose c d e f).1 (compose c d e f).2 := by
  simp only [compose, Prod.mk.injEq]
  constructor <;> rat_ring

/-- `(1, 0)` is normalized and is the identity map. -/
theorem identity_normalized : Normalized 1 0 := by
  unfold Normalized
  rat_ring

theorem boost_identity (t x : Q) : boost 1 0 t x = (t, x) := by
  simp only [boost, Prod.mk.injEq]
  constructor <;> rat_ring

theorem compose_identity (a b : Q) : compose a b 1 0 = (a, b) := by
  simp only [compose, Prod.mk.injEq]
  constructor <;> rat_ring

/-- `(a, -b)` is normalized whenever `(a, b)` is. -/
theorem inverse_normalized {a b : Q} (h : Normalized a b) : Normalized a (-b) := by
  unfold Normalized at *
  rw [← h]
  rat_ring

/-- `(a, -b)` composed with `(a, b)` is the identity pair; the normalization is used. -/
theorem compose_inverse {a b : Q} (h : Normalized a b) : compose a (-b) a b = (1, 0) := by
  simp only [compose, Prod.mk.injEq]
  constructor
  · unfold Normalized at h
    rw [← h]
    rat_ring
  · rat_ring

/-- The inverse boost undoes the boost on every displacement. -/
theorem boost_inverse {a b : Q} (h : Normalized a b) (t x : Q) :
    boost a (-b) (boost a b t x).1 (boost a b t x).2 = (t, x) := by
  rw [boost_comp, compose_inverse h, boost_identity]

/-! ## The Doppler factor -/

/-- The Doppler factor of a boost. -/
def doppler (a b : Q) : Q := a + b

/-- Doppler factors multiply under composition. -/
theorem doppler_compose (a b c d : Q) :
    doppler (compose a b c d).1 (compose a b c d).2 = doppler a b * doppler c d := by
  simp only [doppler, compose]
  rat_ring

theorem doppler_mul_conjugate (a b : Q) : (a + b) * (a - b) = a * a - b * b := by
  rat_ring

/-- A normalized pair has `k (a - b) = 1`. -/
theorem doppler_times_conjugate {a b : Q} (h : Normalized a b) :
    doppler a b * (a - b) = 1 := by
  unfold doppler
  rw [doppler_mul_conjugate]
  exact h

/-- The Doppler factor of a normalized pair is nonzero. -/
theorem doppler_ne_zero {a b : Q} (h : Normalized a b) : doppler a b ≠ 0 := by
  intro hk
  have h1 := doppler_times_conjugate h
  rw [hk, Q.zero_mul] at h1
  exact absurd h1 (by decide)

/-- For a normalized pair, `a - b` is the inverse of the Doppler factor. -/
theorem conjugate_eq_inv {a b : Q} (h : Normalized a b) : a - b = (doppler a b)⁻¹ := by
  have hk := doppler_ne_zero h
  calc a - b = ((doppler a b)⁻¹ * doppler a b) * (a - b) := by
        rw [Q.inv_mul_cancel _ hk, Q.one_mul]
    _ = (doppler a b)⁻¹ * (doppler a b * (a - b)) := by rw [Q.mul_assoc]
    _ = (doppler a b)⁻¹ := by rw [doppler_times_conjugate h, Q.mul_one]

theorem two_ne_zero : (2 : Q) ≠ 0 := by decide

/-- The pair built from a nonzero rational `k`. -/
def fromDoppler (k : Q) : Q × Q := ((k + k⁻¹) / 2, (k - k⁻¹) / 2)

theorem fromDoppler_sum (k : Q) : (fromDoppler k).1 + (fromDoppler k).2 = k := by
  simp only [fromDoppler]
  rw [Q.add_div, Q.div_eq_iff two_ne_zero]
  rat_ring

theorem fromDoppler_diff (k : Q) : (fromDoppler k).1 - (fromDoppler k).2 = k⁻¹ := by
  simp only [fromDoppler]
  rw [Q.sub_div, Q.div_eq_iff two_ne_zero]
  rat_ring

/-- Every nonzero rational is the Doppler factor of a normalized pair. -/
theorem fromDoppler_normalized {k : Q} (hk : k ≠ 0) :
    Normalized (fromDoppler k).1 (fromDoppler k).2 := by
  unfold Normalized
  rw [← doppler_mul_conjugate, fromDoppler_sum, fromDoppler_diff, Q.mul_inv_cancel _ hk]

theorem fromDoppler_doppler (k : Q) : doppler (fromDoppler k).1 (fromDoppler k).2 = k :=
  fromDoppler_sum k

/-- A normalized pair is recovered from its Doppler factor: the label is faithful. -/
theorem eq_fromDoppler {a b : Q} (h : Normalized a b) : (a, b) = fromDoppler (doppler a b) := by
  have hsum : (a + b) + (a - b) = a * 2 := by rat_ring
  have hdiff : (a + b) - (a - b) = b * 2 := by rat_ring
  have hinv := conjugate_eq_inv h
  simp only [fromDoppler, Prod.mk.injEq]
  constructor
  · rw [Q.eq_div_iff two_ne_zero, ← hinv]
    exact hsum.symm
  · rw [Q.eq_div_iff two_ne_zero, ← hinv]
    exact hdiff.symm

/-- Two normalized pairs with the same Doppler factor are equal. -/
theorem doppler_injective {a b c d : Q} (hab : Normalized a b) (hcd : Normalized c d)
    (heq : doppler a b = doppler c d) : (a, b) = (c, d) := by
  rw [eq_fromDoppler hab, eq_fromDoppler hcd, heq]

/-! ## Time direction -/

theorem add_pos {a b : Q} (ha : 0 < a) (hb : 0 < b) : 0 < a + b := by
  induction a using Quotient.ind with
  | _ a =>
    induction b using Quotient.ind with
    | _ b =>
      change 0 * a.den < a.num * 1 at ha
      change 0 * b.den < b.num * 1 at hb
      change 0 * (a.den * b.den) < (a.num * b.den + b.num * a.den) * 1
      have had := a.den_pos
      have hbd := b.den_pos
      have h1 : 0 < a.num * b.den := Int.mul_pos (by omega) hbd
      have h2 : 0 < b.num * a.den := Int.mul_pos (by omega) had
      have h0 : 0 * (a.den * b.den) = 0 := Int.zero_mul _
      omega

/-- A positive Doppler factor gives a positive time coefficient `a`. -/
theorem fromDoppler_time_positive {k : Q} (hk : 0 < k) : 0 < (fromDoppler k).1 := by
  simp only [fromDoppler]
  rw [Q.div_def]
  exact Q.mul_pos (add_pos hk (Q.inv_pos.mpr hk)) (Q.inv_pos.mpr (by decide))

/-- Positive Doppler factors are closed under composition. -/
theorem doppler_compose_pos {a b c d : Q} (hab : 0 < doppler a b) (hcd : 0 < doppler c d) :
    0 < doppler (compose a b c d).1 (compose a b c d).2 := by
  rw [doppler_compose]
  exact Q.mul_pos hab hcd

/-- The 3/5 boost of DER-9708 has Doppler factor 2. -/
theorem three_fifths_doppler : doppler (5 / 4) (3 / 4) = 2 := by decide +kernel

/-- Composing the 3/5 boost with itself gives Doppler factor 4, i.e. speed 15/17. -/
theorem three_fifths_twice :
    compose (5 / 4) (3 / 4) (5 / 4) (3 / 4) = (17 / 8, 15 / 8) := by decide +kernel

#print axioms boost_comp
#print axioms normalized_compose
#print axioms compose_assoc
#print axioms boost_inverse
#print axioms doppler_compose
#print axioms conjugate_eq_inv
#print axioms fromDoppler_normalized
#print axioms eq_fromDoppler
#print axioms doppler_injective
#print axioms fromDoppler_time_positive
#print axioms doppler_compose_pos
#print axioms three_fifths_twice

end WitnessedDifference.RationalBoostGroup

import Gln.GaussianModel.Foundations.SlidingFunctions.EllipticCurves.Kernel
import Gln.GaussianModel.Foundations.Motives.EllipticExample.Hasse

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Elliptic
open Polynomial WeierstrassCurve Affine Motives.Example

variable {k : Type*} [Field k]

theorem exists_powerSum (W : Affine k) (n : ℕ) :
    ∃ s : k[X], 2 * s.natDegree ≤ 3 * n ∧ ∀ {x y}, W.Equation x y → s.eval x = y ^ n + W.negY x y ^ n := by
  obtain ⟨h, dh, eh⟩ : ∃ h : k[X], h.natDegree ≤ 1 ∧ ∀ x, h.eval x = -W.a₁ * x - W.a₃ := ⟨C (-W.a₁) * X - C W.a₃, by compute_degree, by simp⟩
  obtain ⟨g, dg, eg⟩ : ∃ g : k[X], g.natDegree ≤ 3 ∧ ∀ x, g.eval x = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ :=
    ⟨X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆, by compute_degree, by simp⟩
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨C 2, by simp, fun _ => by norm_num⟩
  | one => exact ⟨h, by omega, fun _ => by rw [eh, negY]; ring⟩
  | more n hs ht =>
    obtain ⟨s, ds, es⟩ := hs
    obtain ⟨t, dt, et⟩ := ht
    refine ⟨h * t + g * s, ?_, fun {x y} e => ?_⟩
    · have := natDegree_add_le_of_le (natDegree_mul_le (p := h) (q := t)) (natDegree_mul_le (p := g) (q := s))
      omega
    have : -W.a₁ * x - W.a₃ = y + W.negY x y := by rw [negY]; ring
    rw [eval_add, eval_mul, eval_mul, es e, et e, eh, eg, this, ← (equation_iff ..).1 e,
      show y ^ 2 + W.a₁ * x * y + W.a₃ * y = -(y * W.negY x y) by rw [negY]; ring]
    ring

section Law
variable {W : Affine k} {x₁ y₁ x₂ y₂ A B G u v : k} (h₁ : W.Nonsingular x₁ y₁) (h₂ : W.Nonsingular x₂ y₂)
  (hA : A = (x₁ * x₂) ^ 2 - W.b₄ * (x₁ * x₂) - W.b₆ * (x₁ + x₂) - W.b₈)
  (hB : B = 2 * (x₁ + x₂) * (x₁ * x₂) + W.b₂ * (x₁ * x₂) + W.b₄ * (x₁ + x₂) + W.b₆)
  (hG : G = (x₁ + x₂ + 2 * W.a₂) * (x₁ * x₂) + W.a₄ * (x₁ + x₂) + 2 * W.a₆ + (y₁ * y₂ + W.negY x₁ y₁ * W.negY x₂ y₂))
include h₁ h₂ hA hB hG

theorem sub_det : G * (B - G) = A * (x₁ - x₂) ^ 2 := by
  have e₁ := (equation_iff ..).1 h₁.1
  have e₂ := (equation_iff ..).1 h₂.1
  subst hA hB hG
  simp only [negY, b₂, b₄, b₆, b₈]
  linear_combination -(2 * y₂ + W.a₁ * x₂ + W.a₃) ^ 2 * e₁ -
    ((W.a₁ * x₁ + W.a₃) ^ 2 + 4 * (x₁ ^ 3 + W.a₂ * x₁ ^ 2 + W.a₄ * x₁ + W.a₆)) * e₂

theorem sub_law [DecidableEq k] (h : u ≠ 0 ∨ v ≠ 0) (e₁ : u * (x₁ - x₂) ^ 2 = v * G) (e₂ : u * (B - G) = v * A) :
    ∃ t ≠ 0, u = t * (Point.some _ _ h₁ - .some _ _ h₂).xRep 0 ∧ v = t * (Point.some _ _ h₁ - .some _ _ h₂).xRep 1 := by
  suffices u * (Point.some _ _ h₁ - .some _ _ h₂).xRep 1 = v * (Point.some _ _ h₁ - .some _ _ h₂).xRep 0 by
    generalize Point.some _ _ h₁ - .some _ _ h₂ = P at this
    clear * - this h
    cases P <;> simp [← Point.zero_def] at this ⊢ <;> grind
  have g₁ := (equation_iff ..).1 h₁.1
  obtain rfl | hx := eq_or_ne x₁ x₂
  · obtain rfl | hy := eq_or_ne y₁ y₂
    · rw [sub_self]
      suffices v = 0 by simp [this]
      obtain rfl : G = B := by rw [hG, hB, negY, b₂, b₄, b₆]; linear_combination 2 * g₁
      rcases den_duplication_ne_zero_or_num_duplication_ne_zero h₁ with g | g <;> apply mul_left_cancel₀ g
      · linear_combination -v * hB - e₁
      · linear_combination -v * hA - e₂
    obtain rfl := (Y_eq_of_X_eq h₂.1 h₁.1 rfl).resolve_left hy.symm
    rw [← Point.neg_some h₁, sub_neg_eq_add, Point.xRep_add_self_of_Y_ne h₁ hy]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [mul_div_assoc', eq_div_iff ((den_duplication_eq_zero_iff h₁.1).not.2 hy)]
    obtain rfl : G = 0 := by simp only [hG, negY]; linear_combination -2 * g₁
    linear_combination e₂ - u * hB + v * hA
  rw [Point.xRep_sub_of_X_ne h₁ h₂ hx]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [mul_div_assoc', eq_div_iff (pow_ne_zero _ (sub_ne_zero.2 hx))]
  simp only [hG, negY] at e₁
  linear_combination e₁ - v * g₁ - v * (equation_iff ..).1 h₂.1

end Law

theorem degree_frob_sub [DecidableEq k] [IsAlgClosed k] {R : Type*} [CommRing R] (W : Affine R) (F : Type*) [Field F] [Fintype F] [Algebra R F]
    [Algebra R k] [Algebra F k] [IsScalarTower R F k] [(W⁄k).IsElliptic] : HasDeg (frob k W F - 1) (Nat.card (W⁄F).Point) := by
  let q := Fintype.card F
  have hq : 1 < q := Fintype.one_lt_card
  let E := W⁄k
  obtain ⟨s, ds, es⟩ := exists_powerSum E (q + 1)
  let Q : k[X] := X ^ q
  let A := (Q * X) ^ 2 - C E.b₄ * (Q * X) - C E.b₆ * (Q + X) - C E.b₈
  let B := C 2 * (Q + X) * (Q * X) + C E.b₂ * (Q * X) + C E.b₄ * (Q + X) + C E.b₆
  let G := (Q + X + C (2 * E.a₂)) * (Q * X) + C E.a₄ * (Q + X) + C (2 * E.a₆) + s
  have hG {x y} (h : E.Nonsingular x y) : G.eval x =
      (x ^ q + x + 2 * E.a₂) * (x ^ q * x) + E.a₄ * (x ^ q + x) + 2 * E.a₆ + (y ^ q * y + E.negY (x ^ q) (y ^ q) * E.negY x y) := by
    have : E.negY (x ^ q) (y ^ q) = E.negY x y ^ q := W.baseChange_negY (FiniteField.frobeniusAlgHom F k) x y
    simp only [G, Q, eval_add, eval_mul, eval_C, eval_pow, eval_X, es h.1, this, pow_succ]
  have dN : G.natDegree = 2 * q + 1 := by
    have dB : ((X + C (2 * E.a₂)) * (Q * X) + C E.a₄ * (Q + X) + C (2 * E.a₆)).natDegree ≤ 2 * q := by
      unfold Q
      compute_degree
      omega
    have dC := natDegree_X_pow (R := k) (2 * q + 1)
    rw [show G = X ^ (2 * q + 1) + ((X + C (2 * E.a₂)) * (Q * X) + C E.a₄ * (Q + X) + C (2 * E.a₆) + s) by
      unfold G Q; ring, natDegree_add_eq_left_of_natDegree_lt ((natDegree_add_le _ _).trans_lt (by omega)), dC]
  have dD : ((Q - X) ^ 2).natDegree = 2 * q := by rw [natDegree_pow, FiniteField.X_pow_card_sub_X_natDegree_eq _ hq]
  obtain ⟨u, v, hu, hv, huv⟩ := extract_gcd G ((Q - X) ^ 2)
  generalize gcd G ((Q - X) ^ 2) = w at hu hv
  rw [hu] at dN
  rw [hv] at dD
  obtain ⟨w0, u0⟩ := mul_ne_zero_iff.1 (ne_zero_of_natDegree_gt (n := 0) (p := w * u) (by omega))
  obtain ⟨-, v0⟩ := mul_ne_zero_iff.1 (ne_zero_of_natDegree_gt (n := 0) (p := w * v) (by omega))
  have hd : u.natDegree = v.natDegree + 1 := by rw [natDegree_mul w0 ‹_›] at dN dD; omega
  have hw : u * (B - G) = v * A := by
    suffices G * (B - G) = A * (Q - X) ^ 2 from mul_left_cancel₀ w0 (by linear_combination this + A * hv - (B - G) * hu)
    refine Polynomial.funext fun x => ?_
    obtain ⟨y, h⟩ := exists_point E x
    obtain ⟨h', -⟩ := frob_some W F h
    simpa [Q] using sub_det (A := A.eval x) (B := B.eval x) h' h (by simp [A, Q, E, q]) (by simp [B, Q, E, q]) (hG h)
  have H : IsRep (frob k W F - 1) u v := by
    refine ⟨degree_lt_degree (by omega), fun {x y} h => ?_⟩
    obtain ⟨h', -⟩ := frob_some W F h
    have : u * (Q - X) ^ 2 = v * G := by rw [hu, hv]; ring
    exact sub_law (A := A.eval x) (B := B.eval x) h' h (by simp [A, Q, E, q]) (by simp [B, Q, E, q]) (hG h)
      (aeval_ne_zero_of_isCoprime ((gcd_isUnit_iff _ _).1 huv) x) (by simpa [Q] using congrArg (eval x) this)
      (by simpa using congrArg (eval x) hw)
  exact ⟨u, v, H, by rw [← card_ker H (by simp [hd]), card_fixed]⟩

theorem hasse {F : Type*} [Field F] [Finite F] (W : WeierstrassCurve F) [W.IsElliptic] :
    (Nat.card F + 1 - Nat.card W.toAffine.Point : ℤ) ^ 2 ≤ 4 * Nat.card F := by
  classical
  have := Fintype.ofFinite F
  let k := AlgebraicClosure F
  have : (W.toAffine⁄k).IsElliptic := inferInstanceAs (W.map _).IsElliptic
  refine ((hasDeg_frob (k := k) W.toAffine F).congr rfl (by simp)).sq_le ((degree_frob_sub W.toAffine F).congr rfl ?_)
  change (Nat.card W.toAffine.Point : ℤ) = _
  ring

end GaussianFoundations.SlidingFunctions.Elliptic

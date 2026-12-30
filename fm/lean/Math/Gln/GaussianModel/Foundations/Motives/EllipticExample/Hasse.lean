import Gln.GaussianModel.Foundations.Motives.EllipticExample.KernelSize

noncomputable section
namespace GaussianFoundations.Motives.Example
open Polynomial WeierstrassCurve Affine

variable {k : Type*} [Field k] [DecidableEq k]

section Law
variable {W : Affine k} {x₁ y₁ x₂ y₂ A B e u v : k} (h₁ : W.Nonsingular x₁ y₁) (h₂ : W.Nonsingular x₂ y₂)
  (hA : A = (x₁ * x₂) ^ 2 - W.b₄ * (x₁ * x₂) - W.b₆ * (x₁ + x₂) - W.b₈)
  (hB : B = 2 * (x₁ + x₂) * (x₁ * x₂) + W.b₂ * (x₁ * x₂) + W.b₄ * (x₁ + x₂) + W.b₆)
  (he : e = (2 * y₁ + W.a₁ * x₁ + W.a₃) * (2 * y₂ + W.a₁ * x₂ + W.a₃))
include h₁ h₂ hA hB he

omit [DecidableEq k] in
theorem difference_det : (B + e) * (B - e) = 2 * A * (2 * (x₁ - x₂) ^ 2) := by
  rw [← sq_sub_sq, he, mul_pow, ← den_duplication_eq h₁.1, ← den_duplication_eq h₂.1, hA, hB]
  linear_combination (x₁ - x₂) ^ 2 * W.b_relation

theorem difference_law (h2 : (2 : k) ≠ 0) (h : u ≠ 0 ∨ v ≠ 0) (e₁ : u * (2 * (x₁ - x₂) ^ 2) = v * (B + e)) (e₂ : u * (B - e) = v * (2 * A)) :
    ∃ t ≠ 0, u = t * (Point.some _ _ h₁ - .some _ _ h₂).xRep 0 ∧ v = t * (Point.some _ _ h₁ - .some _ _ h₂).xRep 1 := by
  suffices u * (Point.some _ _ h₁ - .some _ _ h₂).xRep 1 = v * (Point.some _ _ h₁ - .some _ _ h₂).xRep 0 by
    generalize Point.some _ _ h₁ - .some _ _ h₂ = P at this
    clear * - this h
    cases P <;> simp [← Point.zero_def] at this ⊢ <;> grind
  have g₁ := den_duplication_eq h₁.1
  obtain rfl | hx := eq_or_ne x₁ x₂
  · obtain rfl | hy := eq_or_ne y₁ y₂
    · rw [sub_self]
      suffices v = 0 by simp [this]
      subst hA hB he
      rcases den_duplication_ne_zero_or_num_duplication_ne_zero h₁ with g | g <;> apply mul_left_cancel₀ (mul_ne_zero h2 g)
      · linear_combination v * g₁ - e₁
      · linear_combination u * g₁ - e₂
    obtain rfl := (Y_eq_of_X_eq h₂.1 h₁.1 rfl).resolve_left hy.symm
    rw [← Point.neg_some h₁, sub_neg_eq_add, Point.xRep_add_self_of_Y_ne h₁ hy]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [mul_div_assoc', eq_div_iff ((den_duplication_eq_zero_iff h₁.1).not.2 hy)]
    rw [hA, hB, he, negY] at e₂
    exact mul_left_cancel₀ h2 (by linear_combination e₂ + u * g₁)
  rw [Point.xRep_sub_of_X_ne h₁ h₂ hx]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [mul_div_assoc', eq_div_iff (pow_ne_zero _ (sub_ne_zero.2 hx))]
  rw [hB, he, b₂, b₄, b₆] at e₁
  exact mul_left_cancel₀ h2 (by linear_combination e₁ - 2 * v * (equation_iff ..).1 h₁.1 - 2 * v * (equation_iff ..).1 h₂.1)

end Law

variable {R : Type*} [CommRing R] (W : Affine R) (F : Type*) [Field F] [Fintype F] [Algebra R F] [Algebra R k] [Algebra F k]
  [IsScalarTower R F k]

variable (k) in
def frob : Module.End ℤ (W⁄k).Point := (Point.map (W' := W) (FiniteField.frobeniusAlgHom F k)).toIntLinearMap

theorem frob_some {x y : k} (h) : ∃ h', frob k W F (.some x y h) = .some (x ^ Fintype.card F) (y ^ Fintype.card F) h' := ⟨_, rfl⟩

theorem hasDeg_frob : HasDeg (frob k W F) (Fintype.card F) := by
  refine ⟨X ^ Fintype.card F, 1, ⟨by simp [Fintype.card_pos], fun h => ⟨1, ?_⟩⟩, by simp⟩
  obtain ⟨h', e⟩ := frob_some W F h
  simp [e]

theorem mem_range_of_pow_card {x : k} (h : x ^ Fintype.card F = x) : x ∈ Set.range (algebraMap F k) := by
  have : (X ^ Fintype.card F - X : F[X]).Splits := by
    rw [splits_iff_card_roots, FiniteField.roots_X_pow_card_sub_X, FiniteField.X_pow_card_sub_X_natDegree_eq _ Fintype.one_lt_card]
    rfl
  exact this.mem_range_of_isRoot (FiniteField.X_pow_card_sub_X_ne_zero _ Fintype.one_lt_card) (by simp [h])

theorem card_fixed : Nat.card {P | (frob k W F - 1) P = 0} = Nat.card (W⁄F).Point := by
  classical
  rw [← Nat.card_range_of_injective (Point.map_injective (W' := W) (Algebra.ofId F k))]
  congr 2
  ext P
  refine sub_eq_zero.trans ⟨fun e => ?_, fun ⟨Q, e⟩ => e ▸ Point.map_baseChange _ Q⟩
  rcases P with _ | ⟨x, y, h⟩
  · exact ⟨0, rfl⟩
  obtain ⟨x, rfl⟩ := mem_range_of_pow_card F (Point.some.inj e).1
  obtain ⟨y, rfl⟩ := mem_range_of_pow_card F (Point.some.inj e).2
  exact ⟨.some x y ((W.baseChange_nonsingular (Algebra.ofId F k).injective x y).1 h), rfl⟩

theorem hasDeg_frob_sub [IsAlgClosed k] [(W⁄k).IsElliptic] (hq : Odd (Fintype.card F)) :
    HasDeg (frob k W F - 1) (Nat.card (W⁄F).Point) := by
  obtain ⟨m, hm⟩ := hq
  have hm0 : 0 < m := by have := Fintype.one_lt_card (α := F); omega
  have h2 : (2 : k) ≠ 0 := fun e => by
    have := congrArg (algebraMap F k) (FiniteField.cast_card_eq_zero F)
    rw [map_natCast, hm] at this
    simp [e] at this
  let E := W⁄k
  let Q : k[X] := X ^ (2 * m + 1)
  let A := (Q * X) ^ 2 - C E.b₄ * (Q * X) - C E.b₆ * (Q + X) - C E.b₈
  let B := C 2 * (Q + X) * (Q * X) + C E.b₂ * (Q * X) + C E.b₄ * (Q + X) + C E.b₆
  let e := E.Ψ₂Sq ^ (m + 1)
  have he {x y} (h : E.Nonsingular x y) :
      e.eval x = (2 * y ^ Fintype.card F + E.a₁ * x ^ Fintype.card F + E.a₃) * (2 * y + E.a₁ * x + E.a₃) := by
    have h₁ : E.Ψ₂Sq.eval x = (2 * y + E.a₁ * x + E.a₃) ^ 2 := by simpa [Ψ₂Sq] using den_duplication_eq h.1
    let f := (FiniteField.frobeniusAlgHom F k).restrictScalars R
    have h₂ : f (2 * y + algebraMap R k W.a₁ * x + algebraMap R k W.a₃) = 2 * f y + algebraMap R k W.a₁ * f x + algebraMap R k W.a₃ := by
      simp only [map_add, map_mul, map_ofNat, f.commutes]
    change (2 * y + E.a₁ * x + E.a₃) ^ Fintype.card F = 2 * y ^ Fintype.card F + E.a₁ * x ^ Fintype.card F + E.a₃ at h₂
    rw [← h₂, eval_pow, h₁, hm, ← pow_mul, ← pow_succ]
    rfl
  have dN : (B + e).natDegree = 4 * m + 3 := by
    have de : e.natDegree ≤ (m + 1) * 3 := natDegree_pow_le_of_le _ E.natDegree_Ψ₂Sq_le
    have dB : (C 2 * X * (Q * X) + C E.b₂ * (Q * X) + C E.b₄ * (Q + X) + C E.b₆).natDegree ≤ 4 * m + 2 := by
      unfold Q
      compute_degree
      omega
    have dC := natDegree_C_mul_X_pow (4 * m + 3) _ h2
    rw [show B + e = C 2 * X ^ (4 * m + 3) + (C 2 * X * (Q * X) + C E.b₂ * (Q * X) + C E.b₄ * (Q + X) + C E.b₆ + e) by
      unfold B Q; ring, natDegree_add_eq_left_of_natDegree_lt ((natDegree_add_le _ _).trans_lt (by omega)), dC]
  have dD : (C 2 * (Q - X) ^ 2).natDegree = 4 * m + 2 := by
    rw [natDegree_C_mul h2, natDegree_pow, FiniteField.X_pow_card_sub_X_natDegree_eq _ (by omega)]; ring
  obtain ⟨u, v, hu, hv, huv⟩ := extract_gcd (B + e) (C 2 * (Q - X) ^ 2)
  generalize gcd (B + e) (C 2 * (Q - X) ^ 2) = w at hu hv
  rw [hu] at dN
  rw [hv] at dD
  obtain ⟨w0, u0⟩ := mul_ne_zero_iff.1 (ne_zero_of_natDegree_gt (n := 0) (p := w * u) (by omega))
  obtain ⟨-, v0⟩ := mul_ne_zero_iff.1 (ne_zero_of_natDegree_gt (n := 0) (p := w * v) (by omega))
  have hd : u.natDegree = v.natDegree + 1 := by rw [natDegree_mul w0 ‹_›] at dN dD; omega
  have hw : u * (B - e) = v * (2 * A) := by
    suffices (B + e) * (B - e) = 2 * A * (C 2 * (Q - X) ^ 2) from mul_left_cancel₀ w0 (by rw [hu, hv] at this; linear_combination this)
    refine Polynomial.funext fun x => ?_
    obtain ⟨y, h⟩ := exists_point E x
    obtain ⟨h', -⟩ := frob_some W F h
    simpa [Q, hm] using difference_det (A := A.eval x) (B := B.eval x) h' h (by simp [A, Q, E, hm]) (by simp [B, Q, E, hm]) (he h)
  have H : IsRep (frob k W F - 1) u v := by
    refine ⟨degree_lt_degree (by omega), fun {x y} h => ?_⟩
    obtain ⟨h', -⟩ := frob_some W F h
    have : u * (C 2 * (Q - X) ^ 2) = v * (B + e) := by rw [hu, hv]; ring
    exact difference_law (A := A.eval x) (B := B.eval x) h' h (by simp [A, Q, E, hm]) (by simp [B, Q, E, hm]) (he h) h2
      (aeval_ne_zero_of_isCoprime ((gcd_isUnit_iff _ _).1 huv) x) (by simpa [Q, hm] using congrArg (eval x) this)
      (by simpa using congrArg (eval x) hw)
  exact ⟨u, v, H, by rw [← H.card_ker h2 (by simp [hd]), card_fixed]⟩

end GaussianFoundations.Motives.Example

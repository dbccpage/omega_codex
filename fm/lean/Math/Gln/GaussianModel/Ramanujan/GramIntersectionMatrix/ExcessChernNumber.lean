import Gln.GaussianModel.Ramanujan.GramIntersectionMatrix.ChernClassesOfPair
import Gln.GaussianModel.Ramanujan.Primitive.GaussianBinomial

noncomputable section
namespace RamanujanBound.Gram
open Polynomial Finset
variable {q : ℚ}

def weight (q : ℚ) (t l : ℤ) : ℚ := (t - 2 * l) * q ^ (l * (l - t))

def number (q : ℚ) (a b : ℕ) : ℚ := ∑ d ∈ range (a + 1), weight q (b + 1 - a) (d - a) * qBinom q (a + b + 1) d

theorem number_succ (hq : q ≠ 0) (a b : ℕ) :
    number q (a + 1) b = q ^ (b + 1) / q ^ a * number q a (b + 1) + (b - a) * qBinom q (a + b + 2) (a + 1) := by
  rw [number, sum_range_succ, number, mul_sum, show a + 1 + b + 1 = a + b + 2 by ring]
  congr 1
  · refine sum_congr rfl fun d _ => ?_
    rw [← mul_assoc, weight, weight, mul_left_comm (_ / _), ← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ hq, ← zpow_add₀ hq]
    congr 2
    · push_cast; ring
    · congr 1; push_cast; ring
  · simp [weight]

theorem qBinom_next (q : ℚ) (a b : ℕ) :
    qBinom q (a + b) (a + 1) * (1 - q ^ (a + 1)) = qBinom q (a + b) a * (1 - q ^ b) := by
  have := qBinom_succ' q (a + b) a
  rw [qBinom_succ, Nat.add_sub_cancel_left] at this
  linear_combination -this

private theorem residue {J : ℚ[X] →ₗ[ℚ] ℚ} {c : ℚ} {a b : ℕ} (hq : 1 < q)
    (h : ∀ P : ℚ[X], P.natDegree < b → J (fall q X (C c) (a + 1) * P) = 0) {P : ℚ[X]} (l : P.natDegree ≤ b) :
    J (fall q X (q • C c) a * P) = P.eval c * J (fall q X (q • C c) a) := by
  obtain ⟨Q, e⟩ := X_sub_C_dvd_sub_C_eval (p := P) (a := c)
  rw [← sub_eq_zero, ← smul_eq_mul (eval c P), ← J.map_smul, ← map_sub, smul_eq_C_mul (eval c P), mul_comm (C _), ← mul_sub, e]
  obtain rfl | ne := eq_or_ne Q 0
  · simp
  have d := congr(($e).natDegree)
  rw [natDegree_sub_C, natDegree_mul (X_sub_C_ne_zero c) ne, natDegree_X_sub_C] at d
  simpa [fall_succ, one_sub_ne a hq, mul_assoc] using h Q (by omega)

theorem residues_eq (hq : 1 < q) (a b : ℕ) (c : ℚ) (hc : c ≠ 0) (J : ℚ[X] →ₗ[ℚ] ℚ)
    (h₁ : ∀ P : ℚ[X], P.natDegree < b → J (fall q X (C c) (a + 1) * P) = 0)
    (h₂ : ∀ P : ℚ[X], P.natDegree < a → J (fall q (C c) (q • X) (b + 1) * P) = 0) :
    J (twist q (q • X) (q • C c) (C c) a * twist q (C c) (q • X) X b) * qBinom q (a + b + 1) a =
      J (fall q X (q • C c) a) * c ^ b * number q a b := by
  have q0 : q ≠ 0 := by positivity
  have dX : (X : ℚ[X]).natDegree ≤ 1 := by simp
  have dC : (C c).natDegree ≤ 1 := by simp
  have dS {P : ℚ[X]} (h : P.natDegree ≤ 1) : (q • P).natDegree ≤ 1 := (natDegree_smul_le ..).trans h
  induction a generalizing b c J
  all_goals
    have first := residue hq h₁ (natDegree_twist (q := q) b dC (dS dX) dX)
    simp only [eval_twist, eval_C, eval_smul, eval_X, smul_eq_mul, twist_self _ hq] at first
  · simp [twist, fall, number, weight] at first ⊢
    rw [first]; ring
  rename_i a ih
  set F := fall q X (q • C c) (a + 1) with hF
  set G := fall q (C c) (q • X) (b + 1) with hG
  set B := twist q (C c) (q • X) X b with hB
  set T := twist q X (q • C c) (C c) a with hT
  obtain ⟨J', hJ⟩ : ∃ J' : ℚ[X] →ₗ[ℚ] ℚ, ∀ P, J' P = J P - J F / c ^ (a + 1) * P.eval c :=
    ⟨J - (J F / c ^ (a + 1)) • leval c, fun _ => rfl⟩
  have e : C (q * c) = q • C c := by simp [smul_eq_C_mul]
  have g₁ (P : ℚ[X]) (l : P.natDegree < b + 1) : J' (fall q X (C (q * c)) (a + 1) * P) = 0 := by
    rw [e, hJ, residue hq h₁ (by omega), ← hF]
    simp only [hF, eval_mul, eval_fall, eval_C, eval_smul, eval_X, smul_eq_mul, fall_self _ hq]; field_simp; ring
  have ih := (ih (b + 1) (q * c) (by positivity) J' g₁ · ((natDegree_C _).trans_le zero_le_one)) fun P l => by
    have := h₂ ((C c - X) * P) ((natDegree_mul_le_of_le (natDegree_sub_le_of_le dC dX) le_rfl).trans_lt (by omega))
    rw [e, fall_smul, fall_succ, ← hG]
    simp [hJ, mul_assoc, this]
  have next := residue hq g₁ (natDegree_fall (q := q) (b + 1) dC (dS dX))
  rw [e] at next ih
  rw [hJ (_ * _), mul_comm _ G, h₂ _ ((natDegree_fall a dX (dS (dS dC))).trans_lt (by omega))] at next
  simp only [hG, eval_mul, eval_fall, eval_C, eval_smul, eval_X, smul_eq_mul, fall_self _ hq, fall_sq _ hq] at next
  rw [twist_smul, twist_succ _ _ _ _ hq, ← hT, ← hB, ← hG, smul_mul_assoc, map_smul, hJ (_ * _), mul_add, map_add,
    mul_comm T G, h₂ T ((natDegree_twist a dX (dS dC) dC).trans_lt (by omega))] at ih
  have ev : eval c (T * (B * (X - C c)) + G * T) = c ^ (b + 1) * ((a + 1) * c ^ a) := by
    simp [hG, hT, fall_self _ hq, twist_self _ hq]
  rw [ev, show a + (b + 1) + 1 = a + b + 2 by ring] at ih
  rw [twist_succ _ _ _ _ hq, ← hT, ← hF, show (T * (C c - X) + F) * B = F * B - T * (B * (X - C c)) by ring, map_sub, first,
    number_succ q0, show a + 1 + b + 1 = a + b + 2 by ring]
  have ratio := qBinom_next q a (b + 2)
  rw [← add_assoc] at ratio
  have n1 := sub_ne_zero.2 hq.ne
  have n2 := one_sub_ne a hq
  have n3 := one_sub_ne (b + 1) hq
  generalize J' (fall q X (q • q • C c) a) = y at ih next
  have hy : y = -J F * (1 - q ^ (a + 1)) / (c * (1 - q ^ (b + 1 + 1))) := by
    field_simp at next ⊢
    apply mul_left_cancel₀ (pow_ne_zero (a + b + 1) hc)
    linear_combination -next
  rw [eq_div_of_mul_eq n2 ratio]
  rw [hy, smul_eq_mul] at ih
  field_simp at ih ⊢
  apply mul_left_cancel₀ (pow_ne_zero (a + 2) hc)
  linear_combination -ih

variable {R : Type*} [CommRing R] [Algebra ℚ R]

theorem integral_eq (hq : 1 < q) {a b : ℕ} {u v : R} (I : R →ₗ[ℚ] ℚ) (h₁ : fall q u v (a + 1) = 0) (h₂ : fall q v (q • u) (b + 1) = 0) :
    I (twist q (q • u) (q • v) v a * twist q v (q • u) u b) * (qBinom q (a + b + 1) a * qBinom q (b + 1) 1) =
      I (twist q (q • u) (q • v) u a * twist q (q • v) (q • q • u) v b) * number q a b := by
  have l := IsForm.left (u := u) (v := v)
  have r := IsForm.right (u := u) (v := v)
  have zero {d : ℕ} {F P : ℚ[X]} (h : IsForm u v d F 0) (l : d + P.natDegree ≤ a + b) : (I ∘ₗ homog u v (a + b)) (F * P) = 0 := by
    have := (h.mul (e := a + b - d) (Q := P) ⟨by omega, rfl⟩).2
    rw [Nat.add_sub_cancel' (by omega)] at this
    simp [this]
  have g₁ (P : ℚ[X]) (h : P.natDegree < b) := zero (P := P) (h₁ ▸ l.fall (q := q) r (a + 1)) (by omega)
  have main := residues_eq hq a b 1 one_ne_zero _ g₁ fun P h => zero (h₂ ▸ r.fall (q := q) (l.smul q) (b + 1)) (by omega)
  have F := r.fall (q := q) ((l.smul q).smul q) b
  have norm := residue hq g₁ F.1
  simp only [LinearMap.comp_apply] at main norm
  rw [(((l.smul q).twist (r.smul q) r a).mul (r.twist (l.smul q) l b)).2] at main
  rw [((l.fall (r.smul q) a).mul F).2] at norm
  have := sub_ne_zero.2 hq.ne
  rw [twist_left _ _ _ hq, twist_left _ _ _ hq, norm, ← mul_assoc, main, qBinom_one, geom_sum_eq hq.ne', ← neg_div_neg_eq]
  simp only [eval_fall, eval_C, eval_smul, eval_X, smul_eq_mul, fall_sq _ hq, neg_sub]
  ring
end RamanujanBound.Gram

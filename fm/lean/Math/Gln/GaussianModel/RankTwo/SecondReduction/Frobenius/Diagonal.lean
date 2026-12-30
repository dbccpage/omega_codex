import Gln.GaussianModel.RankTwo.SecondReduction.Frobenius.Matrices

noncomputable section
namespace RankTwoForms.Integers.Frobenius
open Polynomial Finset
open scoped Kronecker

variable {n c δ v a b U V : ℕ}

def diagRed (n c : ℕ) : Matrix (Fin n × Fin n) (Fin n × Fin n) Fld := .of fun p p' => if p.1.1 + p.2 = p'.1 + p'.2 then lag c p.1 p'.1 else 0

def diagNear (n c δ : ℕ) : Matrix (Fin n × Fin n) (Fin n × Fin n) Fld :=
  .of fun p p' => lag c p.1 p'.1 * shiftedLagrangePoly ((p'.1 / δ + p'.2 / δ - p.1 / δ - 1) * δ) (3 * δ) p.2 p'.2

theorem rank_diagRed_sub (pos : 0 < δ) : (diagRed n c - diagNear n c δ).rank ≤ 12 * δ * n := by
  let φ (w l d s : ℕ) (u : ℤ) := lag c w u * (shiftedLagrangePoly ((s - w / δ - 1) * δ) (3 * δ) l (d - w) - shiftedLagrangePoly ((s - w / δ - 1) * δ) (3 * δ) l (d - u))
  have sum (w l d s) := IsDeg.eq_sum (φ := φ w l d s) ((isDeg_lagrangeBasis ..).mul (((IsDeg.const _).mono (by omega)).sub ((isDeg_shiftedLagrangePoly ..).comp (d - ·))))
    fun u h => by simp +contextual [φ, lagrangeBasis_natCast h]
  refine (rank_le_of_sum (γ := Fin (2 * n) × Bool) (m := 3 * δ) (fun p => (⟨p.1 + p.2, by omega⟩, δ ≤ p.1 % δ + p.2 % δ))
    (fun p d k => φ p.1 p.2 d.1 (d.1 / δ - if d.2 then 1 else 0) (c + k)) (fun p k => lag (c + 3 * δ) (c + k) p.1) ?_).trans_eq (by simp; ring)
  rintro ⟨⟨w, _⟩, l', _⟩ ⟨⟨u, _⟩, l, _⟩
  rw [← sum]
  simp only [decide_eq_true_eq, Nat.add_div pos, Nat.add_sub_cancel, φ, diagRed, diagNear, Matrix.sub_apply, Matrix.of_apply]
  obtain h | h := lt_or_ge u w; · simp [lagrangeBasis_eq_zero_of_lt h]
  have b (x : ℕ) := And.intro (Nat.div_mul_le_self x δ) (Nat.lt_div_mul_add (a := x) pos)
  have := b u; have := b l; have := b w
  have : (u / δ + l / δ - w / δ - 1) * δ = u / δ * δ + l / δ * δ - w / δ * δ - δ := by simp only [Nat.sub_mul, add_mul, one_mul]
  rw [shiftedLagrangePoly_of_mem (x := (u + l : ℕ) - w) (by omega) (by omega)]
  simp only [show (l' : ℤ) = (u + l : ℕ) - w ↔ w + l' = u + l by omega]
  simp [mul_sub]

theorem diagNear_eq (pos : 0 < δ) (h : a ≤ U * δ) (k : b ≤ V * δ) : diagNear n c δ * cut n a ⊗ₖ cut n b =
    (∑ u ∈ range U, ∑ v ∈ range V, ∑ w ∈ range U, (window n δ w * proj n n 0 c * window n δ u) ⊗ₖ (proj n n ((u + v - w - 1) * δ) (3 * δ) * window n δ v)) *
      cut n a ⊗ₖ cut n b := by
  ext ⟨w, l'⟩ ⟨u, l⟩
  simp only [cut, Matrix.diagonal_kronecker_diagonal, Matrix.mul_diagonal]
  split_ifs with x y <;> try simp only [mul_zero, zero_mul]
  replace x := (Nat.div_lt_iff_lt_mul pos).2 (x.trans_le h); replace y := (Nat.div_lt_iff_lt_mul pos).2 (y.trans_le k)
  obtain e | e := lt_or_ge u.1 w; · simp [Matrix.sum_apply, window, proj, diagNear, lagrangeBasis_eq_zero_of_lt e]
  simp [Matrix.sum_apply, window, proj, diagNear, x, y, (Nat.div_le_div_right e).trans_lt x]

theorem comp_pseudo (l : v + 2 * c ≤ n) : Matrix.comp _ _ _ _ Fld ((pseudo c v).map fun g => ofCols n n (g.map (Int.castRingHom Fld) * X ^ ·)) =
    pad c n ⊗ₖ (1 : Matrix (Fin n) (Fin n) Fld) * (diagRed n c * proj n c v (2 * c) ⊗ₖ (1 : Matrix (Fin n) (Fin n) Fld)) := by
  have le : c ≤ n := by omega
  ext ⟨w, l'⟩ ⟨x, y⟩
  rw [Matrix.mul_apply, Fintype.sum_eq_single (w.castLE le, l') (by simp [pad, Matrix.one_apply, Fin.ext_iff]; omega)]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le l
  trans ∑ u ∈ range (v + 2 * c + k), (if w.1 + l' = u + y then lag c w u else 0 : Fld) * shiftedLagrangePoly v (2 * c) u x
  · rw [sum_range_add, sum_range_add, sum_eq_zero (s := range v) fun u m => by simp [shiftedLagrangePoly_eq_zero (.inl (mem_range.1 m))],
      sum_eq_zero (s := range k) fun u _ => by simp [shiftedLagrangePoly_eq_zero]]
    simp only [Matrix.comp_apply, Matrix.map_apply, ofCols, pseudo, Matrix.of_apply, Polynomial.map_sum, sum_mul, finsetSum_coeff, zero_add, add_zero]
    refine sum_congr rfl fun d _ => ?_
    obtain a | a := lt_or_ge (v + d) w; · rw [← Nat.cast_add, lagrangeBasis_eq_zero_of_lt a]; simp
    rw [map_monomial, monomial_mul_X_pow, coeff_monomial]
    simp [shiftedLagrangePoly, show v + d - w + y = l' ↔ w.1 + l' = v + d + y by omega]
  · simp [Matrix.mul_apply, Fintype.sum_prod_type, pad, Matrix.one_apply, sum_range, diagRed, proj, -ite_mul]

end RankTwoForms.Integers.Frobenius

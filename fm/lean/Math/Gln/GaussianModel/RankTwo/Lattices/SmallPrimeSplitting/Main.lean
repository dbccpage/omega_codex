import Gln.GaussianModel.RankTwo.Lattices.SmallPrimeSplitting.PolynomialFamily

noncomputable section
namespace RankTwoForms.Lattices
open Polynomial Finset Function Filter NumberField

open Classical in
structure SmallNumber (C : ℝ) (P n : ℕ) {κ : Type} [Fintype κ] (f : κ → FldInt[X]) : Prop where
  pos : 0 < n
  nonempty : Nonempty κ
  natDegree (k) : (f k).natDegree = n
  irreducible (k) : Irreducible ((f k).map (algebraMap _ Fld))
  height (k) (σ : Fld →+* ℂ) : ((f k).map (σ.comp (algebraMap _ _))).logMahlerMeasure ≤ n * (Real.log P / (2 * fldDeg) + C)
  small (k) (p : SplitPrime) : p.1 ≤ P →
    ∃ r : Fin n → ℚ_[p.1], Injective r ∧ (∀ i, aeval (r i) ((f k).map p.toPadicInt) = 0) ∧ #{i | 1 < ‖r i‖} * p.1 ≤ C * n
  large (p : SplitPrime) : P < p.1 → p.1 ≤ 2 * P → ∃ r : κ → Fin n → ℤ_[p.1], (∀ k, Injective (r k)) ∧ (∀ k i, ((f k).map p.toPadicInt).eval (r k i) = 0) ∧
    ∀ J > 0, P ^ 2 * p.1 ^ J ≤ 2 ^ P → ∀ ρ, #{z : κ × Fin n | (r z.1 z.2).toZModPow J = ρ} * p.1 ^ J ≤ Real.exp (1 / P) * (Fintype.card κ * n)

open RankTwoForms.Lattices.Small in
theorem exists_smallNumber : ∃ C > 0, ∀ᶠ P in atTop, ∃ (n : ℕ) (κ : Type) (_ : Fintype κ) (f : κ → FldInt[X]), SmallNumber C P n f := by
  obtain ⟨A, A0, h⟩ := exists_fractions
  have D := Adele.cellSize_pos
  refine ⟨1 + (31 + Adele.cellSize) * A + A * A, by positivity, (h.and (eventually_gt_atTop 0)).mono fun P ⟨⟨n, x, y, h, norm, up, low, few⟩, P0⟩ => ?_⟩
  have o : (1 : ℝ) ≤ P := mod_cast P0
  have z : 0 < n := by rify; exact pos_of_mul_pos_right (by linarith) A0.le
  have := NeZero.of_pos z
  obtain ⟨Q, I, g, Qp, Ql, cop, max, mem, model, spl⟩ := exists_model (n := n) P0
  have Ll : (P.lcmUpto : ℝ) ≤ Real.exp (8 * P) := Real.le_exp_of_log_le (by
    grw [← Chebyshev.psi_eq_log_lcmUpto, Chebyshev.psi_le_const_mul_self P.cast_nonneg, Real.log_le_self (by simp)]; norm_num)
  have Ld {p : ℕ} (a : 0 < p) (b : p ≤ P) : p ∣ P.lcmUpto := dvd_lcm (f := id) (mem_Icc.2 ⟨a, b⟩)
  generalize P.lcmUpto = L at *
  have deg := degree_poly x y L
  rw [Fintype.card_fin] at deg
  choose c w hc bc using fun t => h.exists_congr Qp cop (g := C (∏ i, y i) * g t) ((natDegree_C_mul_le ..).trans (model t).1) (by rw [coeff_C_mul, (model t).2.1, mul_one])
  obtain ⟨e, v, he, be⟩ := h.exists_congr Qp cop (g := poly x y L 0 + 1) (natDegree_add_le_of_degree_le (deg _).1 (by simp)) (by simp [deg, coeff_one, z.ne'])
  let b (k : Fin Q × Fin (2 ^ P)) (i) := c k.1 i + (Q * k.2 : ℕ) * e i
  have eq k : poly x y L (b k) = poly x y L (c k.1) + C ((Q * k.2 : ℕ) : FldInt) * (1 + C (Q : FldInt) * v) := by rw [poly_add, he]; ring
  have unit {K : Type} [Field K] (φ : FldInt →+* K) (z : (Q : K) = 0) : IsUnit (φ (∏ i, y i)) := map_prod φ .. ▸
    IsUnit.prod_univ_iff.2 fun i => isUnit_of_dvd_unit ((h.map φ).den i) (isCoprime_zero_right.1 (z ▸ cop.cast))
  let := Ideal.Quotient.field I
  have zero : (Q : _ ⧸ I) = 0 := by simpa using Ideal.Quotient.eq_zero_iff_mem.2 mem
  have u := unit (Ideal.Quotient.mk I) zero
  have nat c := natDegree_eq_of_le_of_coeff_ne_zero (deg c).1 fun e => u.ne_zero (by rw [← (deg c).2, e]; simp)
  refine ⟨n, _, inferInstance, fun k => poly x y L (b k), z, ⟨⟨0, Qp⟩, 0⟩, fun _ => nat _, fun k => ?_, fun k σ => ?_, fun k p l => ?_, fun p l m => ?_⟩
  · refine irreducible_of_map (Ideal.Quotient.mk I) (by rw [leadingCoeff, nat, (deg _).2]; exact u.ne_zero) ?_
    convert (irreducible_isUnit_mul (isUnit_C.2 u)).2 (model k.1).2.2 using 1
    simp only [eq, hc, Polynomial.map_add, Polynomial.map_mul, map_C]
    simp only [map_natCast (Ideal.Quotient.mk I), Nat.cast_mul, map_mul, zero]; simp
  · rw [map_poly]
    refine (height_le (B := (31 + Adele.cellSize) * P) (one_le_fldRoot o) (by positivity) (fun i => by grw [norm_emb_le, norm_emb_le, norm]) fun i => ?_).trans ?_
    · have : ‖toAdele (b k i)‖ ≤ (Q * 2 ^ P : ℕ) * (Adele.cellSize * Q) := by
        have : 1 + Q * k.2 ≤ Q * 2 ^ P := by nlinarith [k.2.2]
        unfold b; grw [map_add, map_mul, map_natCast, norm_add_le, norm_mul_le, Adele.norm_natCast, bc, be, ← this]; simp [add_mul]
      grw [norm_emb_le, this, Ll, Ql, Ql]; push_cast
      nth_grw 1 [show Adele.cellSize ≤ Real.exp (Adele.cellSize * P) by grw [← Real.add_one_le_exp, ← o]; simp]
      repeat grw [Real.exp_one_gt_two]
      simp only [← Real.exp_nat_mul, ← Real.exp_add]; gcongr; push_cast; linarith
    · grw [Real.log_exp, show (31 + Adele.cellSize) * P ≤ (31 + Adele.cellSize) * (A * n) by gcongr]; linarith [show 0 ≤ n * (A * A) by positivity]
  · obtain ⟨r, i, e⟩ := (h.map p.toPadicInt).roots (Ld p.2.pos l) (p.toPadicInt <| b k ·)
    refine ⟨r, i, fun i => map_poly x y L p.toPadicInt _ ▸ (e i).1, ?_⟩
    grw [monotone_filter_right (q := fun i => p.residue (y i) = 0) _ fun i _ l => toZMod_eq_zero.2 ((e i).2 l), few, low]
    linarith [show 0 ≤ (1 + (31 + Adele.cellSize) * A) * n by positivity]
  obtain ⟨⟨m, k, rfl⟩, s⟩ := spl p l m
  have red (f : FldInt[X]) : (f.map p.toPadicInt).map PadicInt.toZMod = f.map p.residue := Polynomial.map_map ..
  obtain ⟨r, inj, root, few⟩ := exists_uniform (up.trans l.le) k (2 ^ P) (F := fun t => (poly x y L (c t)).map p.toPadicInt)
    (h := (1 + C ((p.1 * m : ℕ) : FldInt) * v).map p.toPadicInt) (unit p.residue (by simp)) (fun t => by rw [red, hc, ← s]; simp [-map_prod]) (by simp)
  refine ⟨r, inj, fun k i => by simpa [eq] using root k i, fun | J + 1, _, l, ρ => ?_⟩
  have a : p.1 ^ J * P ≤ 2 ^ P := by grw [← l, mul_comm, ← Nat.le_self_pow two_ne_zero P, Nat.pow_le_pow_right p.2.pos (J.le_add_right 1)]
  replace few := few J ρ
  rify at few a
  grw [few, (le_div_iff₀ (by positivity)).2 a, ← Real.add_one_le_exp]
  simp only [Fintype.card_prod, Fintype.card_fin]; push_cast; exact le_of_eq (by ring)

end RankTwoForms.Lattices

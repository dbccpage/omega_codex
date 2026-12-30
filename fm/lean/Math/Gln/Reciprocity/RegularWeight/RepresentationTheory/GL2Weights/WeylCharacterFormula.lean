import Gln.Functoriality.SmallRank.TraceFormula.ParabolicDescent.Resultant
import Gln.Reciprocity.RegularWeight.RepresentationTheory.GL2Weights.FiniteOrderDichotomy
section
open scoped Matrix
open Polynomial
set_option linter.unusedVariables false
noncomputable section
namespace PhiModuleTheory.F.WeylCharacterRankTwo

theorem alt_two (l : Fin 2 → ℤ) (y : Fin 2 → ℂ) :
    UnitaryTraceFormula.alt l y = y 0 ^ (l 0 + 1) * y 1 ^ l 1 - y 1 ^ (l 0 + 1) * y 0 ^ l 1 := by
  unfold UnitaryTraceFormula.alt
  rw [Matrix.det_fin_two]
  simp

def diagUnitOne (t : ℂˣ) : GL (Fin 2) ℂ :=
  ⟨Matrix.diagonal ![(t : ℂ), 1], Matrix.diagonal ![((t⁻¹ : ℂˣ) : ℂ), 1], by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext i; fin_cases i <;> simp, by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext i; fin_cases i <;> simp⟩

theorem diagUnitOne_val (t : ℂˣ) : (diagUnitOne t).val = Matrix.diagonal ![(t : ℂ), 1] := rfl

theorem diagUnitOne_one : diagUnitOne 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagUnitOne_val]

theorem eval_aeval {σ : Type} (f : σ → ℂ[X]) (q : MvPolynomial σ ℂ) (t : ℂ) :
    (MvPolynomial.aeval f q).eval t = MvPolynomial.eval (fun i => (f i).eval t) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem det_diagUnitOne (t : ℂˣ) : (diagUnitOne t).val.det = t := by
  rw [diagUnitOne_val, Matrix.det_diagonal, Fin.prod_univ_two]; simp

theorem weylCharacterFormula_diagUnitOne (hW : UnitaryTraceFormula.WeylCharacterFormulaGeneralLinear) {m d : ℕ} {a : Fin 2 → ℤ} {ξ : GL (Fin 2) ℂ →* WeilDeligneTheory.Mat d ℂ}
    (h0 : a 0 = m) (h1 : a 1 = -m) (h : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) (t : ℂˣ) :
    (ξ (diagUnitOne t)).trace * ((t : ℂ) - 1) * (t : ℂ) ^ m = (t : ℂ) ^ (2 * m + 1) - 1 := by
  have e := hW 2 d a ξ h (diagUnitOne t) ![(t : ℂ), 1] (diagUnitOne_val t)
  rw [alt_two, alt_two, h0, h1] at e
  have ht : (t : ℂ) ≠ 0 := t.ne_zero
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply, zero_add,
    one_zpow, zpow_one, zpow_zero, mul_one, one_mul] at e
  rw [e, zpow_neg, zpow_natCast, show ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  field_simp
  ring

theorem dim_eq (hW : UnitaryTraceFormula.WeylCharacterFormulaGeneralLinear) {m d : ℕ} {a : Fin 2 → ℤ} {ξ : GL (Fin 2) ℂ →* WeilDeligneTheory.Mat d ℂ}
    (h0 : a 0 = m) (h1 : a 1 = -m) (h : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) : d = 2 * m + 1 := by
  have hw := weylCharacterFormula_diagUnitOne hW h0 h1 h
  obtain ⟨⟨N, P, hP⟩, -⟩ := h
  have htr : ∀ g : GL (Fin 2) ℂ, (ξ g).trace * g.val.det ^ N =
      MvPolynomial.eval (fun p => g.val p.1 p.2) (∑ i, P i i) := by
    intro g
    simp only [Matrix.trace, Matrix.diag, Finset.sum_mul, map_sum, hP]
  set Q : ℂ[X] := MvPolynomial.aeval (fun p : Fin 2 × Fin 2 => (Matrix.diagonal ![(X : ℂ[X]), 1]) p.1 p.2)
    (∑ i, P i i) with hQd
  have hQ : ∀ t : ℂˣ, Q.eval (t : ℂ) = (ξ (diagUnitOne t)).trace * (t : ℂ) ^ N := by
    intro t
    have e := htr (diagUnitOne t)
    rw [det_diagUnitOne] at e
    have hf : (fun i : Fin 2 × Fin 2 => eval (t : ℂ) (Matrix.diagonal ![(X : ℂ[X]), 1] i.1 i.2)) =
        fun p => (diagUnitOne t).val p.1 p.2 := by
      funext p
      obtain ⟨i, j⟩ := p
      fin_cases i <;> fin_cases j <;> simp [diagUnitOne_val]
    rw [hQd, eval_aeval, e, hf]
  have polarization_condition : Q * (X - 1) * X ^ m = X ^ N * (X ^ (2 * m + 1) - 1) := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply Set.Infinite.mono (s := {t : ℂ | t ≠ 0})
    · intro t ht
      have := hw (Units.mk0 t ht)
      have q := hQ (Units.mk0 t ht)
      simp only [Units.val_mk0] at this q
      simp only [Set.mem_ofPred_eq, eval_mul, eval_sub, eval_X, eval_one, eval_pow, q]
      rw [← this]; ring
    · exact (Set.finite_singleton (0 : ℂ)).infinite_compl
  have hX : (X - 1 : ℂ[X]) ≠ 0 := fun e => by simpa using congrArg (eval 0) e
  have hpol2 : Q * X ^ m = X ^ N * ∑ i ∈ Finset.range (2 * m + 1), X ^ i := by
    apply mul_right_cancel₀ hX
    rw [mul_right_comm, polarization_condition, mul_assoc, geom_sum_mul]
  have e1 := congrArg (eval 1) hpol2
  have e2 := hQ 1
  rw [diagUnitOne_one, map_one, Matrix.trace_one] at e2
  simp only [eval_mul, eval_pow, eval_X, one_pow, mul_one, one_mul, eval_finsetSum,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, Units.val_one] at e1 e2
  rw [e2] at e1
  simp at e1
  exact_mod_cast e1

theorem scal_triv {m d : ℕ} {a : Fin 2 → ℤ} {ξ : GL (Fin 2) ℂ →* WeilDeligneTheory.Mat d ℂ}
    (h0 : a 0 = m) (h1 : a 1 = -m) (h : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) (g : GL (Fin 2) ℂ) (c : ℂ) (hg : g.val = c • 1) :
    ξ g = 1 := by
  obtain ⟨-, hI, v, hv0, hv⟩ := h
  have hc : c ≠ 0 := by
    rintro rfl
    have := ((Matrix.isUnit_iff_isUnit_det _).1 (Units.isUnit g)).ne_zero
    rw [hg] at this
    simp at this
  have hb : g.val.BlockTriangular id := by
    intro i j hij
    rw [hg]
    have hne : i ≠ j := fun e => by subst e; exact lt_irrefl _ hij
    simp [hne]
  have e1 := hv g hb
  rw [Fin.prod_univ_two, hg, h0, h1] at e1
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, zpow_neg,
    mul_inv_cancel₀ (zpow_ne_zero _ hc), one_smul] at e1
  have hcm : ∀ k, ξ k * ξ g = ξ g * ξ k := by
    intro k
    rw [← map_mul, ← map_mul]
    congr 1
    ext i j
    simp [Units.val_mul, hg]
  obtain ⟨c', hc'⟩ := hI.scalar (ξ g) hcm
  have e2 : (c' - 1) • v = 0 := by
    rw [sub_smul, one_smul, sub_eq_zero]
    rw [hc', Matrix.smul_mulVec, Matrix.one_mulVec] at e1
    exact e1
  rcases smul_eq_zero.1 e2 with e | e
  · rw [hc', sub_eq_zero.1 e, one_smul]
  · exact absurd e hv0

theorem conj_of (g : GL (Fin 2) ℂ) (K : Matrix (Fin 2) (Fin 2) ℂ) (y : Fin 2 → ℂ) (hK : K.det ≠ 0)
    (h : g.val * K = K * Matrix.diagonal y) : ∃ k : GL (Fin 2) ℂ, (k⁻¹ * g * k).val = Matrix.diagonal y := by
  have hu : IsUnit K := (Matrix.isUnit_iff_isUnit_det K).2 hK.isUnit
  refine ⟨hu.unit, ?_⟩
  rw [Units.val_mul, Units.val_mul, mul_assoc, IsUnit.unit_spec, h, ← mul_assoc, IsUnit.val_inv_mul, one_mul]

theorem pow_form (A N : Matrix (Fin 2) (Fin 2) ℂ) (l : ℂ) (hA : A = l • 1 + N) (hN : N * N = 0) (k : ℕ) :
    A ^ (k + 1) = l ^ (k + 1) • 1 + ((k + 1 : ℂ) * l ^ k) • N := by
  induction k with
  | zero => simp [hA]
  | succ k ih =>
    rw [pow_succ, ih, hA]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hN, smul_zero, Matrix.one_mul,
      Matrix.mul_one, add_zero]
    push_cast
    module

theorem disc_ne (g : GL (Fin 2) ℂ) (hf : IsOfFinOrder g) (hs : ∀ c : ℂ, g.val ≠ c • 1) :
    (g.val 0 0 + g.val 1 1) ^ 2 - 4 * (g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0) ≠ 0 := by
  intro hd
  obtain ⟨n, hn, hgn⟩ := isOfFinOrder_iff_pow_eq_one.1 hf
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  set l := (g.val 0 0 + g.val 1 1) / 2 with hl
  set N := g.val - l • (1 : Matrix (Fin 2) (Fin 2) ℂ) with hNd
  have hN : N * N = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hNd, Matrix.mul_apply, Fin.sum_univ_two, hl] <;>
      first | ring1 | linear_combination hd / 4
  have hdet : g.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 (Units.isUnit g)).ne_zero
  have hl0 : l ≠ 0 := by
    intro h0
    apply hdet
    rw [Matrix.det_fin_two]
    linear_combination (-1 / 4 : ℂ) * hd + (g.val 0 0 + g.val 1 1) / 2 * hl.symm.trans h0
  have e := pow_form g.val N l (by rw [hNd]; abel) hN k
  rw [Nat.succ_eq_add_one] at hgn
  rw [← Units.val_pow_eq_pow_val, hgn, Units.val_one] at e
  have hc : ((k + 1 : ℂ) * l ^ k) ≠ 0 := mul_ne_zero (Nat.cast_add_one_ne_zero k) (pow_ne_zero _ hl0)
  have e' : ((k + 1 : ℂ) * l ^ k) • N = 1 - l ^ (k + 1) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [eq_sub_iff_add_eq, add_comm]; exact e.symm
  have hcN : N = ((k + 1 : ℂ) * l ^ k)⁻¹ • (1 - l ^ (k + 1) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
    rw [← e', smul_smul, inv_mul_cancel₀ hc, one_smul]
  apply hs (l + ((k + 1 : ℂ) * l ^ k)⁻¹ * (1 - l ^ (k + 1)))
  calc g.val = l • 1 + N := by rw [hNd]; abel
    _ = _ := by rw [hcN]; module

theorem diag_mat (A : Matrix (Fin 2) (Fin 2) ℂ) (hs : ∀ c : ℂ, A ≠ c • 1)
    (hd : (A 0 0 + A 1 1) ^ 2 - 4 * (A 0 0 * A 1 1 - A 0 1 * A 1 0) ≠ 0) :
    ∃ (K : Matrix (Fin 2) (Fin 2) ℂ) (y : Fin 2 → ℂ), K.det ≠ 0 ∧ A * K = K * Matrix.diagonal y ∧ y 0 ≠ y 1 := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq ((A 0 0 + A 1 1) ^ 2 - 4 * (A 0 0 * A 1 1 - A 0 1 * A 1 0))
    two_pos
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact hd (by rw [← hr]; ring)
  have q0 : ((A 0 0 + A 1 1 + r) / 2) ^ 2 - (A 0 0 + A 1 1) * ((A 0 0 + A 1 1 + r) / 2) +
      (A 0 0 * A 1 1 - A 0 1 * A 1 0) = 0 := by linear_combination hr / 4
  have q1 : ((A 0 0 + A 1 1 - r) / 2) ^ 2 - (A 0 0 + A 1 1) * ((A 0 0 + A 1 1 - r) / 2) +
      (A 0 0 * A 1 1 - A 0 1 * A 1 0) = 0 := by linear_combination hr / 4
  have hne : (A 0 0 + A 1 1 + r) / 2 ≠ (A 0 0 + A 1 1 - r) / 2 := fun e => hr0 (by linear_combination e)
  by_cases hb : A 0 1 = 0
  · by_cases hc : A 1 0 = 0
    · refine ⟨1, ![A 0 0, A 1 1], by simp, ?_, ?_⟩
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [hb, hc]
      · intro e
        apply hs (A 0 0)
        ext i j
        fin_cases i <;> fin_cases j <;> simp [hb, hc]
        exact e.symm
    · rw [hb] at q0 q1
      refine ⟨!![(A 0 0 + A 1 1 + r) / 2 - A 1 1, (A 0 0 + A 1 1 - r) / 2 - A 1 1; A 1 0, A 1 0],
        ![(A 0 0 + A 1 1 + r) / 2, (A 0 0 + A 1 1 - r) / 2], ?_, ?_, by simpa using hne⟩
      · rw [Matrix.det_fin_two_of]
        intro e
        apply hc
        have : A 1 0 * r = 0 := by linear_combination e
        simpa [hr0] using this
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hb] <;>
          first | ring1 | linear_combination q0 | linear_combination q1 | linear_combination -q0
  · refine ⟨!![A 0 1, A 0 1; (A 0 0 + A 1 1 + r) / 2 - A 0 0, (A 0 0 + A 1 1 - r) / 2 - A 0 0],
        ![(A 0 0 + A 1 1 + r) / 2, (A 0 0 + A 1 1 - r) / 2], ?_, ?_, by simpa using hne⟩
    · rw [Matrix.det_fin_two_of]
      intro e
      apply hb
      have : A 0 1 * r = 0 := by linear_combination -e
      simpa [hr0] using this
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
        first | ring1 | linear_combination q0 | linear_combination q1 | linear_combination -q0

theorem diag_ex (g : GL (Fin 2) ℂ) (hf : IsOfFinOrder g) (hs : ∀ c : ℂ, g.val ≠ c • 1) :
    ∃ (k : GL (Fin 2) ℂ) (y : Fin 2 → ℂ), (k⁻¹ * g * k).val = Matrix.diagonal y ∧ y 0 ≠ y 1 ∧
      ‖y 0‖ = 1 ∧ ‖y 1‖ = 1 := by
  obtain ⟨K, y, hK, hA, hy⟩ := diag_mat g.val hs (disc_ne g hf hs)
  obtain ⟨k, hk⟩ := conj_of g K y hK hA
  obtain ⟨n, hn, hgn⟩ := isOfFinOrder_iff_pow_eq_one.1 hf
  have hp : (k⁻¹ * g * k) ^ n = 1 := by
    rw [show k⁻¹ * g * k = MulAut.conj k⁻¹ g by simp, ← map_pow, hgn, map_one]
  have hd : Matrix.diagonal (fun i => y i ^ n) = 1 := by
    rw [show (fun i => y i ^ n) = y ^ n from rfl, ← Matrix.diagonal_pow, ← hk, ← Units.val_pow_eq_pow_val, hp, Units.val_one]
  have hi : ∀ i, ‖y i‖ = 1 := fun i => by
    have := congrFun (congrFun hd i) i
    simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq] at this
    exact Complex.norm_eq_one_of_pow_eq_one this hn.ne'
  exact ⟨k, y, hk, hy, hi 0, hi 1⟩

end PhiModuleTheory.F.WeylCharacterRankTwo
end
end
section
open scoped Matrix
noncomputable section
namespace PhiModuleTheory.F

theorem gl2HighestWeightCharacters : GL2HighestWeightCharacters := by
  refine ⟨fun m d a ξ h0 h1 h => ⟨?_, fun g c hg => WeylCharacterRankTwo.scal_triv h0 h1 h g c hg⟩, fun g hf hs => ?_⟩
  · rw [WeylCharacterRankTwo.dim_eq UnitaryTraceFormula.weylCharacterFormulaGeneralLinear_holds h0 h1 h]; omega
  · obtain ⟨k, y, hk, hy, n0, n1⟩ := WeylCharacterRankTwo.diag_ex g hf hs
    have hyd : 0 < ‖y 0 - y 1‖ := norm_pos_iff.2 (sub_ne_zero.2 hy)
    refine ⟨2 / ‖y 0 - y 1‖, by positivity, fun m d a ξ h0 h1 h => ?_⟩
    have e := UnitaryTraceFormula.weylCharacterFormulaGeneralLinear_holds 2 d a ξ h (k⁻¹ * g * k) y hk
    rw [WeylCharacterRankTwo.alt_two, WeylCharacterRankTwo.alt_two, h0, h1] at e
    simp only [Pi.zero_apply, zero_add, zpow_one, zpow_zero, mul_one] at e
    have htr : (ξ (k⁻¹ * g * k)).trace = (ξ g).trace := by
      rw [map_mul, map_mul, Matrix.trace_mul_cycle, ← map_mul, mul_inv_cancel, map_one, one_mul]
    have hb : ‖(ξ g).trace‖ * ‖y 0 - y 1‖ ≤ 2 := by
      rw [← norm_mul, ← htr, e]
      calc _ ≤ ‖y 0 ^ ((m : ℤ) + 1) * y 1 ^ (-(m : ℤ))‖ + ‖y 1 ^ ((m : ℤ) + 1) * y 0 ^ (-(m : ℤ))‖ :=
            norm_sub_le _ _
        _ = 2 := by simp only [norm_mul, norm_zpow, n0, n1, one_zpow]; norm_num
    rw [le_div_iff₀ hyd]
    exact hb

end PhiModuleTheory.F
end
end

import Gln.Reciprocity.RegularWeight.Families.DistributionModules.AnalyticKernels
import Gln.Reciprocity.RegularWeight.Families.Distributions.TorusMatrices

noncomputable section
open Matrix ChangeOfWeight.IwahoriLUDecomposition ChangeOfWeight.LowerUpperIntegrality ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.UnipotentCoordinates

namespace PhiModuleTheory.D

namespace DiagonalQuotientUniqueness

theorem diagonalQuotient_uniq {R : Type} [CommRing R] {m : ℕ} {ϖ : R} (hϖ : ϖ ∈ nonZeroDivisors R)
    {d : Fin m → R} {n : ℕ} (hd : ∀ i j : Fin m, i ≤ j → d j ∣ d i) (hn : ∀ i, d i ∣ ϖ ^ n)
    {i j : Fin m} (hij : i ≤ j) {q : R} (hq : d j * q = d i) : q = diagonalQuotient d hd i j := by
  obtain ⟨r, hr⟩ := hn j
  have h0 : (q - diagonalQuotient d hd i j) * ϖ ^ n = 0 := by
    rw [hr, ← mul_assoc, mul_comm _ (d j), mul_sub, hq, ← diagonalQuotient_spec d hd hij, sub_self, zero_mul]
  exact sub_eq_zero.1 ((mul_right_mem_nonZeroDivisors_eq_zero_iff (pow_mem hϖ n)).1 h0)

end DiagonalQuotientUniqueness

theorem torAn : TorusCosetAffineAction := by
  intro F _ O _ L s S d n hL hd hn c e
  obtain ⟨c', hc'⟩ : ∃ c' : Cos L s,
      c' = Quotient.mk (cosSetoid L s) ⟨diagonalConj d hd c.rep, diagonalConj_uni d hd c.rep_uni⟩ := ⟨_, rfl⟩
  have hq : Quotient.mk (cosSetoid L s) ⟨c'.rep, c'.rep_uni⟩ =
      Quotient.mk (cosSetoid L s) ⟨diagonalConj d hd c.rep, diagonalConj_uni d hd c.rep_uni⟩ :=
    (Cos.mk_rep c').trans hc'
  have hrel : InContractedUnipotent L.ϖp s (c'.rep⁻¹ * diagonalConj d hd c.rep) := Quotient.exact hq
  obtain ⟨-, w, hw, hvw⟩ := hrel
  have hϖO : L.τ e L.ϖp ≠ 0 := hL.hτ e
  refine ⟨c', fun α => (L.τ e).mapMatrix w α.1.1 α.1.2, fun α β => if β.1.2 = α.1.2 then
    (L.τ e).mapMatrix w α.1.1 β.1.1 * L.τ e (diagonalQuotient d hd β.1.1 β.1.2) else 0, ?_, ?_, ?_⟩
  · intro α β q hq
    dsimp only
    rw [DiagonalQuotientUniqueness.diagonalQuotient_uniq hL.hϖ hd hn (le_of_lt β.2) hq]
    split_ifs
    · exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
    · exact zero_mem _
  · intro α β hlt
    dsimp only
    split_ifs with h
    · have hβα : β.1.1 < α.1.1 := by
        have hα : α.1.1 < α.1.2 := α.2
        have hβ : β.1.1 < β.1.2 := β.2
        have h' := congrArg Fin.val h
        simp only [PositiveRoot.ht] at hlt
        rw [Fin.lt_def] at hα hβ ⊢
        omega
      rw [(uni_map' (L.τ e) hw).1 (show id β.1.1 < id α.1.1 from hβα), zero_mul]
    · rfl
  · rintro ⟨cp, xp⟩ hp
    dsimp only at hp
    subst hp
    obtain ⟨h1, h2, h3⟩ := ptAct_tor hL.hJ hL.hϖ hL.hτ hL.hτu (S := S) hd hn (cp, xp) e
    have h1' : (ptAct (diagonal d) (cp, xp)).1 = c' := h1.trans hc'.symm
    refine ⟨h1', fun α => ?_, ?_⟩
    · rw [PointMatrix, h1'] at h3
      have hE := mapIntegers_inj h3
      have hWm := TorusPolydiscMatrices.unitriangularOfCoords_eq_mul hϖO (uni_map' (L.τ e) c'.rep_uni)
        (V := (L.τ e).mapMatrix (c'.rep⁻¹ * diagonalConj d hd cp.rep)) (W := (L.τ e).mapMatrix w)
        (by rw [← map_mul, ← Matrix.mul_assoc, uni_mul_inv c'.rep_uni, Matrix.one_mul])
        (by rw [← mapMatrix_diagonalPow, ← map_mul, hvw, map_mul]) hE
      have hα : xNew (diagonal d) (cp, xp) e α =
          UnitriangularOfCoords ((ptAct (diagonal d) (cp, xp)).2 e) α.1.1 α.1.2 := by
        rw [UnitriangularOfCoords, of_apply, dif_pos α.2]
        rfl
      rw [hα, hWm, TorusPolydiscMatrices.mul_unitriangularOfCoords_apply, TorusPolydiscMatrices.sum_positiveRoot_eq_sum_sum]
      dsimp only
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_eq_single α.1.2]
      · by_cases hk : k < α.1.2
        · simp only [hk, dif_pos, if_true]
          ring
        · simp only [hk, dif_neg, not_false_eq_true]
      · intro l _ hl
        split_ifs <;> simp_all
      · simp
    · rw [h2]
      ext i j
      by_cases h : i = j
      · subst h; simp [embeddedMatrix, omap]
      · simp [embeddedMatrix, omap, h]

end PhiModuleTheory.D

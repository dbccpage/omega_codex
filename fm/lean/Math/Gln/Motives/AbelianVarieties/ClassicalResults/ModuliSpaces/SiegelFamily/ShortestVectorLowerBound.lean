import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.Defs
import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.MasserMatrixLemma.ThetaPeriodBound

noncomputable section
namespace AbelianMotives.ClassicalResults₂.SiegelFamily
open ShtukaTheory.Abelian Complex
open AppellHumbert₂ (E Period lat Theta)
open scoped Real

namespace PeriodLatticeShortestVectorBound
variable {g n d : ℕ} (F : Frame g n d)

theorem nrm_pos (z : E g) : 0 < F.nrm z := mul_pos (norm_pos_iff.2 (F.ne z)) (Real.exp_pos _)

theorem shift (i j) (a : HomologyBasisIndex g → ℤ) (z : E g) : F.θ (z + lat F.Ω a) i * F.θ (-(z + lat F.Ω a)) j =
    exp (d * (2 * π * inner ℂ (lat F.Ω a) z + π * ‖lat F.Ω a‖ ^ 2)) * (F.θ z i * F.θ (-z) j) := by
  have h1 := (F.theta i).shift a z
  have h2 := (F.theta j).shift a (-(z + lat F.Ω a))
  rw [show -(z + lat F.Ω a) + lat F.Ω a = -z by abel] at h2
  have e : AppellHumbert₂.fac ((d : ℂ) • 1) (lat F.Ω a) z = exp (d * (2 * π * inner ℂ (lat F.Ω a) z + π * ‖lat F.Ω a‖ ^ 2)) *
      AppellHumbert₂.fac ((d : ℂ) • 1) (lat F.Ω a) (-(z + lat F.Ω a)) := by
    simp only [AppellHumbert₂.fac, ← exp_add, smul_apply, one_apply_eq_self, inner_smul_right,
      inner_neg_right, inner_add_right, inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap]
    congr 1
    ring
  rw [h1, h2, e]
  ring

theorem norm_mul_norm (z : E g) : ‖F.θ z‖ * ‖F.θ (-z)‖ = F.nrm z * F.nrm (-z) * Real.exp (π * d * ‖z‖ ^ 2) := by
  rw [Frame.nrm, Frame.nrm, norm_neg, mul_mul_mul_comm, mul_assoc (‖F.θ z‖ * _), ← Real.exp_add, ← Real.exp_add,
    show -(π * d * ‖z‖ ^ 2 / 2) + -(π * d * ‖z‖ ^ 2 / 2) + π * d * ‖z‖ ^ 2 = 0 by ring, Real.exp_zero, mul_one]

theorem exists_norm (P : Fin (n + 1) → ℂ) : ∃ i, ‖P i‖ = ‖P‖ := by
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => ‖P i‖
  exact ⟨i, (norm_le_pi_norm P i).antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 hi)⟩

theorem bound {b c : ℝ} (hc : 0 < c) (cd : 3 * c ^ 2 = d) (h : ∀ z w, F.nrm z ≤ Real.exp b * F.nrm w) {a : HomologyBasisIndex g → ℤ}
    (ha : a ≠ 0) : ((c * ‖lat F.Ω a‖) ^ 2)⁻¹ ≤ 64 * (b + b + 1) := by
  have N0 := nrm_pos F 0
  have c0 : (c : ℂ) ≠ 0 := ofReal_ne_zero.2 hc.ne'
  have cd' : (d : ℂ) = 3 * c ^ 2 := by exact_mod_cast cd.symm
  let Ω : Period g := F.Ω.trans (LinearEquiv.smulOfNeZero ℝ _ c hc.ne')
  have hΩ (a : HomologyBasisIndex g → ℤ) : (Ω fun i => a i) = (c : ℂ) • lat F.Ω a := by
    rw [Complex.coe_smul]; rfl
  have nc (z : E g) : ‖(c : ℂ) • z‖ = c * ‖z‖ := by rw [norm_smul, Complex.norm_of_nonneg hc.le]
  have := Masser.inv_period_le (period := Ω) (b := b + b) (θ := fun (p : Fin (n + 1) × Fin (n + 1)) z =>
    F.θ ((c : ℂ)⁻¹ • z) p.1 * F.θ (-((c : ℂ)⁻¹ • z)) p.2 / ((F.nrm 0 * F.nrm 0 : ℝ) : ℂ)) (fun p => ⟨?_, fun a z => ?_⟩)
    (fun z => ?_) ha
  · rwa [hΩ, nc] at this
  · have dl : Differentiable ℂ fun z : E g => (c : ℂ)⁻¹ • z := by fun_prop
    simp only [div_eq_mul_inv]
    exact (((F.theta p.1).diff.comp dl).mul ((F.theta p.2).diff.comp dl.neg)).mul_const _
  · simp only [Nat.cast_one, one_mul]
    rw [hΩ, smul_add, inv_smul_smul₀ c0, shift, nc, mul_div_assoc, inner_smul_right, inner_smul_left, conj_ofReal, cd']
    congr 2
    push_cast
    field_simp
    ring
  · obtain ⟨z, rfl⟩ : ∃ y, z = (c : ℂ) • y := ⟨(c : ℂ)⁻¹ • z, (smul_inv_smul₀ c0 z).symm⟩
    have e : 3 * π * ‖(c : ℂ) • z‖ ^ 2 = π * d * ‖z‖ ^ 2 := by rw [nc, ← cd]; ring
    have NN := mul_pos N0 N0
    simp only [inv_smul_smul₀ c0, e, norm_div, norm_mul, Complex.norm_of_nonneg NN.le]
    have p1 := nrm_pos F z
    have p2 := nrm_pos F (-z)
    refine ⟨fun p => ?_, ?_⟩
    · rw [div_le_iff₀ NN]
      calc _ ≤ ‖F.θ z‖ * ‖F.θ (-z)‖ := by gcongr <;> exact norm_le_pi_norm _ _
        _ ≤ Real.exp b * F.nrm 0 * (Real.exp b * F.nrm 0) * Real.exp (π * d * ‖z‖ ^ 2) := by
          rw [norm_mul_norm]; gcongr <;> exact h _ _
        _ = _ := by rw [Real.exp_add, Real.exp_add]; ring
    · obtain ⟨i, hi⟩ := exists_norm (F.θ z)
      obtain ⟨j, hj⟩ := exists_norm (F.θ (-z))
      refine ⟨(i, j), ?_⟩
      rw [le_div_iff₀ NN, hi, hj, norm_mul_norm]
      calc _ ≤ Real.exp (π * d * ‖z‖ ^ 2 - (b + b)) * (Real.exp b * F.nrm z * (Real.exp b * F.nrm (-z))) := by
            gcongr <;> exact h _ _
        _ = _ := by rw [Real.exp_sub, Real.exp_add]; field_simp
end PeriodLatticeShortestVectorBound

theorem short : AppellHumbertInputs → StShort := by
  intro _ g n d C hd
  have d0 : (0 : ℝ) < d / 3 := by positivity
  have hc := Real.sqrt_pos.2 d0
  have K0 : 0 < 64 * (|C| + |C| + 1) := by positivity
  refine ⟨√(64 * (|C| + |C| + 1))⁻¹ / √(d / 3), by positivity, fun F h a ha => ?_⟩
  have := PeriodLatticeShortestVectorBound.bound F (b := |C|) hc (by rw [Real.sq_sqrt d0.le]; ring) (fun z w => (h z w).trans
    (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp |C|, le_abs_self C]) (PeriodLatticeShortestVectorBound.nrm_pos F w).le)) ha
  have ne : lat F.Ω a ≠ 0 := fun e => ha <| funext fun i => by simpa using congrFun (F.Ω.map_eq_zero_iff.1 e) i
  have n0 := norm_pos_iff.2 ne
  rw [div_le_iff₀' hc]
  exact Real.sqrt_le_iff.2 ⟨by positivity, inv_le_of_inv_le₀ (by positivity) this⟩

end AbelianMotives.ClassicalResults₂.SiegelFamily

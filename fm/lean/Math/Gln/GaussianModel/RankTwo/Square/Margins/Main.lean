import Gln.GaussianModel.RankTwo.Square.Margins.FiniteDimensionalEnvelope
import Gln.GaussianModel.RankTwo.Square.Margins.MarginBound

namespace RankTwoForms.Square.Margins
open GaussianFoundations

instance inst {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} (Q : Square Θ) : Q.Margins := by
  refine ⟨fun R => ?_⟩
  let ρ : ContDiffBump (0 : ℝ) := ⟨|R| + 1, |R| + 2, by positivity, by simp⟩
  let f (j) (z : posFlow) := ρ (posFlow.out z).1 * envelopeBasisFunction j (posFlow.out z)
  have mem := mul_wave_mem_tests ρ.contDiff ρ.hasCompactSupport
  obtain ⟨C, tests⟩ := Q.marginsBoundedOnTests_square _ f mem
  obtain ⟨B, p, touch⟩ := exists_touch R ρ.rOut_pos.le
  obtain ⟨D, big⟩ := exists_gt (max 0 (max C (2 * ∑ j, |Rules.mass (f j)|)))
  simp only [max_lt_iff] at big
  have good {M φ} (h : Gentle R M φ) (F : Rules.Factor Q.curve.square) {w} (m : D * B * M ≤ w) (l : w ≤ F.width) :
      Good F w (D * B * M) (φ ∘ posFlow.out) := by
    have n := mul_nonneg p.le h.zero_le
    have r : Profile fun σ => ρ σ.1 := .of_continuous ρ.continuous.fst'
      (.intro (ρ.hasCompactSupport.prod isCompact_univ) fun _ m => image_eq_zero_of_notMem_tsupport (f := ρ) (by simpa using m)) fun _ => ρ.nonneg
    refine good_of_envelope l r.raw h.profile.raw (h.continuous.comp posFlow.continuous_out) (funext fun z => ?_) fun z => ?_
    · by_cases n : φ (posFlow.out z) = 0
      exacts [by simp [n], by simp [ρ.one_of_mem_closedBall (x := (posFlow.out z).1) (by have := h.near n; simp [ρ]; grind)]]
    obtain ⟨y, near, e⟩ : ∃ y : Posn, |y.1| ≤ ρ.rOut ∧ (z ∈ tsupport (ρ ∘ posFlow.pos) → y = posFlow.out z) := by
      by_cases m : z ∈ tsupport (ρ ∘ posFlow.pos)
      exacts [⟨_, by simpa [ρ.tsupport_eq] using tsupport_comp_subset_preimage ρ posFlow.continuous_pos m, fun _ => rfl⟩,
        ⟨0, by simpa using ρ.rOut_pos.le, m.elim⟩]
    obtain ⟨c, b, le, eq⟩ := touch h y near
    let q (z : posFlow) := ∑ j, c j * envelopeBasisFunction j (posFlow.out z)
    have sum : ∑ j, c j • f j = (fun σ : Posn => ρ σ.1) ∘ posFlow.out * q := by
      ext; simp only [f, q, Finset.sum_apply, Pi.smul_apply, Pi.mul_apply, Function.comp, Finset.mul_sum, smul_eq_mul, mul_left_comm]
    have x : C * (B * M) ≤ D * B * M := by grw [big.2.1, mul_assoc]
    refine ⟨q, by fun_prop, sum ▸ (tests c _ n b (sum ▸ fun z => mul_nonneg ρ.nonneg ((h.1 _).trans (le _))) F w (x.trans m) l).mono x, fun _ => le _, ?_,
      fun m => by rwa [e m] at eq⟩
    have k (j) : ∫ z, c j * f j z ≤ B * M * |Rules.mass (f j)| := by grw [MeasureTheory.integral_const_mul, ← b j, ← abs_mul]; exact le_abs_self _
    simp only [← sum, Rules.mass, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    grw [MeasureTheory.integral_finsetSum _ fun j _ => (Zeros.flowTestFunctions.isBdd (mem j)).integrable.const_mul _, Finset.sum_le_sum fun j _ => k j, ← Finset.mul_sum]
    nlinarith [big.2.2]
  refine ⟨D * B, mul_pos big.1 p, fun {M φ} h => ⟨?_, fun F _ m l => (good h F.raw m l).ge⟩⟩
  obtain ⟨F, l⟩ := Q.curve.square.exists_wide (max (D * B * M) (mass φ + 1))
  rw [max_le_iff] at l
  exact F.finite_of_bundle₂ h.isOpen.raw (by rw [mass_comp_out]; linarith) le_rfl (good h F l.1 le_rfl).bdl

end RankTwoForms.Square.Margins

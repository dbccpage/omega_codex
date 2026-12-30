import Gln.PadicHodgeTheory.PeriodRings.KummerTower
import Gln.PadicHodgeTheory.PeriodRings.LogarithmEigenvectors

open WittVector NNReal Filter Topology Matrix
noncomputable section
namespace PeriodRingTheory

variable {p : ℕ} [Fact p.Prime] {O K : Type} [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
  [Field K] [CharZero K] [Algebra O K] [IsFractionRing O K]
  [CharP (IsLocalRing.ResidueField O) p] [PerfectField (IsLocalRing.ResidueField O)]

local notation "R" => AlgClosureIntegers O K
local notation "C" => CompletedAlgebraicClosure O K
local notation "B" => BB p (AlgClosureIntegers O K) (CompletedAlgebraicClosure O K)

theorem kummerCocycle_mul₆ {ϖ : PreTilt R p} (h : ϖ ≠ 0) (g g' : GalK K) :
    kummerCocycle₄ ϖ (g * g') = kummerCocycle₄ ϖ g * g • kummerCocycle₄ ϖ g' :=
  mul_right_cancel₀ h (by
    rw [← smul_eq_kummerCocycle_mul, mul_smul, smul_eq_kummerCocycle_mul ϖ g', smul_mul', smul_eq_kummerCocycle_mul ϖ g]
    ring)

theorem norm_sharp_sub_one_lt {η : PreTilt R p} (h : sharp p R C η = 1) :
    ‖sharp p R C (η - 1)‖ < 1 :=
  norm_sharp_sub_lt.2 (by simp [h])

theorem sharp_kummerCocycle_eq_one_of_smul_eq {ϖ : PreTilt R p} (h : ϖ ≠ 0) {g : GalK K}
    (hg : g • sharp p R C ϖ = sharp p R C ϖ) : sharp p R C (kummerCocycle₄ ϖ g) = 1 := by
  rw [← sharp_smul, smul_eq_kummerCocycle_mul, map_mul] at hg
  exact (mul_eq_right₀ (mt sharp_eq_zero.1 h)).1 hg

theorem log_kummerCocycle_mul {ϖ : PreTilt R p} (h : ϖ ≠ 0) {g g' : GalK K}
    (hg : g • sharp p R C ϖ = sharp p R C ϖ) (hg' : g' • sharp p R C ϖ = sharp p R C ϖ) :
    lg p R C (kummerCocycle₄ ϖ (g * g')) = lg p R C (kummerCocycle₄ ϖ g) + g • lg p R C (kummerCocycle₄ ϖ g') := by
  have h1 := sharp_kummerCocycle_eq_one_of_smul_eq h hg'
  rw [kummerCocycle_mul₆ h, smul_teichmullerLog g (norm_sharp_sub_one_lt h1), teichmullerLog_mul
    (norm_sharp_sub_one_lt (sharp_kummerCocycle_eq_one_of_smul_eq h hg))
    (norm_sharp_sub_one_lt (by rw [sharp_smul, h1, smul_one]))]

theorem eventually_norm_log_kummerCocycle_lt {ϖ : PreTilt R p} (h : ϖ ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ g : GalK K in 𝓝 1, g • sharp p R C ϖ = sharp p R C ϖ → ‖lg p R C (kummerCocycle₄ ϖ g)‖ < ε := by
  have hp : 0 < ‖(p : B)‖ := norm_p_tiltCompletion_pos
  have hp1 : ‖(p : B)‖ < 1 := norm_p_tiltCompletion_lt_one
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hp1
  let x := ιb p R C (teichmuller p (rt n ϖ))
  have hx : 0 < ‖x‖ := by
    rw [norm_ιb_teichmuller, norm_pos_iff, Ne, sharp_eq_zero]
    exact fun h' => h (by rw [← tiltRoot_pow₃ n ϖ, h', zero_pow (pow_ne_zero n (Fact.out : p.Prime).ne_zero)])
  filter_upwards [Metric.tendsto_nhds.1 ((continuous_galois_smul_tiltCompletion x).tendsto 1) _ (mul_pos hp hx)]
    with g hg hϖ
  have e : g • x - x = (ιb p R C (teichmuller p (rt n (kummerCocycle₄ ϖ g))) - 1) * x := by
    rw [smul_ιb, map_teichmuller, MulSemiringAction.toRingHom_apply, smul_tiltRoot, smul_eq_kummerCocycle_mul, map_mul,
      map_mul, map_mul, sub_one_mul]
  rw [one_smul, dist_eq_norm, e, norm_mul, mul_lt_mul_iff_left₀ hx] at hg
  have h1 : ‖sharp p R C (rt n (kummerCocycle₄ ϖ g) - 1)‖ < 1 := by
    refine lt_of_pow_lt_pow_left₀ (p ^ n) zero_le_one ?_
    rw [← norm_pow, ← map_pow, sub_pow_char_pow, tiltRoot_pow₃, one_pow, one_pow]
    exact norm_sharp_sub_one (sharp_kummerCocycle_eq_one_of_smul_eq h hϖ)
  rw [← tiltRoot_pow₃ n (kummerCocycle₄ ϖ g), teichmullerLog_pow₂ h1, norm_mul, Nat.cast_pow, norm_pow]
  exact (mul_le_of_le_one_right (by positivity) ((norm_teichmullerLog_le h1 hg.le).trans hp1.le)).trans_lt hn

theorem continuousOn_log_kummerCocycle {ϖ : PreTilt R p} (h : ϖ ≠ 0) :
    ContinuousOn (fun g : GalK K => lg p R C (kummerCocycle₄ ϖ g)) {g | g • sharp p R C ϖ = sharp p R C ϖ} := by
  refine fun g hg => Metric.tendsto_nhds.2 fun ε hε => ?_
  have : Tendsto (g⁻¹ * ·) (𝓝 g) (𝓝 1) := inv_mul_cancel g ▸ (continuous_const_mul g⁻¹).tendsto g
  filter_upwards [nhdsWithin_le_nhds (this.eventually (eventually_norm_log_kummerCocycle_lt h hε)),
    self_mem_nhdsWithin] with g' h1 hg'
  have h2 : (g⁻¹ * g') • sharp p R C ϖ = sharp p R C ϖ := by
    rw [mul_smul, hg', inv_smul_eq_iff, hg]
  rw [dist_eq_norm, ← mul_inv_cancel_left g g', log_kummerCocycle_mul h hg h2, add_sub_cancel_left, norm_smul_tiltCompletion]
  exact h1 h2

end PeriodRingTheory

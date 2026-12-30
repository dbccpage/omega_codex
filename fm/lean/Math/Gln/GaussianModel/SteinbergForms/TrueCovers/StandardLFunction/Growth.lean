import Gln.GaussianModel.SteinbergForms.TrueCovers.StandardLFunction.TestFunctions
import Gln.GaussianModel.Foundations.Zeros.EulerProduct.OrderOne

noncomputable section
namespace SteinbergForms.Actual.Linear
open NumberField GaussianFoundations.Ideles Real Analysis.Standard
open MeasureTheory hiding integral
open Automorphic.Tate (psi Rapid finVol tr)
open GaussianFoundations.Zeros.LFun (IsEntireOfOrderOne)
open scoped Classical FourierTransform

variable [Rank] {S : Finset (Place F)} {Φ : AdelicMatrices → ℂ} {φ : AdelicMatricesˣ → ℂ} {N : ℕ} {t p : ℝ}

def IsSteep (Φ : AdelicMatrices → ℂ) : Prop := ∀ R ≥ 0, ∃ C, ∀ x, exp (R * ‖infinite x‖) * ‖Φ x‖ ≤ C

theorem IsSteep.shift (h : IsSteep Φ) (y) (u : AdelicMatrices → Circle) : IsSteep fun x => Φ (x - y) * u x := fun R r =>
  have ⟨C, b⟩ := h R r
  ⟨exp (R * ‖infinite y‖) * C, fun x => by
    grw [← b (x - y), norm_mul, Circle.norm_coe, mul_one, ← mul_assoc, ← exp_add, ← mul_add, map_sub, ← norm_le_norm_add_norm_sub']⟩

theorem isSteep_base (p : 0 < t) : IsSteep (base S N (gauss t ·)) := fun _ r => (gauss_le p r).imp fun _ b x => le_trans (by
  gcongr; unfold base; split
  exacts [(Complex.norm_of_nonneg (exp_pos _).le).le, norm_zero.trans_le (exp_pos _).le]) (b (infinite x))

set_option synthInstance.maxSize 512 in
theorem isSteep_transform (p : 0 < t) : IsSteep (transform (base S N (gauss t ·))) := fun R r => by
  have b (ξ) : ‖infinite ξ‖ ≤ ‖fun i => arch (pairing ξ i)‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun p =>
    le_trans (by simp [pairing_apply, infinite_apply]) (norm_le_pi_norm _ p.swap)
  obtain ⟨C, l⟩ := fourier_gauss_le (volume : Measure Inf) p r
  let h (y : AdelicMatrixIndex → Adele F) : ℂ := if coords.symm y ∈ lattice S N then 1 else 0
  refine ⟨C * ∫ y, ‖h y‖ ∂.pi fun _ => finVol F, fun ξ => ?_⟩
  grw [← transform_eq, b]
  generalize pairing ξ = η
  have k (y) : base S N (gauss t ·) (coords.symm (Automorphic.Tate.joinArch y)) * psi (-(η ⬝ᵥ Automorphic.Tate.joinArch y)) =
      (gauss t y.1 * 𝐞 (-tr ((fun i => arch (η i)) ⬝ᵥ y.1)) : ℂ) * (h y.2 * psi (withArch 0 (-(η ⬝ᵥ y.2)))) := by
    rw [Automorphic.Tate.coe_psi_split, mul_mul_mul_comm]; congr 1
    · have : coords.symm (Automorphic.Tate.joinArch y) ∈ lattice S N ↔ coords.symm y.2 ∈ lattice S N := lattice_congr (by simp)
      simp only [base, this, h, mul_boole]; congr 3; ext1; simp [infinite_apply]
    · congr 3
      · simp [dotProduct]
      · exact Adele.ext (by simp) (by simp [dotProduct])
  rw [Automorphic.Tate.transform, Automorphic.Tate.integral_split_pi]
  simp only [k]
  rw [integral_prod_mul (fun u : Inf => (gauss t u * 𝐞 (-tr ((fun i => arch (η i)) ⬝ᵥ u)) : ℂ)) fun y => h y * psi (withArch 0 (-(η ⬝ᵥ y))), norm_mul, ← mul_assoc]
  generalize (fun i => arch (η i)) = y
  have := l ⟨⟨fun u => tr (y ⬝ᵥ u), by simp⟩, by simp⟩ (star y) ((norm_star y).symm ▸ Automorphic.Tate.sq_le_tr_pi y)
  rw [norm_star] at this
  exact mul_le_mul this ((norm_integral_le_integral_norm _).trans (by simp)) (norm_nonneg _) (le_trans (by positivity) this)

theorem exists_size_le (z : N ≠ 0) : ∃ C ≥ 0, ∃ A ≥ 0, ∀ g : AdelicMatricesˣ, (∀ i, N * coords g.1 i ∈ integral F) → log (size g) ≤ C + A * log (1 + ‖infinite g‖) := by
  refine ⟨_, abs_nonneg (log ((Fintype.card (Equiv.Perm (Fin n)) * N ^ n) ^ Module.finrank ℚ F)), n * Module.finrank ℚ F, by positivity, fun g h => ?_⟩
  have := inorm_le (x := diag (.mk0 (N : F) (by simpa)) ^ n * det g) (r := Fintype.card (Equiv.Perm (Fin n)) * (N * (1 + ‖infinite g‖)) ^ n) (by
    rw [show Units.val _ = ((N : Adele F) • g.1).det by rw [Matrix.det_smul, Units.val_mul, Units.val_pow_eq_pow_val, diag_val]; simp, Matrix.det_apply]
    refine ⟨?_, sum_mem fun σ _ => zsmul_mem (prod_mem fun i _ => h (σ i, i)) _⟩
    rw [map_sum, ← nsmul_eq_mul]
    refine (norm_sum_le ..).trans (Finset.sum_le_card_nsmul _ _ _ fun σ _ => ?_)
    rw [Units.smul_def, map_zsmul, ← Units.smul_def, norm_units_zsmul, map_prod, ← Fin.prod_const]
    refine (Finset.norm_prod_le' _ Finset.univ_nonempty _).trans (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_)
    rw [Matrix.smul_apply, smul_eq_mul, Automorphic.Tate.norm_arch_nat_mul]; gcongr
    exact le_add_of_nonneg_of_le zero_le_one (norm_le_pi_norm (infinite g) (σ i, i))) ∅
  rw [map_mul, map_pow, inorm_diag, one_pow, one_mul, Finset.prod_empty, mul_one, mul_pow (N : ℝ), ← mul_assoc, mul_pow, ← pow_mul] at this
  grw [log_le_log (size_pos g) this, log_mul (by positivity) (by positivity), log_pow (1 + _), Nat.cast_mul, ← le_abs_self]

theorem IsRapid.size_le (r : IsRapid Φ) (l : 1 < p) : ∃ R ≥ 0, ∀ g : AdelicMatricesˣ, Φ g ≠ 0 → ∀ x ≥ 0, size g ^ x ≤ exp (x ^ p) * (exp R * exp (R * ‖infinite g‖)) := by
  obtain ⟨N, z, s⟩ := r.support
  obtain ⟨C, c, A, a, h⟩ := exists_size_le z
  obtain ⟨q, k⟩ : ∃ q, p.HolderConjugate q := ⟨_, .conjExponent l⟩
  have pos := k.symm.pos
  refine ⟨(C + A * q) ^ q, by positivity, fun g ne x b => ?_⟩
  have : log (size g) ≤ (C + A * q) * (1 + ‖infinite g‖) ^ q⁻¹ := by
    grw [h g (s _ (by simpa)), log_le_rpow_div (by positivity) (inv_pos.2 pos), div_inv_eq_mul]
    nlinarith [one_le_rpow (x := 1 + ‖infinite g‖) (by simp) (inv_pos.2 pos).le]
  grw [rpow_def_of_pos (size_pos g), ← exp_add, ← exp_add, exp_le_exp, this, mul_comm _ x, young_inequality_of_nonneg b (by positivity) k,
    div_le_self (by positivity) l.le, div_le_self (by positivity) k.symm.lt.le]
  rw [mul_rpow (by positivity) (by positivity), rpow_inv_rpow (by positivity) pos.ne', mul_one_add]

theorem Converges.part_le (c : Converges Φ φ) (h : IsSteep Φ) {B} (o : MeasurableSet B) (big : ∀ g ∈ B, 1 ≤ size g) (l : 1 < p) :
    ∃ C, ∀ x ≥ 0, ∀ s : ℂ, s.re ≤ x + 1 → ‖∫ g in B, term Φ φ s g‖ ≤ C * exp (x ^ p) := by
  obtain ⟨R, r, b⟩ := c.rapid.size_le l
  have := c.rapid.continuous
  have k : Converges (fun x => exp (R * ‖infinite x‖) * Φ x) φ := ⟨⟨by fun_prop, c.rapid.support.imp fun _ s => ⟨s.1, fun y z => s.2 y (right_ne_zero_of_mul z)⟩,
    fun k => (h (k + R) (by positivity)).imp fun C b => coords.surjective.forall.2 fun x => by
      grw [← b x, one_add_pow_le (norm_nonneg _), ContinuousLinearEquiv.symm_apply_apply, norm_mul, Complex.norm_of_nonneg (exp_pos _).le, add_mul, exp_add, mul_assoc]
      rfl⟩, c.2, c.3⟩
  refine ⟨_, fun x z s l => (norm_integral_le_of_norm_le (((k.integrable (s := n + 2) (by simp)).norm.mul_const (exp R)).mul_const _).restrict <|
    ae_restrict_of_forall_mem o fun g i => ?_).trans (integral_mul_const ..).le⟩
  by_cases e : Φ g = 0
  · simp [term, e]
  grw [norm_term_shift (n + 2), rpow_le_rpow_of_exponent_le (big g i) (z := x) (by simp; linarith [m.cast_nonneg (α := ℝ)]), b g e x z]
  simp only [norm_term, norm_mul, Complex.norm_of_nonneg (exp_pos _).le]; apply le_of_eq; ring

theorem orderOne_zeta (h : IsBounded φ) (b : IsBalanced Φ) (p : IsSteep Φ) (q : IsSteep (transform Φ)) (x c) : IsEntireOfOrderOne fun s => c * zeta Φ φ x s := by
  refine ⟨(differentiable_zeta h b x).const_mul c, fun ε e => ?_⟩
  obtain ⟨A, p⟩ := (h.direct b.1 x).part_le p measurable_large (fun _ => id) (lt_add_of_pos_right 1 e)
  obtain ⟨B, q⟩ := (h.dual b.1 x).part_le q measurable_larger (fun _ l => (Set.mem_Ioi.1 l).le) (lt_add_of_pos_right 1 e)
  exact ⟨‖c‖ * (A + B), fun s => (norm_mul_le_of_le le_rfl <| norm_add_le_of_le (p _ (norm_nonneg s) s (by linarith [s.re_le_norm])) <|
    q _ (norm_nonneg s) _ (by simp; linarith [abs_le.1 s.abs_re_le_norm])).trans_eq (by ring)⟩

end SteinbergForms.Actual.Linear

import Gln.GaussianModel.SteinbergForms.Automorphic.StandardLFunction.TestFunctions
import Gln.GaussianModel.Foundations.Zeros.EulerProduct.OrderOne

noncomputable section
namespace SteinbergForms.Analysis.Standard
open NumberField GaussianFoundations.Ideles Real
open MeasureTheory hiding integral
open Automorphic.Tate (psi Rapid finVol tr)
open GaussianFoundations.Zeros.LFun (IsEntireOfOrderOne)
open scoped Classical FourierTransform

variable [Datum] {f : Frame} {Φ : AlgebraAdeles → ℂ} {φ : AlgebraAdelesˣ → ℂ} {N : ℕ} {t p : ℝ}

def IsSteep (Φ : AlgebraAdeles → ℂ) : Prop := ∀ R ≥ 0, ∃ C, ∀ x, exp (R * ‖comp arch x‖) * ‖Φ x‖ ≤ C

theorem IsSteep.shift (h : IsSteep Φ) (y) (u : AlgebraAdeles → Circle) : IsSteep fun x => Φ (x - y) * u x := fun R r =>
  have ⟨C, b⟩ := h R r
  ⟨exp (R * ‖comp arch y‖) * C, fun x => by
    grw [← b (x - y), norm_mul, Circle.norm_coe, mul_one, ← mul_assoc, ← exp_add, ← mul_add, map_sub, ← norm_le_norm_add_norm_sub']⟩

theorem isSteep_base (p : 0 < t) : IsSteep (base f N (gauss t)) := fun _ r => (gauss_le p r).imp fun _ b x => le_trans (by
  gcongr; unfold base; split
  exacts [(Complex.norm_of_nonneg (exp_pos _).le).le, norm_zero.trans_le (exp_pos _).le]) (b (comp arch x))

set_option synthInstance.maxSize 512 in
theorem isSteep_transform (p : 0 < t) : IsSteep (transform (base f N (gauss t))) := fun R r => by
  obtain ⟨c, ne, e⟩ := exists_transform_eq
  obtain ⟨B, z, b⟩ : ∃ B ≥ 0, ∀ ξ, ‖comp arch ξ‖ ≤ ‖fun i => arch (pairing (Adele F) ξ i)‖ * B :=
    ⟨∑ i, ‖comp arch ((pairing _).symm (Pi.single i 1))‖, by positivity, fun ξ => le_trans (by
      simp only [← map_smul, ← map_sum, ← pi_eq_sum_univ', LinearEquiv.symm_apply_apply, le_rfl]) (norm_comp_sum arch (pairing _ ξ) _)⟩
  obtain ⟨C, l⟩ := fourier_gauss_le (volume : Measure Inf) p (mul_nonneg r z)
  let h (y : Fin (n ^ 2) → Adele F) : ℂ := if Alg.coords.symm y ∈ lattice f N then 1 else 0
  refine ⟨C * (∫ y, ‖h y‖ ∂.pi fun _ => finVol F) / ‖c‖, fun ξ => ?_⟩
  grw [le_div_iff₀' (by simpa), mul_left_comm, ← norm_mul, ← e, b]
  generalize pairing _ ξ = η
  have k (y) : base f N (gauss t) (Alg.coords.symm (Automorphic.Tate.joinArch y)) * psi (-(η ⬝ᵥ Automorphic.Tate.joinArch y)) =
      (gauss t y.1 * 𝐞 (-tr ((fun i => arch (η i)) ⬝ᵥ y.1)) : ℂ) * (h y.2 * psi (withArch 0 (-(η ⬝ᵥ y.2)))) := by
    rw [Automorphic.Tate.coe_psi_split, mul_mul_mul_comm]; congr 1
    · have : Alg.coords.symm (Automorphic.Tate.joinArch y) ∈ lattice f N ↔ Alg.coords.symm y.2 ∈ lattice f N := by
        have same (v) : part v (Alg.coords.symm (Automorphic.Tate.joinArch y)) = part v (Alg.coords.symm y.2) := Alg.coords.injective (by ext1; simp)
        exact and_congr (by simp only [mem_order, mat_apply, same]) (by simp)
      simp only [base, this, h, mul_boole]; congr 3; ext1; simp [comp_apply]
    · congr 3
      · simp [dotProduct]
      · exact Adele.ext (by simp) (by simp [dotProduct])
  rw [Automorphic.Tate.transform, Automorphic.Tate.integral_split_pi]
  simp only [k]
  rw [integral_prod_mul (fun u : Inf => (gauss t u * 𝐞 (-tr ((fun i => arch (η i)) ⬝ᵥ u)) : ℂ)) fun y => h y * psi (withArch 0 (-(η ⬝ᵥ y))), norm_mul, ← mul_assoc]
  generalize (fun i => arch (η i)) = y
  have := l ⟨⟨fun u => tr (y ⬝ᵥ u), by simp⟩, by simp⟩ (star y) ((norm_star y).symm ▸ Automorphic.Tate.sq_le_tr_pi y)
  rw [norm_star, mul_right_comm R, mul_assoc R] at this
  exact mul_le_mul this ((norm_integral_le_integral_norm _).trans (by simp)) (norm_nonneg _) (le_trans (by positivity) this)

theorem exists_size_le (z : N ≠ 0) : ∃ C ≥ 0, ∃ A ≥ 0, ∀ g : AlgebraAdelesˣ, (∀ i, N * Alg.coords g.1 i ∈ integral F) → log (size g) ≤ C + A * log (1 + ‖comp arch g‖) := by
  have k := (isCompact_univ_pi fun _ => Automorphic.Tate.isCompact_nat_mul (F := F) z N).image (continuous_reducedNorm₃.comp (Alg.coords (B := D) (R := Adele F)).symm.continuous)
  obtain ⟨Q, ne, i⟩ := Automorphic.Tate.exists_denominator_compact k
  obtain ⟨B, b⟩ := k.exists_bound_of_continuousOn (f := fun z => arch (Q * z : Adele F)) (Continuous.continuousOn (by fun_prop))
  have d := Module.finrank_pos (R := ℚ) (M := F)
  refine ⟨_, abs_nonneg (B ^ Module.finrank ℚ F), n * Module.finrank ℚ F, by positivity, fun g h => ?_⟩
  set t := n * Module.finrank ℚ F * log (1 + ‖comp arch g‖)
  have o : reducedNorm₂ (ray (-t) * g).1 ∈ reducedNorm₂ ∘ (Alg.coords (B := D) (R := Adele F)).symm '' Set.univ.pi fun _ => {z | N * z ∈ cube F N} := by
    refine ⟨Alg.coords (ray (-t) * g).1, fun i _ => ?_, by simp only [Function.comp, ContinuousLinearEquiv.symm_apply_apply]⟩
    rw [Units.val_mul, ray, val_central, ← Algebra.smul_def, map_smul, Pi.smul_apply, smul_eq_mul]
    refine ⟨?_, fun v => by simpa only [map_mul, ev_realIdele, one_mul] using h i v⟩
    rw [Automorphic.Tate.norm_arch_nat_mul, map_mul, arch_realIdele, ← Algebra.smul_def, norm_smul_of_nonneg (exp_pos _).le,
      show - -(-t / n) / Module.finrank ℚ F = -log (1 + ‖comp arch g‖) by simp only [t]; field_simp, exp_neg, exp_log (by positivity)]
    exact mul_le_of_le_one_right N.cast_nonneg (inv_mul_le_one_of_le₀ (le_add_of_nonneg_of_le zero_le_one (norm_le_pi_norm (comp arch g) i)) (by positivity))
  have := inorm_le (x := diag (.mk0 (Q : F) (by simpa)) * det (ray (-t) * g)) (r := B)
    (by rw [Units.val_mul, diag_val, Units.val_mk0, map_natCast]; exact ⟨b _ o, i _ o⟩) ∅
  rw [map_mul, inorm_diag, one_mul, Finset.prod_empty, mul_one] at this
  have := ((log_le_self (size_pos (ray (-t) * g)).le).trans this).trans (le_abs_self _)
  rw [map_mul, log_mul (size_pos _).ne' (size_pos _).ne', size_ray, log_exp] at this; linarith

theorem IsRapid.size_le (r : IsRapid Φ) (l : 1 < p) : ∃ R ≥ 0, ∀ g : AlgebraAdelesˣ, Φ g ≠ 0 → ∀ x ≥ 0, size g ^ x ≤ exp (x ^ p) * (exp R * exp (R * ‖comp arch g‖)) := by
  obtain ⟨N, z, s⟩ := r.support
  obtain ⟨C, c, A, a, h⟩ := exists_size_le z
  obtain ⟨q, k⟩ : ∃ q, p.HolderConjugate q := ⟨_, .conjExponent l⟩
  have pos := k.symm.pos
  refine ⟨(C + A * q) ^ q, by positivity, fun g ne x b => ?_⟩
  have : log (size g) ≤ (C + A * q) * (1 + ‖comp arch g‖) ^ q⁻¹ := by
    grw [h g (s _ (by simpa)), log_le_rpow_div (by positivity) (inv_pos.2 pos), div_inv_eq_mul]
    nlinarith [one_le_rpow (x := 1 + ‖comp arch g‖) (by simp) (inv_pos.2 pos).le]
  grw [rpow_def_of_pos (size_pos g), ← exp_add, ← exp_add, exp_le_exp, this, mul_comm _ x, young_inequality_of_nonneg b (by positivity) k,
    div_le_self (by positivity) l.le, div_le_self (by positivity) k.symm.lt.le]
  rw [mul_rpow (by positivity) (by positivity), rpow_inv_rpow (by positivity) pos.ne', mul_one_add]

theorem Converges.part_le (c : Converges Φ φ) (h : IsSteep Φ) {B} (o : MeasurableSet B) (big : ∀ g ∈ B, 1 ≤ size g) (l : 1 < p) :
    ∃ C, ∀ x ≥ 0, ∀ s : ℂ, s.re ≤ x + 1 → ‖∫ g in B, term Φ φ s g‖ ≤ C * exp (x ^ p) := by
  obtain ⟨R, r, b⟩ := c.rapid.size_le l
  have := c.rapid.continuous
  have k : Converges (fun x => exp (R * ‖Standard.comp arch x‖) * Φ x) φ := ⟨⟨by fun_prop, c.rapid.support.imp fun _ s => ⟨s.1, fun y z => s.2 y (right_ne_zero_of_mul z)⟩,
    fun k => (h (k + R) (by positivity)).imp fun C b => (Alg.coords (B := D) (R := Adele F)).surjective.forall.2 fun x => by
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
  exact ⟨‖c‖ * (A + ‖covolume‖ * B), fun s => (norm_mul_le_of_le le_rfl <| norm_add_le_of_le (p _ (norm_nonneg s) s (by linarith [s.re_le_norm])) <|
    norm_mul_le_of_le le_rfl (q _ (norm_nonneg s) _ (by simp; linarith [abs_le.1 s.abs_re_le_norm]))).trans_eq (by ring)⟩

end SteinbergForms.Analysis.Standard

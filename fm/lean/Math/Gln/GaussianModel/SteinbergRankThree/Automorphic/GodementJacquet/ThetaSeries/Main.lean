import Gln.GaussianModel.SteinbergRankThree.Automorphic.GodementJacquet.ThetaSeries.Continuation
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GodementJacquet.EulerProduct.Satake
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.Eigenforms.Chambers
import Gln.GaussianModel.Foundations.Hecke.LaplaceTransforms

noncomputable section

namespace SteinbergRankThree.Analysis.Standard.Theta

open NumberField GaussianFoundations.Ideles Filter ComplexConjugate
open MeasureTheory hiding integral
open Euler (gl step compact spherical)

variable [Datum] (f : Statement.Eigenform E D) {v : Place E}

def form : AdelicAlgebraˣ → ℂ := f.φ

theorem form_left (δ g) : form f (rational δ * g) = form f g := f.left δ g
theorem form_scalar (z g) : form f (scalar z * g) = f.ω z * form f g := f.central z g
theorem exists_form_ne : ∃ g, form f g ≠ 0 := Function.ne_iff.1 f.ne_zero
@[fun_prop] theorem continuous_form : Continuous (form f) := f.continuous

theorem periodic_norm : Periodic (‖form f ·‖) := ⟨by fun_prop, by simp [form_left], by simp [form_scalar]⟩

theorem bounded : ∃ C, ∀ g, ‖form f g‖ ≤ C := by simpa using (periodic_norm f).bounded

theorem isForm (s : f.Steinberg lam) : IsForm (form f) := by
  obtain ⟨ι, a⟩ := s
  have iso := norm_completionEquiv_symm embL norm_embL
  let j : GL (Fin 3) ℚ_[ℓ] →* AdelicAlgebraˣ := (gl ι).comp ((MulAut.conj (Forms.reverseAt ℓ)).trans (Forms.glEquiv equivL.symm)).toMonoidHom
  refine ⟨f.continuous, bounded f, f.left, Option (Fin ℓ), inferInstance, inferInstance, fun i => j (i.elim 1 (adjacentAt ℓ ·)).toGL,
    fun _ => SL3.map_eq_one (det.comp (j.comp Matrix.SpecialLinearGroup.toGL)) _, fun g => ?_⟩
  have c : Forms.IsCochain fun s => form f (g * j s) := Forms.isCochain iso (φ := fun x => form f (g * gl ι x))
    (fun x k m => by rw [map_mul, ← mul_assoc]; exact (a _).1 k m)
    fun x m e => by simp only [map_mul, ← mul_assoc]; exact (a _).2 ℓ m (Forms.valuation_prime iso) e
  simpa [Finset.sum_range] using c.sum 1 0

theorem form_step (h : v ∉ f.S) (g) : form f (g * gl (f.ι v h) (step v 3)) = f.ω (primeIdele v) * form f g := by
  rw [← form_scalar, scalar_comm]; congr 2; ext
  have : (step v 3).1 - 1 = algebraMap (v.adicCompletion E) _ (Euler.pi v - 1) := by
    rw [map_sub, map_one, Euler.val_step, Matrix.algebraMap_eq_diagonal]; congr! 2; ext1; simp
  rw [Euler.val_gl, this, Euler.emb_algebraMap, ← map_one (algebraMap (Adele E) AdelicAlgebra), ← map_add, val_scalar]
  refine congrArg _ (Adele.ext (by simp) fun w => ?_)
  obtain rfl | n := eq_or_ne w v
  · rw [ev_primeIdele]; simp [Euler.pi]
  · simp [ev_primeIdele_ne n, ev_adeleAt_ne n]

theorem prod_eq (h : v ∉ f.S) : ∏ i, f.α v i = f.ω (primeIdele v) := by
  have s : Euler.Satake _ (form f) _ := Euler.satake f h
  obtain ⟨X, T, k, n, e⟩ := s.mean 3
  obtain ⟨g, z⟩ := exists_form_ne f
  have := e g
  simp only [map_mul, ← mul_assoc g, form_step, s.unramified _ _ (k _).2, Finset.sum_const, nsmul_eq_mul] at this
  exact (Fin.prod_univ_three _).trans (mul_right_cancel₀ z (mul_left_cancel₀ n this)).symm

theorem central : ∃ ψ : Hecke E, ∀ᶠ v in cofinite, ∏ i, f.α v i = ψ.χ v.asIdeal := by
  obtain ⟨g, z⟩ := exists_form_ne f
  let χ : Global := ⟨QuotientGroup.lift _ f.ω.toMonoidHom (by
    rintro _ ⟨a, rfl⟩
    exact Circle.ext ((mul_eq_right₀ z).1 ((form_scalar f (diag a) g).symm.trans (by rw [scalar_diag, form_left])))),
      continuous_quot_lift _ f.ω.continuous⟩
  refine (GaussianFoundations.HeckeCharacters₂.exists_matches χ).imp fun ψ m => ?_
  filter_upwards [f.S.eventually_cofinite_notMem, (Ideal.finite_factors ψ.ne_bot).eventually_cofinite_notMem] with v h n
  rw [prod_eq f h]
  exact m v _ (Ideal.isCoprime_iff_sup_eq.2 (v.isMaximal.1.2 _ (left_lt_sup.2 (mt Ideal.dvd_iff_le.2 n)))) <| by
    rw [Units.val_mk0, valued_algebraMap, v.valuation_of_algebraMap, intValuation_uniformiser]

theorem spherical_two (h : v ∉ f.S) : spherical (pnorm v) (f.α v) 2 = (∏ i, f.α v i) * conj (spherical (pnorm v) (f.α v) 1) := by
  have s : Euler.Satake _ (form f) _ := Euler.satake f h
  obtain ⟨μ, _, r, pos⟩ := exists_mean
  let P (y) := ∫ g, form f (g * y) * conj (form f g) ∂μ
  have p (y) : Periodic fun g => form f (g * y) * conj (form f g) := ⟨by fun_prop, by simp [mul_assoc, form_left], fun z g => by
    rw [mul_assoc _ g, form_scalar, form_scalar, map_mul, mul_mul_mul_comm, Complex.mul_conj']; simp⟩
  have z : P 1 ≠ 0 := fun z => by
    have q : Periodic (‖form f ·‖ ^ 2) := ⟨by fun_prop, by simp [form_left], by simp [form_scalar]⟩
    obtain ⟨g, n⟩ := exists_form_ne f
    simp only [P, mul_one, Complex.mul_conj', ← Complex.ofReal_pow, integral_complex_ofReal, Complex.ofReal_eq_zero] at z
    simpa [n] using congrFun (pos _ q ((integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) (q.integrable μ)).1 z)) g
  have e (i) : P (gl (f.ι v h) (step v i)) = spherical (pnorm v) (f.α v) i * P 1 := by
    obtain ⟨X, T, k, n, e⟩ := s.mean i
    have a (x) : P (gl (f.ι v h) (step v i)) = P (gl (f.ι v h) (k x * step v i)) :=
      (r _ (p _) (gl (f.ι v h) (k x))).symm.trans (by simp only [P, map_mul, mul_assoc, s.unramified _ _ (k x).2])
    refine mul_left_cancel₀ n ?_
    rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_congr rfl fun x _ => a x, ← integral_finsetSum _ fun _ _ => (p _).integrable μ]
    simp only [← Finset.sum_mul, e, mul_assoc, integral_const_mul, P, mul_one]
  obtain ⟨w, m, c⟩ : ∃ w ∈ compact _, step v 1 * w * step v 2 = step v 3 * w := by
    refine ⟨.mkOfDetNeZero !![0, 0, 1; 0, 1, 0; 1, 0, 0] (by simp [Matrix.det_fin_three]),
      Euler.mem_compact.2 (by simp [Matrix.det_fin_three, Euler.mem_whole, Fin.forall_fin_succ]), Units.ext (Matrix.ext ?_)⟩
    simp only [Units.val_mul, Euler.val_step, Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp [Fin.forall_fin_succ]
  have o : conj (P 1) = P 1 := by simp [P, ← integral_conj, mul_comm]
  refine mul_right_cancel₀ z ?_
  rw [← e, mul_assoc, ← o, ← map_mul, ← e, prod_eq f h, ← integral_conj, ← integral_const_mul]
  refine (r _ (p _) (gl (f.ι v h) (step v 1 * w))).symm.trans (integral_congr_ae (.of_forall fun g => ?_))
  beta_reduce
  rw [mul_assoc g, ← map_mul, c]
  simp only [map_mul, ← mul_assoc g, s.unramified _ _ m, form_step, Complex.conj_conj]; ring

theorem unitary (h : v ∉ f.S) : IsUnitary (f.α v) := by
  have n : ‖∏ i, f.α v i‖ = 1 := by rw [prod_eq f h, Circle.norm_coe]
  have z (i) : f.α v i ≠ 0 := Finset.prod_ne_zero_iff.1 (norm_ne_zero_iff.1 (n ▸ one_ne_zero)) i (Finset.mem_univ _)
  have e := spherical_two f h
  have a : (1 + pnorm v + pnorm v ^ 2 : ℂ) ≠ 0 := by norm_cast; simp
  have b : (pnorm v : ℂ) ≠ 0 := mod_cast (one_lt_pnorm v).ne_bot
  refine ⟨n, ?_⟩
  simp [spherical, Fin.prod_univ_three, Fin.sum_univ_three] at e ⊢
  have := z 0; have := z 1; have := z 2
  field_simp at e ⊢; linear_combination -e

theorem spherical_le (h : v ∉ f.S) (i) : ‖spherical (pnorm v) (f.α v) i‖ ≤ 1 := by
  obtain ⟨X, T, k, n, e⟩ := (Euler.satake f h).mean i
  obtain ⟨g, z⟩ := exists_form_ne f
  have b := le_ciSup (f := (‖form f ·‖)) ((bounded f).imp fun _ => Set.forall_mem_range.2)
  refine (mul_le_iff_le_one_left ((norm_pos_iff.2 z).trans_le (b g))).1 ?_
  rw [Real.mul_iSup_of_nonneg (norm_nonneg _)]
  refine ciSup_le fun g => le_of_mul_le_mul_left ?_ (norm_pos_iff.2 n)
  rw [← norm_mul, ← norm_mul]
  exact (congrArg norm (e g)).ge.trans ((norm_sum_le_of_le _ fun _ _ => b _).trans (by simp))

theorem norm_le (h : v ∉ f.S) (i) : ‖f.α v i‖ ≤ (pnorm v : ℝ) ^ 3 := by
  have q : (2 : ℝ) ≤ pnorm v := mod_cast one_lt_pnorm v
  have k {x : ℂ} (l : ‖pnorm v * x / (1 + pnorm v + pnorm v ^ 2)‖ ≤ 1) : ‖x‖ ≤ (pnorm v : ℝ) ^ 2 := by
    rw [norm_div, norm_mul, Complex.norm_natCast, show ‖(1 + pnorm v + pnorm v ^ 2 : ℂ)‖ = 1 + pnorm v + pnorm v ^ 2 by norm_cast,
      div_le_one (by positivity)] at l
    nlinarith [sq_nonneg (pnorm v - 2 : ℝ), mul_nonneg (sub_nonneg.2 q) (sq_nonneg (pnorm v : ℝ))]
  have e : f.α v i ^ 3 = (f.α v 0 + f.α v 1 + f.α v 2) * f.α v i ^ 2 -
      (f.α v 0 * f.α v 1 + f.α v 0 * f.α v 2 + f.α v 1 * f.α v 2) * f.α v i + ∏ i, f.α v i := by
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    all_goals rw [Fin.prod_univ_three]; ring
  have := (congrArg norm e).trans_le <| norm_add_le_of_le (norm_sub_le_of_le (norm_mul_le_of_le (k (spherical_le f h 1)) le_rfl)
    (norm_mul_le_of_le (k (spherical_le f h 2)) le_rfl)) (unitary f h).1.le
  rw [norm_pow, norm_pow] at this
  have a : 1 ≤ (pnorm v : ℝ) ^ 2 := by nlinarith
  refine le_trans (b := (pnorm v : ℝ) ^ 2 + 1) (not_lt.1 fun l => ?_) (by nlinarith)
  nlinarith [mul_pos (sub_pos.2 l) (show 0 < ‖f.α v i‖ ^ 2 + ‖f.α v i‖ + 1 by positivity)]

instance : HasTheta :=
  ⟨right, inv, fun b => (isBruhat_iff.1 b).2, fun r => r.integrable, continues, bounded, isForm _, fun f _ => norm_le f, fun f _ => unitary f, central⟩

end SteinbergRankThree.Analysis.Standard.Theta

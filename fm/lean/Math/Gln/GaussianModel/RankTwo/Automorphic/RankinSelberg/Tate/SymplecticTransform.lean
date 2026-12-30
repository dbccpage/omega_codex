import Gln.GaussianModel.RankTwo.Automorphic.RankinSelberg.Tate.MellinTransform

noncomputable section
namespace Automorphic.Rankin
open NumberField Filter Topology ComplexConjugate GaussianFoundations.Ideles RankTwoForms.Statement
open MeasureTheory hiding integral
open Complex (I)
open mixedEmbedding (mixedSpace)
open Matrix.GeneralLinearGroup (upperRightHom)
open scoped SchwartzMap Classical Matrix
variable {F : Type} [Field F] [NumberField F] {H : GA F → ℂ} {C : ℕ → ℝ} {Φ : (Fin 2 → Adele F) → ℂ}

def theta (H : GA F → ℂ) (Φ : (Fin 2 → Adele F) → ℂ) (c : Class F) : ℂ := ∫ y, Φ y * constTerm H (diagonalGL c.out 1 * ofRow y)

def cosetMean (H : GA F → ℂ) (c : Class F) : ℂ := ∫ g, H (g * diagonalGL c.out 1) ∂slLaw F

namespace Decays
variable (d : Decays H C)
include d

theorem cosetMean_eq {c : Class F} {t : Idele F} (z : Class F) (e : c = z ^ 2 * t) : cosetMean H c = ∫ g, H (g * diagonalGL t 1) ∂slLaw F := by
  have := d.continuous
  induction z using QuotientGroup.induction_on with | H z
  obtain ⟨⟨_, a, rfl⟩, o⟩ := QuotientGroup.mk_out_eq_mul (IdeleGroup.principalSubgroup (𝓞 F) F) (z ^ 2 * t)
  have o : c.out = z ^ 2 * t * diag a := e ▸ o
  refine ProbabilityTheory.IdentDistrib.integral_eq ⟨by fun_prop, by fun_prop, Measure.ext_of_lintegral _ fun f m => ?_⟩
  rw [lintegral_map m (by fun_prop), lintegral_map m (by fun_prop), ← IsModular.lintegral_both (P := fun g => f (H (g * diagonalGL t 1)))
    (fun γ _ g => by simp only [mul_assoc, d.left]) (by fun_prop) (δ := (diagonalGL a 1)⁻¹) (h := diagonalGL c.out 1 * diagonalGL z⁻¹ z⁻¹ * (diagonalGL t 1)⁻¹)]
  · simp only [mul_assoc, inv_mul_cancel, mul_one, d.left]
    congr with g; rw [← mul_assoc, ← diagonalGL_comm, d.central]
  simp only [map_mul, map_inv, map_diagonalGL, det_diagonalGL, map_one, mul_one, o]
  change (diag a)⁻¹ * _ = 1
  apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_inv, ofMul_pow, ofMul_one]; abel

theorem cosetMean_mk (t : Idele F) : cosetMean H t = ∫ g, H (g * diagonalGL t 1) ∂slLaw F := d.cosetMean_eq 1 (by rw [one_pow, one_mul])

theorem cosetMean_sq (z c : Class F) : cosetMean H (z ^ 2 * c) = cosetMean H c := d.cosetMean_eq z (by rw [QuotientGroup.out_eq'])

theorem cosetMean_inv (c : Class F) : cosetMean H c⁻¹ = cosetMean H c := by rw [← d.cosetMean_sq c, sq, mul_inv_cancel_right]

theorem norm_cosetMean_le (c : Class F) : ‖cosetMean H c‖ ≤ C 0 :=
  (norm_integral_le_of_norm_le_const (.of_forall fun _ => d.norm_le _)).trans (by simp)

theorem continuous_cosetMean : Continuous (cosetMean H) := by
  have := d.continuous
  simp only [(QuotientGroup.isQuotientMap_mk _).continuous_iff, Function.comp_def, d.cosetMean_mk]
  have c : Continuous fun t : Idele F => diagonalGL t 1 := continuous_diagonalGL continuous_id continuous_const
  exact continuous_of_dominated (F := fun t g => H (g * diagonalGL t 1)) (bound := fun _ => C 0) (fun _ => (this.comp (continuous_mul_const _)).measurable.aestronglyMeasurable)
    (fun _ => .of_forall fun _ => d.norm_le _) (integrable_const _) (.of_forall fun g => this.comp (c.const_mul g))

theorem measurable_theta (r : Tate.Rapid Φ) : Measurable (theta H Φ) := by
  have a : Measurable fun p : Class F × (Fin 2 → Adele F) => (ofRow p.2, p.1) := by fun_prop
  have b := (r.continuous.measurable.comp measurable_snd).fun_mul (d.continuous_constTerm.measurable.comp a)
  simp only [Function.comp_def] at b
  exact b.stronglyMeasurable.integral_prod_right'.measurable

theorem norm_theta_le {A : ℕ} {M : ℝ} (p : Spread Φ A M) (c) : ‖theta H Φ c‖ ≤ C A * M * Real.exp (A * pos c) := by
  obtain ⟨w, i, l, h⟩ := d.exists_weight p
  grw [theta, norm_integral_le_of_norm_le (i.mul_const _) (h.mono fun _ h => h c), integral_mul_const, l]

theorem pairing_eq (χ : Class F →ₜ* Circle) {s : ℂ} (l : 1 < s.re) (r : Tate.Rapid Φ) : pairing H Φ χ s = ∫ c, theta H Φ c * power χ (s - 1) c := by
  simp only [pairing, zeta, theta, ← integral_const_mul, ← integral_mul_const, ← mul_assoc]
  exact integral_integral_swap (d.integrable_prod χ l r)

theorem theta_mk (r : Tate.Rapid Φ) (t : Idele F) :
    theta H Φ t = inorm t * (∫ g, H (g * diagonalGL t 1) * ∑' v, Φ (vec v (g * diagonalGL t 1)) ∂slLaw F - Φ 0 * cosetMean H t) := by
  have := d.continuous
  have m : Measurable fun g => H (g * diagonalGL t 1) := by fun_prop
  have r' := r.vecMul (diagonalGL t 1)
  obtain ⟨i, e⟩ := IsModular.siegel (fun γ _ g => by simp only [mul_assoc, d.left]) m ⟨_, fun _ => d.norm_le _⟩ r'.continuous.measurable r'.integrable
  have a (g) : ∑' v, Φ (vec v g) = ∑' v : {v : Fin 2 → F // v ≠ 0}, Φ (vec v g) + Φ 0 := by
    rw [← (r.summable_vec g).tsum_subtype_add_tsum_subtype_compl {0}, tsum_singleton 0 fun v => Φ (vec v g), vec_zero, add_comm]; rfl
  simp only [a]; simp only [mul_add, vec_mul]
  rw [integral_add i ((Integrable.of_bound m.aestronglyMeasurable _ (.of_forall fun _ => d.norm_le _)).mul_const _), e, integral_mul_const, d.cosetMean_mk,
    mul_comm (Φ 0), add_sub_cancel_right]
  have P := preserving_vecMul (diagonalGL t 1)
  have k := integral_map (f := fun y => Φ y * constTerm H (diagonalGL (t : Class F).out 1 * ofRow y)) P.aemeasurable
    (r.continuous.measurable.mul (d.continuous_constTerm.measurable.comp (f := fun y => (ofRow y, (t : Class F))) (by fun_prop))).aestronglyMeasurable
  rw [P.map_eq, integral_smul_measure, det_diagonalGL, mul_one, ENNReal.toReal_ofReal (inv_pos.2 (inorm_pos t)).le, inv_smul_eq_iff₀ (inorm_pos t).ne'] at k
  rw [theta, k, Complex.real_smul]
  refine congrArg _ (integral_congr_ae (ae_row_ofRow.mono fun y h => ?_))
  have b : (ofRow y * diagonalGL t 1).1 1 = y ᵥ* (diagonalGL t 1).1 := by rw [Units.val_mul, Matrix.mul_apply_eq_vecMul, h]
  obtain ⟨x, o⟩ := exists_upper_mul (g := diagonalGL t 1 * ofRow ((ofRow y * diagonalGL t 1).1 1)) (h := ofRow y * diagonalGL t 1)
    (by simp only [map_mul, det_ofRow, one_mul, mul_one]) (Eq.trans (by ext1 i; rw [Units.val_mul, Matrix.mul_apply]; simp) (row_ofRow _))
  dsimp only
  rw [constTerm_out d.1, ← b, o, IsModular.constTerm_upper fun γ _ => d.left γ, mul_comm]
  simp only [constTerm, mul_assoc]

theorem theta_eq (b : Tate.Bruhat Φ) (c : Class F) :
    theta H Φ c = Complex.exp (-pos c) * (theta H (Tate.symplectic Φ) c⁻¹ - Φ 0 * cosetMean H c) + Tate.symplectic Φ 0 * cosetMean H c := by
  induction c using QuotientGroup.induction_on with | H t
  have k := IsModular.integral_mul (H := fun g => H (g * diagonalGL t⁻¹ 1) * ∑' v, Tate.symplectic Φ (vec v (g * diagonalGL t⁻¹ 1))) (h := diagonalGL t t⁻¹)
    (fun γ _ g => by
      simp only [mul_assoc, d.left, vec_rationalToAdelicGL2_mul]
      exact congrArg _ (Equiv.tsum_eq (.ofBijective _ ⟨Matrix.vecMul_injective_of_isUnit γ.isUnit, Matrix.vecMul_surjective_iff_isUnit.2 γ.isUnit⟩)
        fun v => Tate.symplectic Φ (vec v _)))
    ((d.continuous.mul b.symplectic.continuous_theta).comp (continuous_mul_const _)).stronglyMeasurable (by simp)
  have e (g) : g * diagonalGL t t⁻¹ * diagonalGL t⁻¹ 1 = diagonalGL t⁻¹ t⁻¹ * (g * diagonalGL t 1) := by
    rw [diagonalGL_comm]; simp only [mul_assoc, diagonalGL_mul, one_mul, mul_one]
  have f (v g) : vec v (diagonalGL t⁻¹ t⁻¹ * g) = t⁻¹.1 • vec v g := by
    rw [diagonalGL_comm, vec_mul, vecMul_diagonalGL]; ext1 i; fin_cases i <;> rfl
  simp only [e, f, d.central] at k
  rw [← QuotientGroup.mk_inv, d.theta_mk b.1, d.theta_mk b.symplectic.1, ← k, QuotientGroup.mk_inv, d.cosetMean_inv, ← Complex.ofReal_neg, ← Complex.ofReal_exp, ← inorm_eq_exp]
  have o : ∫ g, H (g * diagonalGL t 1) * ∑' v, Φ (vec v (g * diagonalGL t 1)) ∂slLaw F =
      ∫ g, (inorm t : ℂ)⁻¹ * (H (g * diagonalGL t 1) * ∑' v, Tate.symplectic Φ (t⁻¹.1 • vec v (g * diagonalGL t 1))) ∂slLaw F :=
    integral_congr_ae (ae_det_slLaw.mono fun g o => by dsimp only; rw [b.theta_eq, map_mul, o, one_mul, det_diagonalGL, mul_one, mul_left_comm])
  rw [o, integral_const_mul, map_inv, Complex.ofReal_inv]
  have : (inorm t : ℂ) ≠ 0 := mod_cast (inorm_pos t).ne'
  field_simp; ring

end Automorphic.Rankin.Decays

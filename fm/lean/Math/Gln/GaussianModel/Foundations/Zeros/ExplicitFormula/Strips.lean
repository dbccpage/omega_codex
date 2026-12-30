import Gln.GaussianModel.Foundations.Zeros.ExplicitFormula.UpperBound

noncomputable section
namespace GaussianFoundations.Zeros.Formula
open MeasureTheory Filter Topology Set
open Complex (I)
variable {Z : Flow} {𝓔 : Energy Z} {κ : Measure Z} {γ : Z → ℝ}

def strip (γ : Z → ℝ) (z : Z) : ℝ := (Ioo 0 1).indicator 1 (Z.pos z) * γ z

theorem tilde_strip (t : ℝ) : ‖tilde ((Ioo 0 1).indicator 1) t‖ ^ 2 ∈ Icc ((1 / 2) ^ 2 / (1 + t ^ 2)) (4 * (Real.exp (1 / 2) + 1) ^ 2 / (1 + t ^ 2)) := by
  have e : tilde ((Ioo 0 1).indicator 1) t = ∫ x in (0 : ℝ)..1, Complex.exp ((1 / 2 + t * I) * x) := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, ← integral_indicator measurableSet_Ioo, tilde]
    congr 1; ext x; by_cases h : x ∈ Ioo 0 1 <;> simp [h]
  have n : ‖Complex.exp (1 / 2 + t * I)‖ = Real.exp (1 / 2) := by simp [Complex.norm_exp]
  have d : ‖1 / 2 + t * I‖ ^ 2 = 1 / 4 + t ^ 2 := by simp [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [e, integral_exp_mul_complex (Complex.ne_zero_of_re_pos (by simp)), norm_div, div_pow ‖_‖, d]
  simp only [Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero, Complex.exp_zero]
  constructor
  · gcongr
    · grw [← norm_sub_norm_le, n, ← Real.add_one_le_exp]; simp
    · norm_num
  · grw [norm_sub_le, n, norm_one, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [sq_nonneg ((Real.exp (1 / 2) + 1) * t)]

theorem normSq_strip (σ : URep Z) (b : IsBdd (strip γ)) (h : ∀ t z, γ (Z.real t * z) = γ z) (t) :
    normSq σ.char t (strip γ) = ‖tilde ((Ioo 0 1).indicator 1) t‖ ^ 2 * ∑ i, ∑ j, ‖∫ g, γ g * σ.hom g i j ∂haar Z‖ ^ 2 := by
  rw [σ.normSq_eq_sum t b]; unfold strip
  simp only [σ.hat_pos_mul _ _ h, Matrix.smul_apply, smul_eq_mul, σ.mean_apply, norm_mul, mul_pow, Finset.mul_sum, tilde]

variable [Riemann] (J : Weights 𝓔 κ) (l : FiniteLoss κ)
include l

theorem Weights.j_one : J.j (.plain 0) = 0 := by simp [J.j_plain l, Riemann.centre]

include J

theorem Weights.fin_strip : 𝓔.Fin (strip 1) := by
  have e : strip 1 = (Z.pos ⁻¹' Ioo 0 1).indicator fun _ => 1 := funext fun _ => mul_one _
  have p : IsOpenProfile (strip (Z := Z) 1) := e ▸ ⟨indicator_nonneg (by simp), (isOpen_Ioo.preimage Z.continuous_pos).lowerSemicontinuous_indicator zero_le_one,
    ⟨1, forall_mem_range.2 (indicator_le_self' (by simp))⟩, .intro (Z.isCompact_setOf_pos_mem_Icc 0 1) fun _ n => indicator_of_notMem (fun m => n ⟨m.1.le, m.2.le⟩) _⟩
  suffices s : Summable fun π => J.m π * π.sq (strip 1) from
    (J.energy_le (J.j_one l) p fun S => div_le_div_of_nonneg_right (s.sum_le_tsum S fun π _ => J.term_nonneg (J.j_one l) p.isBdd π) zero_le_two).1
  refine (Function.Injective.summable_iff (g := Mode.plain) (fun _ _ => congrArg Mode.t) ?_).1
    ((Riemann.summable.mul_left (4 * (Real.exp (1 / 2) + 1) ^ 2)).of_nonneg_of_le (fun t => J.term_nonneg (J.j_one l) p.isBdd _) fun t => ?_)
  · rintro ⟨_, t, σ, i : σ.Irreducible, rfl⟩ n
    have (u v : σ.ι) : ∫ g, σ.hom g u v ∂haar Z = 0 := by
      simpa using i.schur_ne URep.one_irreducible (fun e => n ⟨t, by simp [Mode.plain, e]⟩) u v () ()
    simp [normSq_strip σ p.isBdd (by simp), this]
  have : (Mode.plain t).sq (strip (Z := Z) 1) = ‖tilde ((Ioo 0 1).indicator 1) t‖ ^ 2 := by
    simpa [Mode.sq, Mode.plain] using normSq_strip (.one Z) p.isBdd (by simp) t
  grw [Function.comp, Weights.m, J.j_plain l, Complex.natCast_re, this, (tilde_strip t).2]; exact le_of_eq (by ring)

theorem Weights.exists_strip {χ} (h : χ ∈ Irr Z) : 
    ∃ γ : Z → ℝ, (Continuous fun g : Z.ker => γ g) ∧ 𝓔.Fin (strip γ) ∧ (∀ t z, γ (Z.real t * z) = γ z) ∧ ∫ g, γ g * χ g ∂haar Z ≠ 0 := by
  obtain ⟨β, ⟨s, b, -, -⟩, n⟩ := ((eventually_mollifierFilter 𝓔 (Z.continuous_pos.tendsto' 1 0 Z.pos_one (Icc_mem_nhds neg_one_lt_zero one_pos))).and
    ((tendsto_mollifierFilter 𝓔 (continuous_half_inv.fun_smul (Irr.continuous h))).eventually_ne (b₂ := 0) (by simpa using Mode.dim_ne ⟨χ, 0, h⟩))).exists
  have := b.2
  have k : Continuous fun x => ((Z.real x)⁻¹, (1 : Z)) := by fun_prop
  let F (z : Z) := ∫ x in Icc (-2) 2, β (Z.real x * z)
  have f : 𝓔.Tame F := (average (μ := volume) b.1 (isCompact_Icc.image k)
    ((continuous_half_inv.comp' Z.continuous_real).integrableOn_Icc.integrable_indicator (measurableSet_Icc (a := -2) (b := 2)))
    (indicator_nonneg fun _ _ => (inv_pos.2 (half_pos' _)).le) k.measurable (fun x n => ⟨x, mem_of_indicator_ne_zero n, rfl⟩)
    (continuous_parametric_integral_of_continuous (by fun_prop) isCompact_Icc) fun z => by
      rw [← integral_indicator measurableSet_Icc]; simp [indicator_apply, move]).1
  obtain ⟨r, le⟩ := (bdd f).bdd
  have e {z} (m : Z.pos z ∈ Icc 0 1) : F z = ∫ x, β (Z.real x * z) := setIntegral_eq_integral_of_forall_compl_eq_zero fun x => Not.imp_symm fun n => by
    have := s n; simp at this; grind
  refine ⟨fun z => ∫ x, β (Z.real x * z), (f.2.comp continuous_subtype_val).congr fun g => e (by simp), ?_, fun t z => ?_, ?_⟩
  · convert (𝓔.lattice f.1 (𝓔.smul (J.fin_strip l) ((abs_nonneg _).trans (le 1))).1).2.1
    ext z
    by_cases m : Z.pos z ∈ Ioo 0 1; swap
    · simpa [strip, m] using f.nonneg z
    simpa [strip, m, ← e (Ioo_subset_Icc_self m)] using (abs_le.1 (le z)).2
  · simp only [← mul_assoc, ← Z.real_add]; exact integral_add_right_eq_self (fun x => β (Z.real x * z)) t
  · simp only [smul_smul, mul_comm (half _), mul_inv_cancel_right₀ (half_ne _)] at n
    rw [integral_split' ((bdd b).integrable_smul (Irr.continuous h))] at n
    simpa [Irr.real_mul h, integral_mul_const, integral_complex_ofReal] using n

theorem Weights.sparse {χ} (h : χ ∈ Irr Z) : Summable fun t => J.m ⟨χ, t, h⟩ / (1 + t ^ 2) := by
  obtain ⟨γ, c, f, r, n⟩ := J.exists_strip l h
  obtain ⟨σ, -, rfl⟩ := id h
  have e := normSq_strip σ (𝓔.profile f).isBdd r
  have p : 0 < ∑ i, ∑ j, ‖∫ g, γ g * σ.hom g i j ∂haar Z‖ ^ 2 := by
    simp only [URep.char, Matrix.trace, Matrix.diag, Finset.mul_sum] at n
    rw [integral_finsetSum _ fun _ _ => integrable_haar ((Complex.continuous_ofReal.comp' c).fun_mul (by fun_prop))] at n
    obtain ⟨i, m, n⟩ := Finset.exists_ne_zero_of_sum_ne_zero n
    exact Finset.sum_pos' (fun _ _ => by positivity) ⟨i, m, Finset.sum_pos' (fun _ _ => by positivity) ⟨i, m, by positivity⟩⟩
  generalize ∑ i, ∑ j, ‖∫ g, γ g * σ.hom g i j ∂haar Z‖ ^ 2 = K at e p
  refine (((J.summable (J.j_one l) f).comp_injective (i := fun t => ⟨_, t, h⟩) fun _ _ => congrArg Mode.t).mul_left (4 / K)).of_nonneg_of_le
    (fun t => div_nonneg (J.m_nonneg (J.j_one l) _) (by positivity)) fun t => ?_
  have := J.m_nonneg (J.j_one l) ⟨_, t, h⟩
  grw [Function.comp, Mode.sq, e, ← (tilde_strip t).1]; exact le_of_eq (by field_simp; norm_num)

end GaussianFoundations.Zeros.Formula

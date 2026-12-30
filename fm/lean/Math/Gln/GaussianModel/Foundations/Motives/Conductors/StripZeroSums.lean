import Gln.GaussianModel.Foundations.Motives.Conductors.CrossingMeasures

noncomputable section
namespace GaussianFoundations.Motives.Conductors
open Filter Set MeasureTheory Zeros Statement MulAction NumberField ComplexConjugate Module
open Complex (I)
open scoped Matrix Matrix.Norms.Frobenius Classical
variable {Z : Flow} {𝓔 : Energy Z} {κ : Measure Z} {S : Spectrum Z} {γ : Z →ₜ* GalQ} {U : Subgroup GalQ}

variable (γ U) in
def colour (g : GalQ) (z : Z) : ℝ := if g⁻¹ * γ z ∈ U then 1 else 0

theorem colour_nonneg (g z) : 0 ≤ colour γ U g z := by unfold colour; positivity

theorem continuous_colour (o : IsOpen (U : Set GalQ)) (g) : Continuous (colour γ U g) :=
  have : IsClopen {z | g⁻¹ * γ z ∈ U} := .preimage ⟨U.isClosed_of_isOpen o, o⟩ (by fun_prop)
  .if (by simp [this.frontier_eq]) continuous_const continuous_const

theorem norm_mean_colour (o : IsOpen (U : Set GalQ)) (g) (σ : URep Z) :
    (‖σ.mean (colour γ U g ·)‖ ^ 2 : ℝ) = (∫ x, colour γ U g x ∂haar Z : ℝ) * ∫ x, colour γ U 1 x * σ.char x ∂haar Z := by
  have := continuous_colour (γ := γ) o g; have := σ.continuous
  have e : σ.mean (colour γ U g ·) = matrixIntegral₂ (haar Z) fun x => (colour γ U g x : ℂ) • σ.hom x := rfl
  have e' : (σ.mean (colour γ U g ·))ᴴ = matrixIntegral₂ (haar Z) fun x => (colour γ U g x : ℂ) • σ.hom x.1⁻¹ := by
    ext; simp [URep.mean_apply, matrixIntegral_apply, ← integral_conj, URep.inv_apply]
  rw [← trace_star_mul, e', matrixIntegral_mul (integrable_entries (by fun_prop)), trace_matrixIntegral (integrable_entries (by fun_prop)), ← integral_complex_ofReal,
    ← integral_mul_const]
  congr 1; ext x
  rw [e, mul_matrixIntegral (integrable_entries (by fun_prop)), trace_matrixIntegral (integrable_entries (by fun_prop)), ← integral_mul_left_eq_self _ x, ← integral_const_mul]
  congr 1; ext y
  by_cases m : g⁻¹ * γ x ∈ U
  · simp only [colour, m, Subgroup.coe_mul, map_mul, ← mul_assoc, U.mul_mem_cancel_left m, inv_one, one_mul]
    split_ifs <;> simp [← mul_assoc, URep.char]
  · simp [colour, m]

theorem ncard_fixed [n : U.Normal] (z) : ((fixedBy (GalQ ⧸ U) (γ z)).ncard : ℂ) = U.index * colour γ U 1 z := by
  have : fixedBy (GalQ ⧸ U) (γ z) = {_x | γ z ∈ U} := Set.ext (QuotientGroup.mk_surjective.forall.2 fun x => by simp)
  by_cases m : γ z ∈ U <;> simp [this, colour, m, Subgroup.index]

theorem Setting.energy_le [Riemann] (h : Setting 𝓔 κ S γ) : ∃ C ≥ (0 : ℝ), ∀ (E : IntermediateField ℚ Qbar) [NumberField E] [IsGalois ℚ E] (g φ ψ), ∀ B ≥ 0, ∀ y ≥ 4,
    (∀ t, ‖tilde φ t‖ ^ 2 ≤ B * (y / (y ^ 2 + t ^ 2))) → IsOpenProfile ψ → (ψ = fun z => φ (Z.pos z) * colour γ E.fixingSubgroup g z) →
      𝓔.Fin ψ ∧ 2 * 𝓔.E ψ ≤ (∫ x, colour γ E.fixingSubgroup g x ∂haar Z) * B * (C + Real.log (rootDiscr E) + Real.log y) := by
  obtain ⟨C, p, zeros⟩ := exists_zeros_le
  refine ⟨C, p, fun E _ gal g φ ψ B B₀ y l b open' e => ?_⟩
  have := (InfiniteGalois.normal_iff_isGalois E).2 gal
  obtain ⟨m, Λ, xi⟩ := (1 : Hecke E).exists_xi_zero (Hecke.primitive_of_top _ rfl) (by simp)
  obtain ⟨ι, _, χ, n, irr, sum, order, sparse, same⟩ := (h.compare (reciprocal_field E) xi).2
  simp only [ncard_fixed, ← E.finrank_eq_fixingSubgroup_index] at sum
  have d : (0 : ℝ) < finrank ℚ E := mod_cast finrank_pos
  obtain ⟨w, w₀, hw⟩ : ∃ w ≥ (0 : ℝ), ∫ x, colour γ E.fixingSubgroup g x ∂haar Z = w * finrank ℚ E :=
    ⟨_, div_nonneg (integral_nonneg fun _ => colour_nonneg _ _) d.le, (div_mul_cancel₀ _ d.ne').symm⟩
  have m₀ χ t : 0 ≤ S.m χ t := (eq_or_ne (S.m χ t) 0).elim Eq.ge fun n => zero_le_one.trans (S.one_le n)
  have mult (σ : URep Z) (i : σ.Irreducible) : ‖σ.mean (colour γ E.fixingSubgroup g ·)‖ ^ 2 = w * ∑ i, if σ.char = χ i then 1 else 0 := by
    rw [← Complex.ofReal_inj, norm_mean_colour E.fixingSubgroup_isOpen, hw]
    simp only [Complex.ofReal_mul, Complex.ofReal_sum, apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero, ← Irr.orthonormal ⟨σ, i, rfl⟩ (irr _)]
    rw [mul_assoc, ← integral_const_mul, ← integral_finsetSum _ fun i _ => integrable_haar (by have := Irr.continuous (irr i); fun_prop)]
    congr 2; ext x; rw [← Finset.mul_sum, ← map_sum, ← sum]; simp; ring
  have term χ' t : S.m χ' t * normSq χ' t ψ ≤ w * B * ((∑ i, if χ' = χ i then S.m χ' t else 0) * (y / (y ^ 2 + t ^ 2))) := by
    by_cases z : S.m χ' t = 0
    · simp [z]
    obtain ⟨σ, i, rfl⟩ := S.irr z
    have := m₀ σ.char t
    rw [σ.normSq_eq _ open'.isBdd, e, σ.hat_pos_mul _ _ (by simp [colour]), norm_smul, mul_pow, mult σ i, ← tilde]
    grw [b t]; simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; exact le_of_eq (by ring)
  have le (P : Finset ((Z → ℂ) × ℝ)) : ∑ π ∈ P, S.m π.1 π.2 * normSq π.1 π.2 ψ ≤ w * B * (finrank ℚ E * (C + Real.log (rootDiscr E) + Real.log y)) := by
    grw [← zeros xi sparse same y l ((P.image (·.2)).map (Equiv.neg ℝ).toEmbedding), Finset.sum_le_sum fun (π : _ × _) _ => term π.1 π.2, ← Finset.mul_sum]
    gcongr
    refine (Finset.sum_le_sum_of_subset_of_nonneg P.subset_product fun π _ _ => by have := m₀ π.1 π.2; positivity).trans ?_
    rw [Finset.sum_product_right, Finset.sum_map]
    gcongr with t
    simp only [← Finset.sum_mul, order, Equiv.coe_toEmbedding, Equiv.neg_apply, neg_neg, neg_sq]
    rw [Finset.sum_comm]; gcongr
    rw [Finset.sum_ite_eq']; split_ifs <;> simp [m₀]
  have fin := h.gives.fin open' (summable_of_sum_le (fun π => (eq_or_ne (S.m π.1 π.2) 0).elim (by simp +contextual)
    fun n => mul_nonneg (m₀ ..) (Irr.normSq_nonneg (S.irr n) _ open'.isBdd)) le)
  exact ⟨fin, (hasSum_le_of_sum_le (h.gives.hasSum fin) le).trans_eq (by rw [hw]; ring)⟩

theorem norm_tilde_le {h ι : ℝ} (p : 0 < h) (q : 0 < ι) (ξ t : ℝ) :
    ‖tilde ((Ioo ξ (ξ + ι)).indicator fun _ => h) t‖ ^ 2 ≤ 4 * h ^ 2 * ι * Real.exp (ξ + ι) * (2 / ι / ((2 / ι) ^ 2 + t ^ 2)) := by
  have l : ξ ≤ ξ + ι := by linarith
  have e : tilde ((Ioo ξ (ξ + ι)).indicator fun _ => h) t = h * ∫ x in ξ..ξ + ι, Complex.exp ((1 / 2 + t * I) * x) := by
    rw [intervalIntegral.integral_of_le l, integral_Ioc_eq_integral_Ioo, ← integral_const_mul, ← integral_indicator measurableSet_Ioo, tilde]
    congr 1; ext x; by_cases m : x ∈ Ioo ξ (ξ + ι) <;> simp [m]
  have b (x) (l : x ≤ ξ + ι) : ‖Complex.exp ((1 / 2 + t * I) * x)‖ ≤ √(Real.exp (ξ + ι)) := by simp [← Real.exp_half, Complex.norm_exp]; linarith
  have h₁ := intervalIntegral.norm_integral_le_of_norm_le_const (a := ξ) (b := ξ + ι) fun x m => b x (uIoc_of_le l ▸ m).2
  have h₂ : ‖∫ x in ξ..ξ + ι, Complex.exp ((1 / 2 + t * I) * x)‖ * |t| ≤ 2 * √(Real.exp (ξ + ι)) := by
    grw [show |t| ≤ ‖1 / 2 + t * I‖ by simpa using Complex.abs_im_le_norm (1 / 2 + t * I)]
    have n := norm_pos_iff.1 (Zeta.norm_rho_pos t)
    rw [integral_exp_mul_complex n, ← norm_mul, div_mul_cancel₀ _ n, two_mul]
    exact norm_sub_le_of_le (b _ le_rfl) (b _ l)
  replace h₁ := pow_le_pow_left₀ (by positivity) h₁ 2; replace h₂ := pow_le_pow_left₀ (by positivity) h₂ 2
  simp only [mul_pow, sq_abs, Real.sq_sqrt (Real.exp_pos _).le, add_sub_cancel_left] at h₁ h₂
  rw [e, norm_mul, Complex.norm_of_nonneg p.le]
  generalize ‖∫ x in ξ..ξ + ι, Complex.exp ((1 / 2 + t * I) * x)‖ = N at *
  field_simp; nlinarith [mul_le_mul_of_nonneg_left h₂ (sq_nonneg ι)]

theorem Setting.strips [Riemann] (H : Setting 𝓔 κ S γ) : ∃ C : ℝ, ∀ (E : IntermediateField ℚ Qbar) [NumberField E] [IsGalois ℚ E] (g : GalQ) (ξ : ℝ), ∀ h > 0,
    ∀ ι ∈ Ioc (0 : ℝ) (1 / 2), let ψ := {z | Z.pos z ∈ Ioo ξ (ξ + ι) ∧ g⁻¹ * γ z ∈ E.fixingSubgroup}.indicator fun _ => h
      𝓔.Fin ψ ∧ 𝓔.E ψ ≤ C * h * comass ψ * (1 + Real.log (rootDiscr E) + Real.log ι⁻¹) := by
  obtain ⟨C, C₀, le⟩ := H.energy_le
  refine ⟨2 * Real.exp (1 / 2) * (C + 1), fun E _ _ g ξ h p ι ⟨q, l⟩ => ?_⟩
  intro ψ
  have e : ψ = fun z => (Ioo ξ (ξ + ι)).indicator (fun _ => h) (Z.pos z) * colour γ E.fixingSubgroup g z := by
    ext; simp only [ψ, colour, indicator_apply, ite_zero_mul_ite_zero, mul_one]; congr
  have o : IsOpen {z | Z.pos z ∈ Ioo ξ (ξ + ι) ∧ g⁻¹ * γ z ∈ E.fixingSubgroup} :=
    (isOpen_Ioo.preimage Z.continuous_pos).inter (E.fixingSubgroup_isOpen.preimage (f := fun z => g⁻¹ * γ z) (by fun_prop))
  obtain ⟨fin, le⟩ := le E g _ ψ _ (by positivity) (2 / ι) ((le_div_iff₀ q).2 (by linarith)) (norm_tilde_le p q ξ)
    ⟨indicator_nonneg fun _ _ => p.le, o.lowerSemicontinuous_indicator p.le, ⟨h, forall_mem_range.2 (indicator_le_self' fun _ _ => p.le)⟩,
      .intro (Z.isCompact_setOf_pos_mem_Icc ξ (ξ + ι)) fun z n => indicator_of_notMem (fun m => n ⟨m.1.1.le, m.1.2.le⟩) _⟩ e
  have w₀ : 0 ≤ ∫ x, colour γ E.fixingSubgroup g x ∂haar Z := integral_nonneg fun _ => colour_nonneg _ _
  have ν : Real.exp ξ * h * ι * ∫ x, colour γ E.fixingSubgroup g x ∂haar Z ≤ comass ψ := by
    refine le_of_le_of_eq ?_ ((integral_pos_mul ((Ioo ξ (ξ + ι)).indicator (Real.exp · * h)) (c := colour γ E.fixingSubgroup g) (by simp [colour])).symm.trans
      (by simp only [e, comass, indicator_mul_right, Flow.exp, mul_assoc]))
    gcongr
    rw [integral_indicator measurableSet_Ioo]
    simpa [q.le] using setIntegral_ge_of_const_le_real (μ := volume) (s := Ioo ξ (ξ + ι)) (c := Real.exp ξ * h) (f := (Real.exp · * h)) measurableSet_Ioo (by simp)
      (fun x m => by grw [m.1]) ((Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self)
  have d : 0 ≤ Real.log (rootDiscr E) := Real.log_nonneg (by
    rw [rootDiscr_def]; exact Real.one_le_rpow (mod_cast Int.one_le_abs (discr_ne_zero E)) (by positivity))
  have i : 0 ≤ Real.log ι⁻¹ := Real.log_nonneg ((one_le_inv₀ q).2 (by linarith))
  have : C + Real.log (rootDiscr E) + Real.log (2 / ι) ≤ (C + 1) * (1 + Real.log (rootDiscr E) + Real.log ι⁻¹) := by
    rw [div_eq_mul_inv, Real.log_mul (by simp) (by positivity)]; nlinarith [Real.log_le_sub_one_of_pos two_pos]
  grw [this, Real.exp_add, Real.exp_le_exp.2 l] at le
  exact ⟨fin, by grw [← ν]; linarith⟩

end GaussianFoundations.Motives.Conductors

import Gln.GaussianModel.QuaternionForms.ModularCurves.ModularFunctions.Ring
import Gln.GaussianModel.QuaternionForms.ModularCurves.QSeries.GaussNorm

noncomputable section
namespace QuaternionForms.Modular
open HahnSeries UpperHalfPlane ModularForm Derivative
open scoped Manifold MatrixGroups

namespace LevelOne

def series (f : ℍ → ℂ) : Ser := ofPowerSeries ℚ ℂ (qExpansion 1 f)

theorem expands {k : ℤ} (f : ModularForm 𝒮ℒ k) : Expands f (series f) := by
  convert expands_qExpansion one_pos f.holo' (fun τ => SlashInvariantForm.vAdd_apply_of_mem_strictPeriods f τ (by simp))
    (ModularFormClass.bdd_at_infty f) using 1
  ext; simp [series]

theorem coeff_cases (f : ℍ → ℂ) (α : ℚ) : (series f).coeff α = 0 ∨ ∃ n : ℕ, n = α := or_iff_not_imp_right.2 fun n => by
  rw [series, ofPowerSeries_apply]; exact embDomain_of_notMem_range n

theorem coeff_series (f : ℍ → ℂ) (n : ℕ) : (series f).coeff n = (qExpansion 1 f).coeff n := ofPowerSeries_apply_coeff _ _

theorem lead_series {f : ℍ → ℂ} (n : ℕ) (h : ∀ i < n, (qExpansion 1 f).coeff i = 0) (k : (qExpansion 1 f).coeff n = 1) : Lead (series f) n 1 :=
  ⟨fun β l => by obtain e | ⟨i, rfl⟩ := coeff_cases f β; exacts [e, (coeff_series _ _).trans (h i (mod_cast l))], (coeff_series _ _).trans k⟩

theorem integer {k : ℕ} (hk : 3 ≤ k) (e : Even k) (b : ℤ) (hb : (2 * k / bernoulli k : ℚ) = b) (α : ℚ) : ∃ n : ℤ, (series (E hk)).coeff α = n := by
  obtain e | ⟨i, rfl⟩ := coeff_cases (E hk) α; · exact ⟨0, by simpa⟩
  rw [coeff_series, EisensteinSeries.E_qExpansion_coeff hk e, show (2 * k / bernoulli k : ℂ) = b from mod_cast hb]
  exact ⟨if i = 0 then 1 else -b * ArithmeticFunction.sigma (k - 1) i, by simp⟩

theorem expands_Δ : Expands discriminant (series discriminant) := expands (CuspForm.discriminant : ModularForm 𝒮ℒ 12)

theorem lead_Δ : Lead (series discriminant) 1 1 := lead_series 1 (by
  simpa using CuspFormClass.qExpansion_coeff_zero CuspForm.discriminant one_pos one_mem_strictPeriods_SL) discriminant_qExpansion_coeff_one

theorem series_Δ : series discriminant = C 1728⁻¹ * (series E₄ ^ 3 - series E₆ ^ 2) := expands_Δ.unique <| by
  convert (expands_C 1728⁻¹).mul (((expands E₄).pow 3).sub ((expands E₆).pow 2)) using 1
  ext; simp [discriminant_eq_E₄_cube_sub_E₆_sq, div_eq_inv_mul]

theorem div_Δ {f : ℍ → ℂ} {F : Ser} (h : Expands f F) : MDiff (f / discriminant) ∧ Moderate (f / discriminant) :=
  ⟨h.holomorphic.1.div expands_Δ.holomorphic.1 discriminant_ne_zero, expands_Δ.moderate_of_mul (lead_Δ.ne_zero one_ne_zero) one_ne_zero <| by
    convert h.moderate; ext τ; simp [mul_div_cancel₀ _ (discriminant_ne_zero τ)]⟩

theorem ex_div_Δ {f : ℍ → ℂ} {F : Ser} (h : Expands f F) {g : Fn} (e : ∀ τ, g τ = f τ / discriminant τ) : ex g = F / series discriminant :=
  eq_div_of_mul_eq (lead_Δ.ne_zero one_ne_zero) <| (g.expands.mul expands_Δ).unique <| by convert h; ext τ; simp [e, discriminant_ne_zero]

theorem form_smul {k : ℕ} (f : ModularForm 𝒮ℒ k) (γ : SL(2, ℤ)) (τ : ℍ) : f (γ • τ) = denom γ τ ^ k * f τ :=
  SlashInvariantForm.slash_action_eqn'' (Γ := 𝒮ℒ) f ⟨γ, rfl⟩ τ

theorem Δ_smul (γ : SL(2, ℤ)) (τ : ℍ) : discriminant (γ • τ) = denom γ τ ^ 12 * discriminant τ :=
  form_smul (k := 12) (CuspForm.discriminant : ModularForm 𝒮ℒ 12) γ τ

theorem j_smul (γ : SL(2, ℤ)) (τ : ℍ) : (⇑E₄ ^ 3 / discriminant) (γ • τ) = (⇑E₄ ^ 3 / discriminant) τ := by
  have := denom_ne_zero γ τ
  simp only [Pi.div_apply, Pi.pow_apply]
  rw [Δ_smul, show E₄ (γ • τ) = _ * E₄ τ from form_smul (k := 4) E₄ γ τ]; field_simp

end LevelOne
open LevelOne

def jFn : Fn := .mk (⇑E₄ ^ 3 / discriminant) ⟨(div_Δ ((expands E₄).pow 3)).1, by simpa only [j_smul] using Set.finite_range_const,
  fun _ => by simpa only [j_smul] using (div_Δ ((expands E₄).pow 3)).2⟩

def jSer : Ser := ex jFn

@[simp] theorem smul_j (γ : SL(2, ℤ)) : γ • jFn = jFn := Fn.ext (j_smul _)

@[simp] theorem exAt_j (γ : SL(2, ℤ)) : exAt γ jFn = jSer := by rw [exAt_apply, smul_j, jSer]

theorem smul_aeval (γ : SL(2, ℤ)) (f : Fn) (Q : Polynomial ℂ) : γ • Q.aeval f = Q.aeval (γ • f) := (Q.aeval_smul γ f).symm

theorem exAt_aeval (γ : SL(2, ℤ)) (f : Fn) (Q : Polynomial ℂ) : exAt γ (Q.aeval f) = Q.eval₂ C (exAt γ f) := by
  rw [exAt_apply, smul_aeval, ex_aeval, exAt_apply]

theorem jSer_eq : jSer = series E₄ ^ 3 / series discriminant := ex_div_Δ ((expands E₄).pow 3) fun _ => rfl

theorem lead_j : Lead jSer (-1) 1 := by
  simpa [jSer_eq, div_eq_mul_inv] using ((lead_series (f := E₄) 0 (by simp) (EisensteinSeries.E_qExpansion_coeff_zero _ (by decide))).pow 3).mul (lead_Δ.inv one_ne_zero)

theorem lead_eval (Q : Polynomial ℂ) : Lead (Q.eval₂ C jSer) (-Q.natDegree) Q.leadingCoeff := by
  have l (n : ℕ) : Lead (C (Q.coeff n) * jSer ^ n) (-n : ℚ) (Q.coeff n) := by convert (lead_C (Q.coeff n)).mul (lead_j.pow n) <;> simp
  rw [Q.eval₂_eq_sum_range, Finset.sum_range_succ]
  convert (Lead.sum fun i hi => (l i).mono (neg_lt_neg (Nat.cast_lt.2 (Finset.mem_range.1 hi)))).add (l Q.natDegree); simp

theorem der_j_ne_zero : der jSer ≠ 0 := (lead_j.tw _).ne_zero (by simp)

private theorem int₄ (α : ℚ) : ∃ n : ℤ, (series E₄).coeff α = n := integer _ (by decide) (-240) (by decide +kernel) α

private theorem int₆ (α : ℚ) : ∃ n : ℤ, (series E₆).coeff α = n := integer _ (by decide) 504 (by decide +kernel) α

theorem map_j (σ : ℂ →+* ℂ) : mapCoeff σ jSer = jSer := by
  have h {F : Ser} (h : ∀ α, ∃ n : ℤ, F.coeff α = n) : mapCoeff σ F = F := by ext α; obtain ⟨n, e⟩ := h α; simp [e]
  simp only [jSer_eq, series_Δ, map_div₀, map_pow, map_mul, map_sub, map_inv₀, map_ofNat, h int₄, h int₆]

theorem Place.le_j (P : Place) (u : 6 ∣ P.h) : P.GaussNormLe₂ 1 jSer := by
  have h {f} (h : ∀ α, ∃ n : ℤ, (series f).coeff α = n) : series f ∈ P.int := ⟨mem_grid.2 fun α n => by
    obtain ⟨i, rfl⟩ := (coeff_cases f α).resolve_left n; exact ⟨i * P.h, by simp⟩, fun α => by obtain ⟨n, e⟩ := h α; exact e ▸ val_int _ _⟩
  rw [jSer_eq, div_eq_mul_inv]
  refine .smul (P.int.pow_mem (h int₄) 3) (.inv ?_ lead_Δ (map_one _))
  rw [series_Δ]
  refine .smul ((P.le_C _).mono ?_) (P.int.sub_mem (pow_mem (h int₄) 3) (pow_mem (h int₆) 2))
  rw [show (1728 : ℂ) = (6 : ℕ) ^ 3 * (2 : ℕ) ^ 3 by norm_num, map_inv₀, map_mul, map_pow, map_pow, P.unit_of_dvd u, P.unit_of_dvd (by omega)]; simp

theorem exists_polar (F : Ser) : ∃ Q : Polynomial ℂ, ∀ n : ℕ, (F - Q.eval₂ C jSer).coeff (-n) = 0 := by
  obtain ⟨N, h⟩ : ∃ N : ℕ, ∀ n ≥ N, F.coeff (-n) = 0 := (exists_nat_gt (-F.order)).imp fun N l n k =>
    coeff_eq_zero_of_lt_order (neg_lt.1 (l.trans_le (mod_cast k)))
  induction N generalizing F with
  | zero => exact ⟨0, by simpa using h⟩
  | succ N ih =>
    have l : Lead (jSer ^ N) (-N) 1 := by simpa using lead_j.pow N
    obtain ⟨Q, e⟩ := ih (F - C (F.coeff (-N)) * jSer ^ N) fun n k => by
      rw [coeff_sub, coeff_C_mul]
      obtain rfl | k := k.eq_or_lt
      exacts [by simp [l.eq], by simp [h n k, l.lt (-n) (by simpa)]]
    exact ⟨.monomial N (F.coeff (-N)) + Q, by simpa only [Polynomial.eval₂_add, Polynomial.eval₂_monomial, sub_sub] using e⟩

theorem Fn.exists_polynomial {f : Fn} (h : ∀ γ : SL(2, ℤ), γ • f = f) : ∃ Q : Polynomial ℂ, f = Q.aeval jFn := by
  obtain ⟨Q, e⟩ := exists_polar (ex f)
  rw [jSer, ← ex_aeval, ← map_sub] at e
  refine ⟨Q, sub_eq_zero.1 ?_⟩
  replace h (γ : SL(2, ℤ)) : γ • (f - Q.aeval jFn) = f - Q.aeval jFn := by rw [smul_sub, smul_aeval, h, smul_j]
  generalize f - Q.aeval jFn = g at *
  have t := g.expands.tendsto (α := 0) (c := 0) ⟨fun β l => by_contra fun n => n <| by
    obtain ⟨i, k⟩ := mem_grid.1 (ex_mem_grid (h := 1).2 (h _)) β n
    obtain rfl : β = i := by simpa using k
    obtain ⟨m, rfl⟩ := Int.exists_eq_neg_ofNat (a := i) (mod_cast l.le)
    simpa using e m, by simpa using e 0⟩
  have s (γ : SL(2, ℤ)) : ⇑g ∣[(0 : ℤ)] γ = g := funext fun τ => by
    rw [SL_slash_apply, ← DFunLike.congr_fun (h γ⁻¹) τ, Fn.smul_apply, inv_inv]; simp
  obtain ⟨c, (e : ⇑g = _)⟩ := ModularFormClass.levelOne_weight_zero_const (F := ModularForm 𝒮ℒ 0) ⟨⟨g, by rintro _ ⟨γ, rfl⟩; exact s γ⟩, g.isModular.holo,
    fun c => (OnePoint.isBoundedAt_iff_forall_SL2Z c).2 fun γ _ => (s γ).symm ▸ t.isBigO_one ℝ |>.congr_left (by simp)⟩
  ext; simpa [e] using t

private theorem mdiff_eta : MDiff fun τ : ℍ => eta τ := fun τ =>
  (differentiableAt_eta_of_mem_upperHalfPlaneSet τ.im_pos).mdifferentiableAt.comp τ (mdifferentiable_coe τ)

private theorem cube (τ : ℍ) : (E₄ τ / eta τ ^ 8) ^ 3 = jFn τ := by simp [jFn, discriminant]; ring

private theorem square (τ : ℍ) : (E₆ τ / eta τ ^ 12) ^ 2 = (jFn - 1728 : Fn) τ := by
  have := eta_ne_zero τ.im_pos
  change _ = E₄ τ ^ 3 / eta τ ^ 24 - 1728
  have e : eta τ ^ 24 = _ := discriminant_eq_E₄_cube_sub_E₆_sq τ
  field_simp; linear_combination 1728 * e

def weberGammaTwo : Fn := .mk _ <| isModular_of_eq (E₄.holo'.div (mdiff_eta.pow 8) fun τ => pow_ne_zero _ (eta_ne_zero τ.im_pos)) one_ne_zero three_ne_zero
  fun τ => (one_mul _).trans (cube τ)

def weberGammaThree : Fn := .mk _ <| isModular_of_eq (E₆.holo'.div (mdiff_eta.pow 12) fun τ => pow_ne_zero _ (eta_ne_zero τ.im_pos)) one_ne_zero two_ne_zero
  fun τ => (one_mul _).trans (square τ)

theorem x_cube : weberGammaTwo ^ 3 = jFn := Fn.ext cube

theorem y_square : weberGammaThree ^ 2 = jFn - 1728 := Fn.ext square

theorem Fn.exists_der (f : Fn) : ∃ g : Fn, ∀ γ, der jSer * exAt γ g = exAt γ weberGammaTwo ^ 2 * exAt γ weberGammaThree * der (exAt γ f) := by
  let δ (f : Fn) : ℍ → ℂ := ⇑E₄ * ⇑E₆ * D f / discriminant
  have e (f : Fn) := ((LevelOne.expands E₄).mul (LevelOne.expands E₆)).mul f.expands.holomorphic.2
  have s (γ : SL(2, ℤ)) (τ) : δ f (γ • τ) = δ (γ⁻¹ • f) τ := by
    have : ⇑(γ⁻¹ • f) = ⇑f ∣[(0 : ℤ)] γ := funext fun τ => by rw [SL_slash_apply, Fn.smul_apply, inv_inv]; simp
    have n := denom_ne_zero γ τ
    simp only [δ, Pi.div_apply, Pi.mul_apply, this, normalizedDerivOfComplex_SL_slash f.isModular.holo, Pi.sub_apply, SL_slash_apply,
      Int.cast_zero, zero_mul, sub_zero, zero_add]
    rw [Δ_smul, show E₄ (γ • τ) = _ * E₄ τ from form_smul (k := 4) E₄ γ τ, show E₆ (γ • τ) = _ * E₆ τ from form_smul (k := 6) E₆ γ τ]; field_simp
  let d : Fn := .mk (δ f) ⟨(div_Δ (e f)).1, (f.finite_orbit.image δ).subset (Set.range_subset_iff.2 fun γ => ⟨_, ⟨γ⁻¹, rfl⟩, (funext (s γ)).symm⟩),
    fun γ => by simp only [s]; exact (div_Δ (e _)).2⟩
  have nj : jSer ≠ 0 := lead_j.ne_zero one_ne_zero
  have x3 (γ) : exAt γ weberGammaTwo ^ 3 = jSer := by rw [← map_pow, x_cube, exAt_j]
  have y2 (γ) : exAt γ weberGammaThree ^ 2 = jSer - 1728 := by rw [← map_pow, y_square, map_sub, exAt_j, map_ofNat]
  have d0 : der 1728 = 0 := by rw [← map_ofNat (C (R := ℂ)), der_C]
  have n : weberGammaTwo * weberGammaThree ≠ 0 := mul_ne_zero (fun z => nj (by simp [← x3 1, z])) fun z => der_j_ne_zero (by
    rwa [sub_eq_zero.1 (by simp [← y2 1, z] : jSer - 1728 = 0)])
  have q (τ : ℍ) : (weberGammaTwo * weberGammaThree) τ * (D f τ / eta τ ^ 4) = d τ := by
    change E₄ τ / eta τ ^ 8 * (E₆ τ / eta τ ^ 12) * _ = E₄ τ * E₆ τ * D f τ / eta τ ^ 24; ring
  obtain ⟨g, hg⟩ : ∃ g, weberGammaTwo * weberGammaThree * g = d := ⟨.mk _ (isModular_of_eq ((normalizedDerivOfComplex_mdifferentiable f.isModular.holo).div (mdiff_eta.pow 4)
    fun τ => pow_ne_zero _ (eta_ne_zero τ.im_pos)) (a := d) n one_ne_zero fun τ => by rw [pow_one]; exact q τ), Fn.ext q⟩
  refine ⟨-g, fun γ => mul_left_cancel₀ (mt (exAt_eq_zero (γ := γ)).1 n) ?_⟩
  have nΔ := lead_Δ.ne_zero one_ne_zero
  have hd : exAt γ d = _ := ex_div_Δ (e (γ • f)) fun τ => (s γ⁻¹ τ).trans (by rw [inv_inv]; rfl)
  have ram : C 3 * series E₆ * der (series E₄) - C 2 * series E₄ * der (series E₆) = series E₄ ^ 3 - series E₆ ^ 2 := by
    have a := LevelOne.expands E₄; have b := LevelOne.expands E₆
    refine ((((expands_C 3).mul b).mul a.holomorphic.2).sub (((expands_C 2).mul a).mul b.holomorphic.2)).unique ?_
    convert (a.pow 3).sub (b.pow 2) using 1
    ext; simp [normalizedDerivOfComplex_E₄, normalizedDerivOfComplex_E₆]; ring
  have hΔ := series_Δ
  simp only [map_ofNat, map_inv₀] at ram hΔ
  have hj := (eq_div_iff nΔ).1 jSer_eq
  rw [← hg, eq_div_iff nΔ, ← exAt_apply] at hd
  generalize series E₄ = A, series E₆ = B, series discriminant = Z at *
  have dj := congrArg der (show jSer * (A * A * A - B * B) = 1728 * (A * A * A) by linear_combination 1728 * hj - 1728 * jSer * hΔ)
  simp only [der_mul, map_sub, d0] at dj
  have dj : der jSer * Z = -(A ^ 2 * B) := mul_left_cancel₀ nΔ (by clear * - dj ram hj hΔ; grind)
  have : der jSer * A * B = -(exAt γ weberGammaTwo ^ 3 * exAt γ weberGammaThree ^ 2) * Z := mul_left_cancel₀ nΔ (by rw [x3, y2]; clear * - dj hj hΔ; grind)
  simp only [map_mul, map_neg] at hd ⊢
  exact mul_left_cancel₀ nΔ (by linear_combination -der jSer * hd - der (exAt γ f) * this)

end QuaternionForms.Modular

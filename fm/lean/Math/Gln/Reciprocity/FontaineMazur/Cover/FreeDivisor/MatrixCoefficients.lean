import Gln.Reciprocity.FontaineMazur.Cover.Divisor.Defs

noncomputable section

open MeasureTheory

namespace FontaineMazurTheory.Cover.Free

open SheetGroup

variable {K : Type} [Group K] [SheetGroup K]

variable (K) in
abbrev Entries := Fin (rank K) → Fin (rank K) → ℝ

def entries (κ : K) : Entries K := fun i j => rep κ i j

@[fun_prop] theorem continuous_entries : Continuous (entries : K → Entries K) := continuous_rep

theorem sum_entries_sq (κ : K) (i) : ∑ j, entries κ i j ^ 2 = 1 := by
  have : rep κ * rep κ⁻¹ = 1 := by rw [← map_mul]; simp
  simpa [rep_inv, Matrix.mul_apply, sq, entries] using congrFun₂ this i i

theorem norm_sq_le_of_rows {M : Entries K} {a : ℝ} (ha : 0 ≤ a) (h : ∀ i, ∑ j, M i j ^ 2 ≤ a) : ‖M‖ ^ 2 ≤ a := by
  rw [← Real.le_sqrt (norm_nonneg _) ha]
  simp only [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg a)]
  exact fun i j => Real.abs_le_sqrt ((Finset.single_le_sum (fun j _ => sq_nonneg (M i j)) (Finset.mem_univ j)).trans (h i))

theorem abs_entries_le (ℓ : Entries K →L[ℝ] ℝ) (κ : K) : |ℓ (entries κ)| ≤ ‖ℓ‖ :=
  ℓ.unit_le_opNorm _ (by simpa using norm_sq_le_of_rows zero_le_one fun i => (sum_entries_sq κ i).le)

def divide (κ : K) : Entries K →L[ℝ] Entries K := LinearMap.toContinuousLinearMap
  { toFun M i j := ∑ l, entries κ⁻¹ i l * M l j
    map_add' _ _ := by ext; simp [mul_add, Finset.sum_add_distrib]
    map_smul' _ _ := by ext; simp [Finset.mul_sum, mul_left_comm] }

theorem divide_apply (κ : K) (M) : divide κ M = fun i j => ∑ l, entries κ⁻¹ i l * M l j := rfl

theorem divide_entries (κ κ' : K) : divide κ (entries κ') = entries (κ⁻¹ * κ') := by
  ext; simp [divide_apply, entries, Matrix.mul_apply]

theorem divide_one : divide (1 : K) = 1 := by ext; simp [divide_apply, entries, Matrix.one_apply]

@[fun_prop] theorem continuous_divide : Continuous (divide : K → _) :=
  continuous_clm_apply.2 fun M => by simp only [divide_apply]; fun_prop

theorem integrable_smul_sheet {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] {f : Pt K → ℝ} (hf : Integrable f)
    {g : K → H} (hg : Continuous g) : Integrable fun x => f x • g x.sheet :=
  let ⟨C, h⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  hf.smul_bdd C (hg.comp Pt.continuous_sheet).aestronglyMeasurable (.of_forall fun _ => h _ trivial)

theorem exists_inverse {H : Type} [NormedRing H] [NormedAlgebra ℝ H] [CompleteSpace H] {π : K → H}
    (cont : Continuous π) (one : π 1 = 1) : ∃ ε > 0, ∀ f : Pt K → ℝ, IsDivisor f → 0 < deg f →
      ∫ x, dist x.sheet 1 * f x ≤ ε * deg f → ∃ B : H, ‖B‖ ≤ 2 * ‖(1 : H)‖ ∧ B * ∫ x, f x • π x.sheet = deg f • 1 := by
  obtain ⟨L, L0, hL⟩ : ∃ L > 0, ∀ κ, ‖1 - π κ‖ ≤ 1 / 4 + L * dist κ 1 := by
    obtain ⟨r, r0, near⟩ := Metric.continuous_iff.1 cont 1 (1 / 4) (by norm_num)
    obtain ⟨C, C0, hC⟩ := (isCompact_range (f := fun κ => 1 - π κ) (by fun_prop)).isBounded.exists_pos_norm_le
    refine ⟨C / r, by positivity, fun κ => ?_⟩
    obtain lt | le := lt_or_ge (dist κ 1) r
    · exact le_add_of_le_of_nonneg (by simpa [one, dist_eq_norm'] using (near κ lt).le) (by positivity)
    · exact le_add_of_nonneg_of_le (by norm_num) ((hC _ ⟨κ, rfl⟩).trans (by field_simp; exact le))
  refine ⟨(4 * L)⁻¹, by positivity, fun f hf pos small => ?_⟩
  set A := (deg f)⁻¹ • ∫ x, f x • (1 - π x.sheet) with hA
  have int : Integrable fun x : Pt K => dist x.sheet 1 * f x := by
    simpa [mul_comm] using integrable_smul_sheet hf.2 (g := fun κ => dist κ 1) (by fun_prop)
  have half : ‖A‖ ≤ 1 / 2 := by
    rw [hA, norm_smul, norm_inv, Real.norm_of_nonneg pos.le, inv_mul_le_iff₀ pos]
    calc _ ≤ ∫ x, 1 / 4 * f x + L * (dist x.sheet 1 * f x) :=
          norm_integral_le_of_norm_le ((hf.2.const_mul _).add (int.const_mul _)) (.of_forall fun x => by
            rw [norm_smul, Real.norm_of_nonneg (hf.1 x)]
            linarith [mul_le_mul_of_nonneg_left (hL x.sheet) (hf.1 x)])
      _ ≤ 1 / 4 * deg f + L * ((4 * L)⁻¹ * deg f) := by
          rw [integral_add (hf.2.const_mul _) (int.const_mul _), integral_const_mul, integral_const_mul, ← deg]
          gcongr
      _ = _ := by field_simp; norm_num
  obtain ⟨B, hB⟩ := (isUnit_one_sub_of_norm_lt_one (half.trans_lt (by norm_num))).exists_left_inv
  refine ⟨B, ?_, ?_⟩
  · have := norm_add_le 1 (B * A)
    rw [show 1 + B * A = B by rw [← hB]; noncomm_ring] at this
    nlinarith [norm_mul_le B A, norm_nonneg B]
  · rw [← hB, ← mul_smul_comm, smul_sub, hA, smul_inv_smul₀ pos.ne']
    simp only [smul_sub]
    rw [integral_sub (hf.2.smul_const _) (integrable_smul_sheet hf.2 cont), integral_smul_const, deg, sub_sub_cancel]

variable (K) in
theorem exists_kernel : ∃ ε > 0, ∀ f : Pt K → ℝ, IsDivisor f → 0 < deg f → ∫ x, dist x.sheet 1 * f x ≤ ε * deg f →
    ∀ ℓ : Entries K →L[ℝ] ℝ, ‖ℓ‖ ≤ 1 → ∃ w : K → ℝ, Continuous w ∧ (∀ κ, w κ ∈ Set.Icc 0 4) ∧
      ∀ κ, ∫ x, f x * w (κ⁻¹ * x.sheet) = deg f * (2 + ℓ (entries κ)) := by
  obtain ⟨ε, ε0, h⟩ := exists_inverse (K := K) continuous_divide divide_one
  refine ⟨ε, ε0, fun f hf pos small ℓ hℓ => ?_⟩
  obtain ⟨B, norm, e⟩ := h f hf pos small
  have : ‖(1 : Entries K →L[ℝ] Entries K)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have le : ‖ℓ.comp B‖ ≤ 2 := (ℓ.opNorm_comp_le B).trans (by nlinarith [norm_nonneg B])
  refine ⟨fun κ => 2 + ℓ.comp B (entries κ⁻¹), by fun_prop, fun κ => ?_, fun κ => ?_⟩
  · have := abs_le.1 ((abs_entries_le _ κ⁻¹).trans le)
    constructor <;> linarith
  · let T := (ℓ.comp B).comp (ContinuousLinearMap.apply ℝ (Entries K) (entries κ))
    have int := integrable_smul_sheet hf.2 (continuous_divide (K := K))
    have hT : T (∫ x, f x • divide x.sheet) = deg f * ℓ (entries κ) := by
      simpa [T] using congrArg (fun B : Entries K →L[ℝ] Entries K => ℓ (B (entries κ))) e
    rw [mul_add, ← hT, ← T.integral_comp_comm int, deg, ← integral_mul_const,
      ← integral_add (hf.2.mul_const _) (T.integrable_comp int)]
    simp [T, divide_entries, mul_add]

variable (K) in
theorem exists_norm_sq_le : ∃ ℓ : Entries K →L[ℝ] ℝ, ∀ κ, ‖entries κ - entries 1‖ ^ 2 ≤ ℓ (entries κ - entries 1) := by
  refine ⟨∑ i, (-2 : ℝ) • (ContinuousLinearMap.proj (φ := fun _ => ℝ) i).comp (.proj i), fun κ => ?_⟩
  have e : ∀ i, -2 * (entries κ - entries (1 : K)) i i = ∑ j, (entries κ - entries (1 : K)) i j ^ 2 := fun i => by
    simp only [Pi.sub_apply, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_entries_sq]
    simp [entries, Matrix.one_apply]
    ring
  generalize entries κ - entries (1 : K) = M at e
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, e]
  exact norm_sq_le_of_rows (by positivity) fun i =>
    Finset.single_le_sum (f := fun i => ∑ j, M i j ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i)

variable (K) in
theorem exists_paraboloid : ∃ C > 0, ∀ D : Pt K → ℝ, NormLE 1 D → ∀ x, ∃ (a : ℝ) (ℓ : Entries K →L[ℝ] ℝ), |a| ≤ 1 ∧
    ‖ℓ‖ ≤ 1 ∧ ∀ y, D y ≤ D x + a * (y.u - x.u) + (y.u - x.u) ^ 2 + C * (ℓ (entries y.sheet) - ℓ (entries x.sheet)) := by
  obtain ⟨q, hq⟩ := exists_norm_sq_le K
  obtain ⟨C, C0, hC⟩ := (isCompact_range (continuous_divide (K := K))).isBounded.exists_pos_norm_le
  have pos : 0 < (1 + ‖q‖) * C := by positivity
  refine ⟨_, pos, fun D hD x => ?_⟩
  obtain ⟨-, ℓ, norm, h⟩ := hD x
  refine ⟨ℓ (1, 0), ((1 + ‖q‖) * C)⁻¹ • (ℓ.comp (.inr ..) + q).comp (divide x.sheet),
    (ℓ.unit_le_opNorm _ (by simp)).trans norm, ?_, fun y => ?_⟩
  · rw [norm_smul, norm_inv, Real.norm_of_nonneg pos.le, inv_mul_le_one₀ pos]
    refine (ContinuousLinearMap.opNorm_comp_le ..).trans (mul_le_mul (norm_add_le_of_le ?_ le_rfl) (hC _ ⟨_, rfl⟩)
      (norm_nonneg _) (by positivity))
    exact (ℓ.opNorm_comp_le _).trans (mul_le_one₀ norm (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one ..))
  · simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, ← mul_sub, mul_inv_cancel_left₀ pos.ne',
      ContinuousLinearMap.comp_apply, divide_entries, inv_mul_cancel, ← map_sub]
    have le := (abs_le.1 (h (x⁻¹ * y))).2
    have sq := hq (x.sheet⁻¹ * y.sheet)
    have e : (x⁻¹ * y).coord - Pt.coord 1 = (y.u - x.u, entries (x.sheet⁻¹ * y.sheet) - entries (1 : K)) :=
      Prod.ext (by simp [Pt.coord]; ring) rfl
    rw [e, mul_inv_cancel_left] at le
    generalize entries (x.sheet⁻¹ * y.sheet) - entries (1 : K) = M at *
    generalize y.u - x.u = s at *
    have lin : ℓ (s, M) = s • ℓ (1, 0) + ℓ (0, M) := by rw [← map_smul, ← map_add]; simp
    have : ‖(s, M)‖ ^ 2 ≤ s ^ 2 + ‖M‖ ^ 2 := by
      obtain h | h := max_choice ‖s‖ ‖M‖ <;> rw [Prod.norm_mk, h] <;> simp [sq_nonneg]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      smul_eq_mul] at lin ⊢
    linarith

end FontaineMazurTheory.Cover.Free

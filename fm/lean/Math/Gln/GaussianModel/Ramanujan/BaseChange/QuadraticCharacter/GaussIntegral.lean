import Gln.GaussianModel.Ramanujan.BaseChange.QuadraticCharacter.NormForm

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanBound.Change.Quadratic
open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp Automorphic.Tate Matrix Filter Topology Metric
open scoped Pointwise
attribute [-simp] Valued.toNormedField.norm_le_one_iff Valued.toNormedField.norm_lt_one_iff Valued.toNormedField.norm_le_iff
variable {E : Type} [Field E] [NumberField E] {v : Place E} {ψ : AddChar (Loc v) ℂ} {c t y : Loc v}

def gauss (ψ : AddChar (Loc v) ℂ) (c t : Loc v) : ℂ := ∫ z in closedBall 0 1, ψ (t * form c z)

theorem mem_square {z : Fin 2 → Loc v} {r : ℝ} : z ∈ closedBall 0 r ↔ ‖z 0‖ ≤ r ∧ ‖z 1‖ ≤ r := by
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonempty, Fin.forall_fin_two]

theorem volume_disc (ne : y ≠ 0) : volume.real (closedBall (0 : Loc v) ‖y‖) = ‖y‖ := by
  simpa [Measure.real, volume_ball, smul_closedBall' ne] using congr($(volume_mul y (closedBall 0 1)).toReal)

theorem volume_square (ne : y ≠ 0) : volume.real (closedBall (0 : Fin 2 → Loc v) ‖y‖) = ‖y‖ ^ 2 := by
  rw [closedBall_pi _ (norm_nonneg _), Measure.real, volume_pi_pi, ENNReal.toReal_prod]
  simp [← measureReal_def, volume_disc ne]

theorem gauss_congr (h : ∀ x, ‖x‖ ≤ 1 → ψ x = 1) (l : ‖c‖ ≤ 1) (near : ‖t - y‖ ≤ 1) : gauss ψ c t = gauss ψ c y := by
  refine setIntegral_congr_fun measurableSet_closedBall fun z m => ?_
  obtain ⟨a, b⟩ := mem_square.1 m
  rw [← sub_add_cancel t y, add_mul, ψ.map_add_eq_mul, h _ (norm_mul_le_of near ?_), one_mul]
  simp only [form, sq]
  exact norm_sub_le_of (norm_add_le_of (norm_mul_le_of a a) (norm_mul_le_of a b)) (norm_mul_le_of l (norm_mul_le_of b b))

theorem gauss_small (h : ∀ x, ‖x‖ ≤ 1 → ψ x = 1) (l : ‖c‖ ≤ 1) (le : ‖t‖ ≤ 1) : gauss ψ c t = 1 := by
  rw [gauss_congr h l (y := 0) (by simpa)]
  simpa [gauss] using volume_square (v := v) one_ne_zero

theorem integral_square {g : Matrix (Fin 2) (Fin 2) (Loc v)} (l : ∀ i j, ‖g i j‖ ≤ 1) (u : ‖g.det‖ = 1) (f : (Fin 2 → Loc v) → ℂ) :
    ∫ z in closedBall 0 1, f (z ᵥ* g) = ∫ z in closedBall 0 1, f z := by
  have unit : IsUnit g.det := (norm_pos_iff.1 (u ▸ one_pos)).isUnit
  let e : (Fin 2 → Loc v) ≃ₜ+ (Fin 2 → Loc v) :=
    { toFun := (· ᵥ* g), invFun := (· ᵥ* g⁻¹), left_inv z := by simp [mul_nonsing_inv _ unit], right_inv z := by simp [nonsing_inv_mul _ unit]
      map_add' _ _ := add_vecMul .., continuous_toFun := by fun_prop, continuous_invFun := by fun_prop }
  have maps {g : Matrix (Fin 2) (Fin 2) (Loc v)} (l : ∀ i j, ‖g i j‖ ≤ 1) (z) (m : z ∈ closedBall 0 1) : z ᵥ* g ∈ closedBall 0 1 := by
    obtain ⟨a, b⟩ := mem_square.1 m
    simp only [mem_square, vecMul, dotProduct, Fin.sum_univ_two]
    constructor <;> exact norm_add_le_of (norm_mul_le_of a (l ..)) (norm_mul_le_of b (l ..))
  have pre : e ⁻¹' closedBall 0 1 = closedBall 0 1 := Set.ext fun z => ⟨fun m => e.symm_apply_apply z ▸ maps (g := g⁻¹) (by
    simp [inv_def, adjugate_fin_two, u, l]) _ m, maps l z⟩
  have emb : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  have := e.isAddHaarMeasure_map volume
  have eq := Measure.isAddLeftInvariant_eq_smul (volume.map e) volume
  have one : volume (closedBall (0 : Fin 2 → Loc v) 1) = 1 := by simp [closedBall_pi _ zero_le_one, volume_pi_pi, volume_ball]
  have k := congr($eq (closedBall 0 1))
  rw [emb.map_apply, pre, Measure.smul_apply, one, ENNReal.smul_one, eq_comm, ENNReal.coe_eq_one] at k
  rw [k, one_smul] at eq
  conv_rhs => rw [← eq, emb.setIntegral_map, pre]
  rfl

variable (s : SelfDual ψ)
include s

theorem integral_disc (t : Loc v) : ∫ x in closedBall 0 1, ψ (x * t) = if ‖t‖ ≤ 1 then 1 else 0 := by
  split_ifs with h
  · rw [setIntegral_congr_fun measurableSet_closedBall fun x m => (s t).2 h x (by simpa using m)]
    simp [Measure.real, volume_ball]
  obtain ⟨y, l, ne⟩ : ∃ y, ‖y‖ ≤ 1 ∧ ψ (y * t) ≠ 1 := by simpa using mt (s t).1 h
  refine eq_zero_of_mul_eq_self_left ne ?_
  rw [← integral_const_mul, ← (measurePreserving_add_left volume y).setIntegral_preimage_emb (measurableEmbedding_addLeft y) (fun x => ψ (x * t)),
    preimage_add_left_closedBall, ← IsUltrametricDist.closedBall_eq_of_mem (x := 0) (y := -y + 0) (by simpa)]
  simp [add_mul, ψ.map_add_eq_mul]

variable (l : ‖c‖ ≤ 1) (u : ‖1 + 4 * c‖ = 1)
include l u

theorem gauss_split {r} (e : r * r = c + r) (big : 1 ≤ ‖t‖) : gauss ψ c t = (‖t‖ : ℂ)⁻¹ := by
  have pos := one_pos.trans_le big
  have le := norm_root_le l e
  have a := integral_square (g := !![1, 1; r, 1 - r]) (by simpa [le] using norm_sub_le_of norm_one.le le)
    (by rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, ← norm_pow, ← u]; congr 1; simp; linear_combination 4 * e) fun z => ψ (z 1 * (t * z 0))
  have cont := s.constant.continuous
  calc _ = ∫ z in closedBall (0 : Fin 2 → Loc v) 1, ψ (z 1 * (t * z 0)) := by
        rw [← a, gauss]; congr! 3 with z; simp [vecMul, dotProduct, form]; linear_combination t * z 1 ^ 2 * e
    _ = ∫ z in closedBall 0 1 ×ˢ closedBall 0 1, ψ (z.2 * (t * z.1)) := by
        rw [← (volume_preserving_finTwoArrow (Loc v)).setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _)]
        congr 2; ext z; rw [mem_square]; simp
    _ = ∫ x in closedBall 0 1, (closedBall (0 : Loc v) ‖t⁻¹‖).indicator (fun _ => 1) x := by
        rw [Measure.volume_eq_prod, setIntegral_prod _ (ContinuousOn.integrableOn_compact ((isCompact_closedBall ..).prod (isCompact_closedBall ..)) (by fun_prop))]
        simp [integral_disc s, Set.indicator, ← le_inv_mul_iff₀ pos]
    _ = _ := by
        rw [setIntegral_indicator measurableSet_closedBall, Set.inter_eq_right.2 (closedBall_subset_closedBall (by simpa using inv_le_one_of_one_le₀ big)),
          setIntegral_const, volume_disc (by simpa using pos)]
        simp

section
variable (no : ∀ r, r * r ≠ c + r)
include no

theorem gauss_unit (e : ‖y‖ = 1) : gauss ψ c (y * t) = gauss ψ c t := by
  obtain ⟨z, rfl⟩ := exists_form_eq l u e
  obtain ⟨a, b⟩ := max_le_iff.1 ((pow_eq_one_iff_of_nonneg (by positivity) two_ne_zero).1 (norm_form l u no z ▸ e)).le
  rw [gauss, gauss, ← integral_square (g := times c z) (by simp only [times, Fin.forall_fin_two]; exact ⟨⟨a, b⟩, norm_mul_le_of l b, norm_add_le_of a b⟩)
    (by rwa [det_times]) fun z => ψ (t * form c z)]
  simp only [form_times, mul_assoc, mul_left_comm]

theorem mean_gauss (le : ‖y‖ ≤ 1) (a : ‖t‖ * ‖y‖ ^ 2 ≤ 1) (b : 1 ≤ ‖t‖ * ‖y‖ ^ 2 * pnorm v) : ∫ x in closedBall 0 1, gauss ψ c (x * t) = ‖y‖ ^ 2 := by
  have cont := s.constant.continuous
  have ne : y ≠ 0 := by rintro rfl; norm_num at b
  have key (x : Loc v) : ‖t‖ * ‖x‖ ^ 2 ≤ 1 ↔ ‖x‖ ≤ ‖y‖ := by
    refine ⟨fun h => not_lt.1 fun lt => ?_, fun h => le_trans (by gcongr) a⟩
    have pos := (norm_nonneg y).trans_lt lt
    have := (norm_lt_one_iff (y := y / x)).1 (by rwa [norm_div, div_lt_one pos])
    rw [norm_div, div_le_iff₀ pos, le_inv_mul_iff₀ (pnorm_pos v)] at this
    have : ‖t‖ * (pnorm v * ‖y‖) ^ 2 ≤ 1 := le_trans (by gcongr) h
    nlinarith [one_lt_pnorm' v]
  have (z : Fin 2 → Loc v) : ∫ x in closedBall 0 1, ψ (x * t * form c z) = (closedBall 0 ‖y‖).indicator (fun _ => 1) z := by
    simp only [mul_assoc, integral_disc s, Set.indicator, mem_square, norm_mul, norm_form l u no, ← max_le_iff]
    obtain e | e := max_choice ‖z 0‖ ‖z 1‖ <;> simp only [e, key]
  unfold gauss
  rw [integral_integral_swap (by
    rw [Measure.prod_restrict]; exact ContinuousOn.integrableOn_compact ((isCompact_closedBall ..).prod (isCompact_closedBall ..)) (by fun_prop))]
  simp only [this]
  rw [setIntegral_indicator measurableSet_closedBall, Set.inter_eq_right.2 (closedBall_subset_closedBall le), setIntegral_const, volume_square ne]
  simp

theorem gauss_shell {ϖ : Loc v} (e : ‖ϖ‖ = (pnorm v : ℝ)⁻¹) :
    (∫ x in closedBall 0 1, gauss ψ c (x * (ϖ * t))) - gauss ψ c t = pnorm v * ((∫ x in closedBall 0 1, gauss ψ c (x * t)) - gauss ψ c t) := by
  have cont : Continuous (gauss ψ c) := continuous_iff_continuousAt.2 fun x => EventuallyEq.continuousAt <|
    eventually_of_mem (closedBall_mem_nhds x one_pos) fun y m => gauss_congr (fun _ => s.eq_one) l (mem_closedBall_iff_norm.1 m)
  have sub (y) : (∫ x in closedBall 0 1, gauss ψ c (x * y)) - gauss ψ c t = ∫ x, (closedBall 0 1).indicator (fun x => gauss ψ c (x * y) - gauss ψ c t) x := by
    rw [integral_indicator measurableSet_closedBall, integral_sub]
    · simp [Measure.real, volume_ball]
    all_goals exact ContinuousOn.integrableOn_compact (isCompact_closedBall ..) (by fun_prop)
  have pos : 0 < ‖ϖ‖ := e ▸ inv_pos.2 (pnorm_pos v)
  rw [sub, sub, show (pnorm v : ℂ) = (‖ϖ‖⁻¹ : ℝ) by simp [e], ← integral_scale (norm_pos_iff.1 pos)]
  congr 1 with x
  have : ‖x‖ ≤ 1 ↔ ‖ϖ * x‖ < 1 := by rw [norm_lt_one_iff, ← e, norm_mul, mul_le_iff_le_one_right pos]
  simp only [Set.indicator, mem_closedBall_zero_iff, this]
  obtain h | h | h := lt_trichotomy ‖ϖ * x‖ 1
  · rw [ite_eq_left h, ite_eq_left h.le, mul_left_comm, mul_assoc]
  · rw [ite_eq_right h.not_lt, gauss_unit s l u no h]; simp
  · rw [ite_eq_right h.not_gt, ite_eq_right h.not_ge]

end

theorem gauss_large (big : 1 ≤ ‖t‖) : gauss ψ c t = sign c t / ‖t‖ := by
  by_cases no : ∃ r, r * r = c + r
  · rw [sign_split no, gauss_split s l u no.choose_spec big, one_div]
  rw [not_exists] at no
  obtain ⟨k, e⟩ := exists_norm_eq_zpow (norm_pos_iff.1 (one_pos.trans_le big))
  lift k to ℕ using (one_le_zpow_iff_right₀ (one_lt_pnorm' v)).1 (e ▸ big)
  obtain ⟨ϖ, w⟩ : ∃ ϖ : Loc v, ‖ϖ‖ = (pnorm v : ℝ)⁻¹ := ⟨_, norm_uniformiser v⟩
  have q := one_lt_pnorm' v
  have mean {t : Loc v} (j : ℕ) (h : ‖t‖ = pnorm v ^ (2 * j) ∨ ‖t‖ = pnorm v ^ (2 * j) / pnorm v) :
      ∫ x in closedBall 0 1, gauss ψ c (x * t) = (pnorm v ^ (2 * j) : ℂ)⁻¹ := by
    have e : ‖ϖ ^ j‖ ^ 2 = (pnorm v ^ (2 * j) : ℝ)⁻¹ := by simp [w, ← pow_mul']
    rw [mean_gauss s l u no (y := ϖ ^ j) (by rw [norm_pow, w]; exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ q.le)), ← Complex.ofReal_pow, e]
    · simp
    all_goals obtain h | h := h <;> rw [h, e] <;> field_simp <;> linarith
  have shell := gauss_shell s l u no (t := t) w
  have a : (pnorm v : ℂ) ≠ 0 := mod_cast (pnorm_pos v).ne'
  have b : (pnorm v : ℂ) - 1 ≠ 0 := sub_ne_zero.2 (mod_cast q.ne')
  rw [sign_inert no e, e]
  simp only [zpow_natCast] at e ⊢
  apply mul_left_cancel₀ b
  obtain ⟨j, rfl | rfl⟩ := k.even_or_odd'
  · rw [mean j (.inl e), mean j (.inr (by rw [norm_mul, w, e, inv_mul_eq_div]))] at shell
    rw [Even.neg_one_pow (by simp)]; push_cast; linear_combination shell
  · rw [mean (t := t) (j + 1) (.inr (by rw [e]; field_simp; ring)), mean j (.inl (by rw [norm_mul, w, e]; field_simp; ring))] at shell
    rw [Odd.neg_one_pow (by simp)]; push_cast
    linear_combination (norm := (field_simp; ring)) shell

theorem gauss_dual (e : ‖y * t‖ = 1) : gauss ψ c y = sign c t * ‖t‖ * gauss ψ c t := by
  have eq := sign_eq_of_mul (c := c) e
  rw [norm_mul] at e
  have ne : (‖t‖ : ℂ) ≠ 0 := mod_cast right_ne_zero_of_mul_eq_one e
  obtain h | h := le_total ‖t‖ 1
  · rw [gauss_small (fun _ => s.eq_one) l h, gauss_large s l u (by nlinarith [norm_nonneg y]), eq, eq_inv_of_mul_eq_one_left e]; simp
  · rw [gauss_large s l u h, gauss_small (fun _ => s.eq_one) l (by nlinarith [norm_nonneg y])]; field_simp; exact sign_sq.symm

theorem gauss_ne_zero : gauss ψ c t ≠ 0 := by
  obtain h | h := le_total ‖t‖ 1
  · simp [gauss_small (fun _ => s.eq_one) l h]
  · rw [gauss_large s l u h]; exact div_ne_zero (fun e => by simpa [e] using sign_sq (c := c) (x := t)) (mod_cast (one_pos.trans_le h).ne')

end RamanujanBound.Change.Quadratic

import Gln.Reciprocity.FontaineMazur.DeRham.MovingFamily.LeadingTermsAsSteps
import Gln.Reciprocity.FontaineMazur.DeRham.Sections.Basic

noncomputable section

open Real Set MeasureTheory MetricLattice RealFiltration Discrete

namespace FontaineMazurTheory.DeRham.Moving

open Cover Registers

variable {Λ : DepthSpace} {P : PrimeDepths Λ} {G : Ground Λ} {E B : Bundle Λ} [Registers G] {δ : Λ} {s e : ℝ}
  {x x' : RealFiltration G.Sub}

theorem integral_marks_le {K : Type} [Group K] (ρ : K →* LocalPerm) {κ κ' : K} (hδ : 0 ≤ δ) (hs : 0 ≤ s)
    (h : ∀ a, lengthMod δ (((ρ κ')⁻¹ • x').step (a + s)) (((ρ κ)⁻¹ • x).step a) ≤ e) :
    ∫ a, lengthMod δ ((marks ρ x' κ').step a) ((marks ρ x κ).step a) ≤ 2 * e + size δ * s := by
  have i := (integrable_jump ((ρ κ')⁻¹ • x') s (-1) 1).const_mul (size δ)
  have := size_nonneg hδ
  rw [← integral_sub_right_eq_self _ 1]
  refine (integral_mono_of_nonneg (.of_forall fun _ => lengthMod_nonneg ..)
    (((intervalIntegrable_const (c := e)).add i).1.integrable_indicator measurableSet_Ioc) (.of_forall fun a => ?_)).trans ?_
  · simp only [step_marks, sub_add_cancel, ← step_perm]
    by_cases h₁ : a - 1 ≤ -2
    · rw [if_pos h₁, if_pos h₁, indicator_of_notMem fun m => by linarith [m.1], lengthMod_self]
    rw [if_neg h₁, if_neg h₁]
    by_cases h₂ : a - 1 ≤ 0
    · rw [if_pos h₂, if_pos h₂, indicator_of_mem (show a ∈ Ioc (-1) 1 from ⟨by linarith, by linarith⟩)]
      grw [lengthMod_triangle δ _ (((ρ κ')⁻¹ • x').step (a + s)), h]
      rw [lengthMod_of_ge hδ (antitone_step _ (by linarith)), add_comm]; rfl
    · rw [if_neg h₂, if_neg h₂, indicator_of_notMem fun m => by linarith [m.2], lengthMod_self]
  · rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_add (by simp) i, intervalIntegral.integral_const_mul]
    grw [integral_jump_le _ hs]
    norm_num

variable {F : Type} [Field F] [NumberField F] [IsGalois ℚ F] {V : PlaceDepths P (Primes.ramified F) (Primes.law F)}
  {S : (Pt Gal(F/ℚ) → ℝ) → E.Sub} {Q : Form Gal(F/ℚ)} {γ u u' m : ℝ} {t : Tensor E G.toBundle B} {q : ℕ}
  (curve : IsGaloisCurve V Q γ t S) (prime : q.Prime) (good : q ∉ Primes.ramified F)

include curve prime good

namespace IsGaloisCurve

theorem lengthMod_cells_le (hm : 0 < m) (le : m ≤ s * exp u') (eq : u = log q + u') (g κ : Gal(F/ℚ)) {a : ℝ} (ha : a ∈ Icc 0 2) :
    lengthMod (m • V q g) (S (a • cell (Ico u (u + 1 / 2)) (g * κ))) (S (a • cell (Ico u' (u' + 1 / 2)) κ)) ≤
      size (m • V q g) * s / 8 / Fintype.card Gal(F/ℚ) := by
  have h := curve.isCurve.toIsPrecurve
  have hδ := smul_nonneg hm.le (V.nonneg q g)
  have := size_nonneg hδ
  have hs : 0 < s := pos_of_mul_pos_left (hm.trans_le le) (exp_pos _).le
  have c := isDivisor_cell' u' (u' + 1 / 2) κ
  have a₀ := le_max_right (a - s) 0
  have a₁ : max (a - s) 0 ≤ a := max_le (by linarith) ha.1
  have fermat := h.fermat (p := q) (j := 1) (L := 0) (A := {g}) ⟨prime, good⟩ one_ne_zero hm (by simp) .zero
    ((isDivisor_cell' u (u + 1 / 2) (g * κ)).smul ha.1) (c.smul a₀)
    (by rw [zero_add]; exact admissible_cell a₀ (by simp) (by linarith [ha.2]) κ) <| by
      rintro _ rfl y pos
      obtain ⟨⟨h₁, h₂⟩, rfl⟩ := cell_ne_zero.1 (right_ne_zero_of_mul pos.ne')
      have big : 0 ≤ a - s := le_of_not_ge fun h => by simp [max_eq_right h] at pos
      have : m / min y.freq (Pt.frob q ‹_› * y).freq ≤ s := by
        rw [div_le_iff₀ (by positivity)]
        refine le.trans (mul_le_mul_of_nonneg_left (le_min (exp_le_exp.2 h₁) (exp_le_exp.2 ?_)) hs.le)
        simp only [Pt.mul_u, Pt.frob_u]; linarith [log_natCast_nonneg q]
      simp only [Pi.smul_apply, zpow_one, smul_eq_mul]
      rw [cell_of_mem (I := Ico u' _) ⟨h₁, h₂⟩ rfl, 
        cell_of_mem (by constructor <;> simp only [Pt.mul_u, Pt.frob_u] <;> linarith) (by rfl),
        max_eq_left big]
      linarith
  rw [zero_add, zero_add, V.toPlaces_above_singleton] at fermat
  have le' := smul_le_smul_of_nonneg_right a₁ c.nonneg
  have v := h.val_sub_le (c.smul a₀) (c.smul ha.1) le'
  rw [deg_smul, deg_smul, deg_cell' _ (by norm_num), ← sub_mul, ← le_div_iff₀' (by norm_num)] at v
  refine (relVal_mono fermat le_rfl).trans ((lengthMod_of_ge hδ (h.anti (c.smul a₀) (c.smul ha.1) le')).trans_le ?_)
  grw [v, ← le_max_left (a - s) 0]
  exact le_of_eq (by ring)

theorem lengthMod_sections_le_of_cells (hm : 0 < m) (g : Gal(F/ℚ)) (f : Gal(F/ℚ) → Gal(F/ℚ)) {c : ℝ}
    {y y' : Gal(F/ℚ) → RealFiltration G.Sub} (hy : ∀ κ, y κ ∈ Icc (const (-2)) (const 0))
    (hy' : ∀ κ, y' κ ∈ Icc (const (-2)) (const 0))
    (cells : ∀ κ, ∀ a ∈ Icc (0 : ℝ) 2, lengthMod (m • V q g) (S (a • cell (Ico u' (u' + 1 / 2)) (f κ)))
      (S (a • cell (Ico u (u + 1 / 2)) κ)) ≤ c / 8 / Fintype.card Gal(F/ℚ))
    (steps : ∀ κ, ∫ a, lengthMod (m • V q g) ((y' (f κ)).step a) ((y κ).step a) ≤ e) :
    lengthMod (m • V q g) (sections t S (Ico u' (u' + 1 / 2)) y') (sections t S (Ico u (u + 1 / 2)) y) ≤ (c + e) / 8 := by
  have h := curve.isCurve.toIsPrecurve
  have hδ := smul_nonneg hm.le (V.nonneg q g)
  grw [lengthMod_sections_le]
  rw [(curve.apart q prime good).sheetContact_eq_zero (by norm_num) hy (by norm_num) le_rfl (by norm_num) hm hδ
    (smul_le_smul_of_nonneg_left (V.le_primeDepth q g) hm.le), add_zero]
  refine (Finset.sum_le_card_nsmul _ _ ((c + e) / 8 / Fintype.card Gal(F/ℚ)) fun κ _ => ?_).trans_eq (by simp; field_simp)
  have d := isDivisor_cell' u (u + 1 / 2) κ
  have h₁ := lengthMod_obeying_le t hδ (antitoneOn_orders h (isDivisor_cell' ..)) (antitoneOn_orders h d) (by norm_num)
    (hy' (f κ)).1 (cells κ)
  have h₂ := (lengthMod_condition t h d (by norm_num) (admissible_cell (by norm_num) (by simp) (by norm_num) κ)
    (hy' (f κ)) (hy κ) hδ).le
  rw [deg_cell' _ (by norm_num), ← le_div_iff₀' (by norm_num)] at h₂
  grw [steps] at h₂
  refine (lengthMod_mono le_rfl (sections_le t (f κ)) le_rfl).trans ((lengthMod_triangle ..).trans ((add_le_add h₁ h₂).trans_eq ?_))
  rw [G.dim_eq]; ring

theorem sections_congruent (ρ : Gal(F/ℚ) →* LocalPerm) (hm : 0 < m) (hs : 0 < s) (le : m ≤ 3 * exp u') (eq : u = log q + u')
    (g : Gal(F/ℚ)) (he : size (m • V q g) * s ^ 2 + defect (m • V q g) ((ρ g)⁻¹ • x) x' / s ^ 2 ≤ e) :
    lengthMod ((s * m) • V q g) (sections t S (Ico u (u + 1 / 2)) (marks ρ x)) (sections t S (Ico u' (u' + 1 / 2)) (marks ρ x')) ≤ e ∧
    lengthMod ((s * m) • V q g) (sections t S (Ico u' (u' + 1 / 2)) (marks ρ x')) (sections t S (Ico u (u + 1 / 2)) (marks ρ x)) ≤ e := by
  have hδ := smul_nonneg hm.le (V.nonneg q g)
  have pos := mul_pos hs hm
  have hδ' := smul_nonneg pos.le (V.nonneg q g)
  have steps κ a := lengthMod_steps_le hδ hs ((ρ κ)⁻¹ • (ρ g)⁻¹ • x) ((ρ κ)⁻¹ • x') a
  simp only [defect_perm hδ] at steps
  simp only [smul_smul, ← mul_inv_rev, ← map_mul] at steps
  have cells κ a := curve.lengthMod_cells_le prime good (s := 3 * s) (a := a) pos (by nlinarith) eq g κ
  have bound : (size ((s * m) • V q g) * (3 * s) + (2 * e + size ((s * m) • V q g) * s)) / 8 ≤ e := by
    rw [mul_smul, size_smul s]
    linarith [div_nonneg (defect_nonneg hδ ((ρ g)⁻¹ • x) x') (sq_nonneg s), mul_nonneg (size_nonneg hδ) (sq_nonneg s)]
  constructor <;> refine le_trans ?_ bound
  · exact curve.lengthMod_sections_le_of_cells prime good pos g (g * ·) (marks_mem ρ _) (marks_mem ρ _) cells fun κ =>
      integral_marks_le ρ hδ' hs.le fun a => (steps κ a).1.trans he
  · refine curve.lengthMod_sections_le_of_cells prime good pos g (g⁻¹ * ·) (marks_mem ρ _) (marks_mem ρ _) (fun κ a ha => ?_)
      fun κ => integral_marks_le ρ hδ' hs.le fun a => by simpa only [mul_inv_cancel_left] using (steps (g⁻¹ * κ) a).2.trans he
    have v u (κ : Gal(F/ℚ)) := curve.isCurve.val_eq ((isDivisor_cell' u (u + 1 / 2) κ).smul ha.1)
    simp only [deg_smul, deg_cell' _ one_half_pos.le] at v
    refine le_trans (sub_nonpos.1 ?_) (cells (g⁻¹ * κ) a ha)
    rw [mul_inv_cancel_left, lengthMod_sub_lengthMod hδ', mul_left_cancel₀ four_ne_zero ((v u' _).trans (v u κ).symm)]
    simp

end IsGaloisCurve

end FontaineMazurTheory.DeRham.Moving

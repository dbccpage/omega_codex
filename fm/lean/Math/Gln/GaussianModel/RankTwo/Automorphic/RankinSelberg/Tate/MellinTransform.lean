import Gln.GaussianModel.RankTwo.Automorphic.RankinSelberg.Tate.PlaneMoments
import Gln.GaussianModel.RankTwo.Automorphic.RankinSelberg.EulerProducts
import Gln.GaussianModel.RankTwo.Automorphic.Measure.SiegelFormula

noncomputable section
namespace Automorphic.Rankin
open NumberField Filter Topology ComplexConjugate GaussianFoundations.Ideles RankTwoForms.Statement
open MeasureTheory hiding integral
open Complex (I)
open mixedEmbedding (mixedSpace)
open Matrix.GeneralLinearGroup (upperRightHom)
open scoped SchwartzMap Classical Matrix
variable {F : Type} [Field F] [NumberField F] {H : GA F → ℂ} {C : ℕ → ℝ} (χ : Class F →ₜ* Circle) {s : ℂ} {g h : GA F} {Φ : (Fin 2 → Adele F) → ℂ} {r : ℝ}

theorem periodic_upper (p : IsProjective H) (g) : Tate.Periodic fun x => H (upperRightHom x * g) := fun a x => by
  simpa only [AddChar.map_add_eq_mul, mul_assoc, map_upper] using p.left (upperRightHom a) (upperRightHom x * g)

theorem constTerm_out (p : IsProjective H) (y : Idele F) (g) : constTerm H (diagonalGL (y : Class F).out 1 * g) = constTerm H (diagonalGL y 1 * g) := by
  obtain ⟨⟨_, a, rfl⟩, e⟩ := QuotientGroup.mk_out_eq_mul (IdeleGroup.principalSubgroup (𝓞 F) F) y
  rw [e, constTerm, ← (periodic_upper p _).integral_mul a.ne_zero]
  congr with x
  rw [← p.left (diagonalGL a 1) (upperRightHom x * _), map_diagonalGL]
  simp only [← mul_assoc]; rw [diagonalGL_mul_upper, mul_assoc _ (diagonalGL _ _) (diagonalGL _ _), diagonalGL_mul, mul_comm y]
  simp only [map_one, inv_one, mul_one]; rfl

theorem zeta_upper (p : IsProjective H) (s x g) : zeta H χ s (upperRightHom x * g) = zeta H χ s g := by
  unfold zeta; congr with c
  rw [← mul_assoc, diagonalGL_mul_upper, mul_assoc, IsModular.constTerm_upper fun γ _ => p.left γ]

theorem zeta_diagonal (p : IsProjective H) (s) (a d : Idele F) (g) : zeta H χ s (diagonalGL a d * g) = power χ (s - 1) (d / a : Idele F) * zeta H χ s g := by
  rw [zeta, zeta, ← integral_const_mul, ← integral_mul_left_eq_self _ ((d / a : Idele F) : Class F)]
  congr with c
  induction c using QuotientGroup.induction_on with | H y
  rw [map_mul, mul_left_comm, ← QuotientGroup.mk_mul, constTerm_out p, constTerm_out p, constTerm, constTerm]
  congr 3 with x
  rw [← p.central d (upperRightHom x * (diagonalGL y 1 * g)), ← mul_assoc (diagonalGL d d), diagonalGL_comm, mul_assoc]
  simp only [← mul_assoc (diagonalGL _ _), diagonalGL_mul, mul_right_comm _ y, div_mul_cancel, one_mul, mul_one]

theorem zeta_right (i : ∀ g, H (g * h) = H g) (s g) : zeta H χ s (g * h) = zeta H χ s g := by simp only [zeta, constTerm, ← mul_assoc, i]

theorem zeta_ofRow (p : IsProjective H) (s) (d : g.det = 1) : zeta H χ s (ofRow (g.1 1)) = zeta H χ s g := by
  obtain ⟨x, e⟩ := exists_upper_mul ((det_ofRow _).trans d.symm) (row_ofRow g)
  rw [e, zeta_upper χ p]

variable (F) in
theorem integrable_exp_neg_mul_abs_pos {δ : ℝ} (p : 0 < δ) : Integrable fun c : Class F => Real.exp (-δ * |pos c|) := by
  refine Facts.measurePreserving_pos.integrable_comp_of_integrable (g := fun t => Real.exp (-δ * |t|)) ?_
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := 0)]
  exact .union ((integrableOn_exp_mul_Iic p 0).congr_fun (fun t h => by simp [abs_of_nonpos h.out]) measurableSet_Iic)
    ((exp_neg_integrableOn_Ioi 0 p).congr_fun (fun t h => by simp [abs_of_pos h.out]) measurableSet_Ioi)

theorem exists_mellin_majorant (l : 1 < s.re) : ∃ (A : ℕ) (w : Class F → ℝ), Integrable w ∧ ∀ c (z : ℂ) (M N : ℝ), ‖z‖ ≤ M → ‖z‖ ≤ N * Real.exp (A * pos c) →
    ‖z * power χ (s - 1) c‖ ≤ max M N * w c := by
  obtain ⟨A, a⟩ := exists_nat_ge (2 * s.re)
  refine ⟨A, _, integrable_exp_neg_mul_abs_pos F (sub_pos.2 l), fun c z M N p q => ?_⟩
  rw [norm_mul, norm_power, Complex.sub_re, Complex.one_re]
  obtain h | h := le_total 0 (pos c)
  · grw [abs_of_nonneg h, p, ← le_max_left]
  have : 0 ≤ max M N := le_max_of_le_left ((norm_nonneg _).trans p)
  grw [abs_of_nonpos h, q, mul_assoc, ← Real.exp_add]
  gcongr
  · simp
  nlinarith

theorem norm_constTerm_le_of {M : ℝ} (l : ∀ x, ‖H (upperRightHom x * g)‖ ≤ M) : ‖constTerm H g‖ ≤ M := by
  simpa [constTerm, Measure.real] using norm_integral_le_of_norm_le_const (μ := volume.restrict (domain F)) (.of_forall l)

namespace Decays
variable (d : Decays H C)
include d

theorem nonneg (A) : 0 ≤ C A :=
  le_trans (by simp) (d.le A 1 (Fin.forall_fin_two.2 ⟨by simp [cube], by simpa using one_mem_unitCube⟩))

theorem le_rowLe (A : ℕ) (w : RowLe (g.1 1) r) : ‖H g‖ * inorm g.det ^ A ≤ C A * r ^ (2 * A) := by
  have := w.one_le; have := inorm_pos g.det
  obtain ⟨t, -, m, l⟩ := w
  have k := d.le A (diagonalGL t t * g) fun i => by rw [Units.val_mul, Matrix.mul_apply]; simpa using m i
  rw [d.central, map_mul, det_diagonalGL, map_mul, map_mul] at k
  grw [← k]
  exact (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (n := 2 * A) l)).trans_eq (by ring)

theorem norm_le (g) : ‖H g‖ ≤ C 0 := by simpa using d.le_rowLe 0 (eventually_rowLe (g.1 1)).choose_spec.self_of_nhds

theorem constTerm_rowLe (A : ℕ) (w : RowLe (g.1 1) r) (c : Class F) :
    ‖constTerm H (diagonalGL c.out 1 * g)‖ ≤ C A * r ^ (2 * A) / inorm g.det ^ A * Real.exp (A * pos c) := norm_constTerm_le_of fun x => by
  have := inorm_pos g.det
  have k := d.le_rowLe (g := upperRightHom x * (diagonalGL c.out 1 * g)) (r := r) A (by
    convert w using 1; ext1 i; simp only [Units.val_mul, Matrix.mul_apply]; simp)
  simp only [map_mul, det_upper, det_diagonalGL, one_mul, mul_one, inorm_eq_exp c.out, QuotientGroup.out_eq', Real.exp_neg] at k
  grw [← k, Real.exp_nat_mul, mul_pow, inv_pow]; exact le_of_eq (by field_simp)

theorem constTerm_le (A : ℕ) (e : g.det = 1) (m : ∀ i, g.1 1 i ∈ cube F 1) (c : Class F) :
    ‖constTerm H (diagonalGL c.out 1 * g)‖ ≤ C A * Real.exp (A * pos c) := by
  simpa [e] using d.constTerm_rowLe A (g := g) (r := 1) ⟨1, one_mem_unitCube, by simpa using m, by simp⟩ c

theorem continuous_constTerm : Continuous fun p : GA F × Class F => constTerm H (diagonalGL p.2.out 1 * p.1) := by
  have := d.continuous
  have c : Continuous (constTerm H) := continuous_of_dominated (fun g => (this.comp (Matrix.GeneralLinearGroup.continuous_upperRightHom.mul_const g)).aestronglyMeasurable)
    (fun g => .of_forall fun x => d.norm_le _) (integrable_const _) (.of_forall fun x => by fun_prop)
  rw [(IsOpenQuotientMap.id.prodMap QuotientGroup.isOpenQuotientMap_mk).isQuotientMap.continuous_iff]
  simp only [Function.comp_def, Prod.map, constTerm_out d.1]
  fun_prop

theorem exists_majorant (l : 1 < s.re) (g : GA F) : ∃ w : Class F → ℝ, Integrable w ∧
    ∀ᶠ h in 𝓝 g, ∀ c, ‖constTerm H (diagonalGL c.out 1 * h) * power χ (s - 1) c‖ ≤ w c := by
  obtain ⟨A, w, i, k⟩ := exists_mellin_majorant χ l
  obtain ⟨r, e⟩ := eventually_rowLe (g.1 1)
  have a : Continuous fun h : GA F => h.1 1 := continuous_pi fun i => Units.continuous_val.matrix_elem 1 i
  have b : Continuous fun h : GA F => C A * r ^ (2 * A) / inorm h.det ^ A :=
    continuous_const.div ((continuous_inorm.comp Matrix.GeneralLinearGroup.continuous_det).pow A) fun h => (pow_pos (inorm_pos _) _).ne'
  refine ⟨_, i.const_mul (max (C 0) (C A * r ^ (2 * A) / inorm g.det ^ A + 1)), ?_⟩
  filter_upwards [(a.tendsto g).eventually e, (b.tendsto g).eventually_le_const (lt_add_one _)] with h p q c
  exact k c _ _ _ (norm_constTerm_le_of fun _ => d.norm_le _) (by grw [d.constTerm_rowLe A p, q])

theorem continuous_profile (g) : Continuous fun c : Class F => constTerm H (diagonalGL c.out 1 * g) :=
  d.continuous_constTerm.comp (f := fun c => (g, c)) (by fun_prop)

theorem integrable (l : 1 < s.re) (g) : Integrable fun c : Class F => constTerm H (diagonalGL c.out 1 * g) * power χ (s - 1) c := by
  obtain ⟨w, i, e⟩ := d.exists_majorant χ l g
  exact i.mono' ((d.continuous_profile g).mul (continuous_power ..)).aestronglyMeasurable (.of_forall e.self_of_nhds)

theorem continuous_zeta (l : 1 < s.re) : Continuous (zeta H χ s) := continuous_iff_continuousAt.2 fun g => by
  obtain ⟨w, i, e⟩ := d.exists_majorant χ l g
  exact continuousAt_of_dominated (.of_forall fun h => (d.integrable χ l h).1) (e.mono fun _ => .of_forall) i
    (.of_forall fun c => ((d.continuous_constTerm.comp (f := fun g => (g, c)) (by fun_prop)).mul continuous_const).continuousAt)

theorem exists_weight {A : ℕ} {M : ℝ} (p : Spread Φ A M) : ∃ w : (Fin 2 → Adele F) → ℝ, Integrable w ∧ ∫ y, w y ≤ C A * M ∧
    ∀ᵐ y, ∀ c : Class F, ‖Φ y * constTerm H (diagonalGL c.out 1 * ofRow y)‖ ≤ w y * Real.exp (A * pos c) := by
  obtain ⟨w, i, j, h⟩ := p
  have := d.nonneg A
  refine ⟨_, i.const_mul (C A), by grw [integral_const_mul, j], ae_row_ofRow.mono fun y e c => ?_⟩
  obtain ⟨r, a, b⟩ := h y
  grw [norm_mul, d.constTerm_rowLe A (e.symm ▸ a), ← b]
  exact le_of_eq (by simp only [det_ofRow, map_one]; ring)

theorem integrable_prod (l : 1 < s.re) (r : Tate.Rapid Φ) :
    Integrable (fun p : (Fin 2 → Adele F) × Class F => Φ p.1 * constTerm H (diagonalGL p.2.out 1 * ofRow p.1) * power χ (s - 1) p.2) (volume.prod volume) := by
  obtain ⟨A, w, i, k⟩ := exists_mellin_majorant χ l
  obtain ⟨u, a, -, p⟩ := d.exists_weight (exists_spread r 0).choose_spec
  obtain ⟨v, b, -, q⟩ := d.exists_weight (exists_spread r A).choose_spec
  refine ((a.sup b).mul_prod i).mono' (Measurable.aestronglyMeasurable (((r.continuous.measurable.comp measurable_fst).mul
    (d.continuous_constTerm.measurable.comp (measurable_ofRow.prodMap measurable_id))).mul ((continuous_power ..).measurable.comp measurable_snd))) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (p.and q)] with x h
  exact k _ _ _ _ (by simpa using h.1 x.2) (h.2 _)

theorem integrable_pairing (l : 1 < s.re) (r : Tate.Rapid Φ) : Integrable fun y => Φ y * zeta H χ s (ofRow y) := by
  simpa only [mul_assoc, integral_const_mul, zeta] using (d.integrable_prod χ l r).integral_prod_left

end Automorphic.Rankin.Decays

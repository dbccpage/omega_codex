import Gln.GaussianModel.RankTwo.Automorphic.Measure.SiegelFormula
import Gln.GaussianModel.RankTwo.Automorphic.StandardLFunction.IdeleHaarMeasure

noncomputable section
namespace Automorphic
open NumberField MeasureTheory Topology GaussianFoundations.Ideles RankTwoForms.Statement
open Matrix.GeneralLinearGroup (map upperRightHom)
open mixedEmbedding (mixedSpace)
open scoped Matrix ENNReal
open scoped Classical
variable {F : Type} [Field F] [NumberField F] {𝔫 : Ideal (𝓞 F)} {P : GA F → ℝ≥0∞}
attribute [local instance] countable

theorem localLevel_nhds (n : 𝔫 ≠ ⊥) : ∀ᶠ g : GA F in 𝓝 1, ∀ v, map (ev v) g ∈ localLevel v 𝔫 := by
  have : ∀ᶠ g : GA F in 𝓝 1, ∀ i j v, ‖((map (ev v) g).1 - 1) i j‖ ≤ absAt v 𝔫 := Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => by
    have c : Continuous fun g : GA F => (g.1 - 1) i j := (Units.continuous_val.sub continuous_const).matrix_elem i j
    filter_upwards [c.tendsto' 1 0 (by simp) (small_mem_nhds (mt Ideal.absNorm_eq_zero_iff.1 n) one_pos)] with g m v
    rw [map_sub_one]; exact (m.2 v).trans (by simpa using norm_le_absAt (v := v) 𝔫.absNorm_mem)
  filter_upwards [this, (continuous_inv.tendsto' 1 1 inv_one).eventually this] with g a b v using ⟨(a · · v), (b · · v)⟩

theorem det_archGL_eq_one {y : GL (Fin 2) (mixedSpace F)} (h : y.det = 1) : (archGL y).det = 1 := GA.det_eq_one (by simpa) (by simp)

theorem IsModular.lintegralConstantTerm_class (i : IsModular P) {t s : Idele F} (e : (t : Class F) = s) (g) :
    lintegralConstantTerm P (diagonalGL t⁻¹ t * g) = lintegralConstantTerm P (diagonalGL s⁻¹ s * g) := by
  obtain ⟨a, e⟩ := QuotientGroup.eq.1 e
  rw [← i.lintegralConstantTerm_diag a, ← mul_assoc, diagonalGL_mul, ← mul_inv, mul_comm _ t, eq_inv_mul_iff_mul_eq.1 e]

namespace Cusp

theorem near_one (n : 𝔫 ≠ ⊥) : ∀ᶠ g : GA F in 𝓝 1, g.det = 1 → ∃ (d : Idele F) (u : mixedSpace F), ∃ k ∈ congruence 𝔫, k.det = 1 ∧
    |pos (d : Class F)| < 1 ∧ ‖u‖ < 1 ∧ g.1 1 = d.1 • (archGL (lowerGL u) * k).1 1 := by
  have c (j) : Continuous fun g : GA F => arch (g.1 1 j) := continuous_arch.comp (Units.continuous_val.matrix_elem 1 j)
  have d := (c 1).tendsto' 1 1 (by simp)
  filter_upwards [localLevel_nhds n, d.eventually (Units.nhds 1),
    (((c 0).tendsto 1).mul ((NormedRing.inverse_continuousAt 1).tendsto.comp d)).norm.eventually_lt_const (u := 1) (by simp),
    ((((mixedEmbedding.continuous_norm F).tendsto _).comp d).log (by simp)).abs.eventually_lt_const (u := 1) (by simp)] with g m ⟨d, e⟩ l p o
  have : (map arch g).det = 1 := by simp [Matrix.GeneralLinearGroup.map_det, o]
  refine ⟨archIdele d, _, (archGL (map arch g))⁻¹ * g, by simpa [mem_congruence], by simp [o, det_archGL_eq_one this],
    by simpa [pos_mk, inorm_eq, e] using p, l, ?_⟩
  rw [← row_diagonal_mul (archIdele 1), ← archGL_diagonal, ← mul_assoc, ← map_mul, row_mul]
  conv_lhs => rw [← mul_inv_cancel_left (archGL (map arch g)) g, row_mul]
  refine congrArg (· ᵥ* _) (funext fun j => ?_)
  rw [archGL_apply, archGL_apply]
  fin_cases j <;> simp [← e, mul_left_comm d.1]

variable (F) in
theorem thin (T : ℝ) : ∃ V ∈ 𝓝 (1 : GA F), ∀ k ∈ V, ∀ l ∈ V, ∀ x : Idele F, x.1 = k.1 1 0 * l.1 1 1 - k.1 1 1 * l.1 1 0 → T < pos (x : Class F) := by
  obtain ⟨r, p, l⟩ := (((continuous_pow (Module.finrank ℚ F)).tendsto' (0 : ℝ) 0 (zero_pow Module.finrank_pos.ne')).eventually_lt_const
    (Real.exp_pos (-T))).exists_gt
  have c (j) : Continuous fun g : GA F => g.1 1 j := Units.continuous_val.matrix_elem 1 j
  have := (((c 0).fst'.mul (c 1).snd').sub ((c 1).fst'.mul (c 0).snd')).tendsto' (1, 1) 0 (by simp) (cube_mem_nhds p)
  rw [nhds_prod_eq] at this
  obtain ⟨V, m, h⟩ := Filter.mem_prod_self_iff.1 this
  refine ⟨V, m, fun k a j b x e => ?_⟩
  have := h (Set.mk_mem_prod a b)
  simp only [Set.mem_preimage, Pi.sub_apply, Pi.mul_apply, ← e] at this
  have := inorm_le this ∅
  rw [Finset.prod_empty, mul_one, inorm_eq_exp] at this
  exact neg_lt_neg_iff.1 (Real.exp_lt_exp.1 (this.trans_lt l))

theorem eq_entry {u : Adele F} {k l : GA F} (e : l.1 1 = u • k.1 1) : (l * k⁻¹).1 1 1 = u := by
  rw [row_mul, e, Matrix.smul_vecMul, ← row_mul, mul_inv_cancel]; simp

variable {Ω : Set (GA F)} {T : ℝ} (c : IsCompact Ω)
  (h : ∀ k ∈ Ω, ∀ l ∈ Ω, ∀ x : Idele F, x.1 = k.1 1 0 * l.1 1 1 - k.1 1 1 * l.1 1 0 → -2 * T < pos (x : Class F))
include c h

theorem count : ∃ C : NNReal, ∀ g : GA F, g.det = 1 → ∫⁻ c in {c : Class F | T ≤ pos c},
    ∑' v : {v : Fin 2 → F // v ≠ 0}, ((·.1 1) '' Ω).indicator 1 ((classRep c)⁻¹ • vec v.1 g) ≤ C := by
  obtain ⟨U, cU, mU⟩ : ∃ U : Set (Idele F), IsCompact U ∧ ∀ u : Idele F, ∀ k ∈ Ω, ∀ l ∈ Ω, l.1 1 = u • k.1 1 → u ∈ U :=
    ⟨_, isCompact_units ((c.mul c.inv).image (Units.continuous_val.matrix_elem 1 1)), fun u k a l b e =>
      ⟨⟨_, Set.mul_mem_mul b (Set.inv_mem_inv.2 a), eq_entry e⟩, _, Set.mul_mem_mul a (Set.inv_mem_inv.2 b), eq_entry (eq_inv_smul_iff.2 e.symm)⟩⟩
  refine ⟨(volume U).toNNReal, fun g d => ?_⟩
  have m : MeasurableSet {c : Class F | T ≤ pos c} := measurableSet_le measurable_const continuous_pos.measurable
  by_cases! e : ∃ (s : Idele F) (w : {v : Fin 2 → F // v ≠ 0}), T ≤ pos (s : Class F) ∧ s⁻¹ • vec w.1 g ∈ (·.1 1) '' Ω
  swap
  · exact (setLIntegral_eq_zero m fun c l => ENNReal.tsum_eq_zero.2 fun v => Set.indicator_of_notMem (e _ v (by simpa using l)) _).trans_le zero_le
  obtain ⟨s, w, p, l, ml, el⟩ := e
  rw [eq_inv_smul_iff] at el
  have i := (measurable_one (α := ℝ≥0∞)).indicator cU.measurableSet
  rw [ENNReal.coe_toNNReal cU.measure_ne_top, ← lintegral_indicator_one cU.measurableSet, ← lintegral_mul_left_eq_self _ s⁻¹,
    ← lintegral_classSum (by fun_prop)]
  refine (setLIntegral_mono' m fun c (q : T ≤ _) => ?_).trans (setLIntegral_le_lintegral ..)
  let j (a : Fˣ) : {v : Fin 2 → F // v ≠ 0} := ⟨a⁻¹.1 • w.1, smul_ne_zero a⁻¹.ne_zero w.2⟩
  have inj : j.Injective := fun a b e => inv_injective (Units.ext (smul_left_injective F w.2 (congrArg Subtype.val e)))
  rw [← inj.tsum_eq]
  · refine ENNReal.tsum_le_tsum fun a => Set.indicator_apply_le' (fun ⟨k, hk, ek⟩ => (Set.indicator_of_mem (mU _ k hk l ml ?_) 1).ge) fun _ => zero_le
    have : vec (j a).1 g = (diag a)⁻¹ • vec w.1 g := by
      ext1; simp only [j, vec_apply, Pi.smul_apply, Units.smul_def, smul_eq_mul, map_mul, ← map_inv, diag_val]; ring
    simp only at ek
    rw [ek, this, ← el]; simp only [mul_smul, smul_inv_smul, inv_smul_smul]
  intro v n
  obtain ⟨k, mk, ek⟩ := Set.mem_of_indicator_ne_zero n
  rw [eq_inv_smul_iff] at ek
  have z : v.1 0 * w.1 1 - v.1 1 * w.1 0 = 0 := by_contra fun n => by
    have := h k mk l ml ((classRep c * s)⁻¹ * diag (.mk0 _ n)) <| by
      have d := (congrArg Units.val d).symm.trans (coe_det_two g)
      simp only [funext_iff, Fin.forall_fin_two, Pi.smul_apply, Units.smul_def, smul_eq_mul, vec_apply, Units.val_one] at ek el d
      rw [Units.val_mul, Units.inv_mul_eq_iff_eq_mul]
      simp only [diag_val, Units.val_mk0, map_sub, map_mul, Units.val_mul]
      linear_combination (algebraMap F _ (v.1 0) * algebraMap F _ (w.1 1) - algebraMap F _ (v.1 1) * algebraMap F (Adele F) (w.1 0)) * d -
        congr($(ek.1) * $(el.2)) + congr($(ek.2) * $(el.1))
    simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, mk_diag, mk_classRep, pos_mul, pos_inv, pos_one] at this; linarith
  obtain ⟨x, y, o⟩ := Semifield.isCoprime_iff.2 (Fin.exists_fin_two.1 (Function.ne_iff.1 w.2))
  have e : (x * v.1 0 + y * v.1 1) • w.1 = v.1 := by
    simp only [funext_iff, Fin.forall_fin_two, Pi.smul_apply, smul_eq_mul]
    exact ⟨by linear_combination v.1 0 * o - y * z, by linear_combination v.1 1 * o + x * z⟩
  exact ⟨(Units.mk0 _ (left_ne_zero_of_smul (e.trans_ne v.2)))⁻¹, Subtype.ext e⟩

theorem cone : ∃ C : NNReal, ∀ P : GA F → ℝ≥0∞, Measurable P → IsModular P → ∫⁻ c in {c : Class F | T ≤ pos c}, ∫⁻ y in (·.1 1) '' Ω,
    .ofReal (Real.exp (-2 * pos c)) * lintegralConstantTerm P (ofRow ((classRep c).1 • y)) ≤ C * ∫⁻ g, P g ∂slLaw F := by
  refine (count c h).imp fun C b P m i => ?_
  have k := (c.image (continuous_row_adelicGL 1)).measurableSet
  generalize (fun g : GA F => g.1 1) '' Ω = B at k b
  have n := (measurable_one (α := ℝ≥0∞)).indicator k
  have (t : Idele F) : ∫⁻ y in B, .ofReal (Real.exp (-2 * pos (t : Class F))) * lintegralConstantTerm P (ofRow (t.1 • y)) =
      ∫⁻ g, P g * ∑' v : {v : Fin 2 → F // v ≠ 0}, B.indicator 1 (t⁻¹ • vec v.1 g) ∂slLaw F := by
    have e (y : Fin 2 → Adele F) : y ᵥ* (diagonalGL t⁻¹ t⁻¹).1 = t⁻¹ • y := by
      ext1 j; fin_cases j <;> simp [Matrix.vecHead, Matrix.vecTail, Units.smul_def, mul_comm]
    have := (preserving_vecMul (diagonalGL t⁻¹ t⁻¹)).lintegral_comp (Measurable.indicator (f := fun y => lintegralConstantTerm P (ofRow (t.1 • y))) (by fun_prop) k)
    rw [lintegral_smul_measure, lintegral_indicator k, det_diagonalGL, ← map_inv, mul_inv, inv_inv, map_mul, inorm_eq_exp, ← Real.exp_add, ← two_mul] at this
    rw [i.lintegral_siegel_formula m (Φ := fun y => B.indicator 1 (t⁻¹ • y)) (by fun_prop), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, neg_mul_comm]
    exact this.symm.trans (lintegral_congr fun y => by simp only [e, Set.indicator_apply, ← Units.smul_def, smul_inv_smul, Pi.one_apply, mul_boole])
  have e (c) := this (classRep c)
  simp only [mk_classRep] at e
  have v (v : Fin 2 → F) : Measurable fun z : Class F × GA F => (classRep z.1)⁻¹.1 • vec v z.2 :=
    (Units.continuous_val.measurable.fun_comp (measurable_classRep.fun_comp measurable_fst).fun_inv).fun_smul ((continuous_vec v).measurable.fun_comp measurable_snd)
  have s := Measurable.tsum (L := .unconditional _) fun w : {v : Fin 2 → F // v ≠ 0} => n.fun_comp (v w)
  simp only [Units.smul_def] at e b
  rw [lintegral_congr e, lintegral_lintegral_swap, ← lintegral_const_mul _ m]
  · refine lintegral_mono_ae (ae_det_slLaw.mono fun g d => ?_)
    have := s.fun_comp (measurable_prodMk_right (y := g))
    dsimp only at this
    grw [lintegral_const_mul _ this, b g d, mul_comm]
  · rw [Function.uncurry_def]; exact ((m.fun_comp measurable_snd).fun_mul s).aemeasurable

end Cusp

theorem volume_rows_ne_zero {V : Set (GA F)} (m : V ∈ 𝓝 1) : volume ((·.1 1) '' (V ∩ {g | g.det = 1})) ≠ 0 := fun z => by
  have : NeZero (slHaar F) := ⟨fun e => NeZero.ne _ (preserving_row.map_eq.symm.trans (by rw [e, Measure.map_zero]))⟩
  refine ae_det_slHaar.frequently (measure_eq_zero_iff_ae_notMem.1 (measure_null_of_locally_null {x : GA F | x.det = 1} fun x (o : _ = _) =>
    ⟨_, ?_, (Measure.quasiMeasurePreserving_fst.comp (preserving_row.comp (preserving_right (h := x⁻¹) (by simp [o]))).quasiMeasurePreserving).preimage_null z⟩))
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ((continuous_mul_const x⁻¹).tendsto' x 1 (mul_inv_cancel x) m)] with g (a : _ = _) b
  exact ⟨_, ⟨b, by simp [a, o]⟩, rfl⟩

theorem lintegral_cusp_le (n : 𝔫 ≠ ⊥) (T R : ℝ) : ∃ C : NNReal, ∀ P : GA F → ℝ≥0∞, Measurable P → IsModular P →
    (∀ g k : GA F, g.det = 1 → k.det = 1 → k ∈ congruence 𝔫 → P (g * k) = P g) →
      ∫⁻ c in {c : Class F | T ≤ pos c}, .ofReal (Real.exp (-2 * pos c)) *
        ∫⁻ u in Metric.closedBall (0 : mixedSpace F) R, lintegralConstantTerm P (diagonalGL c.out⁻¹ c.out * archGL (lowerGL u)) ≤ C * ∫⁻ g, P g ∂slLaw F := by
  obtain ⟨V, mV, thin⟩ := Cusp.thin F (-2 * (T - 1))
  obtain ⟨Ω, mΩ, sub, cΩ⟩ := local_compact_nhds (Filter.inter_mem mV (Cusp.near_one n))
  replace cΩ := cΩ.inter_right isClosed_det_eq_one
  obtain ⟨C, cone⟩ := Cusp.cone cΩ fun k a l b => thin k (sub a.1).1 l (sub b.1).1
  have ne := volume_rows_ne_zero mΩ
  have cB := cΩ.image (continuous_row_adelicGL 1)
  set B := (fun g : GA F => g.1 1) '' (Ω ∩ {g | g.det = 1})
  let D := Metric.closedBall (0 : mixedSpace F) (R + 1)
  have fin : volume D ≠ ∞ := measure_closedBall_lt_top.ne
  refine ⟨((volume B)⁻¹ * (.ofReal (Real.exp 2) * (C * volume D))).toNNReal, fun P m i right => ?_⟩
  have det (u : mixedSpace F) := det_archGL_eq_one (det_lowerGL u)
  have j (h) : IsModular fun g => P (g * h) := fun γ d g => by simp only [mul_assoc, i γ d]
  have shift (h g) : lintegralConstantTerm (fun g => P (g * h)) g = lintegralConstantTerm P (g * h) := by simp only [lintegralConstantTerm, mul_assoc]
  let J (y : Fin 2 → Adele F) (c : Class F) (u) := .ofReal (Real.exp (-2 * pos c)) * lintegralConstantTerm P (ofRow ((classRep c).1 • y) * archGL (lowerGL u))
  rw [ENNReal.coe_toNNReal (by finiteness), mul_assoc, ← ENNReal.mul_le_iff_le_inv ne cB.measure_ne_top, mul_comm, ← setLIntegral_const]
  trans ∫⁻ y in B, .ofReal (Real.exp 2) * ∫⁻ c in {c | T - 1 ≤ pos c}, ∫⁻ u in D, J y c u
  · refine setLIntegral_mono' cB.measurableSet (Set.forall_mem_image.2 fun g mg => ?_)
    obtain ⟨d, v, k, mk, o, p, l, e⟩ := (sub mg.1).2 mg.2
    rw [abs_lt] at p
    rw [← (measurePreserving_mul_left volume (d : Class F)).setLIntegral_comp_preimage_emb (measurableEmbedding_mulLeft _),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono' (Measure.restrict_mono (fun c (h : T ≤ _) => show _ ≤ pos c by rw [pos_mul] at h; linarith) le_rfl) fun c => ?_
    simp only [J]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, pos_mul,
      ← (measurePreserving_add_left volume v).setLIntegral_comp_preimage_emb (measurableEmbedding_addLeft _)]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith))) (lintegral_mono' (Measure.restrict_mono (fun u h => ?_) le_rfl) fun u => ?_)
    · exact mem_closedBall_zero_iff.2 (by linarith [mem_closedBall_zero_iff.1 h, norm_le_add_norm_add' v u])
    rw [e, smul_smul, ← Units.val_mul, ← row_diagonal_mul (classRep c * d)⁻¹, ← shift _ (ofRow _), (j _).lintegralConstantTerm_ofRow (by simp [det, o, -mul_inv_rev]), shift,
      mul_assoc, i.lintegralConstantTerm_class (s := classRep c * d) (by rw [QuotientGroup.out_eq', QuotientGroup.mk_mul, mk_classRep, mul_comm]),
      mul_assoc _ k, ← archGL_comm (mem_congruence.1 mk).1, lowerGL_add, map_mul]
    refine (lintegral_congr fun x => ?_).ge
    simp only [← mul_assoc]
    exact right _ _ (by simp only [map_mul, det_upper, det, det_diagonalGL, inv_mul_cancel, mul_one]) o mk
  have : Measurable fun u : mixedSpace F => archGL (lowerGL u) := Continuous.measurable (by fun_prop)
  have a : Measurable fun z : (Fin 2 → Adele F) × Class F × mixedSpace F => J z.1 z.2.1 z.2.2 :=
    .mul (by have := (continuous_pos (K := F)).measurable; fun_prop) ((measurable_lintegralConstantTerm m).comp ((measurable_ofRow.comp
      ((Units.continuous_val.measurable.comp (measurable_classRep.comp measurable_snd.fst)).smul measurable_fst)).mul (this.comp measurable_snd.snd)))
  have b (u) : ∫⁻ c in {c | T - 1 ≤ pos c}, ∫⁻ y in B, J y c u ≤ C * ∫⁻ g, P g ∂slLaw F := by
    simpa only [shift, i.lintegral_mul m (det u)] using cone _ (by fun_prop) (j (archGL (lowerGL u)))
  clear_value J
  grw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_assoc, mul_right_comm (C : ℝ≥0∞), ← setLIntegral_const, ← lintegral_mono b,
    lintegral_congr fun y => lintegral_lintegral_swap (f := J y) (Measurable.aemeasurable (by fun_prop)),
    lintegral_lintegral_swap (Measurable.aemeasurable (by fun_prop)),
    lintegral_congr fun u => lintegral_lintegral_swap (f := (J · · u)) (Measurable.aemeasurable (by fun_prop))]

end Automorphic

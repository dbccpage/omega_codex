import Gln.Reciprocity.FontaineMazur.Ground.Bundle
import Gln.ForMathlib.ValuedLattice.RealFiltration.Map
import Gln.Reciprocity.FontaineMazur.Ground.Pairing.AbstractPairings
import Gln.Reciprocity.FontaineMazur.Ground.Lattice.Degree

noncomputable section

open Set Filter Topology MeasureTheory MetricLattice RealFiltration
open scoped NNReal ENNReal CatZeroCone RealInnerProductSpace

namespace FontaineMazurTheory

variable {Λ : DepthSpace} {E : Bundle Λ} {S : E.Sub} {x y : RealFiltration E.Sub} {h k : ℝ}

open Classical in
def Bundle.Sub.height (S : E.Sub) : ℝ≥0∞ := if S.FinDeg then .ofReal (-S.deg) else ⊤

def height (x : RealFiltration E.Sub) : ℝ≥0∞ := ∫⁻ a, (x.step a).height

structure HtLE (x : RealFiltration E.Sub) (h : ℝ) : Prop where
  nonneg : 0 ≤ h
  le : height x ≤ .ofReal h

theorem Bundle.Sub.FinDeg.height_eq (fin : S.FinDeg) : S.height = .ofReal (-S.deg) := if_pos fin

theorem Bundle.Sub.height_ne_top : S.height ≠ ⊤ ↔ S.FinDeg := by simp [Bundle.Sub.height]

@[simp] theorem Bundle.Sub.height_bot : (⊥ : E.Sub).height = 0 := by simp [Bundle.Sub.height]

@[simp] theorem Bundle.Sub.height_top [E.IsNeutral] : (⊤ : E.Sub).height = 0 := by simp [Bundle.Sub.height]

theorem Pairing.tendsto_step {L ι : Type*} [CompleteMetricLattice L] {l : Filter ι} {u : ι → RealFiltration L}
    {x : RealFiltration L} (hu : Tendsto u l (𝓝 x)) {a : ℝ} (cont : ContinuousAt x.step a) :
    Tendsto (fun i => (u i).step a) l (𝓝 (x.step a)) := by
  refine Metric.tendsto_nhds.2 fun ε pos => ?_
  obtain ⟨r, hr, near⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
    (Metric.tendsto_nhds.1 cont (ε / 4) (by positivity))
  filter_upwards [((tendsto_iff_dist_tendsto_zero.1 hu).pow 2).eventually_lt_const
    (u := ε / 4 * r ^ 2) (by rw [zero_pow two_ne_zero]; positivity)] with i hi
  have h₁ := lt_of_mul_lt_mul_right ((relVal_mul_sq_le (u i) x (a - r) hr.le).trans_lt hi) (sq_nonneg r)
  have h₂ := lt_of_mul_lt_mul_right ((relVal_mul_sq_le x (u i) a hr.le).trans_lt (dist_comm x (u i) ▸ hi)) (sq_nonneg r)
  have h₃ := @near (a - r) (by simp [abs_of_pos hr])
  have h₄ := @near (a + r) (by simp [abs_of_pos hr])
  rw [sub_add_cancel] at h₁
  rw [dist_eq_relVal_add_relVal] at h₃ h₄ ⊢
  linarith [relVal_triangle ((u i).step a) (x.step (a - r)) (x.step a),
    relVal_triangle (x.step a) (x.step (a + r)) ((u i).step a), relVal_nonneg (x.step a) (x.step (a - r)),
    relVal_nonneg (x.step (a + r)) (x.step a)]

theorem Pairing.exists_translate_mean_eq {L : Type*} [CompleteMetricLattice L] (y x : RealFiltration L) :
    ∃ c, (y.translate c).mean = x.mean ∧ dist (y.translate c) x ≤ dist y x := by
  obtain zero | pos := (CompleteMetricLattice.mass_nonneg (L := L)).eq_or_lt
  · have bot (S : L) : S = ⊥ :=
      CompleteMetricLattice.eq_bot_of_val_nonpos (zero ▸ CompleteMetricLattice.val_le_mass S)
    obtain rfl : y = x := RealFiltration.ext fun a => (bot _).trans (bot _).symm
    exact ⟨0, by simp [RealFiltration.translate_zero]⟩
  · obtain ⟨c, hc⟩ : ∃ c, x.mean = y.mean + c * CompleteMetricLattice.mass L :=
      ⟨(x.mean - y.mean) / CompleteMetricLattice.mass L, by field_simp; ring⟩
    refine ⟨c, by rw [mean_translate, hc], le_of_sq_le_sq ?_ dist_nonneg⟩
    have := dist_translate_sq y x c 0
    rw [RealFiltration.translate_zero, hc] at this
    linarith [mul_nonneg (sq_nonneg c) pos.le]

theorem Bundle.Sub.height_le_iff (nonneg : 0 ≤ h) : S.height ≤ .ofReal h ↔ S.DegGE (-h) := by
  unfold Bundle.Sub.height
  split_ifs with fin
  · rw [ENNReal.ofReal_le_ofReal_iff nonneg, neg_le]; exact ⟨fun le => ⟨fin, le⟩, (·.le)⟩
  · exact iff_of_false (by simp) (fin ·.finDeg)

theorem Bundle.Sub.lowerSemicontinuous_height : LowerSemicontinuous fun S : E.Sub => S.height := by
  refine lowerSemicontinuous_iff_isClosed_preimage.2 fun c => ?_
  obtain rfl | fin := eq_or_ne c ⊤
  · simp
  · have := E.isClosed_degGE (-c.toReal)
    simp only [← Bundle.Sub.height_le_iff ENNReal.toReal_nonneg, ENNReal.ofReal_toReal fin] at this
    exact this

theorem measurable_height_step (x : RealFiltration E.Sub) : Measurable fun a => (x.step a).height := by
  borelize (E.Sub)
  exact Bundle.Sub.lowerSemicontinuous_height.measurable.comp x.antitone_step.stronglyMeasurable_of_val.measurable

theorem lowerSemicontinuous_height : LowerSemicontinuous (height (E := E)) := by
  refine lowerSemicontinuous_iff_isClosed_preimage.2 fun c => IsSeqClosed.isClosed fun u x le lim => ?_
  have fatou : ∫⁻ a, liminf (fun n => ((u n).step a).height) atTop ≤ c :=
    (lintegral_liminf_le fun n => measurable_height_step (u n)).trans (liminf_le_of_frequently_le' (.of_forall le))
  refine le_trans (lintegral_mono_ae ?_) fatou
  filter_upwards [x.antitone_step.countable_not_continuousAt_of_val.ae_notMem volume] with a ha
  exact (Bundle.Sub.lowerSemicontinuous_height.le_liminf _).trans
    (Pairing.tendsto_step lim (not_not.1 ha)).liminf_le_liminf_comp

@[simp] theorem height_translate (x : RealFiltration E.Sub) (c : ℝ) :
    height (x.translate c) = height x := lintegral_sub_right_eq_self (fun a => (x.step a).height) c

theorem htLE_iff : HtLE x h ↔ height x ≠ ⊤ ∧ (height x).toReal ≤ h :=
  ⟨fun hx => ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top hx.le, ENNReal.toReal_le_of_le_ofReal hx.nonneg hx.le⟩,
    fun ⟨fin, le⟩ => ⟨ENNReal.toReal_nonneg.trans le, ENNReal.ofReal_toReal fin ▸ ENNReal.ofReal_le_ofReal le⟩⟩

theorem htLE_toReal (fin : height x ≠ ⊤) : HtLE x (height x).toReal := htLE_iff.2 ⟨fin, le_rfl⟩

theorem htLE_zero_iff : HtLE x 0 ↔ height x = 0 := ⟨fun hx => by simpa using hx.le, fun e => ⟨le_rfl, by simp [e]⟩⟩

theorem HtLE.ne_top (hx : HtLE x h) : height x ≠ ⊤ := (htLE_iff.1 hx).1

theorem HtLE.mono (hx : HtLE x h) (le : h ≤ k) : HtLE x k := ⟨hx.nonneg.trans le, hx.le.trans (ENNReal.ofReal_le_ofReal le)⟩

theorem HtLE.translate (hx : HtLE x h) (c : ℝ) : HtLE (x.translate c) h := ⟨hx.nonneg, by simpa using hx.le⟩

theorem HtLE.of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {u : ι → RealFiltration E.Sub}
    {f : ι → ℝ} (hu : Tendsto u l (𝓝 x)) (hf : Tendsto f l (𝓝 h))
    (le : ∀ᶠ i in l, HtLE (u i) (f i)) : HtLE x h :=
  ⟨ge_of_tendsto hf (le.mono fun _ h => h.nonneg), lowerSemicontinuous_height.isClosed_epigraph.mem_of_tendsto
    (hu.prodMk_nhds (ENNReal.tendsto_ofReal hf)) (le.mono fun _ h => h.le)⟩

theorem HtLE.of_approx (near : ∀ ε > 0, ∃ y, dist y x ≤ ε ∧ HtLE y (h + ε)) : HtLE x h := by
  choose y near ht using fun n : ℕ => near (1 / (n + 1)) (by positivity)
  have lim := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  exact .of_tendsto (tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) near lim))
    (by simpa only [add_zero] using lim.const_add h) (.of_forall ht)

theorem HtLE.of_steps {f : ℝ → ℝ} (hf : Integrable f) (nonneg : ∀ a, 0 ≤ f a)
    (le : ∀ᵐ a, (x.step a).DegGE (-f a)) : HtLE x (∫ a, f a) := by
  refine ⟨integral_nonneg nonneg, ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hf (.of_forall nonneg)]
  exact lintegral_mono_ae (le.mono fun a => (Bundle.Sub.height_le_iff (nonneg a)).2)

theorem HtLE.ae_finDeg (hx : HtLE x h) : ∀ᵐ a, (x.step a).FinDeg :=
  (ae_lt_top (measurable_height_step x) hx.ne_top).mono fun _ lt => Bundle.Sub.height_ne_top.1 lt.ne

private theorem HtLE.exists_step_aux (hx : HtLE x h) {a b : ℝ} (lt : a < b) :
    ∃ c ∈ Ioo a b, (x.step c).DegGE (-(h / (b - a))) ∧
      (x.step c).height * volume (Ioc a b) ≤ ∫⁻ t in Ioc a b, (x.step t).height := by
  obtain ⟨c, mem, le⟩ := exists_le_setLAverage (μ := volume) (s := Ioo a b) (by simpa) (by simp)
    (measurable_height_step x).aemeasurable
  rw [restrict_Ioo_eq_restrict_Ioc, setLAverage_eq] at le
  refine ⟨c, mem, (Bundle.Sub.height_le_iff (div_nonneg hx.nonneg (sub_pos.2 lt).le)).1 (le.trans ?_),
    ENNReal.mul_le_of_le_div le⟩
  rw [ENNReal.ofReal_div_of_pos (sub_pos.2 lt), Real.volume_Ioc]
  exact ENNReal.div_le_div_right ((setLIntegral_le_lintegral _ _).trans hx.le) _

theorem HtLE.exists_step (hx : HtLE x h) {a b : ℝ} (lt : a < b) :
    ∃ c ∈ Ioo a b, (x.step c).DegGE (-(h / (b - a))) := (hx.exists_step_aux lt).imp fun _ h => ⟨h.1, h.2.1⟩

theorem htLE_zero_iff_step : HtLE x 0 ↔ ∀ a, (x.step a).DegGE 0 := by
  have zero (S : E.Sub) : S.height = 0 ↔ S.DegGE 0 := by simpa using Bundle.Sub.height_le_iff (S := S) le_rfl
  rw [htLE_zero_iff, height, lintegral_eq_zero_iff (measurable_height_step x)]
  exact ⟨fun h a => x.step_mem_of_ae (E.isClosed_degGE 0) (h.mono fun _ h _ => (zero _).1 h),
    fun h => .of_forall fun a => (zero _).2 (h a)⟩

variable [E.IsNeutral]

@[simp] theorem height_zero : height (0 : RealFiltration E.Sub) = 0 := by
  simp [height, step_zero, apply_ite Bundle.Sub.height]

@[simp] theorem height_const (c : ℝ) : height (const c : RealFiltration E.Sub) = 0 := (height_translate 0 c).trans height_zero

@[simp] theorem height_smul (t : ℝ≥0) (x : RealFiltration E.Sub) : height (t • x) = t * height x := by
  obtain rfl | ne := eq_or_ne t 0
  · simp [RealFiltration.zero_smul]
  simp only [height, step_smul ne, div_eq_mul_inv]
  rw [← lintegral_map (measurable_height_step x) (measurable_mul_const _), Real.map_volume_mul_right (by simpa)]
  rw [lintegral_smul_measure, inv_inv, NNReal.abs_eq, ENNReal.ofReal_coe_nnreal, smul_eq_mul]

@[simp] theorem height_indicator (S : E.Sub) : height (indicator S) = S.height := by
  have (a : ℝ) : ((indicator S).step a).height = (Ioc 0 1).indicator (fun _ => S.height) a := by
    rw [step_indicator, Set.indicator_apply]; split_ifs <;> first | rfl | (simp; done) | grind
  simp [height, this]

theorem height_truncate_le (x : RealFiltration E.Sub) (R : ℝ≥0) : height (x.truncate R) ≤ height x :=
  lintegral_mono fun a => by rw [step_truncate]; split_ifs <;> simp

theorem htLE_iff_integral : HtLE x h ↔ (∀ᵐ a, (x.step a).FinDeg) ∧
    Integrable (fun a => (x.step a).deg) ∧ -h ≤ ∫ a, (x.step a).deg := by
  by_cases fin : ∀ᵐ a, (x.step a).FinDeg
  swap; · exact iff_of_false (fin ·.ae_finDeg) (fin ·.1)
  have eq : (fun a => (x.step a).deg) =ᵐ[volume] -fun a => (x.step a).height.toReal :=
    fin.mono fun a ha => by simp [ha.height_eq, Bundle.IsNeutral.deg_nonpos ha]
  have ne := fin.mono fun _ => Bundle.Sub.height_ne_top.2
  have m := (measurable_height_step x).aemeasurable (μ := volume)
  rw [htLE_iff, and_iff_right fin, integrable_congr eq, integral_congr_ae eq, integrable_neg_iff, integral_neg',
    integrable_toReal_iff m ne, integral_toReal m (ne.mono fun _ => Ne.lt_top), neg_le_neg_iff, height]

omit [E.IsNeutral] in
private theorem deg_add_deg_le {T : E.Sub} (hS : S.FinDeg) (hT : T.FinDeg) :
    S.deg + T.deg ≤ (S ⊔ T).deg + (S ⊓ T).deg := by
  have cut (S : E.Sub) : S.cut E.o E.o = E.o := (S.cut_eq le_rfl le_rfl le_rfl).trans (by simp)
  simpa [contact, lengthMod, Bundle.Sub.red, cut, relVal] using liouville hS hT le_rfl

theorem Bundle.Sub.height_sup_add_height_inf_le (S T : E.Sub) :
    (S ⊔ T).height + (S ⊓ T).height ≤ S.height + T.height := by
  by_cases hS : S.FinDeg
  swap; · simp [not_not.1 (mt Bundle.Sub.height_ne_top.1 hS)]
  by_cases hT : T.FinDeg
  swap; · simp [not_not.1 (mt Bundle.Sub.height_ne_top.1 hT)]
  rw [hS.height_eq, hT.height_eq, (hS.sup hT).height_eq, (hS.inf hT).height_eq,
    ← ENNReal.ofReal_add (neg_nonneg.2 (Bundle.IsNeutral.deg_nonpos (hS.sup hT)))
      (neg_nonneg.2 (Bundle.IsNeutral.deg_nonpos (hS.inf hT)))]
  exact (ENNReal.ofReal_le_ofReal (by linarith [deg_add_deg_le hS hT])).trans ENNReal.ofReal_add_le

theorem height_sup_add_height_inf_le (x y : RealFiltration E.Sub) :
    height (x ⊔ y) + height (x ⊓ y) ≤ height x + height y := by
  simp only [height, ← lintegral_add_left (measurable_height_step _)]
  exact lintegral_mono fun _ => Bundle.Sub.height_sup_add_height_inf_le ..

theorem htLE_zero : HtLE (0 : RealFiltration E.Sub) 0 := htLE_zero_iff.2 height_zero

theorem htLE_const (c : ℝ) : HtLE (const c : RealFiltration E.Sub) 0 := htLE_zero_iff.2 (height_const c)

theorem htLE_indicator : HtLE (indicator S) h ↔ S.DegGE (-h) := by
  refine ⟨fun hx => (Bundle.Sub.height_le_iff hx.nonneg).1 (by simpa using hx.le), fun hS => ?_⟩
  have nonneg : 0 ≤ h := by linarith [hS.le, Bundle.IsNeutral.deg_nonpos hS.finDeg]
  exact ⟨nonneg, by simpa using (Bundle.Sub.height_le_iff nonneg).2 hS⟩

theorem HtLE.smul (hx : HtLE x h) (t : ℝ≥0) : HtLE (t • x) (t * h) :=
  ⟨mul_nonneg t.coe_nonneg hx.nonneg, by
    rw [height_smul, ENNReal.ofReal_mul t.coe_nonneg, ENNReal.ofReal_coe_nnreal]; gcongr; exact hx.le⟩

theorem HtLE.truncate (hx : HtLE x h) (R : ℝ≥0) : HtLE (x.truncate R) h := ⟨hx.nonneg, (height_truncate_le x R).trans hx.le⟩

omit [E.IsNeutral] in
theorem HtLE.of_height_le_add {z : RealFiltration E.Sub} (hx : HtLE x h) (hy : HtLE y k)
    (le : height z ≤ height x + height y) : HtLE z (h + k) :=
  ⟨add_nonneg hx.nonneg hy.nonneg, le.trans (ENNReal.ofReal_add hx.nonneg hy.nonneg ▸ add_le_add hx.le hy.le)⟩

theorem HtLE.sup (hx : HtLE x h) (hy : HtLE y k) : HtLE (x ⊔ y) (h + k) :=
  hx.of_height_le_add hy (le_self_add.trans (height_sup_add_height_inf_le x y))

theorem HtLE.inf (hx : HtLE x h) (hy : HtLE y k) : HtLE (x ⊓ y) (h + k) :=
  hx.of_height_le_add hy (le_add_self.trans (height_sup_add_height_inf_le x y))

section Supermodular

variable {χ : E.Sub → ℝ} {C : ℝ≥0} (hχ : LipschitzWith C χ)
  (super : ∀ S T : E.Sub, S.FinDeg → T.FinDeg →
    S.deg + χ S + (T.deg + χ T) ≤ (S ⊔ T).deg + χ (S ⊔ T) + ((S ⊓ T).deg + χ (S ⊓ T)))
include hχ super

theorem HtLE.exists_inf_sup (hx : HtLE x h) (hy : HtLE y k) : ∃ h' k', HtLE (x ⊓ y) h' ∧ HtLE (x ⊔ y) k' ∧
    x.lovasz χ - h + (y.lovasz χ - k) ≤ (x ⊓ y).lovasz χ - h' + ((x ⊔ y).lovasz χ - k') := by
  obtain ⟨fx, ix, lx⟩ := htLE_iff_integral.1 hx
  obtain ⟨fy, iy, ly⟩ := htLE_iff_integral.1 hy
  obtain ⟨fi, ii, -⟩ := htLE_iff_integral.1 (hx.inf hy)
  obtain ⟨fs, is, -⟩ := htLE_iff_integral.1 (hx.sup hy)
  refine ⟨_, _, htLE_iff_integral.2 ⟨fi, ii, (neg_neg _).le⟩, htLE_iff_integral.2 ⟨fs, is, (neg_neg _).le⟩, ?_⟩
  have i₁ := Pairing.integrable_sub_step x (x ⊓ y) hχ
  have i₂ := Pairing.integrable_sub_step (x ⊔ y) y hχ
  have := integral_mono_ae ((ix.add iy).add i₁) ((ii.add is).add i₂) (by
    filter_upwards [fx, fy] with a ha hb
    simp only [Pi.add_apply, step_inf, step_sup]
    linarith [super _ _ ha hb])
  rw [integral_add' (ix.add iy) i₁, integral_add' (ii.add is) i₂, integral_add' ix iy, integral_add' ii is,
    ← Pairing.lovasz_sub_lovasz _ _ hχ, ← Pairing.lovasz_sub_lovasz _ _ hχ] at this
  linarith

theorem HtLE.coneAdd_lovasz (hx : HtLE x h) (hy : HtLE y k) :
    HtLE (x ∔ y) (h + k + ((x ∔ y).lovasz χ - x.lovasz χ - y.lovasz χ)) := by
  refine .of_approx fun ε pos => ?_
  obtain ⟨r, hr, cont⟩ := Metric.continuous_iff.1 (Pairing.continuous_lovasz hχ) (x ∔ y) ε pos
  obtain ⟨u, v, ⟨sum, h', k', hu, hv, le⟩, near⟩ := exists_dist_lt_of_sort_shift (x := x) (y := y)
    (P := fun u v => u ∔ v = x ∔ y ∧ ∃ h' k', HtLE u h' ∧ HtLE v k' ∧
      x.lovasz χ - h + (y.lovasz χ - k) ≤ u.lovasz χ - h' + (v.lovasz χ - k'))
    ⟨rfl, h, k, hx, hy, le_rfl⟩ (by
      rintro s u v ⟨sum, h', k', hu, hv, le⟩
      obtain ⟨h'', k'', hi, hs, le'⟩ := hu.exists_inf_sup hχ super hv
      refine ⟨(sort_shift_coneAdd s).trans sum, _, _, hi.translate _, hs.translate _, ?_⟩
      simp only [lovasz_translate (integrable_layerCakeIntegrand _ hχ)]
      linarith) (lt_min pos hr)
  wlog best : u.lovasz χ - h' ≤ v.lovasz χ - k' generalizing u v h' k'
  · exact this v u (by rwa [dist_comm]) (by rwa [EuclideanCone.coneAdd_comm]) k' h' hv hu (by linarith) (by linarith)
  have close : dist ((1 + 1 : ℝ≥0) • v) (x ∔ y) < min ε r := by
    rw [← sum, ← EuclideanCone.smul_coneAdd_smul, one_smul, dist_comm]
    exact (EuclideanCone.dist_coneAdd_right_le ..).trans_lt near
  refine ⟨_, (lt_min_iff.1 close).1.le, (hv.smul _).mono ?_⟩
  have := lt_of_abs_lt (cont _ (lt_min_iff.1 close).2)
  rw [lovasz_smul] at this
  push_cast at this ⊢
  linarith

end Supermodular

theorem HtLE.coneAdd (hx : HtLE x h) (hy : HtLE y k) : HtLE (x ∔ y) (h + k) := by
  simpa [lovasz, layerCakeIntegrand] using hx.coneAdd_lovasz (LipschitzWith.const (0 : ℝ))
    (fun _ _ hS hT => by simpa using deg_add_deg_le hS hT) hy

theorem height_coneAdd_le (x y : RealFiltration E.Sub) : height (x ∔ y) ≤ height x + height y := by
  by_cases top : height x + height y = ⊤
  · simp [top]
  obtain ⟨hx, hy⟩ := ENNReal.add_ne_top.1 top
  have := ((htLE_toReal hx).coneAdd (htLE_toReal hy)).le
  rwa [← ENNReal.toReal_add hx hy, ENNReal.ofReal_toReal top] at this

theorem HtLE.coneAdd_vol (hx : HtLE x h) (hy : HtLE y k) (Y : E.Lat) :
    HtLE (x ∔ y) (h + k + ((x ∔ y).lovasz Y.vol - x.lovasz Y.vol - y.lovasz Y.vol)) :=
  Y.exists_lipschitzWith_vol.elim fun _ lip => hx.coneAdd_lovasz lip (fun _ _ => Y.deg_supermodular) hy

theorem HtLE.of_bounded {a b : ℝ} (le : a ≤ b) (ge : const a ≤ x) (le' : x ≤ const b)
    (steps : ∀ c, (x.step c).DegGE (-h)) : HtLE x ((b - a) * h) := by
  have nonneg : 0 ≤ h := (htLE_indicator.2 (steps 0)).nonneg
  refine (HtLE.of_steps (Real.integrable_indicator_Ioc_const a b h) (Set.indicator_nonneg fun _ _ => nonneg)
    (.of_forall fun c => ?_)).mono (by simp [le])
  by_cases mem : c ∈ Ioc a b
  · simpa only [Set.indicator_of_mem mem] using steps c
  rw [Set.indicator_of_notMem mem]
  obtain low | high : c ≤ a ∨ b < c := by grind
  · rw [const_le_iff.1 ge c low]; exact ⟨.top, by simp⟩
  · rw [le_const_iff.1 le' c high]; exact ⟨.bot, by simp⟩

theorem htLE_of_isFinite (fin : x.IsFinite) (steps : ∀ a, (x.step a).FinDeg) :
    HtLE x (-x.lovasz Bundle.Sub.deg) := by
  have eq : layerCakeIntegrand Bundle.Sub.deg x.step = fun a => (x.step a).deg := by
    ext a; simp [layerCakeIntegrand, apply_ite Bundle.Sub.deg]
  exact htLE_iff_integral.2 ⟨.of_forall steps, eq ▸ fin.integrable_layerCakeIntegrand _, by simp [lovasz, eq]⟩

theorem HtLE.exists_round (hx : HtLE x h) {η : ℝ} (pos : 0 < η) {n : ℕ} (bounded : x.IsBounded (n * η)) :
    ∃ y : RealFiltration E.Sub, IsInterleaved x y η ∧ y.IsBounded (n * η) ∧ y.IsFinite ∧
      (∀ a, y.step (⌈a / η⌉ * η) = y.step a) ∧ y.StepsIn (range x.step) ∧
      (∀ a, (y.step a).DegGE (-(h / η))) ∧ HtLE y h := by
  choose c mem deg le using fun k : ℤ => hx.exists_step_aux (sub_lt_self (k * η) pos)
  have fibre (k : ℤ) (a : ℝ) : a ∈ Ioc (k * η - η) (k * η) ↔ ⌈a / η⌉ = k := by
    rw [Int.ceil_eq_iff, lt_div_iff₀ pos, div_le_iff₀ pos, sub_one_mul, mem_Ioc]
  have anti : Antitone fun k => x.step (c k) := antitone_int_of_succ_le fun k => x.antitone_step (by
    have := (mem (k + 1)).1; push_cast at this; linarith [(mem k).2])
  obtain ⟨y, fin, bdd, step⟩ : ∃ y : RealFiltration E.Sub, y.IsFinite ∧ y.IsBounded (η * n) ∧
      ∀ a, y.step a = x.step (c ⌈a / η⌉) := by
    have jumps := hasIntegerJumps_ofInt (R := n) anti (bounded.top _ (by simpa using (mem (-n)).2.le))
      (bounded.bot _ (by simpa [add_mul] using (mem (n + 1)).1))
    lift η to ℝ≥0 using pos.le
    exact ⟨_, jumps.isFinite.smul η, jumps.isBounded.smul η, step_smul (NNReal.coe_pos.1 pos).ne' _⟩
  refine ⟨y, ⟨fun a => ?_, fun a => ?_⟩, by rwa [mul_comm], fin, fun a => by simp [step, pos.ne'],
    fun a => ⟨_, (step a).symm⟩, fun a => by simpa [step] using deg _, hx.nonneg, le_trans ?_ hx.le⟩
  · rw [step_translate, step]
    exact x.antitone_step (by linarith [((fibre _ (a - -η)).2 rfl).2, (mem ⌈(a - -η) / η⌉).1])
  · rw [step_translate, step]
    exact x.antitone_step (by linarith [((fibre _ (a - η)).2 rfl).1, (mem ⌈(a - η) / η⌉).2])
  have cut (f : ℝ → ℝ≥0∞) : ∫⁻ a, f a = ∑' k : ℤ, ∫⁻ a in Ioc (k * η - η) (k * η), f a := by
    rw [← lintegral_iUnion (fun _ => measurableSet_Ioc)
      (fun i j ne => disjoint_left.2 fun a hi hj => ne (((fibre i a).1 hi).symm.trans ((fibre j a).1 hj))),
      show ⋃ k : ℤ, Ioc (k * η - η) (k * η) = univ from iUnion_eq_univ_iff.2 fun a => ⟨⌈a / η⌉, (fibre _ a).2 rfl⟩,
      Measure.restrict_univ]
  rw [height, height, cut, cut]
  refine ENNReal.tsum_le_tsum fun k => le_trans ?_ (le k)
  rw [← setLIntegral_const]
  exact setLIntegral_mono' measurableSet_Ioc fun a ha => by rw [step, (fibre k a).1 ha]

theorem HtLE.exists_isFinite (hx : HtLE x h) {ε : ℝ} (pos : 0 < ε) :
    ∃ y : RealFiltration E.Sub, dist y x ≤ ε ∧ y.IsFinite ∧ (∃ R, y.IsBounded R) ∧
      (∀ a, (y.step a).FinDeg) ∧ y.mean = x.mean ∧ HtLE y h := by
  obtain ⟨R, near⟩ := (Metric.tendsto_nhds.1 x.tendsto_truncate _ (half_pos pos)).exists
  obtain ⟨η, hη, small⟩ := exists_pos_mul_lt (half_pos pos) √(CompleteMetricLattice.mass E.Sub)
  obtain ⟨n, hn⟩ := exists_nat_ge (R / η)
  obtain ⟨y, close, bdd, fin, -, -, deg, hy⟩ :=
    (hx.truncate R).exists_round hη ((x.isBounded_truncate R).mono ((div_le_iff₀ hη).1 hn))
  obtain ⟨c, mean, le⟩ := Pairing.exists_translate_mean_eq y x
  exact ⟨_, by linarith [close.dist_le hη.le, dist_triangle_left y x (x.truncate R)], fin.translate c,
    ⟨_, Pairing.isBounded_translate bdd c⟩, fun _ => (deg _).finDeg, mean, hy.translate c⟩

theorem exists_htLE_near (x : RealFiltration E.Sub) {ε : ℝ} (pos : 0 < ε) :
    ∃ y h, dist y x ≤ ε ∧ y.IsFinite ∧ (∃ R, y.IsBounded R) ∧
      (∀ a, (y.step a).FinDeg) ∧ y.mean = x.mean ∧ HtLE y h := by
  obtain ⟨y, ⟨fin, steps, R, bdd⟩, near⟩ := (dense_isFinite_and_stepsIn
    (K := ⟨{S : E.Sub | S.FinDeg}, fun _ h _ h' => h.sup h', fun _ h _ h' => h.inf h'⟩) E.dense_finDeg
    Bundle.Sub.FinDeg.top Bundle.Sub.FinDeg.bot).exists_dist_lt x pos
  obtain ⟨c, mean, le⟩ := Pairing.exists_translate_mean_eq y x
  exact ⟨_, _, le.trans (dist_comm x y ▸ near.le), fin.translate c, ⟨_, Pairing.isBounded_translate bdd c⟩,
    fun _ => steps _, mean, (htLE_of_isFinite fin steps).translate c⟩

end FontaineMazurTheory

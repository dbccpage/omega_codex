import Gln.Reciprocity.FontaineMazur.Ground.Limit.StepConvergence
import Gln.Reciprocity.FontaineMazur.Ground.Product.Defs

noncomputable section

open Set Filter Topology MeasureTheory MetricLattice CompleteMetricLattice RealFiltration
open scoped NNReal RealInnerProductSpace CatZeroCone

namespace FontaineMazurTheory.Scales

private theorem dist_truncate_le_two_mul {L : Type*} [CompleteMetricLattice L] (x : RealFiltration L)
    {y : RealFiltration L} {R : ℝ≥0} (bd : y.IsBounded R) : dist x (x.truncate R) ≤ 2 * dist x y := by
  have eq : y ⊓ const R ⊔ const (-R) = y := by
    rw [inf_eq_left.2 (show y ≤ const R from bd.2)]; exact sup_eq_left.2 bd.1
  have h₁ := IsSortingLattice.dist_sup_le (x ⊓ const R) (y ⊓ const R) (const (-R)) (const (-R))
  have h₂ := IsSortingLattice.dist_inf_le x y (const R) (const R)
  rw [dist_self] at h₁ h₂
  rw [eq, ← truncate] at h₁
  linarith [dist_triangle_right x (x.truncate R) y]

variable {ι : Type} {c : Scales ι} {Λ : ι → DepthSpace} {Λ' : DepthSpace} {D : c.DepthLimit Λ Λ'}
  {E F P : ∀ i, Bundle (Λ i)} {E' F' P' : Bundle Λ'} {A : c.BundleLimit D E E'}
  {x y : ∀ i, RealFiltration (E i).Sub} {x' y' : RealFiltration E'.Sub} {a b R ε : ℝ}

variable (c) in
def UniformSq (x : ∀ i, RealFiltration (E i).Sub) : Prop :=
  ∀ ε > (0 : ℝ), ∃ R : ℝ≥0, ∀ᶠ i in c.filter, dist (x i) ((x i).truncate R) ≤ ε

namespace UniformSq

theorem of_near_bounded (h : ∀ ε > (0 : ℝ), ∃ R : ℝ, ∀ᶠ i in c.filter,
    ∃ y : RealFiltration (E i).Sub, y.IsBounded R ∧ dist (x i) y ≤ ε) : c.UniformSq x := fun ε pos =>
  have ⟨R, h⟩ := h _ (half_pos pos)
  ⟨R.toNNReal, h.mono fun i ⟨_, bd, near⟩ =>
    (dist_truncate_le_two_mul _ (bd.mono R.le_coe_toNNReal)).trans (by linarith)⟩

theorem of_isBounded (h : ∀ᶠ i in c.filter, (x i).IsBounded R) : c.UniformSq x :=
  of_near_bounded fun _ pos => ⟨R, h.mono fun _ bd => ⟨_, bd, by simpa using pos.le⟩⟩

theorem eventually (h : c.UniformSq x) (pos : 0 < ε) :
    ∀ᶠ R : ℝ≥0 in atTop, ∀ᶠ i in c.filter, dist (x i) ((x i).truncate R) ≤ ε := by
  obtain ⟨R, h⟩ := h _ (half_pos pos)
  filter_upwards [eventually_ge_atTop R] with R' le
  exact h.mono fun i near =>
    (dist_truncate_le_two_mul (R := R') _ (((x i).isBounded_truncate R).mono le)).trans (by linarith)

theorem of_approx (h : ∀ ε > (0 : ℝ), ∃ y, c.UniformSq y ∧ ∀ᶠ i in c.filter, dist (x i) (y i) ≤ ε) :
    c.UniformSq x := of_near_bounded fun ε pos => by
  obtain ⟨y, hy, near⟩ := h _ (half_pos pos)
  obtain ⟨R, hy⟩ := hy _ (half_pos pos)
  exact ⟨R, (near.and hy).mono fun i h =>
    ⟨_, (y i).isBounded_truncate R, (dist_triangle _ (y i) _).trans (by linarith [h.1, h.2])⟩⟩

theorem of_tails_le {g : ℝ → ℝ} (hg : Integrable fun a => a * g a)
    (le : ∀ᶠ i in c.filter, ∀ a, |layerCakeIntegrand val (x i).step a| ≤ g a) : c.UniformSq x := by
  intro ε pos
  have lim := tendsto_setIntegral_of_antitone (s := fun n : ℕ => {a : ℝ | n < |a|})
    (fun _ => by measurability) 
    (fun m n le a (h : (n : ℝ) < |a|) => show (m : ℝ) < |a| from (Nat.cast_le.2 le).trans_lt h)
    ⟨0, hg.abs.integrableOn⟩
  have empty : ⋂ n : ℕ, {a : ℝ | n < |a|} = ∅ :=
    iInter_eq_empty_iff.2 fun a => (exists_nat_ge |a|).imp fun _ h => h.not_gt
  rw [empty, setIntegral_empty] at lim
  obtain ⟨n, small⟩ := (lim.eventually_le_const (show 0 < ε ^ 2 / 2 by positivity)).exists
  refine ⟨n, le.mono fun i le => le_of_sq_le_sq ?_ pos.le⟩
  have meas : MeasurableSet {a : ℝ | n < |a|} := by measurability
  rw [dist_truncate_sq_eq_integral, ← le_div_iff₀' two_pos]
  rw [← integral_indicator meas] at small
  refine (integral_mono_of_nonneg (.of_forall fun a => by positivity) (hg.abs.indicator meas)
    (.of_forall fun a => ?_)).trans small
  by_cases h : (n : ℝ) < |a|
  · simp only [indicator_apply, mem_setOf_eq, h, if_true, abs_mul]
    exact mul_le_mul (sup_le (by simp) (abs_nonneg a)) ((le a).trans (le_abs_self _)) (abs_nonneg _)
      (abs_nonneg _)
  · simp [h, not_lt.1 h]

theorem of_tails_le_exp {C : ℝ}
    (le : ∀ᶠ i in c.filter, ∀ a, |layerCakeIntegrand val (x i).step a| ≤ Real.exp (C - |a|)) :
    c.UniformSq x := fun ε pos =>
  ⟨(C - Real.log (ε ^ 2 / 4)).toNNReal, le.mono fun i le => le_of_sq_le_sq
    (((x i).dist_truncate_sq_le le _).trans <| by
      rw [← le_div_iff₀' four_pos, ← Real.le_log_iff_exp_le (by positivity)]
      linarith [(C - Real.log (ε ^ 2 / 4)).le_coe_toNNReal]) pos.le⟩

private theorem of_binary {op : ∀ i, RealFiltration (E i).Sub → RealFiltration (E i).Sub →
      RealFiltration (E i).Sub} (hx : c.UniformSq x) (hy : c.UniformSq y) (C : ℝ)
    (lip : ∀ i u u' v v', dist (op i u v) (op i u' v') ≤ dist u u' + dist v v')
    (bd : ∀ i (u v : RealFiltration (E i).Sub) R, u.IsBounded R → v.IsBounded R →
      (op i u v).IsBounded (C * R)) :
    c.UniformSq fun i => op i (x i) (y i) := of_near_bounded fun ε pos => by
  obtain ⟨R, h, k⟩ := ((hx.eventually (half_pos pos)).and (hy.eventually (half_pos pos))).exists
  exact ⟨C * R, (h.and k).mono fun i h => ⟨_, bd i _ _ _ ((x i).isBounded_truncate R)
    ((y i).isBounded_truncate R), (lip ..).trans (by linarith [h.1, h.2])⟩⟩

protected theorem sup (hx : c.UniformSq x) (hy : c.UniformSq y) : c.UniformSq fun i => x i ⊔ y i :=
  of_binary (op := fun _ u v => u ⊔ v) hx hy 1 (fun _ => IsSortingLattice.dist_sup_le)
    fun _ _ _ _ h k => by rw [one_mul]; exact ⟨h.1.trans le_sup_left, sup_le h.2 k.2⟩

protected theorem inf (hx : c.UniformSq x) (hy : c.UniformSq y) : c.UniformSq fun i => x i ⊓ y i :=
  of_binary (op := fun _ u v => u ⊓ v) hx hy 1 (fun _ => IsSortingLattice.dist_inf_le)
    fun _ _ _ _ h k => by rw [one_mul]; exact ⟨le_inf h.1 k.1, inf_le_left.trans h.2⟩

protected theorem coneAdd (hx : c.UniformSq x) (hy : c.UniformSq y) : c.UniformSq fun i => x i ∔ y i :=
  of_binary (op := fun _ u v => u ∔ v) hx hy 2 (fun _ _ _ _ _ => EuclideanCone.dist_coneAdd_coneAdd_le ..)
    fun _ _ _ _ h k => ⟨by simpa [translate_coneAdd_translate, two_mul] using coneAdd_mono h.1 k.1,
      by simpa [translate_coneAdd_translate, two_mul] using coneAdd_mono h.2 k.2⟩

protected theorem const (t : ℝ) : c.UniformSq fun i => (const t : RealFiltration (E i).Sub) :=
  of_isBounded (R := |t|) <| .of_forall fun _ =>
    ⟨translate_le_translate le_rfl (neg_abs_le t), translate_le_translate le_rfl (le_abs_self t)⟩

protected theorem smul (h : c.UniformSq x) {t : ι → ℝ≥0} {C : ℝ≥0} (le : ∀ᶠ i in c.filter, t i ≤ C) :
    c.UniformSq fun i => t i • x i := of_near_bounded fun ε pos => by
  obtain ⟨η, hη, lt⟩ := exists_pos_mul_lt pos C
  obtain ⟨R, h⟩ := h η hη
  refine ⟨C * R, (h.and le).mono fun i ⟨near, le⟩ =>
    ⟨_, (((x i).isBounded_truncate R).smul (t i)).mono (by gcongr), ?_⟩⟩
  rw [EuclideanCone.dist_smul_smul]
  exact le_trans (by gcongr) lt.le

theorem of_val_step_eq (h : c.UniformSq x) {z : ∀ i, RealFiltration (F i).Sub} {r : ι → ℝ} {C : ℝ}
    (le : ∀ᶠ i in c.filter, |r i| ≤ C) (dim : ∀ i, (F i).dim = r i * (E i).dim)
    (eq : ∀ i a, val ((z i).step a) = r i * val ((x i).step a)) : c.UniformSq z := fun ε pos => by
  obtain ⟨η, hη, lt⟩ := exists_pos_mul_lt (pow_pos pos 2) C
  obtain ⟨R, h⟩ := h √η (by positivity)
  refine ⟨R, (h.and le).mono fun i ⟨near, le⟩ => le_of_sq_le_sq (le_trans ?_ lt.le) pos.le⟩
  have key (a) : layerCakeIntegrand val (z i).step a = r i * layerCakeIntegrand val (x i).step a := by
    unfold layerCakeIntegrand; split_ifs <;> simp [eq, dim, mul_sub]
  refine le_of_eq_of_le ?_ (mul_le_mul le ((Real.le_sqrt dist_nonneg hη.le).1 near) (sq_nonneg _)
    ((abs_nonneg _).trans le))
  simp only [dist_truncate_sq_eq_integral, key, abs_mul, ← integral_const_mul]
  congr 1; ext; ring

end UniformSq

namespace BundleLimit

variable (A) in
structure FiltLim (x : ∀ i, RealFiltration (E i).Sub) (x' : RealFiltration E'.Sub) : Prop where
  stepLim : A.StepLim x x'
  uniformSq : c.UniformSq x

variable (A) in
def HasFiltLim (x : ∀ i, RealFiltration (E i).Sub) : Prop := ∃ x', A.FiltLim x x'

variable (A) in
def limFilt (x : ∀ i, RealFiltration (E i).Sub) : RealFiltration E'.Sub := Classical.epsilon (A.FiltLim x)

theorem HasFiltLim.filtLim (h : A.HasFiltLim x) : A.FiltLim x (A.limFilt x) := Classical.epsilon_spec h

namespace FiltLim

theorem hasFiltLim (h : A.FiltLim x x') : A.HasFiltLim x := ⟨x', h⟩

protected theorem step (h : A.FiltLim x x') (cont : ContinuousAt x'.step a) :
    A.SubLim (fun i => (x i).step a) (x'.step a) := h.stepLim a cont

protected theorem const (t : ℝ) : A.FiltLim (fun _ => const t) (const t) := ⟨.const t, .const t⟩

protected theorem zero : A.FiltLim (fun _ => 0) 0 := by
  simpa only [const_zero] using FiltLim.const (A := A) 0

protected theorem indicator {S S'} (h : A.SubLim S S') :
    A.FiltLim (fun i => RealFiltration.indicator (S i)) (RealFiltration.indicator S') :=
  ⟨.indicator h, .of_isBounded (R := 1) <| .of_forall fun _ =>
    ⟨const_le_iff.2 fun a le => by rw [step_indicator, if_pos (by linarith)],
      le_const_iff.2 fun a lt => by rw [step_indicator, if_neg (by linarith), if_neg (by linarith)]⟩⟩

protected theorem sup (h : A.FiltLim x x') (k : A.FiltLim y y') :
    A.FiltLim (fun i => x i ⊔ y i) (x' ⊔ y') := ⟨h.1.sup k.1, h.2.sup k.2⟩

protected theorem inf (h : A.FiltLim x x') (k : A.FiltLim y y') :
    A.FiltLim (fun i => x i ⊓ y i) (x' ⊓ y') := ⟨h.1.inf k.1, h.2.inf k.2⟩

protected theorem truncate (h : A.FiltLim x x') (R : ℝ≥0) :
    A.FiltLim (fun i => (x i).truncate R) (x'.truncate R) := (h.inf (.const _)).sup (.const _)

protected theorem translate (h : A.FiltLim x x') (t : ℝ) :
    A.FiltLim (fun i => (x i).translate t) (x'.translate t) :=
  ⟨h.1.translate t, by simpa only [coneAdd_const] using h.2.coneAdd (.const t)⟩

protected theorem smul (h : A.FiltLim x x') (t : ℝ≥0) : A.FiltLim (fun i => t • x i) (t • x') :=
  ⟨h.1.smul t, h.2.smul (.of_forall fun _ => le_rfl)⟩

protected theorem le (h : A.FiltLim x x') (k : A.FiltLim y y') (le : ∀ᶠ i in c.filter, x i ≤ y i) :
    x' ≤ y' := h.1.le k.1 le

protected theorem eq (h : A.FiltLim x x') (k : A.FiltLim y y') (eq : ∀ᶠ i in c.filter, x i = y i) :
    x' = y' := (h.le k (eq.mono fun _ => Eq.le)).antisymm (k.le h (eq.mono fun _ => Eq.ge))

theorem unique (h : A.FiltLim x x') (k : A.FiltLim x y') : x' = y' := h.eq k (.of_forall fun _ => rfl)

theorem limFilt_eq (h : A.FiltLim x x') : A.limFilt x = x' := h.hasFiltLim.filtLim.unique h

theorem isBounded (h : A.FiltLim x x') (bd : ∀ᶠ i in c.filter, (x i).IsBounded R) : x'.IsBounded R :=
  h.1.isBounded bd

theorem eventually_truncate (h : A.FiltLim x x') (pos : 0 < ε) : ∀ᶠ R : ℝ≥0 in atTop,
    dist x' (x'.truncate R) ≤ ε ∧ ∀ᶠ i in c.filter, dist (x i) ((x i).truncate R) ≤ ε :=
  ((Metric.tendsto_nhds.1 x'.tendsto_truncate ε pos).mono fun _ h => (dist_comm ..).trans_le h.le).and
    (h.2.eventually pos)

theorem tendsto_dist (h : A.FiltLim x x') (k : A.FiltLim y y') :
    Tendsto (fun i => dist (x i) (y i)) c.filter (𝓝 (dist x' y')) := Metric.tendsto_nhds.2 fun ε pos => by
  have pos : 0 < ε / 5 := by positivity
  obtain ⟨R, ⟨h₁, h₂⟩, k₁, k₂⟩ := ((h.eventually_truncate pos).and (k.eventually_truncate pos)).exists
  have lim := (h.1.truncate R).tendsto_dist (k.1.truncate R)
    (.of_forall fun _ => isBounded_truncate _ R) (.of_forall fun _ => isBounded_truncate _ R)
  filter_upwards [h₂, k₂, Metric.tendsto_nhds.1 lim _ pos] with i h₂ k₂ lim
  have e₁ := dist_dist_dist_le (x i) (y i) ((x i).truncate R) ((y i).truncate R)
  have e₂ := dist_dist_dist_le x' y' (x'.truncate R) (y'.truncate R)
  simp only [Real.dist_eq, abs_le, abs_lt] at e₁ e₂ lim ⊢
  constructor <;> linarith [e₁.1, e₁.2, e₂.1, e₂.2, lim.1, lim.2]

theorem tendsto_norm (h : A.FiltLim x x') : Tendsto (fun i => ‖x i‖) c.filter (𝓝 ‖x'‖) :=
  h.tendsto_dist .zero

theorem tendsto_inner (h : A.FiltLim x x') (k : A.FiltLim y y') :
    Tendsto (fun i => ⟪x i, y i⟫) c.filter (𝓝 ⟪x', y'⟫) := by
  simpa only [← EuclideanCone.inner_def] using
    (((h.tendsto_norm.pow 2).add (k.tendsto_norm.pow 2)).sub ((h.tendsto_dist k).pow 2)).div_const 2

theorem tendsto_mean (h : A.FiltLim x x') : Tendsto (fun i => (x i).mean) c.filter (𝓝 x'.mean) := by
  simpa [inner_const_right] using h.tendsto_inner (.const 1)

theorem tendsto_relVal (h : A.FiltLim x x') (k : A.FiltLim y y') :
    Tendsto (fun i => relVal (x i) (y i)) c.filter (𝓝 (relVal x' y')) :=
  h.tendsto_mean.sub (h.inf k).tendsto_mean

theorem dist_le (h : A.FiltLim x x') (k : A.FiltLim y y') (le : ∀ᶠ i in c.filter, dist (x i) (y i) ≤ a) :
    dist x' y' ≤ a := le_of_tendsto (h.tendsto_dist k) le

theorem inner_eq (h : A.FiltLim x x') (k : A.FiltLim y y') (eq : ∀ᶠ i in c.filter, ⟪x i, y i⟫ = a) :
    ⟪x', y'⟫ = a := tendsto_nhds_unique (h.tendsto_inner k) (tendsto_nhds_of_eventually_eq eq)

theorem norm_eq (h : A.FiltLim x x') (eq : ∀ᶠ i in c.filter, ‖x i‖ = a) : ‖x'‖ = a :=
  tendsto_nhds_unique h.tendsto_norm (tendsto_nhds_of_eventually_eq eq)

theorem mean_eq (h : A.FiltLim x x') (eq : ∀ᶠ i in c.filter, (x i).mean = a) : x'.mean = a :=
  tendsto_nhds_unique h.tendsto_mean (tendsto_nhds_of_eventually_eq eq)

theorem eq_iff (h : A.FiltLim x x') (k : A.FiltLim y y') :
    x' = y' ↔ Tendsto (fun i => dist (x i) (y i)) c.filter (𝓝 0) :=
  dist_eq_zero.symm.trans ⟨fun eq => eq ▸ h.tendsto_dist k, tendsto_nhds_unique (h.tendsto_dist k)⟩

theorem of_approx (h : ∀ ε > (0 : ℝ), ∃ y y', A.FiltLim y y' ∧ dist x' y' ≤ ε ∧
    ∀ᶠ i in c.filter, dist (x i) (y i) ≤ ε) : A.FiltLim x x' :=
  ⟨.of_approx fun ε pos => have ⟨y, y', h, k⟩ := h ε pos; ⟨y, y', h.1, k⟩,
    .of_approx fun ε pos => have ⟨y, _, h, k⟩ := h ε pos; ⟨y, h.2, k.2⟩⟩

theorem of_near (h : A.FiltLim x x') (near : Tendsto (fun i => dist (x i) (y i)) c.filter (𝓝 0)) :
    A.FiltLim y x' := of_approx fun ε pos =>
  ⟨x, x', h, by simpa using pos.le, by simpa only [dist_comm] using near.eventually_le_const pos⟩

protected theorem congr (h : A.FiltLim x x') (eq : ∀ᶠ i in c.filter, x i = y i) : A.FiltLim y x' :=
  h.of_near (tendsto_nhds_of_eventually_eq (eq.mono fun _ => dist_eq_zero.2))

private theorem of_sq_le (h : A.FiltLim x x') {f : ι → ℝ} (lim : Tendsto f c.filter (𝓝 a)) (eq : a = 0)
    (le : ∀ i, dist (x i) (y i) ^ 2 ≤ f i) : A.FiltLim y x' :=
  h.of_near (squeeze_zero (fun _ => dist_nonneg) (fun i => Real.le_sqrt_of_sq_le (le i))
    (by simpa [eq] using lim.sqrt))

theorem smul_of_tendsto (h : A.FiltLim x x') {t : ι → ℝ≥0} {t' : ℝ≥0} (ht : Tendsto t c.filter (𝓝 t')) :
    A.FiltLim (fun i => t i • x i) (t' • x') :=
  of_sq_le (h.smul t') ((((NNReal.tendsto_coe.2 ht).sub_const (t' : ℝ)).mul h.tendsto_norm).pow 2) (by simp)
    fun i => by
      simp only [EuclideanCone.dist_sq_eq, EuclideanCone.norm_smul, EuclideanCone.inner_smul_smul,
        EuclideanCone.inner_self]
      linarith

theorem translate_of_tendsto (h : A.FiltLim x x') {t : ι → ℝ} (ht : Tendsto t c.filter (𝓝 a)) :
    A.FiltLim (fun i => (x i).translate (t i)) (x'.translate a) :=
  of_sq_le (h.translate a) (((ht.const_sub a).pow 2).mul A.tendsto_dim) (by simp) fun i => by
    simp [dist_translate_sq, mass]

theorem step_of_tendsto (h : A.FiltLim x x') {t : ι → ℝ} (ht : Tendsto t c.filter (𝓝 a))
    (cont : ContinuousAt x'.step a) : A.SubLim (fun i => (x i).step (t i)) (x'.step a) := by
  have k := h.translate_of_tendsto (ht.const_sub a)
  rw [sub_self, RealFiltration.translate_zero] at k
  simpa [step_translate] using k.step cont

end FiltLim

theorem HasFiltLim.of_approx
    (h : ∀ ε > (0 : ℝ), ∃ y, A.HasFiltLim y ∧ ∀ᶠ i in c.filter, dist (x i) (y i) ≤ ε) :
    A.HasFiltLim x := by
  obtain ⟨ε, anti, pos, lim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose y hy near using fun n => h _ (pos n)
  choose y' hy using hy
  obtain ⟨x', hx⟩ := cauchySeq_tendsto_of_complete (u := y') <|
    cauchySeq_of_le_tendsto_0' (fun n => ε n + ε n) (fun n m le => (hy n).dist_le (hy m) <|
      ((near n).and (near m)).mono fun i h =>
        (dist_triangle_left _ _ (x i)).trans (add_le_add h.1 (h.2.trans (anti.antitone le))))
      (by simpa using lim.add lim)
  refine ⟨x', .of_approx fun η pos => ?_⟩
  obtain ⟨n, h₁, h₂⟩ := ((Metric.tendsto_nhds.1 hx η pos).and (lim.eventually_le_const pos)).exists
  exact ⟨_, _, hy n, (dist_comm ..).trans_le h₁.le, (near n).mono fun _ h => h.trans h₂⟩

theorem HasFiltLim.of_between (sq : c.UniformSq x)
    (h : ∀ a b, a < b → ∃ T, A.HasLim T ∧ ∀ᶠ i in c.filter, (x i).step b ≤ T i ∧ T i ≤ (x i).step a) :
    A.HasFiltLim x := .of_approx fun ε pos => by
  obtain ⟨R, near⟩ := sq ε pos
  have bd : ∀ᶠ i in c.filter, ((x i).truncate R).IsBounded R := .of_forall fun _ => isBounded_truncate ..
  refine ⟨_, (exists_stepLim bd fun a b lt => ?_).imp fun _ h => ⟨h, .of_isBounded bd⟩, near⟩
  obtain ⟨T, lim, le⟩ := h a b lt
  have const (t : ℝ) : A.HasLim fun i => (const t : RealFiltration (E i).Sub).step a := by
    simp only [step_const]; split_ifs; exacts [A.top.hasLim, A.bot.hasLim]
  exact ⟨_, (lim.inf (const R)).sup (const (-R)), le.mono fun i h =>
    ⟨sup_le_sup (inf_le_inf h.1 (antitone_step _ lt.le)) (antitone_step _ lt.le),
      sup_le_sup_right (inf_le_inf_right _ h.2) _⟩⟩

theorem HasFiltLim.of_steps (sq : c.UniformSq x) (h : ∀ a, A.HasLim fun i => (x i).step a) :
    A.HasFiltLim x :=
  .of_between sq fun a _ lt => ⟨_, h a, .of_forall fun _ => ⟨antitone_step _ lt.le, le_rfl⟩⟩

private theorem exists_filtLim_near (bd : x'.IsBounded R) {η : ℝ≥0} (pos : 0 < η) :
    ∃ y y', A.FiltLim y y' ∧ IsInterleaved x' y' η := by
  have key (n : ℕ) : ∃ y y', A.FiltLim y y' ∧ y' ≤ x' ∧
      ∀ a ≤ (n + 1) * (η : ℝ) - R, x'.step a ≤ y'.step (a - η) := by
    induction n with
    | zero => exact ⟨_, _, .const (-R), bd.1, fun a le => by
        rw [step_const, if_pos (by simp at le; linarith)]; exact le_top⟩
    | succ n ih =>
      obtain ⟨y, y', lim, le, ge⟩ := ih
      obtain ⟨S, hS⟩ := A.exists_family (x'.step ((n + 1) * η - R))
      refine ⟨_, _, lim.sup (((FiltLim.indicator hS).smul ((n + 1) * η)).translate (-R)),
        sup_le le (le_def.2 fun a => ?_), fun a ha => ?_⟩
      · rw [step_translate, step_smul_indicator]; push_cast
        split_ifs
        exacts [(bd.top a (by linarith)).ge, x'.antitone_step (by linarith), bot_le]
      · obtain h | h := le_total a ((n + 1) * η - R)
        · exact (ge a h).trans le_sup_left
        refine le_sup_of_le_right ?_
        rw [step_translate, step_smul_indicator]; push_cast at ha ⊢
        split_ifs
        exacts [le_top, x'.antitone_step h, by linarith]
  obtain ⟨n, hn⟩ := exists_nat_ge (2 * R / η)
  rw [div_le_iff₀ (by positivity)] at hn
  obtain ⟨y, y', lim, le, ge⟩ := key n
  refine ⟨y, y', lim, translate_neg_le_iff.2 (le.trans (x'.le_translate_of_nonneg η.2)), fun a => ?_⟩
  obtain h | h := le_or_gt a R
  exacts [ge a (by linarith [η.coe_nonneg]), (bd.bot a h).trans_le bot_le]

variable (A) in
theorem exists_filtLim (x' : RealFiltration E'.Sub) : ∃ x, A.FiltLim x x' := by
  have near (ε : ℝ) (pos : 0 < ε) : ∃ y y', A.FiltLim y y' ∧ dist x' y' < ε := by
    obtain ⟨R, near⟩ := (Metric.tendsto_nhds.1 x'.tendsto_truncate _ (half_pos pos)).exists
    obtain ⟨η, hη, lt⟩ := exists_pos_mul_lt (half_pos pos) √(mass E'.Sub)
    lift η to ℝ≥0 using hη.le
    obtain ⟨y, y', lim, h⟩ := exists_filtLim_near (A := A) (η := η) (x'.isBounded_truncate R) hη
    exact ⟨y, y', lim, by linarith [h.dist_le hη.le, dist_triangle_left x' y' (x'.truncate R)]⟩
  obtain ⟨ε, anti, pos, lim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose y y' hy near using fun n => near _ (pos n)
  obtain ⟨N, hN, h⟩ := c.exists_diagonal (p := fun n i => ∀ m ∈ Iic n, dist (y n i) (y m i) ≤ 2 * ε m)
    fun n => (finite_Iic n).eventually_all.2 fun m (le : m ≤ n) =>
      ((hy n).tendsto_dist (hy m)).eventually_le_const <| by
        linarith [dist_triangle_left (y' n) (y' m) x', near n, near m, anti.antitone le]
  refine ⟨fun i => y (N i) i, .of_approx fun η hη => ?_⟩
  obtain ⟨m, le⟩ := (lim.eventually_le_const (half_pos hη)).exists
  exact ⟨_, _, hy m, by linarith [near m],
    (h.and (hN.eventually_ge_atTop m)).mono fun i h => (h.1 m h.2).trans (by linarith)⟩

variable (A) in
theorem exists_filtLim_isBounded (bd : x'.IsBounded R) (nonneg : 0 ≤ R) :
    ∃ x, A.FiltLim x x' ∧ ∀ i, (x i).IsBounded R := by
  obtain ⟨x, h⟩ := A.exists_filtLim x'
  lift R to ℝ≥0 using nonneg
  have eq : x' = x'.truncate R := by simpa using dist_truncate_le_two_mul x' bd
  rw [eq]
  exact ⟨_, h.truncate R, fun _ => isBounded_truncate ..⟩

namespace FiltLim

protected theorem coneAdd (h : A.FiltLim x x') (k : A.FiltLim y y') :
    A.FiltLim (fun i => x i ∔ y i) (x' ∔ y') := by
  obtain ⟨z, lim⟩ := A.exists_filtLim (x' ∔ y')
  refine of_sq_le lim ((((lim.tendsto_norm.pow 2).add (h.tendsto_norm.pow 2)).add (k.tendsto_norm.pow 2)).add
    ((((h.tendsto_inner k).sub (lim.tendsto_inner h)).sub (lim.tendsto_inner k)).const_mul 2)) ?_ fun i => ?_
  · linarith [EuclideanCone.norm_coneAdd_sq x' y', EuclideanCone.norm_coneAdd_sq_eq_inner_add_inner x' y']
  · rw [EuclideanCone.dist_sq_eq, EuclideanCone.norm_coneAdd_sq]
    linarith [EuclideanCone.inner_add_inner_le (z i) (x i) (y i)]

protected theorem coneSum {κ : Type*} (s : Finset κ) {x : κ → ∀ i, RealFiltration (E i).Sub}
    {x' : κ → RealFiltration E'.Sub} (h : ∀ k ∈ s, A.FiltLim (x k) (x' k)) :
    A.FiltLim (fun i => EuclideanCone.coneSum s fun k => x k i) (EuclideanCone.coneSum s x') := by
  simp only [EuclideanCone.coneSum, ← Finset.mem_toList] at h ⊢
  generalize s.toList = l at h
  induction l with
  | nil => exact .zero
  | cons k l ih => rw [List.forall_mem_cons] at h; exact h.1.coneAdd (ih h.2)

protected theorem runningMean {x : ℕ → ∀ i, RealFiltration (E i).Sub} {x' : ℕ → RealFiltration E'.Sub}
    (h : ∀ k, A.FiltLim (x k) (x' k)) (n : ℕ) :
    A.FiltLim (fun i => runningMean (fun k => x k i) n) (runningMean x' n) := by
  refine FiltLim.smul ?_ _
  induction n with
  | zero => exact .zero
  | succ n ih => exact ih.coneAdd (h n)

variable {B : c.BundleLimit D F F'}

protected theorem map (h : A.FiltLim x x') {f : ∀ i, MetricLatticeHom (E i).Sub (F i).Sub}
    {f' : MetricLatticeHom E'.Sub F'.Sub}
    (lim : ∀ S S', A.SubLim S S' → B.SubLim (fun i => f i (S i)) (f' S')) :
    B.FiltLim (fun i => (x i).map (f i)) (x'.map f') :=
  ⟨.of_ae (h.1.ae.mono fun _ h => lim _ _ h), h.2.of_val_step_eq (r := fun _ => 1) (C := 1) (by simp)
    (fun i => (f i).mass_eq.trans (one_mul _).symm) fun i _ => ((f i).val_map _).trans (one_mul _).symm⟩

end FiltLim

end BundleLimit

variable {B : c.BundleLimit D F F'} {C : c.BundleLimit D P P'} {z : ∀ i, RealFiltration (F i).Sub}
  {z' : RealFiltration F'.Sub} {t : ∀ i, Tensor (E i) (F i) (P i)} {t' : Tensor E' F' P'}

theorem EmbeddingLimit.filt {e e'} (k : c.EmbeddingLimit A B e e') (h : A.FiltLim x x') :
    B.FiltLim (fun i => (e i).filt (x i)) (e'.filt x') := h.map fun _ _ h => k.sub h

theorem TensorLimit.inl (k : c.TensorLimit A B C t t') (h : A.FiltLim x x') :
    C.FiltLim (fun i => (t i).inl (x i)) (t'.inl x') :=
  ⟨.of_ae (h.1.ae.mono fun _ h => k.left h),
    h.2.of_val_step_eq (B.tendsto_dim.abs.eventually_le_const (lt_add_one _))
      (fun i => by rw [(t i).dim_eq, mul_comm]) (by simp [mul_comm])⟩

theorem TensorLimit.inr (k : c.TensorLimit A B C t t') (h : B.FiltLim z z') :
    C.FiltLim (fun i => (t i).inr (z i)) (t'.inr z') :=
  ⟨.of_ae (h.1.ae.mono fun _ h => k.right h),
    h.2.of_val_step_eq (A.tendsto_dim.abs.eventually_le_const (lt_add_one _))
      (fun i => (t i).dim_eq) (by simp)⟩

theorem TensorLimit.sum (k : c.TensorLimit A B C t t') (hx : A.FiltLim x x') (hz : B.FiltLim z z') :
    C.FiltLim (fun i => (t i).sum (x i) (z i)) (t'.sum x' z') := (k.inl hx).coneAdd (k.inr hz)

namespace GroundLimit

variable {G : ∀ i, Ground (Λ i)} {G' : Ground Λ'} (L : c.GroundLimit D G G') {κ : Type*} [Countable κ]

theorem filtLim_copySum (s : Finset κ) {x : κ → ∀ i, RealFiltration (G i).Sub}
    {x' : κ → RealFiltration G'.Sub} (h : ∀ k ∈ s, L.FiltLim (x k) (x' k)) :
    L.FiltLim (fun i => (G i).copySum s fun k => x k i) (G'.copySum s x') :=
  .coneSum s fun k hk => (L.rename _).filt (h k hk)

theorem filtOn {s : Set κ} {x : ∀ i, RealFiltration (G i).Sub} {x' : RealFiltration G'.Sub}
    (h : L.FiltLim x x') (hs : ∀ᶠ i in c.filter, (G i).FiltOn s (x i)) : G'.FiltOn s x' := fun a f hf =>
  congrArg (·.step a) (((L.rename f).filt h).eq h (hs.mono fun _ h => RealFiltration.ext fun a => h a f hf))

end GroundLimit

end FontaineMazurTheory.Scales

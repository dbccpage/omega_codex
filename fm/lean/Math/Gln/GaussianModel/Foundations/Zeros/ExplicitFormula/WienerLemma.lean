import Mathlib

noncomputable section
namespace GaussianFoundations.Zeros.Formula
open MeasureTheory Filter Topology Function Set
open scoped FourierTransform ContDiff

def lineConvolution (a b : ℝ → ℂ) (x : ℝ) : ℂ := ∫ y, a y * b (x - y)

def l1 (a : ℝ → ℂ) : ℝ := ∫ x, ‖a x‖

structure Nice (a : ℝ → ℂ) : Prop where
  continuous : Continuous a
  integrable : Integrable a
  bdd : ∃ C, ∀ x, ‖a x‖ ≤ C

variable {a b e g g' : ℝ → ℂ}

theorem l1_nonneg (a : ℝ → ℂ) : 0 ≤ l1 a := integral_nonneg fun _ => norm_nonneg _
@[simp] theorem l1_zero : l1 0 = 0 := by simp [l1]
theorem l1_smul (z : ℂ) (a : ℝ → ℂ) : l1 (z • a) = ‖z‖ * l1 a := by simp [l1, integral_const_mul]
theorem l1_sub_comm (a b : ℝ → ℂ) : l1 (a - b) = l1 (b - a) := by simp [l1, norm_sub_rev]

theorem l1_add (ha : Nice a) (hb : Nice b) : l1 (a + b) ≤ l1 a + l1 b :=
  (integral_mono (ha.integrable.add hb.integrable).norm (ha.integrable.norm.add hb.integrable.norm)
    fun _ => norm_add_le ..).trans_eq (integral_add ha.integrable.norm hb.integrable.norm)

theorem lineConvolution_comm (a b : ℝ → ℂ) : lineConvolution a b = lineConvolution b a := by
  ext x; rw [lineConvolution, ← integral_sub_left_eq_self _ _ x]; simp [lineConvolution, mul_comm]

theorem smul_lineConvolution (z : ℂ) (a b : ℝ → ℂ) : lineConvolution (z • a) b = z • lineConvolution a b := by
  ext; simp [lineConvolution, mul_assoc, integral_const_mul]

theorem lineConvolution_smul (z : ℂ) (a b : ℝ → ℂ) : lineConvolution a (z • b) = z • lineConvolution a b := by
  simp only [lineConvolution_comm a, smul_lineConvolution]

namespace Nice

theorem add (ha : Nice a) (hb : Nice b) : Nice (a + b) := by
  obtain ⟨C, hC⟩ := ha.bdd; obtain ⟨D, hD⟩ := hb.bdd
  exact ⟨ha.1.add hb.1, ha.2.add hb.2, _, fun x => norm_add_le_of_le (hC x) (hD x)⟩

theorem smul (ha : Nice a) (z : ℂ) : Nice (z • a) := by
  obtain ⟨C, hC⟩ := ha.bdd
  exact ⟨ha.1.const_smul z, ha.2.smul z, _, fun x => norm_mul_le_of_le le_rfl (hC x)⟩

theorem sub (ha : Nice a) (hb : Nice b) : Nice (a - b) := by
  simpa [sub_eq_add_neg] using ha.add (hb.smul (-1))

theorem integrand (ha : Nice a) (hb : Nice b) (x : ℝ) : Integrable fun y => a y * b (x - y) := by
  obtain ⟨C, hC⟩ := hb.bdd
  exact ha.2.mul_bdd (hb.1.comp (continuous_sub_left x)).aestronglyMeasurable (.of_forall fun _ => hC _)

protected theorem lineConvolution (ha : Nice a) (hb : Nice b) : Nice (lineConvolution a b) := by
  obtain ⟨C, hC⟩ := hb.bdd
  have := hb.1
  have le (x) : ∀ᵐ y, ‖a y * b (x - y)‖ ≤ ‖a y‖ * C := .of_forall fun _ => norm_mul_le_of_le le_rfl (hC _)
  exact ⟨continuous_of_dominated (fun x => (ha.integrand hb x).1) le (ha.2.norm.mul_const C)
    (.of_forall fun _ => by fun_prop), ha.2.integrable_convolution (.mul ℂ ℂ) hb.2, _,
    fun x => norm_integral_le_of_norm_le (ha.2.norm.mul_const C) (le x)⟩

end Nice

theorem add_lineConvolution (ha : Nice a) (hb : Nice b) (he : Nice e) : lineConvolution (a + b) e = lineConvolution a e + lineConvolution b e := by
  ext x; simp [lineConvolution, add_mul, integral_add (ha.integrand he x) (hb.integrand he x)]

theorem sub_lineConvolution (ha : Nice a) (hb : Nice b) (he : Nice e) : lineConvolution (a - b) e = lineConvolution a e - lineConvolution b e := by
  rw [eq_sub_iff_add_eq, ← add_lineConvolution (ha.sub hb) hb he, sub_add_cancel]

theorem lineConvolution_sub (ha : Nice a) (hb : Nice b) (he : Nice e) : lineConvolution e (a - b) = lineConvolution e a - lineConvolution e b := by
  simp only [lineConvolution_comm e, sub_lineConvolution ha hb he]

theorem lineConvolution_assoc (ha : Nice a) (hb : Nice b) (he : Nice e) : lineConvolution (lineConvolution a b) e = lineConvolution a (lineConvolution b e) := by
  ext x
  obtain ⟨C, hC⟩ := he.bdd
  have := he.1
  have hi := (ha.2.convolution_integrand (.mul ℂ ℂ) hb.2).mul_bdd (g := fun p => e (x - p.1))
    (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun _ => hC _)
  simp only [lineConvolution, ← integral_mul_const, ← integral_const_mul]
  rw [integral_integral_swap (f := fun z y => a y * b (z - y) * e (x - z)) hi]
  congr 1; ext y
  rw [← integral_add_left_eq_self _ y]; simp [mul_assoc, sub_sub]

theorem l1_lineConvolution (ha : Nice a) (hb : Nice b) : l1 (lineConvolution a b) ≤ l1 a * l1 b :=
  (integral_mono (ha.lineConvolution hb).2.norm (ha.2.norm.integrable_convolution (.mul ℝ ℝ) hb.2.norm) fun _ =>
    (norm_integral_le_integral_norm _).trans_eq (by simp [convolution])).trans_eq
      (integral_convolution _ ha.2.norm hb.2.norm)

theorem integral_scale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) {c : ℝ} (hc : 0 < c) :
    ∫ x, c • f (c * x) = ∫ x, f x := by
  rw [integral_smul, Measure.integral_comp_mul_left, abs_of_pos (inv_pos.2 hc), smul_inv_smul₀ hc.ne']

def osc (e : ℝ → ℂ) (y : ℝ) : ℝ := ∫ x, ‖e (x - y) - e x‖

theorem continuous_osc_of_integrable (he : Integrable e) : Continuous (osc e) := by
  have hc := Continuous.compMeasurePreservingLp (f := fun _ : ℝ => he.toL1 e)
    (g := ContinuousMap.curry ⟨fun p : ℝ × ℝ => p.2 - p.1, by fun_prop⟩) continuous_const (map_continuous _)
    (fun y => measurePreserving_sub_right volume y) ENNReal.one_ne_top
  refine (hc.dist (continuous_const (y := he.toL1 e))).congr fun y => ?_
  rw [L1.dist_eq_integral_dist]
  have hm := measurePreserving_sub_right volume y
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_compMeasurePreserving (he.toL1 e) hm, he.coeFn_toL1,
    hm.quasiMeasurePreserving.ae he.coeFn_toL1] with x h1 h2 h3
  rw [dist_eq_norm, h2, ← h3]
  exact congrArg (fun z => ‖z - e x‖) h1

theorem tendsto_integral_norm_mul_osc_zero (ha : Nice a) (he : Nice e) : Tendsto (fun c => ∫ y, ‖a y‖ * osc e (c * y)) (𝓝 0) (𝓝 0) := by
  have := continuous_osc_of_integrable he.2
  have := ha.1
  have le (y) : ‖osc e y‖ ≤ l1 e + l1 e :=
    (norm_integral_le_of_norm_le ((he.2.comp_sub_right y).norm.add he.2.norm)
      (.of_forall fun x => by simpa using norm_sub_le ..)).trans_eq <| by
        rw [integral_add' (he.2.comp_sub_right y).norm he.2.norm, integral_sub_right_eq_self (‖e ·‖)]; rfl
  exact (continuous_of_dominated (F := fun c y => ‖a y‖ * osc e (c * y)) (μ := volume)
    (fun _ => Continuous.aestronglyMeasurable (by fun_prop))
    (fun c => .of_forall fun y => norm_mul_le_of_le le_rfl (le (c * y))) (ha.2.norm.norm.mul_const _)
    (.of_forall fun _ => by fun_prop)).tendsto' _ _ (by simp [osc])

theorem l1_lineConvolution_sub (ha : Nice a) (he : Nice e) {c : ℝ → ℂ} (hc : Continuous c) (h1 : ∀ y, ‖c y‖ ≤ 1) :
    l1 (lineConvolution a e - (∫ y, a y * c y) • e) ≤ ∫ y, ‖a y‖ * ∫ x, ‖e (x - y) - c y * e x‖ := by
  have hac := ha.2.mul_bdd hc.aestronglyMeasurable (.of_forall h1)
  have hi : Integrable (uncurry fun x y => a y * (e (x - y) - c y * e x)) (volume.prod volume) :=
    ((ha.2.convolution_integrand (.mul ℂ ℂ) he.2).sub (he.2.mul_prod hac)).congr
      (.of_forall fun p => by simp [uncurry]; ring)
  simp only [← integral_const_mul, ← norm_mul]
  rw [← integral_integral_swap (f := fun x y => ‖a y * (e (x - y) - c y * e x)‖) hi.norm]
  refine integral_mono ((ha.lineConvolution he).sub (he.smul _)).2.norm hi.integral_norm_prod_left fun x =>
    le_of_eq_of_le ?_ (norm_integral_le_integral_norm _)
  simp [lineConvolution, mul_sub, ← mul_assoc, integral_sub (ha.integrand he x) (hac.mul_const _), integral_mul_const]

def dil (c : ℝ) (e : ℝ → ℂ) (x : ℝ) : ℂ := c * e (c * x)

theorem Nice.dil (he : Nice e) {c : ℝ} (hc : 0 < c) : Nice (dil c e) :=
  Nice.smul ⟨he.1.comp (continuous_const_mul c), he.2.comp_mul_left' hc.ne', he.3.imp fun _ h _ => h _⟩ c

theorem l1_dil (e : ℝ → ℂ) {c : ℝ} (hc : 0 < c) : l1 (dil c e) = l1 e := by
  simpa [l1, dil, abs_of_pos hc] using integral_scale (‖e ·‖) hc

theorem exists_dil (he : Nice e) (h1 : ∫ x, e x = 1) (ha : Nice a) {ε : ℝ} (hε : 0 < ε) :
    ∃ c > 0, l1 (a - lineConvolution (dil c e) a) ≤ ε := by
  obtain ⟨c, hc, h⟩ := ((tendsto_integral_norm_mul_osc_zero he ha).eventually_le_const hε).exists_gt
  have hd := inv_pos.2 hc
  refine ⟨c⁻¹, hd, le_trans ?_ h⟩
  have e1 : ∫ x, dil c⁻¹ e x = 1 := (integral_scale e hd).trans h1
  have := l1_lineConvolution_sub (he.dil hd) ha (c := fun _ => 1) continuous_const (by simp)
  simp only [mul_one, one_mul, e1, one_smul] at this
  rw [l1_sub_comm, ← integral_scale _ hd]
  simpa [dil, osc, hc.ne', abs_of_pos hc, mul_assoc] using this

structure IsSmoothCompactSupport (g : ℝ → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ g
  compact : HasCompactSupport g

def ch (x : ℝ) : ℂ := 𝐞 x

@[fun_prop] theorem continuous_character₃ : Continuous ch := by unfold ch; fun_prop
@[simp] theorem norm_character₂ (x : ℝ) : ‖ch x‖ = 1 := Circle.norm_coe _
@[simp] theorem character_zero₆ : ch 0 = 1 := by simp [ch]
theorem character_add₅ (x y : ℝ) : ch (x + y) = ch x * ch y := by simp only [ch, AddChar.map_add_eq_mul, Circle.coe_mul]

theorem fourier_eq_integral_mul_ch (a : ℝ → ℂ) (t : ℝ) : 𝓕 a t = ∫ y, a y * ch (-(t * y)) := by
  simp only [Real.fourier_real_eq, Circle.smul_def, smul_eq_mul, ch, mul_comm]

theorem fourierInv_eq_integral_mul_ch (g : ℝ → ℂ) (x : ℝ) : 𝓕⁻ g x = ∫ t, g t * ch (x * t) := by
  simp [Real.fourierInv_eq_fourier_neg, fourier_eq_integral_mul_ch]

@[simp] theorem inv_zero' : 𝓕⁻ (0 : ℝ → ℂ) = 0 := by ext; simp [fourierInv_eq_integral_mul_ch]

theorem inv_rescale (g : ℝ → ℂ) (t : ℝ) {c : ℝ} (hc : 0 < c) (x : ℝ) :
    𝓕⁻ (fun s => g (c⁻¹ * (s - t))) x = ch (t * x) * dil c (𝓕⁻ g) x := by
  rw [fourierInv_eq_integral_mul_ch, ← integral_add_left_eq_self _ t, ← integral_scale _ hc, dil, fourierInv_eq_integral_mul_ch, ← integral_const_mul,
    ← integral_const_mul]
  congr 1; ext s
  rw [show x * (t + c * s) = t * x + c * x * s by ring, character_add₅]
  simp [hc.ne']; ring

namespace IsSmoothCompactSupport

theorem zero : IsSmoothCompactSupport 0 := ⟨contDiff_const, .zero⟩
theorem add (h : IsSmoothCompactSupport g) (h' : IsSmoothCompactSupport g') : IsSmoothCompactSupport (g + g') := ⟨h.1.add h'.1, h.2.add h'.2⟩
theorem sub (h : IsSmoothCompactSupport g) (h' : IsSmoothCompactSupport g') : IsSmoothCompactSupport (g - g') := ⟨h.1.sub h'.1, h.2.sub h'.2⟩
theorem mul (h : IsSmoothCompactSupport g) (h' : IsSmoothCompactSupport g') : IsSmoothCompactSupport (g * g') := ⟨h.1.mul h'.1, h.2.mul_right⟩

theorem bump {t : ℝ} (b : ContDiffBump t) : IsSmoothCompactSupport fun s => b s :=
  ⟨Complex.ofRealCLM.contDiff.comp b.contDiff, b.hasCompactSupport.comp_left (g := Complex.ofReal) rfl⟩

theorem rescale (h : IsSmoothCompactSupport g) (t : ℝ) {c : ℝ} (hc : 0 < c) : IsSmoothCompactSupport fun s => g (c⁻¹ * (s - t)) :=
  ⟨h.1.comp (by fun_prop), h.2.comp_homeomorph ((Homeomorph.subRight t).trans (.mulLeft₀ c⁻¹ (by positivity)))⟩

theorem integrable_mul (h : IsSmoothCompactSupport g) (ha : Continuous a) : Integrable fun t => g t * a t :=
  (h.1.continuous.mul ha).integrable_of_hasCompactSupport h.2.mul_right

theorem nice (h : IsSmoothCompactSupport g) : Nice (𝓕⁻ g) := by
  change Nice (𝓕⁻ ⇑(h.2.toSchwartzMap h.1))
  rw [← SchwartzMap.fourierInv_coe]
  exact ⟨map_continuous _, SchwartzMap.integrable _, _, SchwartzMap.norm_le_seminorm ℝ _⟩

theorem fourier (h : IsSmoothCompactSupport g) : 𝓕 (𝓕⁻ g) = g :=
  h.1.continuous.fourier_fourierInv_eq (h.2.toSchwartzMap h.1).integrable (𝓕 (h.2.toSchwartzMap h.1)).integrable

theorem inv_add (h : IsSmoothCompactSupport g) (h' : IsSmoothCompactSupport g') : 𝓕⁻ (g + g') = 𝓕⁻ g + 𝓕⁻ g' := by
  ext x; simp only [Pi.add_apply, fourierInv_eq_integral_mul_ch, add_mul]
  exact integral_add (h.integrable_mul (by fun_prop)) (h'.integrable_mul (by fun_prop))

theorem inv_mul (h : IsSmoothCompactSupport g) (h' : IsSmoothCompactSupport g') : 𝓕⁻ (g * g') = lineConvolution (𝓕⁻ g) (𝓕⁻ g') := by
  have n := h.nice.lineConvolution h'.nice
  have e : 𝓕 (lineConvolution (𝓕⁻ g) (𝓕⁻ g')) = g * g' := funext fun t =>
    (Real.fourier_mul_convolution_eq h.nice.2 h'.nice.2 t).trans (by rw [h.fourier, h'.fourier]; rfl)
  rw [← e, n.1.fourierInv_fourier_eq n.2 (e ▸ h.integrable_mul h'.1.continuous)]

theorem partition {Q : (ℝ → ℂ) → Prop} (h : IsSmoothCompactSupport g) (h0 : Q 0) (ha : ∀ g g', IsSmoothCompactSupport g → IsSmoothCompactSupport g' → Q g → Q g' → Q (g + g'))
    (loc : ∀ t ∈ tsupport g, ∃ U ∈ 𝓝 t, ∀ g', IsSmoothCompactSupport g' → tsupport g' ⊆ U → Q g') : Q g := by
  let P (s : Set ℝ) := ∀ g, IsSmoothCompactSupport g → ∃ u, IsSmoothCompactSupport u ∧ Q u ∧ ∀ x, x ∈ s ∨ g x = 0 → u x = g x
  suffices P (tsupport g) by
    obtain ⟨u, -, q, e⟩ := this g h
    rwa [← funext fun x => e x (or_iff_not_imp_left.2 image_eq_zero_of_notMem_tsupport)]
  refine h.2.isCompact.induction_on (fun g _ => ⟨0, zero, h0, by simp [eq_comm]⟩) (fun s t st p g hg => ?_)
    (fun s t p p' g hg => ?_) fun t ht => ?_
  · obtain ⟨u, hu, q, e⟩ := p g hg
    exact ⟨u, hu, q, fun x hx => e x (hx.imp_left (@st x))⟩
  · obtain ⟨u, hu, q, e⟩ := p g hg
    obtain ⟨u', hu', q', e'⟩ := p' _ (hg.sub hu)
    refine ⟨_, hu.add hu', ha _ _ hu hu' q q', fun x => ?_⟩
    have := e x; have := e' x
    simp only [Pi.sub_apply, Pi.add_apply, mem_union] at *; grind
  · obtain ⟨U, hU, q⟩ := loc t ht
    obtain ⟨r, hr, sub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hU
    let b : ContDiffBump t := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
    refine ⟨_, mem_nhdsWithin_of_mem_nhds b.eventuallyEq_one, fun g hg => ⟨_, (bump b).mul hg,
      q _ ((bump b).mul hg) (tsupport_mul_subset_left.trans <| (tsupport_comp_subset (g := Complex.ofReal) rfl b).trans <|
        b.tsupport_eq.trans_subset sub), ?_⟩⟩
    rintro x ((hx : b x = 1) | hx) <;> simp [hx]

end IsSmoothCompactSupport

theorem exists_wide (ha : Nice a) {ε : ℝ} (hε : 0 < ε) : ∃ g, IsSmoothCompactSupport g ∧ l1 (a - lineConvolution (𝓕⁻ g) a) ≤ ε := by
  let b : ContDiffBump (0 : ℝ) := default
  have hb := IsSmoothCompactSupport.bump b
  obtain ⟨c, hc, h⟩ := exists_dil hb.nice
    (by simpa [fourier_eq_integral_mul_ch, b.eventuallyEq_one.eq_of_nhds] using congrFun hb.fourier 0) ha hε
  refine ⟨_, hb.rescale 0 hc, ?_⟩
  rw [funext (inv_rescale (fun s => b s) 0 hc)]
  simpa using h

theorem exists_narrow (t : ℝ) : ∃ B, ∀ a, Nice a → ∀ ε > 0, ∃ g, IsSmoothCompactSupport g ∧ (∀ᶠ s in 𝓝 t, g s = 1) ∧
    l1 (𝓕⁻ g) = B ∧ l1 (lineConvolution a (𝓕⁻ g) - 𝓕 a t • 𝓕⁻ g) ≤ ε := by
  let b : ContDiffBump (0 : ℝ) := default
  have hb := IsSmoothCompactSupport.bump b
  refine ⟨l1 (𝓕⁻ fun s => (b s : ℂ)), fun a ha ε hε => ?_⟩
  obtain ⟨c, hc, h⟩ := ((tendsto_integral_norm_mul_osc_zero ha hb.nice).eventually_le_const hε).exists_gt
  have e := inv_rescale (fun s => b s) t hc
  generalize (𝓕⁻ fun s => (b s : ℂ)) = E at e h
  refine ⟨_, hb.rescale t hc, ?_, ?_, le_trans ?_ h⟩
  · have : Tendsto (fun s => c⁻¹ * (s - t)) (𝓝 t) (𝓝 0) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
    exact (this.eventually b.eventuallyEq_one).mono fun _ h => by simp [h]
  · rw [← l1_dil E hc]; simp [l1, e]
  rw [fourier_eq_integral_mul_ch]
  refine (l1_lineConvolution_sub ha (hb.rescale t hc).nice (by fun_prop) (by simp)).trans_eq ?_
  congr 1; ext y; congr 1
  rw [osc, ← integral_scale (fun x => ‖E (x - c * y) - E x‖) hc]
  congr 1; ext x
  trans ‖ch (t * x) * ch (-(t * y)) * c * (E (c * x - c * y) - E (c * x))‖
  · rw [e, e, dil, dil, mul_sub, mul_sub, sub_eq_add_neg (t * x), character_add₅]; congr 1; ring
  · simp [abs_of_pos hc]

end GaussianFoundations.Zeros.Formula

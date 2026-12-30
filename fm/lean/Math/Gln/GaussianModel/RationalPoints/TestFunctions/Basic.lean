import Gln.GaussianModel.RationalPoints.TestFunctions.Weights

noncomputable section
namespace GaussianFoundations.Points
open Filter Topology MeasureTheory Set Rules Tests
open scoped ContDiff
variable {Z : Flow} {α : Type*} {l : Filter α} {f g ψ φ : Z → ℝ} {F G : α → Z → ℝ}

namespace Tests.Bounded

protected theorem add (h : Bounded l F) (k : Bounded l G) : Bounded l fun i => F i + G i := fun n =>
  let ⟨A, a⟩ := h n; let ⟨B, b⟩ := k n; ⟨A + B, (a.and b).mono fun _ h => (h.1.add h.2).mono (by simp [add_mul])⟩

theorem nonneg (h : Bounded l F) (n) : ∃ C ≥ (0 : ℝ), ∀ᶠ i in l, Below n (F i) (C • decay) :=
  let ⟨A, a⟩ := h n; ⟨|A|, abs_nonneg A, a.mono fun _ h => h.mono fun x => mul_le_mul_of_nonneg_right (le_abs_self A) (decay_pos x).le⟩

theorem flat (h : Bounded l F) (n) : ∃ C, ∀ᶠ i in l, Below n (F i) fun _ => C :=
  let ⟨A, p, a⟩ := h.nonneg n; ⟨A, a.mono fun _ h => h.mono fun x => mul_le_of_le_one_right p (decay_le_one x)⟩

protected theorem mul (h : Bounded l F) (k : ∀ n, ∃ C, ∀ᶠ i in l, Below n (G i) fun _ => C) : Bounded l fun i => F i * G i := fun n =>
  let ⟨A, a⟩ := h n; let ⟨B, b⟩ := k n
  ⟨2 ^ n * A * B, (a.and b).mono fun _ h => (h.1.mul h.2 zero_le_one (by simp)).mono fun x => le_of_eq (by simp; ring)⟩

protected theorem smul (h : Bounded l F) {c : α → ℝ} {C} (b : ∀ᶠ i in l, |c i| ≤ C) : Bounded l fun i => c i • F i := by
  convert h.mul (G := fun i _ => c i) fun n => ⟨C, b.mono fun i b => (Below.const _).mono fun _ => b⟩ using 2
  exact funext fun _ => mul_comm ..

theorem translate (h : Bounded l F) {y z : α → Z} {r} (b : ∀ᶠ i in l, |Z.pos (y i) + Z.pos (z i)| ≤ r) :
    Bounded l fun i x => F i (y i * x * z i) := fun n =>
  let ⟨A, p, a⟩ := h.nonneg n
  ⟨Real.exp (2 * r) * A, (a.and b).mono fun i h => ((h.1.right (z i)).left (y i)).mono fun x =>
    ((Slowly.decay.smul p).near (x := x) (le_of_eq_of_le (by congr 1; simp; ring) h.2)).trans (mul_assoc ..).ge⟩

protected theorem adj (h : Bounded l F) : Bounded l fun i => Z.adj (F i) := fun n => by
  obtain ⟨A, a⟩ := h n; obtain ⟨C, _, c⟩ := exists_below_exp (Z := Z) n
  refine ⟨C * A, a.mono fun i h => (c (a := -1) (by simp) h.inv).congr (by simp [Flow.adj, Flow.exp, Real.exp_neg]) fun x => le_of_eq ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, ← adj_decay x, Flow.exp, neg_one_mul, Real.exp_neg]; ring

theorem test_lim [l.NeBot] (h : Bounded l F) (t : ∀ z, Tendsto (F · z) l (𝓝 (f z))) : Test f := ⟨fun n => (h n).imp fun _ h => .of_tendsto h t⟩

theorem test (h : Bounded (⊤ : Filter Unit) fun _ => f) : Test f := h.test_lim fun _ => tendsto_const_nhds

theorem exists_converges {U : Ultrafilter α} (b : Tests.Bounded U F) (t : ∀ i, Test (F i)) : ∃ f, Converges U F f := by
  obtain ⟨C, h⟩ := b 0
  choose f _ e using fun z => (isCompact_Icc (a := -(C * decay z)) (b := C * decay z)).ultrafilter_le_nhds' (U.map (F · z))
    (h.mono fun _ h => abs_le.1 (h z))
  exact ⟨f, t, b.test_lim e, b, e⟩

end Tests.Bounded

namespace Test

theorem bounded (h : Test f) : Bounded l fun _ => f := fun n => (h.below n).imp fun _ h => .of_forall fun _ => h

theorem exists_below (h : Test f) (n) : ∃ C ≥ (0 : ℝ), Below n f (C • decay) := (h.below n).imp fun _ h => ⟨by simpa using h.nonneg 1, h⟩

theorem flat (h : Test f) (n) : ∃ C, Below n f fun _ => C := by simpa using (h.bounded (l := (⊤ : Filter Unit))).flat n

@[simp] protected theorem zero : Test (0 : Z → ℝ) := ⟨fun _ => ⟨0, Below.zero.mono (by simp)⟩⟩
protected theorem add (h : Test f) (k : Test g) : Test (f + g) := (h.bounded.add k.bounded).test
protected theorem smul (h : Test f) (c : ℝ) : Test (c • f) := (h.bounded.smul (c := fun _ => c) (.of_forall fun _ => le_rfl)).test
protected theorem neg (h : Test f) : Test (-f) := by simpa using h.smul (-1)
protected theorem sub (h : Test f) (k : Test g) : Test (f - g) := h.add k.neg
theorem mul_flat (h : Test f) (k : ∀ n, ∃ C, Below n g fun _ => C) : Test (f * g) := (h.bounded.mul (G := fun _ => g) (by simpa using k)).test
protected theorem mul (h : Test f) (k : Test g) : Test (f * g) := h.mul_flat k.flat
protected theorem sum {s : Finset α} (h : ∀ i ∈ s, Test (F i)) : Test (∑ i ∈ s, F i) := Finset.sum_induction F Test (fun _ _ => .add) .zero h

theorem translate (h : Test f) (y z : Z) : Test fun x => f (y * x * z) :=
  (h.bounded.translate (y := fun _ => y) (z := fun _ => z) (.of_forall fun _ => le_rfl)).test

protected theorem shift (h : Test f) (z : Z) : Test (Z.shift z f) := by unfold Flow.shift; simpa using h.translate 1 z⁻¹
protected theorem test_leftShift (h : Test f) (z : Z) : Test (Zeros.leftShift₂ z f) := by unfold Zeros.leftShift₂; simpa using h.translate z⁻¹ 1
protected theorem adj (h : Test f) : Test (Z.adj f) := h.bounded.adj.test
protected theorem continuous (h : Test f) : Continuous f := (h.below 1).choose_spec.continuous
theorem rough (h : Test f) : Rough f := ⟨h.continuous.aestronglyMeasurable, h.exists_below 0⟩

theorem conv_bdd (h : Test f) (k : Zeros.IsBdd g) : Test (Zeros.conv f g) := ⟨fun n => by
  obtain ⟨C, p, b⟩ := h.exists_below n
  have i := (k.abs.continuous_mul (continuous_decay.inv₀ fun z => (decay_pos z).ne')).integrable (μ := volume)
  refine ⟨(∫ y, (decay y)⁻¹ * |g y|) * C, b.conv k.1.aestronglyMeasurable h.continuous (fun x => i.mul_const (C * decay x)) (fun x y => ?_)
    fun x => by rw [integral_mul_const, ← mul_assoc]; rfl⟩
  have : decay (x * y⁻¹) ≤ (decay y)⁻¹ * decay x :=
    (le_inv_mul_iff₀' (decay_pos y)).2 (by simpa using Slowly.decay.le (x * y⁻¹) y)
  simp only [Pi.smul_apply, smul_eq_mul]
  grw [this]; exact le_of_eq (by simp; ring)⟩

theorem bdd_conv (h : Test f) (k : Zeros.IsBdd g) : Test (Zeros.conv g f) := by
  have : Test (Zeros.transpose (Zeros.conv (Zeros.transpose f) _)) := (h.adj.conv_bdd k.transpose).adj
  simpa [Zeros.transpose_conv] using this

protected theorem comp (h : Test f) {Φ : ℝ → ℝ} (d : ContDiff ℝ ∞ Φ) (z : Φ 0 = 0) : Test (Φ ∘ f) := by
  obtain ⟨d, d'⟩ := contDiff_infty_iff_deriv.1 d
  have c := d'.continuous
  convert h.mul_flat (g := fun x => ∫ t in Ioc 0 1, deriv Φ (t * f x)) fun n => ?_
  · ext x
    rw [Pi.mul_apply, ← intervalIntegral.integral_of_le zero_le_one]
    simpa [z] using (intervalIntegral.integral_unitInterval_deriv_eq_sub (f := Φ) (f' := deriv Φ) (z₀ := 0) (z₁ := f x)
      (by fun_prop) fun _ _ => (d _).hasDerivAt).symm
  obtain ⟨C, b⟩ := h.flat n; obtain ⟨B, k⟩ := exists_below_comp (Z := Z) d' n C
  exact ⟨_, Below.integral (W := fun _ _ => B) (ae_restrict_of_forall_mem measurableSet_Ioc fun t m => k _ ((b.smul t).mono fun _ =>
    mul_le_of_le_one_left (b.nonneg 1) ((abs_of_pos m.1).trans_le m.2))) (fun x => by fun_prop) fun _ => integrable_const _⟩

theorem comp_pos {φ : ℝ → ℝ} (d : ContDiff ℝ ∞ φ) (k : HasCompactSupport φ) : Test fun z => φ (Z.pos z) :=
  ⟨fun n => (exists_below_compact d k n).imp fun _ h => h.2.mono fun x =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [le_abs_self (Z.pos x), abs_nonneg (Z.pos x)])) h.1⟩

theorem mul_poly (lie : Z.Lie) (h : Test f) {p : Z → ℂ} (m : p ∈ Zeros.polys Z) : Test fun z => f z * (p z).re := h.mul_flat (exists_below_poly lie m)

theorem of_mem (lie : Z.Lie) (h : f ∈ Zeros.flowTestFunctions Z) : Test f := by
  induction h using Zeros.flowTestFunctions.induction with
  | gen φ p d k m => exact (comp_pos d k).mul_poly lie m
  | add _ _ _ _ a b => exact a.add b

protected theorem integrable (h : Test f) : Integrable f := h.rough.integrable
theorem integrable_exp (h : Test f) : Integrable fun z => Z.exp z * f z := h.rough.integrable_exp

theorem integrable_mul (h : Test f) (m : AEStronglyMeasurable g) {C : ℝ} (b : ∀ z, |g z| ≤ C * (1 + Z.exp z)) : Integrable fun z => f z * g z :=
  h.rough.integrable_smul m b

theorem mass_add (h : Test f) (k : Test g) : mass (f + g) = mass f + mass g := integral_add h.integrable k.integrable
theorem mass_sub (h : Test f) (k : Test g) : mass (f - g) = mass f - mass g := integral_sub h.integrable k.integrable

theorem comass_add (h : Test f) (k : Test g) : comass (f + g) = comass f + comass g := by
  simpa [comass, mul_add] using integral_add h.integrable_exp k.integrable_exp

theorem comass_sub (h : Test f) (k : Test g) : comass (f - g) = comass f - comass g := by
  simpa [comass, mul_sub] using integral_sub h.integrable_exp k.integrable_exp

end Test

namespace Smooth
protected theorem profile (h : Smooth ψ) : Profile ψ := h.test.rough.profile h.nonneg
protected theorem continuous (h : Smooth ψ) : Continuous ψ := h.test.continuous
protected theorem isOpen (h : Smooth ψ) : OpenProfile ψ := h.profile.isOpen h.continuous
@[simp] protected theorem zero : Smooth (0 : Z → ℝ) := ⟨.zero, le_rfl⟩
protected theorem add (h : Smooth φ) (k : Smooth ψ) : Smooth (φ + ψ) := ⟨h.1.add k.1, add_nonneg h.2 k.2⟩
protected theorem sub (h : Smooth φ) (k : Smooth ψ) (le : ψ ≤ φ) : Smooth (φ - ψ) := ⟨h.1.sub k.1, sub_nonneg.2 le⟩
protected theorem mul (h : Smooth φ) (k : Smooth ψ) : Smooth (φ * ψ) := ⟨h.1.mul k.1, mul_nonneg h.2 k.2⟩
protected theorem smul (h : Smooth ψ) {c : ℝ} (p : 0 ≤ c) : Smooth (c • ψ) := ⟨h.1.smul c, smul_nonneg p h.2⟩
protected theorem sum {s : Finset α} (h : ∀ i ∈ s, Smooth (F i)) : Smooth (∑ i ∈ s, F i) := Finset.sum_induction F Smooth (fun _ _ => .add) .zero h
protected theorem shift (h : Smooth ψ) (z : Z) : Smooth (Z.shift z ψ) := ⟨h.1.shift z, fun x => h.2 (x * z⁻¹)⟩
protected theorem smooth_leftShift (h : Smooth ψ) (z : Z) : Smooth (Zeros.leftShift₂ z ψ) := ⟨h.1.test_leftShift z, fun x => h.2 (z⁻¹ * x)⟩
protected theorem adj (h : Smooth ψ) : Smooth (Z.adj ψ) := ⟨h.1.adj, Zeros.transpose_nonneg h.2⟩
end Smooth

namespace Converges

protected theorem const (h : Test f) : Converges l (fun _ => f) f := ⟨fun _ => h, h, h.bounded, fun _ => tendsto_const_nhds⟩

protected theorem comp {β : Type*} {l' : Filter β} {u : β → α} (h : Converges l F f) (t : Tendsto u l' l) : Converges l' (fun i => F (u i)) f :=
  ⟨fun _ => h.1 _, h.2, fun n => (h.3 n).imp fun _ => t.eventually, fun z => (h.4 z).comp t⟩

protected theorem add (h : Converges l F f) (k : Converges l G g) : Converges l (fun i => F i + G i) (f + g) :=
  ⟨fun i => (h.1 i).add (k.1 i), h.2.add k.2, h.3.add k.3, fun z => (h.4 z).add (k.4 z)⟩

protected theorem mul (h : Converges l F f) (k : Converges l G g) : Converges l (fun i => F i * G i) (f * g) :=
  ⟨fun i => (h.1 i).mul (k.1 i), h.2.mul k.2, h.3.mul k.3.flat, fun z => (h.4 z).mul (k.4 z)⟩

protected theorem smul (h : Converges l F f) {c : α → ℝ} {a : ℝ} (t : Tendsto c l (𝓝 a)) : Converges l (fun i => c i • F i) (a • f) :=
  ⟨fun i => (h.1 i).smul _, h.2.smul a, h.3.smul (t.abs.eventually_le_const (lt_add_one _)), fun z => t.mul (h.4 z)⟩

protected theorem sub (h : Converges l F f) (k : Converges l G g) : Converges l (fun i => F i - G i) (f - g) := by
  simpa [sub_eq_add_neg] using h.add (k.smul (a := -1) tendsto_const_nhds)

protected theorem sum {β : Type*} {s : Finset β} {F : β → α → Z → ℝ} {f : β → Z → ℝ} (h : ∀ j ∈ s, Converges l (F j) (f j)) :
    Converges l (fun i => ∑ j ∈ s, F j i) (∑ j ∈ s, f j) := by
  induction s using Finset.cons_induction with
  | empty => exact .const .zero
  | cons i s _ ih => simp only [Finset.sum_cons]; exact (h i (by simp)).add (ih fun j m => h j (by simp [m]))

theorem tendsto_apply (h : Converges l F f) {z : α → Z} {u : Z} (t : Tendsto z l (𝓝 u)) : Tendsto (fun i => F i (z i)) l (𝓝 (f u)) := by
  obtain ⟨C, b⟩ := h.3 1
  have s : Tendsto (fun i => size (z i * u⁻¹)) l (𝓝 0) := tendsto_size.comp (by simpa using t.mul_const u⁻¹)
  refine (h.4 u).congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ (by simpa using s.mul_const (C * decay u)))
  filter_upwards [b, s.eventually_le_const one_pos] with i b l
  simpa [Tests.diff, dist_comm (F i u), Real.dist_eq] using (b.2 _ ((abs_pos_le_size _).trans l)).le u

protected theorem shift (h : Converges l F f) {z : α → Z} {u : Z} (t : Tendsto z l (𝓝 u)) :
    Converges l (fun i => Z.shift (z i) (F i)) (Z.shift u f) := by
  refine ⟨fun i => (h.1 i).shift _, h.2.shift u, ?_, fun x => h.tendsto_apply (t.inv.const_mul x)⟩
  unfold Flow.shift
  simpa using h.3.translate (y := 1) (z := fun i => (z i)⁻¹) (r := |Z.pos u| + 1)
    (by simpa using ((Z.continuous_pos.tendsto u).comp t).abs.eventually_le_const (lt_add_one _))

protected theorem adj (h : Converges l F f) : Converges l (fun i => Z.adj (F i)) (Z.adj f) :=
  ⟨fun i => (h.1 i).adj, h.2.adj, h.3.adj, fun _ => (h.4 _).const_mul _⟩

theorem sub_lim (h : Converges l F f) : Converges l (fun i => F i - f) 0 := by simpa using h.sub (.const h.lim)

theorem uniformly (h : Converges l F f) {K : Set Z} (k : IsCompact K) : TendstoUniformlyOn F f l K := by
  refine tendstoLocallyUniformly_iff_forall_isCompact.1 (tendstoLocallyUniformly_iff_forall_tendsto.2 fun x => ?_) K k
  exact (((h.2.continuous.tendsto x).comp tendsto_snd).prodMk_nhds ((h.comp tendsto_fst).tendsto_apply tendsto_snd)).mono_right
    (nhds_le_uniformity _)

theorem exists_weights (h : Converges l F 0) : ∃ (W : α → Z → ℝ) (C : ℝ), (∀ i, Weight (W i) ∧ ∀ z, |F i z| ≤ W i z) ∧
    (∀ᶠ i in l, ∀ z, W i z ≤ C * decay z) ∧ (∀ z, Tendsto (W · z) l (𝓝 0)) ∧ Tendsto (fun i => ∫ z, W i z * (1 + Z.exp z)) l (𝓝 0) := by
  classical
  obtain ⟨C, p, b⟩ := h.3.nonneg 0
  have this (i) : ∃ A ≥ 0, (∀ z, |F i z| ≤ A * decay z) ∧ (Below 0 (F i) (C • decay) → A = C) :=
    if c : Below 0 (F i) (C • decay) then ⟨C, p, c, fun _ => rfl⟩ else (h.1 i).rough.le.imp fun _ h => ⟨h.1, h.2, c.elim⟩
  choose A q a e using this
  let η i := ⨆ z, √(Z.exp z) * |F i z|
  have tail (i z) : √(Z.exp z) * |F i z| ≤ A i * Real.exp (-|Z.pos z|) := by grw [a, mul_left_comm, sqrt_mul_decay]
  have le (i z) : √(Z.exp z) * |F i z| ≤ η i :=
    le_ciSup ⟨A i, forall_mem_range.2 fun z => (tail i z).trans (mul_le_of_le_one_right (q i) (by simp))⟩ z
  have pos (i) : 0 ≤ η i := le_trans (by positivity) (le i 1)
  have t : Tendsto η l (𝓝[≥] 0) := nhdsGE_basis_Icc.tendsto_right_iff.2 fun ε hε => by
    obtain ⟨r, hr⟩ := eventually_atTop.1 ((Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C).eventually_le_const (u := ε) (by simpa))
    filter_upwards [b, Metric.tendstoUniformlyOn_iff.1 (h.uniformly (isCompact_abs_pos_le r)) (ε / Real.exp (r / 2)) (by positivity)] with i b u
    refine ⟨pos i, ciSup_le fun z => (le_total r |Z.pos z|).elim (fun l => (tail i z).trans (e i b ▸ hr _ l)) fun l => ?_⟩
    have : |F i z| ≤ ε / Real.exp (r / 2) := by simpa using (u z l).le
    grw [this, sqrt_exp, le_of_abs_le l, mul_div_cancel₀ _ (Real.exp_pos _).ne']
  refine ⟨fun i => capped (η i) (A i), C, fun i => ⟨weight_capped (pos i) (q i), fun z =>
    le_min ((le_mul_inv_iff₀' (sqrt_exp_pos z)).2 (le i z)) (a i z)⟩, b.mono fun i b z => e i b ▸ min_le_right .., fun z =>
    ((tendsto_capped z p).comp (t.mono_right nhdsWithin_le_nhds)).congr' ?_, ((tendsto_integral_capped (Z := Z) p).comp t).congr' ?_⟩ <;>
    exact b.mono fun i b => by simp [e i b]

theorem tendsto_degrees (h : Converges l F f) : Tendsto (fun i => ∫ z, |F i z - f z| * (1 + Z.exp z)) l (𝓝 0) :=
  let ⟨_, _, w, _, _, t⟩ := h.sub_lim.exists_weights
  have p (z) := (add_pos one_pos (Z.exp_pos z)).le
  squeeze_zero (fun _ => integral_nonneg fun z => mul_nonneg (abs_nonneg _) (p z)) (fun i => integral_mono
    (h.sub_lim.1 i).rough.abs.integrable_degrees (w i).1.rough.integrable_degrees fun z => mul_le_mul_of_nonneg_right ((w i).2 z) (p z)) t

theorem tendsto_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (h : Converges l F f) {g : Z → E} (m : AEStronglyMeasurable g)
    {C : ℝ} (b : ∀ z, ‖g z‖ ≤ C * (1 + Z.exp z)) : Tendsto (fun i => ∫ z, F i z • g z) l (𝓝 (∫ z, f z • g z)) := by
  refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm (fun i => ?_) (by simpa using h.tendsto_degrees.const_mul C))
  rw [← integral_sub ((h.1 i).rough.integrable_smul m b) (h.2.rough.integrable_smul m b), ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((h.sub_lim.1 i).rough.abs.integrable_degrees.const_mul C) (.of_forall fun z => ?_)
  grw [← sub_smul, norm_smul, b, mul_left_comm, Real.norm_eq_abs]

theorem tendsto_mass (h : Converges l F f) : Tendsto (fun i => mass (F i)) l (𝓝 (mass f)) := by
  simpa [mass] using h.tendsto_integral (g := fun _ => (1 : ℝ)) (C := 1) (by fun_prop) fun z => by simp [(Z.exp_pos z).le]

theorem tendsto_comass (h : Converges l F f) : Tendsto (fun i => comass (F i)) l (𝓝 (comass f)) := by simpa using h.adj.tendsto_mass

theorem tendsto_dist₁ (h : Converges l F f) : Tendsto (fun i => Z.dist₁ (F i) f) l (𝓝 0) :=
  squeeze_zero (fun _ => Flow.dist₁_nonneg) (fun i => integral_mono (h.sub_lim.1 i).rough.abs.integrable (h.sub_lim.1 i).rough.abs.integrable_degrees
    fun z => le_mul_of_one_le_right (abs_nonneg _) (by simp [(Z.exp_pos z).le])) h.tendsto_degrees

end Converges
end GaussianFoundations.Points

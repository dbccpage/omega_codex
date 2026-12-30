import Gln.GaussianModel.Foundations.Zeros.ExplicitFormula.FlatEnvelopes

noncomputable section
namespace GaussianFoundations.Zeros.Formula
open MeasureTheory Filter Topology Function Set
open scoped FourierTransform

structure IsContinuousCompactSupport {X : Type*} [TopologicalSpace X] (a : X → ℂ) : Prop where
  continuous : Continuous a
  compact : HasCompactSupport a

section
variable {X : Type*} [TopologicalSpace X] {a b : X → ℂ}

theorem IsContinuousCompactSupport.zero : IsContinuousCompactSupport (0 : X → ℂ) := ⟨continuous_const, .zero⟩
theorem IsContinuousCompactSupport.add (ha : IsContinuousCompactSupport a) (hb : IsContinuousCompactSupport b) : IsContinuousCompactSupport (a + b) := ⟨ha.1.add hb.1, ha.2.add hb.2⟩
theorem IsContinuousCompactSupport.sub (ha : IsContinuousCompactSupport a) (hb : IsContinuousCompactSupport b) : IsContinuousCompactSupport (a - b) := ⟨ha.1.sub hb.1, ha.2.sub hb.2⟩
theorem IsContinuousCompactSupport.smul (ha : IsContinuousCompactSupport a) (z : ℂ) : IsContinuousCompactSupport (z • a) := ⟨ha.1.const_smul z, ha.2.mul_left (f := fun _ => z)⟩

end

variable {a b g : ℝ → ℂ} {p : (ℝ → ℂ) → ℝ} {C M : ℝ} {Z : Set ℝ} {ι : Type*} {l : Filter ι} {φ : ι → ℝ → ℂ}

theorem IsContinuousCompactSupport.nice (ha : IsContinuousCompactSupport a) : Nice a :=
  ⟨ha.1, ha.1.integrable_of_hasCompactSupport ha.2, ha.1.bounded_above_of_compact_support ha.2⟩

protected theorem IsContinuousCompactSupport.lineConvolution (ha : IsContinuousCompactSupport a) (hb : IsContinuousCompactSupport b) : IsContinuousCompactSupport (lineConvolution a b) :=
  ⟨(ha.nice.lineConvolution hb.nice).1, ha.2.convolution (.mul ℂ ℂ) hb.2⟩

structure Semi (D : (ℝ → ℂ) → Prop) (p : (ℝ → ℂ) → ℝ) (C : ℝ) : Prop where
  pos : 0 < C
  nonneg {a : ℝ → ℂ} : D a → 0 ≤ p a
  le_l1 {a : ℝ → ℂ} : D a → p a ≤ C * l1 a
  add {a b : ℝ → ℂ} : D a → D b → p (a + b) ≤ p a + p b
  mul {a b : ℝ → ℂ} : D a → D b → p (lineConvolution a b) ≤ C * l1 a * p b

def sines : Submodule ℂ (ℝ → ℂ) := .span ℂ (range fun t x => ch (t * x))

theorem IsFlat.cc {L r w} (h : IsFlat L r w) (m : a ∈ sines) : IsContinuousCompactSupport fun x => w x * a x := by
  refine ⟨(Complex.continuous_ofReal.comp h.1).mul ?_, (h.2.comp_left (g := Complex.ofReal) rfl).mul_right⟩
  exact Submodule.span_induction (p := fun a _ => Continuous a) (by rintro _ ⟨t, rfl⟩; fun_prop) continuous_const
    (fun _ _ _ _ => .add) (fun c _ _ h => h.const_smul c) m

def Near (p : (ℝ → ℂ) → ℝ) (a : ℝ → ℂ) : Prop := ∀ δ > 0, ∃ F ∈ sines, ∀ᶠ w in flat, p (a - fun x => w x * F x) ≤ δ

theorem fourier_smul' (z : ℂ) (a : ℝ → ℂ) (t : ℝ) : 𝓕 (z • a) t = z * 𝓕 a t := by
  simp only [fourier_eq_integral_mul_ch, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]

theorem Nice.fourier_sub (ha : Nice a) (hb : Nice b) (t : ℝ) : 𝓕 (a - b) t = 𝓕 a t - 𝓕 b t := by
  have i {a} (h : Nice a) : Integrable fun y => a y * ch (-(t * y)) := h.2.mul_bdd (c := 1) (by fun_prop) (by simp)
  simp only [fourier_eq_integral_mul_ch, Pi.sub_apply, sub_mul, integral_sub (i ha) (i hb)]

theorem Nice.fourier_lineConvolution (ha : Nice a) (hb : Nice b) (t : ℝ) : 𝓕 (lineConvolution a b) t = 𝓕 a t * 𝓕 b t :=
  Real.fourier_mul_convolution_eq ha.2 hb.2 t

theorem IsFlat.fourier {L w} (h : IsFlat L 1 w) (t : ℝ) : 𝓕 (fun x => w x * ch (t * x)) t = 1 := by
  simp [fourier_eq_integral_mul_ch, mul_assoc, ← character_add₅, integral_complex_ofReal, h.integral]

theorem Nice.tendsto_flat (ha : Nice a) (t : ℝ) :
    Tendsto (fun w : ℝ → ℝ => l1 (lineConvolution a (fun x => w x * ch (t * x)) - 𝓕 a t • fun x => w x * ch (t * x))) flat (𝓝 0) := by
  have f := eventually_flat 0
  have lim := tendsto_integral_filter_of_dominated_convergence (F := fun (w : ℝ → ℝ) y => ‖a y‖ * osc (fun x => w x) y)
    (f := fun _ => 0) (fun y => ‖a y‖ * (1 + 1))
    (f.mono fun w h => (ha.1.norm.mul (continuous_osc_of_integrable h.integrable.ofReal)).aestronglyMeasurable)
    (f.mono fun w h => .of_forall fun y => by rw [osc_ofReal_eq_integral_abs_sub, Real.norm_of_nonneg (by positivity)]; grw [h.integral_abs_translate_sub_le])
    (ha.2.norm.mul_const _) (.of_forall fun y => by simpa [osc_ofReal_eq_integral_abs_sub] using (Formula.tendsto_flat y).const_mul ‖a y‖)
  rw [integral_zero] at lim
  refine squeeze_zero' (.of_forall fun _ => l1_nonneg _) (f.mono fun w h => ?_) lim
  rw [fourier_eq_integral_mul_ch]
  refine (l1_lineConvolution_sub ha (h.cc (Submodule.subset_span ⟨t, rfl⟩)).nice (by fun_prop) (by simp)).trans_eq ?_
  congr 1; ext y; congr 2; ext x
  trans ‖ch (t * x) * ch (-(t * y)) * (w (x - y) - w x)‖
  · simp only [mul_sub, sub_eq_add_neg (t * x), character_add₅]; congr 1; ring
  · simp

section
variable (h : Semi Nice p C)
include h

theorem Semi.zero : p 0 = 0 := le_antisymm (by simpa using h.le_l1 IsContinuousCompactSupport.zero.nice) (h.nonneg IsContinuousCompactSupport.zero.nice)

theorem Semi.le_add (ha : Nice a) (hb : Nice b) : p a ≤ p b + p (a - b) := by simpa using h.add hb (ha.sub hb)

variable (out : ∀ t ∉ Z, ∃ a, Nice a ∧ 𝓕 a t = 1 ∧ ∀ b, Nice b → p (lineConvolution a b) ≤ 1 / 2 * p b)
include out

theorem Semi.null (hg : IsSmoothCompactSupport g) (hZ : ∀ t ∈ tsupport g, t ∉ Z) : p (𝓕⁻ g) = 0 := by
  refine le_antisymm (hg.partition (Q := fun g => p (𝓕⁻ g) ≤ 0) (by simp [h.zero]) (fun g g' w w' q q' => ?_)
    fun t ht => ?_) (h.nonneg hg.nice)
  · rw [w.inv_add w']; linarith [h.add w.nice w'.nice]
  have hC := h.pos
  obtain ⟨a, ha, a1, small⟩ := out t (hZ t ht)
  obtain ⟨B, hB⟩ := exists_narrow t
  obtain ⟨e, he, e1, -, close⟩ := hB a ha (1 / 4 / C) (by positivity)
  refine ⟨_, e1, fun g w sub => ?_⟩
  rw [a1, one_smul, l1_sub_comm, le_div_iff₀' hC] at close
  have eg : e * g = g := funext fun s => by
    by_cases h0 : g s = 0
    · simp [h0]
    · simp [show e s = 1 from sub (subset_tsupport _ h0)]
  have := h.mul (he.nice.sub (ha.lineConvolution he.nice)) w.nice
  rw [sub_lineConvolution he.nice (ha.lineConvolution he.nice) w.nice, lineConvolution_assoc ha he.nice w.nice, ← he.inv_mul w, eg] at this
  nlinarith [h.le_add w.nice (ha.lineConvolution w.nice), small _ w.nice, h.nonneg w.nice]

theorem Semi.single (hg : IsSmoothCompactSupport g) {t : ℝ} (hZ : ∀ s ∈ tsupport g, s ∈ Z → s = t) :
    ∃ K, ∀ a, Nice a → p (lineConvolution (𝓕⁻ g) a) ≤ K * ‖𝓕 a t‖ := by
  obtain ⟨B, hB⟩ := exists_narrow t
  have hC := h.pos
  have g0 := l1_nonneg (𝓕⁻ g)
  refine ⟨C * l1 (𝓕⁻ g) * B, fun a ha => ?_⟩
  have lim : Tendsto (fun ε => C * (l1 (𝓕⁻ g) * (‖𝓕 a t‖ * B + ε))) (𝓝 0) (𝓝 (C * l1 (𝓕⁻ g) * B * ‖𝓕 a t‖)) :=
    Continuous.tendsto' (by fun_prop) _ _ (by ring)
  refine ge_of_tendsto (lim.mono_left (nhdsWithin_le_nhds (s := Ioi 0))) (eventually_nhdsWithin_of_forall fun ε hε => ?_)
  obtain ⟨e, he, e1, rfl, close⟩ := hB a ha ε hε
  have w := hg.sub (hg.mul he)
  have n : p (𝓕⁻ (g - g * e)) = 0 := h.null out w fun s hs hz => by
    obtain rfl := hZ s (tsupport_mul_subset_left (mul_one_sub g e ▸ hs)) hz
    exact notMem_tsupport_iff_eventuallyEq.2 (e1.mono fun x hx => by simp [hx]) hs
  have h1 := h.mul ha w.nice
  rw [n, mul_zero, lineConvolution_comm] at h1
  have h2 := h.add (w.nice.lineConvolution ha) ((hg.mul he).nice.lineConvolution ha)
  rw [← add_lineConvolution w.nice (hg.mul he).nice ha, ← w.inv_add (hg.mul he), sub_add_cancel, hg.inv_mul he,
    lineConvolution_assoc hg.nice he.nice ha, lineConvolution_comm (𝓕⁻ e)] at h2
  have ae := ha.lineConvolution he.nice
  have h3 := l1_add (he.nice.smul (𝓕 a t)) (ae.sub (he.nice.smul (𝓕 a t)))
  rw [add_sub_cancel, l1_smul] at h3
  grw [h2, h1, zero_add, h.le_l1 (hg.nice.lineConvolution ae), l1_lineConvolution hg.nice ae, h3, close]

theorem Semi.near_nice (hZ : ∀ t, ∀ᶠ s in 𝓝 t, s ∈ Z → s = t) (ha : Nice a) : Near p a := by
  have hC := h.pos
  have win {g} (hg : IsSmoothCompactSupport g) : Near p (lineConvolution (𝓕⁻ g) a) := by
    refine hg.partition (Q := fun g => Near p (lineConvolution (𝓕⁻ g) a)) (fun δ q => ⟨0, zero_mem _, .of_forall fun w => ?_⟩)
      (fun g g' k k' n n' δ q => ?_) fun t _ => ⟨_, hZ t, fun g k sub δ q => ?_⟩
    · refine le_of_eq_of_le (congrArg p ?_) (h.zero.trans_le q.le)
      ext; simp [lineConvolution]
    · obtain ⟨F, m, n⟩ := n _ (half_pos q)
      obtain ⟨F', m', n'⟩ := n' _ (half_pos q)
      refine ⟨_, add_mem m m', ?_⟩
      filter_upwards [n, n', eventually_flat 0] with w n n' f
      refine le_of_eq_of_le (congrArg p ?_) ((h.add ((k.nice.lineConvolution ha).sub (f.cc m).nice) ((k'.nice.lineConvolution ha).sub (f.cc m').nice)).trans (by linarith))
      rw [k.inv_add k', add_lineConvolution k.nice k'.nice ha]; ext; simp only [Pi.add_apply, Pi.sub_apply]; ring
    obtain ⟨K, hK⟩ := h.single out k sub
    have m : (fun x => ch (t * x)) ∈ sines := Submodule.subset_span ⟨t, rfl⟩
    have x := k.nice.lineConvolution ha
    refine ⟨_, sines.smul_mem (𝓕 (lineConvolution (𝓕⁻ g) a) t) m, ?_⟩
    filter_upwards [((x.tendsto_flat t).const_mul C).eventually_le_const (u := δ) (by simpa), eventually_flat 0] with w l f
    have e := (f.cc m).nice
    have u := ha.sub (ha.lineConvolution e)
    have v := (x.lineConvolution e).sub (e.smul (𝓕 (lineConvolution (𝓕⁻ g) a) t))
    have z := hK _ u
    rw [ha.fourier_sub (ha.lineConvolution e), ha.fourier_lineConvolution e, f.fourier, mul_one, sub_self, norm_zero] at z
    refine le_of_eq_of_le (congrArg p ?_) ((h.add (k.nice.lineConvolution u) v).trans (by linarith [h.le_l1 v]))
    rw [lineConvolution_sub ha (ha.lineConvolution e) k.nice, lineConvolution_assoc k.nice ha e]; ext; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  intro δ q
  obtain ⟨g, k, close⟩ := exists_wide ha (div_pos (half_pos q) hC)
  obtain ⟨F, m, n⟩ := win k _ (half_pos q)
  refine ⟨F, m, ?_⟩
  filter_upwards [n, eventually_flat 0] with w n f
  have x := k.nice.lineConvolution ha
  have := h.add (ha.sub x) (x.sub (f.cc m).nice)
  rw [sub_add_sub_cancel] at this
  linarith [h.le_l1 (ha.sub x), (le_div_iff₀' hC).1 close]

end

structure Approx (u : ℕ → ℝ → ℂ) (a : ℝ → ℂ) : Prop where
  nice : Nice a
  cc (n) : IsContinuousCompactSupport (u n)
  lim : Tendsto (fun n => l1 (a - u n)) atTop (𝓝 0)

theorem Nice.approx (ha : Nice a) : ∃ u, Approx u a := by
  choose u hs le hc _ using fun n : ℕ => ha.2.exists_hasCompactSupport_integral_sub_le (ε := 1 / (n + 1)) (by positivity)
  exact ⟨u, ha, fun n => ⟨hc n, hs n⟩, squeeze_zero (fun _ => l1_nonneg _) le tendsto_one_div_add_atTop_nhds_zero_nat⟩

theorem IsContinuousCompactSupport.approx (ha : IsContinuousCompactSupport a) : Approx (fun _ => a) a := ⟨ha.nice, fun _ => ha, by simp⟩

namespace Approx
variable {u v : ℕ → ℝ → ℂ}

theorem tendsto_l1 (h : Approx u a) : Tendsto (fun n => l1 (u n)) atTop (𝓝 (l1 a)) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) h.lim)
  have h1 := l1_add (h.cc n).nice (h.nice.sub (h.cc n).nice)
  have h2 := l1_add h.nice ((h.cc n).nice.sub h.nice)
  rw [add_sub_cancel] at h1 h2
  rw [l1_sub_comm] at h2
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

theorem add (h : Approx u a) (h' : Approx v b) : Approx (fun n => u n + v n) (a + b) :=
  ⟨h.1.add h'.1, fun n => (h.2 n).add (h'.2 n), squeeze_zero (fun _ => l1_nonneg _)
    (fun n => add_sub_add_comm a b _ _ ▸ l1_add (h.1.sub (h.2 n).nice) (h'.1.sub (h'.2 n).nice))
    (by simpa using h.3.add h'.3)⟩

theorem mul (h : Approx u a) (h' : Approx v b) : Approx (fun n => lineConvolution (u n) (v n)) (lineConvolution a b) := by
  have lim := (h.3.mul_const (l1 b)).add (h.tendsto_l1.mul h'.3)
  simp only [zero_mul, mul_zero, add_zero] at lim
  refine ⟨h.1.lineConvolution h'.1, fun n => (h.2 n).lineConvolution (h'.2 n), squeeze_zero (fun _ => l1_nonneg _) (fun n => ?_) lim⟩
  have hu := (h.2 n).nice; have hv := (h'.2 n).nice
  grw [← l1_lineConvolution (h.1.sub hu) h'.1, ← l1_lineConvolution hu (h'.1.sub hv),
    ← l1_add ((h.1.sub hu).lineConvolution h'.1) (hu.lineConvolution (h'.1.sub hv)), sub_lineConvolution h.1 hu h'.1, lineConvolution_sub h'.1 hv hu,
    sub_add_sub_cancel]

end Approx

variable (h : Semi IsContinuousCompactSupport p C)
include h

theorem Semi.le_add_l1 (ha : IsContinuousCompactSupport a) (hb : IsContinuousCompactSupport b) : p a ≤ p b + C * l1 (a - b) := by
  grw [← h.le_l1 (ha.sub hb), ← h.add hb (ha.sub hb), add_sub_cancel]

theorem Semi.extend : ∃ q : (ℝ → ℂ) → ℝ, ∀ {u a}, Approx u a → Tendsto (fun n => p (u n)) atTop (𝓝 (q a)) := by
  refine ⟨fun a => ⨅ b : {b : ℝ → ℂ // IsContinuousCompactSupport b}, p b.1 + C * l1 (a - b.1), fun {u a} hu => ?_⟩
  have hC := h.pos
  have : Nonempty {b : ℝ → ℂ // IsContinuousCompactSupport b} := ⟨⟨0, .zero⟩⟩
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
    (by simpa using hu.lim.const_mul C))
  have low (b : {b : ℝ → ℂ // IsContinuousCompactSupport b}) : p (u n) - C * l1 (a - u n) ≤ p b.1 + C * l1 (a - b.1) := by
    have := l1_add ((hu.2 n).nice.sub hu.1) (hu.1.sub b.2.nice)
    rw [sub_add_sub_cancel, l1_sub_comm _ a] at this
    nlinarith [h.le_add_l1 (hu.2 n) b.2]
  have := ciInf_le ⟨_, forall_mem_range.2 low⟩ ⟨u n, hu.2 n⟩
  exact abs_sub_le_iff.2 ⟨by linarith [le_ciInf low], by linarith⟩

theorem Semi.near (hZ : ∀ t, ∀ᶠ s in 𝓝 t, s ∈ Z → s = t)
    (out : ∀ t ∉ Z, ∃ a : ℝ → ℂ, IsContinuousCompactSupport a ∧ 𝓕 a t = 1 ∧ ∀ b, IsContinuousCompactSupport b → p (lineConvolution a b) ≤ 1 / 2 * p b) (ha : IsContinuousCompactSupport a) : Near p a := by
  obtain ⟨q, lim⟩ := h.extend
  have hC := h.pos
  have eq {a} (ha : IsContinuousCompactSupport a) : p a = q a := tendsto_nhds_unique tendsto_const_nhds (lim ha.approx)
  have hq : Semi Nice q C := by
    refine ⟨hC, fun ha => ?_, fun ha => ?_, fun ha hb => ?_, fun ha hb => ?_⟩ <;> obtain ⟨u, hu⟩ := ha.approx
    · exact ge_of_tendsto' (lim hu) fun n => h.nonneg (hu.2 n)
    · exact le_of_tendsto_of_tendsto' (lim hu) (hu.tendsto_l1.const_mul C) fun n => h.le_l1 (hu.2 n)
    all_goals obtain ⟨v, hv⟩ := hb.approx
    · exact le_of_tendsto_of_tendsto' (lim (hu.add hv)) ((lim hu).add (lim hv)) fun n => h.add (hu.2 n) (hv.2 n)
    · exact le_of_tendsto_of_tendsto' (lim (hu.mul hv)) ((hu.tendsto_l1.const_mul C).mul (lim hv))
        fun n => h.mul (hu.2 n) (hv.2 n)
  have out (t) (ht : t ∉ Z) : ∃ a, Nice a ∧ 𝓕 a t = 1 ∧ ∀ b, Nice b → q (lineConvolution a b) ≤ 1 / 2 * q b := by
    obtain ⟨e, he, one, small⟩ := out t ht
    refine ⟨e, he.nice, one, fun b hb => ?_⟩
    obtain ⟨v, hv⟩ := hb.approx
    exact le_of_tendsto_of_tendsto' (lim (he.approx.mul hv)) ((lim hv).const_mul _) fun n => small _ (hv.2 n)
  intro δ hδ
  obtain ⟨F, m, n⟩ := hq.near_nice out hZ ha.nice δ hδ
  exact ⟨F, m, (n.and (eventually_flat 0)).mono fun w k => (eq (ha.sub (k.2.cc m))).trans_le k.1⟩

end GaussianFoundations.Zeros.Formula

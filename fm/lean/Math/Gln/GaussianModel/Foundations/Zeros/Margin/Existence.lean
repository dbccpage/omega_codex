import Gln.GaussianModel.Foundations.Zeros.Margin.PositiveTrace
import Gln.GaussianModel.Foundations.Zeros.Margin.Complement

noncomputable section
namespace GaussianFoundations.Zeros.Margins
open MeasureTheory Filter Topology
open Complex (I)
open scoped ContDiff Matrix.Norms.Frobenius
variable {Z : Flow} {A B : Z → ℝ} {φ : ℝ → ℝ} {p : Z → ℂ} {τ : (Z → ℝ) → ℝ} {α α' β β' δ C : ℝ}

theorem traceSq_add_le (S : Spectrum Z) (a : A ∈ flowTestFunctions Z) (b : B ∈ flowTestFunctions Z) : traceSq S.τ (A + B) ≤ 2 * (traceSq S.τ A + traceSq S.τ B) := by
  have x := flowTestFunctions.isBdd a
  have y := flowTestFunctions.isBdd b
  have := S.terms_mono (f := (normSq · · (A + B))) (g := fun χ t => 2 * (normSq χ t A + normSq χ t B)) fun χ m t => by
    have := Irr.normSq_nonneg m t (x.add y.neg)
    simp only [Irr.normSq_add m t x y.neg, normSq_neg, conv_neg, trace_neg, Complex.neg_re] at this
    linarith [Irr.normSq_add m t x y]
  linarith [hasSum_le (fun π => (this π).trans_eq (by unfold Spectrum.terms; ring)) (S.hasSum_traceSq (add_mem a b))
    (((S.hasSum_traceSq a).add (S.hasSum_traceSq b)).mul_left 2)]

theorem degrees_add (a : DegreesLe A α α') (b : DegreesLe B β β') : DegreesLe (A + B) (α + β) (α' + β') :=
  ⟨a.1.add b.1, by simpa only [Pi.add_def, mul_add] using a.2.add b.2, (integral_add a.1 b.1).trans_le (add_le_add a.3 b.3),
    by simpa only [comass, Pi.add_apply, mul_add, integral_add a.2 b.2] using add_le_add a.4 b.4⟩

theorem margin_add {S : Spectrum Z} (a : A ∈ flowTestFunctions Z) (b : B ∈ flowTestFunctions Z) (h : Margin S.τ A α α') (k : Margin S.τ B β β') :
    Margin S.τ (A + B) (α + β) (α' + β') := fun η pos => by
  obtain ⟨ι, _, h⟩ := h _ (half_pos pos)
  obtain ⟨κ, _, k⟩ := k _ (half_pos pos)
  refine ⟨ι × κ, inferInstance, fun ε pos => ?_⟩
  obtain ⟨u, M, m, dM, dm, h, x⟩ := h (ε / 4) (by positivity)
  obtain ⟨v, N, n, dN, dn, k, y⟩ := k (ε / 4) (by positivity)
  refine ⟨fun j => u j.1 + v j.2, M + N, m + n, degrees_add dM dN, by simpa using degrees_add dm dn, fun j => ?_,
    fun z => ⟨(_, _), add_le_add (x z).choose_spec (y z).choose_spec⟩⟩
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h j.1
  obtain ⟨k₁, k₂, k₃, k₄⟩ := k j.2
  refine ⟨add_mem h₁ k₁, add_nonneg h₂ k₂, add_le_add h₃ k₃, ?_⟩
  rw [add_add_add_comm]; linarith [traceSq_add_le S (add_mem a h₁) (add_mem b k₁)]

def line (φ : ℝ → ℝ) (p : Z → ℂ) (z : Z) : ℝ := Real.exp (-(1 / 2) * Z.pos z) * φ (Z.pos z) * (p z).re

theorem line_mem (d : ContDiff ℝ ∞ φ) (k : HasCompactSupport φ) (m : p ∈ polys Z) : line φ p ∈ flowTestFunctions Z :=
  flowTestFunctions.mem (φ := fun x => Real.exp (-(1 / 2) * x) * φ x) (by fun_prop) k.mul_left m

theorem hat_line (m : p ∈ polys Z) (σ : URep Z) (t : ℝ) : σ.hat (1 / 2 + t * I) (line φ p) = ft φ t • σ.mean fun z => (p z).re := by
  refine (σ.hat_pos_mul _ (fun x => Real.exp (-(1 / 2) * x) * φ x) (c := fun z => (p z).re) (by simp [polys.real_mul m])).trans ?_
  congr 2 with x
  push_cast; rw [mul_right_comm, ← Complex.exp_add]; ring_nf

def ordinates (S : Spectrum Z) (F : Finset (Z → ℂ)) : Set ℝ := {t | ∃ χ ∈ F, S.m χ t ≠ 0}

theorem sparse (S : Spectrum Z) (F) : Sparse (ordinates S F) :=
  ⟨fun t => ∑ χ ∈ F, S.m χ t, fun t => Finset.sum_nonneg fun χ _ => S.zero_le_m χ t,
    by simpa only [Finset.sum_div] using summable_sum fun χ _ => S.summable χ,
    fun t ⟨_, m, n⟩ => (S.one_le n).trans (Finset.single_le_sum (fun χ _ => S.zero_le_m χ t) m)⟩

theorem ordinates_one (S : Spectrum Z) : ordinates S {1} ⊆ zetaZeros := fun t h =>
  apply_eq_zero_of_analyticOrderNatAt_ne_zero (show zetaOrder t ≠ 0 by simpa [ordinates, S.zeta] using h)

theorem eventually_small (S : Spectrum Z) (m : p ∈ polys Z) {F : Finset (Z → ℂ)}
    (zero : ∀ σ : URep Z, σ.Irreducible → σ.char ∉ F → σ.mean (fun z => (p z).re) = 0) (d : ContDiff ℝ ∞ φ) (k : HasCompactSupport φ)
    {b : ℝ → ℝ} (i : Integrable b) (h : Principal (ordinates S F) fun x => φ x + b x) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ n in atTop, ∀ᶠ T in atTop, traceSq S.τ (line (fun x => φ x + smooth n T b x) p) ≤ ε := by
  classical
  have : Nonempty (URep Z) := ⟨.one Z⟩
  choose! σ irr char using fun χ (m : χ ∈ Irr Z) => m
  let c (χ) := if χ ∈ F then ‖(σ χ).mean fun z => (p z).re‖ ^ 2 else 0
  have q : DependsContinuouslyOn (ordinates S F) fun h => ∑' π, S.terms (fun χ t => ‖h t‖ ^ 2 * c χ) π := by
    refine ⟨by simp [Spectrum.terms], fun {h g} C le lim => S.tendsto_terms
      ⟨⟨F, by simp +contextual [c]⟩, fun ρ => ⟨C ^ 2 * |c ρ.char|, fun n t => ?_⟩⟩ fun χ t n => ?_⟩
    · rw [abs_mul, abs_sq, ← mul_assoc]
      gcongr
      refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (le n t) 2)
      rw [mul_pow]; gcongr; nlinarith [sq_nonneg t]
    by_cases e : χ ∈ F
    · exact ((lim t ⟨χ, e, n⟩).norm.pow 2).mul_const _
    · simp [c, e]
  refine (q.smooth d k i h (add_pos pos pos)).mono fun n h => h.mono fun T h => ?_
  rw [S.traceSq_eq, div_le_iff₀ two_pos, mul_two]
  refine le_of_eq_of_le (tsum_congr (congrFun (S.terms_congr fun χ e t => ?_))) h.le
  have := (σ χ).normSq_eq t (flowTestFunctions.isBdd (line_mem (d.add (contDiff_smooth n T i)) (k.add (compact_smooth n T b)) m))
  rw [char χ e, hat_line m, norm_smul, mul_pow] at this
  rw [this]
  by_cases f : χ ∈ F <;> simp [c, f, zero _ (irr χ e), char χ e]

def degree (δ C : ℝ) (g : ℝ → ℝ) (s : ℝ) : ℝ := ∫ x, Real.exp (s * x) * wt δ C x * g x

theorem degreesLe (d : 0 ≤ δ) (c : 0 ≤ C) {g : ℝ → ℝ} (m : Measurable g) (le : ∀ x, ‖g x‖ ≤ 6)
    (a : degree δ C g (-(1 / 2)) ≤ α) (b : degree δ C g (1 / 2) ≤ α') : DegreesLe (line (Z := Z) (fun x => wt δ C x * g x) 1) α α' := by
  have i (s h) := integrable_comp_pos (Z := Z) ((integrable_wt d c (s := s) h).mul_bdd m.aestronglyMeasurable (.of_forall le))
  have e : line (Z := Z) (fun x => wt δ C x * g x) 1 = fun z => Real.exp (-(1 / 2) * Z.pos z) * wt δ C (Z.pos z) * g (Z.pos z) := by
    ext; simp [line, mul_assoc]
  have f (z) : Z.exp z * Real.exp (-(1 / 2) * Z.pos z) = Real.exp (1 / 2 * Z.pos z) := by rw [Flow.exp, ← Real.exp_add]; ring_nf
  rw [degree, ← integral_comp_pos (Z := Z)] at a b
  rw [e]
  exact ⟨i _ (by norm_num), by simpa only [← mul_assoc, f] using i (1 / 2) (by norm_num), a, by simpa only [comass, ← mul_assoc, f] using b⟩

def notch (N j : ℕ) (x : ℝ) : ℝ := 6 * min 1 (|x - TopologicalSpace.denseSeq ℝ j| + 1 / (N + 1))

theorem notch_mem (N j x) : notch N j x ∈ Set.Icc 0 6 := ⟨by unfold notch; positivity, by simp [notch]⟩

theorem norm_iInf_notch (N x) : ‖⨅ j : Fin (N + 1), notch N j x‖ ≤ 6 := by
  obtain ⟨j, e⟩ := exists_eq_ciInf_of_finite (f := fun j : Fin (N + 1) => notch N j x)
  rw [← e, Real.norm_of_nonneg (notch_mem ..).1]; exact (notch_mem ..).2

theorem measurable_iInf_notch (N) : Measurable fun x => ⨅ j : Fin (N + 1), notch N j x := .iInf fun _ => by unfold notch; fun_prop

theorem tendsto_degree (d : 0 ≤ δ) (c : 0 ≤ C) (s : ℝ) (h : |s| ≤ 1 / 2) :
    Tendsto (fun N => degree δ C (fun x => ⨅ j : Fin (N + 1), notch N j x) s) atTop (𝓝 0) := by
  have lim (x) : Tendsto (fun N => ⨅ j : Fin (N + 1), notch N j x) atTop (𝓝 0) := by
    refine tendsto_order.2 ⟨fun a l => .of_forall fun N => l.trans_le (le_ciInf fun _ => (notch_mem ..).1), fun ε pos => ?_⟩
    have pos : 0 < ε / 12 := by positivity
    obtain ⟨j, near⟩ := (TopologicalSpace.denseRange_denseSeq ℝ).exists_dist_lt x pos
    filter_upwards [eventually_ge_atTop j, tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const pos] with N l small
    grw [ciInf_le (Finite.bddBelow_range _) ⟨j, by omega⟩, notch, min_le_right, ← Real.dist_eq]; linarith
  have i := integrable_wt d c h
  simpa [degree] using tendsto_integral_of_dominated_convergence _ (fun N => i.1.mul (measurable_iInf_notch N).aestronglyMeasurable)
    (i.norm.mul_const 6) (fun N => .of_forall fun x => norm_mul_le_of_le le_rfl (norm_iInf_notch N x)) (.of_forall fun x => (lim x).const_mul _)

theorem margin_line (S : Spectrum Z) (d : ContDiff ℝ ∞ φ) (k : HasCompactSupport φ) (m : p ∈ polys Z) (one : ∀ z, |(p z).re| ≤ 1)
    (pos : 0 < α) : ∃ α', Margin S.τ (line φ p) α α' := by
  obtain ⟨F, zero⟩ := polys.finite (polys.re m)
  obtain ⟨δ, δ₀, small⟩ := exists_pos_mul_lt pos (6 * ∫ x : ℝ, Real.exp (-(1 / 4) * |x|))
  obtain ⟨C, C₀, h⟩ := (sparse S F).complement d k δ₀
  choose a b pa pb h using fun j => h (TopologicalSpace.denseSeq ℝ j)
  have ib (j) : Integrable (b j) := (integrable_add_iff_integrable_right (d.continuous.integrable_of_hasCompactSupport k)).1 (pb j).1
  refine ⟨degree δ C (fun _ => 6) (1 / 2), fun η η₀ => ?_⟩
  obtain ⟨N, μ, ν⟩ := (((tendsto_degree δ₀.le C₀ (-(1 / 2)) (by norm_num)).eventually_le_const η₀).and
    ((tendsto_degree δ₀.le C₀ (1 / 2) (by norm_num)).eventually_le_const η₀)).exists
  refine ⟨Fin (N + 1), inferInstance, fun ε ε₀ => ?_⟩
  replace ε₀ : 0 < ε / 4 := by positivity
  have ea (j) := eventually_small S (one_mem _) (F := {1}) (φ := 0) (fun σ i n => i.mean_one (by simpa using n) 1) contDiff_const .zero
    (pa j).1 (by simpa using ⟨(pa j).1, fun h => (pa j).2 (ordinates_one S h)⟩) ε₀
  obtain ⟨n, large, e⟩ := ((eventually_ge_atTop N).and (eventually_all.2 fun j : Fin (N + 1) =>
    (ea j).and (eventually_small S m zero d k (ib j) (pb j) ε₀))).exists
  obtain ⟨T, e⟩ := (eventually_all.2 fun j => (e j).1.and (e j).2).exists
  have ta (j) := line_mem (contDiff_smooth n T (pa j).1) (compact_smooth ..) (one_mem (polys Z))
  have tb (j) := line_mem (contDiff_smooth n T (ib j)) (compact_smooth ..) m
  have w := wt_nonneg δ₀.le C₀
  let u (j) := line (smooth n T (b j)) p + line (smooth n T (a j)) 1
  have key (j z) : 0 ≤ u j z ∧ u j z ≤ Real.exp (-(1 / 2) * Z.pos z) * (wt δ C (Z.pos z) * notch N j (Z.pos z)) * 1 := by
    simp only [u, line, Pi.add_apply, Pi.one_apply, Complex.one_re, mul_one, mul_assoc, ← mul_add]
    generalize Z.pos z = x
    have x₁ := abs_le.1 (abs_smooth_le (b := b j) n T (pa j).1 (k := (p z).re) (fun x => by grw [abs_mul, one, mul_one, (h j x).1]) x)
    have x₂ := smooth_le n T (pa j).1 (M := notch N j x / 6 * (3 * wt δ C x)) (x := x) (by have := w x; unfold notch; positivity) fun y near => by
      refine (h j y).2.trans (mul_le_mul ?_ ((weight_wt δ₀.le C₀).near (near.trans (by bound))) (w y) (by unfold notch; positivity))
      grw [notch, mul_div_cancel_left₀ _ (by norm_num), abs_sub_le y x, near, ← large, add_comm]
    exact ⟨mul_nonneg (Real.exp_nonneg _) (by linarith), by gcongr; linarith⟩
  refine ⟨(u ·), _, _, degreesLe (g := fun _ => 6) δ₀.le C₀ measurable_const (by simp) ?_ le_rfl,
    degreesLe δ₀.le C₀ (measurable_iInf_notch N) (norm_iInf_notch N) μ ν, fun j => ⟨add_mem (tb j) (ta j), fun z => (key j z).1, fun z => ?_, ?_⟩,
    fun z => (exists_eq_ciInf_of_finite (f := fun j : Fin (N + 1) => notch N j (Z.pos z))).imp fun j e => (key j z).2.trans (by rw [e]; rfl)⟩
  · rw [degree, integral_mul_const]; linarith [integral_wt_le δ₀.le C₀]
  · have := w (Z.pos z)
    refine (key j z).2.trans ?_
    grw [(notch_mem ..).2]; rfl
  have := traceSq_add_le S (add_mem (line_mem d k m) (tb j)) (ta j)
  have sum : line (fun x => φ x + smooth n T (b j) x) p = line φ p + line (smooth n T (b j)) p := by ext; simp only [line, Pi.add_apply]; ring
  specialize e j
  simp only [Pi.zero_apply, zero_add, sum] at e
  simp only [u, ← add_assoc]; linarith

end Margins

open Margins in
theorem Spectrum.hasMargins {Z : Flow} (S : Spectrum Z) : HasMargins S.τ := fun A a => by
  induction a using flowTestFunctions.induction with
  | add A B a b h k =>
    intro α pos
    obtain ⟨_, h⟩ := h _ (half_pos pos)
    obtain ⟨_, k⟩ := k _ (half_pos pos)
    exact ⟨_, add_halves α ▸ margin_add a b h k⟩
  | gen φ p d k m =>
    intro α pos
    obtain ⟨c, h⟩ := polys.bdd m
    obtain ⟨r, r₀, l⟩ := exists_pos_mul_lt one_pos c
    convert margin_line S (φ := fun x => (r * Real.exp (-(1 / 2) * x))⁻¹ * φ x) (by fun_prop (disch := intro; positivity))
      k.mul_left (SMulMemClass.smul_mem (r : ℂ) m)
      (fun z => (Complex.abs_re_le_norm _).trans (by simp [abs_of_pos r₀]; nlinarith [h z])) pos using 4
    simp [line]; field_simp

end GaussianFoundations.Zeros

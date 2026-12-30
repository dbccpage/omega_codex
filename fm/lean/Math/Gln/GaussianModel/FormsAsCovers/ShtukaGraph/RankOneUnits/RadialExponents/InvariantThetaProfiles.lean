import Gln.GaussianModel.FormsAsCovers.FibrePowers.Bands.Dense

namespace FormsAsCovers.Graph.Base
open GaussianFoundations Rules Filter Topology MeasureTheory Real FormsAsCovers.Powers.Bands
open GaussianFoundations.Zeros (flowTestFunctions URep Spectrum flowTestFunctions.compact flowTestFunctions.continuous flowTestFunctions.isBdd)
open Complex (I)

variable {L : Lin} [World L] {Z : GaussianFoundations.Flow} {C : Square L Z} [C.Wide] {S : Spectrum Z} {A θ θ' : Z → ℝ} {M ε : ℝ} {V : Submodule ℝ (Z → ℝ)}

variable (C) in
structure IsQuick (θ : Z → ℝ) : Prop extends IsTheta C θ where
  decay (c) : ∃ M, Bound c M θ

theorem IsQuick.slide (h : IsQuick C θ) (x) : IsQuick C (slide x θ) := ⟨h.1.slide x, fun c => (h.2 c).elim fun _ b => ⟨_, b.slide x⟩⟩

theorem IsQuick.smul (h : IsQuick C θ) (p : 0 ≤ M) : IsQuick C (M • θ) := ⟨h.1.smul p, fun c => (h.2 c).elim fun _ b => ⟨_, b.smul M⟩⟩

theorem IsQuick.add (h : IsQuick C θ) (k : IsQuick C θ') : IsQuick C (θ + θ') := ⟨h.1.add k.1, fun c => ⟨_, (h.2 c).choose_spec.add (k.2 c).choose_spec⟩⟩

section
variable (stable : ∀ x, ∀ B ∈ V, slide x B ∈ V) (closed : IsClosed (V : Set (Z → ℝ)))
include stable

theorem exists_notch_mem (a : A ∈ flowTestFunctions Z) (v : A ∈ V) (k : Curved 0 M A) (s : Finset ℝ) (p : 0 < ε) : ∃ B ∈ flowTestFunctions Z, B ∈ V ∧ Bound 0 ε (B - A) ∧ Curved 0 (M + ε) B ∧
    ∀ (σ : URep Z) (t : ℝ), t ∈ s ∨ σ.hat (1 / 2 + t * I) A = 0 → σ.hat (1 / 2 + t * I) B = 0 := by
  induction s using Finset.cons_induction generalizing ε with
  | empty => exact ⟨A, a, v, fun z => by simp; positivity, fun x l => (k x l).mono (by gcongr; linarith), by simp⟩
  | cons u s _ ih =>
    obtain ⟨B, b, v, near, curveThetaIntegral, zero⟩ := ih (half_pos p)
    obtain ⟨r, inside⟩ := exists_inside (flowTestFunctions.compact b)
    obtain ⟨K, bound⟩ := exists_bound (flowTestFunctions.continuous b) (flowTestFunctions.compact b)
    obtain ⟨x, far, m, period⟩ : ∃ x, 2 * (r + 1) < |x| ∧ ∃ m : ℕ, u * x = m * (2 * π) := by
      obtain rfl | ne := eq_or_ne u 0
      · exact ⟨_, (lt_add_one _).trans_le (le_abs_self _), 0, by simp⟩
      obtain ⟨m, l⟩ := exists_lt_nsmul (show 0 < |2 * π / u| by positivity) (2 * (r + 1))
      exact ⟨m * (2 * π / u), by simpa using l, m, by field_simp⟩
    obtain ⟨n, pos, l₁, l₂⟩ := ((eventually_gt_atTop 0).and (((tendsto_const_div_atTop_nhds_zero_nat K).eventually_le_const (half_pos p)).and
      ((tendsto_const_div_atTop_nhds_zero_nat (M + ε / 2)).eventually_le_const (half_pos p)))).exists
    have w : ∑ j ∈ .range n, slide (j * x) B ∈ flowTestFunctions Z := sum_mem fun _ _ => slide_mem b _
    refine ⟨B + -(n : ℝ)⁻¹ • ∑ j ∈ .range n, slide (j * x) B, add_mem b (Submodule.smul_mem _ _ w),
      add_mem v (V.smul_mem _ (sum_mem fun _ _ => stable _ _ v)), ?_, fun y l => ?_, fun σ t e => ?_⟩
    · rw [add_sub_right_comm]
      exact (near.add ((bound.sum inside (by linarith) n).smul _)).mono (by simp only [abs_neg, abs_inv, Nat.abs_cast, inv_mul_eq_div]; linarith)
    · convert ((curveThetaIntegral y l).add (((curveThetaIntegral y l).sum (inside.spread l) far n).smul (-(n : ℝ)⁻¹))).mono (M' := (M + ε) * y ^ 2) ?_ using 1
      · simp only [map_add, map_smul, map_sum, spread_slide, map_sub, Finset.sum_sub_distrib]; module
      · simp only [abs_neg, abs_inv, Nat.abs_cast, ← mul_assoc, inv_mul_eq_div]; linarith [mul_le_mul_of_nonneg_right l₂ (sq_nonneg y)]
    rw [σ.hat_add _ (flowTestFunctions.isBdd b) (flowTestFunctions.isBdd (Submodule.smul_mem _ _ w)), σ.hat_smul, σ.hat_sum _ fun _ _ => flowTestFunctions.isBdd (slide_mem b _)]
    simp only [hat_slide b]
    rw [Finset.mem_cons, or_assoc] at e
    obtain rfl | e := e
    · have (j : ℕ) : Complex.exp ((t * (j * x) : ℝ) * I) = 1 := by
        rw [mul_left_comm, period, ← Complex.exp_nat_mul_two_pi_mul_I (j * m)]; congr 1; push_cast; ring
      simp only [this, one_smul, Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ, neg_smul, inv_smul_smul₀ (Nat.cast_ne_zero.2 pos.ne' : (n : ℝ) ≠ 0),
        add_neg_cancel]
    · rw [zero σ t e]; simp

variable [Zeros.Riemann] (G : S.Gives C.energy)
include closed G

theorem exists_theta_mem (a : A ∈ flowTestFunctions Z) (v : A ∈ V) (p : 0 < ε) :
    ∃ θ θ', IsQuick C θ ∧ IsQuick C θ' ∧ Bound 0 ε (θ - θ' - A) ∧ θ - θ' ∈ V ∧ ∃ M, Bound 0 M (θ - θ') := by
  classical
  obtain ⟨M, m⟩ := exists_curveThetaIntegral a 0
  obtain ⟨F, few⟩ := Zeros.flowTestFunctions.finite a
  obtain ⟨δ, d, l⟩ := exists_pos_mul_lt (half_pos p) (M + ε / 2)
  obtain ⟨s, h, sum, small, kill⟩ := exists_steps S (insert 1 F) (lt_min one_pos d)
  obtain ⟨one, small⟩ := le_min_iff.1 small
  obtain ⟨B, b, v, near, curveThetaIntegral, zero⟩ := exists_notch_mem stable a v m s (half_pos p)
  obtain ⟨P₀, test, le, plain⟩ : ∃ P ∈ flowTestFunctions Z, |B| ≤ P ∧ ∀ σ : URep Z, σ.Irreducible → σ.char ≠ 1 → ∀ s, σ.hat s P = 0 := by
    obtain ⟨r, inside⟩ := exists_inside (Zeros.flowTestFunctions.compact b)
    obtain ⟨K, k⟩ := (Zeros.flowTestFunctions.compact b).exists_bound_of_continuous (Zeros.flowTestFunctions.continuous b)
    let f : ContDiffBump (0 : ℝ) := ⟨|r| + 1, |r| + 2, by positivity, by linarith⟩
    refine ⟨fun z => f (Z.pos z) * K, Zeros.flowTestFunctions.comp_pos (f.contDiff.mul contDiff_const) f.hasCompactSupport.mul_right, fun z => ?_, fun σ i n s => ?_⟩
    · obtain l | l := lt_or_ge r |Z.pos z|
      · simpa [inside z l] using mul_nonneg f.nonneg ((norm_nonneg _).trans (k z))
      · simpa [f.one_of_mem_closedBall (x := Z.pos z) (by simp [f]; linarith [le_abs_self r])] using k z
    rw [σ.hat_pos_mul s f (c := fun _ => K) fun _ _ => rfl, i.mean_one n, smul_zero]
  obtain ⟨P, test, le', zero'⟩ := exists_comb test ((abs_nonneg B).trans le) s
  replace le := le.trans le'
  have k (σ : URep Z) (t : ℝ) (i : σ.Irreducible) (n : S.m σ.char t ≠ 0) :
      (σ.hat (1 / 2 + t * I) B = 0 ∧ σ.hat (1 / 2 + t * I) P = 0) ∨ ∃ n, cos (t * h n) = 0 := by
    by_cases m : σ.char ∈ insert 1 F
    · refine (em (t ∈ s)).imp (fun e => ⟨zero σ t (.inl e), zero' σ t ((em (σ.char = 1)).imp (fun o => ⟨e, ?_⟩) (plain σ i · _))⟩) (kill _ m t · n)
      rintro rfl; simp [o, S.zeta, Zeros.Riemann.centre] at n
    rw [Finset.mem_insert, not_or] at m
    exact .inl ⟨zero σ t (.inr (few σ i m.2 _)), zero' σ t (.inr (plain σ i m.1 _))⟩
  obtain ⟨θ, u, t⟩ := exists_theta_limit G sum one (add_mem b test) (neg_le_iff_add_nonneg'.1 ((neg_le_abs B).trans le)) fun σ t i n =>
    (k σ t i n).imp_left fun e => by rw [σ.hat_add _ (Zeros.flowTestFunctions.isBdd b) (Zeros.flowTestFunctions.isBdd test), e.1, e.2, add_zero]
  obtain ⟨θ', u', t'⟩ := exists_theta_limit G sum one test ((abs_nonneg B).trans le) fun σ t i n => (k σ t i n).imp_left (·.2)
  obtain ⟨f, -, lim, bound⟩ := exists_limit sum one b
  obtain rfl : f = θ - θ' := funext fun z => tendsto_nhds_unique (lim z) (by simpa using (t z).sub (t' z))
  refine ⟨θ, θ', ⟨u, decay_limit sum one (add_mem b test) t⟩, ⟨u', decay_limit sum one test t'⟩, ?_, closed.mem_of_tendsto (tendsto_pi_nhds.2 lim) (.of_forall fun n =>
    spreads_induction (P := (· ∈ V)) (fun _ _ m => V.smul_mem _ (add_mem (stable _ _ m) (stable _ _ m))) h n v), decay_limit sum one b lim 0⟩
  rw [← sub_add_sub_cancel _ B A]
  exact ((bound curveThetaIntegral 0).add near).mono (by simp; linarith [mul_le_mul_of_nonneg_left small curveThetaIntegral.nonneg])

theorem exists_matched_mem (a : A ∈ flowTestFunctions Z) (v : A ∈ V) (p : 0 < ε) :
    ∃ θ θ', IsQuick C θ ∧ IsQuick C θ' ∧ Matched C θ θ' ∧ Bound 0 ε (θ - θ' - A) ∧ θ - θ' ∈ V := by
  obtain ⟨θ, θ', u, u', near, mem, M, b⟩ := exists_theta_mem stable closed G a v (half_pos p)
  obtain ⟨q, q0, q1, small⟩ : ∃ q > 0, q ≤ 1 ∧ 3 * M * q ≤ ε / 2 :=
    let ⟨δ, d, l⟩ := exists_pos_mul_lt (half_pos p) (3 * M); ⟨min 1 δ, by positivity, by simp, by have := b.nonneg; grw [min_le_right, l]⟩
  have step {θ θ'} (u : IsQuick C θ) (u' : IsQuick C θ') (x) : ∃ φ φ', IsQuick C φ ∧ IsQuick C φ' ∧ φ - φ' = θ - θ' + -q • slide x (θ - θ') ∧
      mass φ' - mass φ = (1 - q * exp (-x / 2)) * (mass θ' - mass θ) ∧ comass φ' - comass φ = (1 - q * (exp (-x / 2) * exp x)) * (comass θ' - comass θ) := by
    have v := (u.slide x).smul q0.le; have v' := (u'.slide x).smul q0.le
    refine ⟨_, _, u.add v', u'.add v, by rw [map_sub]; module, ?_⟩
    simp only [degrees_add u.integrable v'.integrable, degrees_add u'.integrable v.integrable]
    simp only [slide_eq_shift, mass_smul, comass_smul, mass_shift, comass_shift, Z.exp_real]; constructor <;> ring
  obtain ⟨φ, φ', v, v', e, m, -⟩ := step u u' (2 * log q)
  obtain ⟨ψ, ψ', w, w', e', m', n⟩ := step v v' (-(2 * log q))
  rw [show -(2 * log q) / 2 = -log q by ring, exp_neg, exp_log q0, mul_inv_cancel₀ q0.ne', sub_self, zero_mul] at m
  rw [← exp_add, show - -(2 * log q) / 2 + -(2 * log q) = -log q by ring, exp_neg, exp_log q0, mul_inv_cancel₀ q0.ne', sub_self, zero_mul] at n
  rw [m, mul_zero] at m'
  have b₁ := (b.slide (2 * log q)).smul (-q)
  have b₂ := ((near.add b₁).add (((b.add b₁).slide (-(2 * log q))).smul (-q))).mono (M' := ε) (by
    simp only [zero_mul, neg_zero, exp_zero, abs_neg, abs_of_pos q0]; linarith [mul_le_mul_of_nonneg_left q1 (mul_nonneg q0.le b.nonneg)])
  rw [sub_add_eq_add_sub, sub_add_eq_add_sub _ A, ← e, ← e'] at b₂
  have next {B} (m : B ∈ V) x : B + -q • slide x B ∈ V := add_mem m (V.smul_mem _ (stable x _ m))
  exact ⟨ψ, ψ', w, w', ⟨w.1, w'.1, sub_eq_zero.1 m', sub_eq_zero.1 n⟩, b₂, by rw [e', e]; exact next (next mem _) _⟩
end

noncomputable def smear (Φ q : ℝ → ℝ) (θ : Z → ℝ) (z : Z) : ℝ := ∫ t, Φ t * θ (z * Z.real (q t))

noncomputable def stairs (m : ℕ) : SimpleFunc ℝ ℝ := .approxOn id measurable_id .univ 0 trivial m

variable {Φ : ℝ → ℝ} (pos : ∀ t, 0 ≤ Φ t) (int : ∀ c, Integrable fun t => Φ t * exp (c * |t|))
include pos int

theorem matched_simple (h : Matched C θ θ') (q : SimpleFunc ℝ ℝ) : Matched C (smear Φ q θ) (smear Φ q θ') := by
  have i : Integrable Φ := by simpa using int 0
  have e (θ : Z → ℝ) : smear Φ q θ = ∑ x ∈ q.range, ((∫ t, (q ⁻¹' {x}).indicator Φ t) * exp (-x / 2)) • slide (-x) θ := by
    ext z
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, ← integral_mul_const]
    rw [← integral_finsetSum _ fun x _ => (i.indicator (q.measurableSet_fiber x)).mul_const _, smear]
    simp [Set.indicator, slide_apply, ← mul_assoc (exp _), ← exp_add, neg_div]
  rw [e, e]
  induction q.range using Finset.cons_induction with
  | empty => exact ⟨.zero, .zero, rfl, rfl⟩
  | cons x s _ ih =>
    have p : 0 ≤ (∫ t, (q ⁻¹' {x}).indicator Φ t) * exp (-x / 2) := mul_nonneg (integral_nonneg (Set.indicator_nonneg fun t _ => pos t)) (exp_pos _).le
    have a := (h.1.slide (-x)).smul p; have b := (h.2.1.slide (-x)).smul p
    rw [Finset.sum_cons, Finset.sum_cons]
    refine ⟨a.add ih.1, b.add ih.2.1, ?_⟩
    simp only [degrees_add a.integrable ih.1.integrable, degrees_add b.integrable ih.2.1.integrable, ih.2.2]
    simp only [slide_eq_shift, mass_smul, comass_smul, mass_shift, comass_shift, h.2.2, and_self]

omit [C.Wide] in
theorem IsQuick.converges (h : IsQuick C θ) : (∀ z, Integrable fun t => Φ t * θ (z * Z.real t)) ∧ Continuous (smear Φ id θ) ∧ Integrable (smear Φ id θ) (both Z) ∧
    Tendsto (fun m => size (smear Φ id θ - smear Φ (stairs m) θ)) atTop (𝓝 0) := by
  obtain ⟨A, a⟩ := h.2 (5 / 2); obtain ⟨B, b⟩ := h.2 (-3 / 2); obtain ⟨_, k⟩ := exists_size_le Z
  have := a.nonneg; have := b.nonneg; have := h.continuous; have i : Integrable Φ := by simpa using int 0
  have g := (k (M := 1) (A := fun z => exp (-2 * |Z.pos z|)) (by fun_prop) (fun z => by simp; grind) fun z => by simp; grind).1
  have le z {t x} (l : |x| ≤ |t| + |t|) : ‖Φ t * θ (z * Z.real x)‖ ≤ Φ t * exp (4 * |t|) * ((A + B) * exp (-2 * |Z.pos z|)) := by
    rw [norm_mul, norm_of_nonneg (pos t), mul_assoc, mul_left_comm (exp _), ← exp_add]
    refine mul_le_mul_of_nonneg_left ?_ (pos t)
    obtain s | s := le_total (Z.pos z) 0
    · refine (a _).trans ?_; gcongr ?_ * exp ?_; linarith; simp; grind
    · refine (b _).trans ?_; gcongr ?_ * exp ?_; linarith; simp; grind
  have le' z {t x} (l : |x| ≤ |t| + |t|) : ‖Φ t * θ (z * Z.real x)‖ ≤ Φ t * exp (4 * |t|) * (A + B) := by
    have := pos t; grw [le z l, exp_le_one_iff.2 (show -2 * |Z.pos z| ≤ 0 by simp), mul_one]
  have meas {q : ℝ → ℝ} (m : Measurable q) z : AEStronglyMeasurable fun t => Φ t * θ (z * Z.real (q t)) :=
    i.1.mul ((show Continuous fun x => θ (z * Z.real x) by fun_prop).measurable.comp m).aestronglyMeasurable
  have cont {q : ℝ → ℝ} (m : Measurable q) (l : ∀ t, |q t| ≤ |t| + |t|) : Continuous (smear Φ q θ) :=
    continuous_of_dominated (meas m) (fun z => .of_forall fun t => le' z (l t)) ((int 4).mul_const _) (.of_forall fun t => by fun_prop)
  have bound {q : ℝ → ℝ} (l : ∀ t, |q t| ≤ |t| + |t|) z : ‖smear Φ q θ z‖ ≤ (∫ t, Φ t * exp (4 * |t|)) * ((A + B) * exp (-2 * |Z.pos z|)) :=
    (norm_integral_le_of_norm_le ((int 4).mul_const _) (.of_forall fun t => le z (l t))).trans_eq (integral_mul_const ..)
  replace g := (g.const_mul (A + B)).const_mul (∫ t, Φ t * exp (4 * |t|))
  have q m t : |stairs m t| ≤ |t| + |t| := SimpleFunc.norm_approxOn_zero_le measurable_id (s := .univ) trivial t m
  have one t : |id t| ≤ |t| + |(t : ℝ)| := by simp
  refine ⟨fun z => ((int 4).mul_const _).mono' (meas measurable_id z) (.of_forall fun t => le' z (one t)), cont measurable_id one,
    g.mono' (cont measurable_id one).aestronglyMeasurable (.of_forall (bound one)), ?_⟩
  rw [← integral_zero Z ℝ (μ := both Z)]
  refine tendsto_integral_of_dominated_convergence _ (fun m => ((cont measurable_id one).sub (cont (stairs m).measurable (q m))).abs.aestronglyMeasurable) (g.add g)
    (fun m => .of_forall fun z => (abs_abs _).trans_le (norm_sub_le_of_le (bound one z) (bound (q m) z))) (.of_forall fun z => ?_)
  have : Tendsto (fun m => smear Φ (stairs m) θ z) atTop (𝓝 (smear Φ id θ z)) := tendsto_integral_of_dominated_convergence _ (fun m => meas (stairs m).measurable z)
    ((int 4).mul_const _) (fun m => .of_forall fun t => le' z (q m t)) (.of_forall fun t =>
      ((show Continuous fun x => Φ t * θ (z * Z.real x) by fun_prop).tendsto _).comp (SimpleFunc.tendsto_approxOn measurable_id (s := .univ) trivial (by simp)))
  simpa using (this.const_sub (smear Φ id θ z)).abs

theorem matched_smear (a : IsQuick C θ) (b : IsQuick C θ') (h : Matched C θ θ') : Matched C (smear Φ id θ) (smear Φ id θ') := by
  have key {θ} (a : IsQuick C θ) : IsTheta C (smear Φ id θ) ∧ Tendsto (fun m => mass (smear Φ (stairs m) θ)) atTop (𝓝 (mass (smear Φ id θ))) ∧
      Tendsto (fun m => comass (smear Φ (stairs m) θ)) atTop (𝓝 (comass (smear Φ id θ))) := by
    obtain ⟨-, c, i, t⟩ := a.converges pos int
    have k m := (matched_simple pos int ⟨a.1, a.1, rfl, rfl⟩ (stairs m)).1
    refine ⟨⟨fun z => integral_nonneg fun t => mul_nonneg (pos t) (a.nonneg _), c, i, fun ε p => ?_⟩, ?_, ?_⟩
    · obtain ⟨m, l⟩ := (t.eventually_le_const (half_pos p)).exists
      obtain ⟨ψ, f, e, d⟩ := (k m).near _ (half_pos p)
      have := size_add_le (i.sub (k m).integrable) ((k m).integrable.sub (integrable_open f.isOpen))
      rw [sub_add_sub_cancel] at this
      exact ⟨ψ, f, by linarith, by linarith⟩
    all_goals
      refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun m => abs_sub_le_iff.2 ?_) t)
      have x := mass_le_add_size i (k m).integrable; have y := mass_le_add_size (k m).integrable i
      rw [show size (smear Φ (stairs m) θ - smear Φ id θ) = size (smear Φ id θ - smear Φ (stairs m) θ) by simp [size, abs_sub_comm]] at y
      constructor <;> linarith
  have k m := (matched_simple pos int h (stairs m)).2.2
  exact ⟨(key a).1, (key b).1, tendsto_nhds_unique ((key b).2.1.congr (k · |>.1)) (key a).2.1, tendsto_nhds_unique ((key b).2.2.congr (k · |>.2)) (key a).2.2⟩

end FormsAsCovers.Graph.Base

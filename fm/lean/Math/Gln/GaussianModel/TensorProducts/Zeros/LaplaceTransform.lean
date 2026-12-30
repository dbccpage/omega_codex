import Gln.GaussianModel.TensorProducts.Zeros.SharpCut

noncomputable section
namespace GaussianTensorProducts.Zeros
open Filter Topology Asymptotics Real MeasureTheory Set
open GaussianFoundations.HeckeCharacters₂ (primed lap isOpen_re)

variable {F g : ℝ → ℂ} {a : ℕ → ℂ} {A B α : ℝ} {q : ℕ} {s w : ℂ}

def polar : Submodule ℂ (ℂ → ℂ) := .span ℂ (range fun (τ : ℝ) s => (s - (1 + τ * .I))⁻¹)

def continues : Submodule ℂ (ℕ → ℂ) where
  carrier := {a | ∃ H, DifferentiableOn ℂ H {s | 1 / 2 < s.re} ∧ ∃ F ∈ polar, ∀ s : ℂ, 1 < s.re → LSeriesHasSum (primed a) s (H s + F s)}
  zero_mem' := ⟨0, differentiableOn_const _, 0, zero_mem _, fun s _ => by simpa [LSeriesHasSum] using hasSum_zero.congr_fun fun _ => by simp [LSeries.term, primed]⟩
  add_mem' := fun ⟨_, a, _, b, c⟩ ⟨_, a', _, b', c'⟩ => ⟨_, a.add a', _, add_mem b b', fun s l => by
    convert (c s l).add (c' s l) using 1
    exacts [by ext; simp [primed, mul_add, ite_add_ite], add_add_add_comm ..]⟩
  smul_mem' := fun z _ ⟨_, a, _, b, c⟩ => ⟨_, a.const_smul z, _, polar.smul_mem z b, fun s l => by
    convert (c s l).smul z using 1
    exacts [by ext; simp [primed, mul_left_comm], (mul_add ..).symm]⟩

structure Starts (F : ℝ → ℂ) : Prop where
  measurable : Measurable F
  bound : ∃ B, ∀ t, ‖F t‖ ≤ B
  zero : ∃ α, ∀ t < α, F t = 0

theorem Starts.integrable (h : Starts F) {κ} (o : F =O[atTop] fun t => exp (-κ * t)) (l : w.re < κ) : Integrable fun t : ℝ => Complex.exp (w * t) * F t := by
  obtain ⟨m, ⟨B, b⟩, α, z⟩ := h
  have i := (memLp_top_of_bound (μ := volume) m.aestronglyMeasurable B (.of_forall b)).locallyIntegrable le_top
  refine (i.continuous_mul (g := fun t : ℝ => Complex.exp (w * t)) (by fun_prop)).integrable_of_isBigO_atBot_atTop (g := (0 : ℝ → ℝ)) (g' := fun t => exp ((w.re - κ) * t))
    (.of_bound 0 ((eventually_lt_atBot α).mono fun t l => by simp [z t l])) ((integrable_zero ..).integrableAtFilter _) ?_
    ⟨_, Ioi_mem_atTop 0, integrableOn_exp_mul_Ioi (sub_neg.2 l) 0⟩
  exact ((isBigO_of_le (g := fun t => exp (w.re * t)) _ (by simp [Complex.norm_exp])).mul o).congr_right fun t => by rw [← exp_add]; ring_nf

theorem Starts.integrable_left (h : Starts F) (l : w.re < 0) : Integrable fun t : ℝ => Complex.exp (w * t) * F t :=
  h.bound.elim fun B b => h.integrable (.of_bound B (.of_forall (by simpa))) l

theorem Starts.differentiableOn (h : Starts F) (o : F ∈ small) : DifferentiableOn ℂ (fun s => lap F (1 - s)) {s | 1 / 2 < s.re} := by
  suffices ∀ w : ℂ, w.re < 1 / 2 → DifferentiableAt ℂ (lap F) w from fun s l =>
    ((this (1 - s) (by simp at l ⊢; linarith)).comp s (by fun_prop)).differentiableWithinAt
  have i (w : ℂ) (l : w.re < 1 / 2) := let ⟨κ, a, b⟩ := exists_between (max_lt one_half_pos l); h.integrable (o κ ⟨(max_lt_iff.1 a).1, b⟩) (max_lt_iff.1 a).2
  intro w l
  obtain ⟨ε, pos, e⟩ := exists_pos_mul_lt (sub_pos.2 l) 2
  have := h.measurable
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun w (t : ℝ) => Complex.exp (w * t) * F t) (Metric.ball_mem_nhds w pos)
    (.of_forall fun _ => by fun_prop) (i w l) (F' := fun w t => Complex.exp (w * t) * t * F t) (by fun_prop) (.of_forall fun t z m => ?_)
    (((i (w + 2 * ε) (by simp; linarith)).norm.add (i (w - 2 * ε) (by simp; linarith)).norm).div_const ε)
    (.of_forall fun t z _ => (hasDerivAt_mul_const _).cexp.mul_const _)).2.differentiableAt
  have : z.re * t ≤ w.re * t + ε * |t| := by
    have := (le_abs_self _).trans ((abs_mul _ t).trans_le (mul_le_mul_of_nonneg_right ((Complex.abs_re_le_norm _).trans (mem_ball_iff_norm.1 m).le) (abs_nonneg t)))
    rw [Complex.sub_re] at this; linarith
  simp only [Pi.add_apply, norm_mul, Complex.norm_exp, Complex.re_mul_ofReal, Complex.norm_real, norm_eq_abs]
  rw [le_div_iff₀ pos, ← add_mul, mul_right_comm, mul_assoc _ |t|]
  gcongr
  grw [this, show |t| * ε ≤ exp (|t| * ε) by linarith [add_one_le_exp (|t| * ε)], ← exp_add]
  obtain e | e := abs_choice t
  exacts [le_add_of_le_of_nonneg (by simp [e]; linarith) (exp_pos _).le, le_add_of_nonneg_of_le (exp_pos _).le (by simp [e]; linarith)]

theorem Starts.smoothed (h : Starts g) (l : ∀ p, ‖a p‖ ≤ A) : Starts (smoothed a g) := by
  obtain ⟨m, ⟨B, b⟩, α, z⟩ := h
  exact ⟨.mul (by fun_prop) (.tsum fun _ => by fun_prop), ⟨_, norm_smoothed_le_const l b z⟩, α, fun t l => by
    simp [Zeros.smoothed, fun m : ℕ => z (t - log m) (by linarith [log_natCast_nonneg m])]⟩

theorem starts_step : Starts (step 0 ·) :=
  ⟨Complex.measurable_ofReal.comp (.ite measurableSet_Ici measurable_const measurable_const), ⟨1, fun u => by unfold step; split_ifs <;> simp⟩, 0, fun u h => by simp [step, h]⟩

theorem summable_primed (l : ∀ p, ‖a p‖ ≤ A) (h : 1 < s.re) : LSeriesSummable (primed a) s :=
  (LSeriesSummable_logMul_of_lt_re ((LSeries.abscissaOfAbsConv_le_of_le_const ⟨A, fun p _ => l p⟩).trans_lt (mod_cast h))).norm.of_norm_bounded fun m =>
    LSeries.norm_term_le s (by unfold primed; split_ifs <;> simp [mul_nonneg])

theorem lap_smoothed (k : Starts g) (l : ∀ p, ‖a p‖ ≤ A) (h : 1 < s.re) : lap (smoothed a g) (1 - s) = LSeries (primed a) s * lap g (-s) := by
  have e (m : ℕ) : primed a m * Complex.exp (- -s * (-log m : ℝ)) = LSeries.term (primed a) s m := by
    obtain rfl | z := eq_or_ne m 0; · simp [primed]
    simp [z, Complex.cpow_def_of_ne_zero, Complex.exp_neg, div_eq_mul_inv, mul_comm s]
  have := GaussianFoundations.HeckeCharacters₂.hasSum_lap (k.integrable_left (w := -s) (by simp; linarith)) ((summable_primed l h).congr fun m => (e m).symm)
  simp only [e] at this
  refine .trans (integral_congr_ae (.of_forall fun t => ?_)) this
  simp only [smoothed, ← mul_assoc, Complex.ofReal_exp, ← Complex.exp_add, sub_eq_add_neg]; push_cast; ring_nf

theorem laplace_step_mul_tone (τ) (h : w.re < 0) : lap (fun t => step 0 t * exponentialCharacter₂ τ t) w = (-w - τ * .I)⁻¹ := by
  have := integral_exp_mul_complex_Ioi (a := w + τ * .I) (by simpa) 0
  rw [← integral_Ici_eq_integral_Ioi, ← integral_indicator measurableSet_Ici] at this
  refine .trans (integral_congr_ae (.of_forall fun t => ?_)) (this.trans (by rw [← neg_add', inv_neg]; simp [neg_div]))
  by_cases c : 0 ≤ t <;> simp [step, c, exponentialCharacter₂, add_mul, Complex.exp_add, mul_right_comm]

theorem lap_sums (l : ∀ p, ‖a p‖ ≤ A) (h : 1 < s.re) : LSeries (primed a) s = s * lap (sums a) (1 - s) := by
  rw [sums_eq, lap_smoothed starts_step l h, show lap _ (-s) = s⁻¹ by simpa using laplace_step_mul_tone 0 (w := -s) (by simp; linarith)]
  field_simp [Complex.ne_zero_of_one_lt_re h]

theorem Starts.add_mul (h : Starts F) (k : Starts g) (c : ℂ) : Starts fun t => F t + c * g t :=
  let ⟨m, ⟨_, b⟩, α, z⟩ := h; let ⟨m', ⟨_, b'⟩, β, z'⟩ := k
  ⟨by fun_prop, ⟨_, fun t => norm_add_le_of_le (b t) (norm_mul_le_of_le le_rfl (b' t))⟩, min α β, by simp +contextual [z, z']⟩

theorem starts_zero : Starts fun _ => 0 := ⟨by fun_prop, ⟨0, by simp⟩, by simp⟩

theorem continues_of_regular (l : ∀ p, ‖a p‖ ≤ A) (h : a ∈ regular) : a ∈ continues := by
  obtain ⟨u, m, e, sm, eq⟩ := Submodule.mem_sup.1 h
  have : Starts (fun t => step 0 t * u t) ∧ ∃ c, ∃ F ∈ polar, ∀ s : ℂ, 1 < s.re → s * lap (fun t => step 0 t * u t) (1 - s) = c + F s := by
    clear eq
    induction m using Submodule.span_induction with
    | zero => exact ⟨by simpa using starts_zero, 0, 0, by simp [lap]⟩
    | mem _ k =>
      obtain ⟨τ, rfl⟩ := k
      refine ⟨⟨starts_step.1.mul (by fun_prop), by simpa using starts_step.2, 0, by simp +contextual [step]⟩, 1, _,
        polar.smul_mem (1 + τ * .I) (Submodule.subset_span ⟨τ, rfl⟩), fun s h => ?_⟩
      have : s - (1 + τ * .I) ≠ 0 := Complex.ne_zero_of_re_pos (by simpa)
      rw [laplace_step_mul_tone τ (by simpa), neg_sub, sub_sub, Pi.smul_apply, smul_eq_mul]; field_simp; ring
    | add u v _ _ x y =>
      obtain ⟨⟨x, c, F, f, e⟩, y, c', F', f', e'⟩ := And.intro x y
      refine ⟨by simpa [mul_add] using x.add_mul y 1, c + c', _, add_mem f f', fun s h => ?_⟩
      simp only [Pi.add_apply, lap, mul_add]
      rw [integral_add (x.integrable_left (by simpa)) (y.integrable_left (by simpa)), mul_add]; exact (congrArg₂ (· + ·) (e s h) (e' s h)).trans (by ring)
    | smul z u _ x =>
      obtain ⟨x, c, F, f, e⟩ := x
      refine ⟨by simpa [mul_left_comm] using starts_zero.add_mul x z, z * c, _, polar.smul_mem z f, fun s h => ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, ← mul_add, ← e s h, lap, mul_left_comm _ z, integral_const_mul]
  obtain ⟨st, c, F, f, val⟩ := this
  have all : Starts (sums a) := sums_eq ▸ starts_step.smoothed l
  have d := (all.add_mul st (-1)).differentiableOn fun κ k => (sm κ k).congr' ((eventually_ge_atTop 0).mono fun t p => by simp [← eq, step, p]) .rfl
  refine ⟨_, (differentiableOn_id.mul d).add_const c, F, f, fun s h => (summable_primed l h).hasSum_iff.2 ((lap_sums l h).trans ?_)⟩
  rw [add_assoc, ← val s h]
  simp only [Pi.mul_apply, id, lap, neg_one_mul, ← sub_eq_add_neg, mul_sub (Complex.exp _)]
  rw [integral_sub (all.integrable_left (by simpa)) (st.integrable_left (by simpa))]; ring

theorem continues_congr {a b : Statement.Primes → ℂ} (h : a ∘ place ∈ continues) (e : a =ᶠ[cofinite] b) : b ∘ place ∈ continues :=
  let ⟨_, l⟩ := (tendsto_const_nhds.congr' e.sub_eq.symm).norm.bddAbove_range_of_cofinite
  (Submodule.sub_mem_iff_right _ h).1 (continues_of_regular (fun p => l ⟨place p, rfl⟩) (regular_sub e))

theorem exists_norm_series_le (l : ∀ p, ‖a p‖ ≤ A) : ∃ C, ∀ s : ℂ, 1 < s.re → (s.re - 1) * ‖LSeries (primed a) s‖ ≤ C * ‖s‖ := by
  obtain ⟨C, b⟩ := (starts_step.smoothed l).bound
  refine ⟨C, fun s h => ?_⟩
  have := sub_pos.2 h
  grw [lap_sums l h, norm_mul, sums_eq, lap, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ici 0), integral_Ici_eq_integral_Ioi,
    norm_integral_le_of_norm_le ((integrableOn_exp_mul_Ioi (sub_neg.2 h) 0).mul_const C) (.of_forall fun t => norm_mul_le_of_le (by simp [Complex.norm_exp]) (b t)),
    integral_mul_const, integral_exp_mul_Ioi (sub_neg.2 h), mul_zero, exp_zero, ← neg_sub s.re]
  · apply le_of_eq; field_simp
  exact fun t o => by simp [smoothed, step, fun m : ℕ => ((not_le.1 o).trans_le (log_natCast_nonneg m)).not_ge]

theorem exists_glue {J : Type} {F Q : J → ℂ → ℂ} {D : ℂ → ℂ} (f : ∀ j, DifferentiableOn ℂ (F j) {s | 1 / 2 < s.re}) (q : ∀ j, DifferentiableOn ℂ (Q j) {s | 1 / 2 < s.re})
    (e : ∀ j, ∀ s : ℂ, 1 < s.re → F j s = Q j s * D s) : ∃ G : ℂ → ℂ, ∀ j, ∀ s : ℂ, 1 / 2 < s.re → Q j s ≠ 0 → G s = F j s / Q j s := by
  suffices ∀ s : ℂ, ∃ x, ∀ j, 1 / 2 < s.re → Q j s ≠ 0 → x = F j s / Q j s by choose G h using this; exact ⟨G, fun j s => h s j⟩
  intro s
  by_cases! h : ∃ i, Q i s ≠ 0; swap; · simp [h]
  obtain ⟨i, h⟩ := h
  refine ⟨F i s / Q i s, fun j l k => (div_eq_div_iff h k).2 ?_⟩
  have d (i j) := ((f i).mul (q j)).analyticOnNhd (isOpen_re _)
  refine (d i j).eqOn_of_preconnected_of_eventuallyEq (d j i) (convex_halfSpace_re_gt _).isPreconnected (z₀ := 2) (by norm_num) ?_ l
  filter_upwards [(isOpen_re 1).mem_nhds (x := 2) (by simp)] with s l
  simp only [Pi.mul_apply, e _ s l]; ring

theorem exists_residue {G : ℂ → ℂ} (m : MeromorphicAt G s) (b : ∀ᶠ x : ℝ in 𝓝[>] 0, x * ‖G (s + x)‖ ≤ B) :
    ∃ c h, AnalyticAt ℂ h s ∧ ∀ᶠ z in 𝓝[≠] s, G z = h z + c * (z - s)⁻¹ := by
  have ray : Tendsto (fun x : ℝ => s + x) (𝓝[>] 0) (𝓝[≠] s) :=
    (Continuous.tendsto' (by fun_prop) _ _ (by simp)).inf (tendsto_principal_principal.2 fun x h => by simpa using h.out.ne')
  obtain ⟨h, ⟨_, d⟩, e⟩ := (MeromorphicAt.meromorphicOrderAt_nonneg_iff (f := fun z => (z - s) * G z) (x := s) (by fun_prop)).1 <| not_lt.1 fun n => by
    obtain ⟨x, u, v, pos⟩ := (b.and ((((tendsto_norm_cobounded_atTop.comp (tendsto_cobounded_of_meromorphicOrderAt_neg n)).comp ray).eventually_gt_atTop B).and
      self_mem_nhdsWithin)).exists
    simp [abs_of_pos pos, u.not_gt] at v
  refine ⟨h s, _, ⟨_, d.has_fpower_series_dslope_fslope⟩, ?_⟩
  filter_upwards [e, self_mem_nhdsWithin] with z e ne
  rw [dslope_of_ne _ ne, slope_def_field, ← e]; field_simp [sub_ne_zero.2 ne]; ring

theorem continues_of_poles (l : ∀ p, ‖a p‖ ≤ A) {G : ℂ → ℂ} {T : Finset ℂ} (line : ∀ s ∈ T, s.re = 1 ∧ MeromorphicAt G s)
    (d : ∀ s ∉ T, 1 / 2 < s.re → AnalyticAt ℂ G s) (e : ∀ s : ℂ, 1 < s.re → G s = LSeries (primed a) s) : a ∈ continues := by
  obtain ⟨C, b⟩ := exists_norm_series_le l
  choose! c h an near using fun s m => exists_residue (line s m).2 (B := C * ‖s‖ + 1) <| by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ((Continuous.tendsto' (f := fun x : ℝ => C * ‖s + x‖) (by fun_prop) 0 _ (by simp)).eventually_le_const (lt_add_one (C * ‖s‖)))] with x pos le
    have : 1 < (s + x).re := by simpa [(line s m).1]
    simpa [e _ this, (line s m).1] using (b _ this).trans le
  have pole {S : Finset ℂ} {s} (o : s ∉ S) : AnalyticAt ℂ (fun z => ∑ t ∈ S, c t * (z - t)⁻¹) s :=
    S.analyticAt_fun_sum fun t m => analyticAt_const.mul ((analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.2 (ne_of_mem_of_not_mem m o).symm))
  let H (z) := G z - ∑ t ∈ T, c t * (z - t)⁻¹
  have (s : ℂ) (l : 1 / 2 < s.re) : ∃ k, AnalyticAt ℂ k s ∧ H =ᶠ[𝓝[≠] s] k := by
    by_cases m : s ∈ T; swap; · exact ⟨H, (d s m l).sub (pole m), .rfl⟩
    exact ⟨_, (an s m).sub (pole (T.notMem_erase s)), (near s m).mono fun z e => by simp [H, e, m]; ring⟩
  have m : MeromorphicOn H {s | 1 / 2 < s.re} := fun s l => let ⟨_, a, b⟩ := this s l; a.meromorphicAt.congr b.symm
  refine ⟨toMeromorphicNFOn H {s | 1 / 2 < s.re}, fun s l => ?_, ∑ t ∈ T, c t • fun z => (z - t)⁻¹,
    sum_mem fun t m => polar.smul_mem _ (Submodule.subset_span ⟨t.im, by simp [Complex.ext_iff, (line t m).1, funext_iff]⟩), fun s k => ?_⟩
  · refine ((meromorphicNFOn_toMeromorphicNFOn H _ l).meromorphicOrderAt_nonneg_iff_analyticAt.1 ?_).differentiableWithinAt
    rw [meromorphicOrderAt_toMeromorphicNFOn m l]; exact (m s l).meromorphicOrderAt_nonneg_iff.2 (this s l)
  have o : s ∉ T := fun m => k.ne' (line s m).1
  have half := one_half_lt_one.trans k
  rw [toMeromorphicNFOn_eq_toMeromorphicNFAt m half, toMeromorphicNFAt_eq_self.2 (AnalyticAt.meromorphicNFAt (f := H) ((d s o half).sub (pole o)))]
  simpa [H, e s k] using (summable_primed l k).LSeriesHasSum

namespace Datum
variable (D : Datum q)

def symbol (s : ℂ) : ℂ := (D.poly D.dense).eval (Complex.exp ((s - 1 / 2) * log q)) * (D.poly D.sparse).eval (Complex.exp ((s - 1 / 2) * log q))⁻¹

theorem symbol_eq : D.symbol s = ∑ x, D.weight x * Complex.exp (-(1 - s) * D.gap x) := by
  simp only [symbol, poly, Polynomial.eval_finsetSum, Polynomial.eval_monomial, Finset.sum_range, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mul_mul_mul_comm, weight, mul_assoc (_ * _)]
  simp only [← Complex.exp_neg, ← Complex.exp_nat_mul, Complex.ofReal_exp, ← Complex.exp_add, gap]; push_cast; ring_nf

theorem starts_kernel (y) : Starts fun u => D.kernel u * exponentialCharacter₂ y u :=
  have := D.kernel_smooth.continuous; let ⟨r, _, rad⟩ := D.kernel_compact.exists_pos_le_norm
  ⟨by fun_prop, by simpa using D.kernel_compact.exists_bound_of_continuous this, -r, fun u l => by simp [rad u (by rw [norm_eq_abs]; grind)]⟩

theorem exists_frequency (s) : ∃ y, lap (fun u => D.kernel u * exponentialCharacter₂ y u) (-s) ≠ 0 := by
  by_contra! h
  have c : Continuous fun u : ℝ => Complex.exp (-s * u) * D.kernel u := .mul (by fun_prop) D.kernel_smooth.continuous
  have z : FourierTransform.fourier (fun u : ℝ => Complex.exp (-s * u) * D.kernel u) = 0 := funext fun ξ => by
    refine (fourier_real_eq_integral_exp_smul ..).trans (.trans (integral_congr_ae (.of_forall fun u => ?_)) (h (-2 * π * ξ)))
    simp only [exponentialCharacter₂, smul_eq_mul]; ring_nf
  have := congrFun (c.fourierInv_fourier_eq (c.integrable_of_hasCompactSupport D.kernel_compact.mul_left) (z ▸ integrable_zero ..)) 0
  rw [z] at this
  simp [fourierInv_eq, D.kernel_zero.symm] at this

theorem exists_transform (l : ∀ p, ‖a p‖ ≤ A) (H : ∀ ε > 0, ∀ y θ θ', ∀ᶠ t in atTop, D.Small a (exp (ε * t)) t y θ θ') (y) :
    ∃ F, DifferentiableOn ℂ F {s | 1 / 2 < s.re} ∧ ∀ s : ℂ, 1 < s.re → F s = D.symbol s * lap (fun u => D.kernel u * exponentialCharacter₂ y u) (-s) * LSeries (primed a) s := by
  have st (h) : Starts fun t => smoothed a (fun u => D.kernel u * exponentialCharacter₂ y u) (t + h) :=
    let ⟨m, ⟨B, b⟩, α, z⟩ := (D.starts_kernel y).smoothed l; ⟨by fun_prop, ⟨B, fun _ => b _⟩, α - h, fun t l => z _ (by linarith)⟩
  refine ⟨_, Starts.differentiableOn (F := D.both (smoothed a fun u => D.kernel u * exponentialCharacter₂ y u)) ?_ fun κ k => ?_, fun s h => ?_⟩
  · rw [funext (D.both_apply _)]
    induction (Finset.univ : Finset (Fin D.d × Fin D.d)) using Finset.induction with
    | empty => exact starts_zero
    | insert x S o ih => simpa only [Finset.sum_insert o, add_comm (D.weight x * _)] using ih.add_mul (st (D.gap x)) (D.weight x)
  · obtain ⟨C, b⟩ := D.exists_bound
    refine .of_bound C ?_
    have f := finite_range exists_waves.choose
    filter_upwards [b, f.eventually_all.2 fun θ _ => f.eventually_all.2 fun θ' _ => H _ (sub_pos.2 k.2) y θ θ'] with t b h
    exact (b _ _ _ h).trans_eq (by rw [norm_eq_abs, abs_exp, mul_assoc, ← exp_add]; ring_nf)
  rw [mul_assoc, mul_comm (lap _ _), ← lap_smoothed (D.starts_kernel y) l h, symbol_eq, Finset.sum_mul]
  simp only [mul_assoc, ← GaussianFoundations.HeckeCharacters₂.lap_add]
  simp only [lap, both_apply, Finset.mul_sum, mul_left_comm (Complex.exp _), ← integral_const_mul]
  exact integral_finsetSum _ fun x _ => ((st _).integrable_left (by simpa)).const_mul _

theorem root_of_symbol (p : q.Prime) : ∃ Z : Set ℂ, Z.Finite ∧ ∀ s : ℂ, 1 / 2 < s.re → D.symbol s = 0 → s.re = 1 ∧ Complex.exp ((s - 1 / 2) * log q) ∈ Z := by
  obtain ⟨x, y⟩ := D.isRecurrence p.ne_zero
  refine ⟨_, (Polynomial.finite_setOfPred_isRoot x.ne_zero).union (Polynomial.finite_setOfPred_isRoot y.ne_zero).inv, fun s l z => ⟨?_, mul_eq_zero.1 z⟩⟩
  have pos := log_pos (Nat.one_lt_cast.2 p.one_lt)
  have := (mul_eq_zero.1 z).imp (x _) (y _)
  simp only [norm_inv, Complex.norm_exp, ← exp_neg, exp_eq_exp, Complex.re_mul_ofReal, show (s - 1 / 2).re = s.re - 1 / 2 by simp] at this
  obtain (e | e) | e | e := this <;> nlinarith

end Datum

theorem continues_of_weak (l : ∀ p, ‖a p‖ ≤ A) (h : {q : ℕ | q.Prime ∧ Weak a q}.Nontrivial) : a ∈ continues := by
  let J := {q : ℕ // q.Prime ∧ Weak a q}
  choose D H using fun q : J => q.2.2
  choose F d e using fun j : J × ℝ => (D j.1).exists_transform l (H _) j.2
  let Q (j : J × ℝ) (s) := (D j.1).symbol s * lap (fun u => (D j.1).kernel u * exponentialCharacter₂ j.2 u) (-s)
  have dq (j) : DifferentiableOn ℂ (Q j) {s | 1 / 2 < s.re} := by
    refine .fun_mul (by simp only [funext fun s => (D j.1).symbol_eq (s := s)]; fun_prop) ?_
    obtain ⟨r, _, rad⟩ := (D j.1).kernel_compact.exists_pos_le_norm
    have := ((D j.1).starts_kernel j.2).differentiableOn fun κ _ => .of_bound 0 ((eventually_ge_atTop r).mono fun t l => by simp [rad t (l.trans (le_abs_self t))])
    exact (this.comp (differentiableOn_id.add_const 1) fun s (l : 1 / 2 < s.re) => l.trans (lt_add_one _)).congr (by simp)
  obtain ⟨G, val⟩ := exists_glue d dq e
  have an {F : ℂ → ℂ} (d : DifferentiableOn ℂ F {s | 1 / 2 < s.re}) := d.analyticOnNhd (isOpen_re _)
  have good (q s) (n : (D q).symbol s ≠ 0) : ∃ j, Q j s ≠ 0 := let ⟨y, h⟩ := (D q).exists_frequency s; ⟨(q, y), mul_ne_zero n h⟩
  obtain ⟨p, q, ne⟩ : Nontrivial J := h.coe_sort
  choose Z fin root using fun q : J => (D q).root_of_symbol q.2.1
  have right {s : ℂ} (l : 1 < s.re) := good p s fun z => l.ne' (root p s (by linarith) z).1
  have bad : {s : ℂ | 1 / 2 < s.re ∧ (D p).symbol s = 0 ∧ (D q).symbol s = 0}.Finite := by
    refine .of_injOn (f := fun s => (Complex.exp ((s - 1 / 2) * log p), Complex.exp ((s - 1 / 2) * log q))) (t := Z p ×ˢ Z q)
      (fun s m => ⟨(root p s m.1 m.2.1).2, (root q s m.1 m.2.2).2⟩) (fun s _ s' _ e => ?_) ((fin p).prod (fin q))
    obtain ⟨⟨n, x⟩, m, y⟩ := (Prod.ext_iff.1 e).imp Complex.exp_eq_exp_iff_exists_int.1 Complex.exp_eq_exp_iff_exists_int.1
    have pos := (log_pos (Nat.one_lt_cast.2 p.2.1.one_lt)).ne'
    obtain rfl | z := eq_or_ne n 0
    · exact mul_right_cancel₀ (Complex.ofReal_ne_zero.2 pos) (by linear_combination (norm := (push_cast; ring)) x)
    refine (((irrational_log p.2.1 q.2.1 (Subtype.coe_ne_coe.2 ne)).intCast_mul z).ne_int m ?_).elim
    rw [← mul_div_assoc, div_eq_iff pos]
    exact Complex.ofReal_injective (mul_left_cancel₀ Complex.two_pi_I_ne_zero (by linear_combination (norm := (push_cast; ring)) (log p : ℝ) * y - (log q : ℝ) * x))
  refine continues_of_poles l (G := G) (T := bad.toFinset) (fun s m => ?_) (fun s o l => ?_) fun s l => ?_
  · rw [bad.mem_toFinset] at m
    obtain ⟨j, n⟩ := right (s := 2) (by simp)
    refine ⟨(root p s m.1 m.2.1).1, ((an (d j) s m.1).meromorphicAt.div (an (dq j) s m.1).meromorphicAt).congr ?_⟩
    filter_upwards [nhdsWithin_le_nhds ((isOpen_re _).mem_nhds m.1), not_frequently.1 fun z =>
      n ((an (dq j)).eqOn_zero_of_preconnected_of_frequently_eq_zero (convex_halfSpace_re_gt _).isPreconnected m.1 z (by norm_num))] with z x y using (val j z x y).symm
  · obtain ⟨j, n⟩ := (not_and_or.1 fun z => o (bad.mem_toFinset.2 ⟨l, z⟩)).elim (good p s) (good q s)
    refine ((an (d j) s l).div (an (dq j) s l) n).congr ?_
    filter_upwards [(isOpen_re _).mem_nhds l, (an (dq j) s l).continuousAt.eventually_ne n] with z x y using (val j z x y).symm
  obtain ⟨j, n⟩ := right l
  rw [val j s (by linarith) n, e j s l]; exact mul_div_cancel_left₀ _ n

end GaussianTensorProducts.Zeros

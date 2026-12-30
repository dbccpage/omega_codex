import Mathlib

noncomputable section
namespace GaussianTensorProducts.Zeros
open Filter Topology Asymptotics Real Polynomial

variable {f e w : ℝ → ℂ} {ℓ ℓ' : ℝ} {μ : ℂ} {P P' : ℂ[X]} {V W : Submodule ℂ (ℝ → ℂ)}

def shift (ℓ : ℝ) : Module.End ℂ (ℝ → ℂ) := LinearMap.funLeft ℂ ℂ (· + ℓ)

@[simp] theorem shift_apply (t) : shift ℓ f t = f (t + ℓ) := rfl

theorem shift_pow (k : ℕ) : shift ℓ ^ k = shift (k * ℓ) := by
  induction k with
  | zero => ext; simp
  | succ k h => ext; simp [pow_succ, h, add_mul, add_assoc]

theorem aeval_shift (t) : aeval (shift ℓ) P f t = ∑ k ∈ .range (P.natDegree + 1), P.coeff k * f (t + k * ℓ) := by
  simp [aeval_eq_sum_range, shift_pow]

def exponentialCharacter₂ (τ t : ℝ) : ℂ := Complex.exp ((τ * t : ℝ) * .I)

@[simp] theorem norm_tone_eq_one (τ t) : ‖exponentialCharacter₂ τ t‖ = 1 := Complex.norm_exp_ofReal_mul_I _
@[simp] theorem tone_zero_right (τ) : exponentialCharacter₂ τ 0 = 1 := by simp [exponentialCharacter₂]
@[simp] theorem tone_zero_left (t) : exponentialCharacter₂ 0 t = 1 := by simp [exponentialCharacter₂]
theorem tone_add_right (τ t u) : exponentialCharacter₂ τ (t + u) = exponentialCharacter₂ τ t * exponentialCharacter₂ τ u := by simp [exponentialCharacter₂, mul_add, add_mul, Complex.exp_add]
theorem tone_add_left (τ σ t) : exponentialCharacter₂ (τ + σ) t = exponentialCharacter₂ τ t * exponentialCharacter₂ σ t := by simp [exponentialCharacter₂, add_mul, Complex.exp_add]
@[simp] theorem tone_mul_tone_neg (τ t) : exponentialCharacter₂ τ t * exponentialCharacter₂ (-τ) t = 1 := by simp [← tone_add_left]
@[fun_prop] theorem continuous_uncurry_tone : Continuous fun x : ℝ × ℝ => exponentialCharacter₂ x.1 x.2 := by unfold exponentialCharacter₂; fun_prop

def small : Submodule ℂ (ℝ → ℂ) where
  carrier := {f | ∀ κ ∈ Set.Ioo (0 : ℝ) (1 / 2), f =O[atTop] fun t => exp (-κ * t)}
  zero_mem' _ _ := isBigO_zero ..
  add_mem' a b κ k := (a κ k).add (b κ k)
  smul_mem' c _ a κ k := (a κ k).const_smul_left c

def trigonometricPolynomials₃ : Submodule ℂ (ℝ → ℂ) := .span ℂ (.range exponentialCharacter₂)

def slow : Submodule ℂ (ℝ → ℂ) where
  carrier := {f | f =O[atTop] (fun _ => (1 : ℝ)) ∧ Tendsto (fun x : ℝ × ℝ => f (x.2 + x.1) - f x.2) (𝓝 0 ×ˢ atTop) (𝓝 0)}
  zero_mem' := ⟨isBigO_zero .., by simp⟩
  add_mem' a b := ⟨a.1.add b.1, by simpa [add_sub_add_comm] using a.2.add b.2⟩
  smul_mem' c _ a := ⟨a.1.const_smul_left c, by simpa [mul_sub] using a.2.const_mul c⟩

def Invariant (V : Submodule ℂ (ℝ → ℂ)) : Prop := ∀ ℓ ⦃f⦄, f ∈ V → shift ℓ f ∈ V

theorem Invariant.aeval_smul (i : Invariant V) (h : f ∈ V) (c : ℂ) (ℓ) (P : ℂ[X]) : aeval (c • shift ℓ) P f ∈ V := by
  simp only [aeval_eq_sum_range, _root_.smul_pow, shift_pow, LinearMap.sum_apply, LinearMap.smul_apply]
  exact sum_mem fun _ _ => V.smul_mem _ (V.smul_mem _ (i _ h))

theorem Invariant.aeval (i : Invariant V) (h : f ∈ V) (ℓ) (P : ℂ[X]) : aeval (shift ℓ) P f ∈ V := by simpa using i.aeval_smul h 1 ℓ P

theorem tendsto_shift (ℓ : ℝ) : Tendsto (· + ℓ) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id

theorem invariant_small : Invariant small := fun ℓ _ h κ k =>
  ((h κ k).comp_tendsto (tendsto_shift ℓ)).trans (.of_bound (exp (-κ * ℓ)) (.of_forall fun t => by simp [mul_add, exp_add, mul_comm]))

theorem shift_tone_eq_smul (τ) : shift ℓ (exponentialCharacter₂ τ) = exponentialCharacter₂ τ ℓ • exponentialCharacter₂ τ := by ext; simp [tone_add_right, mul_comm]

theorem tone_mem_trig (τ) : exponentialCharacter₂ τ ∈ trigonometricPolynomials₃ := Submodule.subset_span ⟨τ, rfl⟩

theorem invariant_trigonometric : Invariant trigonometricPolynomials₃ := fun ℓ => show trigonometricPolynomials₃ ≤ trigonometricPolynomials₃.comap (shift ℓ) from
  Submodule.span_le.2 <| Set.range_subset_iff.2 fun τ => by simpa [shift_tone_eq_smul] using trigonometricPolynomials₃.smul_mem _ (tone_mem_trig τ)

theorem invariant_slow : Invariant slow := fun ℓ _ h =>
  ⟨h.1.comp_tendsto (tendsto_shift ℓ), (h.2.comp (tendsto_id.prodMap (tendsto_shift ℓ))).congr fun _ => by simp [add_right_comm]⟩

theorem tendsto_of_small (h : f ∈ small) : Tendsto f atTop (𝓝 0) :=
  (h (1 / 4) (by norm_num)).trans_tendsto (tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num)))

theorem le_slow : trigonometricPolynomials₃ ⊔ small ≤ slow := by
  refine sup_le (Submodule.span_le.2 <| Set.range_subset_iff.2 fun τ => ⟨.of_bound 1 (by simp), ?_⟩) fun f h => ?_
  · have : Tendsto (fun h => ‖exponentialCharacter₂ τ h - 1‖) (𝓝 0) (𝓝 0) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
    exact tendsto_zero_iff_norm_tendsto_zero.2 ((this.comp tendsto_fst).congr fun x => by simp [tone_add_right, ← mul_sub_one])
  have t := tendsto_of_small h
  exact ⟨t.isBigO_one ℝ, by simpa using (t.comp (tendsto_snd.atTop_add (tendsto_fst (f := 𝓝 0)))).sub (t.comp tendsto_snd)⟩

def recurring (ℓ : ℝ) : Submodule ℂ (ℝ → ℂ) where
  carrier := {f | ∃ Q : ℂ[X], Q ≠ 0 ∧ aeval (shift ℓ) Q f ∈ small}
  zero_mem' := ⟨1, by simp⟩
  add_mem' := fun ⟨P, p, a⟩ ⟨Q, q, b⟩ => ⟨P * Q, mul_ne_zero p q, by
    rw [map_add]
    exact add_mem (by simpa [mul_comm P] using invariant_small.aeval a ℓ Q) (by simpa using invariant_small.aeval b ℓ P)⟩
  smul_mem' c _ := .imp fun _ => .imp_right fun a => by simpa using small.smul_mem c a

theorem aeval_comm : aeval (shift ℓ') P (shift ℓ f) = shift ℓ (aeval (shift ℓ') P f) := by ext; simp [aeval_shift, add_right_comm]

theorem invariant_recurring : Invariant (recurring ℓ) := fun h _ => .imp fun _ => .imp_right fun a => aeval_comm ▸ invariant_small h a

theorem le_recurring : trigonometricPolynomials₃ ⊔ small ≤ recurring ℓ :=
  sup_le (Submodule.span_le.2 <| Set.range_subset_iff.2 fun τ => ⟨_, X_sub_C_ne_zero (exponentialCharacter₂ τ ℓ), by simp [shift_tone_eq_smul]⟩) fun _ h => ⟨1, by simpa⟩

theorem tendsto_steps (pos : 0 < ℓ) (t : ℝ) : Tendsto (fun k : ℕ => t + k * ℓ) atTop atTop :=
  tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const pos)

theorem small_of_contracts (pos : 0 < ℓ) (le : ‖μ‖ ≤ exp (-ℓ)) (b : f =O[atTop] fun _ => (1 : ℝ)) (h : shift ℓ f - μ • f ∈ small) : f ∈ small := fun κ k => by
  obtain ⟨B, b⟩ := b.bound
  obtain ⟨M, m⟩ := (h κ k).bound
  obtain ⟨T, H⟩ := (b.and m).exists_forall_of_atTop
  have r : 0 < exp (-κ * ℓ) - ‖μ‖ := sub_pos.2 (le.trans_lt (exp_lt_exp.2 (by nlinarith [k.2])))
  obtain ⟨K, z, x, y⟩ := ((eventually_ge_atTop 0).and (((tendsto_id.atTop_mul_const r).eventually_ge_atTop M).and
    ((tendsto_id.atTop_mul_const (exp_pos (-κ * (T + ℓ)))).eventually_ge_atTop B))).exists
  suffices ∀ n : ℕ, ∀ t ≥ T, t < T + n * ℓ → ‖f t‖ ≤ K * exp (-κ * t) from .of_bound K <| (eventually_ge_atTop T).mono fun t l =>
    let ⟨n, u⟩ := ((tendsto_steps pos T).eventually_gt_atTop t).exists; by simpa using this n t l u
  intro n
  induction n with
  | zero => intro t a b; simp at b; linarith
  | succ n ih =>
    intro t l u
    obtain c | c := le_total t (T + ℓ)
    · exact (H t l).1.trans (by simpa using y.trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 (by nlinarith [k.1] : _ ≤ -κ * t)) z))
    obtain ⟨t, rfl⟩ : ∃ s, t = s + ℓ := ⟨t - ℓ, by simp⟩
    have a := (H t (by linarith)).2
    have i := ih t (by linarith) (by push_cast at u; linarith)
    have := norm_le_insert' (f (t + ℓ)) (μ * f t)
    simp only [Pi.sub_apply, shift_apply, Pi.smul_apply, smul_eq_mul, norm_eq_abs, abs_exp, norm_mul, id] at a this x
    rw [mul_add, exp_add]
    nlinarith [exp_pos (-κ * t), norm_nonneg μ]

theorem exists_small (pos : 0 < ℓ) (one : ‖μ‖ = 1) (h : e ∈ small) : ∃ f ∈ small, shift ℓ f - μ • f = e := by
  have z : μ ≠ 0 := by rintro rfl; simp at one
  let u (t) (n : ℕ) := -(e (t + n * ℓ) / μ ^ (n + 1))
  have geo {κ} (k : 0 < κ) (t) : HasSum (fun n : ℕ => exp (-κ * (t + n * ℓ))) ((1 - exp (-κ * ℓ))⁻¹ * exp (-κ * t)) :=
    ((hasSum_geometric_of_lt_one (exp_pos _).le (by simp [k, pos])).mul_right _).congr_fun fun n => by rw [← exp_nat_mul, ← exp_add]; ring_nf
  refine ⟨fun t => ∑' n, u t n, fun κ k => ?_, funext fun t => ?_⟩
  · obtain ⟨M, m⟩ := (h κ k).bound
    refine .of_bound (M * (1 - exp (-κ * ℓ))⁻¹) ((eventually_forall_ge_atTop.2 m).mono fun t m => ?_)
    rw [norm_eq_abs, abs_exp, mul_assoc]
    exact tsum_of_norm_bounded ((geo k.1 t).mul_left M) fun n => by simpa [u, one] using m (t + n * ℓ) (by simp [pos])
  have s : Summable (u t) := summable_of_isBigO_nat (geo (κ := 1 / 4) (by norm_num) t).summable <|
    .trans (isBigO_of_le _ (by simp [u, one])) ((h _ (by norm_num)).comp_tendsto (tendsto_steps pos t))
  simp only [Pi.sub_apply, shift_apply, Pi.smul_apply, smul_eq_mul]
  rw [s.tsum_eq_zero_add, mul_add, ← tsum_mul_left, tsum_congr (f := u (t + ℓ)) (g := fun n => μ * u t (n + 1))]
  · simp [u, mul_div_cancel₀ _ z]
  intro n
  simp only [u, show t + (n + 1 : ℕ) * ℓ = t + ℓ + n * ℓ by push_cast; ring]; field_simp; ring

theorem eigen_steps (h : shift ℓ f = μ • f) (t) (n : ℕ) : f (t + n * ℓ) = μ ^ n * f t := by
  induction n with
  | zero => simp
  | succ n ih => simpa [ih, add_mul, add_assoc, pow_succ', mul_assoc] using congrFun h (t + n * ℓ)

theorem eq_zero_of_jordan (pos : 0 < ℓ) (one : ‖μ‖ = 1) (b : f =O[atTop] fun _ => (1 : ℝ)) (h : shift ℓ f - μ • f = w) (k : shift ℓ w = μ • w) : w = 0 := by
  ext t
  obtain ⟨B, b⟩ := b.bound
  have e (n : ℕ) : n * (μ ^ n * w t) = μ * (f (t + n * ℓ) - μ ^ n * f t) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have := (congrFun h (t + n * ℓ)).trans (eigen_steps k t n)
      simp only [Pi.sub_apply, shift_apply, Pi.smul_apply, smul_eq_mul] at this
      rw [Nat.cast_succ, Nat.cast_succ, add_one_mul _ ℓ, ← add_assoc]; linear_combination μ * ih - μ * this
  by_contra n
  obtain ⟨n, x, y⟩ := (((tendsto_steps pos t).eventually b).and
    ((tendsto_natCast_atTop_atTop.atTop_mul_const (norm_pos_iff.2 n)).eventually_gt_atTop (B + ‖f t‖))).exists
  have a := congrArg norm (e n)
  have := norm_sub_le (f (t + n * ℓ)) (μ ^ n * f t)
  simp [one] at a this x; linarith

theorem continuous_of_eigen (pos : 0 < ℓ) (one : ‖μ‖ = 1) (s : f ∈ slow) (h : shift ℓ f = μ • f) : Continuous f := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  rw [ContinuousAt, ← map_add_left_nhds_zero, tendsto_map'_iff, Metric.tendsto_nhds]
  refine fun ε e => (Metric.tendsto_nhds.1 s.2 ε e).curry.mono fun u k => ?_
  obtain ⟨n, k⟩ := ((tendsto_steps pos t).eventually k).exists
  simpa [add_right_comm t _ u, eigen_steps h, ← mul_sub, one, dist_eq_norm] using k

theorem mem_trig_of_eigenvector_of_aeval_eq_zero (pos : 0 < ℓ) (irr : Irrational (ℓ' / ℓ)) (one : ‖μ‖ = 1) (c : Continuous f) (h : shift ℓ f = μ • f) (ne : P ≠ 0)
    (k : aeval (shift ℓ') P f = 0) : f ∈ trigonometricPolynomials₃ := by
  have := Fact.mk pos
  obtain ⟨a, rfl⟩ : ∃ a, exponentialCharacter₂ a ℓ = μ := ⟨μ.arg / ℓ, by simpa [exponentialCharacter₂, pos.ne', one] using Complex.norm_mul_exp_arg_mul_I μ⟩
  have per : Function.Periodic (fun t => exponentialCharacter₂ (-a) t * f t) ℓ := fun t => by
    have := congrFun h t
    simp only [shift_apply, Pi.smul_apply, smul_eq_mul] at this
    simp only [this, tone_add_right]; linear_combination exponentialCharacter₂ (-a) t * f t * tone_mul_tone_neg a ℓ
  let F : C(AddCircle ℓ, ℂ) := ⟨per.lift, continuous_coinduced_dom.2 (show Continuous fun t => exponentialCharacter₂ (-a) t * f t by fun_prop)⟩
  have val (t : ℝ) : f t = exponentialCharacter₂ a t * F t := by simp [F, ← mul_assoc]
  have four (n : ℤ) (t : ℝ) : exponentialCharacter₂ (a + 2 * π * n / ℓ) t = exponentialCharacter₂ a t * fourier n (t : AddCircle ℓ) := by
    rw [tone_add_left, fourier_coe_apply]; congr 1; unfold exponentialCharacter₂; push_cast; ring_nf
  have move (n) (u : AddCircle ℓ) : fourierCoeff (fun x => F (x + u)) n = fourier n u * fourierCoeff F n := by
    rw [fourierCoeff, fourierCoeff, ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_add_right_eq_self (fun x => fourier n u * fourier (-n) x • F x) u]
    congr with x
    simp only [smul_eq_mul, ← mul_assoc, fourier_apply, ← Circle.coe_mul, ← AddCircle.toCircle_add]; congr 3; simp
  have root (n : ℤ) : P.eval (exponentialCharacter₂ (a + 2 * π * n / ℓ) ℓ') * fourierCoeff F n = 0 := by
    have pow (τ) (j : ℕ) : exponentialCharacter₂ τ ℓ' ^ j = exponentialCharacter₂ τ (j * ℓ') := by rw [exponentialCharacter₂, exponentialCharacter₂, ← Complex.exp_nat_mul]; push_cast; ring_nf
    have : ∑ j ∈ .range (P.natDegree + 1), (fun x => P.coeff j * exponentialCharacter₂ a (j * ℓ') * F (x + (j * ℓ' : ℝ))) = 0 := by
      ext x
      obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
      refine mul_left_cancel₀ (a := exponentialCharacter₂ a t) (Complex.exp_ne_zero _) (.trans ?_ ((congrFun k t).trans (mul_zero _).symm))
      rw [aeval_shift, Finset.sum_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [val, tone_add_right, AddCircle.coe_add]; ring
    have := congrArg (fourierCoeff · n) this
    rw [fourierCoeff.sum _ _ fun _ _ => Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)] at this
    simp only [Finset.sum_apply, fourierCoeff.const_mul, move] at this
    simp only [eval_eq_sum_range, Finset.sum_mul, pow]
    simp only [four]
    simpa only [mul_assoc] using this.trans (show _ = 0 by simp [fourierCoeff])
  have inj : Function.Injective fun n : ℤ => exponentialCharacter₂ (a + 2 * π * n / ℓ) ℓ' := fun n m e => by
    obtain ⟨j, e⟩ := Circle.exp_eq_exp.1 (Circle.ext e : Circle.exp _ = Circle.exp _)
    by_contra d
    refine (irr.intCast_mul (sub_ne_zero.2 d)).ne_int j (mul_left_cancel₀ two_pi_pos.ne' ?_)
    push_cast; linear_combination e
  have fin : (Function.support (fourierCoeff F)).Finite :=
    ((finite_setOfPred_isRoot ne).preimage inj.injOn).subset fun n z => (mul_eq_zero.1 (root n)).resolve_right z
  convert sum_mem (t := fin.toFinset) fun (n : ℤ) _ => trigonometricPolynomials₃.smul_mem (fourierCoeff F n) (tone_mem_trig (a + 2 * π * n / ℓ)) using 1
  ext t
  rw [val, ← (has_pointwise_sum_fourier_series_of_summable (summable_of_hasFiniteSupport fin) t).tsum_eq, tsum_eq_sum (s := fin.toFinset) (by simp +contextual),
    Finset.mul_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun n _ => by simp only [Pi.smul_apply, four, smul_eq_mul]; ring

theorem regular_of_step (pos : 0 < ℓ) (irr : Irrational (ℓ' / ℓ)) (root : ‖μ‖ = 1 ∨ ‖μ‖ = exp (-ℓ)) (s : f ∈ slow ⊓ recurring ℓ')
    (h : shift ℓ f - μ • f ∈ trigonometricPolynomials₃ ⊔ small) : f ∈ trigonometricPolynomials₃ ⊔ small := by
  have le : trigonometricPolynomials₃ ⊔ small ≤ slow ⊓ recurring ℓ' := le_inf le_slow le_recurring
  let T := shift ℓ - μ • 1
  have split : trigonometricPolynomials₃ ≤ trigonometricPolynomials₃.map T ⊔ trigonometricPolynomials₃ ⊓ T.ker := Submodule.span_le.2 <| Set.range_subset_iff.2 fun τ => by
    by_cases e : exponentialCharacter₂ τ ℓ = μ
    · exact Submodule.mem_sup_right ⟨tone_mem_trig τ, by simp [T, shift_tone_eq_smul, e]⟩
    exact Submodule.mem_sup_left ⟨_, trigonometricPolynomials₃.smul_mem (exponentialCharacter₂ τ ℓ - μ)⁻¹ (tone_mem_trig τ), by simp [T, shift_tone_eq_smul, ← sub_smul, sub_ne_zero.2 e]⟩
  obtain ⟨u, m, e, sm, eq⟩ := Submodule.mem_sup.1 h
  obtain ⟨_, ⟨v, tv, rfl⟩, w, ⟨tw, k⟩, rfl⟩ := Submodule.mem_sup.1 (split m)
  replace eq : T (f - v) = w + e := by rw [map_sub, show T f = _ from eq.symm]; abel
  replace k : shift ℓ w - μ • w = 0 := k
  replace s := sub_mem s (le (Submodule.mem_sup_left tv))
  rw [← Submodule.sub_mem_iff_left _ (Submodule.mem_sup_left tv)]
  generalize f - v = f at *
  obtain one | lt := root; swap
  · have := small_of_contracts pos lt.le (le (Submodule.mem_sup_left tw)).1.1 (k ▸ zero_mem _)
    exact Submodule.mem_sup_right (small_of_contracts pos lt.le s.1.1 (show T f ∈ _ from eq ▸ add_mem this sm))
  obtain ⟨g, sg, rfl⟩ := exists_small pos one sm
  replace eq : T (f - g) = w := by rw [map_sub, eq]; exact add_sub_cancel_right ..
  replace s := sub_mem s (le (Submodule.mem_sup_right sg))
  rw [← Submodule.sub_mem_iff_left _ (Submodule.mem_sup_right sg)]
  generalize f - g = f at *
  replace eq : shift ℓ f = μ • f := sub_eq_zero.1 (eq.trans (eq_zero_of_jordan pos one s.1.1 eq (sub_eq_zero.1 k)))
  obtain ⟨Q, ne, q⟩ := s.2
  refine Submodule.mem_sup_left (mem_trig_of_eigenvector_of_aeval_eq_zero pos irr one (continuous_of_eigen pos one s.1 eq) eq ne (funext fun t => ?_))
  have : shift ℓ (aeval (shift ℓ') Q f) = μ • aeval (shift ℓ') Q f := by rw [← aeval_comm, eq, map_smul]
  simpa [Function.comp_def, eigen_steps this, one] using ((tendsto_of_small q).comp (tendsto_steps pos t)).norm

def op (ℓ : ℝ) (P : ℂ[X]) : Module.End ℂ (ℝ → ℂ) := aeval ((exp (ℓ / 2) : ℂ) • shift ℓ) P

def IsRecurrence (ℓ : ℝ) (P : ℂ[X]) : Prop := ∀ z, P.eval z = 0 → ‖z‖ = exp (ℓ / 2) ∨ ‖z‖ = exp (-ℓ / 2)

theorem IsRecurrence.neg (h : IsRecurrence ℓ P) : IsRecurrence (-ℓ) P := fun z e => by simpa using (h z e).symm

theorem IsRecurrence.ne_zero (h : IsRecurrence ℓ P) : P ≠ 0 := by rintro rfl; simpa [(exp_pos _).ne] using h 0 eval_zero

theorem IsRecurrence.cancel (r : IsRecurrence ℓ P) (i : Invariant V) (step : ∀ {μ f}, ‖μ‖ = 1 ∨ ‖μ‖ = exp (-ℓ) → f ∈ V → shift ℓ f - (μ : ℂ) • f ∈ W → f ∈ W)
    (m : f ∈ V) (h : op ℓ P f ∈ W) : f ∈ W := by
  induction IsAlgClosed.splits P using Submonoid.closure_induction generalizing f with
  | one => simpa [op] using h
  | mul P Q _ _ a b => exact b (fun z e => r z (by simp [e])) m (a (fun z e => r z (by simp [e])) (i.aeval_smul m ..) (by simpa only [op, map_mul, Module.End.mul_apply] using h))
  | mem P k =>
    obtain ⟨a, rfl⟩ | ⟨a, rfl⟩ := k
    · exact (W.smul_mem_iff (C_ne_zero.1 r.ne_zero)).1 (by simpa [op] using h)
    refine step (μ := -a / exp (ℓ / 2)) ?_ m ((W.smul_mem_iff (Complex.ofReal_ne_zero.2 (exp_ne_zero (ℓ / 2)))).1 ?_)
    · rw [norm_div, Complex.norm_real, norm_eq_abs, abs_exp]
      exact (r (-a) (by simp)).imp (fun e => by simp [e]) fun e => by rw [e, ← exp_sub]; ring_nf
    simpa [op, smul_sub, smul_smul, mul_div_cancel₀] using h

theorem IsRecurrence.cancel_two (r : IsRecurrence ℓ P) (r' : IsRecurrence ℓ P') (i : Invariant V) (j : Invariant W)
    (step : ∀ {μ f}, ‖μ‖ = 1 ∨ ‖μ‖ = exp (-ℓ) → f ∈ V → shift ℓ f - (μ : ℂ) • f ∈ W → f ∈ W) (m : f ∈ V) (h : op ℓ P (op (-ℓ) P' f) ∈ W) : f ∈ W := by
  refine r'.neg.cancel i (fun {μ f} e m h => ?_) m (r.cancel i step (i.aeval_smul m ..) h)
  have z : μ ≠ 0 := by rintro rfl; simp [(exp_pos _).ne] at e
  refine step (μ := μ⁻¹) (by simpa [exp_neg] using e) m ?_
  convert W.smul_mem (-μ⁻¹) (j ℓ h) using 1
  ext; simp; field_simp; ring

theorem regular_of_two {Q Q'} (pos : 0 < ℓ) (irr : Irrational (ℓ' / ℓ)) (p : IsRecurrence ℓ P) (p' : IsRecurrence ℓ P') (q : IsRecurrence ℓ' Q)
    (q' : IsRecurrence ℓ' Q') (s : f ∈ slow) (a : op ℓ P (op (-ℓ) P' f) ∈ small) (b : op ℓ' Q (op (-ℓ') Q' f) ∈ small) : f ∈ trigonometricPolynomials₃ ⊔ small := by
  have : f ∈ recurring ℓ' := q.cancel_two (V := ⊤) q' (fun _ _ _ => trivial) invariant_recurring
    (fun {μ _} _ _ ⟨R, ne, h⟩ => ⟨_, mul_ne_zero ne (X_sub_C_ne_zero μ), by simpa using h⟩) trivial (le_recurring (Submodule.mem_sup_right b))
  refine p.cancel_two (V := slow ⊓ recurring ℓ') p' (fun u _ h => ⟨invariant_slow u h.1, invariant_recurring u h.2⟩) (fun u _ h => ?_)
    (regular_of_step pos irr) ⟨s, this⟩ (Submodule.mem_sup_right a)
  obtain ⟨x, a, y, b, rfl⟩ := Submodule.mem_sup.1 h
  exact Submodule.add_mem_sup (invariant_trigonometric u a) (invariant_small u b)

end GaussianTensorProducts.Zeros

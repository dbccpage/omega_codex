import Gln.GaussianModel.RankTwo.Leaf.GreenFunction.PoissonJensen
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

noncomputable section
namespace RankTwoForms.Leaf.Green
open GaussianFoundations Filter Topology Finset MeasureTheory
open scoped ComplexConjugate

variable {τ : Maass.Scale} {F K : Lin} [Tensor F] [Tensor K] [ValuedField K] {𝒜 : Line τ F} {𝓕 : Functions 𝒜} {V : Place 𝓕 K} {D : Degrees V} {n : ℝ}

def blend (a : ℂ) (f g : 𝕋 → ℝ) : ℝ := ∫ θ, ((1 + mode 1 a θ) / 2 * f θ + (1 - mode 1 a θ) / 2 * g θ)

theorem System.exists_cosine {M : System D n} {f g} (z : 0 ∈ M) (mf : f ∈ M) (mg : g ∈ M) (p : ∀ x θ, 0 ≤ f x θ ∧ 0 ≤ g x θ) :
    ∃ (N : System D n) (u : Orbit → ℝ) (c : _), (fun x => .const _ (-u x)) ∈ N ∧ (∀ a, ‖a‖ ≤ 1 → Green.scaledMode 1 c a ∈ N) ∧ (∀ x, ‖c x‖ ≤ u x) ∧
      ∀ a x θ, |blend a (rot θ (f x)) (rot θ (g x)) - u x| ≤ ‖a‖ * ‖c x‖ := by
  let u (x) := ∫ θ, (f x θ + g x θ) / 2
  let c (x) := coef 1 ((2 : ℝ)⁻¹ • (f x - g x))
  have e (a x θ) : blend (conj a) (rot θ (f x)) (rot θ (g x)) = u x + mode 1 (a * c x) θ := by
    nth_rw 2 [← Complex.conj_conj a]
    simp only [u, c]
    rw [← integral_mode_mul, ← integral_add_left_eq_self _ θ, ← integral_add integrable integrable, blend]
    congr! 2; simp [add_comm θ]; ring
  have w {a : ℂ} (l : ‖a‖ ≤ 1) (θ) : |mode 1 (conj a) θ| ≤ 1 := (abs_mode_le ..).trans (by simpa)
  obtain ⟨P, h⟩ := M.exists_integral
  have m (a) (l : ‖a‖ ≤ 1) : (fun x => .const _ (u x)) + Green.scaledMode 1 c a ∈ P :=
    h (fun θ => ((1 + mode 1 (conj a) θ) / 2) • f + ((1 - mode 1 (conj a) θ) / 2) • g)
      (fun θ => have := abs_le.1 (w l θ); M.convex mf mg (by linarith) (by linarith) (by ring)) (by fun_prop) _ fun x θ =>
      .trans (by simp [blend, add_comm θ]) (e a x θ)
  obtain ⟨N, s⟩ := P.exists_sub (m 0 (by simp))
  refine ⟨N, u, c, by simpa using! s 0 (h (fun _ => 0) (fun _ => z) continuous_const 0 (by simp)), fun a l => by simpa using s _ (m a l), fun x => ?_, fun a x θ => ?_⟩
  · obtain ⟨θ, b⟩ := exists_ex one_ne_zero (c x)
    have : 0 ≤ blend (conj (-1)) (rot θ (f x)) (rot θ (g x)) := integral_nonneg fun φ => by
      have := abs_le.1 (w (a := -1) (by simp) φ); have := p x (φ + θ); simp only [rot_apply, Pi.zero_apply]; nlinarith
    rw [e, mode_apply, mul_assoc, b] at this; simpa using this
  · rw [← Complex.conj_conj a, e]; simpa using abs_mode_le 1 (conj a * c x) θ

theorem exists_units (h : ∀ η > (0 : ℝ), ∃ (M : System D 1) (f g : Fun) (T : ℚ) (x y : Orbit) (θ : 𝕋), 0 ∈ M ∧ f ∈ M ∧ g ∈ M ∧ (∀ x θ, 0 ≤ f x θ ∧ 0 ≤ g x θ) ∧
    x.Over V 0 0 ∧ y.Over V 0 T ∧ 1 ≤ η * T ∧ blend 0 (f x) (g x) ≤ η * T ∧ (1 - η) * T ≤ blend 0 (rot θ (f y)) (rot θ (g y)) ∧
      (3 / 2 - η) * T ≤ blend 1 (rot θ (f y)) (rot θ (g y))) : ∃ T, Nonempty (Units D 1 T) := by
  obtain ⟨η, -, pos, lim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose M f g T x y θ z mf mg p ox oy one h using fun j => h (η j) (pos j)
  choose N u c whole mem le e using fun j => System.exists_cosine (z j) (mf j) (mg j) (p j)
  have q (j) : (0 : ℝ) < T j := by nlinarith [one j, pos j]
  have lip (j) {x y : Orbit} {s t} (o : x.Over V 0 s) (o' : y.Over V 0 t) : |u j y - u j x| ≤ |(t - s : ℝ)| := by
    simpa [avg_apply, neg_add_eq_sub] using System.lipschitz (by simpa using mem j 0) (whole j) o o'
  have a (j) : u j (x j) ≤ η j * T j ∧ 0 ≤ u j (x j) ∧ |u j (y j) - T j| ≤ η j * T j ∧ (1 / 2 - 2 * η j) * T j ≤ ‖c j (y j)‖ := by
    have r (f : C(𝕋, ℝ)) : rot 0 f = f := by ext; simp
    have a := e j 0 (x j) 0; have b := e j 0 (y j) (θ j); have c := e j 1 (y j) (θ j); have d := lip j (ox j) (oy j)
    simp [r, abs_of_pos (q j)] at a b c d; rw [abs_le] at c d ⊢
    and_intros <;> linarith [h j, (norm_nonneg _).trans (le j (x j))]
  have near {v : ℕ → ℝ} (a C : ℝ) (h : ∀ j, |v j - T j * a| ≤ η j * T j + |C|) : Tendsto (fun j => v j / T j) atTop (𝓝 a) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (by simp) (fun j => ?_) (by simpa using lim.mul_const (1 + |C|)))
    rw [Real.dist_eq, div_sub' (q j).ne', abs_div, abs_of_pos (q j), div_le_iff₀ (q j)]; nlinarith [h j, one j, abs_nonneg C]
  refine ⟨T, ⟨N, u, c, one_ne_zero, ?_, whole, mem, le, fun {_ s} o => near 0 s fun j => ?_, fun s o => ⟨near 1 s fun j => ?_, ?_⟩⟩⟩
  · exact tendsto_atTop_mono (fun j => (inv_le_iff_one_le_mul₀' (pos j)).2 (one j)) (tendsto_nhdsWithin_iff.2 ⟨lim, .of_forall pos⟩).inv_tendsto_nhdsGT_zero
  · grw [abs_sub_le _ (u j (x j)), lip j (ox j) o]; simp [abs_of_nonneg (a j).2.1]; linarith [a j]
  · grw [abs_sub_le _ (u j (y j)), lip j (oy j) (o j)]; simp; linarith [a j]
  filter_upwards [(lim.mul_const (2 + |(s : ℝ)|)).eventually_le_const (u := 1 / 6) (by simp)] with j l
  have := IsSingleModeAmplitude.lipschitz ⟨_, mem j⟩ one_ne_zero (o j) (oy j)
  simp at this; nlinarith [(a j).2.2.2, one j, q j, abs_nonneg (s : ℝ)]

theorem fold_eq (p i) (f : C(𝕋, ℝ)) : fold p i f = torsionAverage (p.asIdeal ^ i) f := by
  have e ω : ω ∈ killed (p.asIdeal ^ i) ↔ _ := mem_killed.trans ((and_iff_right (pow_ne_zero _ p.ideal.ne_bot)).trans p.ideal_pow_smul_eq_zero)
  ext θ; rw [torsionAverage_apply, inv_mul_eq_div, ← expect_eq_sum_div_card]
  refine expect_nbij (fun b : ℕ => ((b * p.inv ^ i : Adele) : 𝕋)) (fun b l => (e _).2 ⟨b, mem_range.1 l, rfl⟩) (by simp) (fun a k b l h => ?_)
    fun ω m => by simpa using (e ω).1 m
  simpa [h, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (mem_range.1 k), Nat.mod_eq_of_lt (mem_range.1 l)] using p.coe_mul_inv_pow_eq (k := i) (a := a) (b := b)

theorem hasSum_inv_mul {r : ℝ} (p : 0 < r) : HasSum (fun i : ℕ => ((r + i) * (r + i + 1))⁻¹) r⁻¹ := by
  rw [hasSum_iff_tendsto_nat_of_nonneg fun _ => by positivity]
  convert (tendsto_atTop_add_const_left _ r tendsto_natCast_atTop_atTop).inv_tendsto_atTop.const_sub r⁻¹ using 2 with n
  · induction n with
    | zero => simp
    | succ n i => rw [sum_range_succ, i]; simp; field
  · simp

theorem exists_laplace {j : ℕ} {t : ℚ} (l : D.critical - j < t) :
    ∃ Δ, Inverts D (V.ideal ^ j) t Δ ∧ ∀ f : C(𝕋, ℝ), laplace V.p j (t - D.critical) f = Δ f := by
  let c (i : ℕ) := ((t - D.critical + j + i) * (t - D.critical + j + i + 1))⁻¹
  let L (i) := c i • (.id ℝ _ - torsionAverage (V.ideal ^ (i + j + 1)))
  have s (f : C(𝕋, ℝ)) : Summable fun i => c i • (f - torsionAverage (V.ideal ^ (i + j + 1)) f) :=
    .of_norm_bounded ((hasSum_inv_mul (r := t - D.critical + j) (by linarith)).summable.norm.mul_right (‖f‖ + ‖f‖)) fun i => by grw [norm_smul, norm_sub_le, norm_torsionAverage_le]
  obtain ⟨Δ, h⟩ : ∃ Δ : C(𝕋, ℝ) →L[ℝ] C(𝕋, ℝ), ∀ f, HasSum (fun i => c i • (f - torsionAverage (V.ideal ^ (i + j + 1)) f)) (Δ f) :=
    ⟨continuousLinearMapOfTendsto (fun n => ∑ i ∈ range n, L i) (tendsto_pi_nhds.2 fun f => (s f).hasSum.tendsto_sum_nat.congr (by simp [L])), fun f => (s f).hasSum⟩
  refine ⟨Δ, fun k a d => (h _).unique ?_, fun f => funext fun θ => .trans ?_ (ContinuousMap.hasSum_apply (h f) θ).tsum_eq⟩
  · simp only [torsionAverage_mode (pow_ne_zero _ V.p.ideal.ne_bot)]
    obtain rfl | z := eq_or_ne k 0
    · simp
    simp only [V.mem_pow_iff z, ite_eq_right z, Degrees.level] at d ⊢
    obtain ⟨v, e⟩ := Nat.exists_eq_add_of_le d
    rw [← hasSum_nat_add_iff' v, sum_eq_zero fun i m => by rw [ite_eq_left (by grind)]; simp, sub_zero, e]
    convert (hasSum_inv_mul (r := t - (D.critical - (j + v : ℕ))) (by push_cast; linarith [v.cast_nonneg (α := ℝ)])).smul_const (mode k a) using 3
    · simp only [c]; push_cast; ring
    · rw [ite_eq_right (by lia), sub_zero]
  · simp only [laplace, fold_eq, div_eq_inv_mul, add_right_comm _ _ (j : ℝ)]; rfl

end RankTwoForms.Leaf.Green

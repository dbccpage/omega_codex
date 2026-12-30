import Gln.GaussianModel.SteinbergRankThree.Automorphic.PhaseRigidity.TaylorFundamentalLemma
import Gln.GaussianModel.SteinbergRankThree.Automorphic.PhaseRigidity.AtomlessVariables
import Gln.GaussianModel.SteinbergRankThree.Automorphic.PhaseRigidity.NonatomicTerm

noncomputable section

namespace SteinbergRankThree.Analysis.Phase

open NumberField Finset MeasureTheory Filter Topology Automorphic

theorem rarely_circle {Ω J : Type} [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] (l : Filter J) (μ : J → Measure Ω) [∀ j, IsProbabilityMeasure (μ j)]
    (u : C(Circle, Circle)) (h : ∀ z : ℂ, ∀ᵐ y : UnitAddCircle, u y.toCircle ≠ z) {η : ℝ} (p : 0 < η) : ∃ ε > 0, ∀ {d : Type} [Fintype d]
    (x : J → Ω → d → Circle) (θ : J → Ω → Circle),
      (∀ n : d → ℤ, ∀ k ≠ (0 : ℤ), Tendsto (fun j => ∫ ω, (θ j ω : ℂ) ^ k * ∏ i, (x j ω i : ℂ) ^ n i ∂μ j) l (𝓝 0)) →
      ∀ δ > 0, ∀ᶠ j in l, ∀ E : Set Ω, (∀ a ∈ E, ∀ b ∈ E, (∀ i, dist (x j a i) (x j b i) < δ) → dist (u (θ j a)) (u (θ j b)) < ε) → (μ j).real E ≤ η := by
  let e := AddCircle.homeomorphCircle (one_ne_zero' ℝ)
  have k (z) : (e.symm z).toCircle = z := (AddCircle.homeomorphCircle_apply ..).symm.trans (e.apply_symm_apply z)
  obtain ⟨ε, p, h⟩ := rarely (l := l) (μ := μ) ⟨fun y => u y.toCircle, continuous_subtype_val.comp (u.2.comp AddCircle.continuous_toCircle)⟩ h p
  refine ⟨ε, p, fun x θ w δ q => ?_⟩
  obtain ⟨δ', q, c⟩ := Metric.uniformContinuous_iff.1 (CompactSpace.uniformContinuous_of_continuous e.continuous) δ q
  refine (h (fun j ω i => e.symm (x j ω i)) (fun j ω => e.symm (θ j ω))
    (by simpa [UnitAddTorus.mFourier, AddCircle.toCircle_zsmul, k] using w) δ' q).mono fun j h E s => h E fun a m b n d => ?_
  simpa only [ContinuousMap.coe_mk, k] using! s a m b n fun i => by simpa using c ((dist_pi_lt_iff q).1 d i)

variable {F : Type} [Field F] [NumberField F] {L M N ε : ℝ} {μ : Measure (Hecke F)} {𝔪 : Ideal (𝓞 F)} {v : Place F} {c : Place F → ℕ → ℂ}

def value (ψ : Hecke F) (v : Place F) : Circle := Circle.exp (ψ.χ v.asIdeal).arg

theorem coe_value {ψ : Hecke F} (h : ¬v.asIdeal ∣ ψ.𝔪) : value ψ v = ψ.χ v.asIdeal := by
  simpa [value, ψ.norm_eq _ v.ne_bot (isCoprime_place.2 h)] using (ψ.χ v.asIdeal).norm_mul_exp_arg_mul_I

theorem norm_χ_zpow_le (ψ : Hecke F) (v : Place F) (k : ℤ) : ‖ψ.χ v.asIdeal ^ k‖ ≤ 1 := by
  obtain ⟨k, rfl | rfl⟩ := k.eq_nat_or_neg <;>
    simpa only [χ_zpow_neg, zpow_natCast, norm_pow, RCLike.norm_conj] using pow_le_one₀ (norm_nonneg _) (norm_χ_le ψ _)

theorem Approx.le [IsProbabilityMeasure μ] {f g} (a : Approx μ {v}ᶜ L ε f) (o : Orthogonal 𝔪 μ N) (s : g ∈ short {v}ᶜ M) (b : ∀ ψ, ‖g ψ‖ ≤ 1) {k : ℤ}
    (n : k ≠ 0) (l : k.natAbs * 2 ^ (level v + 1) + (M + L) ≤ N) {ξ : InfinitePlace F → ℝ} (x : ‖ξ‖ ≤ N) :
    ‖∫ ψ, Circle.exp (∑ w, ψ.t w * ξ w) * (ψ.χ v.asIdeal ^ k * (g ψ * Circle.exp (f ψ))) ∂μ‖ ≤ ε.exp - 1 := by
  obtain ⟨P, p, R, r, le, i⟩ := a
  have w (ψ : Hecke F) (z : ℂ) : ‖Circle.exp (∑ w, ψ.t w * ξ w) * (ψ.χ v.asIdeal ^ k * (g ψ * z))‖ ≤ ‖z‖ := by
    simp only [norm_mul, Circle.norm_coe]
    grw [norm_χ_zpow_le, b, one_mul, one_mul, one_mul]
  rw [← sub_zero (integral _ _), ← o.power (by simpa using short_mul s p) n l ξ x,
    ← integral_sub (integrable_of_le fun ψ => (w ψ _).trans (Circle.norm_coe _).le)
      ((short_integrable p).mono Measurable.of_discrete.aestronglyMeasurable (.of_forall fun ψ => w ψ _))]
  refine (norm_integral_le_of_norm_le ((short_integrable_real r).sub (integrable_const 1)) (.of_forall fun ψ => ?_)).trans ?_
  · simp only [← mul_sub]
    exact (w ..).trans (le_sub_iff_add_le'.2 (le ψ))
  · simpa [integral_sub (short_integrable_real (μ := μ) r)]

def twist (c : Place F → ℕ → ℂ) (z : Place F → Circle) (v : Place F) (k : ℕ) : ℂ := c v k * z v ^ k

@[simp] theorem norm_twist (z v k) : ‖twist c z v k‖ = ‖c v k‖ := by simp [twist]

structure Trial (S : Finset (Place F)) (v : Place F) where
  J : ℕ
  n : ℕ
  z : Place F → Circle
  𝔪 : Ideal (𝓞 F)
  μ : Measure (Hecke F)
  one : IsProbabilityMeasure μ
  le : J ≤ n
  orthogonal : Orthogonal 𝔪 μ (J * 2 ^ n)
  prime : ¬v.asIdeal ∣ 𝔪
  coprime : ∀ w ∈ S, ¬w.asIdeal ∣ 𝔪

attribute [instance] Trial.one

theorem Small.rarely (h : Small c) {S : Finset (Place F)} (out : v ∉ S) (zero : c v 0 = 0) (ne : c v ≠ 0) {η B : ℝ} (p : 0 < η) (pB : 0 < B) :
    ∃ ε > 0, ∀ δ > 0, ∀ᶠ J in atTop, ∀ T : Trial S v, T.J = J → ∀ E : Set (Hecke F), (∀ ψ ∈ E, ψ.𝔪 = T.𝔪 ∧ ∀ w, |ψ.t w| ≤ B) →
      (∀ ψ ∈ E, ∀ φ ∈ E, (∀ w, |ψ.t w - φ.t w| ≤ δ) → (∀ w ∈ S, ‖ψ.χ w.asIdeal - φ.χ w.asIdeal‖ ≤ δ) →
        dist (Circle.exp (head (twist c T.z) T.n ψ)) (Circle.exp (head (twist c T.z) T.n φ)) ≤ ε) → T.μ.real E ≤ η := by
  obtain ⟨u, a, lim⟩ := let ⟨_, _, p, l, _⟩ := h; exists_limit p (l v) zero ne
  obtain ⟨ε, e, H⟩ := rarely_circle (comap Trial.J atTop) (Trial.μ (S := S) (v := v)) u a p
  refine ⟨ε / 4, by positivity, fun δ q => ?_⟩
  let Y (T : Trial S v) (ψ : Hecke F) := head (twist c T.z) T.n ψ - term (twist c T.z v) (T.n - level v) (ψ.χ v.asIdeal)
  replace H := H (d := Option (S ⊕ InfinitePlace F)) (fun T ψ i => i.elim (Circle.exp (Y T ψ)) (Sum.elim (value ψ ·) fun w => Circle.exp (ψ.t w / B)))
    (fun T ψ => T.z v * value ψ v) ?_ (min (ε / 4) (min δ (δ / B / 2))) (by positivity)
  · filter_upwards [eventually_comap.1 H, ((tendsto_sub_atTop_nat (level v)).eventually
      (Metric.tendstoUniformly_iff.1 lim (ε / 4) (by positivity))) |> eventually_forall_ge_atTop.2] with J H lim T eJ E m close
    refine H T eJ E fun ψ a φ b d => ?_
    simp only [lt_min_iff] at d
    have k := close ψ a φ b (fun w => ?_) fun w s => ?_
    · have near (ψ) (a : ψ ∈ E) : dist (u (T.z v * value ψ v)) (Circle.exp (head (twist c T.z) T.n ψ) / Circle.exp (Y T ψ)) < ε / 4 := by
        rw [← Circle.exp_sub, sub_sub_cancel]
        simpa only [term, twist, Circle.coe_mul, coe_value ((m ψ a).1 ▸ T.prime), mul_pow, mul_assoc] using lim T.n (eJ ▸ T.le) (T.z v * value ψ v)
      grw [dist_triangle4_right _ _ (Circle.exp (head (twist c T.z) T.n ψ) / Circle.exp (Y T ψ)) (Circle.exp (head (twist c T.z) T.n φ) / Circle.exp (Y T φ)),
        dist_div_le]
      linarith [near ψ a, near φ b, show dist (Circle.exp (Y T ψ)) (Circle.exp (Y T φ)) < _ from (d none).1]
    · have := le_dist_exp (a := ψ.t w / B) (b := φ.t w / B) (by
        grw [← sub_div, abs_div, abs_sub, (m ψ a).2, (m φ b).2, abs_of_pos pB, ← two_mul, mul_div_cancel_right₀ _ pB.ne'])
      rw [← sub_div, abs_div, abs_of_pos pB] at this
      exact (div_le_div_iff_of_pos_right pB).1 (this.trans ((le_div_iff₀' two_pos).1 (d (some (.inr w))).2.2.le))
    · simpa [dist_circle, coe_value ((m ψ a).1 ▸ T.coprime w s), coe_value ((m φ b).1 ▸ T.coprime w s)] using (d (some (.inl ⟨w, s⟩))).2.1.le
  refine fun n k nk => Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun τ t => eventually_comap.2 ?_
  obtain ⟨K, A⟩ := h.approx v (n none) (Real.log_pos (lt_add_of_pos_right 1 t))
  have s := short_prod univ fun w : S => short_mono (V := {v}ᶜ) (short_zpow w.1 (n (some (.inl w)))) (by grind) le_rfl
  generalize (∑ w : S, _ : ℝ) = M at s
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (K + |k.natAbs * 2 ^ (level v + 1) + M|),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop ‖fun w => n (some (.inr w)) / B‖]
  rintro _ l x T rfl
  have two : (1 : ℝ) ≤ 2 ^ T.n := one_le_pow₀ one_le_two
  have := (A T.n T.μ T.𝔪 T.one (T.orthogonal.mono (by grw [← l, ← abs_nonneg, add_zero])) (twist c T.z) (by simp)).le T.orthogonal s
    (fun ψ => by grw [norm_prod, norm_χ_zpow_le]; simp) nk
    (by grw [← l, add_mul, ← le_mul_of_one_le_right (abs_nonneg _) two, ← le_abs_self]; linarith) (x.trans (le_mul_of_one_le_right (by positivity) two))
  rw [Real.exp_log (by positivity), add_sub_cancel_left, ← one_mul ‖_‖, ← Circle.norm_coe (T.z v ^ k), ← norm_mul, ← integral_const_mul] at this
  rwa [mem_closedBall_zero_iff, integral_congr_ae]
  filter_upwards [T.orthogonal.1] with ψ e
  have p (x : ℝ) (n : ℤ) : (Circle.exp x : ℂ) ^ n = Circle.exp (n * x) := by simp [← Complex.exp_int_mul, mul_assoc]
  have q : (Circle.exp (∑ w, ψ.t w * (n (some (.inr w)) / B)) : ℂ) = ∏ w, (Circle.exp (n (some (.inr w)) * (ψ.t w / B)) : ℂ) := by
    simp only [Circle.coe_exp, Complex.ofReal_sum, sum_mul, Complex.exp_sum, mul_div_left_comm]
  simp only [Fintype.prod_option, Fintype.prod_sum_type, Option.elim, Sum.elim_inl, Sum.elim_inr, Circle.coe_mul, Circle.coe_zpow, mul_zpow,
    coe_value (e ▸ T.prime), fun w : S => coe_value (e ▸ T.coprime w w.2), p, q, Y]
  ring

end SteinbergRankThree.Analysis.Phase

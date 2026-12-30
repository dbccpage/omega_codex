import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Curves.PeakedTheta.Defs

noncomputable section
namespace ShtukaTheory.Abelian.Peak
open Real Filter Topology Metric Finset

namespace Branch

theorem harnack {f : ℂ → ℂ} {ρ b : ℝ} (hρ : 0 < ρ) (hb : 0 < b) (hf : DifferentiableOn ℂ f (ball 0 ρ)) (h0 : f 0 = 1)
    (low : ∀ t ∈ ball 0 ρ, exp (-b) ≤ ‖f t‖) {t : ℂ} (ht : ‖t‖ ≤ ρ / 2) : ‖f t‖ ≤ exp (2 * b) := by
  have ne : ∀ t ∈ ball (0 : ℂ) ρ, f t ≠ 0 := fun t h => norm_pos_iff.1 ((exp_pos _).trans_le (low t h))
  obtain ⟨L, L0, hL⟩ := (((hf.deriv isOpen_ball).div hf ne).neg.isExactOn_ball).with_val_at 0 0
  have der : ∀ t ∈ ball (0 : ℂ) ρ, HasDerivAt (fun t => f t * Complex.exp (L t)) 0 t := fun t h => by
    refine ((hf.differentiableAt (isOpen_ball.mem_nhds h)).hasDerivAt.mul (hL t h).cexp).congr_deriv ?_
    have := ne t h
    simp only [Pi.neg_apply, Pi.div_apply]
    field_simp
    ring
  have eq : ∀ t ∈ ball (0 : ℂ) ρ, ‖f t‖ = exp (-(L t).re) := fun t h => by
    have := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) ρ).isPreconnected
      (fun t h => (der t h).differentiableAt.differentiableWithinAt) (fun t h => (der t h).deriv) h (mem_ball_self hρ)
    rw [exp_neg]
    apply eq_inv_of_mul_eq_one_left
    simpa [h0, L0, Complex.norm_exp] using congrArg (‖·‖) this
  have mem : t ∈ ball 0 ρ := mem_ball_zero_iff.2 (by linarith)
  have := Complex.borelCaratheodory_zero (f := L) hb (fun t h => (hL t h).differentiableAt.differentiableWithinAt)
    (fun t h => by simpa [eq t h] using low t h) hρ mem L0
  rw [eq t mem, exp_le_exp]
  refine ((neg_le_abs _).trans (Complex.abs_re_le_norm _)).trans (this.trans ?_)
  rw [div_le_iff₀ (by linarith)]
  nlinarith

theorem extend {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {γ h : ℂ → E} {ρ : ℝ} (hρ : 0 < ρ)
    (hγ : AnalyticAt ℂ γ 0) (hh : DifferentiableOn ℂ h (ball 0 ρ)) (eq : h =ᶠ[𝓝 0] deriv γ) :
    ∃ γ', DifferentiableOn ℂ γ' (ball 0 ρ) ∧ γ' =ᶠ[𝓝 0] γ := by
  obtain ⟨L, L0, hL⟩ := hh.isExactOn_ball.with_val_at 0 (γ 0)
  refine ⟨L, fun t h => (hL t h).differentiableAt.differentiableWithinAt, ?_⟩
  obtain ⟨ε, hε, H⟩ := eventually_nhds_iff_ball.1 (eq.and (hγ.eventually_analyticAt.and (ball_mem_nhds 0 hρ)))
  exact eventually_of_mem (ball_mem_nhds 0 hε) <| isOpen_ball.eqOn_of_deriv_eq (convex_ball (0 : ℂ) ε).isPreconnected
    (fun t h => (hL t (H t h).2.2).differentiableAt.differentiableWithinAt)
    (fun t h => (H t h).2.1.differentiableWithinAt) (fun t h => (hL t (H t h).2.2).deriv.trans (H t h).1)
    (mem_ball_self hε) L0

def maj (ρ : ℝ) (n : ℕ) (f : PowerSeries ℂ) : ℝ := ∑ m ∈ range n, ‖f.coeff m‖ * ρ ^ m

section
variable {ρ : ℝ} (hρ : 0 ≤ ρ) {n : ℕ} {f f' : PowerSeries ℂ}

theorem maj_succ_X_mul : maj ρ (n + 1) (.X * f) = ρ * maj ρ n f := by
  simp only [maj, sum_range_succ', PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_X_mul, norm_zero, zero_mul,
    add_zero, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem maj_C_le_norm (a : ℂ) : maj ρ n (PowerSeries.C a) ≤ ‖a‖ := by
  cases n <;> simp [maj, sum_range_succ']

include hρ

theorem majorant_nonneg₆ : 0 ≤ maj ρ n f := by unfold maj; positivity

theorem maj_add_le : maj ρ n (f + f') ≤ maj ρ n f + maj ρ n f' := by
  simp only [maj, ← sum_add_distrib, ← add_mul, map_add]
  gcongr
  exact norm_add_le _ _

theorem maj_mul_le_of_coeff {k : ℕ} (h : ∀ i j, i + j < k → f.coeff i ≠ 0 → f'.coeff j ≠ 0 → i < n ∧ j < n) :
    maj ρ k (f * f') ≤ maj ρ n f * maj ρ n f' := by
  let w (p : ℕ × ℕ) := ‖f.coeff p.1‖ * ρ ^ p.1 * (‖f'.coeff p.2‖ * ρ ^ p.2)
  calc _ ≤ ∑ m ∈ range k, ∑ p ∈ antidiagonal m, w p := sum_le_sum fun m _ => by
        rw [PowerSeries.coeff_mul]
        grw [norm_sum_le, sum_mul]
        exact sum_le_sum fun p hp => by rw [← mem_antidiagonal.1 hp, norm_mul]; exact le_of_eq (by simp only [w]; ring)
    _ = ∑ p ∈ (range k).biUnion antidiagonal, w p := (sum_biUnion fun a _ b _ ne => disjoint_left.2 fun p h k =>
        ne ((mem_antidiagonal.1 h).symm.trans (mem_antidiagonal.1 k))).symm
    _ ≤ ∑ p ∈ range n ×ˢ range n, w p := by
        rw [← sum_filter_ne_zero]
        refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun _ _ _ => by positivity
        obtain ⟨a, b⟩ := mem_filter.1 hp
        simpa using h p.1 p.2 (by simpa using a) (fun z => b (by simp [w, z])) fun z => b (by simp [w, z])
    _ = _ := by rw [sum_product, maj, maj, sum_mul_sum]

theorem maj_mul_le : maj ρ n (f * f') ≤ maj ρ n f * maj ρ n f' := maj_mul_le_of_coeff hρ fun _ _ _ _ _ => by omega

theorem maj_succ_mul_le (h : f.constantCoeff = 0) (h' : f'.constantCoeff = 0) :
    maj ρ (n + 1) (f * f') ≤ maj ρ n f * maj ρ n f' := maj_mul_le_of_coeff hρ fun i j _ a b => by
  have : i ≠ 0 := by rintro rfl; simp [h] at a
  have : j ≠ 0 := by rintro rfl; simp [h'] at b
  omega

theorem maj_le_one {ι : Type} [Fintype ι] {y G : ι → PowerSeries ℂ} {H : ι → ι → ι → PowerSeries ℂ} {M : ℝ} (hM : 2 ≤ M)
    (card : Fintype.card ι ≤ M) (le : ρ ≤ (M ^ 6)⁻¹) (h0 : ∀ i, (y i).constantCoeff = 0)
    (eq : ∀ i, y i = .X * G i + ∑ k, ∑ l, y k * y l * H i k l)
    (bd : ∀ n, (∀ i, maj ρ n (y i) ≤ 1) → ∀ i, maj ρ n (G i) ≤ M ∧ ∀ k l, maj ρ n (H i k l) ≤ M) (n i) :
    maj ρ n (y i) ≤ 1 := by
  have M0 : 0 < M := by linarith
  have one : (M ^ 4)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  refine le_trans ?_ one
  induction n generalizing i with
  | zero => simp [maj, M0.le]
  | succ n ih =>
    obtain ⟨a, b⟩ := bd n (fun i => (ih i).trans one) i
    have sum (u : ι → PowerSeries ℂ) (c : ℝ) (c0 : 0 ≤ c) (h : ∀ k, maj ρ (n + 1) (u k) ≤ c) :
        maj ρ (n + 1) (∑ k, u k) ≤ M * c :=
      (le_sum_of_subadditive (maj ρ (n + 1)) (by simp [maj]) (fun _ _ => maj_add_le hρ) _ _).trans <|
        (sum_le_sum fun k _ => h k).trans (by simpa using mul_le_mul_of_nonneg_right card c0)
    have term (k l : ι) : maj ρ (n + 1) (y k * y l * H i k l) ≤ (M ^ 4)⁻¹ * ((M ^ 4)⁻¹ * M) := by
      rw [mul_assoc]
      exact (maj_succ_mul_le hρ (h0 k) (by simp [h0])).trans <| mul_le_mul (ih k)
        ((maj_mul_le hρ).trans (mul_le_mul (ih l) (b k l) (majorant_nonneg₆ hρ) (by positivity))) (majorant_nonneg₆ hρ) (by positivity)
    have := sum _ _ (by positivity) fun k => sum _ _ (by positivity) (term k)
    rw [eq i]
    grw [maj_add_le hρ, this, maj_succ_X_mul, a, le]
    field_simp
    linarith

theorem exists_sum (h : ∀ n, maj ρ n f ≤ 1) : ∃ U : ℂ → ℂ, DifferentiableOn ℂ U (ball 0 ρ) ∧
    (∀ t ∈ ball 0 ρ, ‖U t‖ ≤ 1) ∧ ∀ t s, HasSum (fun m => f.coeff m * t ^ m) s → U t = s := by
  have s : Summable fun m => ‖f.coeff m‖ * ρ ^ m := summable_of_sum_range_le (fun _ => by positivity) h
  have bd (m : ℕ) (t : ℂ) (ht : t ∈ ball 0 ρ) : ‖f.coeff m * t ^ m‖ ≤ ‖f.coeff m‖ * ρ ^ m := by
    rw [norm_mul, norm_pow]
    gcongr
    exact (mem_ball_zero_iff.1 ht).le
  exact ⟨fun t => ∑' m, f.coeff m * t ^ m,
    Complex.differentiableOn_tsum_of_summable_norm s (fun _ => by fun_prop) isOpen_ball bd,
    fun t ht => (tsum_of_norm_bounded s.hasSum (bd · t ht)).trans (s.tsum_le_of_sum_range_le h), fun _ _ h => h.tsum_eq⟩

end

theorem pow_add_pow_le {B : ℝ} (hB : 2 ≤ B) {a b C : ℕ} (h : a + b + 1 ≤ C) : B ^ a + B ^ b ≤ B ^ C := by
  have B1 : 1 ≤ B := by linarith
  calc _ ≤ B ^ (a + b) + B ^ (a + b) := add_le_add (pow_le_pow_right₀ B1 (by omega)) (pow_le_pow_right₀ B1 (by omega))
    _ ≤ B ^ (a + b + 1) := by rw [← mul_two, pow_succ]; gcongr
    _ ≤ _ := pow_le_pow_right₀ B1 h

variable {ι : Type}

def Within (φ : MvPolynomial ι ℚ →+* ℂ) (B : ℝ) : Prop := 2 ≤ B ∧ ∀ i, ‖φ (.X i)‖ ≤ B

theorem const_le (a : ℝ) : ∀ᶠ C : ℕ in atTop, ∀ B : ℝ, 2 ≤ B → a ≤ B ^ C :=
  ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually_ge_atTop a).mono fun C h B hB => h.trans (by gcongr)

theorem value_le (Q : MvPolynomial ι ℚ) : ∀ᶠ C : ℕ in atTop, ∀ φ B, Within φ B → ‖φ Q‖ ≤ B ^ C := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    filter_upwards [const_le ‖(a : ℂ)‖] with C h φ B w
    rw [← RingHom.comp_apply, eq_ratCast]
    exact h B w.1
  | add p q hp hq =>
    obtain ⟨a, ha, hb⟩ := (hp.and hq).exists
    filter_upwards [eventually_ge_atTop (a + a + 1)] with C h φ B w
    grw [map_add, norm_add_le, ha φ B w, hb φ B w, pow_add_pow_le w.1 h]
  | mul_X p i hp =>
    obtain ⟨a, ha⟩ := hp.exists
    filter_upwards [eventually_ge_atTop (a + 1)] with C h φ B w
    have B1 : 1 ≤ B := by linarith [w.1]
    grw [map_mul, norm_mul, ha φ B w, w.2 i, ← pow_succ, pow_le_pow_right₀ B1 h]

theorem eval_le (Q : Polynomial (MvPolynomial ι ℚ)) :
    ∀ᶠ C : ℕ in atTop, ∀ φ B, Within φ B → ∀ t : ℂ, ‖t‖ ≤ 1 → ‖Q.eval₂ φ t‖ ≤ B ^ C := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, ha, hb⟩ := (hp.and hq).exists
    filter_upwards [eventually_ge_atTop (a + a + 1)] with C h φ B w t ht
    grw [Polynomial.eval₂_add, norm_add_le, ha φ B w t ht, hb φ B w t ht, pow_add_pow_le w.1 h]
  | monomial n a =>
    filter_upwards [value_le a] with C h φ B w t ht
    grw [Polynomial.eval₂_monomial, norm_mul, norm_pow, ht, one_pow, mul_one, h φ B w]

theorem maj_eval_le_pow {κ : Type} (Q : MvPolynomial κ (MvPolynomial ι ℚ)) :
    ∀ᶠ C : ℕ in atTop, ∀ φ B, Within φ B → ∀ ρ n (y : κ → PowerSeries ℂ), 0 ≤ ρ → (∀ i, maj ρ n (y i) ≤ 1) →
      maj ρ n (Q.eval₂ (PowerSeries.C.comp φ) y) ≤ B ^ C := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    filter_upwards [value_le a] with C h φ B w ρ n y _ _
    rw [MvPolynomial.eval₂_C]
    exact (maj_C_le_norm _).trans (h φ B w)
  | add p q hp hq =>
    obtain ⟨a, ha, hb⟩ := (hp.and hq).exists
    filter_upwards [eventually_ge_atTop (a + a + 1)] with C h φ B w ρ n y hρ hy
    grw [MvPolynomial.eval₂_add, maj_add_le hρ, ha φ B w ρ n y hρ hy, hb φ B w ρ n y hρ hy, pow_add_pow_le w.1 h]
  | mul_X p i hp =>
    filter_upwards [hp] with C h φ B w ρ n y hρ hy
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
    exact (maj_mul_le hρ).trans ((mul_le_of_le_one_right (majorant_nonneg₆ hρ) (hy i)).trans (h φ B w ρ n y hρ hy))

variable {ℓ : ℕ} [Fact ℓ.Prime] {g : ℕ} {X : Family ℓ g} {P : Patch X}

theorem localHeight_nonneg [Fintype ι] (x : ι → Qbar) (v : AlgebraicPrime) : 0 ≤ localHeight x v :=
  sum_nonneg fun _ _ => log_nonneg (le_max_left _ _)

theorem within (x) {v : AlgebraicPrime} {e : Qbar →+* ℂ} (he : ∀ a, v.abs a = ‖e a‖) :
    Within (e.comp (P.ev x)) (exp (localHeight (P.coord x) v + 1)) := by
  refine ⟨by linarith [add_one_le_exp (localHeight (P.coord x) v + 1), localHeight_nonneg (P.coord x) v], fun i => ?_⟩
  have : log (max 1 (v.abs (P.coord x i))) ≤ localHeight (P.coord x) v :=
    single_le_sum (f := fun i => log (max 1 (v.abs (P.coord x i)))) (fun _ _ => log_nonneg (le_max_left _ _)) (mem_univ i)
  calc _ = v.abs (P.coord x i) := by simp [Patch.ev, he]
    _ ≤ _ := (le_max_right 1 _).trans (le_exp_of_log_le (by linarith))

theorem exists_disc (S : P.Standard) : ∃ C : ℕ, ∀ x (e : Qbar →+* ℂ) (T : AnalyticStructureAt P x e) B, P.In x → Within (e.comp (P.ev x)) B →
    (∀ t ∈ ball 0 (B ^ C)⁻¹, (P.δ.map (P.ev x)).eval₂ e t ≠ 0) ∧ ∀ i, ∃ U : ℂ → ℂ,
      DifferentiableOn ℂ U (ball 0 (B ^ C)⁻¹) ∧ (∀ t ∈ ball 0 (B ^ C)⁻¹, ‖U t‖ ≤ 1) ∧
      ∀ᶠ t in 𝓝 0, U t = T.point (T.γ t) ((P.tower x).y i) := by
  choose G H eq using S.parameter
  obtain ⟨u, hu⟩ := S.unit
  obtain ⟨C, two, card, bu, bδ, bG, bH⟩ := ((const_le 2).and <| (const_le (Fintype.card (Fin (P.r + 1)))).and <|
    (value_le u).and <| (eval_le P.δ.divX).and <| (eventually_all.2 fun i => maj_eval_le_pow (G i)).and <|
    eventually_all.2 fun i => eventually_all.2 fun k => eventually_all.2 fun l => maj_eval_le_pow (H i k l)).exists
  refine ⟨C * 6, fun x e T B hx w => ?_⟩
  have hM := two B w.1
  rw [pow_mul]
  have hρ : 0 ≤ ((B ^ C) ^ 6)⁻¹ := by positivity
  refine ⟨fun t ht z => ?_, fun i => ?_⟩
  · have M1 : 1 ≤ B ^ C := by linarith
    rw [mem_ball_zero_iff] at ht
    have t1 : ‖t‖ ≤ 1 := ht.le.trans (inv_le_one_of_one_le₀ (one_le_pow₀ M1))
    rw [Polynomial.eval₂_map, ← P.δ.divX_mul_X_add, Polynomial.eval₂_add, Polynomial.eval₂_mul_X, Polynomial.eval₂_C,
      add_eq_zero_iff_eq_neg'] at z
    have one : ‖e.comp (P.ev x) (u * P.δ.coeff 0)‖ = 1 := by rw [RingHom.comp_apply, hu x hx]; simp
    rw [map_mul, z, norm_mul, norm_neg, norm_mul] at one
    refine one.not_lt ?_
    grw [bu _ B w, bδ _ B w t t1]
    calc _ = (B ^ C) ^ 2 * ‖t‖ := by ring
      _ ≤ (B ^ C) ^ 6 * ‖t‖ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ M1 (by norm_num)) (norm_nonneg _)
      _ < 1 := by rwa [← lt_inv_mul_iff₀ (by positivity), mul_one]
  · let τ : (P.tower x).A →+* PowerSeries ℂ := (PowerSeries.map e).comp (P.tower x).taylor.toRingHom
    have gen := S.generic hx
    have τt : τ (P.tower x).t = .X := by simp [τ, gen.taylor_t]
    have τc : τ.comp ((algebraMap Qbar (P.tower x).A).comp (P.ev x)) = PowerSeries.C.comp (e.comp (P.ev x)) :=
      RingHom.ext fun a => by simp [τ]
    have := maj_le_one hρ (y := τ ∘ (P.tower x).y) hM (card B w.1) le_rfl
      (fun i => (congrArg e (gen.origin i)).trans (map_zero e))
      (G := fun i => (G i).eval₂ (PowerSeries.C.comp (e.comp (P.ev x))) (τ ∘ (P.tower x).y))
      (H := fun i k l => (H i k l).eval₂ (PowerSeries.C.comp (e.comp (P.ev x))) (τ ∘ (P.tower x).y))
      (fun i => (congrArg τ (eq i x hx)).trans <| by
        simp only [map_add, map_mul, map_sum, τt, MvPolynomial.eval₂_comp_left, τc, Function.comp_apply])
      fun n h i => ⟨bG i _ B w _ n _ hρ h, fun k l => bH i k l _ B w _ n _ hρ h⟩
    obtain ⟨U, a, b, c⟩ := exists_sum hρ (this · i)
    exact ⟨U, a, b, (T.hasSum ((P.tower x).y i)).mono fun t h => c t _ (by simpa [τ] using h.2)⟩

end Branch

open Branch in
theorem branches {ℓ : ℕ} [Fact ℓ.Prime] {g : ℕ} {X : Family ℓ g} {P : Patch X} (S : P.Standard) : Branches P := by
  obtain ⟨K, hK⟩ := exists_disc S
  refine fun C => ⟨K + C + 1, fun x v e T hx he cmp => ?_⟩
  obtain ⟨hδ, hU⟩ := hK x e T _ hx (within x he)
  have c1 : 1 ≤ localHeight (P.coord x) v + 1 := by linarith [Branch.localHeight_nonneg (P.coord x) v]
  generalize localHeight (P.coord x) v + 1 = c at *
  rw [← exp_nat_mul, ← exp_neg] at hδ hU
  have K0 : 0 ≤ K * c := by positivity
  have C0 : 0 ≤ C * c := by positivity
  have half : exp (-((K + C + 1 : ℕ) * c)) ≤ exp (-(K * c)) / 2 := by
    grw [le_div_iff₀ two_pos, exp_one_gt_two.le, ← exp_add, exp_le_exp]
    push_cast
    linarith
  have hρ := exp_pos (-(K * c))
  generalize exp (-(K * c)) = ρ at *
  choose U dU bU eU using hU
  have on : ∀ᶠ t in 𝓝 0, T.γ t ∈ T.curve := (T.hasSum 0).mono fun _ h => h.1
  have ext (f : (P.tower x).A) (hf : f ∈ (P.tower x).level 0) :
      ∃ V : ℂ → ℂ, DifferentiableOn ℂ V (ball 0 ρ) ∧ ∀ᶠ t in 𝓝 0, V t = T.point (T.γ t) f := by
    rw [(S.generic hx).level_zero] at hf
    induction hf using Algebra.adjoin_induction with
    | mem _ h => obtain ⟨i, rfl⟩ := h; exact ⟨U i, dU i, eU i⟩
    | algebraMap a => exact ⟨fun _ => e a, differentiableOn_const _, on.mono fun t h => (T.point_const a _ h).symm⟩
    | add _ _ _ _ a b =>
      obtain ⟨⟨V, d, a⟩, V', d', b⟩ := And.intro a b
      exact ⟨_, d.add d', by filter_upwards [a, b] with t a b; simp [a, b]⟩
    | mul _ _ _ _ a b =>
      obtain ⟨⟨V, d, a⟩, V', d', b⟩ := And.intro a b
      exact ⟨_, d.mul d', by filter_upwards [a, b] with t a b; simp [a, b]⟩
  obtain ⟨n, w, f, hf⟩ := T.differential
  choose V dV eV using fun i => ext _ (f i).2
  obtain ⟨γ, dγ, eγ⟩ := Branch.extend (h := fun t => ((P.δ.map (P.ev x)).eval₂ e t)⁻¹ • ∑ i, V i t • w i) hρ T.analyticAt
    (.fun_smul (.fun_inv (by simp only [Polynomial.eval₂_eq_eval_map]; exact Polynomial.differentiableOn _) hδ)
      (.fun_sum fun i _ => (dV i).smul_const _)) <| by
    filter_upwards [hf, eventually_all.2 eV, ball_mem_nhds 0 hρ] with t a b c
    simp only [b, ← a, inv_smul_smul₀ (hδ t c)]
  have dθ (i : Option (Fin (P.r + 1))) : DifferentiableOn ℂ (fun t => T.θ i (γ t)) (ball 0 ρ) :=
    (T.isTheta i).differentiable.comp_differentiableOn dγ
  have ratio (i : Fin (P.r + 1)) : Set.EqOn (fun t => T.θ (some i) (γ t)) (fun t => U i t * T.θ none (γ t)) (ball 0 ρ) :=
    ((dθ _).analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
      (((dU i).fun_mul (dθ _)).analyticOnNhd isOpen_ball) (convex_ball _ _).isPreconnected (mem_ball_self hρ) <| by
      filter_upwards [on, eU i, eγ] with t a b c
      rw [b, c, T.point_y i _ a, div_mul_cancel₀ _ (T.θ_ne _ a)]
  have low (t : ℂ) (ht : t ∈ ball 0 ρ) : exp (3 * π * ‖γ t‖ ^ 2 - C * c) ≤ ‖T.θ none (γ t)‖ := by
    obtain ⟨_ | i, h⟩ := (cmp (γ t)).2
    · exact h
    · refine h.trans ((congrArg (‖·‖) (ratio i ht)).trans_le ?_)
      grw [norm_mul, bU i t ht, one_mul]
  have mem (t : ℂ) (ht : ‖t‖ ≤ exp (-((K + C + 1 : ℕ) * c))) : t ∈ ball 0 ρ := mem_ball_zero_iff.2 (by linarith)
  refine ⟨γ, fun t ht => dγ.analyticOnNhd isOpen_ball t (mem t ht), eγ, fun t ht => ?_,
    fun t ht => (exp_le_exp.2 (by push_cast; linarith)).trans (low t (mem t ht))⟩
  have := (low t (mem t ht)).trans <| harnack (b := C * c + 1) hρ (by linarith) (dθ none)
    (by simp only [eγ.self_of_nhds, T.γ_zero, T.θ_zero])
    (fun t ht => (exp_le_exp.2 (by linarith [show 0 ≤ 3 * π * ‖γ t‖ ^ 2 by positivity])).trans (low t ht)) (ht.trans half)
  rw [exp_le_exp] at this
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right pi_gt_three.le (sq_nonneg ‖γ t‖), sq_nonneg (‖γ t‖ - 1 / 6)]

end ShtukaTheory.Abelian.Peak

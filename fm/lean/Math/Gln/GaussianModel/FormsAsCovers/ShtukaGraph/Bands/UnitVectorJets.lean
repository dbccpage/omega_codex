import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Bands.FourierBarrier

namespace FormsAsCovers.Graph.GraphBandOrders
open Grand Grand.Entry Real MeasureTheory Finset
open FormsAsCovers.Tube (ι ι_apply)
open scoped SchwartzMap RealInnerProductSpace ContDiff
noncomputable section
variable {d : ℕ} {f g : Euc (Fin d) → ℝ} {x y w : Euc (Fin d)} {a b a' b' : ℝ}
local notation "V" => Euc (Fin d)

structure Germ (x w : V) (f : V → ℝ) (a b : ℝ) : Prop where
  eq : f x = a
  deriv : HasDerivAt (fun t : ℝ => f (x + t • w)) b 0

namespace Germ
theorem congr (h : Germ x w f a b) (p : a = a') (q : b = b') : Germ x w f a' b' := p ▸ q ▸ h
theorem const (c : ℝ) : Germ x w (fun _ => c) c 0 := ⟨rfl, hasDerivAt_const ..⟩
theorem add (h : Germ x w f a b) (k : Germ x w g a' b') : Germ x w (fun x => f x + g x) (a + a') (b + b') := ⟨by rw [h.eq, k.eq], h.deriv.add k.deriv⟩
theorem sub (h : Germ x w f a b) (k : Germ x w g a' b') : Germ x w (fun x => f x - g x) (a - a') (b - b') := ⟨by rw [h.eq, k.eq], h.deriv.sub k.deriv⟩
theorem smul (h : Germ x w f a b) (c : ℝ) : Germ x w (fun x => c * f x) (c * a) (c * b) := ⟨by rw [h.eq], h.deriv.const_mul c⟩
theorem div (h : Germ x w f a b) (c : ℝ) : Germ x w (fun x => f x / c) (a / c) (b / c) := ⟨by rw [h.eq], h.deriv.div_const c⟩

theorem mul (h : Germ x w f a b) (k : Germ x w g a' b') : Germ x w (fun x => f x * g x) (a * a') (b * a' + a * b') :=
  ⟨by rw [h.eq, k.eq], by simpa [h.eq, k.eq] using h.deriv.fun_mul k.deriv⟩

theorem sum {f : Fin d → V → ℝ} {a b : Fin d → ℝ} (h : ∀ i, Germ x w (f i) (a i) (b i)) : Germ x w (∑ i, f i ·) (∑ i, a i) (∑ i, b i) :=
  ⟨by simp [(h _).eq], .fun_sum fun i _ => (h i).deriv⟩

theorem plus (h : Germ (x + y) w f a b) : Germ x w (fun x => f (x + y)) a b := ⟨h.eq, by simpa only [add_right_comm] using h.deriv⟩
theorem minus (h : Germ (x - y) w f a b) : Germ x w (fun x => f (x - y)) a b := ⟨h.eq, by simpa only [add_sub_right_comm] using h.deriv⟩
theorem coord (i) : Germ x w (· i) (x i) (w i) := ⟨rfl, by simpa using hasDerivAt_mul_const (w i)⟩

theorem comp {q : ℝ → ℝ} (h : Germ x w f a b) (k : HasDerivAt q a' a) : Germ x w (fun x => q (f x)) (q a) (a' * b) :=
  ⟨by rw [h.eq], k.comp_of_eq 0 h.deriv (by simp [h.eq])⟩

theorem of_fderiv {L} (h : HasFDerivAt (𝕜 := ℝ) f L x) : Germ x w f (f x) (L w) := ⟨rfl, h.hasLineDerivAt w⟩

theorem cos_sin_two_pi_mul_int (m : ℤ) : Real.cos (2 * π * m) = 1 ∧ Real.sin (2 * π * m) = 0 := by
  rw [mul_comm]; exact ⟨cos_int_mul_two_pi m, (sin_periodic.int_mul_eq m).trans sin_zero⟩

protected theorem cos (v i) : Germ (ι v) w (fun x => cos (2 * π * ⟪x, axis i⟫)) 1 0 := by
  simpa [cos_sin_two_pi_mul_int] using ((coord (x := ι v) (w := w) i).smul (2 * π)).comp (hasDerivAt_cos _)

protected theorem sin (v i) : Germ (ι v) w (fun x => sin (2 * π * x i)) 0 (2 * π * w i) := by
  simpa [cos_sin_two_pi_mul_int] using ((coord (x := ι v) (w := w) i).smul (2 * π)).comp (hasDerivAt_sin _)
end Germ

theorem exists_coord_mul (F : 𝓢(V, ℝ)) (i : Fin d) : ∃ G : 𝓢(V, ℝ), ∀ u, G u = u i * F u :=
  ⟨SchwartzMap.smulLeftCLM ℝ (EuclideanSpace.proj (𝕜 := ℝ) i) F, SchwartzMap.smulLeftCLM_apply_apply (ContinuousLinearMap.hasTemperateGrowth _) F⟩

theorem germ_integral (F : 𝓢(V, ℝ)) {q q' : ℝ → ℝ} (h : ∀ t, HasDerivAt q (q' t) t) (c' : Continuous q') (l : ∀ t, |q t| ≤ 1) (l' : ∀ t, |q' t| ≤ 1) :
    Germ x w (fun x => ∫ u, q (2 * π * ⟪x, u⟫) * F u) (∫ u, q (2 * π * ⟪x, u⟫) * F u) (∑ i, 2 * π * w i * ∫ u, q' (2 * π * ⟪x, u⟫) * (u i * F u)) := by
  have c : Continuous q := continuous_iff_continuousAt.2 fun t => (h t).continuousAt
  choose G e using exists_coord_mul F
  simp only [← e, ← integral_const_mul]
  rw [← integral_finsetSum _ fun i _ => ((G i).integrable.bdd_mul (c := 1) (by fun_prop) (.of_forall fun _ => l' _)).const_mul _]
  simp only [mul_left_comm _ (q' _), ← mul_sum]
  refine ⟨rfl, (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := (0 : ℝ)) (F := fun t u => q (2 * π * ⟪x + t • w, u⟫) * F u)
    (F' := fun t u => q' (2 * π * ⟪x + t • w, u⟫) * ∑ i, 2 * π * w i * G i u) (bound := fun u => ‖∑ i, 2 * π * w i * G i u‖) Filter.univ_mem
    (.of_forall fun _ => by fun_prop) (F.integrable.bdd_mul (c := 1) (by fun_prop) (.of_forall fun _ => l _)) (Continuous.aestronglyMeasurable (by fun_prop))
    (.of_forall fun u t _ => by rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (l' _))
    (integrable_finsetSum _ fun i _ => (G i).integrable.const_mul _).norm (.of_forall fun u t _ => ?_)).2.congr_deriv (by simp)⟩
  simp only [inner_add_left, real_inner_smul_left]
  refine (((h _).comp t (((hasDerivAt_mul_const ⟪w, u⟫).const_add ⟪x, u⟫).const_mul (2 * π))).mul_const (F u)).congr_deriv ?_
  rw [mul_assoc]; congr 1
  simp only [e, PiLp.inner_apply, mul_sum, sum_mul]; congr with i; simp; ring

def delta (v : Fin d → ℤ) : ℝ := if v = 0 then 1 else 0

theorem delta_eq (v : Fin d → ℤ) : delta v = ∏ i, if v i = 0 then 1 else 0 := by simp [delta, prod_ite_zero, funext_iff]

theorem exists_partition_one : ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ (∀ t, ρ t ∈ Set.Icc 0 1 ∧ ρ (-t) = ρ t) ∧ ρ 0 = 1 ∧ (∀ t, 1 ≤ |t| → ρ t = 0) ∧
    ∀ m : ℤ, ∫ t : ℝ, Complex.exp (2 * π * Complex.I * m * t) * ρ t = ((if m = 0 then 1 else 0 : ℝ) : ℂ) := by
  have s (t) : smoothTransition (1 - t) = 1 - smoothTransition t := by
    have := smoothTransition.pos_denom t
    simp only [smoothTransition, sub_sub_cancel, add_comm (expNegInvGlue (1 - t))]; field_simp; ring
  have z (t : ℝ) (h : 1 ≤ |t|) : smoothTransition (t + 1) - smoothTransition t = 0 := by
    obtain h | h := le_abs.1 h
    · rw [smoothTransition.one_of_one_le h, smoothTransition.one_of_one_le (by linarith), sub_self]
    · rw [smoothTransition.zero_of_nonpos, smoothTransition.zero_of_nonpos] <;> linarith
  refine ⟨fun t => smoothTransition (t + 1) - smoothTransition t, by fun_prop, fun t => ⟨⟨sub_nonneg.2 (smoothTransition.monotone (by simp)),
    by linarith [smoothTransition.le_one (t + 1), smoothTransition.nonneg t]⟩, by have := s t; have := s (t + 1); grind⟩, by simp, z, fun m => ?_⟩
  have int {f : ℝ → ℂ} {a b} (c : Continuous f := by fun_prop) : IntervalIntegrable f volume a b := c.intervalIntegrable ..
  rw [← intervalIntegral.integral_eq_integral_of_support_subset (a := 0 - 1) (b := 1) fun t h => by
      have := mt (z t) (Complex.ofReal_ne_zero.1 (right_ne_zero_of_mul h)); grind,
    ← intervalIntegral.integral_add_adjacent_intervals (b := 1 - 1) int int, ← intervalIntegral.integral_comp_sub_right, sub_self,
    ← intervalIntegral.integral_add int int, intervalIntegral.integral_congr (g := fun t : ℝ => Complex.exp (2 * π * Complex.I * m * t))]
  · split_ifs with h
    · simp [h]
    rw [integral_exp_mul_complex (by simpa)]; simp [mul_comm _ (m : ℂ)]
  intro t h
  rw [Set.uIcc_of_le zero_le_one] at h
  simp [smoothTransition.zero_of_nonpos (sub_nonpos.2 h.2), smoothTransition.one_of_one_le (le_add_of_nonneg_left h.1), mul_sub, Complex.exp_sub, mul_comm _ (m : ℂ)]

variable (d) in
theorem exists_partition : ∃ f g : V → ℝ, IsPair f g ∧ ∀ v, g (ι v) = delta v ∧ ∀ w, Germ (ι v) w f (delta v) 0 := by
  obtain ⟨ρ, c, l, one, z, e⟩ := exists_partition_one
  have c' : ContDiff ℝ ∞ fun x : V => ∏ i, ρ (x i) := by fun_prop
  have s : HasCompactSupport fun x : V => ∏ i, ρ (x i) := .intro (isCompact_closedBall 0 d) fun x h => by
    contrapose! h
    exact mem_closedBall_zero_iff.2 <| (Test.norm_le_sum_abs _).trans <|
      (sum_le_sum (g := 1) fun i m => le_of_not_ge fun k => h (prod_eq_zero m (z _ k))).trans (by simp)
  refine ⟨fun x => ∏ i, ρ (x i), _, ⟨⟨s.toSchwartzMap c', rfl⟩, by simp [l], fun _ => rfl⟩, fun v => ⟨?_, fun w => ?_⟩⟩
  · have := integral_fintype_prod_volume_eq_prod fun i (t : ℝ) => Complex.exp (2 * π * Complex.I * v i * t) * ρ t
    have k (u : V) : ∏ i, Complex.exp (2 * π * Complex.I * v i * u i) * ρ (u i) = Complex.exp ((2 * π * ⟪ι v, u⟫ : ℝ) * Complex.I) * (∏ i, ρ (u i) : ℝ) := by
      rw [real_inner_comm, FormsAsCovers.Tube.inner_ι, prod_mul_distrib, ← Complex.exp_sum]; push_cast; rw [mul_sum, sum_mul]; congr 3 with i; ring
    rw [← (PiLp.volume_preserving_ofLp (Fin d)).integral_comp (MeasurableEquiv.toLp 2 _).symm.measurableEmbedding] at this
    simp only [e, k] at this
    rw [← Complex.ofReal_prod, ← delta_eq] at this
    refine Eq.trans ?_ ((integral_re (Continuous.integrable_of_hasCompactSupport (by have := c.continuous; fun_prop)
      (s.comp_left Complex.ofReal_zero).mul_left)).trans (congrArg Complex.re this))
    simp only [Pi.mul_apply, Function.comp_apply, RCLike.re_to_complex, Complex.re_mul_ofReal, Complex.exp_ofReal_mul_I_re]
  have k : ∏ i, ρ (ι v i) = delta v := by
    rw [delta_eq]; congr with i; split_ifs with h
    · simpa [h]
    · exact z _ (by simpa using mod_cast Int.one_le_abs h)
  refine (Germ.of_fderiv (c'.differentiable (by simp) _).hasFDerivAt).congr k ?_
  rw [delta] at k; split_ifs at k
  · rw [IsLocalMax.fderiv_eq_zero (f := fun x : V => ∏ i, ρ (x i)) (.of_forall fun x => (prod_le_one₀ (fun _ _ => (l _).1.1) fun _ _ => (l _).1.2).trans k.ge)]; rfl
  · rw [IsLocalMin.fderiv_eq_zero (f := fun x : V => ∏ i, ρ (x i)) (.of_forall fun x => k.le.trans (prod_nonneg fun _ _ => (l _).1.1))]; rfl

def unit (v : Fin d → ℤ) : ℝ := ∑ i, (delta (v + Pi.single i 1) + delta (v - Pi.single i 1))

theorem hasSum_unit : HasSum (unit (d := d)) (2 * d) := by
  convert hasSum_sum (s := univ) fun (i : Fin d) _ => (hasSum_ite_eq (-Pi.single i 1 : Fin d → ℤ) (1 : ℝ)).add (hasSum_ite_eq (Pi.single i 1 : Fin d → ℤ) (1 : ℝ)) using 1
  · ext; simp [unit, delta, sub_eq_zero, add_eq_zero_iff_eq_neg]
  · simp; ring

theorem unit_cases (v : Fin d → ℤ) : ‖ι v‖ = 1 ∧ unit v = 1 ∨ unit v = 0 ∧ (v = 0 ∨ 2 ≤ ‖ι v‖ ^ 2) := by
  have N : ‖ι v‖ ^ 2 = (∑ i, v i ^ 2 : ℤ) := by simp [EuclideanSpace.real_norm_sq_eq]
  have D (v : Fin d → ℤ) : delta v = if ‖ι v‖ ^ 2 = 0 then 1 else 0 := by simp [delta]
  by_cases h : ‖ι v‖ = 1
  · have one : ∑ i, v i ^ 2 = 1 := by rw [h] at N; exact mod_cast N.symm
    refine .inl ⟨h, .trans (sum_congr (g := fun i => (v i : ℝ) ^ 2) rfl fun i m => ?_) (mod_cast one)⟩
    obtain ⟨a, b⟩ := abs_le.1 ((sq_le_one_iff_abs_le_one _).1 ((single_le_sum (fun i _ => sq_nonneg (v i)) m).trans one.le))
    rw [D, D, map_add, map_sub, ← axis, norm_add_sq_real, norm_sub_sq_real, h, inner_axis, norm_axis, ι_apply]
    interval_cases v i <;> norm_num
  refine .inr ⟨sum_eq_zero fun i _ => ?_, or_iff_not_imp_left.2 fun z => ?_⟩
  · rw [delta, delta, ite_eq_right, ite_eq_right, add_zero]
    · exact fun e => h (sub_eq_zero.1 e ▸ norm_axis i)
    · exact fun e => h (by rw [eq_neg_of_add_eq_zero_left e, map_neg, norm_neg]; exact norm_axis i)
  have a : 0 < ‖ι v‖ ^ 2 := pow_pos (by simpa) 2
  have b : ‖ι v‖ ^ 2 ≠ 1 := by rwa [Ne, pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]
  rw [N] at a b ⊢; norm_cast at a b ⊢; omega

def Jet (f : V → ℝ) (a b : ℝ) : Prop := ∀ v w, Germ (ι v) w f (a * unit v) (b * (unit v * ⟪ι v, w⟫))

variable (d) in
theorem exists_jets [NeZero d] : ∃ f g : V → ℝ, IsPair f g ∧ Jet f (2 * d)⁻¹ (-2⁻¹) ∧ Jet g (2 * d)⁻¹ 0 := by
  have n : (d : ℝ) ≠ 0 := NeZero.ne _
  obtain ⟨ρ, η, p, k⟩ := exists_partition d
  obtain ⟨ρ, rfl⟩ := p.schwartz
  choose G e using exists_coord_mul ρ
  have q (i) : IsPair (fun x => (G i (x + axis i) - G i (x - axis i)) / 2) fun x => sin (2 * π * x i) * ∫ u, sin (2 * π * ⟪x, u⟫) * G i u := by
    obtain ⟨A, a⟩ := exists_shift (G i) (axis i)
    obtain ⟨B, b⟩ := exists_shift (G i) (-axis i)
    have odd (u) : G i (-u) = -G i u := by simp [e, p.even]
    refine ⟨⟨(2⁻¹ : ℝ) • (A - B), by ext; simp [a, b, sub_eq_add_neg]; ring⟩, fun u => ?_, fun ξ => ?_⟩
    · rw [← neg_add', neg_add_eq_sub, ← neg_sub u, odd, odd]; ring
    rw [← integral_const_mul]
    convert integral_shifts (G i) (axis i) ξ 2⁻¹ (-2⁻¹) using 3
    · ring
    · rw [cos_add, cos_sub, inner_axis]; ring
  have P := ((IsPair.sum univ fun i => p.shift (axis i)).mul (d : ℝ)⁻¹).add (.sum univ q)
  have mean {f : V → ℝ} (h : ∀ v w, Germ (ι v) w f (delta v) 0) : Jet (fun x => (d : ℝ)⁻¹ * ∑ i, (f (x + axis i) + f (x - axis i)) / 2) (2 * d)⁻¹ 0 := fun v w =>
    ((Germ.sum fun i => ((map_add ι v _ ▸ h (v + Pi.single i 1) w).plus.add (map_sub ι v _ ▸ h (v - Pi.single i 1) w).minus).div 2).smul _).congr
      (by rw [← sum_div, ← unit]; ring) (by simp)
  refine ⟨_, _, (IsPair.sum univ fun i => P.isPair_cos_mul (axis i)).mul (d : ℝ)⁻¹, fun v w => ?_, mean (f := fun x => _ * ∑ i, cos (2 * π * ⟪x, axis i⟫) * η x +
    ∑ i, sin (2 * π * x i) * ∫ u, sin (2 * π * ⟪x, u⟫) * G i u) fun v w => ?_⟩
  · have g (i v) : Germ (ι v) w (G i) 0 (w i * delta v) := by
      rw [funext (e i)]; exact ((Germ.coord i).mul ((k v).2 w)).congr (by simp +contextual [delta]) (by simp)
    have s := (Germ.sum fun i => ((map_add ι v _ ▸ g i (v + Pi.single i 1)).plus.sub (map_sub ι v _ ▸ g i (v - Pi.single i 1)).minus).div 2).congr
      (a' := 0) (b' := -2⁻¹ * (unit v * ⟪ι v, w⟫)) (by simp) (by
        rw [unit, sum_mul, mul_sum]; congr with i
        have z (v) : delta v * ⟪ι v, w⟫ = 0 := by simp +contextual [delta]
        have a := z (v + Pi.single i 1); have b := z (v - Pi.single i 1)
        rw [map_add, ← axis, inner_add_left, axis_inner] at a; rw [map_sub, ← axis, inner_sub_left, axis_inner] at b
        linarith)
    exact ((Germ.sum fun i => (Germ.cos v i).mul ((mean (fun v => (k v).2) v w).add s)).smul _).congr (by simp [n]) (by simp [n])
  have h := germ_integral (x := ι v) (w := w) ρ hasDerivAt_cos (by fun_prop) abs_cos_le_one (by simpa using abs_sin_le_one)
  simp only [p.eq, (k v).1] at h
  exact (((Germ.sum fun i => (Germ.cos v i).mul h).smul _).add (Germ.sum fun i => (Germ.sin v i).mul
    (germ_integral (G i) hasDerivAt_sin (by fun_prop) abs_sin_le_one abs_cos_le_one))).congr (by simp [n]) (by simp [n, e, integral_neg])

end
end FormsAsCovers.Graph.GraphBandOrders

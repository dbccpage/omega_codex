import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.Defs

noncomputable section
namespace AbelianMotives.ClassicalResults₂.SiegelFamily
open ShtukaTheory.Abelian Matrix Complex Filter Topology Metric
open scoped Real

namespace ThetaSeriesConvergence
variable {g : ℕ}

theorem osgood (h : AppellHumbert₂.StOsgood) {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] {U : Set V}
    {f : V → ℂ} (hU : IsOpen U) (hd : DifferentiableOn ℂ f U) : AnalyticOnNhd ℂ f U := by
  intro x hx
  let e : V ≃L[ℂ] AppellHumbert₂.E (Module.finrank ℂ V) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  have h1 := h _ (e.symm ⁻¹' U) (fun w => f (e.symm w)) (hU.preimage e.symm.continuous)
    (hd.comp e.symm.differentiable.differentiableOn fun _ h => h) (e x) (by simpa using hx)
  have h2 := h1.comp (e.toContinuousLinearMap.analyticAt x)
  convert h2 using 1
  funext v
  simp

theorem differentiableAt_tsum_exp {V ι : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (L : ι → V →L[ℂ] ℂ) (p : V)
    {r : ℝ} (hr : 0 < r) (hs : Summable fun i => Real.exp ((L i p).re + 2 * r * ‖L i‖)) :
    DifferentiableAt ℂ (fun v => ∑' i, exp (L i v)) p := by
  have h0 : Summable fun i => exp (L i p) := by
    refine hs.of_norm_bounded fun i => ?_
    rw [norm_exp]
    exact Real.exp_le_exp.2 (le_add_of_nonneg_right (by positivity))
  refine (hasFDerivAt_tsum_of_isPreconnected (f' := fun i v => exp (L i v) • L i) (hs.mul_right r⁻¹) isOpen_ball
    (convex_ball p r).isPreconnected (fun i v _ => (L i).hasFDerivAt.cexp) (fun i v hv => ?_) (mem_ball_self hr) h0
    (mem_ball_self hr)).differentiableAt
  have h1 : (L i v).re ≤ (L i p).re + r * ‖L i‖ := by
    have h2 : (L i (v - p)).re ≤ ‖L i‖ * r := (re_le_norm _).trans <| ((L i).le_opNorm _).trans <|
      mul_le_mul_of_nonneg_left (mem_ball_iff_norm.1 hv).le (norm_nonneg _)
    rw [map_sub, sub_re] at h2
    linarith
  have h3 : ‖L i‖ ≤ Real.exp (r * ‖L i‖) * r⁻¹ := by
    rw [le_mul_inv_iff₀ hr]
    linarith [Real.add_one_le_exp (r * ‖L i‖)]
  rw [norm_smul, norm_exp]
  calc _ ≤ Real.exp ((L i p).re + r * ‖L i‖) * (Real.exp (r * ‖L i‖) * r⁻¹) :=
        mul_le_mul (Real.exp_le_exp.2 h1) h3 (norm_nonneg _) (Real.exp_pos _).le
    _ = _ := by rw [← mul_assoc, ← Real.exp_add]; congr 2; ring

theorem summable_int : Summable fun n : ℤ => Real.exp (-|(n : ℝ)|) := by
  refine Summable.of_nat_of_neg ?_ ?_ <;> simpa using Real.summable_exp_neg_nat

theorem summable_prod {f : ℤ → ℝ} (hf : Summable f) (h0 : ∀ n, 0 ≤ f n) : Summable fun ν : Fin g → ℤ => ∏ i, f (ν i) := by
  classical
  refine summable_of_sum_le (c := ∏ _i : Fin g, ∑' n, f n) (fun ν => Finset.prod_nonneg fun i _ => h0 _) fun S => ?_
  calc _ ≤ ∑ ν ∈ Fintype.piFinset fun i => S.image fun ν => ν i, ∏ i, f (ν i) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun ν hν => Fintype.mem_piFinset.2 fun i => Finset.mem_image_of_mem _ hν)
          fun ν _ _ => Finset.prod_nonneg fun i _ => h0 _
    _ = ∏ i, ∑ n ∈ S.image fun ν => ν i, f n := (Finset.prod_univ_sum _ fun _ n => f n).symm
    _ ≤ _ := Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun n _ => h0 n)
          fun i _ => hf.sum_le_tsum _ fun n _ => h0 n

theorem summable_gauss (b : Fin g → ℝ) {δ : ℝ} (hδ : 0 < δ) (R : ℝ) : Summable fun ν : Fin g → ℤ =>
    Real.exp (-(δ * ‖fun i => (ν i : ℝ) + b i‖ ^ 2) + R * ‖fun i => (ν i : ℝ) + b i‖) := by
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun ν => ?_)
    ((summable_prod (g := g) summable_int fun _ => (Real.exp_pos _).le).mul_left
      (Real.exp ((R + g) ^ 2 / (4 * δ) + g * ‖b‖)))
  rw [← Real.exp_sum, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 : ∀ i, -(‖fun i => (ν i : ℝ) + b i‖ + ‖b‖) ≤ -|(ν i : ℝ)| := fun i => by
    have h2 : |(ν i : ℝ) + b i| ≤ ‖fun i => (ν i : ℝ) + b i‖ := norm_le_pi_norm (fun i => (ν i : ℝ) + b i) i
    have h3 : |b i| ≤ ‖b‖ := norm_le_pi_norm b i
    have h4 := abs_sub ((ν i : ℝ) + b i) (b i)
    rw [add_sub_cancel_right] at h4
    linarith
  have h5 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h1 i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h5
  generalize ‖fun i => (ν i : ℝ) + b i‖ = N at *
  have h6 : (R + g) * N - δ * N ^ 2 ≤ (R + g) ^ 2 / (4 * δ) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (R + g - 2 * δ * N)]
  linarith

theorem norm_lin_le (x : Fin g → ℝ) (z : Fin g → ℂ) : ‖∑ i, (x i : ℂ) * z i‖ ≤ g * ‖x‖ * ‖z‖ := by
  refine (norm_sum_le_of_le _ (n := fun _ => ‖x‖ * ‖z‖) fun i _ => ?_).trans (by simp [mul_assoc])
  rw [norm_mul, norm_real]
  exact mul_le_mul (norm_le_pi_norm x i) (norm_le_pi_norm z i) (norm_nonneg _) (norm_nonneg _)

theorem norm_quad_le (x : Fin g → ℝ) (M : Fin g → Fin g → ℂ) :
    ‖∑ i, ∑ j, (x i : ℂ) * M i j * x j‖ ≤ g ^ 2 * ‖x‖ ^ 2 * ‖M‖ := by
  refine (norm_sum_le_of_le _ (n := fun _ => g * (‖x‖ * ‖M‖ * ‖x‖)) fun i _ => ?_).trans (le_of_eq (by simp; ring))
  refine (norm_sum_le_of_le _ (n := fun _ => ‖x‖ * ‖M‖ * ‖x‖) fun j _ => ?_).trans (by simp)
  rw [norm_mul, norm_mul, norm_real, norm_real]
  exact mul_le_mul (mul_le_mul (norm_le_pi_norm x i) ((norm_le_pi_norm (M i) j).trans (norm_le_pi_norm M i))
    (norm_nonneg _) (norm_nonneg _)) (norm_le_pi_norm x j) (norm_nonneg _) (by positivity)

theorem im_quad (x : Fin g → ℝ) (M : Fin g → Fin g → ℂ) :
    (∑ i, ∑ j, (x i : ℂ) * M i j * x j).im = ∑ i, ∑ j, x i * (M i j).im * x j := by
  simp [im_sum]

theorem exists_lower {τ : sym g} (hτ : τ ∈ siegel g) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a : Fin g → ℝ, δ * ‖a‖ ^ 2 ≤ ∑ i, ∑ j, a i * (τ.1 i j).im * a j := by
  obtain ⟨δ, hδ, h⟩ := (isCompact_sphere (0 : Fin g → ℝ) 1).exists_forall_le'
    (f := fun a => ∑ i, ∑ j, a i * (τ.1 i j).im * a j) (a := 0) (by fun_prop)
    fun a ha => hτ a (by rintro rfl; simp at ha)
  refine ⟨δ, hδ, fun a => ?_⟩
  by_cases ha : a = 0
  · simp [ha]
  have hn : 0 < ‖a‖ := norm_pos_iff.2 ha
  have h1 := h (‖a‖⁻¹ • a) (by simp [norm_smul, hn.ne'])
  refine (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)).trans (le_of_eq ?_)
  simp only [Finset.sum_mul, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  field_simp

theorem isOpen_siegel : IsOpen (siegel g) := by
  refine Metric.isOpen_iff.2 fun τ hτ => ?_
  obtain ⟨δ, hδ, h⟩ := exists_lower hτ
  refine ⟨δ / (g ^ 2 + 1), by positivity, fun σ hσ a ha => ?_⟩
  have hn : 0 < ‖a‖ ^ 2 := pow_pos (norm_pos_iff.2 ha) 2
  have h1 : ‖τ.1 - σ.1‖ < δ / (g ^ 2 + 1) := mem_ball_iff_norm'.1 hσ
  rw [lt_div_iff₀ (by positivity)] at h1
  have h2 := (im_le_norm _).trans (norm_quad_le a (τ.1 - σ.1))
  rw [im_quad] at h2
  simp only [Pi.sub_apply, sub_im, mul_sub, sub_mul, Finset.sum_sub_distrib] at h2
  have h3 := h a
  nlinarith [mul_lt_mul_of_pos_right h1 hn, mul_nonneg (norm_nonneg (τ.1 - σ.1)) hn.le]

theorem convex_siegel : Convex ℝ (siegel g) := by
  intro τ hτ σ hσ s t hs ht hst a ha
  have h := convex_Ioi (𝕜 := ℝ) (0 : ℝ) (hτ a ha) (hσ a ha) hs ht hst
  refine lt_of_lt_of_eq h ?_
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have : ((s • τ + t • σ).1 i j).im = s * (τ.1 i j).im + t * (σ.1 i j).im := by simp
  rw [this]
  ring

theorem bijective_pos {τ : sym g} (hτ : τ ∈ siegel g) : Function.Bijective (pos τ) := by
  let Y : (Fin g → ℝ) →ₗ[ℝ] Fin g → ℝ := Matrix.toLin' (Matrix.of fun i j => (τ.1 i j).im)
  have hY : ∀ a i, Y a i = ∑ j, (τ.1 i j).im * a j := fun a i => rfl
  have hi : Function.Injective Y := by
    refine (injective_iff_map_eq_zero Y).2 fun a ha => by_contra fun h => (hτ a h).ne' ?_
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [mul_assoc, ← Finset.mul_sum, ← hY, ha, Pi.zero_apply, mul_zero]
  have him : ∀ a i, (pos τ a i).im = Y (fun j => a (.inl j)) i := fun a i => by simp [pos, hY, im_sum]
  have hre : ∀ a i, (pos τ a i).re = ∑ j, (τ.1 i j).re * a (.inl j) + a (.inr i) := fun a i => by simp [pos, re_sum]
  refine ⟨fun a b hab => ?_, fun z => ?_⟩
  · have h1 : ∀ j, a (.inl j) = b (.inl j) :=
      congrFun (hi (a₁ := fun j => a (.inl j)) (a₂ := fun j => b (.inl j)) (funext fun i => by rw [← him, ← him, hab]))
    funext k
    rcases k with j | i
    · exact h1 j
    · have h2 := hre a i
      rw [hab, hre] at h2
      simpa [h1] using h2.symm
  · obtain ⟨a, ha⟩ := LinearMap.injective_iff_surjective.1 hi fun i => (z i).im
    refine ⟨Sum.elim a fun i => (z i).re - ∑ j, (τ.1 i j).re * a j, funext fun i => Complex.ext ?_ ?_⟩
    · simp [hre]
    · rw [him]
      exact congrFun ha i

def expo (d : ℕ) (x : Fin g → ℝ) (τ : sym g) (z : Fin g → ℂ) : ℂ :=
  π * I * d * ∑ i, ∑ j, (x i : ℂ) * τ.1 i j * x j + 2 * π * I * d * ∑ i, (x i : ℂ) * z i

theorem vth_eq_tsum₂ (d : ℕ) (c : Fin g → Fin d) (τ : sym g) (z : Fin g → ℂ) :
    classicalThetaSeries d c τ z = ∑' ν : Fin g → ℤ, exp (expo d (fun i => (ν i : ℝ) + ((c i : ℕ) : ℝ) / d) τ z) := by
  simp only [classicalThetaSeries, expo, ofReal_add, ofReal_div, ofReal_intCast, ofReal_natCast]

theorem exists_form (d : ℕ) (x : Fin g → ℝ) : ∃ L : (sym g × (Fin g → ℂ)) →L[ℂ] ℂ, (∀ p, L p = expo d x p.1 p.2) ∧
    ‖L‖ ≤ π * d * (g ^ 2 * ‖x‖ ^ 2 + 2 * g * ‖x‖) := by
  let L₀ : (sym g × (Fin g → ℂ)) →ₗ[ℂ] ℂ :=
    { toFun := fun p => expo d x p.1 p.2
      map_add' := fun p q => by
        simp only [expo, Prod.fst_add, Prod.snd_add, Submodule.coe_add, Pi.add_apply, mul_add, add_mul,
          Finset.sum_add_distrib]
        ring
      map_smul' := fun k p => by
        simp only [expo, Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          mul_add, Finset.mul_sum]
        congr 1
        · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        · exact Finset.sum_congr rfl fun i _ => by ring }
  have hb : ∀ p, ‖L₀ p‖ ≤ π * d * (g ^ 2 * ‖x‖ ^ 2 + 2 * g * ‖x‖) * ‖p‖ := fun p => by
    have h1 := (norm_quad_le x p.1.1).trans (mul_le_mul_of_nonneg_left (norm_fst_le p) (by positivity))
    have h2 := (norm_lin_le x p.2).trans (mul_le_mul_of_nonneg_left (norm_snd_le p) (by positivity))
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul, norm_I, norm_real, norm_natCast, norm_ofNat, Real.norm_of_nonneg Real.pi_pos.le, mul_one]
    have h3 : 0 ≤ π * d := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 h3, mul_le_mul_of_nonneg_left h2 h3]
  exact ⟨L₀.mkContinuous _ hb, fun p => rfl, L₀.mkContinuous_norm_le (by positivity) hb⟩

theorem re_exponent_le (d : ℕ) (x : Fin g → ℝ) (τ : sym g) (z : Fin g → ℂ) {δ : ℝ}
    (h : δ * ‖x‖ ^ 2 ≤ ∑ i, ∑ j, x i * (τ.1 i j).im * x j) :
    (expo d x τ z).re ≤ π * d * (-(δ * ‖x‖ ^ 2) + 2 * (g * ‖x‖ * ‖z‖)) := by
  have h1 := (abs_le.1 ((abs_im_le_norm _).trans (norm_lin_le x z))).1
  rw [← im_quad] at h
  rw [expo]
  generalize ∑ i, ∑ j, (x i : ℂ) * τ.1 i j * x j = A at *
  generalize ∑ i, (x i : ℂ) * z i = B at *
  have h2 : (π * I * d * A + 2 * π * I * d * B).re = π * d * (-A.im + 2 * -B.im) := by
    simp
    ring
  rw [h2]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem summable_norm {d : ℕ} (hd : 0 < d) (b : Fin g → ℝ) {τ : sym g} (hτ : τ ∈ siegel g) (z : Fin g → ℂ) :
    Summable fun ν : Fin g → ℤ => ‖exp (expo d (fun i => (ν i : ℝ) + b i) τ z)‖ := by
  obtain ⟨δ, hδ, h⟩ := exists_lower hτ
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ν => ?_)
    (summable_gauss b (δ := π * d * δ) (by positivity) (π * d * (2 * g * ‖z‖)))
  rw [norm_exp]
  exact Real.exp_le_exp.2 ((re_exponent_le d _ τ z (h _)).trans (le_of_eq (by ring)))

theorem differentiableAt_thetaSeries {d : ℕ} (hd : 0 < d) (c : Fin g → Fin d) {p : sym g × (Fin g → ℂ)} (hp : p.1 ∈ siegel g) :
    DifferentiableAt ℂ (fun p : sym g × (Fin g → ℂ) => classicalThetaSeries d c p.1 p.2) p := by
  obtain ⟨δ, hδ, h⟩ := exists_lower hp
  choose L hL hn using exists_form (g := g) d
  simp only [vth_eq_tsum₂, ← hL]
  obtain ⟨r, hr, hrδ⟩ : ∃ r : ℝ, 0 < r ∧ δ = r * (2 * g ^ 2 + 1) := ⟨δ / (2 * g ^ 2 + 1), by positivity, by field_simp⟩
  refine differentiableAt_tsum_exp (fun ν : Fin g → ℤ => L fun i => (ν i : ℝ) + ((c i : ℕ) : ℝ) / d) p hr ?_
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun ν => Real.exp_le_exp.2 ?_)
    (summable_gauss (fun i => ((c i : ℕ) : ℝ) / d) (δ := π * d * r) (by positivity) (π * d * (2 * g * ‖p.2‖ + 4 * r * g)))
  rw [hL]
  refine (add_le_add (re_exponent_le d _ p.1 p.2 (h _)) (mul_le_mul_of_nonneg_left (hn _) (by positivity))).trans
    (le_of_eq ?_)
  rw [hrδ]
  ring

theorem thetaSeries_add_single_one {d : ℕ} (hd : 0 < d) (c : Fin g → Fin d) (τ : sym g) (j : Fin g) (z : Fin g → ℂ) :
    classicalThetaSeries d c τ (z + Pi.single j 1) = classicalThetaSeries d c τ z := by
  refine tsum_congr fun ν => exp_eq_exp_iff_exists_int.2 ⟨d * ν j + (c j : ℕ), ?_⟩
  have h0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
  have h1 : ∀ x : Fin g → ℂ, ∑ i, x i * (z + (Pi.single j 1 : Fin g → ℂ)) i = ∑ i, x i * z i + x j := fun x => by
    simp [mul_add, Finset.sum_add_distrib, Pi.single_apply]
  rw [h1, add_assoc]
  congr 1
  push_cast
  field_simp

theorem thetaSeries_add_period (d : ℕ) (c : Fin g → Fin d) (τ : sym g) (j : Fin g) (z : Fin g → ℂ) :
    classicalThetaSeries d c τ (z + τ.1 j) = exp (-(π * I * d * τ.1 j j) - 2 * π * I * d * z j) * classicalThetaSeries d c τ z := by
  have h1 : ∀ x y : Fin g → ℂ, (∀ i, y i = x i + if i = j then 1 else 0) →
      π * I * d * ∑ i, ∑ k, x i * τ.1 i k * x k + 2 * π * I * d * ∑ i, x i * (z + τ.1 j) i =
      -(π * I * d * τ.1 j j) - 2 * π * I * d * z j +
        (π * I * d * ∑ i, ∑ k, y i * τ.1 i k * y k + 2 * π * I * d * ∑ i, y i * z i) := fun x y hy => by
    have h2 : ∑ i, x i * τ.1 i j = ∑ i, x i * τ.1 j i := Finset.sum_congr rfl fun i _ => by rw [τ.2 i j]
    have h3 : ∑ i, τ.1 j i * x i = ∑ i, x i * τ.1 j i := Finset.sum_congr rfl fun i _ => mul_comm _ _
    have h4 : ∑ i, ∑ k, y i * τ.1 i k * y k =
        ∑ i, ∑ k, x i * τ.1 i k * x k + ∑ i, x i * τ.1 i j + ∑ i, τ.1 j i * x i + τ.1 j j := by
      simp [hy, add_mul, mul_add, Finset.sum_add_distrib]
      ring
    have h5 : ∑ i, y i * z i = ∑ i, x i * z i + z j := by simp [hy, add_mul, Finset.sum_add_distrib]
    rw [h4, h5, h2, h3]
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  rw [classicalThetaSeries, classicalThetaSeries, ← tsum_mul_left, ← (Equiv.addRight (Pi.single j 1 : Fin g → ℤ)).tsum_eq fun ν => exp _ * exp _]
  refine tsum_congr fun ν => ?_
  rw [← exp_add]
  refine congrArg exp (h1 _ _ fun i => ?_)
  simp only [Equiv.coe_addRight, Pi.add_apply, Pi.single_apply]
  split_ifs <;> push_cast <;> ring

end ThetaSeriesConvergence
open ThetaSeriesConvergence

theorem series : AppellHumbertInputs → StSeries := by
  intro h g
  refine ⟨isOpen_siegel, convex_siegel, fun d c hd => ⟨osgood h.1 (isOpen_siegel.preimage continuous_fst)
    fun p hp => (differentiableAt_thetaSeries hd c hp).differentiableWithinAt, fun τ hτ => ⟨bijective_pos hτ, fun u => ⟨?_, ?_, ?_⟩⟩⟩⟩
  · intro z
    exact (differentiableAt_thetaSeries hd c (p := (τ, z + u)) hτ).comp z (f := fun z => (τ, z + u)) (by fun_prop)
  · intro j z
    rw [add_right_comm, thetaSeries_add_single_one hd]
  · intro j z
    rw [add_right_comm, thetaSeries_add_period]
    rfl

end AbelianMotives.ClassicalResults₂.SiegelFamily

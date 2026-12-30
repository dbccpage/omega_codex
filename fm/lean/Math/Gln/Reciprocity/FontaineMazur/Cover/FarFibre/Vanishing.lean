import Gln.Reciprocity.FontaineMazur.Cover.FarFibre.FermatCongruence
import Gln.Reciprocity.FontaineMazur.Ground.Lattice.Density

noncomputable section

open MeasureTheory Real Set Filter Topology MetricLattice

namespace FontaineMazurTheory.Cover

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {V : Places P law} {E W T : Bundle Λ} {d ε η θ : ℝ} {S : (Pt K → ℝ) → E.Sub} {L D F f ψ : Pt K → ℝ}

namespace IsWeakCurve

variable (h : IsWeakCurve V d S) (X : Scales ℕ) [X.IsFar] [law.Along X]
include h

theorem lengthMod_le_of_charge {e : Pt K → ℝ} {b : ℝ} (hψ : IsBump ψ) (adm : Admissible d ψ) (hf : IsBump f)
    (hD : IsBump D) (he : IsBump e) (hθ : 0 < θ) (hb : 0 < b) (freq : ∀ u, 0 < ψ u → u.freq⁻¹ ≤ b)
    (charge : ∀ y u, 0 < f y → 0 < ψ u → D (y * u) < ψ u + b * f y + θ → f y ≤ e (y * u)) :
    lengthMod (X.farDepth V f) (X.old (S D)) (X.farSections S ψ) ≤ deg e * (deg ψ / d) := by
  have int : Integrable (Function.uncurry fun y u => e (y * u) * ψ u) (volume.prod volume) :=
    (measurePreserving_mul_prod volume volume).integrable_comp_of_integrable (he.integrable.mul_prod hψ.integrable)
  have ig : Integrable fun y => (∫ u, e (y * u) * ψ u) / d := int.integral_prod_left.div_const d
  refine (((X.farChart V).isPlacewise_lengthMod (X.old (S D)) (X.farSections S ψ)).le_integral_of_local hf.integrable ig hf.1
    fun x => ?_).trans_eq ?_
  swap
  · rw [integral_div, integral_integral_swap int]
    simp only [integral_mul_const, integral_mul_right_eq_self, integral_const_mul, deg, mul_div_assoc]
  obtain ⟨κ, hκ, small⟩ := exists_pos_mul_lt (show 0 < θ / 4 by positivity) b
  obtain ⟨r, hr, contD⟩ := Metric.uniformContinuous_iff.1 hD.uniformContinuous (θ / 4) (by positivity)
  obtain ⟨r', hr', contf⟩ := Metric.uniformContinuous_iff.1 hf.uniformContinuous κ hκ
  set B := Metric.ball x (min r r')
  have nearD {y} (hy : y ∈ B) (u) := abs_lt.1 (contD (a := y * u) (b := x * u) (by
    rw [dist_mul_right]; exact (lt_min_iff.1 hy).1))
  have nearf {y} (hy : y ∈ B) := abs_lt.1 (contf (lt_min_iff.1 hy).2)
  set good := {u | ψ u + b * (f x + κ) + θ / 4 ≤ D (x * u)}
  have hF : IsDivisor (good.indicator ψ) := hψ.isDivisor.indicator
    (isClosed_le (by have := hψ.2; fun_prop) (by have := hD.2; fun_prop)).measurableSet
  have ha : 0 ≤ f x + κ := add_nonneg (hf.1 x) hκ.le
  have iB : Integrable (B.indicator fun _ => f x + κ) :=
    (integrableOn_const measure_ball_lt_top.ne).integrable_indicator measurableSet_ball
  have red := h.red_eq_red_const_le_far X hD.isDivisor hF (adm.mono (indicator_le_self' fun u _ => hψ.1 u)) iB
    (Metric.isOpen_ball.lowerSemicontinuous_indicator ha) fun y u hy hu => by
      have my := mem_of_indicator_ne_zero hy.ne'
      have mu := mem_of_indicator_ne_zero hu.ne'
      rw [indicator_of_mem mu] at hu ⊢
      rw [indicator_of_mem my, div_eq_inv_mul]
      linarith [mul_le_mul_of_nonneg_right (freq u hu) ha, (nearD my u).1, mu.out]
  refine ⟨B, Metric.ball_mem_nhds _ (lt_min hr hr'), fun A sub hA => ?_⟩
  have nonneg := (X.farChart V).indicator_nonneg hf.integrable hf.1 hA
  have red := Bundle.Sub.red_le_of_depth_le red ((X.farChart V).mono (hf.integrable.indicator hA) iB
    (indicator_le' (fun y hy => by rw [indicator_of_mem (sub hy)]; linarith [(nearf (sub hy)).2])
      fun y _ => indicator_nonneg (fun _ _ => ha) y))
  have near := h.dist_farSections_le X hF hψ.isDivisor
  rw [dist_eq_relVal_add_relVal] at near
  refine (relVal_mono red le_rfl).trans <| (lengthMod_le nonneg _ _).trans <|
    (mul_le_mul_of_nonneg_left (le_of_add_le_of_nonneg_left near (relVal_nonneg ..)) (size_nonneg nonneg)).trans ?_
  rw [(X.farChart V).size_indicator hf.integrable.integrableOn hA, ← integral_mul_const]
  refine setIntegral_mono_on (hf.integrable.mul_const _).integrableOn ig.integrableOn hA fun y hy => ?_
  rw [← mul_div_assoc, ← integral_const_mul]
  refine div_le_div_of_nonneg_right (integral_mono ((hF.2.sub hψ.integrable).abs.const_mul _)
    (hψ.integrable_mul (by have := he.2; fun_prop)) fun u => ?_) h.pos.le
  have prod := mul_nonneg (he.apply_nonneg (y * u)) (hψ.apply_nonneg u)
  by_cases mu : u ∈ good
  · simpa [mu] using prod
  obtain zero | fy := (hf.apply_nonneg y).eq_or_lt
  · simpa [← zero] using prod
  obtain zero | ψu := (hψ.apply_nonneg u).eq_or_lt
  · simp [mu, ← zero]
  simp only [indicator_of_notMem mu, zero_sub, abs_neg, abs_of_pos ψu]
  exact mul_le_mul_of_nonneg_right (charge y u fy ψu (by
    nlinarith [(not_le.1 mu : D (x * u) < ψ u + b * (f x + κ) + θ / 4), (nearD (sub hy) u).2, (nearf (sub hy)).1])) ψu.le

theorem lengthMod_le_of_near {b : ℝ} (hψ : IsBump ψ) (adm : Admissible d ψ) (hf : IsBump f) (hD : IsDivisor D)
    (hF : IsBump F) (hθ : 0 < θ) (hη : 0 < η) (hb : 1 ≤ b) (freq : ∀ u, 0 < ψ u → u.freq⁻¹ ≤ b)
    (margin : ∀ y u, 0 < f y → 0 < ψ u → ψ u + b * f y + θ ≤ (1 - η) * F (y * u)) :
    lengthMod (X.farDepth V f) (X.old (S D)) (X.farSections S ψ) ≤ η⁻¹ * (∫ x, |D x - F x|) * (deg ψ / d) := by
  refine le_of_forall_pos_le_add fun ε pos => ?_
  obtain ⟨κ, hκ, small⟩ := exists_pos_mul_lt pos (η⁻¹ * (deg ψ / d) + deg f / d)
  obtain ⟨D', hD', near⟩ := hD.exists_test_near hκ
  have hD' := hD'.isBump
  have he : IsBump fun x => |F x - D' x| := ⟨fun _ => abs_nonneg _, (hF.2.sub hD'.2).abs, (hF.3.sub hD'.3).abs⟩
  have main := h.lengthMod_le_of_charge X hψ adm hf hD' (he.smul (inv_nonneg.2 hη.le)) hθ (by linarith) freq
    fun y u fy ψu lt => (le_inv_mul_iff₀ hη).2 <| le_trans (by
      have m := margin y u fy ψu
      have : f y ≤ F (y * u) := by nlinarith [hF.apply_nonneg (y * u)]
      nlinarith) (le_abs_self _)
  have tri : deg (fun x => |F x - D' x|) ≤ (∫ x, |D x - F x|) + κ := by
    refine le_trans ?_ (add_le_add le_rfl near)
    rw [← integral_add (by exact (hD.2.sub hF.integrable).abs) (by exact (hD.2.sub hD'.integrable).abs)]
    exact integral_mono he.integrable ((hD.2.sub hF.integrable).abs.add (hD.2.sub hD'.integrable).abs)
      fun x => dist_triangle_left (F x) (D' x) (D x)
  have move := (abs_le.1 (abs_lengthMod_sub_le (X.farDepth_nonneg V hf.isDivisor) (X.old (S D)) (X.farSections S ψ)
    (X.old (S D')) (X.farSections S ψ))).2
  rw [X.size_farDepth V hf.integrable, dist_self, Scales.BundleLimit.dist_constLimit] at move
  rw [deg_smul] at main
  have a := mul_le_mul_of_nonneg_left ((le_div_iff₀' h.pos).2 ((h.dist_le hD hD'.isDivisor).trans near)) hf.isDivisor.deg_nonneg
  have c := mul_le_mul_of_nonneg_left tri (mul_nonneg (inv_nonneg.2 hη.le) (div_nonneg hψ.isDivisor.deg_nonneg h.pos.le))
  linear_combination main + move + a + c + small

theorem eventually_lengthMod_left_le (hD : IsDivisor D) (pos : 0 < ε) : ∀ᶠ ψ in thin K, ∀ x,
    lengthMod (X.farDepth V (Cover.left x D)) (X.old (S (Cover.left x D))) (X.farSections S ψ) ≤ ε * (deg ψ / d) := by
  obtain ⟨η, hη, half, small⟩ : ∃ η > (0 : ℝ), η < 1 ∧ (deg D + ε) * η ≤ ε / 8 := by
    have := hD.deg_nonneg
    obtain ⟨η, hη, lt⟩ := exists_pos_mul_lt (show 0 < ε / 8 by positivity) (deg D + ε)
    exact ⟨η, hη, by nlinarith, lt.le⟩
  have ha : 0 < 1 - η := sub_pos.2 half
  obtain ⟨F, hF, near⟩ := hD.exists_test_near (show 0 < η * (ε / 4) by positivity)
  have hF := hF.isBump
  obtain ⟨κ, hκ, low⟩ := hF.isDivisor.exists_deg_sub_lowered_le (show 0 < ε / 4 by positivity)
  have hg := hF.lowered hκ.le
  have hf := hg.smul (sq_nonneg (1 - η))
  set f := (1 - η) ^ 2 • fun x => max (F x - κ) 0 with ef
  have le : f ≤ F := fun x => (mul_le_of_le_one_left (hg.1 x) (by nlinarith)).trans (hF.lowered_le hκ.le x)
  have loss : deg F - deg f ≤ ε / 2 := by
    have a := hg.isDivisor.deg_mono hF.isDivisor (hF.lowered_le hκ.le)
    have b : deg F ≤ deg D + ε := by nlinarith [(abs_le.1 (abs_deg_sub_le hD.2 hF.integrable)).1]
    rw [ef, deg_smul]
    nlinarith [mul_nonneg (sq_nonneg η) hg.isDivisor.deg_nonneg, mul_le_mul_of_nonneg_left (a.trans b) hη.le]
  obtain ⟨r, hr, cont⟩ := Metric.uniformContinuous_iff.1 hF.uniformContinuous (κ / 3) (by positivity)
  have hθ : 0 < (1 - η) * (κ / 3) := by positivity
  filter_upwards [thin_isBump, thin_admissible h.pos, thin_le hθ, thin_dist_lt hr, thin_livesNear hη]
    with ψ hψ adm order supp lives x
  have main := h.lengthMod_le_of_near X (b := (1 - η)⁻¹) hψ adm (hf.left x) (hD.left x) (hF.left x) hθ hη
    ((one_le_inv₀ ha).2 (by linarith))
    (fun u hu => inv_anti₀ ha (by linarith [lives.exp_le_frequency_of_livesNear hu.ne', add_one_le_exp (0 - η)])) fun y u fy ψu => by
      have close := (abs_lt.1 (cont (a := x⁻¹ * (y * u)) (b := x⁻¹ * y) (by simpa using supp u ψu.ne'))).1
      have gt : 0 < max (F (x⁻¹ * y) - κ) 0 := pos_of_mul_pos_right fy (sq_nonneg _)
      have : (1 - η)⁻¹ * Cover.left x f y = (1 - η) * (F (x⁻¹ * y) - κ) := by
        simp only [left_apply, ef, Pi.smul_apply, smul_eq_mul, max_eq_left (by grind : 0 ≤ F (x⁻¹ * y) - κ)]
        field_simp
      rw [this, left_apply]
      nlinarith [order u]
  have eq : ∫ y, |Cover.left x D y - Cover.left x F y| = ∫ y, |D y - F y| := deg_left x fun y => |D y - F y|
  have norm : ‖X.farDepth V (Cover.left x D) - X.farDepth V (Cover.left x f)‖ ≤ 3 * ε / 4 := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (X.farDepth V (Cover.left x F)) _).trans ?_
    rw [X.norm_farDepth_sub V (hD.left x).2 (hF.left x).integrable, eq,
      norm_eq_size (sub_nonneg.2 (X.farDepth_mono V (hf.left x).integrable (hF.left x).integrable (left_mono x le))),
      size_sub, X.size_farDepth V (hf.left x).integrable, X.size_farDepth V (hF.left x).integrable, deg_left, deg_left]
    nlinarith
  have move := (abs_le.1 (abs_lengthMod_depth_sub_le (X.farDepth_nonneg V (hD.left x))
    (X.farDepth_nonneg V (hf.left x).isDivisor) (X.old (S (Cover.left x D))) (X.farSections S ψ))).2.trans
    (mul_le_mul norm (h.relVal_farSections_le X hψ.isDivisor _) (relVal_nonneg ..) (by positivity))
  rw [eq] at main
  linarith [mul_le_mul_of_nonneg_right ((inv_mul_le_iff₀ hη).2 near) (div_nonneg hψ.isDivisor.deg_nonneg h.pos.le)]

theorem eventually_lengthMod_le (hD : IsDivisor D) (pos : 0 < ε) : ∀ᶠ ψ in thin K,
    lengthMod (X.farDepth V D) (X.old (S D)) (X.farSections S ψ) ≤ ε * (deg ψ / d) :=
  (h.eventually_lengthMod_left_le X hD pos).mono fun _ le => by simpa using le 1

end IsWeakCurve

end FontaineMazurTheory.Cover

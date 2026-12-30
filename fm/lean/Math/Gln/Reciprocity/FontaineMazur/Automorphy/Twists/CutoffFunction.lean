import Gln.Reciprocity.FontaineMazur.Automorphy.Twists.ShalikaSeries
import Gln.Reciprocity.FontaineMazur.Automorphy.Basic.Smoothing

noncomputable section

open NumberField Matrix MeasureTheory Filter Topology Real
open UnitaryLift (GG OddUnitaryBorelRadical UQ mG uG uX mat whittakerArgument rationalPointsToAdelic₂)
open UnitaryWhittaker (ht)
open UnitaryWhittaker.AdelicUnitaryHeight (one_le_ht)
open LocalHarmonicAnalysis.FlathNumberField (LogIdeleNorm φK)
open AutomorphicRepresentationsGL (dK)
open FontaineMazurTheory.Automorphy.Geometry
open scoped Classical

namespace FontaineMazurTheory.Automorphy.Twists

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {M n r κ w B N : ℕ} {C η ξ R : ℝ} {W W₀ β F : G E r → ℂ} {y k : G E r}

variable (M) in
def innerHt (y : G E r) : ℝ := modHt (mG (innerPart M y))

omit [IsCMField E] in
@[fun_prop] theorem continuous_innerPart : Continuous (innerPart M : G E r → G E r) := continuous_part _

theorem modHeight_unitriangular_mul {ν : G E r} (h : SymplecticTransfer.UniT ν) (y : G E r) : modHt (mG (ν * y)) = modHt (mG y) := by
  rw [UnitaryLift.oddLevi_mul, modHt_unipotent_mul (UnitaryLift.oddLevi_mem_NG_iff.2 h)]

theorem IsCellSum.exists_le (h : IsCellSum M w W) (κ : ℕ) : ∃ (d : ℕ) (C : ℝ), ∀ y,
    ‖W y‖ ≤ exp (C + d * innerHt M y + (w + κ) * degree y - κ * modHt (mG y)) := by
  obtain ⟨d, hd⟩ := exists_neg_degree_le_modHt E r
  refine ⟨κ + (w + κ) * d, w + κ * logHt (1 : UnitaryLift.AdelicOddUnitary E r) + 2 * (w + κ) * d, fun y => ?_⟩
  by_cases ne : W y = 0
  · rw [ne, norm_zero]; positivity
  obtain ⟨ν, hν, int⟩ := h.onCells y ne
  have le : modHt (mG y) ≤ innerHt M y + (logHt (1 : UnitaryLift.AdelicOddUnitary E r) + degree (outerPart M y)) := by
    rw [← modHeight_unitriangular_mul hν, ← inner_mul_outer (M := M) (ν * y), UnitaryLift.oddLevi_mul]
    grw [modHt_mul_le, logHeight_leviElement_outerPart_le int, degree_outerPart_unitriangular_mul hν, map_mul, modHeight_unitriangular_mul (ν := innerPart M ν) (unitriangular_part _ hν), innerHt]
  grw [h.le, exp_le_exp, ← degree_parts M y]
  push_cast; unfold innerHt at *
  linarith [mul_le_mul_of_nonneg_left le κ.cast_nonneg,
    mul_le_mul_of_nonneg_left (hd (innerPart M y)) (by positivity : (0 : ℝ) ≤ w + κ)]

def ShalikaSeriesBound (κ : ℕ) (η ξ : ℝ) (F : G E r → ℂ) : Prop := ∀ y, ‖F y‖ ≤ exp (η + ξ * degree y - κ * modHt (mG y))

namespace ShalikaSeriesBound

theorem term (hF : ShalikaSeriesBound κ η ξ F) (γ h z) :
    ‖F (rat E γ * h) * psi E z‖ ≤ exp (η + ξ * degree h - κ * modHt (rationalPointsToAdelic₂ (mG γ) * mG h)) := by
  grw [norm_mul, LocalHarmonicAnalysis.StrongMultiplicityOne₂.psK.nrm, mul_one, hF _, degree_mul, degree_rat, zero_add, rationalPoint_leviElement, UnitaryLift.oddLevi_mul]

theorem norm_series_le (hF : ShalikaSeriesBound κ η ξ F) (counts : Counts E r κ (exp C)) (u h) :
    ‖series F u h‖ ≤ exp (η + ξ * degree h + C) :=
  counts.norm_tsum_le distinct_leviElement_out_inv fun _ => hF.term ..

theorem series_sub {η' F'} (hF : ShalikaSeriesBound κ η ξ F) (hF' : ShalikaSeriesBound κ η' ξ F') (counts : Counts E r κ C) (u h) :
    series (fun y => F y - F' y) u h = series F u h - series F' u h := by
  simp only [series, sub_mul]
  exact ((counts.summable distinct_leviElement_out_inv ..).of_norm_bounded fun _ => hF.term ..).tsum_sub
    ((counts.summable distinct_leviElement_out_inv ..).of_norm_bounded fun _ => hF'.term ..)

theorem right (hF : ShalikaSeriesBound κ η ξ F) (hE : UnitaryLift.Unr E) (hξ : 0 ≤ ξ) (deg : degree k ≤ R) (le : logHt (mG k) ≤ R) :
    ShalikaSeriesBound κ (η + (ξ + κ) * R) ξ fun y => F (y * k) := fun y => by
  grw [hF _, exp_le_exp, degree_mul, deg, UnitaryLift.oddLevi_mul, le_modHt_mul hE (mG y) (mG k), le]; linarith

end ShalikaSeriesBound

theorem series_integral {σ : Measure (G E r)} [IsProbabilityMeasure σ] {F : G E r → G E r → ℂ} (counts : Counts E r κ C)
    (meas : ∀ y, Measurable (F · y)) (hF : ∀ᵐ k ∂σ, ShalikaSeriesBound κ η ξ (F k)) (u h) :
    series (fun y => ∫ k, F k y ∂σ) u h = ∫ k, series (F k) u h ∂σ := by
  have : Countable E := Finsupp.Countable.of_moduleFinite (R := ℚ)
  have : Countable (GL (Fin r) E) := Function.Injective.countable (f := fun γ i j => γ.val i j) fun _ _ e =>
    GeneralLinearGroup.ext (congrFun₂ e)
  have : Countable (GL (Fin r) E ⧸ unipotent r E) := Quotient.countable
  have sum := counts.summable distinct_leviElement_out_inv (η + ξ * degree h) (mG h)
  simp only [series, ← integral_mul_const]
  exact (hasSum_integral_of_dominated_convergence _ (fun γ => ((meas _).mul_const _).aestronglyMeasurable)
    (fun γ => hF.mono fun k hk => hk.term ..) (.of_forall fun _ => sum) (integrable_const _)
    (hF.mono fun k hk => (sum.of_norm_bounded fun _ => hk.term ..).hasSum)).tsum_eq

variable (M R) in
def cutOff (β : G E r → ℂ) (y : G E r) : ℂ := if innerHt M y < R then β y else 0

theorem norm_cutOff_le (y) : ‖cutOff M R β y‖ ≤ ‖β y‖ := by unfold cutOff; split_ifs <;> simp

namespace IsRough

theorem measurable_cutOff (h : IsRough M B β) (R) : Measurable (cutOff M R β) :=
  .ite ((isOpen_modHt_lt R).preimage (UnitaryLift.continuous_oddLevi.comp continuous_innerPart)).measurableSet h.continuous.measurable measurable_const

theorem cutOff_congr (h : IsRough M B β) (e : innerPart M y = innerPart M k) : cutOff M R β y = cutOff M R β k := by
  rw [cutOff, cutOff, innerHt, innerHt, ← h.inner y, ← h.inner k, e]

theorem cutOff_upper (h : IsRough M B β) (x y) :
    cutOff M R β (upper x * y) = psi E ((1 - outerOne E M) * superSum x) * cutOff M R β y := by
  rw [cutOff, cutOff, innerHt, innerHt, map_mul (innerPart M), modHeight_unitriangular_mul (ν := innerPart M _) (unitriangular_part _ (unitriangular_upper x)),
    h.whittaker, mul_ite, mul_zero]

end IsRough

omit [IsCMField E] in
theorem norm_le_half {v : Place E} (h : Divides v N) : ‖(N : v.adicCompletion E)‖ ≤ 2⁻¹ := by
  refine (UnitaryWhittaker.AdelicUnitaryHeight.norm_nat v (k := 1) (by rwa [pow_one])).trans (inv_anti₀ two_pos ?_)
  rw [pow_one]; exact SymplecticTransfer.two_le_residueCard₃ v

theorem IsUnitCell.exists_mem_ball (h : IsUnitCell M W₀) (ne : W₀ y ≠ 0) (hN : 2 ≤ N) (d : M ∣ N) {e : ℕ} (lt : innerHt M y < R)
    (le : (r + 1) * exp R ≤ 2 ^ e) : ∃ x, upper x * y ∈ ball E r (N ^ e) := by
  obtain ⟨x, hx⟩ := h.exists_level ne
  obtain ⟨u, hu, lt⟩ := modHt_lt.1 lt
  obtain ⟨ν, hν, top, bot⟩ := exists_blocks hu (innerPart M y)
  generalize u * mG (innerPart M y) = g at lt top bot
  have hg : ht g.1 ≤ exp R := exp_logHt g ▸ exp_le_exp.2 lt.le
  have arch (i j) : ‖(mat g i j).1‖ ≤ exp R := (UnitaryWhittaker.AdelicUnitaryHeight.ent_le i j).trans hg
  have fin (v i j) : ‖at_ v (mat g i j)‖ ≤ exp R :=
    (((UnitaryWhittaker.AdelicUnitaryHeight.norm_entry_le_localHeight v (UnitaryWhittaker.AdelicUnitaryHeight.fM (mat g)) i j).trans (UnitaryWhittaker.AdelicUnitaryHeight.lw_le_PP_matrix ..)).trans (UnitaryWhittaker.AdelicUnitaryHeight.finiteHeight_le_height _)).trans hg
  have size {z a : G E r} (int : IsIntegral (outerPart M z).val) (eq : innerPart M z = innerPart M a)
      (arch : ∀ i j, ‖(a.val i j).1‖ ≤ exp R) (fin : ∀ v i j, ‖at_ v (a.val i j)‖ ≤ exp R) : SizeLE (N ^ e) z.val := by
    refine ⟨fun v i j => ?_, (archNorm_le_mul (exp_pos R).le fun i j => ?_).trans ?_⟩
    · rw [Matrix.smul_apply, map_nsmul, nsmul_eq_mul, norm_mul]
      by_cases hv : Divides v M
      · have same := congrArg (fun z : G E r => at_ v (z.val i j)) eq
        simp only [innerPart_entry, if_pos hv] at same
        grw [same, fin, Nat.cast_pow, norm_pow, norm_le_half (Ideal.mem_of_dvd _ (Nat.cast_dvd_cast d) hv), inv_pow,
          inv_mul_le_one₀ (by positivity), ← le]
        exact le_mul_of_one_le_left (exp_pos R).le (by simp)
      · exact mul_le_one₀ (norm_nat_le ..) (norm_nonneg _) (by simpa only [outerPart_entry, if_neg hv] using int v i j)
    · rw [← innerPart_entry_fst (M := M), eq, innerPart_entry_fst]; exact arch i j
    · have : (2 : ℝ) ^ e ≤ (N : ℝ) ^ e := pow_le_pow_left₀ zero_le_two (mod_cast hN) e
      push_cast; linarith [exp_pos R]
  have uni : SymplecticTransfer.UniT (innerPart M ν * outerPart M (upper x)) := (unitriangular_part _ hν).mul (unitriangular_part _ (unitriangular_upper x))
  obtain ⟨z, hz⟩ : ∃ z, upper z = innerPart M ν * outerPart M (upper x) := ⟨_, upper_val uni⟩
  use z
  rw [hz]
  have out : outerPart M (innerPart M ν * outerPart M (upper x) * y) = outerPart M (upper x * y) := by
    simp only [map_mul, outer_inner, outer_outer, one_mul]
  have inn : innerPart M (innerPart M ν * outerPart M (upper x) * y) = innerPart M (ν * innerPart M y) := by
    simp only [map_mul, inner_inner, inner_outer, mul_one]
  have inv (i j) : ((ν * innerPart M y)⁻¹).val i j = star (mat g (low j) (low i)) := eq_star_of_eq_star (congrFun₂ bot j i)
  exact ⟨size (out ▸ hx.integral) inn (fun i j => top ▸ arch ..) fun v i j => top ▸ fin ..,
    size (a := (ν * innerPart M y)⁻¹) (by rw [map_inv, out]; exact hx.inv) (by rw [map_inv, map_inv, inn])
      (fun i j => by rw [inv]; exact le_trans (by simp [Prod.norm_def]) (arch (low j) (low i)))
      fun v i j => by rw [inv, norm_at_star]; exact fin ..⟩

omit [IsCMField E] in
theorem eventually_oscillation_innerPart (hN : 2 ≤ N) (d : M ∣ N) {L : ℕ} (hL : 0 < L) :
    ∀ᶠ e in atTop, ∀ {m C} {F : G E r → ℂ}, HasOscillation L m C F → HasOscillation (N ^ e) m C fun y => F (innerPart M y) := by
  obtain ⟨z, hz⟩ := (isUnit_natCast (K := E) hL).exists_right_inv
  let x : Matrix Unit Unit (AutomorphicRepresentationsGL.FiniteAdeles₄ E) := fun _ _ => z.2
  filter_upwards [eventually_ge_atTop L, (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually_ge_atTop (UnitaryWhittaker.AdelicUnitaryHeight.PP x)]
    with e he hx m C F osc
  have sub (u : G E r) (i j) : ((innerPart M u).val - 1) i j = (1 - outerOne E M) * (u.val - 1) i j := by
    rw [Matrix.sub_apply, Matrix.sub_apply, innerPart, part_apply]; ring
  refine osc.comp _ fun u hu => ⟨innerPart M u, ⟨fun v i j => ?_, fun v i j => ?_⟩, ?_, fun g => map_mul ..⟩
  · rw [sub, map_mul, map_sub, map_one, at_outerOne]
    split_ifs with hv
    · have one := congrArg (‖at_ v ·‖) hz
      simp only [map_mul, map_natCast, map_one, norm_mul, norm_one] at one
      grw [sub_zero, one_mul, hu.1.le, Nat.cast_pow, norm_pow, norm_le_half (Ideal.mem_of_dvd _ (Nat.cast_dvd_cast d) hv),
        inv_pow, inv_le_iff_one_le_mul₀ (by positivity), ← hx, ← UnitaryWhittaker.AdelicUnitaryHeight.lw_le_PP_matrix v, ← UnitaryWhittaker.AdelicUnitaryHeight.norm_entry_le_localHeight v x () ()]
      exact one.ge
    · simp
  · rw [← map_inv, innerPart_entry]; split_ifs
    exacts [hu.1.inv v i j, norm_one_entry ..]
  · rw [show displacement (innerPart M u) = displacement u by simp only [displacement, archNorm, sub]; simp]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (he.trans (Nat.lt_pow_self hN).le)) (displacement_nonneg u)

theorem exists_inner_bound {K : Set (G E r)} (hK : IsCompact K) : ∃ R, ∀ k ∈ K, |degree (innerPart M k)| ≤ R ∧
    logHt (mG (innerPart M k)) ≤ R ∧ ∀ μ h, SlopesLE μ h → SlopesLE (μ + R) (h * innerPart M k) := by
  replace hK := hK.image (continuous_innerPart (M := M))
  obtain ⟨a, ha⟩ := hK.bddAbove_image continuous_degree.abs.continuousOn
  obtain ⟨b, hb⟩ := hK.bddAbove_image (continuous_logHt.comp UnitaryLift.continuous_oddLevi).continuousOn
  obtain ⟨N, sub, le⟩ := ((eventually_subset_ball hK).and (eventually_ge_nat r)).exists
  refine ⟨max (max a b) (3 * dK E * log N), fun k hk => ?_⟩
  replace hk := Set.mem_image_of_mem (innerPart M) hk
  exact ⟨(ha ⟨_, hk, rfl⟩).trans (by simp), (hb ⟨_, hk, rfl⟩).trans (by simp), fun μ h hh => (hh.mul_ball (sub hk) le).mono (by simp)⟩

theorem IsRough.exists_seed (h : IsRough M B β) (unit : IsUnitCell M W₀) (hE : UnitaryLift.Unr E) (hN : 2 ≤ N) (d : M ∣ N) (m : ℕ) :
    ∃ (σ : Measure (G E r)) (K : _) (c : ℂ), IsProbabilityMeasure σ ∧ IsCompact K ∧ (∀ᵐ k ∂σ, k ∈ K) ∧ ∀ᶠ e : ℕ in atTop,
      IsSeed (N ^ e) m fun y => (c * ∫ k, cutOff M (e / 2) β (innerPart M y * k) ∂σ) * W₀ y := by
  obtain ⟨s, -, smooth⟩ := Smoothing.exists_measure E r
  have pos := norm_pos_iff.2 h.ne_zero
  obtain ⟨L, ⟨σ, prob, mem, osc⟩, hL, close⟩ := ((smooth m).and ((eventually_ge_nat 2).and
    (eventually_near_subset (h.continuous.tendsto 1 (Metric.closedBall_mem_nhds _ (half_pos pos)))))).exists
  obtain ⟨R, hR⟩ := exists_inner_bound (M := M) (isCompact_near (K := E) (n := r) hL)
  obtain ⟨C, hC⟩ := h.le
  have bound (R y) : ‖cutOff M R β y‖ ≤ exp C :=
    (norm_cutOff_le y).trans ((hC y).trans (exp_le_exp.2 (sub_le_self _ (mul_nonneg B.cast_nonneg (modHt_nonneg _)))))
  refine ⟨σ, _, ((3 ^ m * (exp C * 1) : ℝ) : ℂ)⁻¹, prob, isCompact_near hL, mem, ?_⟩
  have far := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [eventually_oscillation_innerPart (E := E) (r := r) hN d (L := L ^ s) (by positivity), far.eventually_gt_atTop (2 * R),
    far.eventually_ge_atTop (10 * (r + R)), far.eventually_ge_atTop (3 ^ m * (exp C * 1) / (‖β 1‖ / 2))] with e inner e₁ e₂ e₃
  refine ⟨fun x y => ?_, ?_, fun y ne => ?_, ?_⟩
  · have eq (k) : cutOff M (e / 2) β (innerPart M (upper x * y) * k) = cutOff M (e / 2) β (upper x * (innerPart M y * k)) :=
      h.cutOff_congr (by simp only [map_mul, inner_inner, mul_assoc])
    simp only [eq, h.cutOff_upper, integral_const_mul, unit.upper_mul]
    conv_rhs => rw [show superSum x = (1 - outerOne E M) * superSum x + outerOne E M * superSum x by ring, AddChar.map_add_eq_mul]
    ring
  · exact ((inner (osc _ _ (h.measurable_cutOff (e / 2)) (bound _))).mul (.of_invariant unit.norm_le
      fun u hu g => unit.spherical g u (hu.1.of_dvd (one_dvd _)))).normalize.congr (fun _ => (mul_assoc ..).symm) le_rfl
  · obtain ⟨k, hk, near⟩ := ((frequently_ae_ne_zero_of_integral_ne_zero
      (right_ne_zero_of_mul (left_ne_zero_of_mul ne))).and_eventually mem).exists
    replace hk := (ite_ne_right_iff.1 hk).1
    rw [innerHt, map_mul, inner_inner, UnitaryLift.oddLevi_mul] at hk
    refine unit.exists_mem_ball (right_ne_zero_of_mul ne) hN d
      ((le_modHt_mul hE _ _).trans_lt (add_lt_add_of_lt_of_le hk (hR k near).2.1)) ?_
    conv_rhs => rw [← exp_log two_pos, ← exp_nat_mul]
    grw [add_one_le_exp (r : ℝ), ← exp_add, exp_le_exp]
    nlinarith [log_two_gt_d9, e.cast_nonneg (α := ℝ)]
  have le := norm_integral_le_of_norm_le_const (f := fun k => cutOff M (e / 2) β k - β 1) (C := ‖β 1‖ / 2) <| mem.mono fun k hk => by
    rw [cutOff, innerHt, if_pos (((modHt_le_logHt _).trans (hR k hk).2.1).trans_lt (by linarith))]
    exact mem_closedBall_iff_norm.1 (close hk)
  rw [integral_sub (.of_bound (h.measurable_cutOff _).aestronglyMeasurable _ (.of_forall (bound _))) (integrable_const _)] at le
  simp only [integral_const, probReal_univ, one_smul, mul_one] at le
  simp only [map_one, one_mul, unit.one]
  rw [mul_one (_ * _), norm_mul, norm_inv, Complex.norm_of_nonneg (by positivity), mul_left_comm, one_le_inv_mul₀ (by positivity)]
  exact ((div_le_iff₀ (half_pos pos)).1 e₃).trans (mul_le_mul (Nat.cast_le.2 (Nat.lt_pow_self hN).le)
    (by linarith [norm_le_insert (∫ k, cutOff M (e / 2) β k ∂σ) (β 1)]) (by positivity) (by positivity))

theorem RoughSeries.cutOff {θ : ℝ} (h : RoughSeries M W θ) (hW : IsCellSum M w W) (counts : Counts E r κ (exp C)) (B l : ℕ) :
    ∃ B' β, IsRough M B' β ∧ ∃ η x₀, ∀ R, ShalikaSeriesBound κ η (w + κ) (fun y => cutOff M R β y * W y) ∧
      ∀ u h, x₀ ≤ degree h → SlopesLE (θ * degree h) h → (B + w + κ) * degree h ≤ l * R →
        ‖series (fun y => cutOff M R β y * W y) u h‖ ≤ exp (η - B * degree h) := by
  obtain ⟨d, D, hd⟩ := hW.exists_le κ
  obtain ⟨β, hβ, Z, x₀, small⟩ := h (B + l + d)
  obtain ⟨S, hS⟩ := hβ.le
  have key (y) {R} (le : R ≤ innerHt M y) : ‖β y * W y‖ ≤ exp (S + D - l * R + (w + κ) * degree y - κ * modHt (mG y)) := by
    grw [norm_mul, hS, hd, ← exp_add, exp_le_exp, le, innerHt]; push_cast
    linarith [mul_nonneg B.cast_nonneg (modHt_nonneg (mG (innerPart M y)))]
  have whole : ShalikaSeriesBound κ _ (w + κ) fun y => β y * W y := fun y => key y (modHt_nonneg _)
  obtain ⟨η, h₁, h₂, h₃⟩ := ((eventually_ge_atTop (S + D)).and ((eventually_ge_atTop (Z + 1)).and
    (eventually_ge_atTop (S + D + C + 1)))).exists
  refine ⟨_, β, hβ, η, max x₀ 0, fun R => ⟨fun y => ?_, fun u h hx stable le => ?_⟩⟩
  · grw [norm_mul, norm_cutOff_le, ← norm_mul, whole y, exp_le_exp]; linarith
  have tail : ShalikaSeriesBound κ (S + D - l * R) (w + κ) fun y => β y * W y - Twists.cutOff M R β y * W y := fun y => by
    simp only [Twists.cutOff]; split_ifs with lt
    exacts [by rw [sub_self, norm_zero]; positivity, by rw [zero_mul, sub_zero]; exact key y (not_lt.1 lt)]
  have eq := whole.series_sub tail counts u h
  simp only [sub_sub_cancel] at eq
  rw [max_le_iff] at hx
  grw [eq, norm_sub_le, small u h hx.1 stable, tail.norm_series_le counts]
  exact exp_add_exp_le (by push_cast; linarith [mul_nonneg l.cast_nonneg hx.2, mul_nonneg d.cast_nonneg hx.2]) (by linarith)

theorem RoughSeries.smallSeries {a : Place E → Fin n → ℂ} {θ : ℝ} (h : RoughSeries M (lower (off N a) W₀) (2 * θ))
    (hW : IsCellSum M w (lower (off N a) W₀)) (unit : IsUnitCell M W₀) (hE : UnitaryLift.Unr E) (hN : 2 ≤ N) (d : M ∣ N)
    (disc : (NumberField.discr E).natAbs ∣ N) (pos : 0 < θ) : SmallSeries a r θ := by
  intro B m c
  obtain ⟨κ, C, counts⟩ := exists_counts hE r
  obtain ⟨l, hl⟩ := exists_nat_ge (4 * (B + 1 + w + κ) * c * log N)
  obtain ⟨_, β, hβ, η, x₀, cut⟩ := h.cutOff hW counts (B + 1) l
  obtain ⟨σ, K, z, prob, hK, mem, seed⟩ := hβ.exists_seed unit hE hN d m
  obtain ⟨R, hR⟩ := exists_inner_bound (M := M) hK
  have far := tendsto_natCast_atTop_atTop.atTop_mul_const (log_pos (mod_cast hN : (1 : ℝ) < N))
  refine ⟨N, hN, disc, ?_⟩
  filter_upwards [seed, far.eventually_ge_atTop (x₀ + R), far.eventually_ge_atTop R,
    (far.const_mul_atTop pos).eventually_ge_atTop (R + 2 * θ * R), far.eventually_ge_atTop (‖z‖ + η + (B + 1) * R)]
    with e seed e₁ e₂ e₃ e₄
  refine ⟨_, seed, fun u y low high stable => ?_⟩
  rw [lower_inner_mul ((Hecke.omits_off N a).of_dvd d) fun y => z * ∫ k, Twists.cutOff M (e / 2) β (y * k) ∂σ]
  generalize lower (off N a) W₀ = W at hW cut
  obtain ⟨major, small⟩ := cut (e / 2)
  have eq (y k : G E r) : Twists.cutOff M (e / 2) β (y * innerPart M k) * W (y * innerPart M k) =
      Twists.cutOff M (e / 2) β (innerPart M y * k) * W y :=
    congrArg₂ _ (hβ.cutOff_congr (by simp only [map_mul, inner_inner])) (hW.congr (by rw [map_mul, outer_inner, mul_one]))
  have swap := series_integral counts (σ := σ) (F := fun k y => Twists.cutOff M (e / 2) β (y * innerPart M k) * W (y * innerPart M k))
    (fun y => by simp only [eq]; exact ((hβ.measurable_cutOff _).comp (continuous_const_mul _).measurable).mul_const _)
    (mem.mono fun k hk => major.right hE (by positivity) (le_of_abs_le (hR k hk).1) (hR k hk).2.1) u y
  calc _ = ‖z‖ * ‖series (fun y => ∫ k, Twists.cutOff M (e / 2) β (y * innerPart M k) * W (y * innerPart M k) ∂σ) u y‖ := by
        simp only [eq, integral_mul_const]
        simp only [series, mul_assoc z, tsum_mul_left, norm_mul]
    _ ≤ exp ‖z‖ * (exp (η - (B + 1) * (degree y - R)) * σ.real .univ) := ?_
    _ ≤ _ := by rw [probReal_univ, mul_one, ← exp_add, exp_le_exp]; linarith
  rw [swap]
  refine mul_le_mul (le_exp_self _) (norm_integral_le_of_norm_le_const (mem.mono fun k hk => ?_)) (norm_nonneg _) (exp_pos _).le
  obtain ⟨deg, -, slopes⟩ := hR k hk
  obtain ⟨d₁, d₂⟩ := abs_le.1 deg
  rw [← series_mul_right fun y => Twists.cutOff M (e / 2) β y * W y]
  refine (small _ _ ?_ ((slopes _ _ stable).mono ?_) ?_).trans ?_ <;> rw [degree_mul] <;> push_cast
  · linarith
  · linarith [mul_le_mul_of_nonneg_left low pos.le, mul_le_mul_of_nonneg_left d₁ pos.le]
  · grw [d₂, e₂.trans low, high, ← hl]; linarith
  · gcongr exp (_ - _ * ?_); linarith

end FontaineMazurTheory.Automorphy.Twists

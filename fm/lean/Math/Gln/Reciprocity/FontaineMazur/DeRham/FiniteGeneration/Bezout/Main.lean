import Gln.Reciprocity.FontaineMazur.DeRham.FiniteGeneration.Bezout.ShortInterval
import Gln.Reciprocity.FontaineMazur.DeRham.Loss.Submodularity

open Real Set Filter Topology MetricLattice RealFiltration FontaineMazurTheory.Traces FontaineMazurTheory.Registers
open scoped BigOperators RealInnerProductSpace NNReal

namespace FontaineMazurTheory.DeRham.Generation

open Bundle Cover Bezout

variable {Λ : DepthSpace} {G : Ground Λ} [Registers G] {ϖ : Λ} {Δ : ℝ}

def NearCostLinearlyBoundedMarks {K : Type} [Fintype K] (L : Energy G K ϖ Δ) (e c : ℝ) (x : K → RealFiltration G.Sub) : Prop :=
  ∀ μ > 0, ∃ z : K → RealFiltration G.Sub, (∀ κ, dist (z κ) (x κ) ≤ e) ∧ L.FiltrationFunctionalLECost μ z (c * μ)

section

variable {E B : Bundle Λ} {P : PrimeDepths Λ} {F : Type} [Field F] [NumberField F] [IsGalois ℚ F]
  {V : PlaceDepths P (Primes.ramified F) (Primes.law F)} {t : Tensor E G.toBundle B} {S : (Pt Gal(F/ℚ) → ℝ) → E.Sub}
  {Q : Form Gal(F/ℚ)} {L : Energy G Gal(F/ℚ) ϖ Δ} {x y : Gal(F/ℚ) → RealFiltration G.Sub} {𝔡 γ C : ℝ}
  (curve : IsCurve V.toPlaces Q 1 S) (loss : IsLoss t S 1 ϖ 𝔡 L) (conductor : Q.ConductorLE γ) (hγ : 0 ≤ γ)
  (hC : 0 ≤ C) (rest : γ ≤ 𝔡 * size ϖ + C)
include curve loss conductor hγ hC rest

theorem cost_degGE_sections_of_bound {a u ρ : ℝ} (le : a ≤ 1) (pos : 0 < ρ) (short : ρ ≤ 1 / 2)
    (mem : ∀ κ, y κ ∈ Icc (const (-a)) (const 0)) (cost : L.FiltrationFunctionalLECost (exp (u + ρ)) y (C * a ^ 2 * exp (u + ρ))) :
    (sections t S (Ico u (u + ρ)) y).DegGE (-(exp (u + ρ) * (ρ * -𝔼 κ, (y κ).mean + (C + edgeConstant + 1) * a ^ 2))) := by
  obtain ⟨H, ht, cost⟩ := cost
  obtain ⟨fin, ge⟩ := degGE_sections_of_monotone (u := u) t curve conductor hγ pos mem ht loss short (by nlinarith)
    L.isEnergy.pos.le (fun v w vw => by
      have := L.smul_le (t := (exp v / exp w).toNNReal) (toNNReal_le_one.2 ((div_le_one (exp_pos w)).2 (exp_le_exp.2 vw)))
        ((exp w).toNNReal • y)
      rw [smul_smul, ← toNNReal_mul (by positivity), div_mul_cancel₀ _ (exp_pos w).ne', coe_toNNReal _ (by positivity)] at this
      exact (div_le_iff₀ (exp_pos v)).2 (this.trans_eq (by ring))) le_rfl
  refine ⟨fin, le_trans (neg_le_neg ?_) ge⟩
  have positive := sheetConductor_pos hC pos (by linarith)
  have edge := edgeConstant_pos
  have mean : 0 ≤ -1 * 𝔼 κ, (y κ).mean := by linarith [(expect_mean_mem mem).2]
  have main : sectionsHeight 1 (γ - 𝔡 * size ϖ) u ρ y H ≤
      ρ * exp (u + ρ) * (-1 * 𝔼 κ, (y κ).mean + sheetConductor C ρ / 2 * a ^ 2) + ρ * 𝔼 κ, H κ := by
    refine add_le_add (mul_le_mul_of_nonneg (exp_add_sub_exp_le u ρ) (add_le_add le_rfl (mul_le_mul ?_
      (Finset.expect_le Finset.univ_nonempty fun κ _ => norm_sq_le_of_mem (mem κ))
      (Finset.expect_nonneg fun _ _ => sq_nonneg _) (by positivity))) (by simp [pos.le]) (by positivity)) le_rfl
    unfold sheetConductor
    linarith
  linear_combination main + ρ * cost + exp (u + ρ) * a ^ 2 / 2 * mul_sheetConductor_le hC pos (by linarith) +
    C * a ^ 2 * exp (u + ρ) * short + (by positivity : 0 ≤ exp (u + ρ) * a ^ 2 * (edgeConstant + 1) / 2)

theorem NearCostLinearlyBoundedMarks.isNearSmallHeight_smul {f R : ℝ≥0} {e r T : ℝ} (h : NearCostLinearlyBoundedMarks L e (C * T ^ 2) x) (scale : (f : ℝ) * R = 1 / 2) (hT : 0 ≤ T)
    (le : T ≤ R) (mean : ∀ κ, (x κ).mean = 0) (norm : ∀ κ, ‖x κ‖ ≤ T) (tails : ∀ κ, dist ((x κ).truncate R) (x κ) ≤ e)
    (error : f * (e + e) ≤ r) : IsNearSmallHeight t S r (C + edgeConstant + 1) fun κ => f • x κ := by
  have hf : 0 < f := pos_iff_ne_zero.2 fun zero => by simp [zero] at scale
  have fT : f * T ≤ 1 / 2 := by grw [le, scale]
  refine ⟨fun κ => by rw [mean_smul, mean, mul_zero], fun κ => by grw [EuclideanCone.norm_smul, norm, fT],
    fun {a ρ} u ha le pos short => ?_⟩
  obtain ⟨z, near, cost⟩ := h (f * (a * exp (u + ρ))) (by positivity)
  have mem (κ) : a • (f • (z κ).truncate R).translate (-(1 / 2)) ∈ Icc (const (-a)) (const 0) := by
    refine ⟨const_le_iff.2 fun b hb => ?_, le_const_iff.2 fun b hb => ?_⟩ <;>
      rw [step_smul ha.ne', step_translate, step_smul hf.ne']
    · have : b / a ≤ -1 := (div_le_iff₀ (by positivity)).2 (by linarith)
      exact (isBounded_truncate ..).top _ ((div_le_iff₀ (by positivity)).2 (by linarith))
    · have : 0 < b / a := by positivity
      exact (isBounded_truncate ..).bot _ ((lt_div_iff₀ (by positivity)).2 (by linarith))
  refine ⟨_, mem, fun κ => ?_, cost_degGE_sections_of_bound curve loss conductor hγ hC rest (mod_cast le) pos short mem
    (((((cost.truncate (by positivity) R).smul hf (by positivity)).translate (-(1 / 2))).smul ha (exp_pos _)).mono
      (exp_pos _) le_rfl ?_)⟩
  · have : dist ((z κ).truncate R) ((x κ).truncate R) ≤ e := by
      grw [truncate, truncate, IsSortingLattice.dist_sup_le, IsSortingLattice.dist_inf_le]
      simpa using near κ
    grw [EuclideanCone.dist_smul_smul, dist_translate_translate, EuclideanCone.dist_smul_smul,
      dist_triangle _ ((x κ).truncate R), this, tails, error]
  · linear_combination C * a.toReal ^ 2 * exp (u + ρ) * pow_le_one₀ (n := 2) (by positivity : 0 ≤ f * T) (by linarith)

end

theorem exists_isSmall {r C : ℝ} (pos : 0 < r) (le : r ≤ 1 / 4) (hC : 0 ≤ C) : ∃ a N, Bezout.IsSmall r a C N := by
  obtain ⟨N, hN, first, second⟩ := ((eventually_gt_atTop 0).and
    (((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).eventually_le_const pos).and
      ((tendsto_const_div_atTop_nhds_zero_nat C).eventually_le_const (pow_pos pos 2)))).exists
  exact ⟨1 / N, N, pos, le, by positivity, first, by field_simp, hC, by rwa [mul_one_div]⟩

theorem exists_bezout {ε : ℝ} (pos : 0 < ε) : ∃ ε' > 0, ∀ C ≥ (0 : ℝ), ∃ θ ∈ Ioc (0 : ℝ) 1, ∃ X₀ : ℝ,
    ∀ {Λ : DepthSpace} {P : PrimeDepths Λ} {F : Type} [Field F] [NumberField F] [IsGalois ℚ F]
      {V : PlaceDepths P (Primes.ramified F) (Primes.law F)} {G : Ground Λ} [Registers G] {E B : Bundle Λ}
      {t : Tensor E G.toBundle B} {S Q} {ϖ : Λ} {𝔡 γ Δ : ℝ} {L : Energy G Gal(F/ℚ) ϖ Δ},
    IsCurve V.toPlaces Q 1 S → IsLoss t S 1 ϖ 𝔡 L → (∀ p : ℕ, p.Prime → C < p → IsLoss t S 1 (P p) 0 0) →
    (∀ p ∈ Primes.ramified F, (p : ℝ) ≤ C) → Q.ConductorLE γ → 0 ≤ γ → γ ≤ 𝔡 * size ϖ + C →
    ∀ {Ω : Type} [Finite Ω] [Nonempty Ω] (act : Gal(F/ℚ) →* Equiv.Perm Ω) {x x' : G.points.Point Ω} {T : ℝ},
      G.points.IsMark x → G.points.IsMark x' → 0 < T → ‖x‖ ≤ T → ‖x'‖ ≤ T →
      NearCostLinearlyBoundedMarks L (ε' * T) (C * T ^ 2) (fun κ => Point.filt (G.points.relabel (act κ⁻¹) x)) →
      NearCostLinearlyBoundedMarks L (ε' * T) (C * T ^ 2) (fun κ => Point.filt (G.points.relabel (act κ⁻¹) x')) →
      (V.model G).Bezout (fun _ v => act v.1) (ε * T ^ 2) θ X₀ x x' := by
  obtain ⟨n, four, large, tails⟩ := (tendsto_natCast_atTop_atTop.eventually ((eventually_ge_atTop (4 : ℝ)).and
    ((eventually_ge_atTop (8 / ε)).and (eventually_dist_truncate_le 3)))).exists
  have one : (1 : ℝ) ≤ n := by linarith
  have edge := edgeConstant_pos
  refine ⟨1 / n ^ 3, by positivity, fun C hC => ?_⟩
  obtain ⟨a, N, small⟩ := exists_isSmall (r := 1 / (4 * n ^ 3)) (C := C + edgeConstant + 1) (by positivity)
    (by grw [← one]; norm_num) (by positivity)
  obtain ⟨D, far⟩ := eventually_atTop.1 small.eventually_isLargeFrequencyRatio
  have ha := small.order_pos
  refine ⟨a, ⟨ha, by linarith [small.order_le, small.le]⟩, exp D, ?_⟩
  intro Λ P F _ _ _ V G _ E B t S Q ϖ 𝔡 γ Δ L curve loss apart ramified conductor hγ rest Ω _ _ act x x' T mark mark' hT
    norm norm' cost cost' b μ hb hμ acute
  have μ₀ : 0 < μ := (exp_pos D).trans_le hμ
  have setting : IsSetting V t S (C + edgeConstant + 1) :=
    ⟨curve.isWeakCurve, fun p hp => by linarith [ramified p hp], fun p hp lt => apart p hp (by linarith)⟩
  obtain ⟨f, hf⟩ : ∃ f : ℝ≥0, (f : ℝ) = 1 / (2 * (n * T)) := ⟨⟨_, by positivity⟩, rfl⟩
  have f₀ : 0 < f := NNReal.coe_pos.1 (by rw [hf]; positivity)
  have isometry (k) := G.points.isConeEmbedding_relabel (act k)
  have cheap {x : G.points.Point Ω} (mark : G.points.IsMark x) (norm : ‖x‖ ≤ T)
      (cost : NearCostLinearlyBoundedMarks L (1 / n ^ 3 * T) (C * T ^ 2) fun κ => Point.filt (G.points.relabel (act κ⁻¹) x)) :
      IsNearSmallHeight t S (1 / (4 * n ^ 3)) (C + edgeConstant + 1) fun κ => f • Point.filt (G.points.relabel (act κ⁻¹) x) := by
    have coe := coe_toNNReal (n * T) (by positivity)
    have norms (k) := ((isometry k).norm_map x).trans_le norm
    refine cost.isNearSmallHeight_smul (R := (n * T).toNNReal) curve loss conductor hγ hC rest (by rw [coe, hf]; field_simp) hT.le
      (by rw [coe]; exact le_mul_of_one_le_left hT.le one) (fun _ => (Point.isPoint _).mean_eq) (fun _ => norms _)
      (fun κ => (tails ?_ hT (norms _)).trans_eq (by ring)) (by rw [hf]; field_simp; linarith)
    obtain ⟨A, B, _, _, _, _, e, h⟩ := mark
    exact ⟨A, B, ‹_›, ‹_›, ‹_›, ‹_›, e.trans (act κ⁻¹), by
      refine h.imp ?_ ?_ <;> rintro rfl <;> exact G.points.relabel_relabel ..⟩
  have quarter : ((n ^ 3 : ℕ) : ℝ) * (1 / (4 * n ^ 3)) = 1 / 4 := by push_cast; field_simp
  have main := setting.eventually_le_terms_mul (u₀ := log (b / f) - 1 / 4) (u := log (b / f) + log μ - 1 / 4)
    (e := f ^ 2 * (ε * T ^ 2)) small (fun D' ge => far _ (by linarith [(le_log_iff_exp_le μ₀).2 hμ]))
    (cheap mark norm cost) (cheap mark' norm' cost') (by positivity) ?inner quarter.le
  case inner =>
    intro p hp large ⟨ge, le⟩ g hg κ
    have p₀ : (0 : ℝ) < p := mod_cast hp.pos
    have double {y z : ℝ} (hy : 0 < y) (hz : 0 < z) (le : log y ≤ log z + 1 / 4) : y ≤ 2 * z :=
      (log_le_log_iff hy (by positivity)).1 (by rw [log_mul two_ne_zero hz.ne']; linarith [log_two_gt_d9])
    have : -(ε * T ^ 2) ≤ ⟪x', G.points.relabel (act g) x⟫ := acute p hp (double μ₀ p₀ (by linarith))
      (double p₀ μ₀ (by linarith)) ⟨g, (mem_frobenii hp (setting.good large)).2 hg⟩
    rw [← G.points.inner_relabel (act κ⁻¹), G.points.relabel_relabel, EuclideanCone.inner_comm] at this
    rw [CatZeroCone.inner_smul_left, EuclideanCone.inner_smul_right, ← mul_assoc f.toReal, ← sq, ← mul_neg, mul_inv_rev,
      inv_inv, map_mul]
    exact mul_le_mul_of_nonneg_left this (sq_nonneg _)
  have bf : 0 < b / f := by positivity
  filter_upwards [(tendsto_id.const_mul_atTop bf).eventually main, eventually_gt_atTop 0,
    eventually_filt_eta V act x (1 / 4) hb,
    (tendsto_id.atTop_div_const μ₀).eventually (eventually_good (Primes.ramified F) (1 / 4))] with X le hX eq good
  have data (x : G.points.Point Ω) (k) : Point.filt (G.points.relabel (act k) x) = onRegister act k • Point.filt x :=
    Point.filt_relabel_perm ..
  simp only [id, quarter, reaching, sub_add_cancel, exp_add, exp_log bf, exp_log μ₀, mul_div_cancel_left₀ _ bf.ne',
    mul_div_mul_left _ _ bf.ne', inv_inv, data] at le good
  rw [centre_smul V (by positivity) f₀, terms_smul_left V (by positivity), terms_smul V (by positivity) f₀,
    show f * (b / f * X) = b * X by field_simp, show f * (a * (b / f * X)) = a * b * X by field_simp] at le
  rw [markTerms_eq V act x' good (by positivity), eq]
  have error : 32 * (1 / (4 * n ^ 3)) ≤ f.toReal ^ 2 * (ε * T ^ 2) * 4 := by
    rw [div_le_iff₀ pos] at large
    rw [hf]; field_simp; linarith
  refine le_of_mul_le_mul_left ?_ (by positivity : 0 < f.toReal ^ 2)
  linarith [small.pos]

end FontaineMazurTheory.DeRham.Generation

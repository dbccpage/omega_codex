import Gln.GaussianModel.SteinbergForms.Minors.FiniteRank.WeylBound
import Gln.GaussianModel.SteinbergForms.Minors.FiniteRank.LaplacianEigenvalues
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Probability.ConditionalProbability
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

noncomputable section
namespace SteinbergForms.Minors
open Finset MeasureTheory Filter
open scoped InnerProductSpace ComplexConjugate ENNReal Pointwise

theorem exists_multiplier {Y : Type} [MeasurableSpace Y] (μ : Measure Y) {k : Y → ℂ} (m : Measurable k) {C} (l : ∀ᵐ y ∂μ, ‖k y‖ ≤ C) :
    ∃ M : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ, ∀ f, M f =ᵐ[μ] k * f :=
  have h := memLp_top_of_bound m.aestronglyMeasurable C l
  ⟨(ContinuousLinearMap.mul ℂ ℂ).holderL μ ⊤ 2 2 (h.toLp k), fun f => (ContinuousLinearMap.coeFn_holder ..).trans (h.coeFn_toLp.mul .rfl)⟩

variable (G : Type) [Group G] [TopologicalSpace G] [MeasureSpace G]

structure Gauge where
  (weight bump : G → ℝ)
  ball : ℕ → Set G
  bound : ℝ
  measurable : Measurable weight
  memLp : MemLp weight 2
  measurable_bump : Measurable bump
  measurableSet (j) : MeasurableSet (ball j)
  inv (j) : (ball j)⁻¹ = ball j
  bounded : ∃ K, IsCompact K ∧ ∀ j, ball j ⊆ K
  large : ∃ C : ℕ, ∀ j, (volume (ball j))⁻¹ ≤ C ^ (j + 1)
  step (j) : ∀ b ∈ ball j, ∀ g, |weight g - weight (b * g)| ≤ 4⁻¹ ^ j * |weight (b * g)|
  le (g) : |bump g| ≤ bound * weight g ^ 2
  smooth (j) : ∀ b ∈ ball j, ∀ g, |bump g - bump (b * g)| ≤ bound * 4⁻¹ ^ j * weight (b * g) ^ 2

set_option linter.unusedSectionVars false

namespace Gauge
variable {G} (w : Gauge G) {H Y : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def uniform (j : ℕ) : Measure G := ProbabilityTheory.cond volume (w.ball j)

theorem norm_div_le {a b C : ℝ} (h : |a| ≤ C * b ^ 2) : ‖(a / b : ℂ)‖ ≤ C * ‖(b : ℂ)‖ := by
  obtain rfl | n := eq_or_ne b 0; exacts [by simp, by simpa [div_le_iff₀, n, mul_assoc, sq] using h]

theorem memLp_div : MemLp (fun g => (w.bump g / w.weight g : ℂ)) 2 :=
  have := w.measurable; have := w.measurable_bump
  (w.memLp.ofReal (K := ℂ)).of_le_mul (Measurable.aestronglyMeasurable (by fun_prop)) (.of_forall fun g => norm_div_le (w.le g))

theorem mul_div (g) : (w.weight g * (w.bump g / w.weight g) : ℂ) = w.bump g :=
  mod_cast mul_div_cancel_of_imp' fun e => by simpa [e] using w.le g

variable [IsTopologicalGroup G] [BorelSpace G] [SecondCountableTopology G] [LocallyCompactSpace G] [(volume : Measure G).IsHaarMeasure]

instance (j) : IsProbabilityMeasure (w.uniform j) := ProbabilityTheory.cond_isProbabilityMeasure_of_finite
  (fun e => w.large.elim fun _ h => by simpa [e] using h j) (w.bounded.elim fun _ h => measure_ne_top_of_subset (h.2 j) h.1.measure_ne_top)

theorem exists_weighted (j) : ∃ K : Lp ℂ 2 (volume : Measure G) →L[ℂ] _, ‖K - meanWith (w.uniform j) volume 1‖ ≤ 4⁻¹ ^ j ∧
    ‖K (w.memLp_div.toLp _) - w.memLp_div.toLp _‖ ≤ w.bound * 4⁻¹ ^ j * ‖(w.memLp.ofReal (K := ℂ)).toLp _‖ ∧
      ∀ (φ : BoundedContinuousFunction G ℂ) f, ∫ g, K f g * w.weight g * φ g = ∫ g, f g * w.weight g * ∫ b, φ (b * g) ∂w.uniform j := by
  have mem : ∀ᵐ p : G × G ∂(w.uniform j).prod volume, p.1 ∈ w.ball j := Measure.quasiMeasurePreserving_fst.ae (ProbabilityTheory.ae_cond_mem (w.measurableSet j))
  obtain ⟨k, meas, near⟩ : ∃ k : G × G → ℂ, Measurable k ∧ ∀ p : G × G, p.1 ∈ w.ball j → ‖k p - 1‖ ≤ 4⁻¹ ^ j ∧ w.weight (p.1 * p.2) * k p = w.weight p.2 := by
    have := w.measurable
    refine ⟨fun p => ((w.weight p.2 - w.weight (p.1 * p.2)) / w.weight (p.1 * p.2) + 1 : ℝ), by fun_prop, fun p m => ?_⟩
    have l := w.step j _ m p.2
    beta_reduce; norm_cast
    exact ⟨by simpa using div_le_of_le_mul₀ (abs_nonneg _) (by positivity) l, by rw [mul_add, mul_div_cancel_of_imp' fun e => by simpa [e] using l]; simp⟩
  obtain ⟨M, e⟩ := exists_multiplier _ meas (mem.mono fun p m => (norm_le_insert' (k p) 1).trans (add_le_add_right (near p m).1 _))
  refine ⟨meanWith _ _ M, ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f => ?_, ?_, fun φ f => ?_⟩
  · rw [← (constantExtensionLp (w.uniform j) _).norm_map f]
    refine (norm_meanWith_sub_mean f).trans (Lp.norm_le_mul_norm_of_ae_le_mul ?_)
    filter_upwards [mem, e (constantExtensionLp _ _ f), Lp.coeFn_sub (M (constantExtensionLp _ _ f)) (constantExtensionLp _ _ f)] with p m a b
    grw [b, Pi.sub_apply, a, Pi.mul_apply, ← sub_one_mul, norm_mul, (near p m).1]
  · have hx := w.memLp_div.coeFn_toLp
    generalize w.memLp_div.toLp _ = x at hx
    rw [← (moving (w.uniform j) _).norm_map (MemLp.toLp ..)]
    refine (norm_meanWith_sub x).trans (Lp.norm_le_mul_norm_of_ae_le_mul ?_)
    filter_upwards [mem, e (constantExtensionLp _ _ x), Lp.coeFn_sub (M (constantExtensionLp _ _ x)) (moving _ _ x), coe_constantExtensionLp hx, coe_moving hx,
      coe_moving (w.memLp.ofReal (K := ℂ)).coeFn_toLp] with p m a b c d f
    rw [b, Pi.sub_apply, a, Pi.mul_apply, c, d, f]
    refine le_trans (le_of_eq (congrArg _ ?_)) (norm_div_le (b := w.weight (p.1 * p.2)) (w.smooth j _ m p.2))
    have q := (near p m).2
    by_cases z : w.weight (p.1 * p.2) = 0
    · simp [← q, z]
    · rw [smul_eq_mul, Complex.ofReal_sub, sub_div, sub_left_inj, eq_div_iff (by simpa), mul_comm, ← mul_assoc, q, mul_div]
  have h : MemLp (fun g => conj (w.weight g * φ g)) 2 := w.memLp.of_le_mul (c := ‖φ‖) (have := w.measurable; Measurable.aestronglyMeasurable (by fun_prop))
    (.of_forall fun g => by grw [← φ.norm_coe_le_norm g]; simp [mul_comm])
  obtain ⟨int, eq⟩ := inner_meanWith e h.coeFn_toLp (f := f) .rfl
  refine .trans (integral_congr_ae (h.coeFn_toLp.mono fun g e => by simp only [e]; simp [mul_assoc])) (eq.trans ((integral_prod_symm _ int).trans ?_))
  simp only [← integral_const_mul]
  exact integral_congr_ae (.of_forall fun g => integral_congr_ae ((ProbabilityTheory.ae_cond_mem (w.measurableSet j)).mono fun b m => by
    rw [← (near (b, g) m).2]; simp; ring))

variable [(volume : Measure G).IsInvInvariant] [(volume : Measure G).IsMulRightInvariant]

instance (j) : (w.uniform j).IsInvInvariant := ⟨by
  ext s; simp only [Measure.inv_apply, uniform, ProbabilityTheory.cond_apply (w.measurableSet j)]
  rw [← Measure.measure_inv volume (_ ∩ s), Set.inter_inv, w.inv]⟩

variable [MeasurableSpace Y] [MulAction G Y] (μ : Measure Y) [IsProbabilityMeasure μ] [SMulInvariantMeasure G Y μ]
  (trans : ∃ C : Set G, IsCompact C ∧ ∀ x y : Y, ∃ g ∈ C, g • y = x)

section
include trans

theorem exists_weyl [MeasurableSMul₂ G Y] : ∃ C : ℕ, ∀ j, FewSmallRayleighVectors (1 - meanWith (w.uniform j) μ 1) 2⁻¹ (C ^ (j + 1)) := by
  obtain ⟨⟨C, c, move⟩, ⟨K, k, sub⟩, N, large⟩ := And.intro trans (And.intro w.bounded w.large)
  obtain ⟨V, vol⟩ := ENNReal.exists_nat_gt ((k.mul c).measure_ne_top (μ := volume))
  have le (j) (x : Y) {s} (m : MeasurableSet s) : w.uniform j ((· • x) ⁻¹' s) ≤ ((N + 1) ^ (j + 1) * (V + 1) : ℕ) * μ s := by
    rw [uniform, ProbabilityTheory.cond_apply (w.measurableSet j)]; push_cast; rw [mul_assoc]
    refine mul_le_mul' ((large j).trans (by gcongr; simp)) (le_trans ?_ (mul_le_mul_left (vol.le.trans le_self_add) _))
    have p := m.preimage (measurable_smul (M := G))
    calc _ ≤ ∫⁻ y, volume.restrict (K * C) ((· • y) ⁻¹' s) ∂μ := le_trans (by simp) <| lintegral_mono (f := fun _ => volume (w.ball j ∩ (· • x) ⁻¹' s)) fun y => by
          obtain ⟨g, i, rfl⟩ := move x y
          beta_reduce; grw [← Measure.le_restrict_apply, ← measure_preimage_mul_right volume g (_ ∩ (K * C))]
          exact measure_mono fun b h => ⟨by simpa [mul_smul] using h.2, Set.mul_mem_mul (sub j h.1) i⟩
      _ = _ := (Measure.prod_apply_symm p).symm.trans ((Measure.prod_apply p).trans (by simp [Set.preimage_preimage, measure_preimage_smul, mul_comm]))
  refine ⟨(N + 1) * (4 * (V + 1)), fun j _ _ _ o h => (fewSmallRayleighVectors_mean (C := (N + 1) ^ (j + 1) * (V + 1)) (Measure.le_iff.2 fun s m => ?_) (by simp) o h).trans ?_⟩
  · rw [Measure.map_apply (by fun_prop) m, Measure.prod_apply_symm (m.preimage (by fun_prop)), Measure.smul_apply, Measure.prod_apply_symm m, smul_eq_mul,
      ← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
    exact lintegral_mono fun y => le j y (measurable_prodMk_right m)
  · grw [mul_pow, ← Nat.le_self_pow j.succ_ne_zero (4 * _), mul_left_comm]

end

variable [TopologicalSpace Y] [CompactSpace Y] [BorelSpace Y] [ContinuousSMul G Y]

def translates (F : C(Y, ℂ)) : BoundedContinuousFunction G C(Y, ℂ) :=
  .ofNormedAddCommGroup _ (ContinuousMap.curry ⟨fun p : G × Y => F (p.1⁻¹ • p.2), by fun_prop⟩).2 ‖F‖
    fun _ => (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun _ => F.norm_coe_le_norm _

theorem inner_translates (F : C(Y, ℂ)) (j) (h : Lp ℂ 2 μ) (g : G) :
    ⟪h, meanWith (w.uniform j) μ 1 ((translates F g).toLp 2 μ ℂ)⟫_ℂ = ∫ b, ⟪h, (translates F (b * g)).toLp 2 μ ℂ⟫_ℂ ∂w.uniform j := by
  have e (g : G) : (translates F g).toLp 2 μ ℂ =ᵐ[μ] fun y => F (g⁻¹ • y) := (translates F g).coeFn_toLp μ
  obtain ⟨a, b⟩ := inner_meanWith (ν := w.uniform j) (M := 1) (k := 1) (h := h) (by simp) .rfl (e g)
  rw [b, integral_prod _ a]; congr 1 with b
  rw [L2.inner_def, integral_congr_ae ((e (b * g)).mono fun y => congrArg (⟪h y, ·⟫_ℂ)), ← integral_smul_eq_self (fun y => ⟪h y, F ((b * g)⁻¹ • y)⟫_ℂ) (g := b)]
  simp [mul_smul, mul_comm]

theorem exists_intertwiner (v : BoundedContinuousFunction G H) : ∃ Φ : Lp ℂ 2 (volume : Measure G) →L[ℂ] H,
    (∀ h f, ⟪h, Φ f⟫_ℂ = ∫ g, f g * w.weight g * ⟪h, v g⟫_ℂ) ∧
    ∀ {j} {K : Lp ℂ 2 (volume : Measure G) →L[ℂ] Lp ℂ 2 (volume : Measure G)} {T : H →L[ℂ] H},
      (∀ (φ : BoundedContinuousFunction G ℂ) f, ∫ g, K f g * w.weight g * φ g = ∫ g, f g * w.weight g * ∫ b, φ (b * g) ∂w.uniform j) →
      (∀ h g, ⟪h, T (v g)⟫_ℂ = ∫ b, ⟪h, v (b * g)⟫_ℂ ∂w.uniform j) → ∀ f, Φ ((1 - K) f) = (1 - T) (Φ f) := by
  have ω := w.memLp.ofReal (K := ℂ)
  have mem : MemLp (fun g => (w.weight g : ℂ) • v g) 2 := ω.smul v.memLp_top
  obtain ⟨Φ, val⟩ : ∃ Φ : Lp ℂ 2 (volume : Measure G) →L[ℂ] H, ∀ f, Φ f = ∫ g, (f g * w.weight g) • v g :=
    ⟨((ContinuousLinearMap.lsmul ℂ ℂ (E := H)).lpPairing volume 2 2).flip (mem.toLp _), fun f => by
      rw [ContinuousLinearMap.flip_apply, ContinuousLinearMap.lpPairing_eq_integral]
      exact integral_congr_ae (mem.coeFn_toLp.mono fun g e => by simp only [e, mul_smul, ContinuousLinearMap.lsmul_apply])⟩
  have k (h f) : ⟪h, Φ f⟫_ℂ = ∫ g, f g * w.weight g * ⟪h, v g⟫_ℂ := by
    simpa [val, inner_smul_right] using (integral_inner (𝕜 := ℂ) (((Lp.memLp f).integrable_mul ω).smul_of_top_left v.memLp_top) h).symm
  refine ⟨Φ, k, fun {j K T} a b f => ext_inner_left ℂ fun h => ?_⟩
  simp only [sub_apply, map_sub, one_apply_eq_self, inner_sub_right, ← T.adjoint_inner_left, k]
  simp only [T.adjoint_inner_left, b]
  exact congrArg _ (a ((innerSL ℂ h).compLeftContinuousBounded G v) f)

theorem exists_close {ε : ℝ} (p : 0 < ε) : ∃ δ > 0, ∀ y, ‖y - w.memLp_div.toLp _‖ ≤ δ → ∫ g, ‖y g * w.weight g - w.bump g‖ ≤ ε := by
  have ω := w.memLp.ofReal (K := ℂ)
  obtain ⟨δ, q, small⟩ := Metric.continuous_iff.1 ((ContinuousLinearMap.mul ℂ ℂ).holderL volume 2 2 1 (ω.toLp _)).continuous (w.memLp_div.toLp _) ε p
  refine ⟨_, half_pos q, fun y close => le_of_eq_of_le ?_ (small y (by rw [dist_eq_norm]; linarith)).le⟩
  rw [L1.dist_eq_integral_dist]; apply integral_congr_ae
  have k := (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (q := 2) (r := 1) (ω.toLp _)
  filter_upwards [k y, k (w.memLp_div.toLp _), ω.coeFn_toLp, w.memLp_div.coeFn_toLp] with g a b c d
  simp only [ContinuousLinearMap.holderL_apply_apply, a, b, c, d]; simp [mul_div, dist_eq_norm, mul_comm (y g)]

include μ trans in
theorem exists_near [μ.IsOpenPosMeasure] {ε : ℝ} (p : 0 < ε) : ∃ (f : G → ℂ) (n : ℕ), Integrable f ∧ f.support ⊆ w.weight.support ∧ ∫ g, ‖f g - w.bump g‖ ≤ ε ∧
    ∀ F : Fin n → C(Y, ℂ), ¬ LinearIndependent ℂ fun i y => ∫ g, f g * F i (g⁻¹ • y) := by
  choose K near smooth eq using w.exists_weighted
  obtain ⟨C, few⟩ := w.exists_weyl μ trans
  obtain ⟨δ, q, small⟩ := w.exists_close p
  obtain ⟨y, n, close, rank⟩ := exists_finite_rank (K := (1 - K ·)) (x := w.memLp_div.toLp _) (D := w.bound * ‖(w.memLp.ofReal (K := ℂ)).toLp _‖)
    (fun j => isPositive_mean (ν := w.uniform j)) (fun j => by rw [sub_sub_sub_cancel_left, norm_sub_rev]; exact near j)
    (fun j => by rw [sub_apply, one_apply_eq_self, norm_sub_rev, mul_right_comm]; exact smooth j) (fun _ => isPositive_mean) few q
  have int : Integrable fun g => y g * w.weight g := (Lp.memLp y).integrable_mul (w.memLp.ofReal (K := ℂ))
  refine ⟨_, n, int, by simp +contextual [Set.subset_def], small y close, fun F ind => ?_⟩
  have inj := ContinuousMap.toLp_injective μ (E := ℂ) (𝕜 := ℂ) (p := 2)
  have mean := w.inner_translates μ
  generalize ContinuousMap.toLp (E := ℂ) 2 μ ℂ = L at inj mean
  choose Φ val comm using fun i => w.exists_intertwiner (L.compLeftContinuousBounded G (translates (F i)))
  refine rank Φ (fun i j => comm i (eq j) (mean (F i) j)) ?_
  have k (i) : Integrable fun g => (y g * w.weight g) • translates (F i) g := int.smul_bdd _ (translates _).continuous.aestronglyMeasurable
    (.of_forall (translates (F i)).norm_coe_le_norm)
  convert (LinearIndependent.of_comp (v := fun i => ∫ g, (y g * w.weight g) • translates (F i) g) (ContinuousMap.coeFnLinearMap ℂ) (by
    convert ind using 3 with i x; exact ContinuousMap.integral_apply (k i) x)).map' L.toLinearMap (LinearMap.ker_eq_bot.2 inj) using 2 with i
  exact ext_inner_left ℂ fun h => by simpa [val, inner_smul_right] using (innerSL ℂ h ∘L L).integral_comp_comm (k i)

end Gauge
end SteinbergForms.Minors

import Gln.GaussianModel.Foundations.SlidingFunctions.FunctionSpace.Linear

noncomputable section
namespace GaussianFoundations.SlidingFunctions
open Filter Topology MeasureTheory Set Metric
open scoped CompactlySupported
variable {Z : Flow}

theorem ae_eq_zero_of_integral_mul_eq_zero {φ : Z → ℝ} (i : LocallyIntegrable φ) (h : ∀ g : C_c(Z, ℝ), ∫ ζ, φ ζ * g ζ = 0) : φ =ᵐ[volume] 0 := by
  refine ae_eq_zero_of_forall_setIntegral_isCompact_eq_zero' i fun K k => ?_
  obtain ⟨r, -, p, t⟩ := exists_seq_strictAnti_tendsto' (zero_lt_one' ℝ)
  have c := k.cthickening (r := 1)
  have z (n ζ) (m : ζ ∉ cthickening 1 K) : (thickenedIndicator (p n).1 K ζ : ℝ) = 0 :=
    mod_cast thickenedIndicator_zero _ _ fun e => m (thickening_subset_cthickening_of_le (p n).2.le _ e)
  rw [← integral_indicator k.measurableSet]
  refine tendsto_nhds_unique (tendsto_integral_of_dominated_convergence (F := fun n ζ => φ ζ * thickenedIndicator (p n).1 K ζ) _
    (fun n => i.aestronglyMeasurable.mul (by fun_prop)) ((i.integrableOn_isCompact c).integrable_indicator c.measurableSet).norm
    (fun n => .of_forall fun ζ => ?_) (.of_forall fun ζ => ?_))
    (tendsto_const_nhds.congr fun n => (h ⟨⟨_, by fun_prop⟩, .intro c (z n)⟩).symm)
  · by_cases m : ζ ∈ cthickening 1 K
    · rw [indicator_of_mem m, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (by rw [NNReal.norm_eq]; exact thickenedIndicator_le_one ..)
    · rw [z n ζ m]; simp
  · convert (NNReal.tendsto_coe.2 (tendsto_pi_nhds.1 (thickenedIndicator_tendsto_indicator_closure (fun n => (p n).1) t K) ζ)).const_mul (φ ζ)
    by_cases m : ζ ∈ K <;> simp [k.isClosed.closure_eq, m]

theorem exists_continuous_of_translates (V : Submodule ℝ (Z → ℝ)) (d : ℕ) (m : ∀ φ ∈ V, Measurable φ ∧ IsLocallyBounded φ)
    (t : ∀ φ ∈ V, ∀ z, (fun ζ => φ (ζ * z)) ∈ V)
    (r : ∀ φ : Fin (d + 1) → Z → ℝ, (∀ k, φ k ∈ V) → ∃ a : Fin (d + 1) → ℝ, a ≠ 0 ∧ ∀ᵐ ζ, ∑ k, a k * φ k ζ = 0) {φ} (v : φ ∈ V) :
    ∃ ψ : C(Z, ℝ), φ =ᵐ[volume] ψ := by
  have li (f : V) := (m _ f.2).2.locallyIntegrable (m _ f.2).1.aestronglyMeasurable
  have i (f : V) (g : C_c(Z, ℝ)) : Integrable fun ζ => f.1 ζ * g ζ := (li f).integrable_smul_right_of_hasCompactSupport g.continuous g.2
  let Λ : V →ₗ[ℝ] C_c(Z, ℝ) → ℝ := ⟨⟨fun f g => ∫ ζ, f.1 ζ * g ζ, fun f f' => funext fun g => by simp [add_mul, integral_add, i]⟩,
    fun a f => funext fun g => by simp [mul_assoc, integral_const_mul]⟩
  obtain ⟨s, hs⟩ := Λ.rangeRestrict.exists_rightInverse_of_surjective Λ.range_rangeRestrict
  replace hs (w) : Λ (s w) = w := congr($hs w |>.1)
  have : FiniteDimensional ℝ Λ.range := by
    refine Module.rank_lt_aleph0_iff.1 (lt_of_not_ge fun l => ?_)
    obtain ⟨w, hw⟩ := exists_linearIndependent_of_le_rank (n := d + 1) (Cardinal.natCast_le_aleph0.trans l)
    obtain ⟨a, n, e⟩ := r _ fun k => (s (w k)).2
    refine n (funext (Fintype.linearIndependent_iff.1 hw a (Subtype.ext ?_)))
    rw [← hs]
    exact funext fun g => integral_eq_zero_of_ae (e.mono fun ζ e => by simp [e])
  let b := Module.finBasis ℝ Λ.range
  let w (z) : Λ.range := Λ.rangeRestrict ⟨_, t φ v z⟩
  have cw : Continuous w := by
    refine continuous_induced_rng.2 (continuous_pi fun g => continuous_iff_continuousAt.2 fun z => ?_)
    have e (z) : (w z).1 g = ∫ ζ, φ ζ * g (ζ * z⁻¹) := by rw [← integral_mul_right_eq_self _ z]; simp [w, Λ]
    simp only [Function.comp, e]
    obtain ⟨C, hC⟩ := g.2.exists_bound_of_continuous g.continuous
    have c := IsCompact.mul g.2 (isCompact_closedBall z 1)
    refine continuousAt_of_dominated (.of_forall fun z => (li ⟨φ, v⟩).aestronglyMeasurable.mul (by fun_prop)) ?_
      ((((li ⟨φ, v⟩).integrableOn_isCompact c).integrable_indicator c.measurableSet).norm.mul_const C) (.of_forall fun ζ => by fun_prop)
    filter_upwards [closedBall_mem_nhds z one_pos] with y hy
    filter_upwards with ζ
    by_cases n : g (ζ * y⁻¹) = 0
    · have := (norm_nonneg _).trans (hC 1)
      simp only [n, mul_zero, norm_zero]; positivity
    · rw [indicator_of_mem (by simpa using mul_mem_mul (subset_tsupport g n) hy), norm_mul]
      gcongr; exact hC _
  have e (z) : ∀ᵐ ζ, φ (ζ * z) = ∑ k, b.repr (w z) k * (s (b k)).1 ζ := by
    have : Λ (⟨_, t φ v z⟩ - s (∑ k, b.repr (w z) k • b k)) = 0 := by rw [map_sub, hs, b.sum_repr]; exact sub_self _
    filter_upwards [ae_eq_zero_of_integral_mul_eq_zero (li _) (congrFun this)] with ζ e
    simpa [-Module.Basis.sum_repr, sub_eq_zero] using e
  have cb (k) : Continuous fun z => b.repr (w z) k := (b.coord k).continuous_of_finiteDimensional.comp cw
  have mφ := (m φ v).1
  have mb (k) := (m _ (s (b k)).2).1
  obtain ⟨ζ, e⟩ := ((Measure.ae_ae_comm (μ := volume) (p := fun z ζ => φ (ζ * z) = ∑ k, b.repr (w z) k * (s (b k)).1 ζ)
    (measurableSet_eq_fun (by fun_prop) (Finset.measurable_sum _ fun k _ =>
      (cb k).fst'.measurable.mul ((mb k).comp measurable_snd)))).1 (.of_forall e)).exists
  refine ⟨⟨fun z => ∑ k, b.repr (w (ζ⁻¹ * z)) k * (s (b k)).1 ζ,
    continuous_finsetSum _ fun k _ => ((cb k).comp (by fun_prop)).mul continuous_const⟩, ?_⟩
  filter_upwards [(measurePreserving_mul_left volume ζ⁻¹).quasiMeasurePreserving.ae e] with z e
  simpa using e

end GaussianFoundations.SlidingFunctions

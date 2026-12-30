import Gln.GaussianModel.RankTwo.BaseField.Covers.CoverOfIntegers

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Integers Filter Topology MeasureTheory Set Function
variable {Z Z' : Flow}

theorem index_mul_integral {S : Subgroup Z'} (o : IsOpen (S : Set Z')) (n : S.index ≠ 0) (real : ∀ t, Z'.real t ∈ S) (ρ : S →ₜ* Z) (onto : Surjective ρ)
    (pos : ∀ u, Z.pos (ρ u) = Z'.pos u) {f : Z → ℝ} (c : Continuous f) : S.index * ∫ u, f (ρ u) ∂(volume.comap Subtype.val) = ∫ z, f z := by
  have emb : MeasurableEmbedding S.subtype := .subtype_coe o.measurableSet
  have m := (map_continuous ρ).measurable
  have := Measure.IsMulLeftInvariant.comap volume emb
  have : ((volume.comap S.subtype).map ρ).IsMulLeftInvariant := isMulLeftInvariant_map ρ.toMulHom m onto
  have : S.index • (volume.comap S.subtype).map ρ = volume := by
    rw [← Nat.cast_smul_eq_nsmul ENNReal]
    refine Z.eq_volume _ ⟨Z.measurable_pos, Measure.ext fun A a => ?_⟩
    have i : (S.subgroupOf Z'.ker).index = S.index := by
      rw [← Subgroup.index_comap_of_surjective (f := Zeros.toKer Z') _ fun g => ⟨g, by simp⟩]
      exact congrArg _ (Subgroup.ext fun z => S.mul_mem_cancel_left (real _))
    have : (S.subgroupOf Z'.ker).FiniteIndex := ⟨i ▸ n⟩
    have e : Zeros.split Z' ⁻¹' (S.subtype '' (ρ ⁻¹' (Z.pos ⁻¹' A))) = A ×ˢ (S.subgroupOf Z'.ker : Set Z'.ker) := by
      ext; simp [pos, S.mul_mem_cancel_left (real _), Subgroup.mem_subgroupOf]
    rw [Measure.map_apply Z.measurable_pos a, Measure.smul_apply, Measure.map_apply m (Z.measurable_pos a), emb.comap_apply,
      ← (Zeros.measurePreserving_split Z').measure_preimage_emb (Zeros.split Z').measurableEmbedding, e, Measure.prod_prod, smul_eq_mul, mul_left_comm, ← i,
      Subgroup.index_mul_measure (S.subgroupOf Z'.ker) (measurable_subtype_coe o.measurableSet), measure_univ, mul_one]
  rw [← this, ← Nat.cast_smul_eq_nsmul ENNReal, integral_smul_measure, integral_map m.aemeasurable c.aestronglyMeasurable]
  simp

theorem exists_pos_bound {f : Z → ℝ} (k : HasCompactSupport f) : ∃ R, ∀ z, f z ≠ 0 → |Z.pos z| < R :=
  let ⟨R, h⟩ := k.isCompact.exists_bound_of_continuousOn Z.continuous_pos.continuousOn
  ⟨R + 1, fun z n => (h z (subset_tsupport _ n)).trans_lt (lt_add_one R)⟩

theorem tendsto_central {Fr : RayPrime → Z} (pos : ∀ p, Z.pos (Fr p) = Real.log p) {r : ℝ → Z} (pr : ∀ t, Z.pos (r t) = t) (cr : ∀ t z, Commute (r t) z)
    (h : ∀ f : Z → ℝ, Continuous f → HasCompactSupport f → (∀ x y, f (x * y) = f (y * x)) →
      Tendsto (fun t => ∑' p : RayPrime, Real.log p / p * f (Fr p * (r t)⁻¹)) atTop (𝓝 (∫ z, f z)))
    (f : Z → ℝ) (c : Continuous f) (k : HasCompactSupport f) (comm : ∀ x y, f (x * y) = f (y * x)) :
    Tendsto (fun c : Z => ∑' p : RayPrime, Real.log p / p * f (Fr p * c⁻¹)) (comap Z.pos atTop ⊓ 𝓟 {c | ∀ z, c * z = z * c}) (𝓝 (∫ z, f z)) := by
  refine (tendsto_iff_ultrafilter ..).2 fun 𝒰 le => ?_
  obtain ⟨far, central⟩ := le_inf_iff.1 le
  obtain ⟨g, (zero : Z.pos g = 0), (lim : Tendsto _ _ _)⟩ := Z.isCompact_ker.ultrafilter_le_nhds' (𝒰.map fun c => r (Z.pos c) * c⁻¹) (univ_mem' (f := 𝒰.1) (by simp [pr]))
  have cg z : g * z = z * g := (isClosed_eq (continuous_mul_const z) (continuous_const_mul z)).mem_of_tendsto lim
    (Eventually.mono (le_principal_iff.1 central) fun c h => (cr _ z).mul_left (Commute.inv_left (h z)))
  have t := (h (f <| · * g) (by fun_prop) (k.comp_homeomorph (.mulRight g)) fun x y => by rw [mul_assoc, comm, mul_assoc, cg, mul_assoc]).comp (tendsto_iff_comap.2 far)
  rw [integral_mul_right_eq_self] at t
  obtain ⟨R, bound⟩ := exists_pos_bound k
  refine t.congr_dist (Metric.tendsto_nhds.2 fun ε e => ?_)
  obtain ⟨η, p, small⟩ := exists_pos_mul_lt e (fldDeg * Real.log 4 * Real.exp (2 * R))
  obtain ⟨δ, d, near⟩ := Metric.uniformContinuous_iff.1 (k.uniformContinuous_of_continuous c) η p
  filter_upwards [Metric.tendsto_nhds.1 lim δ d] with c l
  have sum w (e : Z.pos w = -Z.pos c) : ∑' p : RayPrime, Real.log p / p * f (Fr p * w) = _ := tsum_eq_sum' (s := primesIn (2 * R) (Z.pos c - R)) fun p n => by
    have := abs_lt.1 (bound _ (right_ne_zero_of_mul n))
    rw [Z.pos_mul, pos, e] at this
    exact mem_primesIn.2 ⟨by linarith, by linarith⟩
  simp only [dist_zero_right, Real.norm_eq_abs, abs_dist, comp_apply, mul_assoc]
  rw [sum _ (by simp [pr, zero]), sum _ (by simp)]
  refine lt_of_le_of_lt ?_ small
  grw [← sum_primesIn_le (2 * R) (Z.pos c - R), Finset.sum_mul]
  refine dist_sum_sum_le_of_le _ fun q _ => ?_
  rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (weight_pos q)]
  refine mul_le_mul_of_nonneg_left (near ?_).le (weight_pos q).le
  rwa [dist_mul_left, ← dist_mul_left (r (Z.pos c)), mul_inv_cancel_left, dist_comm]

theorem RayPrime.degOne_injective : Injective degOne := fun _ _ h => ideal_injective (congrArg (·.1) h :)

theorem RayPrime.eventually_degOne {Q : RayPrime → Prop} (h : ∀ᶠ p in cofinite, Q p) : ∀ᶠ 𝔭 in cofinite, ∃ p, Q p ∧ degOne p = 𝔭 := by
  filter_upwards [Subtype.val_injective.tendsto_cofinite datum.cofinite.compl_mem_cofinite, ((eventually_cofinite.1 h).image degOne).compl_mem_cofinite] with 𝔭 a b
  have m : 𝔭.1 ∈ datum.primes := by_contra fun n => a ⟨𝔭.2, n⟩
  exact ⟨equiv.symm ⟨_, m⟩, by_contra fun n => b ⟨_, n, rfl⟩, rfl⟩

variable {L : Lin} [World L] [Sheaves L] [Places L] [HasCopies L] {Θ : Integers.Theta L}

theorem Integers.Theta.Over.chebotarev_res (O : Θ.Over) (ρ : O.part.S →ₜ* Z) (onto : Surjective ρ) (pos : ∀ u, Z.pos (ρ u) = O.Z.pos u) {Fr : RayPrime → Z}
    (same : ∀ᶠ p in cofinite, Fr p = ρ (O.part.Fr p.degOne)) (f : Z → ℝ) (c : Continuous f) (k : HasCompactSupport f) (comm : ∀ x y, f (x * y) = f (y * x)) :
    Tendsto (fun t => ∑' p : RayPrime, Real.log p / p * f (Fr p * (ρ ⟨_, O.real_mem t⟩)⁻¹)) atTop (𝓝 (∫ z, f z)) := by
  have proper : IsProperMap ρ := isProperMap_of_comp_of_t2 (map_continuous ρ) Z.continuous_pos <| by
    simp only [comp_def, pos]; exact O.Z.isProperMap_pos.comp (O.part.S.isClosed_of_isOpen O.part.isOpen).isProperMap_subtypeVal
  have s : HasCompactSupport (f ∘ ρ) := .intro (proper.isCompact_preimage k) fun _ => image_eq_zero_of_notMem_tsupport (f := f)
  let F : O.Z → ℝ := Subtype.val.extend (f ∘ ρ) 0
  have val (u : O.part.S) : F u = f (ρ u) := Subtype.val_injective.extend_apply ..
  have off z (n : z ∉ O.part.S) : F z = 0 := extend_apply' _ _ _ (by simpa)
  have s' : HasCompactSupport F := s.extend_zero continuous_subtype_val
  have t := O.part.chebotarev F (s.continuous_extend_zero O.part.isOpen (by fun_prop)) s' off fun u m z => by
    by_cases h : z ∈ O.part.S
    · exact (val (⟨u, m⟩ * ⟨z, h⟩)).trans (.trans (by rw [map_mul, comm, map_mul]) (val (⟨z, h⟩ * ⟨u, m⟩)).symm)
    · rw [off _ (by rwa [mul_mem_cancel_left m]), off _ (by rwa [mul_mem_cancel_right m])]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := O.part.S) off, ← integral_subtype_comap O.part.isOpen.measurableSet, ← O.part.index] at t
  rw [← index_mul_integral O.part.isOpen (O.part.index ▸ fldDeg_pos.ne') O.real_mem ρ onto pos c]
  simp only [← val]
  refine t.congr' ?_
  obtain ⟨R, bound⟩ := exists_pos_bound s'
  filter_upwards [(eventually_cofinite.1 (RayPrime.eventually_degOne same)).eventually_all.2 fun 𝔭 _ => eventually_ge_atTop (O.Z.pos (O.part.Fr 𝔭) + R),
    (eventually_cofinite.1 same).eventually_all.2 fun p _ => eventually_ge_atTop (Z.pos (Fr p) + (exists_pos_bound k).choose)] with t h h'
  have good 𝔭 (n : F (O.part.Fr 𝔭 * O.Z.real (-t)) ≠ 0) := of_not_not fun m => by
    have := (abs_lt.1 (bound _ n)).1; rw [O.Z.pos_mul, O.Z.pos_real] at this; exact (h 𝔭 m).not_gt (by linarith)
  rw [← RayPrime.degOne_injective.tsum_eq fun 𝔭 n => (good 𝔭 (right_ne_zero_of_mul n)).imp fun _ h => h.2]
  refine tsum_congr fun p => congrArg₂ _ (by simp [Ideles.pnorm]) ?_
  by_cases e : Fr p = ρ (O.part.Fr p.degOne)
  · rw [e, ← map_inv, ← map_mul, ← val, O.Z.real_neg]; rfl
  refine .trans (b := 0) (by_contra fun n => ?_) (Eq.symm (by_contra fun n => ?_))
  · obtain ⟨q, a, b⟩ := good _ n; exact e (RayPrime.degOne_injective b ▸ a)
  · have := (abs_lt.1 ((exists_pos_bound k).choose_spec _ n)).1
    rw [Z.pos_mul, Z.pos_inv, pos, O.Z.pos_real] at this; linarith [h' p e]

end RankTwoForms

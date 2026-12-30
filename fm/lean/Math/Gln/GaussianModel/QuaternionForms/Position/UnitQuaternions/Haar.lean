import Gln.GaussianModel.QuaternionForms.Position.UnitQuaternions.CircleAndHopfMap

noncomputable section
namespace QuaternionForms
open MeasureTheory Quaternion Set Filter Topology Function Spin
open Subgroup (normalizer)
open GaussianFoundations.Lie.S3 (I J)
open scoped ENNReal
variable {H K : Subgroup S3} [cH : IsClosed (H : Set S3)] [IsClosed (K : Set S3)] {g h : S3} {E : Type*} [NormedAddCommGroup E]

theorem Spin.compactSpace : CompactSpace H := isCompact_iff_compactSpace.1 cH.isCompact
attribute [local instance] Spin.compactSpace

theorem Spin.haarOn_def : haarOn H = (Measure.haarMeasure (G := H) ⊤).map Subtype.val := dite_eq_left cH

instance haarOn_isProbability : IsProbabilityMeasure (haarOn H) :=
  ⟨by rw [haarOn_def, Measure.map_apply measurable_subtype_coe .univ]; exact Measure.haarMeasure_self (K₀ := ⊤)⟩

variable (H) in
theorem ae_haarOn : ∀ᵐ h ∂haarOn H, h ∈ H := by
  rw [haarOn_def]; exact (ae_map_iff (by fun_prop) cH.measurableSet).2 (ae_of_all _ Subtype.prop)

theorem haarOn_pos {U : Set S3} (m : h ∈ H) (u : U ∈ 𝓝 h) : 0 < haarOn H U := by
  rw [haarOn_def]
  exact (Measure.measure_pos_of_mem_nhds _ ((continuous_subtype_val.tendsto (⟨h, m⟩ : H)) u)).trans_le (Measure.le_map_apply (by fun_prop) _)

theorem support_haarOn : (haarOn H).support = H :=
  (Measure.support_subset_of_isClosed cH (ae_haarOn H)).antisymm fun _ m => (Measure.mem_support_iff_forall _).2 fun _ => haarOn_pos m

theorem integrable_haarOn {f : S3 → E} (c : Continuous f := by fun_prop) : Integrable f (haarOn H) :=
  c.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem map_mul_left_haarOn (m : h ∈ H) : (haarOn H).map (h * ·) = haarOn H := by
  rw [haarOn_def]
  conv_rhs => rw [← map_mul_left_eq_self (Measure.haarMeasure _) (⟨h, m⟩ : H)]
  rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]; rfl

theorem lintegral_haarOn_mul_left (m : h ∈ H) (f : S3 → ℝ≥0∞) : ∫⁻ q, f (h * q) ∂haarOn H = ∫⁻ q, f q ∂haarOn H := by
  rw [← (measurableEmbedding_mulLeft h).lintegral_map, map_mul_left_haarOn m]

theorem Spin.eq_inv_haarOn {μ : Measure S3} [IsProbabilityMeasure μ] (a : ∀ᵐ h ∂μ, h ∈ H) (l : ∀ h ∈ H, μ.map (h * ·) = μ) : μ = (haarOn H).inv := by
  refine Measure.ext_of_lintegral _ fun f m => ?_
  have := lintegral_lintegral_swap (μ := haarOn H) (ν := μ) (f := fun p q => f (p⁻¹ * q)) (m.comp (measurable_fst.inv.mul measurable_snd)).aemeasurable
  rw [lintegral_congr_ae (g := fun _ => ∫⁻ q, f q ∂μ) ((ae_haarOn H).mono fun p k => by
      beta_reduce; rw [← lintegral_map m (measurable_const_mul _), l _ (inv_mem k)]), eq_comm,
    lintegral_congr_ae (g := fun _ => ∫⁻ q, f q ∂(haarOn H).inv) (a.mono fun p k => by
      beta_reduce; rw [← lintegral_haarOn_mul_left k, Measure.inv, lintegral_map m measurable_inv]; simp)] at this
  simpa using this.symm

instance haarOn_isInvInvariant : (haarOn H).IsInvInvariant := ⟨(eq_inv_haarOn (ae_haarOn H) fun _ => map_mul_left_haarOn).symm⟩

theorem eq_haarOn {μ : Measure S3} [IsProbabilityMeasure μ] (a : ∀ᵐ h ∂μ, h ∈ H) (l : ∀ h ∈ H, μ.map (h * ·) = μ) : μ = haarOn H :=
  (eq_inv_haarOn a l).trans (Measure.inv_eq_self _)

theorem lintegral_haarOn_mul_right (m : h ∈ H) (f : S3 → ℝ≥0∞) : ∫⁻ q, f (q * h) ∂haarOn H = ∫⁻ q, f q ∂haarOn H := by
  rw [← lintegral_inv_eq_self, ← lintegral_haarOn_mul_left m, ← lintegral_inv_eq_self f]; simp

theorem map_mul_right_haarOn (m : h ∈ H) : (haarOn H).map (· * h) = haarOn H :=
  Measure.ext_of_lintegral _ fun f k => by rw [lintegral_map k (measurable_mul_const _), lintegral_haarOn_mul_right m]

instance haarOn_top_isHaar : (haarOn ⊤).IsHaarMeasure where
  map_mul_left_eq_self _ := map_mul_left_haarOn trivial
  open_pos _ o := fun ⟨_, m⟩ => (haarOn_pos (H := ⊤) trivial (o.mem_nhds m)).ne'

instance haarOn_top_isMulRightInvariant : (haarOn ⊤).IsMulRightInvariant := ⟨fun _ => map_mul_right_haarOn trivial⟩

@[simp] theorem haarOn_top_singleton (q : S3) : haarOn ⊤ {q} = 0 :=
  have : Nontrivial S3 := ⟨1, I, fun e => one_ne_zero (α := ℝ) congr($e.1.re)⟩
  measure_singleton q

theorem map_eq_haarOn {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] (f : G →* S3) (c : Continuous f) : μ.map f = haarOn f.range := by
  have : IsProbabilityMeasure (μ.map f) := ⟨by simp [Measure.map_apply c.measurable]⟩
  have k : IsClosed (f.range : Set S3) := (isCompact_range c).isClosed
  refine eq_haarOn ((ae_map_iff c.aemeasurable k.measurableSet).2 (ae_of_all _ fun σ => ⟨σ, rfl⟩)) ?_
  rintro _ ⟨σ, rfl⟩
  conv_rhs => rw [← map_mul_left_eq_self μ σ]
  rw [Measure.map_map (measurable_const_mul _) c.measurable, Measure.map_map c.measurable (measurable_const_mul _)]
  simp [comp_def]

theorem haarOn_conjBy (g : S3) : haarOn (conjBy g H) = (haarOn H).map (g * · * g⁻¹) := by
  have : IsProbabilityMeasure (Measure.haarMeasure (G := H) ⊤) := ⟨Measure.haarMeasure_self (K₀ := ⊤)⟩
  have c := IsTopologicalGroup.continuous_conj g
  have := map_eq_haarOn (.haarMeasure ⊤) ((MulAut.conj g).toMonoidHom.comp H.subtype) (c.comp continuous_subtype_val)
  rw [MonoidHom.range_comp, H.range_subtype] at this
  rw [haarOn_def (H := H), Measure.map_map c.measurable measurable_subtype_coe]; exact this.symm

theorem map_conj_haarOn (m : g ∈ normalizer H) : (haarOn H).map (g * · * g⁻¹) = haarOn H := by rw [← haarOn_conjBy, conjBy_eq_self.2 m]

theorem Spin.conj_embedding (g : S3) : MeasurableEmbedding (g * · * g⁻¹) := (measurableEmbedding_mulRight g⁻¹).comp (measurableEmbedding_mulLeft g)

theorem lintegral_haarOn_conjBy (g : S3) (f : S3 → ℝ≥0∞) : ∫⁻ q, f q ∂haarOn (conjBy g H) = ∫⁻ q, f (g * q * g⁻¹) ∂haarOn H := by
  rw [haarOn_conjBy, (conj_embedding g).lintegral_map]

variable [NormedSpace ℝ E]

theorem integral_haarOn_mul_left (m : h ∈ H) (f : S3 → E) : ∫ q, f (h * q) ∂haarOn H = ∫ q, f q ∂haarOn H := by
  rw [← (measurableEmbedding_mulLeft h).integral_map, map_mul_left_haarOn m]

theorem integral_haarOn_mul_right (m : h ∈ H) (f : S3 → E) : ∫ q, f (q * h) ∂haarOn H = ∫ q, f q ∂haarOn H := by
  rw [← (measurableEmbedding_mulRight h).integral_map, map_mul_right_haarOn m]

theorem integral_haarOn_conjBy (g : S3) (f : S3 → E) : ∫ q, f q ∂haarOn (conjBy g H) = ∫ q, f (g * q * g⁻¹) ∂haarOn H := by
  rw [haarOn_conjBy, (conj_embedding g).integral_map]

omit cH in
theorem Spin.lintegral_const_on {f : S3 → ℝ≥0∞} {c} (e : ∀ k ∈ K, f k = c) : ∫⁻ k, f k ∂haarOn K = c :=
  (lintegral_congr_ae ((ae_haarOn K).mono e)).trans (by simp)

theorem lintegral_haarOn_of_le (l : H ≤ K) {f : S3 → ℝ≥0∞} (m : Measurable f) :
    ∫⁻ k, ∫⁻ h, f (k * h) ∂haarOn H ∂haarOn K = ∫⁻ k, f k ∂haarOn K :=
  (lintegral_lintegral_swap (f := fun k h => f (k * h)) (m.comp measurable_mul).aemeasurable).trans
    (lintegral_const_on fun _ k => lintegral_haarOn_mul_right (l k) f)

@[simp] theorem haarOn_bot : haarOn ⊥ = .dirac 1 := (eq_haarOn (by simp) fun _ e => by simp [Subgroup.mem_bot.1 e]).symm

theorem haarOn_finite [Fintype H] : haarOn H = (Fintype.card H : ℝ≥0∞)⁻¹ • ∑ h : H, Measure.dirac h.1 := by
  have : IsProbabilityMeasure ((Fintype.card H : ℝ≥0∞)⁻¹ • ∑ h : H, Measure.dirac h.1) := ⟨by simp [ENNReal.inv_mul_cancel]⟩
  refine (eq_haarOn (by simp [ae_iff]) fun h m => Measure.ext_of_lintegral _ fun f k => ?_).symm
  rw [lintegral_map k (measurable_const_mul _)]
  simp only [lintegral_smul_measure, lintegral_finsetSum_measure, lintegral_dirac]
  exact congrArg _ (Equiv.sum_comp (.mulLeft (⟨h, m⟩ : H)) fun h => f h.1)

theorem haarOn_pin : haarOn pin = (2⁻¹ : ℝ≥0∞) • (haarOn circle + (haarOn circle).map (J * ·)) := by
  refine Measure.ext_of_lintegral _ fun f m => ?_
  let F (q : S3) := ∫⁻ h, f (q * h) ∂haarOn circle
  have i (q) {h} (m : h ∈ circle) : F (q * h) = F q := by simpa only [F, mul_assoc] using lintegral_haarOn_mul_left m fun h => f (q * h)
  have : ∫⁻ q, F q + F (q * J) ∂haarOn pin = F 1 + F J := lintegral_const_on fun q m => by
    obtain ⟨z, rfl | rfl⟩ := mem_pin'.1 m
    · rw [ofCircle_mul_J, i J ⟨_, rfl⟩, ← i 1 ⟨z, rfl⟩, one_mul]
    · rw [mul_assoc, ofCircle_mul_J, ← mul_assoc, i J ⟨_, rfl⟩, i _ ⟨_, rfl⟩, ← i 1 (h := J * J) (by simp [mem_circle]), one_mul, add_comm]
  rw [lintegral_add_left (f := F) (m.comp measurable_mul).lintegral_prod_right', lintegral_haarOn_mul_right J_mem, lintegral_haarOn_of_le circle_le_pin m] at this
  simp only [F, one_mul] at this
  rw [lintegral_smul_measure, lintegral_add_measure, lintegral_map m (measurable_const_mul _), ← this, ← two_mul, smul_eq_mul,
    ENNReal.inv_mul_cancel_left (by simp) (by simp)]

theorem integral_haarOn_circle {f : S3 → E} (c : Continuous f) :
    ∫ q, f q ∂haarOn circle = (2 * Real.pi)⁻¹ • ∫ θ in 0..2 * Real.pi, f (ofCircle (.exp θ)) := by
  by_cases! k : ¬CompleteSpace E; · simp [intervalIntegral, integral_of_not_completeSpace k]
  have := intervalIntegral_integral_swap (a := 0) (b := 2 * Real.pi) (μ := haarOn circle) (f := fun θ q => f (ofCircle (.exp θ) * q)) (by
    obtain ⟨M, b⟩ := (isCompact_range c.norm).bddAbove
    rw [uIoc]
    exact .of_bound (c.comp (((continuous_ofCircle.comp Circle.exp.continuous).comp continuous_fst).mul continuous_snd)).aestronglyMeasurable M
      (ae_of_all _ fun _ => b ⟨_, rfl⟩))
  simp only [fun z => integral_haarOn_mul_left (H := circle) ⟨z, rfl⟩ f] at this
  rw [eq_comm, integral_congr_ae (g := fun _ => ∫ θ in 0..2 * Real.pi, f (ofCircle (.exp θ))) ((ae_haarOn circle).mono ?_)] at this
  · rw [eq_inv_smul_iff₀ (by positivity)]; simpa using this.symm
  rintro _ ⟨z, rfl⟩
  obtain ⟨φ, rfl⟩ := Circle.exp_surjective z
  simp only [← map_mul, ← Circle.exp_add]
  rw [intervalIntegral.integral_comp_add_right fun θ => f (ofCircle (.exp θ))]
  simpa [add_comm] using (Circle.periodic_exp.comp fun z => f (ofCircle z)).intervalIntegral_add_eq φ 0

theorem integral_haarOn_pin {f : S3 → E} (c : Continuous f) :
    ∫ q, f q ∂haarOn pin = (2⁻¹ : ℝ) • (∫ q, f q ∂haarOn circle + ∫ q, f (J * q) ∂haarOn circle) := by
  rw [haarOn_pin, integral_smul_measure, integral_add_measure integrable_haarOn (c.integrable_of_hasCompactSupport (.of_compactSpace _)),
    (measurableEmbedding_mulLeft J).integral_map]; simp

theorem haarOn_center : haarOn (.center S3) = (2⁻¹ : ℝ≥0∞) • (.dirac 1 + .dirac (-1)) := by
  refine Measure.ext_of_lintegral _ fun f m => ?_
  have : ∫⁻ q, f q + f (q * -1) ∂haarOn (.center S3) = f 1 + f (-1) := lintegral_const_on fun q m => by
    obtain rfl | rfl := mem_center.1 m <;> simp [add_comm]
  rw [lintegral_add_left m, lintegral_haarOn_mul_right (mem_center.2 (.inr rfl))] at this
  rw [lintegral_smul_measure, lintegral_add_measure, lintegral_dirac, lintegral_dirac, ← this, ← two_mul, smul_eq_mul,
    ENNReal.inv_mul_cancel_left (by simp) (by simp)]

end QuaternionForms

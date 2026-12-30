import Gln.Reciprocity.FontaineMazur.Cover.Point
import Gln.ForMathlib.Compatibility.ShortNames

noncomputable section

open MeasureTheory
open scoped Matrix

namespace FontaineMazurTheory.SheetGroup

variable {K : Type} [Group K] {n : ℕ} (ρ : K →* Matrix (Fin n) (Fin n) ℝ)

def vector (k : K) : EuclideanSpace ℝ (Fin n × Fin n) := WithLp.toLp 2 fun i => ρ k i.1 i.2

theorem inner_vector (orth : ∀ k, ρ k⁻¹ = (ρ k)ᵀ) (a b : K) :
    inner ℝ (vector ρ a) (vector ρ b) = (ρ (b * a⁻¹)).trace := by
  simp [vector, orth, PiLp.inner_apply, Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type]

theorem dist_vector (orth : ∀ k, ρ k⁻¹ = (ρ k)ᵀ) (a b : K) :
    dist (vector ρ a) (vector ρ b) = √(n - 2 * (ρ (b * a⁻¹)).trace + n) := by
  rw [dist_eq_norm, norm_eq_sqrt_real_inner, real_inner_sub_sub_self]
  simp only [inner_vector ρ orth, mul_inv_cancel, map_one, Matrix.trace_one, Fintype.card_fin]

@[reducible] def ofRep [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (orth : ∀ k, ρ k⁻¹ = (ρ k)ᵀ) (cont : Continuous ρ) (inj : Function.Injective ρ) : SheetGroup K :=
  have emb : Topology.IsEmbedding (vector ρ) := (Continuous.isClosedEmbedding
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i : Fin n × Fin n => cont.matrix_elem i.1 i.2))
    fun a b h => inj (Matrix.ext fun i j => congrArg (fun v : EuclideanSpace ℝ _ => v (i, j)) h)).isEmbedding
  letI := emb.comapMetricSpace (vector ρ)
  have prob : IsProbabilityMeasure (Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts K)) :=
    ⟨Measure.haarMeasure_self⟩
  { volume := Measure.haarMeasure ⊤
    isometricLeft := ⟨fun g => .of_dist_eq fun a b => by
      change dist (vector ρ (g * a)) (vector ρ (g * b)) = dist (vector ρ a) (vector ρ b)
      rw [dist_vector ρ orth, dist_vector ρ orth, mul_assoc, map_mul, Matrix.trace_mul_comm, ← map_mul]
      simp [mul_assoc]⟩
    isometricRight := ⟨fun g => .of_dist_eq fun a b => by
      change dist (vector ρ (a * g.unop)) (vector ρ (b * g.unop)) = dist (vector ρ a) (vector ρ b)
      simp only [dist_vector ρ orth, mul_inv_rev, mul_assoc, mul_inv_cancel_left]⟩
    isProbabilityMeasure := prob
    isHaarMeasure := Measure.isHaarMeasure_haarMeasure ⊤
    isInvInvariant := by
      change (Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts K)).IsInvInvariant
      set μ := Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts K)
      have : μ.IsMulRightInvariant := ⟨fun g =>
        have := Measure.isProbabilityMeasure_map (μ := μ) (measurable_mul_const g).aemeasurable
        Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _⟩
      have : IsProbabilityMeasure μ.inv := Measure.isProbabilityMeasure_map measurable_inv.aemeasurable
      have : μ.inv.IsHaarMeasure := {}
      exact ⟨Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _⟩
    rank := n
    rep := ρ
    rep_inv := orth
    continuous_rep := cont
    injective_rep := inj }

variable (K) in
theorem exists_rep [Finite K] : ∃ (n : ℕ) (ρ : K →* Matrix (Fin n) (Fin n) ℝ),
    (∀ k, ρ k⁻¹ = (ρ k)ᵀ) ∧ Function.Injective ρ := by
  classical
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin K
  refine ⟨n, ⟨⟨fun k => .of fun i j => if i = e (k * e.symm j) then 1 else 0, ?_⟩, fun a b => ?_⟩, fun k => ?_,
    fun a b h => ?_⟩
  · ext; simp [Matrix.one_apply]
  · ext; simp [Matrix.mul_apply, mul_assoc]
  · ext i j; simp [← e.symm_apply_eq, eq_inv_mul_iff_mul_eq, eq_comm (b := e.symm j)]
  · simpa using congrFun₂ h.symm (e a) (e 1)

variable (K) in
@[reducible] def ofFinite [Finite K] : SheetGroup K :=
  letI : TopologicalSpace K := ⊥
  have : DiscreteTopology K := ⟨rfl⟩
  letI := borel K
  have : BorelSpace K := ⟨rfl⟩
  have h := (exists_rep K).choose_spec.choose_spec
  ofRep _ h.1 continuous_of_discreteTopology h.2

theorem volume_real_singleton [SheetGroup K] [Fintype K] (κ : K) : volume.real {κ} = (Fintype.card K : ℝ)⁻¹ := by
  have h : ∀ g : K, volume.real {g} = volume.real {κ} := fun g => by
    simp only [Measure.real, Measure.haar_singleton _ g, Measure.haar_singleton _ κ]
  have := sum_measureReal_singleton (μ := (volume : Measure K)) Finset.univ
  rw [Finset.sum_congr rfl fun g _ => h g] at this
  exact eq_inv_of_mul_eq_one_right (by simpa using this)

theorem integral_eq_sum [SheetGroup K] [Fintype K] (f : K → ℝ) : ∫ κ, f κ = (Fintype.card K : ℝ)⁻¹ * ∑ κ, f κ := by
  simp [integral_fintype .of_finite, volume_real_singleton, Finset.mul_sum]

end FontaineMazurTheory.SheetGroup

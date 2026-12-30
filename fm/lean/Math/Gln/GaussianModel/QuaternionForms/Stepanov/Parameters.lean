import Gln.GaussianModel.QuaternionForms.Tree.InvariantProbabilities
import Gln.GaussianModel.Foundations.CompactLieGroups.Basic

noncomputable section
namespace QuaternionForms.Stepanov
open MeasureTheory Set Filter Topology Ram GaussianFoundations.Lie

variable {I : Type} [Group I] [TopologicalSpace I]

variable (I) in
structure Size where
  toFun : I → ℝ
  continuous : Continuous toFun
  one : toFun 1 = 0
  inv (σ : I) : toFun σ⁻¹ = toFun σ
  mul (σ τ : I) : toFun (σ * τ) ≤ toFun σ + toFun τ
  comm (σ τ : I) : toFun (σ * τ) = toFun (τ * σ)

instance : CoeFun (Size I) fun _ => I → ℝ := ⟨Size.toFun⟩
attribute [simp] Size.one Size.inv
attribute [fun_prop] Size.continuous

variable [IsTopologicalGroup I] [CompactSpace I] [T2Space I] [MeasurableSpace I] [BorelSpace I]

variable (I) in
theorem exists_doubling [IsLie I] [Infinite I] : ∃ ϱ : ℝ, 1 ≤ ϱ ∧ ∀ c > 0, ∃ ℓ : Size I,
    (prob ⊤).real {σ | ℓ σ ≤ 18} ≤ ϱ * (prob ⊤).real {σ | ℓ σ ≤ 1} ∧ (prob ⊤).real {σ | ℓ σ ≤ 1} ≤ c := by
  obtain ⟨A, -, -, ρ, k, u, i⟩ := embedded I
  have u (σ) : ρ σ ∈ unitary A := by simp [Unitary.mem_iff, u, ← map_mul]
  have l (σ τ) : ‖ρ (σ * τ) - ρ σ‖ = ‖ρ τ - 1‖ := by rw [← CStarRing.norm_mem_unitary_mul (ρ τ - 1) (u σ)]; simp [mul_sub]
  have r (σ τ) : ‖ρ (τ * σ) - ρ σ‖ = ‖ρ τ - 1‖ := by rw [← CStarRing.norm_mul_mem_unitary (ρ τ - 1) (u σ)]; simp [sub_mul]
  let m : Measure I := prob ⊤
  have : m.IsMulLeftInvariant := ⟨fun σ => map_mul_left_prob isCompact_univ trivial⟩
  obtain ⟨t, e⟩ := (isCompact_closedBall (0 : A) 18).elim_nhds_subcover (Metric.closedBall · (1 / 2)) fun _ _ => Metric.closedBall_mem_nhds _ (by simp)
  refine ⟨t.card + 1, by simp, fun c p => ?_⟩
  obtain ⟨δ, s, p : 0 < δ⟩ : ∃ δ, m {σ | ‖ρ σ - 1‖ ≤ δ} < .ofReal c ∧ 0 < δ := by
    have z : m {1} = 0 := by_contra fun n => by simpa using (infinite_univ (α := I)).meas_eq_top (μ := m) ⟨_, n, fun σ _ => by
      simpa using (measure_preimage_mul m σ {σ}).le⟩
    have := tendsto_measure_biInter_gt (μ := m) (s := fun δ : ℝ => {σ | ‖ρ σ - 1‖ ≤ δ}) (a := 0)
      (fun _ _ => (isClosed_le (by fun_prop) continuous_const).nullMeasurableSet) (fun _ _ _ l _ h => le_trans h l) ⟨1, one_pos, by simp⟩
    rw [measure_mono_null (fun σ h => i (by simpa [sub_eq_zero] using le_of_forall_gt_imp_ge_of_dense (mem_iInter₂.1 h))) z] at this
    exact ((this.eventually_lt_const (by simpa)).and self_mem_nhdsWithin).exists
  refine ⟨⟨fun σ => ‖ρ σ - 1‖ / δ, by fun_prop, by simp, fun σ => by rw [← l σ, norm_sub_rev, mul_inv_cancel, map_one], fun σ τ => ?_,
    fun σ τ => by rw [← l τ, ← mul_assoc, r]⟩, ?_, by simpa [div_le_one p] using! ENNReal.toReal_le_of_le_ofReal (by linarith) s.le⟩
  · rw [← add_div, add_comm, ← l σ τ]; gcongr; exact norm_sub_le_norm_sub_add_norm_sub ..
  have d (x : A) : ‖δ⁻¹ • x‖ = ‖x‖ / δ := by simp [norm_smul, abs_of_pos p, div_eq_inv_mul]
  calc _ ≤ m.real (⋃ a ∈ t, {σ | δ⁻¹ • (ρ σ - 1) ∈ Metric.closedBall a (1 / 2)}) :=
        measureReal_mono (fun σ h => by simpa using e.2 (show δ⁻¹ • (ρ σ - 1) ∈ _ by simpa [d] using h)) (by simp)
    _ ≤ ∑ _ ∈ t, m.real {σ | ‖ρ σ - 1‖ / δ ≤ 1} := (measureReal_biUnion_finset_le ..).trans (Finset.sum_le_sum fun a _ => by
        obtain z | ⟨τ, h⟩ := eq_empty_or_nonempty {σ | δ⁻¹ • (ρ σ - 1) ∈ Metric.closedBall a (1 / 2)}
        · rw [z]; simp
        refine ENNReal.toReal_mono (by simp) ((measure_mono fun σ g => ?_).trans_eq (measure_preimage_mul m τ⁻¹ _))
        have := (dist_triangle_right _ _ a).trans (add_le_add g.out.out h.out.out)
        rw [dist_eq_norm, ← smul_sub, d, add_halves, sub_sub_sub_cancel_right] at this
        rwa [mem_preimage, mem_ofPred, ← l τ, mul_inv_cancel_left])
    _ ≤ _ := by simp [add_mul, m]

theorem exists_size [IsLie I] {N : ℝ} (n : 10 ^ 4 ≤ N) (h : Finite I → 3 * N / 2 < Nat.card I) :
    ∃ (ℓ : Size I) (ϱ b : ℝ) (k : ℕ), 1 ≤ ϱ ∧ ϱ ^ 2 * b = 1 / 100 ∧ 1 ≤ N ^ k * b ^ 2 ∧
      (prob ⊤).real {σ | ℓ σ ≤ 18} ≤ ϱ * (prob ⊤).real {σ | ℓ σ ≤ 1} ∧ (N ^ k + 1) * ((1 + 10 * b) * ϱ) * (prob ⊤).real {σ | ℓ σ ≤ 1} ≤ 3 / 4 := by
  classical
  obtain f | f := finite_or_infinite I
  · refine ⟨⟨fun σ => if σ = 1 then 0 else 19, continuous_of_discreteTopology, by simp, by simp, fun σ τ => by split_ifs <;> simp_all,
      fun σ τ => by simp [mul_eq_one_comm (a := σ)]⟩, 1, 1 / 100, 1, le_rfl, by simp, by linarith, ?_⟩
    have e (c : ℝ) (p : 0 ≤ c) (l : c < 19) : {σ : I | (if σ = 1 then 0 else 19) ≤ c} = {1} := by ext; grind
    rw [e 18 (by simp) (by norm_num), e 1 (by simp) (by simp)]
    simp [Measure.real, prob_singleton (toFinite _)]
    rw [mul_inv_le_iff₀ (by simpa using Nat.card_pos)]; linarith [h f]
  obtain ⟨ϱ, p, e⟩ := exists_doubling I
  obtain ⟨k, l⟩ := pow_unbounded_of_one_lt (y := N) ((100 * ϱ ^ 2) ^ 2) (by linarith)
  obtain ⟨ℓ, a, b⟩ := e (3 / 4 / ((N ^ k + 1) * ((1 + 10 * (100 * ϱ ^ 2)⁻¹) * ϱ))) (by positivity)
  exact ⟨ℓ, ϱ, (100 * ϱ ^ 2)⁻¹, k, p, by field_simp, by rw [inv_pow, le_mul_inv_iff₀ (by positivity)]; linarith, a, (le_div_iff₀' (by positivity)).1 b⟩

end QuaternionForms.Stepanov

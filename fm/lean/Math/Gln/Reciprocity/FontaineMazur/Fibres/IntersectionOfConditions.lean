import Gln.Reciprocity.FontaineMazur.Fibres.SlopesToLengths

noncomputable section

open Finset MetricLattice RealFiltration

namespace FontaineMazurTheory.Fibres

open Bundle

variable {Λ : DepthSpace} {S W Q : Bundle Λ} (τ : Tensor S W Q)

theorem mean_inf_const_sub (y : RealFiltration W.Sub) {a c : ℝ} (le : a ≤ c) :
    (y ⊓ const c).mean - (y ⊓ const a).mean = ∫ t in a..c, val (y.step t) := by
  rw [mean_sub_mean_eq_integral, intervalIntegral.integral_of_le le,
    ← MeasureTheory.integral_indicator measurableSet_Ioc]
  congr 1 with t
  simp only [step_inf, step_const, Set.indicator_apply, Set.mem_Ioc]
  split_ifs <;> first | (simp; done) | (exfalso; grind)

theorem le_mean_inf_const_sub (y : RealFiltration W.Sub) {a c : ℝ} (le : a ≤ c) :
    (c - a) * val (y.step c) ≤ (y ⊓ const c).mean - (y ⊓ const a).mean := by
  have anti : Antitone fun t => val (y.step t) := val_mono.comp_antitone y.antitone_step
  simpa [mean_inf_const_sub y le] using intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) le
    intervalIntegrable_const anti.intervalIntegrable fun t ht => anti ht.2

theorem mean_inf_const_sub_le (y : RealFiltration W.Sub) {a c : ℝ} (le : a ≤ c) :
    (y ⊓ const c).mean - (y ⊓ const a).mean ≤ (c - a) * val (y.step a) := by
  have anti : Antitone fun t => val (y.step t) := val_mono.comp_antitone y.antitone_step
  simpa [mean_inf_const_sub y le] using intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) le
    anti.intervalIntegrable intervalIntegrable_const fun t ht => anti ht.1

theorem exists_steps (dim : W.dim = 1) {y : RealFiltration W.Sub} {b θ : ℝ} (pos : 0 < θ) (ht : HtLE y b)
    (le : y ≤ const 0) : ∃ Y : ℕ → W.Sub, Monotone Y ∧ (∀ j, (Y j).DegGE (-(b / θ))) ∧
      (∀ j, Y j ≤ y.step (-(j * θ))) ∧ ∀ q, ∑ j ∈ range q, θ * (1 - val (Y j)) ≤ 2 * θ - y.mean := by
  choose c mem deg using fun j : ℕ => ht.exists_step (lt_add_of_pos_right (-(j * θ)) pos)
  refine ⟨fun j => y.step (c j), monotone_nat_of_le_succ fun j => y.antitone_step ?_,
    fun j => by simpa using deg j, fun j => y.antitone_step (mem j).1.le, fun q => ?_⟩
  · have := (mem (j + 1)).2
    push_cast at this
    linarith [(mem j).1]
  have key : ∑ j ∈ range q, θ * (1 - val (y.step (c j))) ≤
      q * θ + (y ⊓ const (2 * θ - q * θ)).mean - y.mean := by
    induction q with
    | zero => simp [inf_of_le_left (le.trans (const_mono (by positivity : 0 ≤ 2 * θ)))]
    | succ q ih =>
      rw [sum_range_succ]; push_cast
      have h₁ := mean_inf_const_sub_le y (a := 2 * θ - (q + 1) * θ) (c := 2 * θ - q * θ) (by linarith)
      have h₂ := val_mono (y.antitone_step (by linarith [(mem q).2] : c q ≤ 2 * θ - (q + 1) * θ))
      nlinarith
  linarith [(mean_mono (inf_le_right (a := y))).trans (mean_const_of dim (2 * θ - q * θ)).le]

theorem relVal_conditions_le {A : ℕ → S.Sub} {Y : ℕ → W.Sub} (top : A 0 = ⊤) (mono : Monotone Y) (q : ℕ) :
    relVal ⊤ ((range q).inf fun j => τ.left (A (j + 1)) ⊔ τ.right (Y j)) ≤
      ∑ j ∈ range q, relVal (A j) (A (j + 1)) * (W.dim - val (Y j)) := by
  induction q with
  | zero => simp [relVal]
  | succ q ih =>
    have le : ((range q).inf fun j => τ.left (A (j + 1)) ⊔ τ.right (Y j)) ≤ τ.left (A q) ⊔ τ.right (Y q) := by
      cases q with
      | zero => simp [top]
      | succ q => exact (inf_le (self_mem_range_succ q)).trans (sup_le_sup_left (τ.right_mono (mono q.le_succ)) _)
    have := relVal_mono le (le_refl (τ.left (A (q + 1)) ⊔ τ.right (Y q)))
    rw [relVal_sup_eq_of_le le_sup_right, τ.relVal_left_sup] at this
    rw [sum_range_succ, range_add_one, inf_insert, inf_comm]
    rw [relVal] at this ih ⊢
    rw [top_inf_eq] at ih ⊢
    linarith

variable [W.IsNeutral]

theorem slopeExcess_conditions_le {ι : Type*} (s : Finset ι) {A : S.Sub} {B : ι → S.Sub} {Y : ι → W.Sub}
    {a c : ℝ} (fin : A.FinDeg) (hB : ∀ i ∈ s, SlopesLE Sub.deg (B i) A a) (hY : ∀ i ∈ s, (Y i).DegGE (-c)) :
    (τ.left A ⊓ s.inf fun i => τ.left (B i) ⊔ τ.right (Y i)).FinDeg ∧
    slopeExcess Sub.deg (τ.left A ⊓ s.inf fun i => τ.left (B i) ⊔ τ.right (Y i)) (τ.left A) a ≤
      ∑ i ∈ s, relVal A (B i) * c := by
  have finA := τ.finDeg_left fin
  induction s using cons_induction with
  | empty => simpa [finA] using (SlopesLE.refl finA).slopeExcess_eq.le
  | cons i s hi ih =>
    rw [forall_mem_cons] at hB hY
    obtain ⟨fin', le⟩ := ih hB.2 hY.2
    have fin₁ := finA.inf ((τ.finDeg_left hB.1.finDeg_left).sup (τ.finDeg_right hY.1.1))
    rw [inf_cons, inf_inf_distrib_left, sum_cons]
    refine ⟨fin₁.inf fin', (slopeExcess_inf_le Sub.deg ⟨inf_le_left, fin₁, finA⟩
      ⟨inf_le_left, fin', finA⟩ a).trans (add_le_add ?_ le)⟩
    have := τ.slopeExcess_le Sub.deg Sub.deg hB.1.finLE (.top hY.1.1) a 0
    simp only [map_top, inf_top_eq, add_zero, hB.1.slopeExcess_eq, mul_zero, zero_add,
      ← relVal_of_ge hB.1.le] at this
    rw [τ.left_inf_sup, inf_of_le_right hB.1.le]
    exact this.trans (mul_le_mul_of_nonneg_left (slopeExcess_le (.top hY.1.1) fun X hX _ _ => by
      linarith [IsNeutral.deg_nonpos hX, hY.1.2]) (relVal_nonneg _ _))

omit [W.IsNeutral] in
theorem exists_slopesGE {U : W.Sub} {a c e : ℝ} (h : SlopesLE Sub.deg ⊥ U a) (pos : 0 < c)
    (deg : a * val U - c * e ≤ U.deg) : ∃ M ≤ U, SlopesGE Sub.deg ⊥ M (a - c) ∧ val U - e ≤ val M := by
  refine ⟨_, harderNarasimhanStep_le, slopesGE_harderNarasimhanStep _ h.finLE _, le_of_mul_le_mul_left ?_ pos⟩
  have h₁ := (slopesLE_harderNarasimhanStep Sub.deg h.finLE (a - c)).deg_le
  have h₂ := h.bound (X := harderNarasimhanStep Sub.deg ⊥ U (a - c)) finDeg_harderNarasimhanStep bot_le harderNarasimhanStep_le
  simp only [Sub.deg_bot, Bundle.val_bot] at h₂
  linarith

end FontaineMazurTheory.Fibres

import Gln.Reciprocity.FontaineMazur.Ground.Product.WeightLaw.CentralLimit
import Gln.Reciprocity.FontaineMazur.Ground.Pairing.StepHeight
import Gln.Reciprocity.FontaineMazur.Ground.Pairing.Product

noncomputable section

open Filter Topology Set MeasureTheory MetricLattice CatZeroCone EuclideanCone ProbabilityTheory
open scoped NNReal ENNReal RealInnerProductSpace

namespace FontaineMazurTheory.Gaussian

def convPow (μ : Measure ℝ) : ℕ → Measure ℝ
  | 0 => .dirac 0
  | n + 1 => μ ∗ convPow μ n

instance (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) : IsProbabilityMeasure (convPow μ n) := by
  induction n <;> unfold convPow <;> infer_instance

theorem charFun_convPow (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) (t : ℝ) :
    charFun (convPow μ n) t = charFun μ t ^ n := by
  induction n <;> simp [convPow, charFun_conv, pow_succ', *]

theorem conv_le_conv {μ μ' ν ν' : Measure ℝ} [SFinite ν'] (h : μ ≤ μ') (k : ν ≤ ν') : μ ∗ ν ≤ μ' ∗ ν' :=
  have : SFinite ν := sFinite_of_absolutelyContinuous (Measure.absolutelyContinuous_of_le k)
  Measure.map_mono (Measure.prod_mono h k) measurable_add

variable {Λ : DepthSpace} (G : Ground Λ) {x : RealFiltration G.Sub} {h : ℝ}

theorem exists_heightMeasure_le (hx : HtLE x h) :
    ∃ ρ : Measure ℝ, IsProbabilityMeasure ρ ∧ heightMeasure x ≤ ENNReal.ofReal h • ρ := by
  have le : heightMeasure x univ ≤ .ofReal h := by
    rw [heightMeasure_apply, Measure.restrict_univ]; exact hx.le
  let η : FiniteMeasure ℝ := ⟨heightMeasure x, ⟨le.trans_lt ENNReal.ofReal_lt_top⟩⟩
  refine ⟨η.normalize, inferInstance, fun s => ?_⟩
  have eq := congrArg ENNReal.ofNNReal (η.self_eq_mass_mul_normalize s)
  simp only [ENNReal.coe_mul, FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure, FiniteMeasure.ennreal_mass,
    ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] at eq
  exact eq.trans_le (mul_le_mul_left le _)

theorem heightMeasure_copySum_le (hx : HtLE x h) {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (le : heightMeasure x ≤ ENNReal.ofReal h • ρ) (s : Finset ℕ) : heightMeasure (G.copySum s fun _ => x) ≤
      (s.card * ENNReal.ofReal h) • (convPow x.law (s.card - 1) ∗ ρ) := by
  have law (s : Finset ℕ) : (G.copySum s fun _ => x).law = convPow x.law s.card :=
    Measure.ext_of_charFun (funext fun t => by simp [Ground.charFun_law_copySum, charFun_convPow])
  have height (s : Finset ℕ) := G.htLE_copySum (s := s) fun _ _ => hx
  induction s using Finset.induction with
  | empty => simpa using (stepHtLE_zero_iff.2 (height ∅)).le
  | insert i s new ih =>
    have eq : (G.copySum (insert i s) fun _ => x) = (G.split {i}).sum ((G.copy i).filt x) (G.copySum s fun _ => x) := by
      rw [G.copySum_insert new]
      exact (Ground.FiltOn.sum (fun _ => G.on_copy (mem_singleton i) _) (G.filtOn_copySum_compl new _)).symm
    have copy : heightMeasure ((G.copy i).filt x) ≤ heightMeasure x :=
      withDensity_mono (.of_forall fun _ => (G.copy i).height_sub_le _)
    rw [eq]
    refine ((G.split {i}).heightMeasure_sum_le (hx.filt _) (height s)).trans <|
      (add_le_add (conv_le_conv (copy.trans le) le_rfl) (conv_le_conv le_rfl ih)).trans_eq ?_
    rw [law, Embedding.law_filt, Finset.card_insert_of_notMem new, Measure.conv_smul_left,
      Measure.conv_smul_right, ← Measure.conv_assoc, Measure.conv_comm ρ, Nat.add_sub_cancel, Nat.cast_succ,
      add_one_mul, add_smul, add_comm]
    cases s.card
    · simp
    · rfl

theorem eventually_exists_step (centred : x.mean = 0) (ne : x ≠ 0) (hx : HtLE x h) (t : ℝ) {ε : ℝ}
    (pos : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∃ T : G.Sub,
      T.DegGE ((-(h * gaussianPDFReal 0 (‖x‖ ^ 2).toNNReal t) - ε) * √(n + 1)) ∧
      dist ((G.normalSum (n + 1) x).step t) T ≤ ε := by
  have hv : (‖x‖ ^ 2).toNNReal ≠ 0 := by simpa
  have h₀ := hx.nonneg
  have f₀ := gaussianPDFReal_nonneg 0 (‖x‖ ^ 2).toNNReal t
  obtain ⟨η, hη, small⟩ := exists_pos_mul_lt pos h
  obtain ⟨c, lt, lt'⟩ := exists_between (lt_add_of_pos_right (gaussianPDFReal 0 (‖x‖ ^ 2).toNNReal t) hη)
  have near := eventually_gaussian_Ico_le hv lt
  generalize gaussianPDFReal 0 (‖x‖ ^ 2).toNNReal t = f at *
  obtain ⟨r, le, hr, short⟩ := (near.and (Ioo_mem_nhdsGT (show 0 < ε / (f + η) by positivity))).exists
  replace le := le.trans_lt (mul_lt_mul_of_pos_right lt' hr)
  obtain ⟨ρ, _, bound⟩ := exists_heightMeasure_le G hx
  have lim := tendsto_gaussian (ρ := ρ) x.memLp_law.integrable_sq (x.integral_law.trans centred)
    (x.integral_sq_law.trans (Real.coe_toNNReal _ (sq_nonneg _)).symm)
    (ν := fun n => ⟨(convPow x.law n ∗ ρ).map ((√(n + 1))⁻¹ * ·), Measure.isProbabilityMeasure_map (by fun_prop)⟩)
    fun n t => by simp [charFun_map_mul, charFun_conv, charFun_convPow]
  filter_upwards [(tendsto_measureReal_Ico lim hv (lt_add_of_pos_right t hr)).eventually_le_const le,
    (tendsto_measureReal_Ico ((G.tendsto_law_normalSum centred).comp (tendsto_add_atTop_nat 1)) hv
      (lt_add_of_pos_right t hr)).eventually_le_const le] with n first second
  have step (a) : (G.normalSum (n + 1) x).step ((√(n + 1))⁻¹ * a) =
      (G.copySum (Finset.range (n + 1)) fun _ => x).step a := by
    rw [Ground.normalSum, RealFiltration.step_smul (by simp)]
    congr 1; push_cast; field_simp
  have sq : √((n : ℝ) + 1) ^ 2 = n + 1 := Real.sq_sqrt (by positivity)
  have hq : 0 < √((n : ℝ) + 1) := by positivity
  simp only [ProbabilityMeasure.coe_mk, Function.comp_apply] at first second
  generalize √((n : ℝ) + 1) = q at *
  have sub : Ioo (q * t) (q * (t + r)) ⊆ (q⁻¹ * ·) ⁻¹' Ico t (t + r) := fun a ha =>
    ⟨(le_inv_mul_iff₀ hq).2 ha.1.le, (inv_mul_lt_iff₀ hq).2 ha.2⟩
  rw [map_measureReal_apply (by fun_prop) measurableSet_Ico] at first
  obtain ⟨a, ha, deg⟩ := exists_step_of_heightMeasure_le (h := q ^ 2 * h * ((f + η) * r))
    (show q * t < q * (t + r) by nlinarith) (by positivity)
    ((heightMeasure_copySum_le G hx bound (Finset.range (n + 1)) _).trans (by
      rw [Measure.smul_apply, smul_eq_mul, Finset.card_range, Nat.add_sub_cancel, ← ofReal_measureReal,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul' h₀, ← ENNReal.ofReal_mul' measureReal_nonneg,
        Nat.cast_succ, sq]
      gcongr
      exact (measureReal_mono sub).trans first))
  refine ⟨_, ⟨deg.1, le_trans ?_ deg.2⟩, ?_⟩
  · rw [show q ^ 2 * h * ((f + η) * r) / (q * (t + r) - q * t) = h * (f + η) * q by
      rw [← mul_sub, add_sub_cancel_left]; field_simp]
    nlinarith
  · rw [← step, dist_comm, dist_of_le (RealFiltration.antitone_step _ (sub ha).1),
      ← RealFiltration.law_real_Ico _ (sub ha).1]
    exact (measureReal_mono (Ico_subset_Ico_right (sub ha).2.le)).trans
      (second.trans ((le_div_iff₀' (by positivity)).1 short.le))

end FontaineMazurTheory.Gaussian

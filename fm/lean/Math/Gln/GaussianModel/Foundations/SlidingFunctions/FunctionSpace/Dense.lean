import Gln.GaussianModel.Foundations.SlidingFunctions.FunctionSpace.Constructions

noncomputable section
namespace GaussianFoundations.SlidingFunctions
open Filter Topology MeasureTheory Set
variable {ℓ : ℕ} [Fact ℓ.Prime] {Z : Flow} {M : Coefs ℓ}

theorem exists_continuous_tendsto {g : Z → ℝ} (m : Measurable g) {B : ℝ} (b : ∀ ζ, g ζ ∈ Icc 0 B) :
    ∃ f : ℕ → C(Z, ℝ), ∀ᵐ ζ, Tendsto (f · ζ) atTop (𝓝 (g ζ)) := by
  let μ := (volume : Measure Z).toFinite
  have i : MemLp g 1 μ := memLp_of_bounded (.of_forall b) m.aestronglyMeasurable 1
  obtain ⟨F, r, t⟩ := mem_closure_iff_seq_limit.1 (BoundedContinuousFunction.toLp_denseRange ℝ μ ℝ ENNReal.one_ne_top i.toLp)
  choose f e using r
  obtain ⟨n, -, h⟩ := (tendstoInMeasure_of_tendsto_Lp t).exists_seq_tendsto_ae
  refine ⟨fun k => (f (n k)).1, (absolutelyContinuous_toFinite _).ae_le ?_⟩
  filter_upwards [h, i.coeFn_toLp, ae_all_iff.2 fun k => (f k).coeFn_toLp 1 μ ℝ] with ζ h a b
  simpa [← e, a, b] using h

theorem IsNarrow.dense {κ : Z → ℝ} {δ : Z → Controls ℓ → UnitAddCircle} (h : IsNarrow κ δ) :
    ∃ (κ' : ℕ → Z → ℝ) (δ' : ℕ → Z → Controls ℓ → UnitAddCircle) (B : ℝ), (∀ i, IsNarrow (κ' i) (δ' i) ∧ Continuous (κ' i) ∧ Continuous (δ' i)) ∧
      (∀ i ζ, κ' i ζ ≤ B ∧ (κ' i ζ ≠ 0 → |Z.pos ζ| ≤ B)) ∧ ∀ᵐ ζ, Tendsto (κ' · ζ) atTop (𝓝 (κ ζ)) ∧ TendstoUniformly (δ' · ζ) (δ ζ) atTop := by
  obtain ⟨mκ, p, ⟨B, b⟩, mδ, K, k⟩ := h
  have B0 := (p 1).trans (b 1).1
  obtain ⟨f, hf⟩ := exists_continuous_tendsto mκ fun ζ => ⟨p ζ, (b ζ).1⟩
  let E := AddCircle.measurableEquivIco 1 0
  choose g hg using fun y : K → Fin ℓ => exists_continuous_tendsto (g := fun ζ => E (δ ζ (Function.updateFinset 0 K y)))
    (E.measurable.comp (mδ _)).subtype_val fun ζ => Ico_subset_Icc_self (E _).2
  let cut (ζ a) := max 0 (min a (min B (B * (B + 1 - |Z.pos ζ|))))
  have bd (ζ a) : cut ζ a ≤ B + 1 ∧ (cut ζ a ≠ 0 → |Z.pos ζ| ≤ B + 1) := ⟨by grind, fun n => le_of_not_gt fun l => by
    have := mul_nonpos_of_nonneg_of_nonpos B0 (sub_nonpos.2 l.le); grind⟩
  refine ⟨fun i ζ => cut ζ (f i ζ), fun i ζ x => g (K.restrict x) i ζ, B + 1, fun i => ⟨⟨by fun_prop, fun _ => le_max_left .., ⟨_, (bd · _)⟩,
    fun x => by fun_prop, K, fun ζ => Motives.dependsOn_map (Motives.dependsOn_digits K) fun y => (g y i ζ : UnitAddCircle)⟩,
    by fun_prop, by fun_prop⟩, fun _ _ => bd .., ?_⟩
  filter_upwards [hf, ae_all_iff.2 hg] with ζ hf hg
  constructor
  · have : cut ζ (κ ζ) = κ ζ := by
      by_cases n : κ ζ = 0
      · simp [cut, n]
      · have := (b ζ).2 n; have : B ≤ B * (B + 1 - |Z.pos ζ|) := by nlinarith
        simp [cut, this, (b ζ).1, p]
    exact this ▸ (Continuous.tendsto (f := cut ζ) (by fun_prop) _).comp hf
  · refine Metric.tendstoUniformly_iff.2 fun ε p => ?_
    filter_upwards [eventually_all.2 fun y => Metric.tendsto_nhds.1 (((AddCircle.continuous_mk' (1 : ℝ)).tendsto _).comp (hg y)) ε p] with i h x
    rw [dist_comm]
    convert h (K.restrict x)
    exacts [rfl, (k ζ fun i m => by simp [Function.updateFinset, Finset.mem_coe.1 m]).trans (E.symm_apply_apply _).symm]

theorem exists_steps {t : ℕ} {τ : Z → Fin (t + 1)} (m : Measurable τ) :
    ∃ τ' : ℕ → Z → Fin (t + 1), (∀ i, Measurable (τ' i) ∧ ∀ᵐ ζ, ContinuousAt (τ' i) ζ) ∧ ∀ᵐ ζ, ∀ᶠ i in atTop, τ' i ζ = τ ζ := by
  obtain ⟨f, hf⟩ := exists_continuous_tendsto (g := fun ζ => (τ ζ).1) (B := t) (by fun_prop) fun ζ => by simp [Fin.is_le]
  obtain ⟨θ, n, a, b⟩ := ((countable_iUnion fun i => countable_iUnion fun k : ℤ => Measure.countable_meas_level_set_pos (μ := volume)
    (g := fun ζ => k - f i ζ) (by fun_prop)).dense_compl ℝ).exists_between zero_lt_one
  have loc {x : ℝ} (h : ⌊x⌋ ≠ x) : ∀ᶠ y in 𝓝 x, ⌊y⌋ = ⌊x⌋ :=
    eventually_of_mem (Ico_mem_nhds ((Int.floor_le x).lt_of_ne h) (Int.lt_floor_add_one x)) (Int.floor_eq_on_Ico _)
  let F (k : ℤ) := Fin.ofNat (t + 1) k.toNat
  refine ⟨fun i ζ => F ⌊f i ζ + θ⌋, fun i => ⟨(measurable_of_countable F).comp (by fun_prop), ?_⟩, hf.mono fun ζ h => ?_⟩
  · have (k : ℤ) : ∀ᵐ ζ, k - f i ζ ≠ θ := by simp at n; simpa [ae_iff] using n i k
    filter_upwards [ae_all_iff.2 this] with ζ h
    exact tendsto_nhds_of_eventually_eq (((((f i).continuous.tendsto ζ).add_const θ).eventually
      (loc fun e => h ⌊f i ζ + θ⌋ (by linarith))).mono fun _ => congrArg F)
  · have e : ⌊(τ ζ).1 + θ⌋ = (τ ζ).1 := by simp [a.le, b]
    filter_upwards [(h.add_const θ).eventually (loc (by simp [e, a.ne']))] with i h
    simp [h, e, F]

namespace Style

structure Converges (A' : ℕ → Style M Z) (A : Style M Z) : Prop where
  bounded : ∃ B, ∀ i ζ, (A' i).strength ζ ≤ B ∧ ((A' i).strength ζ ≠ 0 → |Z.pos ζ| ≤ B)
  tendsto : ∀ᵐ ζ, Tendsto (fun i => (A' i).strength ζ) atTop (𝓝 (A.strength ζ)) ∧
    TendstoUniformly (fun i => (A' i).shift ζ) (A.shift ζ) atTop ∧ ∀ᶠ i in atTop, (A' i).type ζ = A.type ζ

def AEContinuous (A : Style M Z) : Prop := ∀ᵐ ζ, ContinuousAt A.strength ζ ∧ ContinuousAt A.type ζ ∧ ContinuousAt A.shift ζ

theorem exists_converges (A : Style M Z) : ∃ A' : ℕ → Style M Z, Converges A' A ∧ ∀ i, (A' i).AEContinuous := by
  obtain ⟨κ, δ, B, h, b, t⟩ := A.narrow.dense
  obtain ⟨τ, k, s⟩ := exists_steps A.measurable_type
  exact ⟨fun i => ⟨κ i, τ i, δ i, (h i).1, (k i).1⟩, ⟨⟨B, b⟩, (t.and s).mono fun _ => and_assoc.1⟩,
    fun i => (k i).2.mono fun _ c => ⟨(h i).2.1.continuousAt, c, (h i).2.2.continuousAt⟩⟩

theorem Converges.shifted {A' A₁' : ℕ → Style M Z} {A A₁ δ} (h : Converges A' A) (s : A.Shifted A₁ δ) (s' : ∀ i, (A' i).Shifted (A₁' i) δ) :
    Converges A₁' A₁ := by
  refine ⟨by simpa only [(s' _).1] using h.1, h.2.mono fun ζ ⟨a, b, c⟩ => ?_⟩
  simp only [s.1, s.2, s.3, (s' _).1, (s' _).2, (s' _).3, Metric.tendstoUniformly_iff] at b ⊢
  exact ⟨a, fun ε p => ((b ε p).and c).mono fun i h => by simpa [h.2] using h.1, c⟩

end GaussianFoundations.SlidingFunctions.Style

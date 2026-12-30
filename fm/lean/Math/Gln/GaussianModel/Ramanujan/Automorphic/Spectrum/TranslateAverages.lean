import Gln.GaussianModel.Ramanujan.Automorphic.Spectrum.CongruenceSubgroups
import Gln.GaussianModel.Ramanujan.Automorphic.HeckeLatticeSums

noncomputable section
namespace RamanujanBound.Cusp.Spectrum
open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement Topology Filter Bounded
open scoped BoundedContinuousFunction
variable {n N : ℕ} {E : Type} [Field E] [NumberField E] {v : Place E}

variable (n E) in
abbrev Fn := GA n E →ᵇ ℂ

variable {φ : Fn n E} {k l : GA n E}

def rightBy (k : GA n E) : Fn n E →L[ℂ] Fn n E := BoundedContinuousFunction.compContinuousCLM ℂ ℂ (.mulRight k)

@[simp] theorem rightBy_apply (g) : rightBy k φ g = φ (g * k) := rfl

theorem rightBy_mul : rightBy (k * l) φ = rightBy k (rightBy l φ) := by ext; simp [mul_assoc]

theorem commute_rightBy (c : Commute k l) : Commute (rightBy k) (rightBy l) := by ext; simp [mul_assoc, c.eq]

theorem isUnramified_iff : IsUnramified v φ ↔ ∀ k ∈ maximalCompact n v, rightBy (matrixAt v k) φ = φ := by
  simp only [IsUnramified, DFunLike.ext_iff, rightBy_apply]

def hecke (v : Place E) (j : ℕ) : Fn n E →L[ℂ] Fn n E := ∑ A ∈ Lat.down j (.std _ _ n : LatAt n v), rightBy (matrixAt v A.rep)

theorem coe_hecke (j) : ⇑(hecke v j φ) = heckeOp v j φ := by ext; simp [hecke, heckeOp]

theorem satake_iff {α} : HasSatake v φ α ↔ IsUnramified v φ ∧ ∀ j, hecke v j φ = heckeValue v.asIdeal.absNorm α j • φ := by
  simp only [hasSatake_iff, DFunLike.ext'_iff, coe_hecke]; rfl

section
variable {X : Type} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] {h : X → GA n E} (m : Measurable h)
include m

theorem integrable_comp (φ : Fn n E) : Integrable (fun x => φ (h x)) μ := (φ.integrable _).comp_measurable m

theorem exists_smear : ∃ T : Fn n E →L[ℂ] Fn n E, ∀ φ g, T φ g = ∫ x, φ (g * h x) ∂μ := by
  have i (φ g) := integrable_comp μ (m.const_mul g) φ
  have b (φ : Fn n E) (g) := norm_integral_le_of_norm_le_const (μ := μ) (.of_forall fun x => φ.norm_coe_le_norm (g * h x))
  refine ⟨LinearMap.mkContinuous ⟨⟨fun φ => .ofNormedAddCommGroup _ ?_ _ (b φ), fun φ ψ => ?_⟩, fun c φ => ?_⟩ (μ.real .univ) fun φ => ?_, fun _ _ => rfl⟩
  · exact continuous_of_dominated (fun g => (i φ g).1) (fun _ => .of_forall fun _ => φ.norm_coe_le_norm _) (integrable_const _)
      (.of_forall fun _ => φ.continuous.comp (continuous_mul_const _))
  · ext g; exact integral_add (i ..) (i ..)
  · ext g; exact integral_smul c _
  · exact (BoundedContinuousFunction.norm_le (by positivity)).2 fun g => (b φ g).trans_eq (mul_comm ..)

def smear : Fn n E →L[ℂ] Fn n E := (exists_smear μ m).choose

theorem smear_apply (g) : smear μ m φ g = ∫ x, φ (g * h x) ∂μ := (exists_smear μ m).choose_spec ..

theorem commute_smear (c : ∀ x, Commute (h x) k) : Commute (smear μ m) (rightBy k) := by ext; simp [smear_apply, mul_assoc, (c _).eq]

end

def IsCusp (φ : Fn n E) : Prop := (∀ γ g, φ (global γ * g) = φ g) ∧ ∀ k, 0 < k → k < n → ∀ g, ∫ x, φ (unipotent k x * g) ∂box n E = 0

theorem isCuspForm_iff : IsCuspForm φ ↔ φ ≠ 0 ∧ IsCusp φ :=
  ⟨fun h => ⟨fun e => h.1 congr(⇑$e), h.left, (isCuspidal_iff h.2 h.left).1 h.cuspidal⟩,
    fun ⟨a, b, c⟩ => ⟨fun e => a (DFunLike.coe_injective e), φ.continuous, ⟨_, φ.norm_coe_le_norm⟩, b, (isCuspidal_iff φ.continuous b).2 c⟩⟩

theorem exists_fn {φ : GA n E → ℂ} (h : IsCuspForm φ) : ∃ ψ : Fn n E, ψ = φ := h.bounded.elim fun _ b => ⟨.ofNormedAddCommGroup φ h.2 _ b, rfl⟩

variable (n E) in
theorem exists_cusps : ∃ M : Submodule ℂ (Fn n E), IsClosed (M : Set (Fn n E)) ∧ ∀ φ, φ ∈ M ↔ IsCusp φ := by
  let e (g : GA n E) : Fn n E →L[ℂ] ℂ := BoundedContinuousFunction.evalCLM ℂ g
  choose T t using fun k (g : GA n E) => exists_smear (box n E) ((continuous_unipotent (k := k)).mul_const g).measurable
  refine ⟨(⨅ (γ) (g), (e (global γ * g) - e g).ker) ⊓ ⨅ (k) (_ : 0 < k) (_ : k < n) (g), (e 1 ∘L T k g).ker, ?_, fun φ => ?_⟩
  · simp only [Submodule.coe_inf, Submodule.coe_iInf]
    apply IsClosed.inter <;> repeat refine isClosed_iInter fun _ => ?_
    all_goals exact ContinuousLinearMap.isClosed_ker _
  · simp [IsCusp, e, t, sub_eq_zero]

protected theorem IsCusp.smear {X : Type} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] {h : X → GA n E} (m : Measurable h)
    (c : IsCusp φ) : IsCusp (smear μ m φ) := by
  refine ⟨by simp [smear_apply, mul_assoc, c.1], fun k a b g => ?_⟩
  simp only [smear_apply, mul_assoc]
  rw [integral_integral_swap (f := fun x y => φ (unipotent k x * (g * h y)))
    (integrable_comp _ ((continuous_unipotent.measurable.comp measurable_fst).mul ((m.comp measurable_snd).const_mul g)) φ)]
  simp only [c.2 k a b, integral_zero]

def HasLevel (N : ℕ) (φ : Fn n E) : Prop := ∀ k ∈ principal n N E, rightBy k φ = φ

theorem HasLevel.isUnramified (h : HasLevel N φ) (e : ‖(N : v.adicCompletion E)‖ = 1) : IsUnramified v φ :=
  isUnramified_iff.2 fun _ m => h _ (matrixAt_mem_of_norm e m)

theorem HasLevel.of_away (u : IsUnramified v φ) (h : ∀ k ∈ principal n N E, comp v k = 1 → rightBy k φ = φ) : HasLevel N φ := fun k m => by
  rw [← inv_mul_cancel_right k (matrixAt v (comp v k)), rightBy_mul, isUnramified_iff.1 u _ (comp_mem m v)]
  exact h _ (mul_mem m (inv_mem (matrixAt_mem ((mem_principal.1 m).2 v)))) (by simp)

theorem swap {S T : Fn n E →L[ℂ] Fn n E} (c : Commute S T) : T (S φ) = S (T φ) := congr($c.eq.symm φ)

theorem unramified_map {T : Fn n E →L[ℂ] Fn n E} (c : ∀ h, Commute T (rightBy (matrixAt v h))) (u : IsUnramified v φ) : IsUnramified v (T φ) :=
  isUnramified_iff.2 fun k m => by rw [swap (c k), isUnramified_iff.1 u k m]

theorem commute_hecke {T : Fn n E →L[ℂ] Fn n E} (c : ∀ h, Commute T (rightBy (matrixAt v h))) (j) : Commute T (hecke v j) :=
  .sum_right _ _ _ fun _ _ => c _

theorem exists_nhds_smear {g} (ne : φ g ≠ 0) : ∃ V ∈ 𝓝 1, ∀ {X : Type} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] [NeZero μ]
    {h : X → GA n E} (m : Measurable h), (∀ᵐ x ∂μ, h x ∈ V) → smear μ m φ g ≠ 0 := by
  have p := norm_pos_iff.2 ne
  refine ⟨_, mem_map.1 ((φ.continuous.comp' (continuous_const_mul g)).tendsto' 1 _ (by simp) (Metric.closedBall_mem_nhds (φ g) (half_pos p))),
    fun μ _ _ _ m near e => ?_⟩
  have := (convex_closedBall ..).average_mem Metric.isClosed_closedBall near (integrable_comp _ (m.const_mul g) φ)
  rw [average_eq, ← smear_apply _ m, e] at this
  exact (half_lt_self p).not_ge (by simpa using this)

theorem exists_level {φ : GA n E → ℂ} {α} (h : IsCuspForm φ) (s : HasSatake v φ α) :
    ∃ N ≠ 0, ∃ ψ : Fn n E, IsCuspForm ψ ∧ HasSatake v ψ α ∧ HasLevel N ψ := by
  obtain ⟨φ, rfl⟩ := exists_fn h
  obtain ⟨g, ne⟩ : ∃ g, φ g ≠ 0 := Function.ne_iff.1 h.1
  obtain ⟨V, small, ne⟩ := exists_nhds_smear ne
  obtain ⟨N, pos, near⟩ := exists_principal_subset small
  let H := principal n N E ⊓ (comp v).ker
  have : CompactSpace H := isCompact_iff_compactSpace.1 (isCompact_principal.inter_right (isClosed_eq continuous_comp continuous_const))
  have m : Measurable fun k : H => k.1 := measurable_subtype_coe
  have c (h) := commute_smear .haar m fun k => commute_matrixAt k.2.2 h
  refine ⟨N, pos, smear .haar m φ, isCuspForm_iff.2 ⟨fun e => ?_, (isCuspForm_iff.1 h).2.smear ..⟩,
    satake_iff.2 ⟨unramified_map c s.1, fun j => ?_⟩, .of_away (unramified_map c s.1) fun k a b => ?_⟩
  · exact ne .haar m (.of_forall fun k => near k.2.1) congr($e g)
  · rw [swap (commute_hecke c _), (satake_iff.1 s).2, map_smul]
  · ext g
    simpa [smear_apply, mul_assoc] using integral_mul_left_eq_self (μ := .haar) (fun k : H => φ (g * k)) ⟨k, a, b⟩

end RamanujanBound.Cusp.Spectrum

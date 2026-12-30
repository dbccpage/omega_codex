import Gln.Results.AllFields.ArchimedeanComponents.Steps
import Gln.Results.Clauses.AutomorphicForms.Eigenforms.IntegrabilityModuloCentre

set_option autoImplicit false

open MeasureTheory Matrix
open scoped ENNReal InnerProductSpace Pointwise

noncomputable section
namespace MainClauses.ArithmeticGeometry.Infinity
open SymplecticTransfer (URep)
open LocalHarmonicAnalysis (UnitaryContinuousRep)
open LocalHarmonicAnalysis.GlobalFlathSymplectic (IsKFiniteVector₂)
open CyclicBaseChange.V CyclicBaseChange.V.InvariantSubspaceAdmissibility
open RamanujanSelberg.HarishChandraXiIntegrability (SLn)
open MainClauses.ArithmeticGeometry.Eigen (IsAlmostSquareIntegrable IsAlmostSquareIntegrableOnSL)
namespace Diagonal

theorem average {X H : Type} [MeasurableSpace X] [MeasurableSpace H] {ν : Measure X} (μ : Measure H) [SFinite ν] [IsProbabilityMeasure μ]
    {p : ℝ} (hp : 1 < p) (G : X → H → ℝ≥0∞) (hG : Measurable (Function.uncurry G)) {B M : ℝ≥0∞} (hB : B < ∞) (hM : M < ∞)
    (h : ∀ k, ∫⁻ s, G s k ^ p ∂ν ≤ B) {f : X → ℝ≥0∞} (hf : ∀ s, f s ≤ M * ∫⁻ k, G s k ∂μ) : ∫⁻ s, f s ^ p ∂ν < ∞ := by
  have hcj := Real.HolderConjugate.conjExponent hp
  have hM' := ENNReal.rpow_lt_top_of_nonneg hcj.nonneg hM.ne
  have pt : ∀ s, f s ^ p ≤ M ^ p * ∫⁻ k, G s k ^ p ∂μ := fun s => by
    have := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hcj (f := G s) (g := fun _ => 1) hG.of_uncurry_left.aemeasurable aemeasurable_const
    simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, measure_univ] at this
    have h2 := ENNReal.rpow_le_rpow ((hf s).trans (mul_le_mul' le_rfl this)) hcj.nonneg
    rwa [ENNReal.mul_rpow_of_nonneg _ _ hcj.nonneg, ← ENNReal.rpow_mul, one_div_mul_cancel hcj.pos.ne', ENNReal.rpow_one] at h2
  refine (lintegral_mono pt).trans_lt ?_
  rw [lintegral_const_mul' _ _ hM'.ne, lintegral_lintegral_swap (f := fun s k => G s k ^ p) (hG.pow_const p).aemeasurable]
  refine ENNReal.mul_lt_top hM' ((lintegral_mono h).trans_lt ?_)
  rwa [lintegral_const, measure_univ, mul_one]

theorem enorm_symm {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (a b : E) : ‖⟪a, b⟫_ℂ‖ₑ = ‖⟪b, a⟫_ℂ‖ₑ := by
  rw [← ofReal_norm, norm_inner_symm, ofReal_norm]

section
variable {S H G : Type} [Group S] [TopologicalSpace S] [IsTopologicalGroup S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
  [MeasurableSpace S] [BorelSpace S] (ν : Measure S) [ν.IsHaarMeasure] [Group H] [TopologicalSpace H] [CompactSpace H] (j : H →* S) (hj : Continuous j)
include hj

theorem map_right (k : H) : ν.map (· * j k) = ν := by
  have h := Measure.isMulLeftInvariant_eq_smul (ν.map (· * j k)) ν
  generalize Measure.haarScalarFactor (ν.map (· * j k)) ν = c at h
  obtain ⟨C, hC, h1⟩ := exists_compact_mem_nhds (1 : S)
  have hA : IsCompact (C * Set.range j) := hC.mul (isCompact_range hj)
  have e : (· * j k) ⁻¹' (C * Set.range j) = C * Set.range j := by
    ext x
    constructor
    · rintro ⟨c, hc, _, ⟨l, rfl⟩, e⟩
      have e' : c * j l = x * j k := e
      refine ⟨c, hc, _, ⟨l * k⁻¹, rfl⟩, ?_⟩
      show c * j (l * k⁻¹) = x
      rw [map_mul, map_inv, ← mul_assoc, e', mul_inv_cancel_right]
    · rintro ⟨c, hc, _, ⟨l, rfl⟩, rfl⟩
      exact ⟨c, hc, _, ⟨l * k, rfl⟩, by simp only [map_mul, mul_assoc]⟩
  have sub : C ⊆ C * Set.range j := fun c hc => ⟨c, hc, 1, ⟨1, map_one j⟩, mul_one c⟩
  have p : ν (C * Set.range j) ≠ 0 := (Measure.measure_pos_of_mem_nhds ν (Filter.mem_of_superset h1 sub)).ne'
  have h2 : ν.map (· * j k) (C * Set.range j) = (c • ν) (C * Set.range j) := by rw [h]
  rw [Measure.map_apply (measurable_mul_const _) hA.measurableSet, e, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul] at h2
  have h3 : (1 : ℝ≥0∞) = c := (ENNReal.mul_left_inj p hA.measure_lt_top.ne).1 ((one_mul _).trans h2)
  rw [h, ENNReal.coe_eq_one.1 h3.symm, one_smul]

theorem both [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [IsProbabilityMeasure μ] [Group G] [TopologicalSpace G] (R : UnitaryContinuousRep G) (i : S →* G) (hi : Continuous i)
    {M : ℝ≥0∞} (hM : M < ∞) (T : R.E → R.E) (hT : ∀ t x, ‖⟪t, T x⟫_ℂ‖ₑ ≤ M * ∫⁻ k, ‖⟪t, R.ρ (i (j k)) x⟫_ℂ‖ₑ ∂μ) {p : ℝ} (hp : 1 < p) {x y : R.E}
    (h : MemLp (fun s => ⟪y, R.ρ (i s) x⟫_ℂ) (.ofReal p) ν) : MemLp (fun s => ⟪T y, R.ρ (i s) (T x)⟫_ℂ) (.ofReal p) ν := by
  have p0 : 0 < p := one_pos.trans hp
  have ct : ∀ x y : R.E, Continuous fun s => ⟪y, R.ρ (i s) x⟫_ℂ := fun x y => continuous_const.inner ((R.cont x).comp hi)
  have mem : ∀ x y : R.E, MemLp (fun s => ⟪y, R.ρ (i s) x⟫_ℂ) (.ofReal p) ν ↔ ∫⁻ s, ‖⟪y, R.ρ (i s) x⟫_ℂ‖ₑ ^ p ∂ν < ∞ := fun x y => by
    rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by simpa using p0) ENNReal.ofReal_ne_top (ct x y).aestronglyMeasurable,
      ENNReal.toReal_ofReal p0.le]
  rw [mem] at h ⊢
  have h' : ∫⁻ s, ‖⟪T y, R.ρ (i s) x⟫_ℂ‖ₑ ^ p ∂ν < ∞ :=
    average μ hp (fun s k => ‖⟪y, R.ρ (i ((j k)⁻¹ * s)) x⟫_ℂ‖ₑ)
      ((ct x y).comp ((hj.comp continuous_snd).inv.mul continuous_fst)).measurable.enorm h hM
      (fun k => (lintegral_mul_left_eq_self (fun s => ‖⟪y, R.ρ (i s) x⟫_ℂ‖ₑ ^ p) (j k)⁻¹).le) fun s => by
        rw [enorm_symm]
        refine (hT _ _).trans_eq (congrArg _ (lintegral_congr fun k => ?_))
        rw [enorm_symm, in_inv, map_mul i, map_inv i, R.mul]
  exact average μ hp (fun s k => ‖⟪T y, R.ρ (i (s * j k)) x⟫_ℂ‖ₑ)
    ((ct x (T y)).comp (continuous_fst.mul (hj.comp continuous_snd))).measurable.enorm h' hM
    (fun k => ((MeasurePreserving.mk (measurable_mul_const (j k)) (map_right ν j hj k)).lintegral_comp
      ((ct x (T y)).measurable.enorm.pow_const p)).le) fun s => by
      rw [← inv_inv (i s), ← in_inv]
      refine (hT _ _).trans_eq (congrArg _ (lintegral_congr fun k => ?_))
      rw [in_inv, inv_inv, map_mul i, R.mul]
end

theorem O_dom {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [MeasurableSpace H]
    [BorelSpace H] [SecondCountableTopology H] (π : UnitaryContinuousRep H) (μ : Measure H) [μ.IsHaarMeasure] [IsProbabilityMeasure μ] (a b t x : π.E) :
    ‖⟪t, O π μ a b x⟫_ℂ‖ₑ ≤ .ofReal (‖b‖ * ‖a‖) * ∫⁻ k, ‖⟪t, π.ρ k x⟫_ℂ‖ₑ ∂μ := by
  rw [O_in, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun k => ?_)
  rw [enorm_mul]
  refine mul_le_mul' ?_ le_rfl
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal ((norm_inner_le_norm _ _).trans_eq (by rw [LinearIsometryEquiv.norm_map]))

theorem cyclic {G : Type} [Group G] [TopologicalSpace G] (σ : URep G) {v : σ.E} (hv : v ≠ 0) (x : σ.E) :
    x ∈ (Submodule.span ℂ (Set.range fun g => σ.ρ g v)).topologicalClosure := by
  set V := Submodule.span ℂ (Set.range fun g => σ.ρ g v) with hV
  have hi : ∀ g, ∀ y ∈ V.topologicalClosure, σ.ρ g y ∈ V.topologicalClosure := fun g =>
    Submodule.topologicalClosure_minimal V (t := V.topologicalClosure.comap (σ.ρ g).toLinearEquiv.toLinearMap)
      (Submodule.span_le.2 (by
        rintro _ ⟨h, rfl⟩
        exact V.le_topologicalClosure (Submodule.subset_span ⟨g * h, (LocalHarmonicAnalysis.ur σ).mul g h v⟩)))
      (V.isClosed_topologicalClosure.preimage (σ.ρ g).continuous)
  rcases σ.irr _ V.isClosed_topologicalClosure hi with h | h
  · have : v ∈ V.topologicalClosure := V.le_topologicalClosure (Submodule.subset_span ⟨1, (LocalHarmonicAnalysis.ur σ).one v⟩)
    rw [h] at this
    exact absurd this hv
  · rw [h]; trivial

open LocalHarmonicAnalysis.Lr
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem range_finite (hn : 0 < n) {R : UnitaryContinuousRep (GL (Fin n) 𝕜)} (A : AdR R) {a : R.E} (ha : IsKFiniteVector₂ R (MaximalCompactGL 𝕜 n) a)
    (hd : ∀ x, x ∈ (Submodule.span ℂ (Set.range fun g => R.ρ g a)).topologicalClosure) (b : R.E) :
    ∃ W : Submodule ℂ R.E, FiniteDimensional ℂ W ∧ ∀ v, OO R a b v ∈ W := by
  set U : Submodule ℂ R.E := Submodule.span ℂ ((fun k => (RestrictionToSpecialUnitary R).ρ k a) '' (⊤ : Subgroup (SpecialUnitaryCompact 𝕜 n))) with hU
  have : FiniteDimensional ℂ U := kf_down ha
  choose c e h E using exists_specialUnitary_decomposition hn A
  have m : ∀ k, (RestrictionToSpecialUnitary R).ρ (h k) a ∈ U := fun k => Submodule.subset_span ⟨h k, trivial, rfl⟩
  let Φ : (Bool → Module.Dual ℂ U) →ₗ[ℂ] (MaximalCompactGL 𝕜 n → ℂ) :=
    { toFun := fun φ k => c k * φ (e k) ⟨_, m k⟩
      map_add' := fun _ _ => funext fun k => mul_add _ _ _
      map_smul' := fun _ _ => funext fun k => mul_left_comm _ _ _ }
  obtain ⟨W, hW, H⟩ := A.adm a ha (LinearMap.range Φ) inferInstance
  refine ⟨W, hW, fun v => H _ (hd _) fun z => ⟨fun i =>
    (innerSL ℂ z).toLinearMap ∘ₗ (R.ρ (ep 𝕜 n i)).toLinearEquiv.toLinearMap ∘ₗ CoefficientOperatorLinear (RestrictionToSpecialUnitary R) (hm _) b v ∘ₗ U.subtype,
    funext fun k => ?_⟩⟩
  rw [E, inner_smul_right, O_eq]; rfl

theorem averaged (R : UnitaryContinuousRep (GL (Fin n) 𝕜)) (a b : R.E) {x y : R.E} (h : IsAlmostSquareIntegrableOnSL fun g => ⟪y, R.ρ g x⟫_ℂ) : IsAlmostSquareIntegrableOnSL fun g => ⟪OO R a b y, R.ρ g (OO R a b x)⟫_ℂ := by
  let _ : MeasurableSpace (SLn 𝕜 n) := borel _
  have : BorelSpace (SLn 𝕜 n) := ⟨rfl⟩
  intro ν hν p hp
  exact both (S := SLn 𝕜 n) (H := SpecialUnitaryCompact 𝕜 n) ν (Subgroup.inclusion inf_le_right) (continuous_subtype_val.subtype_mk _) (hm (SpecialUnitaryCompact 𝕜 n)) R (SLn 𝕜 n).subtype
    continuous_subtype_val ENNReal.ofReal_lt_top (OO R a b) (O_dom (RestrictionToSpecialUnitary R) _ a b) (by linarith) (h ν hν p hp)

theorem span (R : UnitaryContinuousRep (GL (Fin n) 𝕜)) {u v : R.E} (h : ∀ g, IsAlmostSquareIntegrableOnSL fun s => ⟪v, R.ρ (g * s) u⟫_ℂ) {y : R.E}
    (hy : y ∈ Submodule.span ℂ (Set.range fun g => R.ρ g v)) : IsAlmostSquareIntegrableOnSL fun s => ⟪y, R.ρ s u⟫_ℂ := by
  intro ν hν p hp
  induction hy using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨g, rfl⟩ := hx
    simpa only [in_inv, R.mul] using h g⁻¹ ν hν p hp
  | zero => simp only [inner_zero_left]; exact MemLp.zero'
  | add _ _ _ _ h1 h2 => simp only [inner_add_left]; exact h1.add h2
  | smul c _ _ h1 => simp only [inner_smul_left]; exact h1.const_mul _

theorem translates (hn : 0 < n) {R : UnitaryContinuousRep (GL (Fin n) 𝕜)} (A : AdR R) {u v : R.E} (h : IsAlmostSquareIntegrable fun g => ⟪v, R.ρ g u⟫_ℂ) (g : GL (Fin n) 𝕜) :
    IsAlmostSquareIntegrableOnSL fun s => ⟪v, R.ρ (g * s) u⟫_ℂ := by
  have : ProperSpace 𝕜 := FiniteDimensional.proper_rclike 𝕜 𝕜
  refine (MainClauses.ArithmeticGeometry.Eigen.centre_aux (fun g => ⟪v, R.ρ g u⟫_ℂ) hn (continuous_const.inner (R.cont u)) fun z g => ?_).1 h g
  obtain ⟨c, hc⟩ := A.cen z
  rw [R.mul, hc, inner_smul_right, norm_mul]
  by_cases x0 : R.ρ g u = 0
  · simp [x0]
  have := (R.ρ (GeneralLinearGroup.scalar (Fin n) z)).norm_map (R.ρ g u)
  rw [hc, norm_smul, mul_eq_right₀ (norm_ne_zero_iff.2 x0)] at this
  rw [this, one_mul]
end Diagonal

open MainClauses.ArithmeticGeometry.Infinity.Diagonal LocalHarmonicAnalysis.Lr in
theorem s_one (_ : St_bridge) (m : St_module) : St_one := by
  intro 𝕜 _ n hn σ u v h0 h
  have A := (m 𝕜 n hn σ).2
  have hu : u ≠ 0 := by rintro rfl; exact h0 (funext fun g => by simp [URep.co])
  have hv : v ≠ 0 := by rintro rfl; exact h0 (funext fun g => by simp [URep.co])
  obtain ⟨a, ha, hau⟩ := A.den u hu
  have a0 : a ≠ 0 := by rintro rfl; exact hau (inner_zero_left _)
  obtain ⟨W, hW, H⟩ := range_finite hn A ha (cyclic σ a0) u
  obtain ⟨y, hy, e⟩ := clo (OO (LocalHarmonicAnalysis.ur σ) a u) _ W (fun x _ => H x) (cyclic σ hv u)
  have := averaged (LocalHarmonicAnalysis.ur σ) a u (span (LocalHarmonicAnalysis.ur σ) (translates hn A h) hy)
  rw [e] at this
  exact ⟨OO (LocalHarmonicAnalysis.ur σ) a u u, fun z => O_pos (RestrictionToSpecialUnitary (LocalHarmonicAnalysis.ur σ)) (hm _) hau ((congrArg _ z).trans (inner_zero_right _)), this⟩

end MainClauses.ArithmeticGeometry.Infinity

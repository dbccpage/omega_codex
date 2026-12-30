import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.Defs
import Gln.Functoriality.SmallRank.RealGroups.LocallySymmetricDeRham.Convolution
import Gln.Functoriality.SmallRank.RealGroups.LocallySymmetricDeRham.Defs
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.InvariantExtension
section
open scoped Matrix Topology Classical ContDiff Pointwise
open MeasureTheory Filter Set
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace CutoffConvolution
open LocallySymmetricDeRham.RightConvolutionHeight (rightConvolutionFirstVariable smooth_cvol rightConvolutionFirstVariable_right_invariant rightConvolutionFirstVariable_left_invariant exists_ne_zero_of_rightConvolution_ne_zero rightConvolutionFirstVariable_eq_one continuous_rightConvolutionFirstVariable abs_rightConvolutionFirstVariable_le)
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] {S : Sym G A ι κ}
  {Γ : Subgroup (G × Gf)} {Kf : Subgroup Gf}

theorem bump (S : Sym G A ι κ) (μ : Measure G) [μ.IsHaarMeasure] : ∃ φ : G → ℝ, IsLocallySmoothRestriction S.toLG φ ∧ HasCompactSupport φ ∧
    (∀ k ∈ S.K, ∀ z, φ (k * z) = φ z) ∧ ∫ z, φ z ∂μ = 1 ∧ ∀ z, 0 ≤ φ z := by
  obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := exists_contDiff_tsupport_subset (n := ⊤) (S.U_open.mem_nhds S.U_zero)
  have sm : IsLocallySmoothRestriction S.toLG fun z => ψ (S.pt z⁻¹) := S.smooth_pt₂.inv.comp h3
  have cs : HasCompactSupport fun z => ψ (S.pt z⁻¹) := by
    refine HasCompactSupport.intro ((S.proper _ h1 h2).inv) fun z hz => ?_
    exact image_eq_zero_of_notMem_tsupport (f := ψ) (by simpa [Sym.pt] using hz)
  have pos : 0 < ∫ z, ψ (S.pt z⁻¹) ∂μ :=
    Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := (1 : G)) sm.cont cs
      (fun z => (h4 ⟨_, rfl⟩).1) (by simp [S.pt_one, h5])
  refine ⟨fun z => (∫ z, ψ (S.pt z⁻¹) ∂μ)⁻¹ * ψ (S.pt z⁻¹), IsLocallySmoothRestriction.mul (smooth_const_lieGroup _) sm, cs.mul_left, fun k hk z => ?_, ?_,
    fun z => mul_nonneg (inv_nonneg.2 pos.le) (h4 ⟨_, rfl⟩).1⟩
  · simp only [mul_inv_rev, S.pt_R (S.K.inv_mem hk)]
  · rw [integral_const_mul, inv_mul_cancel₀ pos.ne']

theorem cvol_nonneg (μ : Measure G) {φ : G → ℝ} {u : G × Gf → ℝ} (hφ : ∀ z, 0 ≤ φ z) (hu : ∀ w, 0 ≤ u w) (x : G × Gf) :
    0 ≤ rightConvolutionFirstVariable μ φ u x := integral_nonneg fun z => mul_nonneg (hφ _) (hu _)

theorem abs_cvol_le_one (μ : Measure G) [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant] {φ : G → ℝ} (hφ : Continuous φ)
    (hs : HasCompactSupport φ) (h0 : ∀ z, 0 ≤ φ z) (h1 : ∫ z, φ z ∂μ = 1) {u : G × Gf → ℝ} (hu : ∀ w, |u w| ≤ 1) (x : G × Gf) :
    |rightConvolutionFirstVariable μ φ u x| ≤ 1 := by
  have := abs_rightConvolutionFirstVariable_le μ hφ hs hu x
  have e : ∫ z, |φ z| ∂μ = 1 := by
    rw [← h1]
    exact integral_congr_ae (.of_forall fun z => abs_of_nonneg (h0 z))
  rwa [e, one_mul] at this

theorem open_set {B : Set G} (hB : IsOpen B) (P : G → Prop) : IsOpen {z : G | ∃ q ∈ B, P (z * q)} := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro z ⟨q, hq, h⟩
  have c : Continuous fun z' : G => z'⁻¹ * (z * q) := continuous_inv.mul continuous_const
  have m : (fun z' : G => z'⁻¹ * (z * q)) ⁻¹' B ∈ 𝓝 z := (hB.preimage c).mem_nhds (by simpa using hq)
  filter_upwards [m] with z' h'
  exact ⟨_, h', by simpa using h⟩

theorem cut_fn {R : ℝ → G × Gf → Prop} (hR : InvariantRegionFamily Γ S.K Kf R) : ∃ c : ℝ, 0 ≤ c ∧ ∀ T, ∃ f : G × Gf → ℝ,
    (∀ y, UnitaryBaseChange.IsLocallySmoothRestriction S.toLG fun x => f (x, y)) ∧ (∀ γ ∈ Γ, ∀ x, f (γ * x) = f x) ∧
    (∀ k ∈ S.K, ∀ u ∈ Kf, ∀ x : G × Gf, f (x.1 * k, x.2 * u) = f x) ∧
    (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧ (∀ x, f x ≠ 0 → R T x) ∧ ∀ x, R (T + c) x → f x = 1 := by
  let μ : Measure G := Measure.haar
  obtain ⟨φ, sm, cs, hK, h1, hp⟩ := bump S μ
  obtain ⟨K0, cK0, nK0⟩ := exists_compact_mem_nhds (1 : G)
  set B := interior K0 with hBdef
  have oB : IsOpen B := isOpen_interior
  have oneB : (1 : G) ∈ B := mem_interior_iff_mem_nhds.2 nK0
  set W : Set G := tsupport φ * tsupport φ with hW
  have cW : IsCompact W := cs.isCompact.mul cs.isCompact
  set Q₀ : Set G := K0⁻¹ ∪ W ∪ W⁻¹ with hQ₀
  have cQ₀ : IsCompact Q₀ := (cK0.inv.union cW).union cW.inv
  obtain ⟨c, hc0, hc⟩ := hR.lip (Q₀ ×ˢ {(1 : Gf)}) (cQ₀.prod isCompact_singleton)
  have step : ∀ T (x : G × Gf) (g : G), g ∈ Q₀ → R (T + c) x → R T (x.1 * g, x.2) := fun T x g hg h => by
    have := hc T x (g, 1) ⟨hg, rfl⟩ h
    have e : x * (g, (1 : Gf)) = (x.1 * g, x.2) := by
      ext <;> simp
    rwa [e] at this
  refine ⟨c + c + c, by linarith, fun T => ?_⟩
  let u₀ : G × Gf → ℝ := fun w => if ∃ q ∈ B, R (T + c + c) (w.1 * q, w.2) then 1 else 0
  have hcutoffAbsLeOne : ∀ w, |u₀ w| ≤ 1 := fun w => by simp only [u₀]; split_ifs <;> simp
  have u0p : ∀ w, 0 ≤ u₀ w := fun w => by simp only [u₀]; split_ifs <;> simp
  have u0m : ∀ y, Measurable fun z => u₀ (z, y) := fun y =>
    Measurable.ite (open_set oB fun z => R (T + c + c) (z, y)).measurableSet measurable_const measurable_const
  have u1c : ∀ y, Continuous fun x => rightConvolutionFirstVariable μ φ u₀ (x, y) := fun y => continuous_rightConvolutionFirstVariable μ sm.cont cs y (u0m y) 1 fun w => hcutoffAbsLeOne _
  have kinv : ∀ k ∈ S.K, ∀ z, φ (k⁻¹ * z) = φ z := fun k hk z => hK _ (S.K.inv_mem hk) z
  have u0v : ∀ v ∈ Kf, ∀ z y, u₀ (z, y * v) = u₀ (z, y) := fun v hv z y => by
    have : ∀ q, R (T + c + c) (z * q, y * v) ↔ R (T + c + c) (z * q, y) := fun q => by
      simpa using hR.right (T + c + c) 1 S.K.one_mem v hv (z * q, y)
    simp only [u₀, this]
  have u1v : ∀ v ∈ Kf, ∀ z y, rightConvolutionFirstVariable μ φ u₀ (z, y * v) = rightConvolutionFirstVariable μ φ u₀ (z, y) := fun v hv z y => by
    have := rightConvolutionFirstVariable_right_invariant (Gf := Gf) μ (φ := φ) (u := u₀) (k := 1) (v := v) (by simp) (fun z y => u0v v hv z y) (z, y)
    simpa using this
  have hconvAbsLeOne : ∀ w, |rightConvolutionFirstVariable μ φ u₀ w| ≤ 1 := abs_cvol_le_one μ sm.cont cs hp h1 hcutoffAbsLeOne
  refine ⟨rightConvolutionFirstVariable μ φ (rightConvolutionFirstVariable μ φ u₀), fun y => smooth_cvol μ sm cs y (u1c y), fun γ hγ w => ?_, fun k hk v hv w => ?_, fun w => ?_,
    fun w hw => ?_, fun w hw => ?_⟩
  · refine rightConvolutionFirstVariable_left_invariant μ (fun w => rightConvolutionFirstVariable_left_invariant μ (fun w => ?_) w) w
    have : ∀ q, R (T + c + c) ((γ * w).1 * q, (γ * w).2) ↔ R (T + c + c) (w.1 * q, w.2) := fun q => by
      have e : ((γ * w).1 * q, (γ * w).2) = γ * (w.1 * q, w.2) := by
        ext <;> simp [mul_assoc]
      rw [e]
      exact hR.inv _ γ hγ _
    simp only [u₀, this]
  · exact rightConvolutionFirstVariable_right_invariant μ (kinv k hk) (u1v v hv) w
  · exact ⟨cvol_nonneg μ hp (cvol_nonneg μ hp u0p) w, (abs_le.1 (abs_cvol_le_one μ sm.cont cs hp h1 hconvAbsLeOne w)).2⟩
  · obtain ⟨q, hq, h⟩ := exists_ne_zero_of_rightConvolution_ne_zero μ hw
    obtain ⟨q', hq', h'⟩ := exists_ne_zero_of_rightConvolution_ne_zero μ h
    have e : u₀ ((w.1 * q) * q', w.2) ≠ 0 := h'
    have hb : ∃ r ∈ B, R (T + c + c) ((w.1 * q) * q' * r, w.2) := by
      by_contra hn
      exact e (if_neg hn)
    obtain ⟨r, hr, hb⟩ := hb
    have a1 := step (T + c) ((w.1 * q) * q' * r, w.2) r⁻¹ (Or.inl (Or.inl (by simpa using interior_subset hr))) hb
    have a2 := step T (w.1 * (q * q'), w.2) (q * q')⁻¹ (Or.inr (by simpa using Set.mul_mem_mul hq hq')) (by simpa [mul_assoc] using a1)
    have e : w.1 * (q * q') * (q * q')⁻¹ = w.1 := by group
    simp only [e] at a2
    exact a2
  · have hw' : R (T + c + c + c) w := by
      have e : T + c + c + c = T + (c + c + c) := by ring
      rwa [e]
    refine rightConvolutionFirstVariable_eq_one μ h1 fun q hq => rightConvolutionFirstVariable_eq_one μ h1 fun q' hq' => ?_
    have a := step (T + c + c) w (q * q') (Or.inl (Or.inr (Set.mul_mem_mul hq hq'))) hw'
    exact if_pos ⟨1, oneB, by simpa [mul_assoc] using a⟩
end CutoffConvolution
end AutomorphicCohomology
end
end
section
open scoped Matrix Topology Classical
open MeasureTheory Filter Set
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (Cusps)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace RegionCutoff
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] {S : Sym G A ι κ}
  {Γ : Subgroup (G × Gf)} {Kf : Subgroup Gf} {m : ℕ}

theorem invariantRegionFamily_and {K : Subgroup G} {R R' : ℝ → G × Gf → Prop} (h : InvariantRegionFamily Γ K Kf R) (h' : InvariantRegionFamily Γ K Kf R') :
    InvariantRegionFamily Γ K Kf fun T x => R T x ∧ R' T x := by
  refine ⟨fun T T' x hT a => ⟨h.anti T T' x hT a.1, h'.anti T T' x hT a.2⟩, fun T γ hγ x => and_congr (h.inv T γ hγ x) (h'.inv T γ hγ x),
    fun T k hk u hu x => and_congr (h.right T k hk u hu x) (h'.right T k hk u hu x), fun Q hQ => ?_⟩
  obtain ⟨c, c0, hc⟩ := h.lip Q hQ
  obtain ⟨c', c0', hc'⟩ := h'.lip Q hQ
  refine ⟨max c c', le_max_of_le_left c0, fun T x q hq a => ⟨hc T x q hq (h.anti _ _ x ?_ a.1), hc' T x q hq (h'.anti _ _ x ?_ a.2)⟩⟩
  · linarith [le_max_left c c']
  · linarith [le_max_right c c']

theorem invariantRegionFamily_or {K : Subgroup G} {R R' : ℝ → G × Gf → Prop} (h : InvariantRegionFamily Γ K Kf R) (h' : InvariantRegionFamily Γ K Kf R') :
    InvariantRegionFamily Γ K Kf fun T x => R T x ∨ R' T x := by
  refine ⟨fun T T' x hT a => a.imp (h.anti T T' x hT) (h'.anti T T' x hT), fun T γ hγ x => or_congr (h.inv T γ hγ x) (h'.inv T γ hγ x),
    fun T k hk u hu x => or_congr (h.right T k hk u hu x) (h'.right T k hk u hu x), fun Q hQ => ?_⟩
  obtain ⟨c, c0, hc⟩ := h.lip Q hQ
  obtain ⟨c', c0', hc'⟩ := h'.lip Q hQ
  refine ⟨max c c', le_max_of_le_left c0, fun T x q hq a => a.imp (fun b => hc T x q hq (h.anti _ _ x ?_ b))
    (fun b => hc' T x q hq (h'.anti _ _ x ?_ b))⟩
  · linarith [le_max_left c c']
  · linarith [le_max_right c c']

theorem invariantRegionFamily_isHighInCusp (C : Cusps S Γ Kf m) (j : Fin m) : InvariantRegionFamily Γ S.K Kf (IsHighInCusp C j) := by
  refine ⟨fun T T' x hT ⟨γ, hγ, h⟩ => ⟨γ, hγ, by linarith⟩, fun T γ hγ x => ⟨?_, ?_⟩, fun T k hk u hu x => ?_, fun Q hQ => ?_⟩
  · rintro ⟨δ, hδ, h⟩
    exact ⟨δ * γ, Γ.mul_mem hδ hγ, by rwa [mul_assoc]⟩
  · rintro ⟨δ, hδ, h⟩
    refine ⟨δ * γ⁻¹, Γ.mul_mem hδ (Γ.inv_mem hγ), ?_⟩
    have e : δ * γ⁻¹ * (γ * x) = δ * x := by group
    rwa [e]
  · have e : ∀ γ : G × Gf, C.b j (γ * (x.1 * k, x.2 * u)) = C.b j (γ * x) := fun γ => by
      have e2 : γ * (x.1 * k, x.2 * u) = ((γ * x).1 * k, (γ * x).2 * u) := by
        ext <;> simp [mul_assoc]
      rw [e2]
      exact C.right j k hk u hu (γ * x)
    simp only [IsHighInCusp, e]
  · obtain ⟨c, hc⟩ := C.lip Q hQ
    refine ⟨max c 0, le_max_right _ _, fun T x q hq ⟨γ, hγ, h⟩ => ⟨γ, hγ, ?_⟩⟩
    have := (abs_le.1 (hc j (γ * x) q hq)).1
    rw [mul_assoc] at this
    linarith [le_max_left c 0]

theorem invariantRegionFamily_par (C : Cusps S Γ Kf m) (F : Flags C) (σ : Finset (Fin m)) (hσ : σ.Nonempty) :
    InvariantRegionFamily (parabolicRationalPoints Γ (F.par σ)) S.K Kf fun T x => ∀ j ∈ σ, T < C.b j x := by
  refine ⟨fun T T' x hT h j hj => by linarith [h j hj], fun T γ hγ x => ?_, fun T k hk u hu x => ?_, fun Q hQ => ?_⟩
  · have e : ∀ j ∈ σ, C.b j (γ * x) = C.b j x := fun j hj =>
      C.inv j γ (Subgroup.mem_inf.1 hγ).1 (((F.mem σ hσ _).1 (Subgroup.mem_comap.1 (Subgroup.mem_inf.1 hγ).2)) j hj) x
    exact forall₂_congr fun j hj => by rw [e j hj]
  · exact forall₂_congr fun j hj => by rw [C.right j k hk u hu x]
  · obtain ⟨c, hc⟩ := C.lip Q hQ
    refine ⟨max c 0, le_max_right _ _, fun T x q hq h j hj => ?_⟩
    have := (abs_le.1 (hc j x q hq)).1
    linarith [le_max_left c 0, h j hj]

theorem one_val (C : Cusps S Γ Kf m) (j : Fin m) : ∃ v : ℝ, 0 ≤ v ∧ ∀ δ ∈ Γ, C.b j δ ≤ v := by
  by_cases h : ∃ δ ∈ Γ, 0 < C.b j δ
  · obtain ⟨δ₀, h₀, p₀⟩ := h
    refine ⟨C.b j δ₀, p₀.le, fun δ hδ => ?_⟩
    by_contra hn
    push Not at hn
    have hg : δ * δ₀⁻¹ ∈ Γ := Γ.mul_mem hδ (Γ.inv_mem h₀)
    have e : δ * δ₀⁻¹ * δ₀ = δ := by group
    have hu := C.uniq j _ hg δ₀ p₀ (by rw [e]; linarith)
    have := C.inv j _ hg hu δ₀
    rw [e] at this
    linarith
  · push Not at h
    exact ⟨0, le_rfl, h⟩

theorem cpt_iff {δ' : Type} [Fintype δ'] [DecidableEq δ'] (C : Cusps S Γ Kf m) (c : Frm G Gf ι δ') : HasCompactSupportModLattice Γ c ↔ ∃ T, VanishesHighInCusps C T c := by
  constructor
  · rintro ⟨Q, cQ, hQ⟩
    choose v v0 hv using one_val C
    obtain ⟨Cl, hCl⟩ := C.lip Q cQ
    refine ⟨∑ j, v j + Cl, fun j x ⟨γ', hγ', hb⟩ => ?_⟩
    by_contra hx
    obtain ⟨γ, hγ, q, hq, rfl⟩ := hQ x hx
    have hd := Γ.mul_mem hγ' hγ
    have a := (abs_le.1 (hCl j (γ' * γ) q hq)).2
    have b := hv j _ hd
    have d : v j ≤ ∑ j, v j := Finset.single_le_sum (fun i _ => v0 i) (Finset.mem_univ j)
    rw [← mul_assoc] at hb
    linarith
  · rintro ⟨T, hT⟩
    obtain ⟨Q, cQ, hQ⟩ := C.cpt T
    refine ⟨Q, cQ, fun x hx => hQ x fun j γ hγ => ?_⟩
    by_contra hn
    exact hx (hT j x ⟨γ, hγ, not_le.1 hn⟩)
end RegionCutoff
open RegionCutoff in
theorem cut_holds : Cut := by
  intro G A ι κ Gf δ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S w _ Γ Kf
  exact ⟨fun R _ hR => CutoffConvolution.cut_fn hR, fun R R' h h' => ⟨invariantRegionFamily_and h h', invariantRegionFamily_or h h'⟩, fun m C =>
    ⟨invariantRegionFamily_isHighInCusp C, fun F σ hσ => invariantRegionFamily_par C F σ hσ, fun c _ => cpt_iff C c⟩⟩
end AutomorphicCohomology
end
end
section
open scoped Matrix Topology Classical ComplexConjugate Kronecker
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (complexify₂ contr ParabolicData Cusps latticeImage Repr OpenLev IsIsotypicVector)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace BoundedFormDecay
open DecayReductionStatements
section aux
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] {S : Sym G A ι κ}
  {w : S.CoefficientSystem δ} {Γ : Subgroup (G × Gf)} {L : ArithmeticGroupCohomology.Level ℂ Gf}

theorem isContinuousEquivariantForm_of_form {c : Frm G Gf ι δ} (h : Form w Γ L c) : IsContinuousEquivariantForm w Γ L c := ⟨h.1, fun y => (h.2 y).cont⟩

theorem isContinuousEquivariantForm_zero : IsContinuousEquivariantForm w Γ L (0 : Frm G Gf ι δ) :=
  ⟨⟨fun k hk x => by simp, fun γ hγ x => by simp, fun u x => by simp⟩, fun y => continuous_const⟩

theorem isContinuousEquivariantForm_add {c c' : Frm G Gf ι δ} (h : IsContinuousEquivariantForm w Γ L c) (h' : IsContinuousEquivariantForm w Γ L c') : IsContinuousEquivariantForm w Γ L (c + c') :=
  ⟨⟨fun k hk x => by simp [Matrix.mulVec_add, h.1.eqK k hk x, h'.1.eqK k hk x],
    fun γ hγ x => by simp [h.1.inv γ hγ x, h'.1.inv γ hγ x],
    fun u x => by simp [h.1.lev u x, h'.1.lev u x, smul_add]⟩, fun y => (h.2 y).add (h'.2 y)⟩

theorem formSmoothing_zero (μ : Measure G) (Φ : G → Matrix (Finset ι) (Finset ι) ℝ) : formSmoothing w μ Φ (0 : Frm G Gf ι δ) = 0 := by
  funext x; simp [formSmoothing]

theorem dExt_zero : dExt w (0 : Frm G Gf ι δ) = 0 := by
  funext x; simp [dExt, rightDerivative]

theorem isBoundedForm_add {c c' : Frm G Gf ι δ} (h : IsBoundedForm c) (h' : IsBoundedForm c') : IsBoundedForm (c + c') := by
  obtain ⟨B, hB⟩ := h; obtain ⟨B', hB'⟩ := h'
  exact ⟨B + B', fun x => (norm_add_le _ _).trans (add_le_add (hB x) (hB' x))⟩

end aux
theorem decayingFormReduction_of_cuspStep (hs : DecayReductionCuspStep) : DecayingFormReduction := by
  intro hC hF hS hCu G A ι κ Gf δ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S w hGf μ _ Φ hΦ Γ L Kf m C hK hL T
  have hst := hs hC hF hS hCu G A ι κ Gf δ S w hGf μ Φ hΦ Γ L Kf m C hK hL
  choose F hF using hst
  refine ⟨F^[m] T, fun β k hβ hk hd hc => ?_⟩
  obtain ⟨hS1, -⟩ := hS G A ι κ Gf δ S w hGf μ
  obtain ⟨hSc, Q, Cq, hQ, hbd⟩ := hS1 Φ hΦ Γ L
  obtain ⟨hCl, hCd, -⟩ := hC G A ι κ Gf δ S w hGf Γ L
  have hit : ∀ n, Form w Γ L ((formSmoothing w μ Φ)^[n] β) := by
    intro n; induction n with
    | zero => exact hβ
    | succ n ih => rw [Function.iterate_succ_apply']; exact (hSc _ (isContinuousEquivariantForm_of_form ih)).1
  have key : ∀ n ≤ m, ∃ η, IsContinuousEquivariantForm w Γ L η ∧ IsBoundedForm η ∧
      Form w Γ L ((formSmoothing w μ Φ)^[n] β - dExt w (formSmoothing w μ Φ η)) ∧
      HasFormDegree k ((formSmoothing w μ Φ)^[n] β - dExt w (formSmoothing w μ Φ η)) ∧
      Dec C ((formSmoothing w μ Φ)^[n] β - dExt w (formSmoothing w μ Φ η)) ∧
      VanishesHighInCusps C (F^[n] T) (dExt w ((formSmoothing w μ Φ)^[n] β - dExt w (formSmoothing w μ Φ η))) ∧
      ∀ j : Fin m, j.val < n → ∀ x, IsHighInCusp C j (F^[n] T) x → ((formSmoothing w μ Φ)^[n] β - dExt w (formSmoothing w μ Φ η)) x = 0 := by
    intro n; induction n with
    | zero =>
      intro _
      refine ⟨0, isContinuousEquivariantForm_zero, ⟨0, fun x => by simp⟩, ?_⟩
      simp only [formSmoothing_zero, dExt_zero, sub_zero, Function.iterate_zero, id]
      exact ⟨hβ, hk, hd, hc, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    | succ n ih =>
      intro hn
      obtain ⟨η, hη, hηb, hF1, hD1, hDec1, hc1, hv1⟩ := ih (by omega)
      obtain ⟨η', hη', hηb', hF2, hD2, hDec2, hc2, hv2⟩ := hF (F^[n] T)
        (Finset.univ.filter fun j : Fin m => j.val < n) ⟨n, by omega⟩ _ k hF1 hD1 hDec1 hc1 (by simp)
        (fun j hj x hx => hv1 j (Finset.mem_filter.1 hj).2 x hx)
      have hsη : Form w Γ L (formSmoothing w μ Φ η) := (hSc η hη).1
      have hsη0 := isContinuousEquivariantForm_of_form hsη
      have eq : (formSmoothing w μ Φ)^[n+1] β - dExt w (formSmoothing w μ Φ (formSmoothing w μ Φ η + η')) =
          formSmoothing w μ Φ ((formSmoothing w μ Φ)^[n] β - dExt w (formSmoothing w μ Φ η)) - dExt w (formSmoothing w μ Φ η') := by
        have e1 : formSmoothing w μ Φ ((formSmoothing w μ Φ)^[n] β - dExt w (formSmoothing w μ Φ η)) =
            formSmoothing w μ Φ ((formSmoothing w μ Φ)^[n] β) - formSmoothing w μ Φ (dExt w (formSmoothing w μ Φ η)) := by
          have := (hSc _ (isContinuousEquivariantForm_of_form (hCd _ hsη).1)).2.2.2.2 _ (-1) (isContinuousEquivariantForm_of_form (hit n))
          rw [show (formSmoothing w μ Φ)^[n] β - dExt w (formSmoothing w μ Φ η) = (-1 : ℂ) • dExt w (formSmoothing w μ Φ η) + (formSmoothing w μ Φ)^[n] β by
            rw [neg_one_smul]; abel, this, neg_one_smul]; abel
        have e2 : formSmoothing w μ Φ (dExt w (formSmoothing w μ Φ η)) = dExt w (formSmoothing w μ Φ (formSmoothing w μ Φ η)) :=
          ((hSc _ hsη0).2.2.2.1 hsη).symm
        have e3 : formSmoothing w μ Φ (formSmoothing w μ Φ η + η') = formSmoothing w μ Φ (formSmoothing w μ Φ η) + formSmoothing w μ Φ η' := by
          have := (hSc _ hsη0).2.2.2.2 η' 1 hη'; rwa [one_smul, one_smul] at this
        have e4 : dExt w (formSmoothing w μ Φ (formSmoothing w μ Φ η) + formSmoothing w μ Φ η') =
            dExt w (formSmoothing w μ Φ (formSmoothing w μ Φ η)) + dExt w (formSmoothing w μ Φ η') := by
          have := (hCl _ _ 1 (hSc _ hsη0).1 (hSc _ hη').1).2.1; rwa [one_smul, one_smul] at this
        rw [Function.iterate_succ_apply', e1, e2, e3, e4]; abel
      obtain ⟨B, hB⟩ := hηb
      refine ⟨formSmoothing w μ Φ η + η', isContinuousEquivariantForm_add hsη0 hη',
        isBoundedForm_add ⟨Cq * B, fun x => (hbd η hη.2 x B (fun q _ => hB _)).1⟩ hηb', ?_⟩
      rw [eq, Function.iterate_succ_apply']
      refine ⟨hF2, hD2, hDec2, hc2, fun j hj x hx => hv2 j ?_ x hx⟩
      rw [Finset.mem_insert, Finset.mem_filter]
      by_cases hjn : j.val < n
      · exact Or.inr ⟨Finset.mem_univ _, hjn⟩
      · exact Or.inl (Fin.ext (by show j.val = n; omega))
  obtain ⟨η, hη, hηb, hF1, hD1, hDec1, hc1, hv1⟩ := key m le_rfl
  exact ⟨_, η, hF1, hD1, fun j x hx => hv1 j j.2 x hx, hη, hηb, rfl⟩

end BoundedFormDecay
end AutomorphicCohomology
end
end
section
open scoped Matrix Topology Classical ComplexConjugate Kronecker
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (complexify₂ contr ParabolicData Cusps latticeImage Repr OpenLev IsIsotypicVector)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace DecayingPrimitiveLimit
open LocallySymmetricDeRham.CuspCutoffLimit (halfLineIntegralLimit norm_integral_sub_halfLineIntegralLimit_le geo_tendsto lipschitz_exists_compact_nhds_height_bound lipschitz_exists_height_bound_mul_compact nhd_of near)


variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] {S : Sym G A ι κ}
  {Γ : Subgroup (G × Gf)} {Kf : Subgroup Gf} {m : ℕ} [Fintype δ] [DecidableEq δ] {w : S.CoefficientSystem δ}


def ih (w : S.CoefficientSystem δ) (p : ParabolicData S) (D : ℝ → Matrix ι ι ℝ) (β : Frm G Gf ι δ) : Frm G Gf ι δ := fun x =>
  -halfLineIntegralLimit fun t => pull w p D t (contractFlowGenerator p β) x

theorem form_lim {Γ' : Subgroup (G × Gf)} (L : ArithmeticGroupCohomology.Level ℂ Gf) (h : ℕ → Frm G Gf ι δ) (v : Frm G Gf ι δ)
    (hf : ∀ n, IsContinuousEquivariantForm w Γ' L (h n))
    (hu : ∀ y x₀, ∃ N ∈ 𝓝 x₀, ∃ a : ℕ → ℝ, Tendsto a atTop (𝓝 0) ∧ ∀ n, ∀ x ∈ N, ‖h n (x, y) + v (x, y)‖ ≤ a n) :
    IsContinuousEquivariantForm w Γ' L v := by
  have ht : ∀ x, Tendsto (fun n => h n x) atTop (𝓝 (-v x)) := fun x => by
    obtain ⟨N, hN, a, ha, hb⟩ := hu x.2 x.1
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) ha
    have := hb n x.1 (mem_of_mem_nhds hN)
    simpa [sub_neg_eq_add] using this
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro k hk x
    have h1 : Tendsto (fun n => (complexify₂ (Lam (S.adp k)) ⊗ₖ w.W k) *ᵥ h n (x.1 * k, x.2)) atTop
        (𝓝 ((complexify₂ (Lam (S.adp k)) ⊗ₖ w.W k) *ᵥ (-v (x.1 * k, x.2)))) :=
      ((continuous_const.matrix_mulVec continuous_id).tendsto _).comp (ht _)
    have h2 : (fun n => (complexify₂ (Lam (S.adp k)) ⊗ₖ w.W k) *ᵥ h n (x.1 * k, x.2)) = fun n => h n x :=
      funext fun n => (hf n).1.eqK k hk x
    rw [h2] at h1
    have := tendsto_nhds_unique h1 (ht x)
    rw [Matrix.mulVec_neg] at this
    exact neg_injective this
  · intro γ hγ x
    have h1 := ht (γ * x)
    have h2 : (fun n => h n (γ * x)) = fun n => h n x := funext fun n => (hf n).1.inv γ hγ x
    rw [h2] at h1
    exact neg_injective (tendsto_nhds_unique h1 (ht x))
  · intro u x
    have h1 := ht (x.1, x.2 * u)
    have h2 : (fun n => h n (x.1, x.2 * u)) = fun n => (L.χ u : ℂ) • h n x := funext fun n => (hf n).1.lev u x
    rw [h2] at h1
    have := tendsto_nhds_unique h1 ((ht x).const_smul (L.χ u : ℂ))
    rw [smul_neg] at this
    exact neg_injective this
  · intro y
    have hl : TendstoLocallyUniformly (fun n x => h n (x, y)) (fun x => -v (x, y)) atTop := by
      refine Metric.tendstoLocallyUniformly_iff.2 fun e he x₀ => ?_
      obtain ⟨N, hN, a, ha, hb⟩ := hu y x₀
      refine ⟨N, hN, ?_⟩
      filter_upwards [(tendsto_order.1 ha).2 e he] with n hn x hx
      rw [dist_comm, dist_eq_norm, sub_neg_eq_add]
      exact lt_of_le_of_lt (hb n x hx) hn
    have h2 := hl.continuous (Eventually.of_forall fun n => (hf n).2 y).frequently
    have h3 : Continuous fun x => -(-v (x, y)) := h2.neg
    simpa only [neg_neg] using h3

structure FlowFormConditions (w : S.CoefficientSystem δ) (C : Cusps S Γ Kf m) (j₀ : Fin m) (L : ArithmeticGroupCohomology.Level ℂ Gf) (D : ℝ → Matrix ι ι ℝ) (β : Frm G Gf ι δ)
    (C₀ C₁ B ε : ℝ) : Prop where
  hC : 0 ≤ C₀
  hC1 : 0 ≤ C₁
  hB : 0 ≤ B
  hε : 0 < ε
  hεC : 2 * C₁ < ε
  bd : ∀ t, 0 ≤ t → ∀ (c : Frm G Gf ι δ) x, ‖pull w (C.par j₀) D t c x‖ ≤ C₀ * Real.exp (C₁ * t) * ‖c ((C.par j₀).flow t x)‖ ∧
    ‖pull w (C.par j₀) D t (contractFlowGenerator (C.par j₀) c) x‖ ≤ C₀ * Real.exp (C₁ * t) * ‖c ((C.par j₀).flow t x)‖
  cf : ∀ y, Continuous fun z : ℝ × G => pull w (C.par j₀) D z.1 (contractFlowGenerator (C.par j₀) β) (z.2, y)
  hf : ∀ t : ℝ, IsContinuousEquivariantForm w (parabolicRationalPoints Γ (C.par j₀)) L (htpy w (C.par j₀) D t β)
  dec : ∀ x, ‖β x‖ ≤ B ∧ ∀ j, ‖β x‖ ≤ B * Real.exp (-ε * C.b j x)
  invβ : ∀ γ ∈ Γ, ∀ x, β (γ * x) = β x

variable {C : Cusps S Γ Kf m} {j₀ : Fin m} {L : ArithmeticGroupCohomology.Level ℂ Gf} {D : ℝ → Matrix ι ι ℝ} {β : Frm G Gf ι δ} {C₀ C₁ B ε : ℝ}

theorem grow_le {C₀ C₁ W ε' t a : ℝ} (hC : 0 ≤ C₀) (ha : a ≤ W * Real.exp (-ε' * t)) :
    C₀ * Real.exp (C₁ * t) * a ≤ C₀ * W * Real.exp (-(ε' - C₁) * t) := by
  calc C₀ * Real.exp (C₁ * t) * a ≤ C₀ * Real.exp (C₁ * t) * (W * Real.exp (-ε' * t)) :=
        mul_le_mul_of_nonneg_left ha (mul_nonneg hC (Real.exp_pos _).le)
    _ = C₀ * W * Real.exp (-(ε' - C₁) * t) := by
        rw [show -(ε' - C₁) * t = C₁ * t + -ε' * t by ring, Real.exp_add]; ring

theorem ih_bd (h : FlowFormConditions w C j₀ L D β C₀ C₁ B ε) (x : G × Gf) (W ε' : ℝ) (hε' : C₁ < ε') (hW : 0 ≤ W)
    (hw : ∀ t, 0 ≤ t → ‖β ((C.par j₀).flow t x)‖ ≤ W * Real.exp (-ε' * t)) (n : ℕ) :
    ‖htpy w (C.par j₀) D n β x + ih w (C.par j₀) D β x‖ ≤
      C₀ * W * Real.exp (-(ε' - C₁)) ^ n / (1 - Real.exp (-(ε' - C₁))) := by
  have hc : Continuous fun t => pull w (C.par j₀) D t (contractFlowGenerator (C.par j₀) β) x := by
    have h1 := h.cf x.2
    have h2 : Continuous fun t : ℝ => ((t, x.1) : ℝ × G) := continuous_id.prodMk continuous_const
    have h3 := h1.comp h2
    simp only [Function.comp_def, Prod.mk.eta] at h3
    exact h3
  have := norm_integral_sub_halfLineIntegralLimit_le _ hc (C₀ * W) (ε' - C₁) (by linarith) (mul_nonneg h.hC hW) (fun t ht =>
    ((h.bd t ht β x).2).trans (grow_le h.hC (hw t ht))) n
  rwa [sub_eq_add_neg] at this

theorem exp_step (hB : 0 ≤ B) {ε a s t : ℝ} (hε : 0 < ε) (h : a + t ≤ s) :
    B * Real.exp (-ε * s) ≤ B * Real.exp (-ε * a) * Real.exp (-ε * t) := by
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hB
  nlinarith

theorem near_flow (h : FlowFormConditions w C j₀ L D β C₀ C₁ B ε) (x : G × Gf) (a : ℝ) (ha : a ≤ C.b j₀ x) (t : ℝ) (ht : 0 ≤ t) :
    ‖β ((C.par j₀).flow t x)‖ ≤ B * Real.exp (-ε * a) * Real.exp (-ε * t) :=
  ((h.dec _).2 j₀).trans (exp_step h.hB h.hε (by linarith [C.up j₀ x t ht]))

theorem ih_form (h : FlowFormConditions w C j₀ L D β C₀ C₁ B ε) : IsContinuousEquivariantForm w (parabolicRationalPoints Γ (C.par j₀)) L (ih w (C.par j₀) D β) := by
  obtain ⟨Q, Cl, hQ, h0, hl⟩ := lipschitz_exists_compact_nhds_height_bound C
  refine form_lim L (fun n => htpy w (C.par j₀) D n β) _ (fun n => h.hf n) fun y x₀ => ?_
  refine ⟨_, nhd_of Q hQ x₀, _, geo_tendsto (C₀ * (B * Real.exp (-ε * (C.b j₀ (x₀, y) - Cl)))) (ε - C₁) (by linarith [h.hεC, h.hC1]), fun n x hx =>
    ih_bd h (x, y) _ ε (by linarith [h.hεC, h.hC1]) (mul_nonneg h.hB (Real.exp_pos _).le) (fun t ht => ?_) n⟩
  have := near C Q Cl hl x₀ x y hx 1 j₀
  simp only [one_mul] at this
  exact near_flow h _ _ (by linarith [(abs_le.1 this).1]) t ht

theorem ih_tendsto (h : FlowFormConditions w C j₀ L D β C₀ C₁ B ε) (y : G × Gf) :
    Tendsto (fun n : ℕ => htpy w (C.par j₀) D n β y) atTop (𝓝 (-ih w (C.par j₀) D β y)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
    (geo_tendsto (C₀ * (B * Real.exp (-ε * C.b j₀ y))) (ε - C₁) (by linarith [h.hεC, h.hC1]))
  rw [sub_neg_eq_add]
  exact ih_bd h y _ ε (by linarith [h.hεC, h.hC1]) (mul_nonneg h.hB (Real.exp_pos _).le) (fun t ht => near_flow h y _ le_rfl t ht) n

theorem ih_coord (h : FlowFormConditions w C j₀ L D β C₀ C₁ B ε) (y : G × Gf) (P : Finset ι × δ)
    (h0 : ∀ n : ℕ, htpy w (C.par j₀) D n β y P = 0) : ih w (C.par j₀) D β y P = 0 := by
  have h1 := (tendsto_pi_nhds.1 (ih_tendsto h y)) P
  simp only [h0] at h1
  have := tendsto_nhds_unique h1 tendsto_const_nhds
  simpa using this

theorem geo_mean {a B ε s₁ s₂ : ℝ} (ha : 0 ≤ a) (hB : 0 ≤ B) (h₁ : a ≤ B * Real.exp (-ε * s₁))
    (h₂ : a ≤ B * Real.exp (-ε * s₂)) : a ≤ B * Real.exp (-(ε / 2) * (s₁ + s₂)) := by
  by_contra hlt
  push_neg at hlt
  have hp : 0 ≤ B * Real.exp (-(ε / 2) * (s₁ + s₂)) := mul_nonneg hB (Real.exp_pos _).le
  have e : (B * Real.exp (-ε * s₁)) * (B * Real.exp (-ε * s₂)) =
      (B * Real.exp (-(ε / 2) * (s₁ + s₂))) * (B * Real.exp (-(ε / 2) * (s₁ + s₂))) := by
    have : Real.exp (-ε * s₁) * Real.exp (-ε * s₂) = Real.exp (-(ε / 2) * (s₁ + s₂)) * Real.exp (-(ε / 2) * (s₁ + s₂)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc _ = B * B * (Real.exp (-ε * s₁) * Real.exp (-ε * s₂)) := by ring
      _ = _ := by rw [this]; ring
  have h3 := mul_le_mul h₁ h₂ ha (le_trans ha h₁)
  have h4 := mul_self_lt_mul_self hp hlt
  linarith

theorem flow_a (h : FlowFormConditions w C j₀ L D β C₀ C₁ B ε) (y : G × Gf) (hy : 0 < C.b j₀ y) (t : ℝ) (ht : 0 ≤ t) :
    ‖β ((C.par j₀).flow t y)‖ ≤ B * Real.exp (-(ε / 2) * t) := by
  have h1 := near_flow h y 0 hy.le t ht
  refine h1.trans ?_
  simp only [mul_zero, Real.exp_zero, mul_one]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) h.hB
  nlinarith [h.hε]

theorem flow_b (h : FlowFormConditions w C j₀ L D β C₀ C₁ B ε) (y : G × Gf) (hy : 0 < C.b j₀ y) {γ : G × Gf} (hγ : γ ∈ Γ) (j : Fin m)
    (t : ℝ) (ht : 0 ≤ t) :
    ‖β ((C.par j₀).flow t y)‖ ≤ B * Real.exp (-(ε / 2) * C.b j (γ * y)) * Real.exp (-(ε / 2) * t) := by
  have hε := h.hε
  by_cases hp : 0 < C.b j (γ * y)
  · by_cases hj : j = j₀
    · subst hj
      have e := LocallySymmetricDeRham.CuspHeightOrbitBound.pos_eq C j y Γ.one_mem hγ (by simpa using hy) hp
      rw [e, one_mul]
      have h1 := near_flow h y _ le_rfl t ht
      refine h1.trans ?_
      rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) h.hB
      nlinarith
    · have hc := C.cmp j₀ j (Ne.symm hj) γ hγ y t ht hy hp
      have h1 : ‖β ((C.par j₀).flow t y)‖ ≤ B * Real.exp (-ε * C.b j (γ * y)) := by
        rw [← h.invβ γ hγ]
        refine ((h.dec _).2 j).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) h.hB)
        nlinarith
      have h2 : ‖β ((C.par j₀).flow t y)‖ ≤ B * Real.exp (-ε * t) := by
        have := near_flow h y 0 hy.le t ht
        simpa using this
      refine (geo_mean (norm_nonneg _) h.hB h1 h2).trans (le_of_eq ?_)
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
  · push_neg at hp
    refine (flow_a h y hy t ht).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) h.hB
    nlinarith

theorem ih_small (h : FlowFormConditions w C j₀ L D β C₀ C₁ B ε) (y : G × Gf) (hy : 0 < C.b j₀ y) (n : ℕ) :
    ‖htpy w (C.par j₀) D n β y + ih w (C.par j₀) D β y‖ ≤
      C₀ * B * Real.exp (-(ε / 2 - C₁)) ^ n / (1 - Real.exp (-(ε / 2 - C₁))) :=
  ih_bd h y B (ε / 2) (by linarith [h.hεC, h.hC1]) h.hB (flow_a h y hy) n

theorem norm_ih_le_of_exp_decay (h : FlowFormConditions w C j₀ L D β C₀ C₁ B ε) (y : G × Gf) (W ε' : ℝ) (hε' : C₁ < ε') (hW : 0 ≤ W)
    (hw : ∀ t, 0 ≤ t → ‖β ((C.par j₀).flow t y)‖ ≤ W * Real.exp (-ε' * t)) :
    ‖ih w (C.par j₀) D β y‖ ≤ C₀ * W / (1 - Real.exp (-(ε' - C₁))) := by
  have := ih_bd h y W ε' hε' hW hw 0
  simpa [htpy] using this

theorem ih_zero (h : FlowFormConditions w C j₀ L D β C₀ C₁ B ε) (y : G × Gf)
    (hz : ∀ t, 0 ≤ t → β ((C.par j₀).flow t y) = 0) : ih w (C.par j₀) D β y = 0 := by
  have := norm_ih_le_of_exp_decay h y 0 (C₁ + 1) (by linarith) le_rfl (fun t ht => by simp [hz t ht])
  simpa using this

end DecayingPrimitiveLimit
end AutomorphicCohomology
end
end
section
open scoped Matrix Topology Classical ComplexConjugate Kronecker
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (complexify₂ contr ParabolicData Cusps latticeImage Repr OpenLev IsIsotypicVector)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace DecayingPrimitiveLimit
open LocallySymmetricDeRham.CuspCutoffLimit (halfLineIntegralLimit norm_integral_sub_halfLineIntegralLimit_le geo_tendsto lipschitz_exists_compact_nhds_height_bound lipschitz_exists_height_bound_mul_compact nhd_of near)


variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] {S : Sym G A ι κ}
  {Γ : Subgroup (G × Gf)} {Kf : Subgroup Gf} {m : ℕ} [Fintype δ] [DecidableEq δ] {w : S.CoefficientSystem δ}

variable {μ : Measure G} {Φ : G → Matrix (Finset ι) (Finset ι) ℝ}

theorem form_res {L : ArithmeticGroupCohomology.Level ℂ Gf} {c : Frm G Gf ι δ} (p : ParabolicData S) (h : Form w Γ L c) : Form w (parabolicRationalPoints Γ p) L c :=
  ⟨⟨h.1.eqK, fun γ hγ => h.1.inv γ (Subgroup.mem_inf.1 hγ).1, h.1.lev⟩, h.2⟩

theorem continuousEquivariantForm_of_form {Γ' : Subgroup (G × Gf)} {L : ArithmeticGroupCohomology.Level ℂ Gf} {c : Frm G Gf ι δ} (h : Form w Γ' L c) : IsContinuousEquivariantForm w Γ' L c :=
  ⟨h.1, fun y => IsLocallySmoothRestriction.cont (h.2 y)⟩

theorem exp_pow (a : ℝ) (n : ℕ) : Real.exp (-a * n) = Real.exp (-a) ^ n := by
  rw [← Real.exp_nat_mul]; congr 1; ring

theorem half_dec {C : Cusps S Γ Kf m} {β : Frm G Gf ι δ} {B ε : ℝ} (hB : 0 ≤ B)
    (h : ∀ x, ‖β x‖ ≤ B ∧ ∀ j, ‖β x‖ ≤ B * Real.exp (-ε * C.b j x)) (x : G × Gf) :
    ‖β x‖ ≤ B ∧ ∀ j, ‖β x‖ ≤ B * Real.exp (-(ε / 2) * C.b j x) := by
  refine ⟨(h x).1, fun j => ?_⟩
  have := geo_mean (norm_nonneg _) hB ((h x).2 j) (s₂ := 0) (by simpa using (h x).1)
  simpa using this

theorem deep_pts {C : Cusps S Γ Kf m} {j₀ : Fin m} {L : ArithmeticGroupCohomology.Level ℂ Gf} {D : ℝ → Matrix ι ι ℝ} {β : Frm G Gf ι δ}
    {C₀ C₁ B ε T₁ : ℝ} (F : FlowFormConditions w C j₀ L D β C₀ C₁ B ε) (hT₁ : ∀ x, T₁ < C.b j₀ x → dExt w β x = 0)
    (hhom : ∀ n : ℕ, dExt w (htpy w (C.par j₀) D n β) + htpy w (C.par j₀) D n (dExt w β) = pull w (C.par j₀) D n β - β)
    (y : G × Gf) (h0 : 0 < C.b j₀ y) (h1 : T₁ < C.b j₀ y) (n : ℕ) :
    ‖((1 : ℂ) • dExt w (htpy w (C.par j₀) D n β) + β) y‖ ≤ C₀ * B * Real.exp (-(ε / 2 - C₁)) ^ n / (1 - Real.exp (-(ε / 2 - C₁))) := by
  have hε := F.hε
  have hr : Real.exp (-(ε / 2 - C₁)) < 1 := by
    have := Real.exp_lt_exp.2 (show -(ε / 2 - C₁) < 0 by linarith [F.hεC, F.hC1]); rwa [Real.exp_zero] at this
  have hr0 := Real.exp_pos (-(ε / 2 - C₁))
  have hz : htpy w (C.par j₀) D n (dExt w β) y = 0 := by
    unfold htpy
    rw [intervalIntegral.integral_congr (g := fun _ => 0), intervalIntegral.integral_zero]
    intro t ht
    have ht0 : 0 ≤ t := by
      rw [Set.uIcc_of_le (Nat.cast_nonneg n)] at ht; exact ht.1
    have h2 := (F.bd t ht0 (dExt w β) y).2
    rw [hT₁ _ (by linarith [C.up j₀ y t ht0]), norm_zero, mul_zero] at h2
    exact norm_le_zero_iff.1 h2
  have e : ((1 : ℂ) • dExt w (htpy w (C.par j₀) D n β) + β) y = pull w (C.par j₀) D n β y := by
    have := congrFun (hhom n) y
    simp only [Pi.add_apply, Pi.sub_apply, hz, add_zero] at this
    simp only [Pi.add_apply, one_smul, this, sub_add_cancel]
  rw [e]
  have h3 := (F.bd n (Nat.cast_nonneg n) β y).1
  have h4 := flow_a F y h0 n (Nat.cast_nonneg n)
  have hX : 0 ≤ C₀ * B * Real.exp (-(ε / 2 - C₁)) ^ n := mul_nonneg (mul_nonneg F.hC F.hB) (pow_nonneg hr0.le n)
  have h5 : ‖pull w (C.par j₀) D n β y‖ ≤ C₀ * B * Real.exp (-(ε / 2 - C₁)) ^ n := by
    rw [← exp_pow (ε / 2 - C₁) n]; exact h3.trans (grow_le F.hC h4)
  refine h5.trans ?_
  rw [le_div_iff₀ (by linarith)]
  nlinarith

theorem deep_eq {C : Cusps S Γ Kf m} {j₀ : Fin m} {L : ArithmeticGroupCohomology.Level ℂ Gf} {D : ℝ → Matrix ι ι ℝ} {β : Frm G Gf ι δ}
    {C₀ C₁ B ε T₁ Cs Cl : ℝ} {Q : Set G} (F : FlowFormConditions w C j₀ L D β C₀ C₁ B ε) (hT₁ : ∀ x, T₁ < C.b j₀ x → dExt w β x = 0)
    (hl : ∀ j (z : G × Gf), ∀ q ∈ Q, |C.b j (z.1 * q, z.2) - C.b j z| ≤ Cl)
    (hβ₀ : IsContinuousEquivariantForm w (parabolicRationalPoints Γ (C.par j₀)) L β)
    (hhom : ∀ n : ℕ, dExt w (htpy w (C.par j₀) D n β) + htpy w (C.par j₀) D n (dExt w β) = pull w (C.par j₀) D n β - β)
    (hh : ∀ n : ℕ, Form w (parabolicRationalPoints Γ (C.par j₀)) L (htpy w (C.par j₀) D n β))
    (hdd : ∀ c, Form w (parabolicRationalPoints Γ (C.par j₀)) L c → Form w (parabolicRationalPoints Γ (C.par j₀)) L (dExt w c))
    (hadd : ∀ c c', Form w (parabolicRationalPoints Γ (C.par j₀)) L c → Form w (parabolicRationalPoints Γ (C.par j₀)) L c' →
      dExt w ((1 : ℂ) • c + c') = (1 : ℂ) • dExt w c + dExt w c')
    (hfm : ∀ c, IsContinuousEquivariantForm w (parabolicRationalPoints Γ (C.par j₀)) L c → Form w (parabolicRationalPoints Γ (C.par j₀)) L (formSmoothing w μ Φ c))
    (hcm : ∀ c, IsContinuousEquivariantForm w (parabolicRationalPoints Γ (C.par j₀)) L c → Form w (parabolicRationalPoints Γ (C.par j₀)) L c → dExt w (formSmoothing w μ Φ c) = formSmoothing w μ Φ (dExt w c))
    (hln : ∀ c c', IsContinuousEquivariantForm w (parabolicRationalPoints Γ (C.par j₀)) L c → IsContinuousEquivariantForm w (parabolicRationalPoints Γ (C.par j₀)) L c' →
      formSmoothing w μ Φ ((1 : ℂ) • c + c') = (1 : ℂ) • formSmoothing w μ Φ c + formSmoothing w μ Φ c')
    (hbS : ∀ c : Frm G Gf ι δ, (∀ y, Continuous fun x => c (x, y)) → ∀ x B', (∀ q ∈ Q, ‖c (x.1 * q, x.2)‖ ≤ B') →
      ‖formSmoothing w μ Φ c x‖ ≤ Cs * B' ∧ ‖dExt w (formSmoothing w μ Φ c) x‖ ≤ Cs * B')
    (z : G × Gf) (hw0 : Cl < C.b j₀ z) (hw1 : T₁ + Cl < C.b j₀ z) :
    dExt w (formSmoothing w μ Φ (ih w (C.par j₀) D β)) z = formSmoothing w μ Φ β z := by
  have hη := ih_form F
  have hq : ∀ q ∈ Q, 0 < C.b j₀ (z.1 * q, z.2) ∧ T₁ < C.b j₀ (z.1 * q, z.2) := fun q hq => by
    have := (abs_le.1 (hl j₀ z q hq)).1
    constructor <;> linarith
  have hn : ∀ n : ℕ, ‖dExt w (formSmoothing w μ Φ (ih w (C.par j₀) D β)) z - formSmoothing w μ Φ β z‖ ≤
      Cs * (C₀ * B * Real.exp (-(ε / 2 - C₁)) ^ n / (1 - Real.exp (-(ε / 2 - C₁)))) +
      Cs * (C₀ * B * Real.exp (-(ε / 2 - C₁)) ^ n / (1 - Real.exp (-(ε / 2 - C₁)))) := by
    intro n
    have fh := hh n
    have fh0 := continuousEquivariantForm_of_form fh
    have dh0 := continuousEquivariantForm_of_form (hdd _ fh)
    have le := hln _ _ hη fh0
    have lu := hln _ _ dh0 hβ₀
    have ld := hadd _ _ (hfm _ hη) (hfm _ fh0)
    have bu := (hbS ((1 : ℂ) • dExt w (htpy w (C.par j₀) D n β) + β)
      (fun y => (continuous_const.smul (dh0.2 y)).add (hβ₀.2 y)) z _
      (fun q hq' => deep_pts F hT₁ hhom (z.1 * q, z.2) (hq q hq').1 (hq q hq').2 n)).1
    have be := (hbS ((1 : ℂ) • ih w (C.par j₀) D β + htpy w (C.par j₀) D n β)
      (fun y => (continuous_const.smul (hη.2 y)).add (fh0.2 y)) z _ (fun q hq' => by
        have := ih_small F (z.1 * q, z.2) (hq q hq').1 n
        simp only [Pi.add_apply, one_smul]
        rwa [add_comm] at this)).2
    have e : dExt w (formSmoothing w μ Φ (ih w (C.par j₀) D β)) z - formSmoothing w μ Φ β z =
        dExt w (formSmoothing w μ Φ ((1 : ℂ) • ih w (C.par j₀) D β + htpy w (C.par j₀) D n β)) z -
          formSmoothing w μ Φ ((1 : ℂ) • dExt w (htpy w (C.par j₀) D n β) + β) z := by
      rw [le, ld, lu, hcm _ fh0 fh]
      simp only [Pi.add_apply, one_smul]
      abel
    rw [e]
    exact (norm_sub_le _ _).trans (add_le_add be bu)
  have hε2 : 0 < ε / 2 - C₁ := by linarith [F.hεC, F.hC1]
  have ht : Tendsto (fun n : ℕ => Cs * (C₀ * B * Real.exp (-(ε / 2 - C₁)) ^ n / (1 - Real.exp (-(ε / 2 - C₁)))) +
      Cs * (C₀ * B * Real.exp (-(ε / 2 - C₁)) ^ n / (1 - Real.exp (-(ε / 2 - C₁))))) atTop (𝓝 0) := by
    simpa using ((geo_tendsto (C₀ * B) (ε / 2 - C₁) hε2).const_mul Cs).add ((geo_tendsto (C₀ * B) (ε / 2 - C₁) hε2).const_mul Cs)
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (ge_of_tendsto' ht hn))

end DecayingPrimitiveLimit
end AutomorphicCohomology
end
end
section
open scoped Matrix Topology Classical ComplexConjugate Kronecker
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (complexify₂ contr ParabolicData Cusps latticeImage Repr OpenLev IsIsotypicVector)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace DecayingPrimitiveLimit
open LocallySymmetricDeRham.CuspCutoffLimit (halfLineIntegralLimit norm_integral_sub_halfLineIntegralLimit_le geo_tendsto lipschitz_exists_compact_nhds_height_bound lipschitz_exists_height_bound_mul_compact nhd_of near)

theorem fin_bd {K B den a N s : ℝ} (hK : 0 ≤ K) (hB : 0 ≤ B) (hden : 0 < den) (hN : N ≤ a) (hs : 0 ≤ s) :
    K * (B * Real.exp (-a * s)) / den ≤ K * B / den * Real.exp (-N * s) := by
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hden.le
  rw [mul_assoc K B]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hB) hK

theorem den_pos {a : ℝ} (ha : 0 < a) : 0 < 1 - Real.exp (-a) := by
  have := Real.exp_lt_exp.2 (show -a < 0 by linarith); rw [Real.exp_zero] at this; linarith

theorem deepCuspPrimitive_holds : DecayReductionStatements.DeepCuspPrimitive := by
  intro hCal hFl hSm G A ι κ Gf δ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S w hL μ _ Φ hΦ Γ L Kf m C hK hO T
  have sm := hSm G A ι κ Gf δ S w hL μ
  obtain ⟨-, Q, Cs, hQ, hbS⟩ := sm.1 Φ hΦ Γ L
  obtain ⟨Cl, hCl0, hCl⟩ := lipschitz_exists_height_bound_mul_compact C Q hQ
  refine ⟨max Cl (T + Cl), fun j β k hβ hk hDec hc => ?_⟩
  obtain ⟨D, -, -, -, -, ⟨C₂, hC₂⟩, hΓ⟩ := hFl G A ι κ Gf δ S w hL (C.par j)
  have hC1 : 0 ≤ max C₂ 0 := le_max_right _ _
  have hbd : ∀ t, 0 ≤ t → ∀ (c : Frm G Gf ι δ) x,
      ‖pull w (C.par j) D t c x‖ ≤ Real.exp (max C₂ 0) * Real.exp (max C₂ 0 * t) * ‖c ((C.par j).flow t x)‖ ∧
      ‖pull w (C.par j) D t (contractFlowGenerator (C.par j) c) x‖ ≤
        Real.exp (max C₂ 0) * Real.exp (max C₂ 0 * t) * ‖c ((C.par j).flow t x)‖ := by
    intro t ht c x
    have e : Real.exp (C₂ * (1 + t)) ≤ Real.exp (max C₂ 0) * Real.exp (max C₂ 0 * t) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by nlinarith [le_max_left C₂ 0, mul_nonneg (sub_nonneg.2 (le_max_left C₂ 0)) ht])
    exact ⟨(hC₂ t ht c x).1.trans (mul_le_mul_of_nonneg_right e (norm_nonneg _)),
      (hC₂ t ht c x).2.trans (mul_le_mul_of_nonneg_right e (norm_nonneg _))⟩
  have hsub : ∀ γ ∈ parabolicRationalPoints Γ (C.par j), γ.1 ∈ (C.par j).P := fun γ hγ => (Subgroup.mem_inf.1 hγ).2
  obtain ⟨h0F, hfF⟩ := hΓ (parabolicRationalPoints Γ (C.par j)) L hsub
  have hβ' := form_res (C.par j) hβ
  have hβ0 := continuousEquivariantForm_of_form hβ'
  obtain ⟨-, hpf, hio, hdg⟩ := h0F β hβ0
  have mk : ∀ ε B, 2 * max C₂ 0 < ε → 0 ≤ B → (∀ x, ‖β x‖ ≤ B ∧ ∀ j', ‖β x‖ ≤ B * Real.exp (-ε * C.b j' x)) →
      FlowFormConditions w C j L D β (Real.exp (max C₂ 0)) (max C₂ 0) B ε := fun ε B hε hB hd =>
    ⟨(Real.exp_pos _).le, hC1, hB, by linarith, hε, hbd, (h0F _ hio).1, fun t => (hpf t).2, hd,
      fun γ hγ x => hβ.1.inv γ hγ x⟩
  obtain ⟨B₀, hB₀⟩ := hDec (2 * max C₂ 0 + 2) (by linarith)
  have F₀ := mk _ B₀ (by linarith) ((norm_nonneg _).trans (hB₀ 1).1) hB₀
  have hT₁ : ∀ x, T < C.b j x → dExt w β x = 0 := fun x hx => hc j x ⟨1, Γ.one_mem, by simpa using hx⟩
  refine ⟨ih w (C.par j) D β, ih_form F₀, ?_, ?_, fun x hz => ih_zero F₀ x hz, fun h0 => ?_, fun x hx => ?_⟩
  · intro x p hp
    exact ih_coord F₀ x p fun n => (hdg k n hk).2.1 x p hp
  · intro N
    obtain ⟨B, hB⟩ := hDec (2 * max N 0 + 2 * max C₂ 0 + 2) (by linarith [le_max_right N 0])
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 1).1
    have F := mk _ B (by linarith [le_max_right N 0]) hB0 hB
    have hN : N ≤ (2 * max N 0 + 2 * max C₂ 0 + 2) / 2 := by linarith [le_max_left N 0]
    have hd := den_pos (show 0 < (2 * max N 0 + 2 * max C₂ 0 + 2) / 2 - max C₂ 0 by linarith [le_max_right N 0])
    refine ⟨Real.exp (max C₂ 0) * B / (1 - Real.exp (-((2 * max N 0 + 2 * max C₂ 0 + 2) / 2 - max C₂ 0))),
      fun x h0 => ⟨?_, fun j' γ hγ h1 => ?_⟩⟩
    · have := norm_ih_le_of_exp_decay F x _ _ (by linarith [le_max_right N 0]) (mul_nonneg hB0 (Real.exp_pos _).le)
        (flow_b F x h0 Γ.one_mem j)
      rw [one_mul] at this
      exact this.trans (fin_bd (Real.exp_pos _).le hB0 hd hN h0.le)
    · have := norm_ih_le_of_exp_decay F x _ _ (by linarith [le_max_right N 0]) (mul_nonneg hB0 (Real.exp_pos _).le)
        (flow_b F x h0 hγ j')
      exact this.trans (fin_bd (Real.exp_pos _).le hB0 hd hN h1.le)
  · funext x p
    exact ih_coord F₀ x p fun n => by rw [(hdg k n hk).2.2 h0]; rfl
  · obtain ⟨h1, h2⟩ := max_lt_iff.1 hx
    obtain ⟨lin, -⟩ := sm.1 Φ hΦ (parabolicRationalPoints Γ (C.par j)) L
    have cal := hCal G A ι κ Gf δ S w hL (parabolicRationalPoints Γ (C.par j)) L
    exact deep_eq F₀ hT₁ hCl hβ0 (fun n => (hfF β n hβ').2.2.2) (fun n => (hfF β n hβ').2.1)
      (fun c hc => (cal.2.1 c hc).1) (fun c c' h h' => (cal.1 c c' 1 h h').2.1) (fun c hc => (lin c hc).1)
      (fun c hc h' => (lin c hc).2.2.2.1 h') (fun c c' hc hc' => (lin c hc).2.2.2.2 c' 1 hc') hbS x h1 h2

end DecayingPrimitiveLimit
end AutomorphicCohomology
end
end
section
namespace AutomorphicCohomology

theorem decayingFormReduction_holds : DecayingFormReduction := BoundedFormDecay.decayingFormReduction_of_cuspStep (CuspDecayStep.decayReductionCuspStep_of_deepCuspPrimitive DecayingPrimitiveLimit.deepCuspPrimitive_holds)

end AutomorphicCohomology
end

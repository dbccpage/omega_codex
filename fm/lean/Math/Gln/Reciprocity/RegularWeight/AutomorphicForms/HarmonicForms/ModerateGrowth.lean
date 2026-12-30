import Gln.Functoriality.SmallRank.HarmonicAnalysis.Regularity.MeanValueInequality
import Gln.Functoriality.SmallRank.HarmonicAnalysis.Regularity.Smoothing
import Gln.Functoriality.SmallRank.TraceFormula.TwistedSpectralSide.IteratedConstantTerms
import Gln.Reciprocity.RegularWeight.AutomorphicForms.GeneralLinearCohomology.AutomorphicFunctions
import Gln.Reciprocity.RegularWeight.AutomorphicForms.HarmonicForms.DifferenceOperator
section
open scoped InnerProductSpace NumberField Matrix Topology Classical Matrix.Norms.Operator ComplexConjugate ENNReal
open NumberField MeasureTheory Filter LocalHarmonicAnalysis Set
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.ModerateGrowthBound
open UnitaryBaseChange UnitaryTraceFormula TwistedTraceFormula TwistedTraceFormula.S TwistedTraceFormula.S.PolynomialHeightBounds₂ SymplecticTransfer EisensteinContinuation.N
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ}
variable {d : LatticeDatumChoices E n} {P : Type} [Fintype P] {G : d.g.H → P → ℂ}
theorem S1_eq' (b : d.g.H) : S1 G b = ENNReal.ofReal (∑ p, ‖G b p‖) := by
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _]
  exact Finset.sum_congr rfl fun p _ => (ofReal_norm _).symm
theorem meas_S1' (hc : ∀ p, Continuous fun a => G a p) : Measurable (S1 G) :=
  Finset.measurable_sum _ fun p _ => (hc p).measurable.enorm
theorem mean {α : P → P → (A0 E n).ArchimedeanGLProduct → ℂ} (αc : ∀ p q, Continuous (α p q)) (αs : ∀ p q, HasCompactSupport (α p q))
    (hv : ∀ a p, G a p = ∑ q, ∫ z, α p q z * G (a * d.g.j1 z) q ∂d.μG) :
    ∃ (Kc : Set (A0 E n).ArchimedeanGLProduct) (c : ℝ≥0∞), IsCompact Kc ∧ c ≠ ⊤ ∧
      ∀ a, S1 G a ≤ c * ∫⁻ y in Kc, S1 G (a * d.g.j1 y) ∂d.μG := by
  have := d.lgH
  choose C hC using fun p q => (αc p q).bounded_above_of_compact_support (αs p q)
  let Kc : Set (A0 E n).ArchimedeanGLProduct := ⋃ p, ⋃ q, tsupport (α p q)
  have hK : IsCompact Kc := isCompact_iUnion fun p => isCompact_iUnion fun q => αs p q
  have mK : MeasurableSet Kc := hK.isClosed.measurableSet
  refine ⟨Kc, ∑ p, ∑ q, ENNReal.ofReal (C p q), hK,
    ENNReal.sum_ne_top.2 fun p _ => ENNReal.sum_ne_top.2 fun q _ => ENNReal.ofReal_ne_top, fun a => ?_⟩
  have term : ∀ p q, ‖∫ z, α p q z * G (a * d.g.j1 z) q ∂d.μG‖ₑ ≤
      ENNReal.ofReal (C p q) * ∫⁻ y in Kc, S1 G (a * d.g.j1 y) ∂d.μG := fun p q => by
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator mK]
    refine lintegral_mono fun z => ?_
    by_cases hz : z ∈ Kc
    · rw [indicator_of_mem hz, enorm_mul]
      refine mul_le_mul' ?_ (le_S1 G _ q)
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hC p q z)
    · have : α p q z = 0 := image_eq_zero_of_notMem_tsupport fun h =>
        hz (mem_iUnion.2 ⟨p, mem_iUnion.2 ⟨q, h⟩⟩)
      simp [this]
  unfold S1
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [Finset.sum_mul, hv a p]
  exact (enorm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => term p q)
set_option maxHeartbeats 3200000 in
theorem bound (hc : ∀ p, Continuous fun a => G a p) (linv : ∀ γ ∈ d.g.Γ, ∀ a, G (γ * a) = G a)
    {U : Set (FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)))} (hUo : IsOpen U) (hUc : IsCompact U) (U1 : (1 : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1))) ∈ U)
    (jn : ∀ y ∈ U, ∀ a p, ‖G (a * d.g.j2 y) p‖ = ‖G a p‖)
    (sq : Integrable (fun a => ∑ p, ‖G a p‖ ^ 2) (d.g.μ.restrict d.g.D))
    {Kc : Set (A0 E n).ArchimedeanGLProduct} {c : ℝ≥0∞} (hK : IsCompact Kc) (ct : c ≠ ⊤)
    (hmean : ∀ a, S1 G a ≤ c * ∫⁻ y in Kc, S1 G (a * d.g.j1 y) ∂d.μG)
    {Ωf : Set (UnitaryConverseTheorem.GLFiniteAdeles E (n + 1))} (hf : IsCompact Ωf) : ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧
      ∀ a : AutomorphicRepresentationsGL.GA E (Fin (n + 1)), a.2 ∈ Ωf → S1 G a ≤ ENNReal.ofReal (C * UnitaryConverseTheorem.hI a ^ k) := by
  have := d.lgF
  have := d.lgH
  have := d.hf
  have := d.hG
  obtain ⟨r, rt, hr⟩ := UnitaryTraceFormula.PolynomialHeightBounds₂.transfer d.μG d.μf d.g.μ d.g.e.symm
  set τ := d.g.e.symm
  have mK : MeasurableSet Kc := hK.isClosed.measurableSet
  have mU : MeasurableSet U := hUo.measurableSet
  set Ωc : Set d.g.H := τ '' (Kc ×ˢ U)
  have hΩ : IsCompact Ωc := (hK.prod hUc).image τ.continuous
  have mΩ : MeasurableSet Ωc := hΩ.isClosed.measurableSet
  obtain ⟨c1, r1, c10, hc1⟩ := UnitaryTraceFormula.PolynomialHeightBounds₂.cnt (Nat.succ_pos n) d.hS (Real.log_pos one_lt_two) hΩ hf
  set Wr : d.g.H → ℝ := fun b => 1 + Fintype.card P * (∑ p, ‖G b p‖ ^ 2) with hWr
  have mq : Measurable fun b : d.g.H => ∑ p, ‖G b p‖ ^ 2 :=
    Finset.measurable_sum _ fun p _ => ((hc p).norm.pow 2).measurable
  have mW : Measurable fun b => ENNReal.ofReal (Wr b) :=
    ENNReal.measurable_ofReal.comp (measurable_const.add (measurable_const.mul mq))
  have hfin : IsFiniteMeasure (d.g.μ.restrict d.g.D) := ⟨by simpa using d.g.vol⟩
  have iW : Integrable Wr (d.g.μ.restrict d.g.D) := (integrable_const 1).add (sq.const_mul _)
  set Rc := ∫⁻ b in d.g.D, ENNReal.ofReal (Wr b) ∂d.g.μ
  have hRc : Rc ≠ ⊤ := iW.lintegral_lt_top.ne
  set v := d.μf U
  have v0 : v ≠ 0 := (hUo.measure_pos d.μf ⟨1, U1⟩).ne'
  have vt : v ≠ ⊤ := hUc.measure_lt_top.ne
  have K0t : v⁻¹ * (c * (r * Rc)) ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 v0)
    (ENNReal.mul_ne_top ct (ENNReal.mul_ne_top rt hRc))
  refine ⟨(v⁻¹ * (c * (r * Rc))).toReal * c1, r1, mul_nonneg ENNReal.toReal_nonneg c10, fun a ha => ?_⟩
  have h1 := UnitaryTraceFormula.PolynomialHeightBounds₂.hI_ge a
  set A : Set d.g.H := (fun b => a⁻¹ * b) ⁻¹' Ωc
  have mA : MeasurableSet A := measurable_const_mul _ mΩ
  have gm : Measurable fun z : d.g.H => S1 G (a * z) := (meas_S1' hc).comp (measurable_const_mul _)
  have inner : ∀ x, ∫⁻ y in U, S1 G (a * τ (x, y)) ∂d.μf = S1 G (a * d.g.j1 x) * v := fun x => by
    rw [setLIntegral_congr_fun mU (g := fun _ => S1 G (a * d.g.j1 x)) fun y hy' => by
      have e1 : τ (x, y) = d.g.j1 x * d.g.j2 y := by
        show τ (x, y) = τ (x, 1) * τ (1, y)
        rw [← map_mul]
        simp
      show S1 G (a * τ (x, y)) = _
      rw [e1, ← mul_assoc]
      unfold S1
      exact Finset.sum_congr rfl fun p _ => by
        rw [← ofReal_norm, ← ofReal_norm, jn y hy'], setLIntegral_const]
  have hh := hr (fun z => S1 G (a * z)) Kc U gm mK mU
  simp only [inner] at hh
  rw [lintegral_mul_const' _ _ vt, shift d.g.μ mΩ a] at hh
  have e3 : ∫⁻ b in A, S1 G b ∂d.g.μ ≤ ENNReal.ofReal (c1 * UnitaryConverseTheorem.hI a ^ r1) * (1 * Rc) := by
    refine UnitaryTraceFormula.PolynomialHeightBounds₂.unfold d.g.hD mA (S1 G) _ mW (fun γ hγ b => ?_) (fun b => ?_) (fun γ hγ b hb => ?_)
    · unfold S1
      rw [linv γ hγ b]
    · have ee : {γ : d.g.Γ | γ.1 * b ∈ A} = {γ : SimpleTraceFormula.Gam E (n + 1) (Real.log 2) | a⁻¹ * γ.1 * b ∈ Ωc} := by
        ext γ
        show a⁻¹ * (γ.1 * b) ∈ Ωc ↔ a⁻¹ * γ.1 * b ∈ Ωc
        rw [mul_assoc]
      rw [ee]
      obtain ⟨g1, g2⟩ := hc1 a ha b
      refine ⟨g1, ?_⟩
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal g2
    · rw [S1_eq', one_mul]
      refine ENNReal.ofReal_le_ofReal ?_
      have := core (fun p => ‖G b p‖) (fun _ => norm_nonneg _) 0 (le_refl (1 : ℝ)) (le_refl (1 : ℝ))
      simpa [hWr] using this
  have step : v * S1 G a ≤ c * (r * (ENNReal.ofReal (c1 * UnitaryConverseTheorem.hI a ^ r1) * (1 * Rc))) := by
    calc v * S1 G a ≤ v * (c * ∫⁻ y in Kc, S1 G (a * d.g.j1 y) ∂d.μG) := by
          gcongr
          exact hmean a
      _ = c * ((∫⁻ y in Kc, S1 G (a * d.g.j1 y) ∂d.μG) * v) := by ring
      _ ≤ _ := mul_le_mul' le_rfl (hh.trans (mul_le_mul' le_rfl e3))
  have fin : S1 G a ≤ (v⁻¹ * (c * (r * Rc))) * ENNReal.ofReal (c1 * UnitaryConverseTheorem.hI a ^ r1) := by
    have : S1 G a = v⁻¹ * (v * S1 G a) := by rw [← mul_assoc, ENNReal.inv_mul_cancel v0 vt, one_mul]
    rw [this]
    refine (mul_le_mul_right step _).trans (le_of_eq ?_)
    ring
  refine fin.trans (le_of_eq ?_)
  have e6 : (v⁻¹ * (c * (r * Rc))) = ENNReal.ofReal (v⁻¹ * (c * (r * Rc))).toReal := (ENNReal.ofReal_toReal K0t).symm
  conv_lhs => rw [e6, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  congr 1
  ring
theorem moderateGrowth_of_convolution (hc : ∀ p, Continuous fun a => G a p) (linv : ∀ γ ∈ d.g.Γ, ∀ a, G (γ * a) = G a)
    {U : Set (FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)))} (hUo : IsOpen U) (hUc : IsCompact U) (U1 : (1 : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1))) ∈ U)
    (jn : ∀ y ∈ U, ∀ a p, ‖G (a * d.g.j2 y) p‖ = ‖G a p‖)
    (sq : Integrable (fun a => ∑ p, ‖G a p‖ ^ 2) (d.g.μ.restrict d.g.D))
    {α : P → P → (A0 E n).ArchimedeanGLProduct → ℂ} (αc : ∀ p q, Continuous (α p q)) (αs : ∀ p q, HasCompactSupport (α p q))
    (hv : ∀ a p, G a p = ∑ q, ∫ z, α p q z * G (a * d.g.j1 z) q ∂d.μG) (p : P) :
    UnitaryConverseTheorem.HasLocallyUniformModerateGrowth (K := E) (n := n + 1) fun a => G a p := by
  obtain ⟨Kc, c, hK, ct, hm⟩ := mean αc αs hv
  intro Ω hΩ
  obtain ⟨C, k, C0, h⟩ := bound hc linv hUo hUc U1 jn sq hK ct hm hΩ
  refine ⟨C, k, fun a ha => ?_⟩
  have e := (le_S1 G a p).trans (h a ha)
  rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (mul_nonneg C0 (by
    have := UnitaryTraceFormula.PolynomialHeightBounds₂.hI_ge a; positivity))] at e
  rw [Real.rpow_natCast]
  exact e
end AutomorphicCohomology.ModerateGrowthBound
end
end
section
open scoped InnerProductSpace NumberField Matrix Topology Classical Matrix.Norms.Operator ComplexConjugate
open NumberField MeasureTheory Filter LocalHarmonicAnalysis Set Matrix
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.ArchimedeanMatrixCoordinates
open UnitaryBaseChange UnitaryTraceFormula TwistedTraceFormula TwistedTraceFormula.S SymplecticTransfer EisensteinContinuation.N UnitaryBaseChange.MatrixLatticeDatum
open LocalHarmonicAnalysis.FlathNumberField UnitaryConverseTheorem.A EisensteinContinuation.K TwistedTraceFormula.S.ArchimedeanSmoothing TwistedTraceFormula.S.BlockUnipotentRadical
attribute [local instance] TwistedTraceFormula.complexPlaceLinearOrder
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ}
def archimedeanMatrixCoordinates₂ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ) (x : (A0 E n).ArchimedeanGLProduct) : (A0 E n).I → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  fun i => (x i).val
theorem crd_isOpenEmbedding : Topology.IsOpenEmbedding (archimedeanMatrixCoordinates₂ E n) :=
  Topology.IsOpenEmbedding.piMap fun _ => Units.isOpenEmbedding_val
theorem exists_contDiff_extension_crd (k : (A0 E n).ArchimedeanGLProduct → ℂ)
    (h : ∀ x, ∃ F : ((A0 E n).I → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) → ℂ, ContDiff ℝ (⊤ : ℕ∞) F ∧ ∀ᶠ y in 𝓝 x, k y = F (archimedeanMatrixCoordinates₂ E n y))
    (cs : HasCompactSupport k) : ∃ a : ((A0 E n).I → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) → ℂ, ContDiff ℝ (⊤ : ℕ∞) a ∧ ∀ x, a (archimedeanMatrixCoordinates₂ E n x) = k x := by
  have ce := crd_isOpenEmbedding (E := E) (n := n)
  let a : ((A0 E n).I → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) → ℂ := Function.extend (archimedeanMatrixCoordinates₂ E n) k 0
  have av : ∀ x, a (archimedeanMatrixCoordinates₂ E n x) = k x := fun x => ce.injective.extend_apply _ _ x
  refine ⟨a, contDiff_iff_contDiffAt.2 fun m => ?_, av⟩
  by_cases hm : m ∈ range (archimedeanMatrixCoordinates₂ E n)
  · obtain ⟨u, rfl⟩ := hm
    obtain ⟨F, hF, he⟩ := h u
    refine hF.contDiffAt.congr_of_eventuallyEq ?_
    have he2 : ∀ᶠ y in map (archimedeanMatrixCoordinates₂ E n) (𝓝 u), a y = F y := eventually_map.2 (he.mono fun y hy => (av y).trans hy)
    exact (ce.map_nhds_eq u).ge he2
  · have cC : IsClosed (archimedeanMatrixCoordinates₂ E n '' tsupport k) := (cs.image ce.continuous).isClosed
    have hmC : m ∉ archimedeanMatrixCoordinates₂ E n '' tsupport k := by rintro ⟨u, -, rfl⟩; exact hm ⟨u, rfl⟩
    refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [cC.isOpen_compl.mem_nhds hmC] with m' h'
    by_cases hu : m' ∈ range (archimedeanMatrixCoordinates₂ E n)
    · obtain ⟨u, rfl⟩ := hu
      rw [av]
      exact image_eq_zero_of_notMem_tsupport fun hs => h' ⟨u, hs, rfl⟩
    · exact Function.extend_apply' _ _ _ (fun ⟨x, hx⟩ => hu ⟨x, hx⟩)
variable (d : LatticeDatumChoices E n)
def jH : (A0 E n).ArchimedeanGLProduct →* GL (Fin (n + 1)) (AdeleRingProduct E) := jG.comp d.g.j1
theorem j1_eq (a : (A0 E n).ArchimedeanGLProduct) : d.g.j1 a = ((eI (A0 E n) (1 : (A0 E n).I → GL (Fin (n + 1)) ℂ)).symm a, 1) :=
  Prod.ext rfl (map_one (e0 E (n + 1)))
theorem j1_cont : Continuous d.g.j1 := d.g.e.symm.continuous.comp (continuous_id.prodMk continuous_const)
theorem continuous_jH : Continuous (jH d) := isClosedEmbedding_jG.continuous.comp (j1_cont d)
theorem finite_part_archimedeanInclusion (x : (A0 E n).ArchimedeanGLProduct) : pF (R := ArchimedeanCompletionProduct E) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ E) (jH d x) = 1 := by
  show (d.g.j1 x).2 = 1
  rw [j1_eq]
theorem tG_mul_j1_eq_tG_mul_jH (g : GL (Fin (n + 1)) (AdeleRingProduct E)) (z : (A0 E n).ArchimedeanGLProduct) : tG g * d.g.j1 z = tG (g * jH d z) := by
  rw [toGLAdeles_mul]; rfl
theorem exists_jH_eq_of_pF {y : GL (Fin (n + 1)) (AdeleRingProduct E)} (h : pF (R := ArchimedeanCompletionProduct E) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ E) y = 1) : ∃ x, jH d x = y := by
  refine ⟨eI (A0 E n) (1 : (A0 E n).I → GL (Fin (n + 1)) ℂ) (tG y).1, ?_⟩
  have : d.g.j1 (eI (A0 E n) (1 : (A0 E n).I → GL (Fin (n + 1)) ℂ) (tG y).1) = tG y := by
    rw [j1_eq]
    exact Prod.ext (by simp) h.symm
  show jG _ = _
  rw [this, jG_tG_eq_self]
theorem e_j1 (x : (A0 E n).ArchimedeanGLProduct) : d.g.e (d.g.j1 x) = (x, 1) := d.g.e.apply_symm_apply _
theorem coord (x : (A0 E n).ArchimedeanGLProduct) (i : (A0 E n).I) : (d.g.j1 x).1.2 i = x i := by
  rw [j1_eq]
  show sw (A0 E n) (ix (A0 E n) i) ((1 : GL (Fin (n + 1)) ℂ)⁻¹ * x (ix (A0 E n) i) * 1) = _
  refine (TwistedTraceFormula.S.BorelEquivariantFunctions.sw_eq_self (ix (A0 E n) i) _).trans ?_
  have hx : ix (A0 E n) i = i := TwistedTraceFormula.S.BorelEquivariantFunctions.ix_eq_self i
  rw [hx]
  simp
def prj : (Fin (n + 1) → Fin (n + 1) → ArchimedeanCompletionProduct E) →ₗ[ℝ] ((A0 E n).I → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) where
  toFun m i := Matrix.of fun a b => (m a b).2 i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem proj_archimedeanInclusion₂ (x : (A0 E n).ArchimedeanGLProduct) : prj (matL (R := ArchimedeanCompletionProduct E) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ E) (jH d x)) = archimedeanMatrixCoordinates₂ E n x := by
  funext i
  ext a b
  show ((d.g.j1 x).1.2 i).val a b = (x i).val a b
  rw [coord]
theorem exists_nhds_one_preimage_jH_subset (V : Set (A0 E n).ArchimedeanGLProduct) (hV : V ∈ 𝓝 (1 : (A0 E n).ArchimedeanGLProduct)) :
    ∃ V' ∈ 𝓝 (1 : GL (Fin (n + 1)) (AdeleRingProduct E)), jH d ⁻¹' V' ⊆ V := by
  have c : Continuous fun g : GL (Fin (n + 1)) (AdeleRingProduct E) => (d.g.e (tG g)).1 :=
    continuous_fst.comp (d.g.e.continuous.comp continuous_toGLAdeles)
  have e : ∀ x, (d.g.e (tG (jH d x))).1 = x := fun x => by
    show (d.g.e (d.g.j1 x)).1 = x
    rw [e_j1]
  refine ⟨_, c.continuousAt.preimage_mem_nhds (?_ : V ∈ 𝓝 ((d.g.e (tG (1 : GL (Fin (n + 1)) (AdeleRingProduct E)))).1)), fun x hx => ?_⟩
  · have := e 1
    rw [map_one] at this
    rwa [this]
  · have : (d.g.e (tG (jH d x))).1 ∈ V := hx
    rwa [e] at this
theorem kernel_of_locally_contDiff {α : (A0 E n).ArchimedeanGLProduct → ℂ} (ac : Continuous α) (as : HasCompactSupport α)
    (hs : ∀ x, ∃ F : ((A0 E n).I → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) → ℂ, ContDiff ℝ (⊤ : ℕ∞) F ∧ ∀ᶠ y in 𝓝 x, α y = F (archimedeanMatrixCoordinates₂ E n y)) :
    LocalHarmonicAnalysis.CuspFormDecay.Ker (Fin (n + 1) → Fin (n + 1) → ArchimedeanCompletionProduct E) ((pF (R := ArchimedeanCompletionProduct E) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ E)).comp (jH d)).ker
      (fun g => dL (R := ArchimedeanCompletionProduct E) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ E) (jH d g)) α := by
  have := d.lgH
  obtain ⟨a, sa, ea⟩ := exists_contDiff_extension_crd α hs as
  have e : ((pF (R := ArchimedeanCompletionProduct E) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ E)).comp (jH d)).ker = ⊤ := by
    ext x
    simp [MonoidHom.mem_ker, finite_part_archimedeanInclusion]
  rw [e]
  have hp : ContDiff ℝ (⊤ : ℕ∞) ⇑(prj (E := E) (n := n)) := (LinearMap.toContinuousLinearMap (prj (E := E) (n := n))).contDiff
  exact ker_of (R := ArchimedeanCompletionProduct E) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ E) (continuous_jH d) (finite_part_archimedeanInclusion d) ac as (exists_nhds_one_preimage_jH_subset d) (a ∘ prj)
    (sa.comp hp) fun x => by
      simp only [Function.comp, proj_archimedeanInclusion₂, ea]
variable {d} {P : Type} [Fintype P] {G : d.g.H → P → ℂ}
theorem hUm (hc : ∀ p, Continuous fun a => G a p) (hm : ∀ p, UnitaryConverseTheorem.HasLocallyUniformModerateGrowth (K := E) (n := n + 1) fun a => G a p)
    {U : Set (FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)))} (hU : U ∈ 𝓝 1) (jn : ∀ y ∈ U, ∀ a p, G (a * d.g.j2 y) p = G a p)
    {α : P → P → (A0 E n).ArchimedeanGLProduct → ℂ} (αc : ∀ p q, Continuous (α p q)) (αs : ∀ p q, HasCompactSupport (α p q))
    (αm : ∀ p q x, ∃ F : ((A0 E n).I → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) → ℂ, ContDiff ℝ (⊤ : ℕ∞) F ∧
      ∀ᶠ y in 𝓝 x, α p q y = F (archimedeanMatrixCoordinates₂ E n y))
    (hv : ∀ a p, G a p = ∑ q, ∫ z, α p q z * G (a * d.g.j1 z) q ∂d.μG) (p : P) :
    TwistedTraceFormula.S.HUm (K := E) (n := n + 1) fun a => G a p := by
  have := d.lgH
  have := d.lgF
  have := d.hG
  have := d.hS.lgA
  have gc : ∀ q, Continuous fun g : GL (Fin (n + 1)) (AdeleRingProduct E) => G (tG g) q := fun q => (hc q).comp continuous_toGLAdeles
  have key : HasDifferenceBoundsAlong (R := ArchimedeanCompletionProduct E) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ E) (ι := Fin (n + 1)) {y | pF (R := ArchimedeanCompletionProduct E) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ E) y = 1} fun g => G (tG g) p := by
    have e : (fun g : GL (Fin (n + 1)) (AdeleRingProduct E) => G (tG g) p) = fun g => ∑ q, cj (R := ArchimedeanCompletionProduct E) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ E) (ι := Fin (n + 1)) (jH d) d.μG (α p q) (fun g => G (tG g) q) g := by
      funext g
      rw [hv (tG g) p]
      exact Finset.sum_congr rfl fun q _ => integral_congr_ae (.of_forall fun z => by
        show _ = α p q z * G (tG (g * jH d z)) q
        rw [← tG_mul_j1_eq_tG_mul_jH])
    rw [e]
    exact HasDifferenceBoundsAlong.sum _ fun q _ => fun Ω₁ Ω₂ h1 h2 => norm_iteratedDifference_subgroupConvolution_le (R := ArchimedeanCompletionProduct E) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ E) (continuous_jH d) (fun y hy => exists_jH_eq_of_pF d hy)
      (kernel_of_locally_contDiff d (αc p q) (αs p q) (αm p q)) (gc q) (mod_of (hm q)) Ω₁ Ω₂ h1 h2
  refine ⟨gc p, ?_, fun Ω₁ Ω₂ h1 h2 => key Ω₁ Ω₂ h1 h2⟩
  have pc : Continuous fun w : GL (Fin (n + 1)) (AdeleRingProduct E) => (e0 E (n + 1)).symm (pF (R := ArchimedeanCompletionProduct E) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ E) w) :=
    (e0 E (n + 1)).symm.continuous.comp (SymplecticTransfer.glMap_cont continuous_snd)
  have m1 : U ∈ 𝓝 ((e0 E (n + 1)).symm (pF (R := ArchimedeanCompletionProduct E) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ E) (1 : GL (Fin (n + 1)) (AdeleRingProduct E)))) := by
    rw [map_one, map_one]
    exact hU
  filter_upwards [pc.continuousAt.preimage_mem_nhds m1] with w hw h1 x
  have e : UnitaryBaseChange.Glob.j2 d.g ((e0 E (n + 1)).symm (pF (R := ArchimedeanCompletionProduct E) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ E) w)) =
      ((1, pF (R := ArchimedeanCompletionProduct E) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ E) w) : AutomorphicRepresentationsGL.GA E (Fin (n + 1))) := by
    apply (UnitaryTraceFormula.eH E n).injective
    refine ((UnitaryTraceFormula.eH E n).apply_symm_apply _).trans ?_
    exact Prod.ext (by simp [UnitaryTraceFormula.adelicEquiv_fst]) (by simp [UnitaryTraceFormula.adelicEquiv_snd])
  show G (tG (x * w)) p = G (tG x) p
  rw [toGLAdeles_mul, detParameter_of_archComponent h1, ← e]
  exact jn _ hw _ p
end AutomorphicCohomology.ArchimedeanMatrixCoordinates
end
end
section
open scoped NumberField Matrix Topology Classical Kronecker Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open UnitaryTraceFormula (A0 StandardMatrixAlgebra e0)
open ArithmeticGroupCohomology (Level LocalisationVanishes GLa GLq rationalToAdelicGL₅ localToAdelicGL prodGL IsLev)
open LocallySymmetricDeRham (ParabolicData Cusps latticeImage OpenLev IsIsotypicVector pullLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] TwistedTraceFormula.complexPlaceLinearOrder
namespace AutomorphicCohomology
open FormFunctionStatements
namespace ModerateGrowthEntries
open SmoothingKernelForm
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} [LG (GiN E n)] [LG (GfN E n)] {l : GeneralLinearWeight E (n + 1)}
theorem main (u : GeneralLinearDatum l) {L : Level ℂ (GfN E n)} {ψ : Frm (GiN E n) (GfN E n) (ιN E n) l.δN}
    {Φ : GiN E n → Matrix (Finset (ιN E n)) (Finset (ιN E n)) ℝ} (hO : OpenLev L)
    (hF : Form u.w u.Γ L ψ) (hq : SqI u.d.g ψ) (hE : EulerPoincareKernel (SymmetricSpaceGL E n) u.d.g.μG Φ) (hs : formSmoothing u.w u.d.g.μG Φ ψ = ψ)
    (p : Finset (ιN E n) × l.δN) : UnitaryConverseTheorem.HasLocallyUniformModerateGrowth (K := E) (n := n + 1) (FormEntryFunction u ψ p) ∧ TwistedTraceFormula.S.HUm (FormEntryFunction u ψ p) := by
  obtain ⟨hun, J, Jo, Jc, hJ, hχ⟩ := hO
  haveI := u.d.g.hG
  have inv : ∀ (x : GiN E n × GfN E n), ∀ y ∈ J, ψ (x.1, x.2 * y) = ψ x := fun x y hy => by
    have := hF.1.lev ⟨y, hJ hy⟩ x
    rw [hχ y hy] at this
    simpa using this
  have sm : ∀ y, Continuous fun x => ψ (x, y) := fun y => (hF.2 y).cont
  have cψ : Continuous ψ := cont_frm sm Jo J.one_mem fun x y v hv => inv (x, y) v hv
  let Gg : u.d.g.H → Finset (ιN E n) × l.δN → ℂ := fun a => ψ (u.d.g.e a)
  have hc : ∀ p, Continuous fun a => Gg a p := fun p => (continuous_apply p).comp (cψ.comp u.d.g.e.continuous)
  have linv : ∀ γ ∈ u.d.g.Γ, ∀ a, Gg (γ * a) = Gg a := fun γ hγ a => by
    show ψ (u.d.g.e (γ * a)) = _
    rw [map_mul]
    exact hF.1.inv _ ⟨γ, hγ, rfl⟩ _
  have jn : ∀ y ∈ J, ∀ a p, Gg (a * u.d.g.j2 y) p = Gg a p := fun y hy a p => by
    have e : u.d.g.e (a * u.d.g.j2 y) = ((u.d.g.e a).1, (u.d.g.e a).2 * y) := by
      rw [map_mul]
      have : u.d.g.e (u.d.g.j2 y) = (1, y) := u.d.g.e.apply_symm_apply _
      rw [this]
      exact Prod.ext (mul_one _) rfl
    show ψ _ p = ψ _ p
    rw [e, inv _ y hy]
  have jm : ∀ a z, u.d.g.e (a * u.d.g.j1 z) = ((u.d.g.e a).1 * z, (u.d.g.e a).2) := fun a z => by
    rw [map_mul]
    have : u.d.g.e (u.d.g.j1 z) = (z, 1) := u.d.g.e.apply_symm_apply _
    rw [this]
    exact Prod.ext rfl (mul_one _)
  have sq := sq_ent (fun p => (hc p).aestronglyMeasurable) hq
  have hv : ∀ a p, Gg a p = ∑ q, ∫ z, kroneckerKernelEntry u.w Φ p q z * Gg (a * u.d.g.j1 z) q ∂u.d.μG := fun a p => by
    have := smoo_apply_eq_sum_integral u.w hE (c := ψ) sm (u.d.g.e a) p
    rw [hs] at this
    refine this.trans (Finset.sum_congr rfl fun q _ => integral_congr_ae (.of_forall fun z => ?_))
    show _ * ψ _ q = _ * ψ _ q
    rw [jm]
  have αc := continuous_kroneckerKernelEntry u.w hE
  have αs := hasCompactSupport_kroneckerKernelEntry u.w hE
  have mg := ModerateGrowthBound.moderateGrowth_of_convolution hc linv Jo Jc J.one_mem (fun y hy a p => by rw [jn y hy]) sq αc αs hv
  exact ⟨mg p, ArchimedeanMatrixCoordinates.hUm hc mg (Jo.mem_nhds J.one_mem) jn αc αs (fun p q x => exists_contDiff_kroneckerKernelEntry_eq u.w hE p q x) hv p⟩
end ModerateGrowthEntries
theorem zGrow_holds : SquareIntegrableModerateGrowth := by
  intro E _ _ n _ _ l u L S ψ Φ hL hO hF hq hE hs p
  exact ModerateGrowthEntries.main u hO hF hq hE hs p
end AutomorphicCohomology
end
end

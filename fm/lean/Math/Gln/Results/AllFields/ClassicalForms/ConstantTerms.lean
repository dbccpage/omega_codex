import Gln.Results.AllFields.ClassicalForms.Steps
import Gln.Results.AllFields.ClassicalForms.OperatorsAtInfinity

set_option autoImplicit false

open NumberField IsDedekindDomain Filter Matrix Complex MeasureTheory Topology
open scoped Classical

noncomputable section
attribute [-instance] AutomorphicRepresentationsGL.instFintypeRP AutomorphicRepresentationsGL.instFintypeCP
namespace MainClauses.ArithmeticGeometry.Congruence.Slicing
open RamanujanSelberg (G Pl Ad lie uni blockScalarDiagonal Blk InfAt)
open AutomorphicRepresentation (InfiniteAdeleSpace FiniteAdeleRingOf jArch finiteAdelicInclusion SmFin UnitaryMatrices height rt AtInf)
open FlathDecomposition (realPlaceEmbedding₂ complexPlaceAdelicEmbedding)
open GeneralLinearForms.MainStatements₂.Spectrum (infPart IsUnitary IsSmooth)
open GeneralLinearForms.Main.Top (adelic_analysis_basis_statement s_Ra_adelesLocallyCompact adelicAnalysis_average_holds adelicAnalysis_measure_holds)
open GeneralLinearForms.RankinSelbergDefinitions (IsIntegralAdele₂ pinf infiniteInclusion AdeleTopologyProperties avg D0 muA muP)
open GeneralLinearForms.Proofs₂.AdelicCuspForms (meq fd_int uni_add uni_rat)

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

scoped instance instIsTopologicalRingFinf : IsTopologicalRing (InfiniteAdeleSpace F) := NonUnitalSeminormedRing.toIsTopologicalRing

theorem pi_eq_smul {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (ι : Type) [Fintype ι]
    (ν μ : Measure E) [ν.IsAddHaarMeasure] [μ.IsAddHaarMeasure] : ∃ c : NNReal, c ≠ 0 ∧ (Measure.pi fun _ : ι => ν) = c • Measure.pi fun _ : ι => μ :=
  ⟨_, (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _).ne', Measure.isAddLeftInvariant_eq_smul _ _⟩

section
variable {A : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] {i : ℕ}
theorem continuous_uni_mul (g : GL (Fin n) A) : Continuous fun x : Blk n i → A => uni x * g := continuous_uni.mul continuous_const
theorem continuous_multiple (M : ℕ) : Continuous fun x : Blk n i → A => M • x := continuous_nsmul M
end

theorem avg_inf [AdeleTopologyProperties F] (ι : Type) [Fintype ι] : ∃ c : ℝ, c ≠ 0 ∧ ∀ u : (ι → InfiniteAdeleSpace F) → ℂ, Continuous u →
    avg (fun x : ι → Ad F => u fun p => pinf (x p)) = c • ∫ x in Set.univ.pi fun _ : ι => ZSpan.fundamentalDomain (mixedEmbedding.latticeBasis F), u x := by
  obtain ⟨haar, -, c, c0, hc⟩ := adelicAnalysis_measure_holds F
  let P := ZSpan.fundamentalDomain (mixedEmbedding.latticeBasis F)
  let ν : Measure (InfiniteAdeleSpace F) := ENNReal.ofReal c • volume
  have mp : Measurable (pinf (k := F)) := (adelic_analysis_basis_statement F).cont.1.measurable
  have mP : MeasurableSet P := ZSpan.fundamentalDomain_measurableSet _
  have : ν.IsAddHaarMeasure := Measure.IsAddHaarMeasure.smul _ (ENNReal.ofReal_pos.2 c0).ne' ENNReal.ofReal_ne_top
  have one : MeasurePreserving pinf ((muA F).restrict (D0 F)) (ν.restrict P) := by
    have := (MeasurePreserving.mk mp hc).restrict_preimage mP
    rwa [Measure.restrict_restrict (mp mP)] at this
  have all := measurePreserving_pi (fun _ : ι => (muA F).restrict (D0 F)) (fun _ => ν.restrict P) fun _ => one
  obtain ⟨d, d0, hd⟩ := pi_eq_smul ι ν volume
  rw [← Measure.restrict_pi_pi, ← Measure.restrict_pi_pi, hd] at all
  refine ⟨d, NNReal.coe_ne_zero.2 d0, fun u hu => ?_⟩
  have := integral_map all.measurable.aemeasurable (hu.aestronglyMeasurable (μ := Measure.map _ (.restrict (Measure.pi fun _ : ι => muA F) (Set.univ.pi fun _ => D0 F))))
  rw [all.map_eq, Measure.restrict_smul, integral_smul_nnreal_measure] at this
  exact this.symm

theorem avg_scale [AdeleTopologyProperties F] {ι : Type} [Fintype ι] {M : ℕ} (hM : M ≠ 0) (U : (ι → Ad F) → ℂ) (c : Continuous U) (p : GeneralLinearForms.AdelicAnalysis.Per U) : avg (fun x : ι → Ad F => U fun i => (M : Ad F) * x i) = avg U := by
  rw [← (adelicAnalysis_average_holds F ι).lin U (GeneralLinearGroup.scalar _ (Units.mk0 (M : F) (Nat.cast_ne_zero.2 hM))) c p]
  congr with x
  congr with i : 1
  show _ = ((diagonal fun _ => (M : F)).map (algebraMap F (Ad F)) *ᵥ x) i
  rw [Matrix.diagonal_map (map_zero _), mulVec_diagonal, map_natCast]

theorem cusp_iff [AdeleTopologyProperties F] {φ : G F n → ℂ} (h : Invariant φ) : AutomorphicRepresentation.HasVanishingConstantTerms φ ↔ ∀ i, 0 < i → i < n → ∀ g, avg (fun x : Blk n i → Ad F => φ (uni x * g)) = 0 := by
  refine forall₃_congr fun i _ _ => ?_
  rw [meq]
  have A := adelicAnalysis_average_holds F (Blk n i)
  have := A.haar
  refine ⟨fun c g => c (muP F _) _ A.dom g, fun c μ _ D hD g => fd_int A _ (fun ξ x => ?_) (c g) μ D hD⟩
  show φ (uni (GeneralLinearForms.AdelicAnalysis.ra ξ + x) * g) = φ (uni x * g)
  rw [uni_add, mul_assoc, show uni (GeneralLinearForms.AdelicAnalysis.ra ξ) = GeneralLinearForms.RankinSelbergDefinitions.rat (uni ξ) from uni_rat ξ]
  exact h _ _

variable (B : Basic F n)
include B

theorem openLevel_up (χ : GL (Fin n) (InfiniteAdeleSpace F) → ℂ) : OpenLevel (up χ) :=
  (openLevel_iff _).2 (.of_forall fun y => funext fun g => congrArg χ (by rw [map_mul, infPart_jAf B, mul_one]))

theorem continuous_of_up {χ : GL (Fin n) (InfiniteAdeleSpace F) → ℂ} (h : IsSmooth (up χ)) : Continuous χ := by
  convert ((B.smooth _).2.2.1 h (openLevel_up B χ)).comp B.parts.2.2.2.2.1
  exact funext fun g => congrArg χ (infPart_jArch B g).symm

theorem mean_iff [AdeleTopologyProperties F] (m : St_mean) {φ : G F n → ℂ} (inv : Invariant φ) (lev : OpenLevel φ) (sm : IsSmooth φ) (i g y) :
    avg (fun x : Blk n i → Ad F => φ (uni x * (jArch g * finiteAdelicInclusion y))) = 0 ↔ MeanZero fun x : Blk n i → InfiniteAdeleSpace F => slice φ y (uni x * g) := by
  obtain ⟨M, M0, hM⟩ := exists_level lev y
  obtain ⟨c, c0, hc⟩ := avg_inf (F := F) (Blk n i)
  have cu : Continuous fun x : Blk n i → InfiniteAdeleSpace F => slice φ y (uni x * g) := (continuous_of_up B ((B.smooth φ).2.2.2.1 sm y)).comp (continuous_uni_mul g)
  have per (b : Blk n i → 𝓞 F) (x : Blk n i → InfiniteAdeleSpace F) : slice φ y (uni (x + fun p => mixedEmbedding F (M * b p)) * g) = slice φ y (uni x * g) := by
    rw [add_comm, uni_add, mul_assoc, ← map_uni (mixedEmbedding F) fun p => (M * b p : F), ← slice_left B inv (uni fun p => (M * b p : F)) y (uni x * g), hM]
    · rfl
    · rw [ratF, map_uni]
      exact uni_mem fun p => (rat_mem_mult M0 _).2 ⟨_, rfl⟩
  have e : avg (fun x : Blk n i → Ad F => φ (uni x * (jArch g * finiteAdelicInclusion y))) =
      c • ∫ x in Set.univ.pi fun _ : Blk n i => ZSpan.fundamentalDomain (mixedEmbedding.latticeBasis F), slice φ y (uni (M • x) * g) := by
    rw [← hc (fun x => slice φ y (uni (M • x) * g)) (cu.comp (continuous_multiple M)), ← avg_scale M0 (fun x => φ (uni x * (jArch g * finiteAdelicInclusion y)))
      (((B.smooth φ).2.2.1 sm lev).comp (continuous_uni.mul continuous_const)) fun ξ x => by
        show φ (uni (GeneralLinearForms.AdelicAnalysis.ra ξ + x) * _) = φ (uni x * _)
        rw [uni_add, mul_assoc, show uni (GeneralLinearForms.AdelicAnalysis.ra ξ) = GeneralLinearForms.RankinSelbergDefinitions.rat (uni ξ) from uni_rat ξ]
        exact inv _ _]
    refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ => (GeneralLinearForms.Main.Top.adelic_analysis_strong_approximation F).2.1) fun x hx => ?_
    show φ (uni (fun p => M * x p) * _) = slice φ y (uni (M • fun p => pinf (x p)) * g)
    rw [parts_mul B, ← hM (finPart (uni fun p => M * x p))]
    · rw [show infPart (uni fun p => (M : Ad F) * x p) = uni fun p => pinf ((M : Ad F) * x p) from map_uni pinf _,
        show (fun p => pinf ((M : Ad F) * x p)) = M • fun p => pinf (x p) from funext fun p => by rw [← nsmul_eq_mul, map_nsmul, Pi.smul_apply], slice]
    · rw [finPart, map_uni]
      exact uni_mem fun p => ⟨finiteAdeleProjection (x p), (isIntegralAdele_iff₂ _).1 (hx p trivial).2, by rw [map_mul, map_natCast]⟩
  rw [e, smul_eq_zero_iff_right c0]
  exact ⟨fun h => ⟨M, M0, per, h⟩, fun h => ((m F _).2 _ cu h).2.2.2.2.2 M M0 per⟩

theorem cusp_slices (m : St_mean) {φ : G F n → ℂ} (inv : Invariant φ) (lev : OpenLevel φ) (sm : IsSmooth φ) :
    AutomorphicRepresentation.HasVanishingConstantTerms φ ↔ ∀ y i, 0 < i → i < n → ∀ g, MeanZero fun x : Blk n i → InfiniteAdeleSpace F => slice φ y (uni x * g) := by
  have := s_Ra_adelesLocallyCompact F
  rw [cusp_iff inv]
  refine ⟨fun h y i a b g => (mean_iff B m inv lev sm i g y).1 (h i a b _), fun h i a b g => ?_⟩
  rw [← parts B g]
  exact (mean_iff B m inv lev sm i _ _).2 (h _ i a b _)

end MainClauses.ArithmeticGeometry.Congruence.Slicing

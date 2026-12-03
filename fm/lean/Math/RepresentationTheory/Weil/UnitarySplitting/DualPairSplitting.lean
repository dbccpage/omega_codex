import RepresentationTheory.Weil.UnitarySplitting.TracePairing
import RepresentationTheory.Weil.UnitarySplitting.Characters
import RepresentationTheory.Weil.UnitarySplitting.Oscillator
import RepresentationTheory.Weil.UnitarySplitting.SymplecticCoordinates
import RepresentationTheory.Weil.UnitarySplitting.GroupTopology
import RepresentationTheory.Weil.UnitarySplitting.LocalTest
import RepresentationTheory.Weil.UnitarySplitting.Heisenberg
import RepresentationTheory.Weil.UnitarySplitting.UltraMultiplier
import RepresentationTheory.Weil.UnitarySplitting.DensityMeasure
import RepresentationTheory.Weil.UnitarySplitting.Kernel
import RepresentationTheory.Weil.UnitarySplitting.FourierPairing
import RepresentationTheory.Weil.UnitarySplitting.FrameTransport
import RepresentationTheory.Weil.UnitarySplitting.UltraSurjectivity
import RepresentationTheory.Weil.UnitarySplitting.Surjectivity
import RepresentationTheory.Weil.UnitarySplitting.Generic
import RepresentationTheory.Weil.UnitarySplitting.HermitianNormForms
import RepresentationTheory.Weil.UnitarySplitting.NormHaar
import RepresentationTheory.Weil.UnitarySplitting.NormKernelOpen
import RepresentationTheory.Weil.UnitarySplitting.NormQuadraticIntegrals
import RepresentationTheory.Weil.UnitarySplitting.DiagonalNormGaussian
import RepresentationTheory.Weil.UnitarySplitting.ArchimedeanNormGaussian
import RepresentationTheory.Weil.UnitarySplitting.WeakGaussianNonzero
import RepresentationTheory.Weil.UnitarySplitting.WeylSynthesisAdd
import RepresentationTheory.Weil.UnitarySplitting.WeylSynthesis
import RepresentationTheory.Weil.UnitarySplitting.WeylResolutionOperator
import RepresentationTheory.Weil.UnitarySplitting.WeakCayleyTestCoefficients
import RepresentationTheory.Weil.UnitarySplitting.UltraCayleyLift
import RepresentationTheory.Weil.UnitarySplitting.CayleyCompositionPhase
import RepresentationTheory.Weil.UnitarySplitting.UltraCayleyComposition
import RepresentationTheory.Weil.UnitarySplitting.HermitianGaussianDistribution
import RepresentationTheory.Weil.UnitarySplitting.CanonicalCayleyLift
import RepresentationTheory.Weil.UnitarySplitting.GaussianFormula
import RepresentationTheory.Weil.UnitarySplitting.CayleyGaussianCutoffs
import RepresentationTheory.Weil.UnitarySplitting.GenericCharacterCorrection
import RepresentationTheory.Weil.UnitarySplitting.GenericDeterminantCharacter
import RepresentationTheory.Weil.UnitarySplitting.CayleyLiftContinuity
import RepresentationTheory.Weil.UnitarySplitting.CayleyCentralizers
import RepresentationTheory.Weil.UnitarySplitting.Weighted
import RepresentationTheory.Weil.UnitarySplitting.UltraFactorSplittings
import RepresentationTheory.Weil.UnitarySplitting.RealWeylCoefficients
import RepresentationTheory.Weil.UnitarySplitting.PartialSchwartzFourier
import RepresentationTheory.Weil.UnitarySplitting.RealBilinearFourier
import RepresentationTheory.Weil.UnitarySplitting.RealCayleyOperator
import RepresentationTheory.Weil.UnitarySplitting.RealCayleyLift
import RepresentationTheory.Weil.UnitarySplitting.Archimedean
import Lean.Util.CollectAxioms

/-! # Dual Pair Splitting -/

namespace OAI.RepresentationTheory.Weil.UnitarySplitting.DualPairSplitting.Construction

noncomputable section

/-! The unconditional UnitarySplitting local unitary dual-pair splitting, including every
realization clause of the repaired target. This entry does not import the
statement. Both archimedean and nonarchimedean constructions use actual
Schwartz–Bruhat intertwiners and the prescribed splitting characters.
All imported construction declarations, including generated declarations
and the reused LocalWeil modules, are audited against the classical foundations. -/

theorem coordinate_and_topological_realization
    {F E : Type} [NormedField F] [NormedField E] [Algebra F E]
    [CompleteSpace F] [LocallyCompactSpace F] [CharZero F]
    [FiniteDimensional F E] [MeasurableSpace F] [BorelSpace F]
    (hF : ¬ DiscreteTopology F) (hEmbedding : Continuous (algebraMap F E))
    (hQuadratic : Module.finrank F E = 2) (σ : E ≃ₐ[F] E)
    (m n : ℕ) (H : Matrix (Fin m) (Fin m) E) (K : Matrix (Fin n) (Fin n) E)
    (hHermitian : ∀ i j, H j i = σ (H i j))
    (hSkewHermitian : ∀ i j, K j i = -σ (K i j))
    (hHNondegenerate : H.det ≠ 0) (hKNondegenerate : K.det ≠ 0)
    (ψ : AddChar F ℂ) :
    Nonempty (Oscillator.Construction.SymplecticFrame σ H K) ∧
      ∀ c : Oscillator.Construction.SymplecticFrame σ H K,
        IsTopologicalGroup (Oscillator.Construction.CircleExtension σ H K c ψ) ∧
          Continuous (Oscillator.Construction.circleScalar σ H K c ψ) ∧
          Function.Injective (Oscillator.Construction.circleScalar σ H K c ψ) := by
  refine ⟨SymplecticCoordinates.Construction.symplecticFrame_nonempty hQuadratic σ m n H K hHermitian hSkewHermitian
    hHNondegenerate hKNondegenerate, ?_⟩
  intro c
  let : SecondCountableTopology F := TestSpaceAnalysis.Construction.localField_secondCountable F hF
  exact ⟨GroupTopology.Construction.circleExtension_isTopologicalGroup hF hEmbedding σ H K c ψ,
    Weak.Construction.circleScalar_continuous σ H K c ψ, LocalTest.Construction.circleScalar_injective F hF σ H K c ψ⟩

theorem oscillator_realization
    {F E : Type} [NormedField F] [NormedField E] [Algebra F E]
    [CompleteSpace F] [LocallyCompactSpace F] [CharZero F]
    [FiniteDimensional F E] [MeasurableSpace F] [BorelSpace F]
    (hF : ¬ DiscreteTopology F) (hEmbedding : Continuous (algebraMap F E))
    (hQuadratic : Module.finrank F E = 2) (σ : E ≃ₐ[F] E)
    (m n : ℕ) (H : Matrix (Fin m) (Fin m) E) (K : Matrix (Fin n) (Fin n) E)
    (hHermitian : ∀ i j, H j i = σ (H i j))
    (hSkewHermitian : ∀ i j, K j i = -σ (K i j))
    (hHNondegenerate : H.det ≠ 0) (hKNondegenerate : K.det ≠ 0)
    (ψ : AddChar F ℂ) (hc : Continuous (fun x : F => ψ x))
    (hu : ∀ x : F, ‖ψ x‖ = 1) (hn : ∃ x : F, ψ x ≠ 1) :
    Nonempty (Oscillator.Construction.SymplecticFrame σ H K) ∧
    ∀ c : Oscillator.Construction.SymplecticFrame σ H K,
      IsTopologicalGroup (Oscillator.Construction.CircleExtension σ H K c ψ) ∧
      Function.Surjective (Oscillator.Construction.circleProjection σ H K c ψ) ∧
      Continuous (Oscillator.Construction.circleScalar σ H K c ψ) ∧
      Function.Injective (Oscillator.Construction.circleScalar σ H K c ψ) ∧
      (∀ a : Oscillator.Construction.CircleExtension σ H K c ψ,
        Oscillator.Construction.circleProjection σ H K c ψ a = 1 ↔
          ∃ z : Circle, Oscillator.Construction.circleScalar σ H K c ψ z = a) := by
  obtain ⟨hframe, htop⟩ := coordinate_and_topological_realization hF hEmbedding hQuadratic
    σ m n H K hHermitian hSkewHermitian hHNondegenerate hKNondegenerate ψ
  refine ⟨hframe, fun c => ?_⟩
  obtain ⟨ht, hcont, hinj⟩ := htop c
  exact ⟨ht, Surjectivity.Construction.circleProjection_surjective σ H K c hF ψ hc hu hn hQuadratic,
    hcont, hinj, Kernel.Construction.circleProjection_kernel σ H K c ψ hF hc hu hn⟩

theorem local_unitary_dual_pair_splitting_ultra
    {F E : Type} [NormedField F] [NormedField E] [Algebra F E]
    [CompleteSpace F] [LocallyCompactSpace F] [CharZero F]
    [LocallyCompactSpace E] [FiniteDimensional F E] [IsUltrametricDist F]
    [MeasurableSpace F] [BorelSpace F]
    (hF : ¬ DiscreteTopology F) (hE : ¬ DiscreteTopology E)
    (hEmbedding : Continuous (algebraMap F E))
    (hQuadratic : Module.finrank F E = 2) (σ : E ≃ₐ[F] E)
    (hConjugation : ∃ z : E, σ z ≠ z)
    (m n : ℕ) (H : Matrix (Fin m) (Fin m) E) (K : Matrix (Fin n) (Fin n) E)
    (hHermitian : ∀ i j, H j i = σ (H i j))
    (hSkewHermitian : ∀ i j, K j i = -σ (K i j))
    (hHNondegenerate : H.det ≠ 0) (hKNondegenerate : K.det ≠ 0)
    (ψ : AddChar F ℂ) (hc : Continuous (fun x : F => ψ x))
    (hu : ∀ x : F, ‖ψ x‖ = 1) (hn : ∃ x : F, ψ x ≠ 1)
    (characters : Characters.Construction.SplittingCharacters F E m n) :
    Nonempty (Oscillator.Construction.SymplecticFrame σ H K) ∧
    ∀ c : Oscillator.Construction.SymplecticFrame σ H K,
      IsTopologicalGroup (Oscillator.Construction.CircleExtension σ H K c ψ) ∧
      Function.Surjective (Oscillator.Construction.circleProjection σ H K c ψ) ∧
      Continuous (Oscillator.Construction.circleScalar σ H K c ψ) ∧
      Function.Injective (Oscillator.Construction.circleScalar σ H K c ψ) ∧
      (∀ a : Oscillator.Construction.CircleExtension σ H K c ψ,
        Oscillator.Construction.circleProjection σ H K c ψ a = 1 ↔
          ∃ z : Circle, Oscillator.Construction.circleScalar σ H K c ψ z = a) ∧
      ∃ splitting : (DualPair.Construction.unitaryGroup σ H × DualPair.Construction.unitaryGroup σ K) →ₜ* Oscillator.Construction.CircleExtension σ H K c ψ,
        ∀ g, Oscillator.Construction.circleProjection σ H K c ψ (splitting g) = DualPair.Construction.continuousDualPairAction σ H K g := by
  obtain ⟨hframe, hreal⟩ := oscillator_realization hF hEmbedding hQuadratic σ m n H K
    hHermitian hSkewHermitian hHNondegenerate hKNondegenerate ψ hc hu hn
  refine ⟨hframe, fun c => ?_⟩
  obtain ⟨ht, hp, hs, hi, hk⟩ := hreal c
  refine ⟨ht, hp, hs, hi, hk, ?_⟩
  have hH : DualPair.Construction.adjointMatrix σ H = H := by
    ext i j
    exact (hHermitian j i).symm
  have hK : DualPair.Construction.adjointMatrix σ K = -K := by
    ext i j
    change σ (K j i) = -K i j
    rw [hSkewHermitian j i, neg_neg]
  exact UltraFactorSplittings.Construction.ultra_dual_pair_splitting σ H K c hF hE hEmbedding hQuadratic hConjugation
    ψ hc hu hn characters hH hK hHNondegenerate hKNondegenerate

theorem local_unitary_dual_pair_splitting
    (F E : Type)
    [NormedField F] [NormedField E] [Algebra F E]
    [CompleteSpace F] [LocallyCompactSpace F] [CharZero F]
    [CompleteSpace E] [LocallyCompactSpace E]
    [FiniteDimensional F E]
    [MeasurableSpace F] [BorelSpace F]
    (hF : ¬ DiscreteTopology F)
    (hE : ¬ DiscreteTopology E)
    (hEmbedding : Continuous (algebraMap F E))
    (hQuadratic : Module.finrank F E = 2)
    (σ : E ≃ₐ[F] E)
    (hConjugation : ∃ z : E, σ z ≠ z)
    (m n : ℕ)
    (H : Matrix (Fin m) (Fin m) E)
    (K : Matrix (Fin n) (Fin n) E)
    (hHermitian : ∀ i j, H j i = σ (H i j))
    (hSkewHermitian : ∀ i j, K j i = -σ (K i j))
    (hHNondegenerate : H.det ≠ 0)
    (hKNondegenerate : K.det ≠ 0)
    (ψ : AddChar F ℂ)
    (hψContinuous : Continuous (fun x : F => ψ x))
    (hψUnitary : ∀ x : F, ‖ψ x‖ = 1)
    (hψNontrivial : ∃ x : F, ψ x ≠ 1)
    (characters : Characters.Construction.SplittingCharacters F E m n) :
    Nonempty (Oscillator.Construction.SymplecticFrame σ H K) ∧
    ∀ c : Oscillator.Construction.SymplecticFrame σ H K,
      IsTopologicalGroup (Oscillator.Construction.CircleExtension σ H K c ψ) ∧
      Function.Surjective (Oscillator.Construction.circleProjection σ H K c ψ) ∧
      Continuous (Oscillator.Construction.circleScalar σ H K c ψ) ∧
      Function.Injective (Oscillator.Construction.circleScalar σ H K c ψ) ∧
      (∀ a : Oscillator.Construction.CircleExtension σ H K c ψ,
        Oscillator.Construction.circleProjection σ H K c ψ a = 1 ↔
          ∃ z : Circle, Oscillator.Construction.circleScalar σ H K c ψ z = a) ∧
      ∃ splitting : (DualPair.Construction.unitaryGroup σ H × DualPair.Construction.unitaryGroup σ K) →ₜ*
          Oscillator.Construction.CircleExtension σ H K c ψ,
        ∀ g : DualPair.Construction.unitaryGroup σ H × DualPair.Construction.unitaryGroup σ K,
          Oscillator.Construction.circleProjection σ H K c ψ (splitting g) =
            DualPair.Construction.continuousDualPairAction σ H K g := by
  obtain ⟨hframe, hreal⟩ := oscillator_realization hF hEmbedding hQuadratic σ m n H K
    hHermitian hSkewHermitian hHNondegenerate hKNondegenerate ψ hψContinuous hψUnitary hψNontrivial
  refine ⟨hframe, fun c => ?_⟩
  obtain ⟨ht, hp, hs, hi, hk⟩ := hreal c
  refine ⟨ht, hp, hs, hi, hk, ?_⟩
  have hH : DualPair.Construction.adjointMatrix σ H = H := by
    ext i j
    exact (hHermitian j i).symm
  have hK : DualPair.Construction.adjointMatrix σ K = -K := by
    ext i j
    change σ (K j i) = -K i j
    rw [hSkewHermitian j i, neg_neg]
  by_cases h : ∀ k : ℕ, ‖(k : F)‖ ≤ 1
  · let : IsUltrametricDist F :=
      IsUltrametricDist.isUltrametricDist_of_forall_norm_natCast_le_one h
    exact UltraFactorSplittings.Construction.ultra_dual_pair_splitting σ H K c hF hE hEmbedding hQuadratic hConjugation
      ψ hψContinuous hψUnitary hψNontrivial characters hH hK hHNondegenerate hKNondegenerate
  · obtain ⟨e, he, hei⟩ := ArchimedeanBase.Construction.real_equiv_of_unbounded_with_quadratic_extension h hQuadratic
    exact Archimedean.Construction.archimedean_dual_pair_splitting σ H K c hF hE hEmbedding hQuadratic hConjugation
      ψ hψContinuous hψUnitary hψNontrivial characters hH hK hHNondegenerate hKNondegenerate e he hei

end

end OAI.RepresentationTheory.Weil.UnitarySplitting.DualPairSplitting.Construction

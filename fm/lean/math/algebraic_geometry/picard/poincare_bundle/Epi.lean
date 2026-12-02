import algebraic_geometry.picard.poincare_bundle.AbelianGeometricIntegrality
import algebraic_geometry.picard.poincare_bundle.canonical.WeilAmpleProductLine
import algebraic_geometry.picard.poincare_bundle.canonical.WeilPolarizationDescent
import algebraic_geometry.picard.poincare_bundle.canonical.WeilPositiveDescent
import algebraic_geometry.picard.poincare_bundle.CubicalInducingPointClasses
import algebraic_geometry.picard.poincare_bundle.CubicalInducingProducts
import algebraic_geometry.picard.poincare_bundle.FaithfulFactorDescent
import algebraic_geometry.picard.poincare_bundle.FiberFormulaRecovery
import algebraic_geometry.picard.poincare_bundle.field.DualComplement
import algebraic_geometry.picard.poincare_bundle.field.DualGroupHom
import algebraic_geometry.picard.poincare_bundle.field.DualScalar
import algebraic_geometry.picard.poincare_bundle.field.Extension
import algebraic_geometry.picard.poincare_bundle.field.GroupRigidity
import algebraic_geometry.picard.poincare_bundle.field.ProductBaseChange
import algebraic_geometry.picard.poincare_bundle.field.QuotientScalarCovers
import algebraic_geometry.picard.poincare_bundle.GeneralFieldHomDescent
import algebraic_geometry.picard.poincare_bundle.GeneralFieldPolarizationDescent
import algebraic_geometry.picard.poincare_bundle.geometric.PolarizationComparison
import algebraic_geometry.picard.poincare_bundle.geometric.WeilIsotropy
import algebraic_geometry.picard.poincare_bundle.GroundFormulaGeometricPositivity
import algebraic_geometry.picard.poincare_bundle.InducingClass
import algebraic_geometry.picard.poincare_bundle.InducingNormalization
import algebraic_geometry.picard.poincare_bundle.InducingPullback
import algebraic_geometry.picard.poincare_bundle.InducingMap
import algebraic_geometry.picard.poincare_bundle.InducingPicardPullback
import algebraic_geometry.picard.poincare_bundle.kernel.ContainmentBaseChange
import algebraic_geometry.picard.poincare_bundle.MonoidalHomReflection
import algebraic_geometry.picard.poincare_bundle.MonoidalScalarPreservation
import algebraic_geometry.picard.poincare_bundle.PolarizationTypeDescent
import algebraic_geometry.picard.poincare_bundle.PositiveFormulaAffineSquare
import algebraic_geometry.picard.poincare_bundle.RepresentedDualBaseChange
import algebraic_geometry.picard.poincare_bundle.scalar.FactorDescent
import algebraic_geometry.picard.poincare_bundle.UniversalKernelFrameEvaluation
import algebraic_geometry.picard.poincare_bundle.IntersectionObstructionValues
import algebraic_geometry.picard.poincare_bundle.KernelFrameSymmetryValue
import algebraic_geometry.picard.poincare_bundle.SecondKernelFrameEvaluation
import algebraic_geometry.picard.poincare_bundle.canonical.GlobalKernelIsotropy
import algebraic_geometry.picard.poincare_bundle.canonical.IsotropicLineDescent
import algebraic_geometry.picard.poincare_bundle.reference.IsotropicLineDescent
import algebraic_geometry.picard.poincare_bundle.InducingLineFormulaTransport
import algebraic_geometry.picard.poincare_bundle.reference.IsotropicAmpleDescent
import algebraic_geometry.picard.poincare_bundle.PolarizedAmpleLineDescent
import algebraic_geometry.picard.poincare_bundle.canonical.WeilAmpleLineDescent
import algebraic_geometry.picard.poincare_bundle.finite.AlgebraCharacter
import algebraic_geometry.picard.poincare_bundle.finite.CoalgebraGroupLike
import algebraic_geometry.picard.poincare_bundle.MultiplicationSquareProducts
import algebraic_geometry.picard.poincare_bundle.pulled.KernelUnitValues
import algebraic_geometry.picard.poincare_bundle.pulled.UnitContraction
import algebraic_geometry.picard.poincare_bundle.scalar.KernelUnitValues
import algebraic_geometry.picard.poincare_bundle.pulled.VerticalUnitDescent
import algebraic_geometry.picard.poincare_bundle.scalar.IntrinsicLineDescent
import algebraic_geometry.picard.poincare_bundle.scalar.IntrinsicComparison
import algebraic_geometry.picard.poincare_bundle.vertical.ParameterTranslations
import algebraic_geometry.picard.poincare_bundle.vertical.ParameterIntrinsicDescent
import algebraic_geometry.picard.poincare_bundle.intrinsic.DescentOverTests
import algebraic_geometry.picard.poincare_bundle.intrinsic.DescentIso
import algebraic_geometry.picard.poincare_bundle.pulled.FiberIsoNaturality
import algebraic_geometry.picard.poincare_bundle.ParameterIntrinsicCompatibility
import algebraic_geometry.picard.poincare_bundle.intrinsic.TranslationTests
import algebraic_geometry.picard.poincare_bundle.ParameterIntrinsicIso
import algebraic_geometry.picard.poincare_bundle.intrinsic.CanonicalCompatibility
import algebraic_geometry.picard.poincare_bundle.ordinary.DescentIso
import algebraic_geometry.picard.poincare_bundle.ordinary.KernelPairCompatibility
import algebraic_geometry.picard.poincare_bundle.intrinsic.LineRecovery
import algebraic_geometry.picard.poincare_bundle.SquareIntrinsicFiberFormula
import algebraic_geometry.picard.poincare_bundle.scalar.DescentRecovery
import algebraic_geometry.picard.poincare_bundle.SquareIntrinsicBaseFormula
import algebraic_geometry.picard.poincare_bundle.ParameterSquareData
import algebraic_geometry.picard.poincare_bundle.ParameterSquarePointFormula
import algebraic_geometry.picard.poincare_bundle.ParameterSquareIntrinsic
import algebraic_geometry.picard.poincare_bundle.ParameterSquareDescent
import algebraic_geometry.picard.poincare_bundle.finite.WeightCharacter
import algebraic_geometry.picard.poincare_bundle.ParameterLineRecovery
import algebraic_geometry.picard.poincare_bundle.scalar.ParameterRecovery
import algebraic_geometry.picard.poincare_bundle.CharacterFamilySquare
import algebraic_geometry.picard.poincare_bundle.CharacterFamilyLine
import algebraic_geometry.picard.poincare_bundle.recovered.IntrinsicScalars
import algebraic_geometry.picard.poincare_bundle.recovered.KernelPairingCharacter
import algebraic_geometry.picard.poincare_bundle.CharacterFamilyFrames
import algebraic_geometry.picard.poincare_bundle.poincare.IntrinsicPairing
import algebraic_geometry.picard.poincare_bundle.poincare.PointNormalization
import algebraic_geometry.picard.poincare_bundle.CharacterComparison
import algebraic_geometry.picard.poincare_bundle.CharacterScalars
import algebraic_geometry.picard.poincare_bundle.CharacterFamilyScalars
import algebraic_geometry.picard.poincare_bundle.ParameterCharacterValues
import algebraic_geometry.picard.poincare_bundle.CharacterFamilyEvaluation
import algebraic_geometry.picard.poincare_bundle.poincare.CharacterEvaluation
import algebraic_geometry.picard.poincare_bundle.WeilCharacterTransport
import algebraic_geometry.picard.poincare_bundle.WeilIntrinsicCharacter
import algebraic_geometry.picard.poincare_bundle.CartierTorsionRepresentative
import algebraic_geometry.picard.poincare_bundle.poincare.PointComposition
import algebraic_geometry.picard.poincare_bundle.poincare.TorsionCharacter
import algebraic_geometry.picard.poincare_bundle.canonical.ScalarLineIso
import algebraic_geometry.picard.poincare_bundle.poincare.KernelPointPairing
import algebraic_geometry.picard.poincare_bundle.intrinsic.KernelTranslation
import algebraic_geometry.picard.poincare_bundle.CartierKernelPairingComparison
import algebraic_geometry.picard.poincare_bundle.CartierSheafPoint
import algebraic_geometry.picard.poincare_bundle.CharacterSectionEvaluation
import algebraic_geometry.picard.poincare_bundle.WeilTorsionCharacter
import algebraic_geometry.picard.poincare_bundle.WeilUnitDetection
import algebraic_geometry.picard.poincare_bundle.WeilKernelPairingComparison
import algebraic_geometry.picard.poincare_bundle.canonical.DualDataEquality
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.Algebra.Group.Subgroup.Basic
import algebraic_geometry.picard.poincare_bundle.line.Bundles
import algebraic_geometry.picard.poincare_bundle.affine.Descent
import algebraic_geometry.picard.poincare_bundle.TildePullback
import algebraic_geometry.picard.poincare_bundle.QuasiCoherent
import algebraic_geometry.picard.poincare_bundle.affine.Classification
import algebraic_geometry.picard.poincare_bundle.geometric.AffineDescent
import algebraic_geometry.picard.poincare_bundle.kernel.Scheme
import algebraic_geometry.picard.poincare_bundle.BeckDescent
import algebraic_geometry.picard.poincare_bundle.ModuleLocality
import algebraic_geometry.picard.poincare_bundle.open.BaseChange
import algebraic_geometry.picard.poincare_bundle.open.Descent
import algebraic_geometry.picard.poincare_bundle.InvariantRestriction
import algebraic_geometry.picard.poincare_bundle.affine.QuasiCoherent
import algebraic_geometry.picard.poincare_bundle.affine.Invariant
import algebraic_geometry.picard.poincare_bundle.GlobalLineDescent
import algebraic_geometry.picard.poincare_bundle.line.DescentUniqueness
import algebraic_geometry.picard.poincare_bundle.kernel.Splitting
import algebraic_geometry.picard.poincare_bundle.DualMaps
import algebraic_geometry.picard.poincare_bundle.Origin
import algebraic_geometry.picard.poincare_bundle.kernel.Pair
import algebraic_geometry.picard.poincare_bundle.ModuleBaseChangeFunctor
import algebraic_geometry.picard.poincare_bundle.ModuleBaseChangeMate
import algebraic_geometry.picard.poincare_bundle.ModuleDescentBaseChange
import algebraic_geometry.picard.poincare_bundle.SwitchLineDescent
import algebraic_geometry.picard.poincare_bundle.cech.Switch
import algebraic_geometry.picard.poincare_bundle.cech.Diagonal
import algebraic_geometry.picard.poincare_bundle.cech.Symmetry
import algebraic_geometry.picard.poincare_bundle.cech.ModelLinearity
import algebraic_geometry.picard.poincare_bundle.cech.TripleExtension
import algebraic_geometry.picard.poincare_bundle.ExtensionComposition
import algebraic_geometry.picard.poincare_bundle.cech.FlatCoordinates
import algebraic_geometry.picard.poincare_bundle.cech.Permutations
import algebraic_geometry.picard.poincare_bundle.EffectiveCechDescent
import algebraic_geometry.picard.poincare_bundle.geometric.KernelLinearization
import algebraic_geometry.picard.poincare_bundle.affine.SectionsPullback
import algebraic_geometry.picard.poincare_bundle.affine.PushforwardSections
import algebraic_geometry.picard.poincare_bundle.TildeMate
import algebraic_geometry.picard.poincare_bundle.affine.Composition
import algebraic_geometry.picard.poincare_bundle.geometric.CocycleDescent
import algebraic_geometry.picard.poincare_bundle.intrinsic.CechCocycle
import algebraic_geometry.picard.poincare_bundle.affine.CechCoordinates
import algebraic_geometry.picard.poincare_bundle.affine.IntrinsicComparison
import algebraic_geometry.picard.poincare_bundle.kernel.UnderlyingDescent
import algebraic_geometry.picard.poincare_bundle.kernel.AffineCharts
import algebraic_geometry.picard.poincare_bundle.cech.InvariantUniversal
import algebraic_geometry.picard.poincare_bundle.cech.CoalgebraMorphisms
import algebraic_geometry.picard.poincare_bundle.cech.DescentRecovery
import algebraic_geometry.picard.poincare_bundle.geometric.CechRecovery
import algebraic_geometry.picard.poincare_bundle.affine.CechInvariantQuasiCoherent
import algebraic_geometry.picard.poincare_bundle.GluingReflection
import algebraic_geometry.picard.poincare_bundle.cech.MorphismDescent
import algebraic_geometry.picard.poincare_bundle.affine.Factorization
import algebraic_geometry.picard.poincare_bundle.affine.CechEffectivity
import algebraic_geometry.picard.poincare_bundle.affine.CechPullback
import algebraic_geometry.picard.poincare_bundle.EqualizerTargetChange
import algebraic_geometry.picard.poincare_bundle.cech.OverlapExtension
import algebraic_geometry.picard.poincare_bundle.geometric.OverlapInvariant
import algebraic_geometry.picard.poincare_bundle.ordinary.AffineEffectivity
import algebraic_geometry.picard.poincare_bundle.open.CechInvariant
import algebraic_geometry.picard.poincare_bundle.open.SquareNormalization
import algebraic_geometry.picard.poincare_bundle.cech.InvariantObjectChange
import algebraic_geometry.picard.poincare_bundle.ordinary.LineDescentUniqueness
import algebraic_geometry.picard.poincare_bundle.kernel.GlobalLineDescent
import algebraic_geometry.picard.poincare_bundle.tensor.LinePullback
import algebraic_geometry.picard.poincare_bundle.bilinear.ContractionPullback
import algebraic_geometry.picard.poincare_bundle.bilinear.GlobalDescent
import algebraic_geometry.picard.poincare_bundle.SplitMultiplicativeLineDescent
import algebraic_geometry.picard.poincare_bundle.biextension.Square
import algebraic_geometry.picard.poincare_bundle.biextension.PairingBilinear
import algebraic_geometry.picard.poincare_bundle.biextension.AxisData
import algebraic_geometry.picard.poincare_bundle.RectangularLineDescent
import algebraic_geometry.picard.poincare_bundle.isotropic.BiextensionLineDescent
import algebraic_geometry.picard.poincare_bundle.ConcreteKernelPairing
import algebraic_geometry.picard.poincare_bundle.canonical.BiextensionAxes
import algebraic_geometry.picard.poincare_bundle.poincare.TorsionKernelFrame
import algebraic_geometry.picard.poincare_bundle.canonical_poincare.Obstruction
import algebraic_geometry.picard.poincare_bundle.kernel.FramesFromGlobal
import algebraic_geometry.picard.poincare_bundle.FiberFrameProducts
import algebraic_geometry.picard.poincare_bundle.FiberBilinearComposition
import algebraic_geometry.picard.poincare_bundle.pulled.LineBilinear
import algebraic_geometry.picard.poincare_bundle.bilinear.AlgebraTransport
import algebraic_geometry.picard.poincare_bundle.pulled.KernelFrames
import algebraic_geometry.picard.poincare_bundle.kernel.FramesPullback
import algebraic_geometry.picard.poincare_bundle.canonical_poincare.LineDescent
import algebraic_geometry.picard.poincare_bundle.TorsionPairing
import algebraic_geometry.picard.poincare_bundle.poincare.CentralFrames
import algebraic_geometry.picard.poincare_bundle.kernel.ProductEquivariance
import algebraic_geometry.picard.poincare_bundle.TransverseProductEquivariance
import algebraic_geometry.picard.poincare_bundle.bilinear.DescentRecovery
import algebraic_geometry.picard.poincare_bundle.product.GlobalDescent
import algebraic_geometry.picard.poincare_bundle.geometric.RecoveredFibers
import algebraic_geometry.picard.poincare_bundle.bilinear.RecoveryCompatibility
import algebraic_geometry.picard.poincare_bundle.QuotientBilinearEquivariance
import algebraic_geometry.picard.poincare_bundle.canonical_poincare.FiberProduct
import algebraic_geometry.picard.poincare_bundle.product.SquareRecoveryFormula
import algebraic_geometry.picard.poincare_bundle.canonical_poincare.VerticalFibers
import algebraic_geometry.picard.poincare_bundle.EquivariantGlobalProductRecovery
import algebraic_geometry.picard.poincare_bundle.EquivariantVerticalProductRecovery
import algebraic_geometry.picard.poincare_bundle.recovered.ProductBilinear
import algebraic_geometry.picard.poincare_bundle.bilinear.PullbackFaithful
import algebraic_geometry.picard.poincare_bundle.recovered.MorphismDescent
import algebraic_geometry.picard.poincare_bundle.neutral.AxisTransport
import algebraic_geometry.picard.poincare_bundle.canonical_poincare.NeutralFibers
import algebraic_geometry.picard.poincare_bundle.canonical_poincare.SecondUnitFrame
import algebraic_geometry.picard.poincare_bundle.canonical_poincare.Homomorphism
import algebraic_geometry.picard.poincare_bundle.canonical_poincare.PoincarePullback
import algebraic_geometry.picard.poincare_bundle.biextension.PowerClasses
import algebraic_geometry.picard.poincare_bundle.canonical_poincare.Uniqueness
import algebraic_geometry.picard.poincare_bundle.ComplementaryIsogeny
import algebraic_geometry.picard.poincare_bundle.CoprimeOrthogonalProduct
import algebraic_geometry.picard.poincare_bundle.CoprimeOrthogonalRepresented
import algebraic_geometry.picard.poincare_bundle.CoprimePairing
import algebraic_geometry.picard.poincare_bundle.DescendedIsogeny
import algebraic_geometry.picard.poincare_bundle.DescendedScalarComplement
import algebraic_geometry.picard.poincare_bundle.DualMapCongruence
import algebraic_geometry.picard.poincare_bundle.EffectiveOverQuotient
import algebraic_geometry.picard.poincare_bundle.finite.DualPullback
import algebraic_geometry.picard.poincare_bundle.HomogeneousComparison
import algebraic_geometry.picard.poincare_bundle.line.Comparison
import algebraic_geometry.picard.poincare_bundle.DualHomomorphism
import algebraic_geometry.picard.poincare_bundle.FamilyIdentity
import algebraic_geometry.picard.poincare_bundle.PullbackInjective
import algebraic_geometry.picard.poincare_bundle.TensorPullback
import algebraic_geometry.picard.poincare_bundle.poincare.ScalarClasses
import algebraic_geometry.picard.poincare_bundle.PositiveMultiple
import algebraic_geometry.picard.poincare_bundle.PositiveScalar
import algebraic_geometry.picard.poincare_bundle.product.KernelQuotient
import algebraic_geometry.picard.poincare_bundle.product.Noetherian
import algebraic_geometry.picard.poincare_bundle.RelativeComparison
import algebraic_geometry.picard.poincare_bundle.scalar.Complement
import algebraic_geometry.picard.poincare_bundle.scalar.PullbackCancellation
import algebraic_geometry.picard.poincare_bundle.SharedDualComplement
import algebraic_geometry.picard.poincare_bundle.SharedRepresentation
import algebraic_geometry.picard.poincare_bundle.SharedTorsionHomomorphism
import algebraic_geometry.picard.poincare_bundle.SharedTorsionIsogeny
import algebraic_geometry.picard.poincare_bundle.TorsionHomomorphism
import algebraic_geometry.picard.poincare_bundle.affine.FamilyFrameUniqueness
import algebraic_geometry.picard.poincare_bundle.canonical.PairingValues
import algebraic_geometry.picard.poincare_bundle.canonical_poincare.FamilyIso
import algebraic_geometry.picard.poincare_bundle.CoprimeKernelEmbedding
import algebraic_geometry.picard.poincare_bundle.DiagonalLineAmpleness
import algebraic_geometry.picard.poincare_bundle.DiagonalLineClass
import algebraic_geometry.picard.poincare_bundle.DiagonalRecovery
import algebraic_geometry.picard.poincare_bundle.FamilyZeroRestriction
import algebraic_geometry.picard.poincare_bundle.kernel.Orthogonal
import algebraic_geometry.picard.poincare_bundle.HomogeneousSectionEquality
import algebraic_geometry.picard.poincare_bundle.kernel_frame.Global
import algebraic_geometry.picard.poincare_bundle.kernel_frame.Rigidity
import algebraic_geometry.picard.poincare_bundle.kernel.ParameterSquare
import algebraic_geometry.picard.poincare_bundle.kernel.PreimageQuotient
import algebraic_geometry.picard.poincare_bundle.kernel.SplitInclusions
import algebraic_geometry.picard.poincare_bundle.NormalizedKernelFrame
import algebraic_geometry.picard.poincare_bundle.NormalizedComparison
import algebraic_geometry.picard.poincare_bundle.NormalizedPositiveFormula
import algebraic_geometry.picard.poincare_bundle.PairingIsoTransport
import algebraic_geometry.picard.poincare_bundle.poincare.FamilyKernel
import algebraic_geometry.picard.poincare_bundle.poincare.FamilyNormalization
import algebraic_geometry.picard.poincare_bundle.poincare.LineClasses
import algebraic_geometry.picard.poincare_bundle.product.PairingValues
import algebraic_geometry.picard.poincare_bundle.PullSectionEquality
import algebraic_geometry.picard.poincare_bundle.pulled.DiagonalPositivity
import algebraic_geometry.picard.poincare_bundle.RepresentedFamilyIsomorphism
import algebraic_geometry.picard.poincare_bundle.SecondUnitRecovery
import algebraic_geometry.picard.poincare_bundle.SplitKernelPairing
import algebraic_geometry.picard.poincare_bundle.tensor.ClassComparison
import algebraic_geometry.picard.poincare_bundle.MultiplicationPullbackSquare
import algebraic_geometry.picard.poincare_bundle.kernel_frame.CoordinateMap
import algebraic_geometry.picard.poincare_bundle.kernel_frame.FixedMap
import algebraic_geometry.picard.poincare_bundle.kernel_frame.PullbackSquare
import algebraic_geometry.picard.poincare_bundle.kernel_frame.CoordinateTransverse
import algebraic_geometry.picard.poincare_bundle.MultiplicationRestrictionCommutes
import algebraic_geometry.picard.poincare_bundle.kernel_frame.SquareTransverse
import algebraic_geometry.picard.poincare_bundle.IdentityKernelFrames
import algebraic_geometry.picard.poincare_bundle.kernel.FramesSubgroup
import algebraic_geometry.picard.poincare_bundle.kernel_frame.SquareValues
import algebraic_geometry.picard.poincare_bundle.pulled.KernelFrameIsotropy
import algebraic_geometry.picard.poincare_bundle.vertical.KernelFrameRigidity
import algebraic_geometry.picard.poincare_bundle.IsomorphicKernelFrames
import algebraic_geometry.picard.poincare_bundle.biextension.OriginNormalization
import algebraic_geometry.picard.poincare_bundle.TransverseKernelOriginUnits
import algebraic_geometry.picard.poincare_bundle.ExchangedKernelFrames
import algebraic_geometry.picard.poincare_bundle.IsomorphicBiextensionIsotropy
import algebraic_geometry.picard.poincare_bundle.symmetric.KernelIsotropy
import algebraic_geometry.picard.poincare_bundle.recovered.KernelIsotropy
import algebraic_geometry.picard.poincare_bundle.MixedCanonicalKernelPairing
import algebraic_geometry.picard.poincare_bundle.poincare.KernelOrthogonal
import algebraic_geometry.picard.poincare_bundle.PullbackKernelContainment
import algebraic_geometry.picard.poincare_bundle.EffectiveQuotientFactor
import algebraic_geometry.picard.poincare_bundle.kernel.DecompositionQuotient
import algebraic_geometry.picard.poincare_bundle.OrthogonalKernelDecomposition
import algebraic_geometry.picard.poincare_bundle.CoprimeDescendedKernelIso
import algebraic_geometry.picard.poincare_bundle.OrthogonalKernelImageChange
import algebraic_geometry.picard.poincare_bundle.poincare.CoprimeKernelIso
import algebraic_geometry.picard.poincare_bundle.kernel.Degree
import algebraic_geometry.picard.poincare_bundle.kernel.TypeTransport
import algebraic_geometry.picard.poincare_bundle.poincare.TypeDescent
import algebraic_geometry.picard.poincare_bundle.canonical_poincare.FamilyRecovery
import algebraic_geometry.picard.poincare_bundle.SharedTorsionKernelIso
import algebraic_geometry.picard.poincare_bundle.SharedTorsionType
import algebraic_geometry.picard.poincare_bundle.TypedKernelAnnihilator
import algebraic_geometry.picard.poincare_bundle.SharedTorsionTypedIsogeny
import algebraic_geometry.picard.poincare_bundle.FramedDescentPairing
import algebraic_geometry.picard.poincare_bundle.TransverseCharacterRatio
import algebraic_geometry.picard.poincare_bundle.vertical.KernelDescent
import algebraic_geometry.picard.poincare_bundle.vertical.DescentTranslation
import algebraic_geometry.picard.poincare_bundle.poincare.ScalarLineIso
import algebraic_geometry.picard.poincare_bundle.reference.PositiveFormula
import algebraic_geometry.picard.poincare_bundle.reference.Symmetry
import algebraic_geometry.picard.poincare_bundle.reference.PairingIndependence
import algebraic_geometry.picard.poincare_bundle.reference.TypedDescent
import algebraic_geometry.picard.poincare_bundle.PolarizationTorsionPairing
import algebraic_geometry.picard.poincare_bundle.PolarizedTypedDescent
import algebraic_geometry.picard.poincare_bundle.FramedDescentIso
import algebraic_geometry.picard.poincare_bundle.IsomorphicCoordinateTransport
import algebraic_geometry.picard.poincare_bundle.IsomorphicVerticalDescent
import algebraic_geometry.picard.poincare_bundle.vertical.ParameterKernelFrames
import algebraic_geometry.picard.poincare_bundle.vertical.ParameterProducts
import algebraic_geometry.picard.poincare_bundle.GlobalVerticalDescentCharacter
import algebraic_geometry.picard.poincare_bundle.kernel.GlobalFrameEvaluation
import algebraic_geometry.picard.poincare_bundle.kernel.GlobalFrameProducts
import algebraic_geometry.picard.poincare_bundle.kernel.GlobalDescentCharacter
import algebraic_geometry.picard.poincare_bundle.pulled.MultiplicationUnits
import algebraic_geometry.picard.poincare_bundle.poincare.ScalarProductIso
import algebraic_geometry.picard.poincare_bundle.kernel_frame.Ext
import algebraic_geometry.picard.poincare_bundle.IsomorphicVerticalCharacter
import algebraic_geometry.picard.poincare_bundle.scalar.PullbackKernelFrames
import algebraic_geometry.picard.poincare_bundle.intrinsic.PullbackLineDescent
import algebraic_geometry.picard.poincare_bundle.affine.CocyclePoints
import algebraic_geometry.picard.poincare_bundle.affine.CocycleUniversalMaps
import algebraic_geometry.picard.poincare_bundle.AlgebraCocycleAssociativity
import algebraic_geometry.picard.poincare_bundle.AlgebraCocycleNormalization
import algebraic_geometry.picard.poincare_bundle.AlgebraCocycleSplitting
import algebraic_geometry.picard.poincare_bundle.AssociativeFrameCocycle
import algebraic_geometry.picard.poincare_bundle.bilinear.SectionFrames
import algebraic_geometry.picard.poincare_bundle.bilinear.UnitSections
import algebraic_geometry.picard.poincare_bundle.canonical.BundledDual
import algebraic_geometry.picard.poincare_bundle.canonical.WeilData
import algebraic_geometry.picard.poincare_bundle.canonical.WeilPolarizedDescent
import algebraic_geometry.picard.poincare_bundle.CoalgebraTensorMaps
import algebraic_geometry.picard.poincare_bundle.CocycleComultiplication
import algebraic_geometry.picard.poincare_bundle.CocyclePointEvaluation
import algebraic_geometry.picard.poincare_bundle.CocycleSchemeEquation
import algebraic_geometry.picard.poincare_bundle.CocycleSchemeSolution
import algebraic_geometry.picard.poincare_bundle.finite.AffineLineFrame
import algebraic_geometry.picard.poincare_bundle.finite.AffineLineSections
import algebraic_geometry.picard.poincare_bundle.finite.CocycleSchemeValues
import algebraic_geometry.picard.poincare_bundle.finite.MultiplicativeLineSplitting
import algebraic_geometry.picard.poincare_bundle.finite.NormalizedLineFrame
import algebraic_geometry.picard.poincare_bundle.finite.SymmetricCocycle
import algebraic_geometry.picard.poincare_bundle.GivenDualGroupCompatibility
import algebraic_geometry.picard.poincare_bundle.GlobalNormalizedLineFrame
import algebraic_geometry.picard.poincare_bundle.line.NaturalSchemeCocycle
import algebraic_geometry.picard.poincare_bundle.MultiplicativeFrameCoefficients
import algebraic_geometry.picard.poincare_bundle.MultiplicativeFrameCorrection
import algebraic_geometry.picard.poincare_bundle.MultiplicativeLineCocycle
import algebraic_geometry.picard.poincare_bundle.MultiplicativeSectionFrames
import algebraic_geometry.picard.poincare_bundle.NaturalAlgebraCocycle
import algebraic_geometry.picard.poincare_bundle.NaturalProductFrames
import algebraic_geometry.picard.poincare_bundle.NaturalSchemeCocycle
import algebraic_geometry.picard.poincare_bundle.reference.StandardWeilValue
import algebraic_geometry.picard.poincare_bundle.reference.Torsion
import algebraic_geometry.picard.poincare_bundle.reference.WeilPairing
import algebraic_geometry.picard.poincare_bundle.RescaledFiberFrameNaturality
import algebraic_geometry.picard.poincare_bundle.RescaledLineFrames
import algebraic_geometry.picard.poincare_bundle.SchemeCocycleCoordinates
import algebraic_geometry.picard.poincare_bundle.SchemeCocycleRecovery
import algebraic_geometry.picard.poincare_bundle.SchemeCocycleSplitting
import algebraic_geometry.picard.poincare_bundle.StandardWeilPolarizedDescent
import algebraic_geometry.picard.poincare_bundle.StandardWeilTypedDescent
import algebraic_geometry.picard.poincare_bundle.symmetric.CocycleCoalgebra
import algebraic_geometry.picard.poincare_bundle.TorsionPairingApply
import algebraic_geometry.picard.poincare_bundle.TwistedGroupLikeUnit
import algebraic_geometry.picard.poincare_bundle.UniversalCocycleProduct
import algebraic_geometry.picard.poincare_bundle.WeilCanonicalTorsionPairing
import algebraic_geometry.picard.poincare_bundle.finite.GroupLineFrame
import algebraic_geometry.picard.poincare_bundle.SchemeCocycleTransport
import algebraic_geometry.picard.poincare_bundle.finite.GroupCocycleSplitting
import algebraic_geometry.picard.poincare_bundle.finite.GroupMultiplicativeSplitting
import algebraic_geometry.picard.poincare_bundle.TripleTensorPowerIso
import algebraic_geometry.picard.poincare_bundle.PositiveFormulaPowers
import algebraic_geometry.picard.poincare_bundle.poincare.PowerLineIso
import algebraic_geometry.picard.poincare_bundle.PositiveFormulaIsomorphism
import algebraic_geometry.picard.poincare_bundle.PositivePoincareMultiple
import algebraic_geometry.picard.poincare_bundle.FramedFormulaPullback
import algebraic_geometry.picard.poincare_bundle.kernel.LineTransport
import algebraic_geometry.picard.poincare_bundle.finite.KernelLineTransport
import algebraic_geometry.picard.poincare_bundle.SectionNormalizedTransport
import algebraic_geometry.picard.poincare_bundle.NormalizedKernelTranslation
import algebraic_geometry.picard.poincare_bundle.line.AutomorphismUnits
import algebraic_geometry.picard.poincare_bundle.ProperProductLineUnits
import algebraic_geometry.picard.poincare_bundle.line.IsoRatios
import algebraic_geometry.picard.poincare_bundle.ProperProductUnitNaturality
import algebraic_geometry.picard.poincare_bundle.IsomorphismDefectCocycle
import algebraic_geometry.picard.poincare_bundle.subgroup.TranslationFibers
import algebraic_geometry.picard.poincare_bundle.FiberIsomorphismRatios
import algebraic_geometry.picard.poincare_bundle.subgroup.TranslationDefect
import algebraic_geometry.picard.poincare_bundle.subgroup.ProductDefect
import algebraic_geometry.picard.poincare_bundle.subgroup.DefectParameters
import algebraic_geometry.picard.poincare_bundle.subgroup.DefectCoordinates
import algebraic_geometry.picard.poincare_bundle.subgroup.DefectCocycle
import algebraic_geometry.picard.poincare_bundle.NormalizedTranslationUnit
import algebraic_geometry.picard.poincare_bundle.subgroup.TransportUnit
import algebraic_geometry.picard.poincare_bundle.NormalizedDefectUnitLaws
import algebraic_geometry.picard.poincare_bundle.ScaledLineIsomorphisms
import algebraic_geometry.picard.poincare_bundle.ScaledFiberIsomorphisms
import algebraic_geometry.picard.poincare_bundle.symmetric.TranslationCocycle
import algebraic_geometry.picard.poincare_bundle.CorrectedSubgroupTransport
import algebraic_geometry.picard.poincare_bundle.symmetric.KernelLinearization
import algebraic_geometry.picard.poincare_bundle.kernel.TransportLineDescent
import algebraic_geometry.picard.poincare_bundle.symmetric.KernelLineDescent
import algebraic_geometry.picard.poincare_bundle.TransportDefectComparison
import algebraic_geometry.picard.poincare_bundle.subgroup.TranslationRatio
import algebraic_geometry.picard.poincare_bundle.TranslationDefectChange
import algebraic_geometry.picard.poincare_bundle.TranslationSymmetryIndependence
import algebraic_geometry.picard.poincare_bundle.kernel.TranslationSymmetricDescent
import algebraic_geometry.picard.poincare_bundle.line.BilinearSelfSymmetry
import algebraic_geometry.picard.poincare_bundle.line.TensorSelfSymmetry
import algebraic_geometry.picard.poincare_bundle.RigidifiedFormulaEquivariance
import algebraic_geometry.picard.poincare_bundle.TripleTensorFactorSwap
import algebraic_geometry.picard.poincare_bundle.tensor.CongrMapComparison
import algebraic_geometry.picard.poincare_bundle.tensor.LineIsoCoherence
import algebraic_geometry.picard.poincare_bundle.tensor.SwapNaturality
import algebraic_geometry.picard.poincare_bundle.tensor.CongrComposition
import algebraic_geometry.picard.poincare_bundle.tensor.FixedRestriction
import algebraic_geometry.picard.poincare_bundle.tensor.PullbackSwap
import algebraic_geometry.picard.poincare_bundle.tensor.NormalizedRestriction
import algebraic_geometry.picard.poincare_bundle.tensor.ExchangedRestriction
import algebraic_geometry.picard.poincare_bundle.ExternalTensorSymmetry
import algebraic_geometry.picard.poincare_bundle.FixedFiberSymmetry
import algebraic_geometry.picard.poincare_bundle.InducingFormulaSymmetry
import algebraic_geometry.picard.poincare_bundle.InducingFormulaFieldSymmetry
import algebraic_geometry.picard.poincare_bundle.reference.FormulaSymmetry
import algebraic_geometry.picard.poincare_bundle.EquivariantLineContraction
import algebraic_geometry.picard.poincare_bundle.line.SymmetryFibers
import algebraic_geometry.picard.poincare_bundle.kernel.IntersectionSymmetry
import algebraic_geometry.picard.poincare_bundle.IntersectionFramePullbacks
import algebraic_geometry.picard.poincare_bundle.SymmetryTransportedFrames
import algebraic_geometry.picard.poincare_bundle.kernel.IntersectionFrameExchange
import algebraic_geometry.picard.poincare_bundle.RestrictedLineEquivariance
import algebraic_geometry.picard.poincare_bundle.tensor.CompositionForward
import algebraic_geometry.picard.poincare_bundle.tensor.SquareComparison
import algebraic_geometry.picard.poincare_bundle.RestrictedTensorSymmetry
import algebraic_geometry.picard.poincare_bundle.RestrictedBilinearEquivariance
import algebraic_geometry.picard.poincare_bundle.isotropic.InducingProductSymmetry
import algebraic_geometry.picard.poincare_bundle.symmetric.ProductOriginTransport
import algebraic_geometry.picard.poincare_bundle.reference.IsotropicInducingProduct
import algebraic_geometry.picard.poincare_bundle.ProperOriginCoefficients
import algebraic_geometry.picard.poincare_bundle.bilinear.RestrictionComposition
import algebraic_geometry.picard.poincare_bundle.bilinear.RestrictionSquare
import algebraic_geometry.picard.poincare_bundle.FramedInducingFormula
import algebraic_geometry.picard.poincare_bundle.FramedSubgroupInducingProduct
import algebraic_geometry.picard.poincare_bundle.FramedTensorContraction
import algebraic_geometry.picard.poincare_bundle.FramedSubgroupFiberProducts
import algebraic_geometry.picard.poincare_bundle.IntersectionFrameValues
import algebraic_geometry.picard.poincare_bundle.kernel.NeutralRowFrame
import algebraic_geometry.picard.poincare_bundle.isotropic.OriginFrameComparison
import algebraic_geometry.picard.poincare_bundle.NaturalOriginLineFrames
import algebraic_geometry.picard.poincare_bundle.ProperFiberAutomorphismScalar
import algebraic_geometry.picard.poincare_bundle.neutral.RowInducingAutomorphism
import algebraic_geometry.picard.poincare_bundle.EqualOriginRatiosCommutation
import algebraic_geometry.picard.poincare_bundle.tensor.FiberComposition
import algebraic_geometry.picard.poincare_bundle.subgroup.ProductNaturality
import algebraic_geometry.picard.poincare_bundle.bilinear.FiberPresentation
import algebraic_geometry.picard.poincare_bundle.PresentedIsoRestriction
import algebraic_geometry.picard.poincare_bundle.FramedProductPresentation
import algebraic_geometry.picard.poincare_bundle.PresentedFramedProductNaturality
import algebraic_geometry.picard.poincare_bundle.subgroup.InducingProductPresentation
import algebraic_geometry.picard.poincare_bundle.ExternalTensorPointSymmetry
import algebraic_geometry.picard.poincare_bundle.FixedFiberPointSymmetry
import algebraic_geometry.picard.poincare_bundle.line.SymmetryFormulaFibers
import algebraic_geometry.picard.poincare_bundle.tensor.SymmetryAtPoint
import algebraic_geometry.picard.poincare_bundle.bilinear.ContractionIntertwining
import algebraic_geometry.picard.poincare_bundle.InducingFiberContractionSymmetry
import algebraic_geometry.picard.poincare_bundle.isotropic.FramePointSymmetry
import algebraic_geometry.picard.poincare_bundle.symmetric.PresentedInducingProduct
import algebraic_geometry.picard.poincare_bundle.isotropic.SubgroupFiberCommutativity
import algebraic_geometry.picard.poincare_bundle.reference.SubgroupProductCommutativity
import algebraic_geometry.picard.poincare_bundle.OriginTranslationRatio
import algebraic_geometry.picard.poincare_bundle.neutral.RowContractionFormula
import algebraic_geometry.picard.poincare_bundle.neutral.RowFiberPresentation
import algebraic_geometry.picard.poincare_bundle.isotropic.NeutralProductComparison
import algebraic_geometry.picard.poincare_bundle.isotropic.OriginRatios
import algebraic_geometry.picard.poincare_bundle.isotropic.TranslationCommutation
import algebraic_geometry.picard.poincare_bundle.OriginPathDefectSymmetry
import algebraic_geometry.picard.poincare_bundle.isotropic.TranslationDefectSymmetry
import algebraic_geometry.picard.poincare_bundle.isotropic.InducingLineDescent

/-! # Epi -/

namespace OAI.AlgebraicGeometry.Picard.PoincareBundle.Epi.Construction

/-!
# PoincareBundle: polarization descent through a maximal isotropic kernel

`PolarizationDescentTheorem.polarization_descent_through_maximal_isotropic_kernel`
constructs the quotient polarization over an arbitrary field in the base universe.
The actual finite flat quotient isogeny, source polarization, and represented dual
abelian data are the inputs. The prime is coprime to the source polarization degree;
it need not be invertible in the field.

Kernel containment and maximal isotropy concern finite subgroup schemes. The
maximal-isotropy hypothesis is equality of full scheme-valued annihilators after
every algebraically closed field base change. It quantifies over all test schemes
and their base changes, retaining infinitesimal information in characteristic q.

The conclusion gives the actual equation f^dual λ' f = q^h λ, the unchanged
finite-flat degree and geometric kernel type, and positivity on every geometric
fiber. Uniqueness holds for the underlying isogeny of every competing polarization,
regardless of its recorded type; the fixed-type polarization record is unique.

The proof constructs the ample quotient line by effective kernel descent, obtains
its inducing homomorphism from the geometric cube identity and Picard universal
property, and proves the Poincare formula. Faithful algebraic closure and effective
scalar quotients descend the homomorphism to the original field. Constructed scalar
complements prove its isogeny geometry, and geometric comparison gives its type and
positivity. No descended line, linearization, splitting, or polarization is assumed.

`Statements/PoincareBundle.lean` is neither imported nor changed. The declaration below exports
the concrete proved theorem in the PoincareBundle proof namespace.
-/

open _root_.CategoryTheory _root_.CategoryTheory.Limits Opposite
open _root_.CategoryTheory.MonoidalCategory _root_.CategoryTheory.CartesianMonoidalCategory
open _root_.CategoryTheory.MonObj _root_.AlgebraicGeometry

universe u v

section Categorical

variable {C : Type u} [Category.{v} C]

/-- Pullback along an epimorphism is injective when the target is a dual
object for a contravariant equivalence. -/
theorem dual_pullback_injective
    (D : Cᵒᵖ ≌ C) {A B : C} (f : A ⟶ B) [Epi f] :
    Function.Injective
      (fun p : B ⟶ D.functor.obj (op B) => f ≫ p ≫ D.functor.map f.op) := by
  intro p r h
  have : Mono (D.functor.map f.op) := inferInstance
  apply (cancel_mono (D.functor.map f.op)).mp
  apply (cancel_epi f).mp
  simpa only [Category.assoc] using h

/-- Relations in the slice detect the underlying relations. -/
theorem over_coequalizes_left {S : C} {A B W : Over S}
    (f : A ⟶ B) (g : A ⟶ W)
    (hg : ∀ {T : Over S} (x y : T ⟶ A),
      x ≫ f = y ≫ f → x ≫ g = y ≫ g) :
    ∀ {T : C} (x y : T ⟶ A.left),
      x ≫ f.left = y ≫ f.left → x ≫ g.left = y ≫ g.left := by
  intro T x y hxy
  let T' : Over S := Over.mk (x ≫ A.hom)
  let x' : T' ⟶ A := Over.homMk x rfl
  let y' : T' ⟶ A := Over.homMk y (by
    change y ≫ A.hom = x ≫ A.hom
    rw [← Over.w f, ← Category.assoc, ← Category.assoc, hxy])
  exact congrArg Over.Hom.left (hg x' y' (Over.OverMorphism.ext hxy))

/-- Effective epimorphisms of the underlying objects remain effective
epimorphisms in a slice category. -/
theorem effectiveEpi_over_of_left {S : C} {A B : Over S}
    (f : A ⟶ B) [EffectiveEpi f.left] : EffectiveEpi f := by
  constructor
  refine ⟨{
    desc := fun {W} g hg => ?_
    fac := ?_
    uniq := ?_
  }⟩
  · have hrel : ∀ {T : C} (x y : T ⟶ A.left),
        x ≫ f.left = y ≫ f.left → x ≫ g.left = y ≫ g.left :=
      over_coequalizes_left f g hg
    let d := EffectiveEpi.desc f.left g.left hrel
    refine Over.homMk d ?_
    apply (cancel_epi f.left).mp
    rw [← Category.assoc, EffectiveEpi.fac, Over.w g, Over.w f]
  · intro W g hg
    apply Over.OverMorphism.ext
    dsimp
    apply EffectiveEpi.fac
    exact over_coequalizes_left f g hg
  · intro W g hg m hm
    apply Over.OverMorphism.ext
    exact EffectiveEpi.uniq f.left g.left (over_coequalizes_left f g hg)
      m.left (congrArg Over.Hom.left hm)

end Categorical

section GroupObjects

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
variable {A B Z : C} [GrpObj A] [GrpObj B] [GrpObj Z]

/-- A homomorphism which kills the kernel of an effective quotient
descends uniquely as a morphism. The hypothesis tests the kernel on all
objects, so it also detects nonreduced subgroup schemes. -/
theorem exists_unique_morphism_of_kernel_trivial
    (f : A ⟶ B) [IsMonHom f] [EffectiveEpi f]
    (g : A ⟶ Z) [IsMonHom g]
    (hker : ∀ (T : C) (x : T ⟶ A), x ≫ f = 1 → x ≫ g = 1) :
    ∃! d : B ⟶ Z, f ≫ d = g := by
  have hrel : ∀ {T : C} (x y : T ⟶ A),
      x ≫ f = y ≫ f → x ≫ g = y ≫ g := by
    intro T x y hxy
    have hk : (x / y) ≫ f = 1 := by rw [GrpObj.div_comp, hxy, div_self']
    have hd := hker T (x / y) hk
    rw [GrpObj.div_comp, div_eq_one] at hd
    exact hd
  exact ⟨EffectiveEpi.desc f g hrel, EffectiveEpi.fac f g hrel,
    fun d hd => EffectiveEpi.uniq f g hrel d hd⟩

/-- The descended morphism preserves the group law when the product
of the quotient with itself is epimorphic. -/
theorem isMonHom_of_comp
    (f : A ⟶ B) [IsMonHom f] [Epi (f ⊗ₘ f)]
    (g : A ⟶ Z) [IsMonHom g] (d : B ⟶ Z)
    (hd : f ≫ d = g) : IsMonHom d := by
  constructor
  · rw [← IsMonHom.one_hom f, Category.assoc, hd, IsMonHom.one_hom g]
  · apply (cancel_epi (f ⊗ₘ f)).mp
    rw [← Category.assoc, ← IsMonHom.mul_hom f, Category.assoc, hd,
      IsMonHom.mul_hom g]
    rw [← Category.assoc, tensorHom_comp_tensorHom, hd]

/-- Descent of a group homomorphism from the kernel criterion. -/
theorem exists_unique_hom_of_kernel_trivial
    (f : A ⟶ B) [IsMonHom f] [EffectiveEpi f] [Epi (f ⊗ₘ f)]
    (g : A ⟶ Z) [IsMonHom g]
    (hker : ∀ (T : C) (x : T ⟶ A), x ≫ f = 1 → x ≫ g = 1) :
    ∃! d : B ⟶ Z, IsMonHom d ∧ f ≫ d = g := by
  obtain ⟨d, hd, hu⟩ := exists_unique_morphism_of_kernel_trivial f g hker
  exact ⟨d, ⟨isMonHom_of_comp f g d hd, hd⟩, fun e he => hu e he.2⟩

variable [BraidedCategory C]

/-- Pointwise integer multiplication of a homomorphism into a commutative
group object is again a homomorphism. Multiplicative notation is used
because mathlib's group-object API uses `GrpObj`. -/
theorem isMonHom_pow [IsCommMonObj Z]
    (g : A ⟶ Z) [IsMonHom g] (n : ℕ) : IsMonHom (g ^ n) := by
  induction n with
  | zero =>
      change IsMonHom (1 : A ⟶ Z)
      change IsMonHom (toUnit A ≫ η[Z])
      infer_instance
  | succ n ih =>
      have : IsMonHom (g ^ n) := ih
      rw [pow_succ, Hom.mul_def]
      infer_instance

/-- If the quotient kernel is killed by n, then n times any homomorphism
out of the source descends uniquely through the quotient. -/
theorem exists_unique_multiple_descent
    [IsCommMonObj Z]
    (f : A ⟶ B) [IsMonHom f] [EffectiveEpi f] [Epi (f ⊗ₘ f)]
    (g : A ⟶ Z) [IsMonHom g] (n : ℕ)
    (hker : ∀ (T : C) (x : T ⟶ A), x ≫ f = 1 → x ^ n = 1) :
    ∃! d : B ⟶ Z, IsMonHom d ∧ f ≫ d = g ^ n := by
  have : IsMonHom (g ^ n) := isMonHom_pow g n
  apply exists_unique_hom_of_kernel_trivial f (g ^ n)
  intro T x hx
  rw [MonObj.comp_pow, ← MonObj.pow_comp, hker T x hx, MonObj.one_comp]

end GroupObjects

section Schemes

/-- Flat surjections which are quasi-compact are effective quotients
also as morphisms over their base scheme. -/
theorem effectiveEpi_over_of_fpqc
    {S : Scheme.{u}} {A B : Over S} (f : A ⟶ B)
    [Flat f.left] [Surjective f.left] [QuasiCompact f.left] :
    EffectiveEpi f :=
  effectiveEpi_over_of_left f

/-- A property stable under composition and base change is preserved
by products of morphisms over a fixed base. -/
theorem property_tensor_over
    (P : MorphismProperty Scheme.{u})
    [P.IsStableUnderBaseChange] [P.IsStableUnderComposition]
    {S : Scheme.{u}} {A B X Y : Over S}
    (f : A ⟶ B) (g : X ⟶ Y) (hf : P f.left) (hg : P g.left) :
    P (f ⊗ₘ g).left := by
  rw [Over.tensorHom_left]
  exact MorphismProperty.pullbackMap hf hg (Over.w f).symm (Over.w g).symm

/-- The product of two fpqc quotient morphisms is still an effective
epimorphism in the slice category. -/
theorem effectiveEpi_tensor_over_of_fpqc
    {S : Scheme.{u}} {A B X Y : Over S}
    (f : A ⟶ B) (g : X ⟶ Y)
    [Flat f.left] [Surjective f.left] [QuasiCompact f.left]
    [Flat g.left] [Surjective g.left] [QuasiCompact g.left] :
    EffectiveEpi (f ⊗ₘ g) := by
  let : MorphismProperty.IsStableUnderComposition
      (@AlgebraicGeometry.Surjective.{u}) :=
    ⟨fun _ _ hf hg => ⟨hg.1.comp hf.1⟩⟩
  have : Flat (f ⊗ₘ g).left := property_tensor_over (@Flat) f g inferInstance inferInstance
  have : Surjective (f ⊗ₘ g).left :=
    property_tensor_over (@AlgebraicGeometry.Surjective) f g inferInstance inferInstance
  have : QuasiCompact (f ⊗ₘ g).left :=
    property_tensor_over (@QuasiCompact) f g inferInstance inferInstance
  exact effectiveEpi_over_of_fpqc (f ⊗ₘ g)

/-- A group-scheme homomorphism which vanishes on the scheme-theoretic
kernel of an fpqc quotient has a unique descended group-scheme homomorphism.
Testing all S-schemes retains infinitesimal, nonreduced kernel data. -/
theorem fpqc_group_hom_descent
    {S : Scheme.{u}} {A B Z : Over S}
    [GrpObj A] [GrpObj B] [GrpObj Z]
    (f : A ⟶ B) [IsMonHom f]
    [Flat f.left] [Surjective f.left] [QuasiCompact f.left]
    (g : A ⟶ Z) [IsMonHom g]
    (hker : ∀ (T : Over S) (x : T ⟶ A), x ≫ f = 1 → x ≫ g = 1) :
    ∃! d : B ⟶ Z, IsMonHom d ∧ f ≫ d = g := by
  have : EffectiveEpi f := effectiveEpi_over_of_fpqc f
  have : EffectiveEpi (f ⊗ₘ f) := effectiveEpi_tensor_over_of_fpqc f f
  exact exists_unique_hom_of_kernel_trivial f g hker

/-- First factorization in PoincareBundle: containment of the isogeny kernel in
A[n] makes n times a homomorphism factor through the quotient.
This is a scheme-theoretic statement in every characteristic. -/
theorem fpqc_multiple_descent
    {S : Scheme.{u}} {A B Z : Over S}
    [GrpObj A] [GrpObj B] [GrpObj Z] [IsCommMonObj Z]
    (f : A ⟶ B) [IsMonHom f]
    [Flat f.left] [Surjective f.left] [QuasiCompact f.left]
    (g : A ⟶ Z) [IsMonHom g] (n : ℕ)
    (hker : ∀ (T : Over S) (x : T ⟶ A), x ≫ f = 1 → x ^ n = 1) :
    ∃! d : B ⟶ Z, IsMonHom d ∧ f ≫ d = g ^ n := by
  have : EffectiveEpi f := effectiveEpi_over_of_fpqc f
  have : EffectiveEpi (f ⊗ₘ f) := effectiveEpi_tensor_over_of_fpqc f f
  exact exists_unique_multiple_descent f g n hker

/-- Kernel containment constructs the unique first Poincare-family quotient factor and its actual line pullback. -/
theorem fpqc_multiple_first_line_factor
    {S : Scheme.{u}} {A B Z X : Over S}
    [GrpObj A] [GrpObj B] [GrpObj Z] [IsCommMonObj Z]
    (f : A ⟶ B) [IsMonHom f] [Flat f.left] [Surjective f.left] [QuasiCompact f.left]
    (φ : A ⟶ Z) [IsMonHom φ] (n : ℕ)
    (hker : ∀ (T : Over S) (x : T ⟶ A), x ≫ f = 1 → x ^ n = 1)
    (P : Line.Bundles.LineBundle (Z ⊗ X).left) :
    ∃! α : B ⟶ Z, IsMonHom α ∧ f ≫ α = φ ^ n ∧
      Nonempty ((Scheme.Modules.pullback (f ⊗ₘ 𝟙 X).left).obj
        (FirstBiextensionFactor.descendedLine P α).sheaf ≅
        (FirstBiextensionFactor.familyLine P (φ ^ n)).sheaf) := by
  obtain ⟨α, hα, hu⟩ := fpqc_multiple_descent f φ n hker
  refine ⟨α, ⟨hα.1, hα.2, ⟨FirstBiextensionFactor.pullbackIso P f (φ ^ n) α hα.2⟩⟩, ?_⟩
  intro β hβ
  exact hu β ⟨hβ.1, hβ.2.1⟩

/-- Kernel containment and genuine symmetry construct both canonical coordinate actions without assuming a kernel splitting. -/
theorem fpqc_multiple_canonical_coordinate_actions
    {S : Scheme.{u}} {A B Z : Over S}
    [GrpObj A] [GrpObj B] [GrpObj Z] [IsCommMonObj Z]
    (f : A ⟶ B) [IsMonHom f] [Flat f.left] [Surjective f.left] [QuasiCompact f.left]
    (φ : A ⟶ Z) [IsMonHom φ] (n : ℕ)
    (hker : ∀ (T : Over S) (x : T ⟶ A), x ≫ f = 1 → x ^ n = 1)
    (P : Line.Bundles.LineBundle (Z ⊗ A).left)
    (symmetry : (Scheme.Modules.pullback (β_ A A).hom.left).obj
      (FirstBiextensionFactor.familyLine P (φ ^ n)).sheaf ≅
      (FirstBiextensionFactor.familyLine P (φ ^ n)).sheaf) :
    Nonempty (RectangularTransport.AxisData f f (Geometric.KernelLinearization.overModulePullbacks S)
      (FirstBiextensionFactor.familyLine P (φ ^ n)).sheaf) := by
  obtain ⟨α, hα, _⟩ := fpqc_multiple_descent f φ n hker
  exact ⟨Canonical.BiextensionAxes.axisData P f (φ ^ n) α hα.2 symmetry⟩

end Schemes

section AbelianSchemes

/-- A commutative smooth proper group scheme with geometrically connected
fibers. This is geometric data, with no polarization or descent axiom. -/
structure AbelianScheme (S : Scheme.{u}) where
  toOver : Over S
  [group : GrpObj toOver]
  [commutative : IsCommMonObj toOver]
  [smooth : Smooth toOver.hom]
  [proper : IsProper toOver.hom]
  [geometricallyConnected : GeometricallyConnected toOver.hom]

attribute [instance] AbelianScheme.group AbelianScheme.commutative
  AbelianScheme.smooth AbelianScheme.proper AbelianScheme.geometricallyConnected

namespace AbelianScheme

variable {S : Scheme.{u}}

/-- A finite flat surjective, finitely presented group homomorphism.
These conditions give a finite locally free quotient in the intended use. -/
structure Isogeny (A B : AbelianScheme S) where
  hom : A.toOver ⟶ B.toOver
  [isMonHom : IsMonHom hom]
  [finite : IsFinite hom.left]
  [flat : Flat hom.left]
  [surjective : Surjective hom.left]
  [finitePresentation : LocallyOfFinitePresentation hom.left]

attribute [instance] Isogeny.isMonHom Isogeny.finite Isogeny.flat
  Isogeny.surjective Isogeny.finitePresentation

/-- Points of the scheme-theoretic kernel on an arbitrary test scheme. -/
noncomputable def Isogeny.kernelPoints {A B : AbelianScheme S} (f : Isogeny A B) (T : Over S) :
    Subgroup (T ⟶ A.toOver) :=
  (IsMonHom.monoidHom f.hom T).ker

/-- Points of A[n] on an arbitrary test scheme. -/
noncomputable def torsionPoints (A : AbelianScheme S) (n : ℕ) (T : Over S) :
    Subgroup (T ⟶ A.toOver) :=
  (powMonoidHom n).ker

@[simp]
theorem Isogeny.mem_kernelPoints {A B : AbelianScheme S}
    (f : Isogeny A B) (T : Over S) (x : T ⟶ A.toOver) :
    x ∈ f.kernelPoints T ↔ x ≫ f.hom = 1 := Iff.rfl

@[simp]
theorem mem_torsionPoints (A : AbelianScheme S) (n : ℕ)
    (T : Over S) (x : T ⟶ A.toOver) :
    x ∈ A.torsionPoints n T ↔ x ^ n = 1 := Iff.rfl

/-- The first factorization required by PoincareBundle, now expressed for genuine
abelian schemes and the scheme-theoretic torsion-kernel inclusion. -/
theorem isogeny_multiple_descent
    {A B Z : AbelianScheme S} (f : Isogeny A B)
    (g : A.toOver ⟶ Z.toOver) [IsMonHom g] (n : ℕ)
    (hker : ∀ T : Over S, f.kernelPoints T ≤ A.torsionPoints n T) :
    ∃! d : B.toOver ⟶ Z.toOver, IsMonHom d ∧ f.hom ≫ d = g ^ n := by
  apply fpqc_multiple_descent f.hom g n
  intro T x hx
  exact hker T hx

end AbelianScheme

end AbelianSchemes

variable {M N V : Type*} [CommGroup M] [CommGroup N] [CommGroup V]

/-- The right annihilator of a subgroup for a multiplicative bilinear pairing. -/
def rightAnnihilator (e : M →* N →* V) (H : Subgroup M) : Subgroup N where
  carrier := {y | ∀ x ∈ H, e x y = 1}
  one_mem' := fun x _ => (e x).map_one
  mul_mem' := by
    intro y z hy hz x hx
    rw [map_mul, hy x hx, hz x hx, _root_.mul_one]
  inv_mem' := by
    intro y hy x hx
    rw [map_inv, hy x hx, inv_one]

@[simp]
theorem mem_rightAnnihilator (e : M →* N →* V) (H : Subgroup M) (y : N) :
    y ∈ rightAnnihilator e H ↔ ∀ x ∈ H, e x y = 1 := Iff.rfl

/-- Orthogonality in a split symplectic block separates into the two
annihilator conditions. No assumption about reducedness or cardinality
is used in this pointwise group calculation. -/
theorem split_orthogonal_iff (e : M →* N →* V)
    (H : Subgroup M) (K : Subgroup N) (x : M) (y : N) :
    (∀ a ∈ H, ∀ b ∈ K, e a y / e x b = 1) ↔
      x ∈ rightAnnihilator e.flip K ∧ y ∈ rightAnnihilator e H := by
  constructor
  · intro h
    constructor
    · intro b hb
      have ht := h 1 H.one_mem b hb
      simpa using ht
    · intro a ha
      have ht := h a ha 1 K.one_mem
      simpa using ht
  · rintro ⟨hx, hy⟩ a ha b hb
    change ∀ b ∈ K, e x b = 1 at hx
    rw [hy a ha, hx b hb, div_self']

/-- If a product subgroup is self-annihilating for the split alternating
pairing, its opposite component is forced to be the annihilator of the
chosen component. This is the algebra behind the opposite-kernel rule. -/
theorem opposite_kernel_unique (e : M →* N →* V)
    (H : Subgroup M) (K : Subgroup N)
    (hself : ∀ (x : M) (y : N),
      (x ∈ H ∧ y ∈ K) ↔ ∀ a ∈ H, ∀ b ∈ K, e a y / e x b = 1) :
    K = rightAnnihilator e H := by
  ext y
  constructor
  · intro hy
    exact ((split_orthogonal_iff e H K 1 y).mp
      ((hself 1 y).mp ⟨H.one_mem, hy⟩)).2
  · intro hy
    exact ((hself 1 y).mpr ((split_orthogonal_iff e H K 1 y).mpr
      ⟨(rightAnnihilator e.flip K).one_mem, hy⟩)).2

end OAI.AlgebraicGeometry.Picard.PoincareBundle.Epi.Construction

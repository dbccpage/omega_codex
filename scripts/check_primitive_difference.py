"""Build each scoped Lean module and census every theorem's axiom dependencies."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
MODULES = {
    "OccurrenceLadder": {
        "namespace": "OmegaCodex.OccurrenceLadder.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ("PrimitiveDifference", "TorsorAndOperations"),
    },
    "PrimitiveDifference": {
        "namespace": "OmegaCodex.PrimitiveDifference.",
        "allowed_axioms": {"propext"},
        "imports": (),
    },
    "MirrorNonIdentification": {
        "namespace": "OmegaCodex.MirrorNonIdentification.",
        "allowed_axioms": {"propext"},
        "imports": ("PrimitiveDifference",),
    },
    "ZeroEquivalence": {
        "namespace": "OmegaCodex.ZeroEquivalence.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ("PrimitiveDifference",),
    },
    "TorsorAndOperations": {
        "namespace": "OmegaCodex.TorsorAndOperations.",
        "allowed_axioms": {"propext"},
        "imports": ("PrimitiveDifference", "MirrorNonIdentification"),
    },
    "MinimalSeparation": {
        "namespace": "OmegaCodex.MinimalSeparation.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ("TorsorAndOperations", "ZeroEquivalence"),
    },
    "RetentionAndRefusal": {
        "namespace": "OmegaCodex.RetentionAndRefusal.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ("TorsorAndOperations", "ZeroEquivalence"),
    },
    "LocalGlobalObstruction": {
        "namespace": "OmegaCodex.LocalGlobalObstruction.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ("TorsorAndOperations", "ZeroEquivalence"),
    },
    "InternalMetatheory": {
        "namespace": "OmegaCodex.InternalMetatheory.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ("TorsorAndOperations", "MinimalSeparation", "RetentionAndRefusal"),
    },
    "ProfilePreorderAndGenerator": {
        "namespace": "OmegaCodex.ProfilePreorderAndGenerator.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ("TorsorAndOperations", "ZeroEquivalence"),
    },
    "WitnessedDifference.GenerativeHistoryCompression": {
        "namespace": "WitnessedDifference.GenerativeHistoryCompression.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": (),
    },
    "WitnessedDifference.GenesisConstruction": {
        "namespace": "WitnessedDifference.GenesisConstruction.",
        "allowed_axioms": {"propext"},
        "imports": ("WitnessedDifference.GenerativeHistoryCompression",),
    },
    "AdmissionReplay": {
        "namespace": "OmegaCodex.AdmissionReplay.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ("MinimalSeparation", "WitnessedDifference.GenesisConstruction"),
    },
    "WitnessedDifference.FiniteDistinction": {
        "namespace": "Wd2.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": (),
    },
    "WitnessedDifference.RelationalRetention": {
        "namespace": "WitnessedDifference.RelationalRetention.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": (),
    },
    "WitnessedDifference.RetentionChoices": {
        "namespace": "WitnessedDifference.RetentionChoices.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": (),
    },
    "WitnessedDifference.Source25PairTransport": {
        "namespace": "WitnessedDifference.Source25PairTransport.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": (),
    },
    "WitnessedDifference.CochainTransport": {
        "namespace": "WitnessedDifference.CochainTransport.",
        "allowed_axioms": {"propext"},
        "imports": (),
    },
    "WitnessedDifference.BehavioralQuotient": {
        "namespace": "WitnessedDifference.BehavioralQuotient.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": (),
    },
    "WitnessedDifference.ContextReflection": {
        "namespace": "WitnessedDifference.ContextReflection.",
        "allowed_axioms": {"propext"},
        "imports": (),
    },
    "WitnessedDifference.FaithfulRepresentation": {
        "namespace": "WitnessedDifference.FaithfulRepresentation.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": (),
    },
    "WitnessedDifference.GuardedHistoryCoherence": {
        "namespace": "WitnessedDifference.GuardedHistoryCoherence.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": (),
    },
    "WitnessedDifference.ObserverDescent": {
        "namespace": "WitnessedDifference.ObserverDescent.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": (),
    },
    "WitnessedDifference.OriginalGenesisObserver": {
        "namespace": "WitnessedDifference.OriginalGenesisObserver.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": (),
    },
    "WitnessedDifference.PrimitiveAdmissionFloor": {
        "namespace": "WitnessedDifference.PrimitiveAdmissionFloor.",
        "allowed_axioms": {"propext"},
        "imports": (),
    },
    "WitnessedDifference.PrimitiveContextFloor": {
        "namespace": "WitnessedDifference.PrimitiveContextFloor.",
        "allowed_axioms": {"propext"},
        "imports": (),
    },
    "WitnessedDifference.RootGaugeNormalization": {
        "namespace": "WitnessedDifference.RootGaugeNormalization.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": (),
    },
    "WitnessedDifference.SparseChainTransportBounds": {
        "namespace": "WitnessedDifference.SparseChainTransportBounds.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": (),
    },
    "WitnessedDifference.TrotterCharPoly": {
        "namespace": "WitnessedDifference.TrotterCharPoly.",
        "allowed_axioms": {"propext"},
        "imports": (),
    },
    "WitnessedDifference.WdpBatch9": {
        "namespace": "WitnessedDifference.WdpBatch9.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": (),
    },
    "WitnessedDifference.Obstruction": {
        "namespace": "WitnessedDifference.Obstruction.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": (),
    },
    "WitnessedDifference.LocalCompatibility": {
        "namespace": "WitnessedDifference.LocalCompatibility.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": (),
    },
    "WitnessedDifference.DiscreteGaussBonnet": {
        "namespace": "WitnessedDifference.DiscreteGaussBonnet.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": (),
    },
    "WitnessedDifference.FiniteWindowObstruction": {
        "namespace": "WitnessedDifference.FiniteWindowObstruction.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": (),
    },
    "WitnessedDifference.HigherSimplicialCohomology": {
        "namespace": "WitnessedDifference.HigherSimplicialCohomology.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": (),
    },
    "WitnessedDifference.BridgeObligationReductions": {
        "namespace": "WitnessedDifference.BridgeObligationReductions.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": (),
    },
    "WitnessedDifference.WdpBatch13": {
        "namespace": "WitnessedDifference.WdpBatch13.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": ("WitnessedDifference.WdpBatch12",),
    },
    "WitnessedDifference.WdpBatch12": {
        "namespace": "WitnessedDifference.WdpBatch12.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": ("WitnessedDifference.WdpBatch11",),
    },
    "WitnessedDifference.WdpBatch11": {
        "namespace": "WitnessedDifference.WdpBatch11.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": ("WitnessedDifference.WdpBatch10",),
    },
    "WitnessedDifference.WdpBatch10": {
        "namespace": "WitnessedDifference.WdpBatch10.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": ("WitnessedDifference.WdpBatch9",),
    },
    "WitnessedDifference.BalancePreservingEdits": {
        "namespace": "WitnessedDifference.BalancePreservingEdits.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": (),
    },
    "WitnessedDifference.AdmissionCount": {
        "namespace": "WitnessedDifference.AdmissionCount.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": (),
    },
    "WitnessedDifference.FunctionalClassification": {
        "namespace": "WitnessedDifference.FunctionalClassification.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": ("WitnessedDifference.BehavioralQuotient",),
    },
    "WitnessedDifference.SelfReferenceBridges": {
        "namespace": "WitnessedDifference.SelfReferenceBridges.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": (),
    },
    "WitnessedDifference.DyadicPresentation": {
        "namespace": "WitnessedDifference.DyadicPresentation.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": (),
    },
    "WitnessedDifference.FiniteConstraintRepresentation": {
        "namespace": "WitnessedDifference.FiniteConstraintRepresentation.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": ("WitnessedDifference.FaithfulRepresentation",),
    },
    "WitnessedDifference.MeronThermoLimitConstants": {
        "namespace": "WitnessedDifference.MeronThermoLimitConstants.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": (),
    },
    "WitnessedDifference.MarkedGaugeTransport": {
        "namespace": "WitnessedDifference.MarkedGaugeTransport.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": ("WitnessedDifference.RootGaugeNormalization", "WitnessedDifference.Source25PairTransport"),
    },
    "WitnessedDifference.ComplexTensorBalancing": {
        "namespace": "WitnessedDifference.ComplexTensorBalancing.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": (),
    },
    "WitnessedDifference.GaussianIntQuantumReadout": {
        "namespace": "WitnessedDifference.GaussianIntQuantumReadout.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": (),
    },
    "WitnessedDifference.DaggerObserverPairing": {
        "namespace": "WitnessedDifference.DaggerObserverPairing.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": ("WitnessedDifference.AdditiveTensorCompletion",),
    },
    "WitnessedDifference.AdditiveTensorCompletion": {
        "namespace": "WitnessedDifference.AdditiveTensorCompletion.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": (),
    },
    "WitnessedDifference.ObserverAdapterCompleteness": {
        "namespace": "WitnessedDifference.ObserverAdapterCompleteness.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": (),
    },
    "WitnessedDifference.FoundationalBridges": {
        "namespace": "WitnessedDifference.FoundationalBridges.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": (),
    },
    "WitnessedDifference.GuardedScheduleTopology": {
        "namespace": "WitnessedDifference.GuardedScheduleTopology.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": ("WitnessedDifference.GuardedHistoryCoherence",),
    },
    "WitnessedDifference.CountingCost": {
        "namespace": "WitnessedDifference.CountingCost.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": (),
    },
    "WitnessedDifference.CountingFailure": {
        "namespace": "WitnessedDifference.CountingFailure.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": ("WitnessedDifference.CountingCost",),
    },
    "WitnessedDifference.ReadoutPlurality": {
        "namespace": "WitnessedDifference.ReadoutPlurality.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": ("WitnessedDifference.CountingCost", "WitnessedDifference.CountingFailure"),
    },
    "WitnessedDifference.BookkeepingObstruction": {
        "namespace": "WitnessedDifference.BookkeepingObstruction.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": ("WitnessedDifference.CountingCost",),
    },
    "WitnessedDifference.TwoMoves": {
        "namespace": "WitnessedDifference.TwoMoves.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": ("WitnessedDifference.CountingCost", "WitnessedDifference.CountingFailure"),
    },
    "WitnessedDifference.Descent": {
        "namespace": "WitnessedDifference.Descent.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": ("WitnessedDifference.Core",),
    },
    "WitnessedDifference.Difference": {
        "namespace": "WitnessedDifference.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": ("WitnessedDifference.Core",),
    },
    "WitnessedDifference.Measurement": {
        "namespace": "WitnessedDifference.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": ("WitnessedDifference.Observer",),
    },
    "WitnessedDifference.Observer": {
        "namespace": "WitnessedDifference.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": ("WitnessedDifference.Difference",),
    },
    "WitnessedDifference.ObserverResolution": {
        "namespace": "WitnessedDifference.ObserverResolution.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": ("WitnessedDifference.Core",),
    },
    "WitnessedDifference.PacketAdapter": {
        "namespace": "WitnessedDifference.PacketAdapter.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": ("WitnessedDifference.Measurement",),
    },
    "WitnessedDifference.PointedRelation": {
        "namespace": "WitnessedDifference.PointedRelation.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": ("WitnessedDifference.Core",),
    },
    "WitnessedDifference.Probability": {
        "namespace": "WitnessedDifference.Probability.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": ("WitnessedDifference.Core",),
    },
    "WitnessedDifference.ReconstructionClassification": {
        "namespace": "WitnessedDifference.ReconstructionClassification.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": (),
    },
    "WitnessedDifference.SemiringCoarseGraining": {
        "namespace": "WitnessedDifference.SemiringCoarseGraining.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": (),
    },
    "WitnessedDifference.Succession": {
        "namespace": "WitnessedDifference.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": ("WitnessedDifference.Core",),
    },
    "WitnessedDifference.Symmetry": {
        "namespace": "WitnessedDifference.Symmetry.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": ("WitnessedDifference.Core",),
    },
    "WitnessedDifference.WdpBatch6": {
        "namespace": "WitnessedDifference.WdpBatch6.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": ("WitnessedDifference.Core",),
    },
    "ProjectionObstruction.CAQD.Core": {
        "namespace": "ProjectionObstruction.CAQD.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": (),
    },
    "ProjectionObstruction.CAQD.Duhamel": {
        "namespace": "ProjectionObstruction.CAQD.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": ("ProjectionObstruction.CAQD.Core",),
    },
    "ProjectionObstruction.Curvature.CurvedDerivation": {
        "namespace": "ProjectionObstruction.Curvature.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": (),
    },
    "ProjectionObstruction.DualWitness.WeakDuality": {
        "namespace": "ProjectionObstruction.DualWitness.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": ("ProjectionObstruction.DualWitness.DiscreteLinearSystem",),
    },
    "ProjectionObstruction.DualWitness.ZeroGap": {
        "namespace": "ProjectionObstruction.DualWitness.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": ("ProjectionObstruction.DualWitness.DiscreteLinearSystem",),
    },
    "ProjectionObstruction.Factorization.AuthorizationBoundary": {
        "namespace": "ProjectionObstruction.Factorization.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": (),
    },
    "ProjectionObstruction.Factorization.ProjectionFactor": {
        "namespace": "ProjectionObstruction.Factorization.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": (),
    },
    "ProjectionObstruction.Factorization.ShortTimeJets": {
        "namespace": "ProjectionObstruction.Factorization.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": (),
    },
    "ProjectionObstruction.GaugeRigidity.CycleQuotient": {
        "namespace": "ProjectionObstruction.GaugeRigidity.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": (),
    },
    "ProjectionObstruction.GaugeRigidity.DiscreteCoordinateL1": {
        "namespace": "ProjectionObstruction.GaugeRigidity.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": (),
    },
    "ProjectionObstruction.HigherCell.Theorem41_Idempotence": {
        "namespace": "ProjectionObstruction.HigherCell.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": ("ProjectionObstruction.HigherCell.Core",),
    },
    "ProjectionObstruction.OperatorNorm.SchattenOrthogonal": {
        "namespace": "ProjectionObstruction.OperatorNorm.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": (),
    },
    "ProjectionObstruction.Presheaf.PrimeTriadRouter": {
        "namespace": "ProjectionObstruction.Presheaf.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": (),
    },
    "ProjectionObstruction.Presheaf.SheafContextuality": {
        "namespace": "ProjectionObstruction.Presheaf.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": (),
    },
    "ProjectionObstruction.Presheaf.StrictCompletion": {
        "namespace": "ProjectionObstruction.Presheaf.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": (),
    },
    "ProjectionObstruction.CAQD.ErrorBound": {
        "namespace": "ProjectionObstruction.CAQD.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": ("ProjectionObstruction.CAQD.LocalDecomposition",),
    },
    "ProjectionObstruction.CAQD.LocalDecomposition": {
        "namespace": "ProjectionObstruction.CAQD.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": ("ProjectionObstruction.CAQD.Duhamel",),
    },
    "ProjectionObstruction.CAQD.ShortTimeRate": {
        "namespace": "ProjectionObstruction.CAQD.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": ("ProjectionObstruction.CAQD.ErrorBound",),
    },
    "ProjectionObstruction.Curvature.ReggeBianchi": {
        "namespace": "ProjectionObstruction.Curvature.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": (),
    },
    "ProjectionObstruction.Curvature.SU2Curvature": {
        "namespace": "ProjectionObstruction.Curvature.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": (),
    },
    "ProjectionObstruction.Factorization.EvalAuthFactor": {
        "namespace": "ProjectionObstruction.Factorization.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": (),
    },
    "ProjectionObstruction.HigherCell.Theorem42_Isolation": {
        "namespace": "ProjectionObstruction.HigherCell.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": ("ProjectionObstruction.HigherCell.Core", "ProjectionObstruction.HigherCell.Theorem41_Idempotence"),
    },
    "WitnessedDifference.AmplitudeBridge": {
        "namespace": "WitnessedDifference.AmplitudeBridge.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": (),
    },
    "WitnessedDifference.BeliefGameQuotient": {
        "namespace": "WitnessedDifference.BeliefGameQuotient.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": ("WitnessedDifference.CertifiedProgress", "Init.Data.List.Sublist"),
    },
    "WitnessedDifference.CARResponseWitness": {
        "namespace": "WitnessedDifference.CARResponseWitness.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": (),
    },
    "WitnessedDifference.CertifiedPreservers": {
        "namespace": "WitnessedDifference.CertifiedPreservers.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": ("WitnessedDifference.FiniteHermitianization",),
    },
    "WitnessedDifference.CertifiedProgress": {
        "namespace": "WitnessedDifference.CertifiedProgress.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": (),
    },
    "WitnessedDifference.ClassicalCorner": {
        "namespace": "WitnessedDifference.ClassicalCorner.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": ("WitnessedDifference.AmplitudeBridge",),
    },
    "WitnessedDifference.ClassicalPackage": {
        "namespace": "WitnessedDifference.ClassicalPackage.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": ("WitnessedDifference.ClassicalCorner",),
    },
    "WitnessedDifference.ComplexGrowth": {
        "namespace": "WitnessedDifference.ComplexGrowth.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": ("Init.Data.List.Sublist",),
    },
    "WitnessedDifference.ComponentCompletion": {
        "namespace": "WitnessedDifference.ComponentCompletion.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": (),
    },
    "WitnessedDifference.ComponentQuantum": {
        "namespace": "WitnessedDifference.ComponentQuantum.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": (),
    },
    "WitnessedDifference.ComponentRepair": {
        "namespace": "WitnessedDifference.ComponentRepair.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": (),
    },
    "WitnessedDifference.ComponentReports": {
        "namespace": "WitnessedDifference.ComponentReports.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": (),
    },
    "WitnessedDifference.Composition": {
        "namespace": "WitnessedDifference.Composition.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": ("WitnessedDifference.ClassicalPackage", "WitnessedDifference.EmpiricalModel"),
    },
    "WitnessedDifference.Core": {
        "namespace": "WitnessedDifference.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": ("Init",),
    },
    "WitnessedDifference.DistinctImageCompletion": {
        "namespace": "WitnessedDifference.DistinctImageCompletion.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": (),
    },
    "WitnessedDifference.DyadicCompactOpen": {
        "namespace": "WitnessedDifference.DyadicCompactOpen.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": (),
    },
    "WitnessedDifference.EmpiricalModel": {
        "namespace": "WitnessedDifference.EmpiricalModel.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": (),
    },
    "WitnessedDifference.EmpiricalRepair": {
        "namespace": "WitnessedDifference.EmpiricalRepair.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": (),
    },
    "WitnessedDifference.ExactProgressQuotient": {
        "namespace": "WitnessedDifference.ExactProgressQuotient.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": ("WitnessedDifference.BeliefGameQuotient",),
    },
    "WitnessedDifference.ExecutableReasoning": {
        "namespace": "WitnessedDifference.ExecutableReasoning.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": ("WitnessedDifference.WitnessedReasoning",),
    },
    "WitnessedDifference.FiniteHermitianization": {
        "namespace": "WitnessedDifference.FiniteHermitianization.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": ("WitnessedDifference.DaggerObserverPairing",),
    },
    "WitnessedDifference.FiniteProcessComposition": {
        "namespace": "WitnessedDifference.FiniteProcessComposition.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": ("WitnessedDifference.FiniteStateEffectReadout",),
    },
    "WitnessedDifference.FiniteRouting": {
        "namespace": "WitnessedDifference.FiniteRouting.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": (),
    },
    "WitnessedDifference.FiniteStateEffectReadout": {
        "namespace": "WitnessedDifference.FiniteStateEffectReadout.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": ("WitnessedDifference.FiniteHermitianization",),
    },
    "WitnessedDifference.GenesisIncidence": {
        "namespace": "WitnessedDifference.GenesisIncidence.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": (),
    },
    "WitnessedDifference.GuardedChainTransport": {
        "namespace": "WitnessedDifference.GuardedChainTransport.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": ("Init",),
    },
    "WitnessedDifference.History": {
        "namespace": "WitnessedDifference.History.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": ("WitnessedDifference.Succession",),
    },
    "WitnessedDifference.InstrumentAdapter": {
        "namespace": "WitnessedDifference.InstrumentAdapter.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": ("WitnessedDifference.AmplitudeBridge", "WitnessedDifference.EmpiricalModel"),
    },
    "WitnessedDifference.InstrumentRepeatability": {
        "namespace": "WitnessedDifference.InstrumentRepeatability.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": (),
    },
    "WitnessedDifference.Interference": {
        "namespace": "WitnessedDifference.Interference.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": ("WitnessedDifference.Core",),
    },
    "WitnessedDifference.LegacyObserverAdapters": {
        "namespace": "WitnessedDifference.LegacyObserverAdapters.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": (),
    },
    "WitnessedDifference.LocalObservationCompletion": {
        "namespace": "WitnessedDifference.LocalObservationCompletion.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": (),
    },
    "WitnessedDifference.NativeFutureCompression": {
        "namespace": "WitnessedDifference.NativeFutureCompression.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": ("Init", "Init.Data.List.Perm"),
    },
    "WitnessedDifference.PolicyObserverAdapter": {
        "namespace": "WitnessedDifference.PolicyObserverAdapter.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": (),
    },
    "WitnessedDifference.PresentationCompletion": {
        "namespace": "WitnessedDifference.PresentationCompletion.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": (),
    },
    "WitnessedDifference.PresentationDuality": {
        "namespace": "WitnessedDifference.PresentationDuality.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": ("WitnessedDifference.PresentationCompletion",),
    },
    "WitnessedDifference.ProjectiveFrameRigidity": {
        "namespace": "WitnessedDifference.ProjectiveFrameRigidity.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": ("WitnessedDifference.RationalUnitaryReachability",),
    },
    "WitnessedDifference.ProposalAdmissionBridge": {
        "namespace": "WitnessedDifference.ProposalAdmissionBridge.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": (),
    },
    "WitnessedDifference.ProtectedCharacterQuotient": {
        "namespace": "WitnessedDifference.ProtectedCharacterQuotient.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": ("WitnessedDifference.PresentationDuality",),
    },
    "WitnessedDifference.QuantumImports": {
        "namespace": "WitnessedDifference.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": ("WitnessedDifference.Core", "WitnessedDifference.Difference"),
    },
    "WitnessedDifference.RationalPhaseBoundary": {
        "namespace": "WitnessedDifference.RationalPhaseBoundary.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": (),
    },
    "WitnessedDifference.RationalUnitaryReachability": {
        "namespace": "WitnessedDifference.RationalUnitaryReachability.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": ("WitnessedDifference.CertifiedPreservers",),
    },
    "WitnessedDifference.RefinementFactorization": {
        "namespace": "WitnessedDifference.RefinementFactorization.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": (),
    },
    "WitnessedDifference.RejectionReuse": {
        "namespace": "WitnessedDifference.RejectionReuse.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": (),
    },
    "WitnessedDifference.RelationLaws": {
        "namespace": "WitnessedDifference.RelationLaws.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": ("Init",),
    },
    "WitnessedDifference.Routing": {
        "namespace": "WitnessedDifference.Routing.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": ("WitnessedDifference.Core",),
    },
    "WitnessedDifference.SemiringTransport": {
        "namespace": "WitnessedDifference.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": ("WitnessedDifference.Core",),
    },
    "WitnessedDifference.ToleranceAdapter": {
        "namespace": "WitnessedDifference.ToleranceAdapter.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": (),
    },
    "WitnessedDifference.ToricSyndromeCorrespondence": {
        "namespace": "WitnessedDifference.ToricSyndromeCorrespondence.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": (),
    },
    "WitnessedDifference.TransferLaws": {
        "namespace": "WitnessedDifference.TransferLaws.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": ("Init",),
    },
    "WitnessedDifference.TrotterObservableFiltering": {
        "namespace": "WitnessedDifference.TrotterObservableFiltering.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": ("WitnessedDifference.LocalObservationCompletion",),
    },
    "WitnessedDifference.WdpBatch2": {
        "namespace": "WitnessedDifference.WdpBatch2.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": ("WitnessedDifference.Core", "WitnessedDifference.Difference", "WitnessedDifference.Obstruction"),
    },
    "WitnessedDifference.WdpBatch3": {
        "namespace": "WitnessedDifference.WdpBatch3.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": ("WitnessedDifference.Core",),
    },
    "WitnessedDifference.WdpBatch4": {
        "namespace": "WitnessedDifference.WdpBatch4.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": ("WitnessedDifference.Core",),
    },
    "WitnessedDifference.WdpBatch5": {
        "namespace": "WitnessedDifference.WdpBatch5.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": ("WitnessedDifference.Core",),
    },
    "WitnessedDifference.WdpBatch7": {
        "namespace": "WitnessedDifference.WdpBatch7.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": ("WitnessedDifference.Core",),
    },
    "WitnessedDifference.WdpBatch8": {
        "namespace": "WitnessedDifference.WdpBatch8.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": ("WitnessedDifference.Core",),
    },
    "WitnessedDifference.WitnessedReasoning": {
        "namespace": "WitnessedDifference.WitnessedReasoning.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": ("Init",),
    },
    "OmegaCodex.Core": {
        "namespace": "OmegaCodex.Core.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": (),
    },
    "OmegaCodex.Recovery": {
        "namespace": "OmegaCodex.Recovery.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": ("OmegaCodex.Core",),
    },
    "OmegaCodex.Bridge": {
        "namespace": "OmegaCodex.Bridge.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": (
            "OmegaCodex.Recovery",
            "WitnessedDifference.GaussianIntQuantumReadout",
            "WitnessedDifference.DaggerObserverPairing",
        ),
    },
    "WitnessedDifference.IdentificationObstruction": {
        "namespace": "WitnessedDifference.IdentificationObstruction.",
        "allowed_axioms": {"propext"},
        "imports": (),
    },
    "WitnessedDifference.PairExcessCost": {
        "namespace": "WitnessedDifference.PairExcessCost.",
        "allowed_axioms": {"Quot.sound", "propext"},
        "imports": ("WitnessedDifference.WdpBatch4",),
    },
    "WitnessedDifference.LocalToGlobalConfluence": {
        "namespace": "WitnessedDifference.LocalToGlobalConfluence.",
        "allowed_axioms": {"propext"},
        "imports": (),
    },
    "WitnessedDifference.ApartnessSchemaPrices": {
        "namespace": "WitnessedDifference.ApartnessSchemaPrices.",
        "allowed_axioms": {"propext"},
        "imports": (),
    },
    "WitnessedDifference.GeneralBoundaryCancellation": {
        "namespace": "WitnessedDifference.GeneralBoundaryCancellation.",
        "allowed_axioms": {"propext"},
        "imports": (),
    },
    "RequirementChannel": {
        "namespace": "OmegaCodex.RequirementChannel.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ("InternalMetatheory",),
    },
    "AdmissionAcyclicity": {
        "namespace": "OmegaCodex.AdmissionAcyclicity.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ("MinimalSeparation", "InternalMetatheory"),
    },
    "WitnessedDifference.CabelloParity": {
        "namespace": "WitnessedDifference.CabelloParity.",
        "allowed_axioms": {"propext"},
        "imports": (),
    },
    # Legacy integration wave 2 (19L57G1@217130a, H3V7N5QF@e38945d); core only, no Mathlib.
    "WitnessedDifference.ObstructionReadings": {
        "namespace": "WitnessedDifference.ObstructionReadings.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ("WitnessedDifference.IdentificationObstruction",),
    },
    "WitnessedDifference.ObstructionProtocolWitnesses": {
        "namespace": "WitnessedDifference.ObstructionProtocolWitnesses.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ("WitnessedDifference.ObstructionReadings", "WitnessedDifference.PairExcessCost"),
    },
    "WitnessedDifference.GaugeCostDistance": {
        "namespace": "WitnessedDifference.GaugeCostDistance.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ("WitnessedDifference.PairExcessCost", "WitnessedDifference.MarkedGaugeTransport"),
    },
    "WitnessedDifference.TriangleBlindness": {
        "namespace": "WitnessedDifference.TriangleBlindness.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": (),
    },
    "WitnessedDifference.TwoRelationChangeCost": {
        "namespace": "WitnessedDifference.TwoRelationChangeCost.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ("WitnessedDifference.PairExcessCost",),
    },
    "LocalStrategyCapacity": {
        "namespace": "OmegaCodex.LocalStrategyCapacity.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ("ProfilePreorderAndGenerator",),
    },
    "WitnessedDifference.FamilyKnowledge": {
        "namespace": "WitnessedDifference.FamilyKnowledge.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": (),
    },
    "WitnessedDifference.PointedInitiality": {
        "namespace": "WitnessedDifference.PointedInitiality.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": (),
    },
    "WitnessedDifference.NineReadings": {
        "namespace": "WitnessedDifference.NineReadings.",
        "allowed_axioms": {"propext"},
        "imports": ("WitnessedDifference.ApartnessSchemaPrices",),
    },
    "RuleCoverageBlindness": {
        "namespace": "OmegaCodex.RuleCoverageBlindness.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ("MinimalSeparation",),
    },
    "Regime4Renaming": {
        "namespace": "OmegaCodex.Regime4Renaming.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ("MinimalSeparation",),
    },
    "WitnessedDifference.RungIso": {
        "namespace": "WitnessedDifference.RungIso.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ("WitnessedDifference.WdpBatch9", "WitnessedDifference.WdpBatch10", "WitnessedDifference.WdpBatch11"),
    },
    "WitnessedDifference.DiscreteNoetherLadder": {
        "namespace": "WitnessedDifference.DiscreteNoetherLadder.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": (),
    },
    "WitnessedDifference.DiagonalFlip": {
        "namespace": "WitnessedDifference.DiagonalFlip.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": (),
    },
    "WitnessedDifference.ObserverRedundancy": {
        "namespace": "WitnessedDifference.ObserverRedundancy.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": (),
    },
    "WitnessedDifference.ObserverVisibility": {
        "namespace": "WitnessedDifference.ObserverVisibility.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": (),
    },
    "WitnessedDifference.PhaseMultiplicity": {
        "namespace": "WitnessedDifference.PhaseMultiplicity.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ("WitnessedDifference.GaussianIntQuantumReadout",),
    },
    "HornSoundnessTransfer": {
        "namespace": "OmegaCodex.HornSoundnessTransfer.",
        "allowed_axioms": {"propext"},
        "imports": ("PrimitiveDifference",),
    },
    "WitnessedDifference.FiniteCommutatorTrace": {
        "namespace": "WitnessedDifference.FiniteCommutatorTrace.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": (),
    },
    # LGGR/PFP/CW integration wave A (LGGR@0b026fa, PFP@8050c66, CW@15df75f).
    "WitnessedDifference.CycleL1Minimum": {
        "namespace": "WitnessedDifference.CycleL1Minimum.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ("WitnessedDifference.Obstruction",),
    },
    "ProjectionObstruction.DualWitness.GeneralCertificate": {
        "namespace": "ProjectionObstruction.DualWitness.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ("ProjectionObstruction.DualWitness.DiscreteLinearSystem", "ProjectionObstruction.DualWitness.ZeroGap"),
    },
    "WitnessedDifference.ContextParityCertificates": {
        "namespace": "WitnessedDifference.ContextParityCertificates.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": (),
    },
    "WitnessedDifference.ActionSufficiency": {
        "namespace": "WitnessedDifference.ActionSufficiency.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ("WitnessedDifference.ProposalAdmissionBridge",),
    },
    "WitnessedDifference.UniversalImageDescent": {
        "namespace": "WitnessedDifference.UniversalImageDescent.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ("WitnessedDifference.Descent",),
    },
    "WitnessedDifference.RepresentativeCalibration": {
        "namespace": "WitnessedDifference.RepresentativeCalibration.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": (),
    },
    "ProjectionObstruction.Curvature.CurvatureCochain": {
        "namespace": "ProjectionObstruction.Curvature.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ("ProjectionObstruction.Curvature.CurvedDerivation", "ProjectionObstruction.Curvature.ReggeBianchi"),
    },
    "WitnessedDifference.ToleranceHolonomyBound": {
        "namespace": "WitnessedDifference.ToleranceHolonomyBound.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": (),
    },
    # Codex slice C (OBL-03): GEN-WDP-47 finite priced observation; core only, no Mathlib.
    "PricedObservation": {
        "namespace": "OmegaCodex.PricedObservation.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": (),
    },
    # Legacy integration wave 3 (19L57G1@217130a, H3V7N5QF@e38945d); core only, no Mathlib.
    "WitnessedDifference.ProbeAcquisition": {
        "namespace": "WitnessedDifference.ProbeAcquisition.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ("WitnessedDifference.FamilyKnowledge",),
    },
    "WitnessedDifference.ScopedAuthorization": {
        "namespace": "WitnessedDifference.ScopedAuthorization.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ("WitnessedDifference.FamilyKnowledge",),
    },
    "WitnessedDifference.Regime4Uncollapse": {
        "namespace": "WitnessedDifference.Regime4Uncollapse.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ("Regime4Renaming",),
    },
    "WitnessedDifference.PathDependentCost": {
        "namespace": "WitnessedDifference.PathDependentCost.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": (),
    },
    "WitnessedDifference.PrefixThreads": {
        "namespace": "WitnessedDifference.PrefixThreads.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ("WitnessedDifference.ObserverResolution",),
    },
    "WitnessedDifference.SimulationCycleCollapse": {
        "namespace": "WitnessedDifference.SimulationCycleCollapse.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ("InternalMetatheory",),
    },
    "WitnessedDifference.FootprintCommutation": {
        "namespace": "WitnessedDifference.FootprintCommutation.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ("WitnessedDifference.GuardedHistoryCoherence",),
    },
    "WitnessedDifference.CancellationCertificate": {
        "namespace": "WitnessedDifference.CancellationCertificate.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": (),
    },
    "WitnessedDifference.FamilyClosureNaturality": {
        "namespace": "WitnessedDifference.FamilyClosureNaturality.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": (),
    },
    "WitnessedDifference.FamilyEmbedding": {
        "namespace": "WitnessedDifference.FamilyEmbedding.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ("WitnessedDifference.FamilyClosureNaturality",),
    },
    "WitnessedDifference.NaturalSectionHolonomy": {
        "namespace": "WitnessedDifference.NaturalSectionHolonomy.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ("WitnessedDifference.FamilyClosureNaturality",),
    },
    "WitnessedDifference.ChordSquareRepairPrice": {
        "namespace": "WitnessedDifference.ChordSquareRepairPrice.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ("WitnessedDifference.NaturalSectionHolonomy",),
    },
    "WitnessedDifference.RungRoundCounts": {
        "namespace": "WitnessedDifference.RungRoundCounts.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ("WitnessedDifference.RungIso",),
    },
    "WitnessedDifference.GenesisIsoTransport": {
        "namespace": "WitnessedDifference.GenesisIsoTransport.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ("WitnessedDifference.RungIso",),
    },
    "WitnessedDifference.StakeDemandInertia": {
        "namespace": "WitnessedDifference.StakeDemandInertia.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ("WitnessedDifference.RungIso",),
    },
    "WitnessedDifference.TwoNessFloor": {
        "namespace": "WitnessedDifference.TwoNessFloor.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ("WitnessedDifference.RungIso",),
    },
    "WitnessedDifference.SeparationNeedsMention": {
        "namespace": "WitnessedDifference.SeparationNeedsMention.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ("WitnessedDifference.RungIso",),
    },
    "WitnessedDifference.RungSuccessionCount": {
        "namespace": "WitnessedDifference.RungSuccessionCount.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ("WitnessedDifference.RungRoundCounts",),
    },
    "WitnessedDifference.BinaryVisibility": {
        "namespace": "WitnessedDifference.BinaryVisibility.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ("WitnessedDifference.RungIso",),
    },
    "WitnessedDifference.RungAutomorphismMeet": {
        "namespace": "WitnessedDifference.RungAutomorphismMeet.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ("WitnessedDifference.GenesisIsoTransport",),
    },
    "WitnessedDifference.LawfulDiagonal": {
        "namespace": "WitnessedDifference.LawfulDiagonal.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ("InternalMetatheory",),
    },
    "InterpreterVerdict": {
        "namespace": "OmegaCodex.InterpreterVerdict.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ("InternalMetatheory", "PrimitiveDifference", "WitnessedDifference.LawfulDiagonal"),
    },
    "WitnessedDifference.FeedbackRecordCost": {
        "namespace": "WitnessedDifference.FeedbackRecordCost.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ("WitnessedDifference.TwoRelationChangeCost",),
    },
    "WitnessedDifference.FeedbackRecordReach": {
        "namespace": "WitnessedDifference.FeedbackRecordReach.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ("WitnessedDifference.FeedbackRecordCost",),
    },
    "WitnessedDifference.IdentificationUndo": {
        "namespace": "WitnessedDifference.IdentificationUndo.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ("WitnessedDifference.TwoRelationChangeCost",),
    },
    "WitnessedDifference.CarryingMapObstruction": {
        "namespace": "WitnessedDifference.CarryingMapObstruction.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ("WitnessedDifference.IdentificationObstruction",),
    },
    "WitnessedDifference.FilledMarkCost": {
        "namespace": "WitnessedDifference.FilledMarkCost.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ("WitnessedDifference.GaugeCostDistance",),
    },
    "WitnessedDifference.AdditiveReachContainment": {
        "namespace": "WitnessedDifference.AdditiveReachContainment.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ("InternalMetatheory",),
    },
    # LGGR/PFP/CW integration wave B (LGGR@0b026fa, PFP@8050c66, CW@15df75f).
    "ProjectionObstruction.DualWitness.CertificateCountermodels": {
        "namespace": "ProjectionObstruction.DualWitness.CertificateCountermodels.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ("ProjectionObstruction.DualWitness.GeneralCertificate",),
    },
    "WitnessedDifference.ObserverCoverage": {
        "namespace": "WitnessedDifference.ObserverCoverage.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": (),
    },
    "WitnessedDifference.AdaptiveQueryBudget": {
        "namespace": "WitnessedDifference.AdaptiveQueryBudget.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": (),
    },
    "WitnessedDifference.FiberMinimaxAcceptor": {
        "namespace": "WitnessedDifference.FiberMinimaxAcceptor.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ("WitnessedDifference.ComponentReports",),
    },
    "ReportGroundedImprovement": {
        "namespace": "OmegaCodex.ReportGroundedImprovement.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ("ProfilePreorderAndGenerator",),
    },
    "WitnessedDifference.SignedGraphBalance": {
        "namespace": "WitnessedDifference.SignedGraphBalance.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": (),
    },
    "WitnessedDifference.InvolutionCancellation": {
        "namespace": "WitnessedDifference.InvolutionCancellation.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": (),
    },
    "WitnessedDifference.DetectorAdmissionLemmas": {
        "namespace": "WitnessedDifference.DetectorAdmissionLemmas.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": (),
    },
    "WitnessedDifference.KernelJoin": {
        "namespace": "WitnessedDifference.KernelJoin.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ("WitnessedDifference.ObserverResolution",),
    },
    "WitnessedDifference.AnnulusRepairMinimum": {
        "namespace": "WitnessedDifference.AnnulusRepairMinimum.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ("WitnessedDifference.Obstruction",),
    },
    "WitnessedDifference.RecordDetermination": {
        "namespace": "WitnessedDifference.RecordDetermination.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ("WitnessedDifference.UniversalImageDescent",),
    },
    "WitnessedDifference.TseitinParity": {
        "namespace": "WitnessedDifference.TseitinParity.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ("WitnessedDifference.ContextParityCertificates",),
    },
    "WitnessedDifference.EvaluatorGluingDefect": {
        "namespace": "WitnessedDifference.EvaluatorGluingDefect.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": (),
    },
    "WitnessedDifference.CompletionRelativeObstruction": {
        "namespace": "WitnessedDifference.CompletionRelativeObstruction.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": (),
    },
    "WitnessedDifference.CfNegativeMassFixtures": {
        "namespace": "WitnessedDifference.CfNegativeMassFixtures.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": (),
    },
    "FiniteToContinuum.FiniteCyclicDuality": {
        "namespace": "FiniteToContinuum.FiniteCyclicDuality.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": (),
    },
    "FiniteToContinuum.CharacterOrthogonality": {
        "namespace": "FiniteToContinuum.CharacterOrthogonality.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": (),
    },
    "FiniteToContinuum.DyadicCharacterStabilization": {
        "namespace": "FiniteToContinuum.DyadicCharacterStabilization.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ('FiniteToContinuum.CharacterOrthogonality',),
    },
    "FiniteToContinuum.DyadicDualThreads": {
        "namespace": "FiniteToContinuum.DyadicDualThreads.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ('WitnessedDifference.DyadicPresentation',),
    },
    "FiniteToContinuum.CochainSymmetry": {
        "namespace": "FiniteToContinuum.CochainSymmetry.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": (),
    },
    "FiniteToContinuum.EnclosureAlgebra": {
        "namespace": "FiniteToContinuum.EnclosureAlgebra.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": (),
    },
    "Computation.Rewriting": {
        "namespace": "OmegaCodex.Computation.Rewriting.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": (),
    },
    "Computation.BooleFromDifference": {
        "namespace": "OmegaCodex.Computation.BooleFromDifference.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ('PrimitiveDifference',),
    },
    "Computation.BinaryCoding": {
        "namespace": "OmegaCodex.Computation.BinaryCoding.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ('ProfilePreorderAndGenerator',),
    },
    "Computation.CircuitCounting": {
        "namespace": "OmegaCodex.Computation.CircuitCounting.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": (),
    },
    "Computation.WordRewriting": {
        "namespace": "OmegaCodex.Computation.WordRewriting.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ('Computation.Rewriting',),
    },
    "Computation.TuringRewriting": {
        "namespace": "OmegaCodex.Computation.TuringRewriting.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ('Computation.Rewriting',),
    },
    "Computation.DiagonalHalting": {
        "namespace": "OmegaCodex.Computation.DiagonalHalting.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ('Computation.Rewriting', 'WitnessedDifference.DiagonalFlip'),
    },
    "Computation.AuthorizationBoundary": {
        "namespace": "OmegaCodex.Computation.AuthorizationBoundary.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ('ZeroEquivalence',),
    },
    "Computation.AuthorizationMachines": {
        "namespace": "OmegaCodex.Computation.AuthorizationMachines.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": (),
    },
    "Computation.PolyTimeClasses": {
        "namespace": "OmegaCodex.Computation.PolyTimeClasses.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ('Computation.Rewriting',),
    },
    "Computation.TagColouring": {
        "namespace": "OmegaCodex.Computation.TagColouring.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ('WitnessedDifference.SignedGraphBalance',),
    },
    "Computation.SignedSumCount": {
        "namespace": "OmegaCodex.Computation.SignedSumCount.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": (),
    },
    "Computation.FaultToleranceRecurrences": {
        "namespace": "OmegaCodex.Computation.FaultToleranceRecurrences.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": (),
    },
    "WitnessedDifference.RelativePhaseWitness": {
        "namespace": "WitnessedDifference.RelativePhaseWitness.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ("WitnessedDifference.ProposalAdmissionBridge",
                    "WitnessedDifference.PhaseMultiplicity",
                    "WitnessedDifference.CycleL1Minimum"),
    },
    "WitnessedDifference.RelativeHolonomyBridge": {
        "namespace": "WitnessedDifference.RelativeHolonomyBridge.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ("WitnessedDifference.RelativePhaseWitness",),
    },
    "WitnessedDifference.LeibnizianGraph": {
        "namespace": "WitnessedDifference.LeibnizianGraph.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": (),
    },
    "WitnessedDifference.DiscreteFisher": {
        "namespace": "WitnessedDifference.DiscreteFisher.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": (),
    },
    "WitnessedDifference.ExchangeSignCharacter": {
        "namespace": "WitnessedDifference.ExchangeSignCharacter.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ("TorsorAndOperations", "FiniteToContinuum.FiniteCyclicDuality"),
    },
    "ProjectionObstruction.Curvature.GroupPlaquetteHolonomy": {
        "namespace": "ProjectionObstruction.Curvature.GroupPlaquetteHolonomy.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ('ProjectionObstruction.Curvature.SU2Curvature', 'WitnessedDifference.ChordSquareRepairPrice'),
    },
    "WitnessedDifference.WalkTransportCovariance": {
        "namespace": "WitnessedDifference.WalkTransportCovariance.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ('WitnessedDifference.NaturalSectionHolonomy',),
    },
    "WitnessedDifference.DiscreteHodgeSplit": {
        "namespace": "WitnessedDifference.DiscreteHodgeSplit.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": (),
    },
    "WitnessedDifference.ChshRepairFloor": {
        "namespace": "WitnessedDifference.ChshRepairFloor.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ('WitnessedDifference.EmpiricalModel', 'WitnessedDifference.EmpiricalRepair'),
    },
    "WitnessedDifference.ContextualFractionCertificates": {
        "namespace": "WitnessedDifference.ContextualFractionCertificates.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ('WitnessedDifference.CfNegativeMassFixtures', 'WitnessedDifference.EmpiricalRepair'),
    },
    "ProjectionObstruction.DualWitness.LinearCertificates": {
        "namespace": "ProjectionObstruction.DualWitness.LinearCertificates.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ('WitnessedDifference.EmpiricalRepair',),
    },
    "ProjectionObstruction.DualWitness.CombinatorialCertificates": {
        "namespace": "ProjectionObstruction.DualWitness.CombinatorialCertificates.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ('WitnessedDifference.EmpiricalRepair', 'ProjectionObstruction.DualWitness.LinearCertificates'),
    },
    "WitnessedDifference.TorsionPairingCertificate": {
        "namespace": "WitnessedDifference.TorsionPairingCertificate.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ('WitnessedDifference.WdpBatch2',),
    },
    "WitnessedDifference.ToricCodeSmallSurfaces": {
        "namespace": "WitnessedDifference.ToricCodeSmallSurfaces.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ('WitnessedDifference.ToricSyndromeCorrespondence', 'WitnessedDifference.WdpBatch2', 'WitnessedDifference.TseitinParity', 'WitnessedDifference.TorsionPairingCertificate'),
    },
    "WitnessedDifference.Z2Associator": {
        "namespace": "WitnessedDifference.Z2Associator.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": (),
    },
    "WitnessedDifference.ForwardDifferenceCertificates": {
        "namespace": "WitnessedDifference.ForwardDifferenceCertificates.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ('WitnessedDifference.FiniteHermitianization',),
    },
    "WitnessedDifference.PrefixEndpointAdmissibility": {
        "namespace": "WitnessedDifference.PrefixEndpointAdmissibility.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ('WitnessedDifference.ComponentReports',),
    },
    "SideRecordMinimum": {
        "namespace": "SideRecordMinimum.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ('ProfilePreorderAndGenerator', 'Computation.BinaryCoding', 'RetentionAndRefusal'),
    },
    "Computation.SeparatedWordsStateBound": {
        "namespace": "OmegaCodex.Computation.SeparatedWordsStateBound.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ('WitnessedDifference.BehavioralQuotient', 'WitnessedDifference.ObserverResolution'),
    },
    "Computation.SortingNetworkObstructions": {
        "namespace": "OmegaCodex.Computation.SortingNetworkObstructions.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": (),
    },
    "WitnessedDifference.MinkowskiRepair": {
        "namespace": "WitnessedDifference.MinkowskiRepair.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ('WitnessedDifference.CycleL1Minimum',),
    },
    "WitnessedDifference.AdjointProbing": {
        "namespace": "WitnessedDifference.AdjointProbing.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": (),
    },
    "WitnessedDifference.DetectorCarrierCollapse": {
        "namespace": "WitnessedDifference.DetectorCarrierCollapse.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ('WitnessedDifference.GuardedChainTransport', 'WitnessedDifference.GenesisIncidence'),
    },
    "WitnessedDifference.ZeroObstructionWithoutFidelity": {
        "namespace": "WitnessedDifference.ZeroObstructionWithoutFidelity.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ('WitnessedDifference.BalancePreservingEdits', 'WitnessedDifference.Obstruction', 'WitnessedDifference.CycleL1Minimum'),
    },
    "WitnessedDifference.ForcedSignSlackness": {
        "namespace": "WitnessedDifference.ForcedSignSlackness.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ('WitnessedDifference.Obstruction',),
    },
    "WitnessedDifference.HollowSphereDualities": {
        "namespace": "WitnessedDifference.HollowSphereDualities.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ('WitnessedDifference.HigherSimplicialCohomology',),
    },
    "WitnessedDifference.RationalRepairMinima": {
        "namespace": "WitnessedDifference.RationalRepairMinima.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ('WitnessedDifference.AnnulusRepairMinimum', 'ProjectionObstruction.DualWitness.CertificateCountermodels', 'ProjectionObstruction.DualWitness.GeneralCertificate', 'ProjectionObstruction.DualWitness.ZeroGap', 'WitnessedDifference.Obstruction'),
    },
    "WitnessedDifference.DecoderMinimax": {
        "namespace": "WitnessedDifference.DecoderMinimax.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ('WitnessedDifference.ComponentReports', 'WitnessedDifference.FiberMinimaxAcceptor'),
    },
    "WitnessedDifference.PrimitivePassage": {
        "namespace": "WitnessedDifference.PrimitivePassage.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ("PrimitiveDifference",),
    },
    "WitnessedDifference.SinkTotalisedDynamics": {
        "namespace": "WitnessedDifference.SinkTotalisedDynamics.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ("WitnessedDifference.BehavioralQuotient",
                    "WitnessedDifference.FiniteDistinction",
                    "WitnessedDifference.GuardedHistoryCoherence"),
    },
    "WitnessedDifference.SignatureCensus": {
        "namespace": "WitnessedDifference.SignatureCensus.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ("WitnessedDifference.FunctionalClassification",),
    },
    "WitnessedDifference.SmithCertificate": {
        "namespace": "WitnessedDifference.SmithCertificate.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ("WitnessedDifference.WdpBatch2",),
    },
    "WitnessedDifference.F2WitnessTrichotomy": {
        "namespace": "WitnessedDifference.F2WitnessTrichotomy.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ("WitnessedDifference.FiniteWindowObstruction",),
    },
    "WitnessedDifference.GammaReconciliation": {
        "namespace": "WitnessedDifference.GammaReconciliation.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ("ProjectionObstruction.DualWitness.GeneralCertificate",
                    "WitnessedDifference.ComponentRepair"),
    },
    "WitnessedDifference.GroupoidCoordinates": {
        "namespace": "WitnessedDifference.GroupoidCoordinates.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ("TorsorAndOperations",),
    },
    "WitnessedDifference.PointingFloor": {
        "namespace": "WitnessedDifference.PointingFloor.",
        "allowed_axioms": {"propext"},
        "imports": ("WitnessedDifference.NineReadings",
                    "WitnessedDifference.PointedInitiality"),
    },
    "WitnessedDifference.MorphismClasses": {
        "namespace": "WitnessedDifference.MorphismClasses.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ("WitnessedDifference.PointedInitiality",),
    },
    "WitnessedDifference.Beginning": {
        "namespace": "WitnessedDifference.Beginning.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ("WitnessedDifference.PointingFloor",),
    },
    # Rungs 1 and 2 of the Codex spine (OWE-44, two-ness, pointing as data, OWE-45).
    "WitnessedDifference.LocatedCellPrices": {
        "namespace": "WitnessedDifference.LocatedCellPrices.",
        "allowed_axioms": {"propext"},
        "imports": ("WitnessedDifference.PointingFloor",),
    },
    "WitnessedDifference.TwonessSupply": {
        "namespace": "WitnessedDifference.TwonessSupply.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ("WitnessedDifference.LocatedCellPrices",),
    },
    "WitnessedDifference.PointingExtraction": {
        "namespace": "WitnessedDifference.PointingExtraction.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ("WitnessedDifference.LocatedCellPrices",),
    },
    "WitnessedDifference.HornAbovePointConverse": {
        "namespace": "WitnessedDifference.HornAbovePointConverse.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ("HornSoundnessTransfer",),
    },
    "WitnessedDifference.TsirelsonOperatorSOS": {
        "namespace": "WitnessedDifference.TsirelsonOperatorSOS.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ("WitnessedDifference.ComponentQuantum", "OmegaCodex.Bridge"),
    },
    "WitnessedDifference.NoCloningStorage": {
        "namespace": "WitnessedDifference.NoCloningStorage.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ("WitnessedDifference.GaussianIntQuantumReadout",),
    },
    "WitnessedDifference.LocalTomographyTensor": {
        "namespace": "WitnessedDifference.LocalTomographyTensor.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ("WitnessedDifference.WdpBatch10",),
    },
    "WitnessedDifference.PauliStrings": {
        "namespace": "WitnessedDifference.PauliStrings.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": (),
    },
    "WitnessedDifference.CarJordanWigner": {
        "namespace": "WitnessedDifference.CarJordanWigner.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ("WitnessedDifference.PauliStrings", "WitnessedDifference.ClassicalCorner"),
    },
    "WitnessedDifference.DropOneImports": {
        "namespace": "WitnessedDifference.DropOneImports.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ("WitnessedDifference.ClassicalCorner", "WitnessedDifference.ComponentQuantum"),
    },
    "WitnessedDifference.ShadowPhaseBlindDescent": {
        "namespace": "WitnessedDifference.ShadowPhaseBlindDescent.",
        "allowed_axioms": {"propext", "Quot.sound"},
        "imports": ("WitnessedDifference.ClassicalCorner",),
    },
}


RECEIPTS = {
    "OccurrenceLadder": "docs/occurrence_ladder_verification.json",
    "PrimitiveDifference": "docs/primitive_difference_verification.json",
    "MirrorNonIdentification": "docs/mirror_non_identification_verification.json",
    "ZeroEquivalence": "docs/zero_equivalence_verification.json",
    "TorsorAndOperations": "docs/torsor_and_operations_verification.json",
    "MinimalSeparation": "docs/minimal_separation_verification.json",
    "RetentionAndRefusal": "docs/retention_and_refusal_verification.json",
    "LocalGlobalObstruction": "docs/local_global_obstruction_verification.json",
    "InternalMetatheory": "docs/internal_metatheory_verification.json",
    "ProfilePreorderAndGenerator": "docs/profile_preorder_and_generator_verification.json",
    "WitnessedDifference.GenerativeHistoryCompression": "docs/wdp_generative_history_compression_verification.json",
    "WitnessedDifference.GenesisConstruction": "docs/wdp_genesis_construction_verification.json",
    "AdmissionReplay": "docs/admission_replay_verification.json",
    "WitnessedDifference.FiniteDistinction": "docs/wdp_finite_distinction_verification.json",
    "WitnessedDifference.RelationalRetention": "docs/wdp_relational_retention_verification.json",
    "WitnessedDifference.RetentionChoices": "docs/wdp_retention_choices_verification.json",
    "WitnessedDifference.Source25PairTransport": "docs/wdp_source25_pair_transport_verification.json",
    "WitnessedDifference.CochainTransport": "docs/wdp_cochain_transport_verification.json",
    "WitnessedDifference.BehavioralQuotient": "docs/wdp_behavioral_quotient_verification.json",
    "WitnessedDifference.ContextReflection": "docs/wdp_context_reflection_verification.json",
    "WitnessedDifference.FaithfulRepresentation": "docs/wdp_faithful_representation_verification.json",
    "WitnessedDifference.GuardedHistoryCoherence": "docs/wdp_guarded_history_coherence_verification.json",
    "WitnessedDifference.ObserverDescent": "docs/wdp_observer_descent_verification.json",
    "WitnessedDifference.OriginalGenesisObserver": "docs/wdp_original_genesis_observer_verification.json",
    "WitnessedDifference.PrimitiveAdmissionFloor": "docs/wdp_primitive_admission_floor_verification.json",
    "WitnessedDifference.PrimitiveContextFloor": "docs/wdp_primitive_context_floor_verification.json",
    "WitnessedDifference.RootGaugeNormalization": "docs/wdp_root_gauge_normalization_verification.json",
    "WitnessedDifference.SparseChainTransportBounds": "docs/wdp_sparse_chain_transport_bounds_verification.json",
    "WitnessedDifference.TrotterCharPoly": "docs/wdp_trotter_char_poly_verification.json",
    "WitnessedDifference.WdpBatch9": "docs/wdp_batch9_verification.json",
    "WitnessedDifference.Obstruction": "docs/wdp_obstruction_verification.json",
    "WitnessedDifference.LocalCompatibility": "docs/wdp_local_compatibility_verification.json",
    "WitnessedDifference.DiscreteGaussBonnet": "docs/wdp_discrete_gauss_bonnet_verification.json",
    "WitnessedDifference.FiniteWindowObstruction": "docs/wdp_finite_window_obstruction_verification.json",
    "WitnessedDifference.HigherSimplicialCohomology": "docs/wdp_higher_simplicial_cohomology_verification.json",
    "WitnessedDifference.BridgeObligationReductions": "docs/wdp_bridge_obligation_reductions_verification.json",
    "WitnessedDifference.WdpBatch13": "docs/wdp_batch13_verification.json",
    "WitnessedDifference.WdpBatch12": "docs/wdp_batch12_verification.json",
    "WitnessedDifference.WdpBatch11": "docs/wdp_batch11_verification.json",
    "WitnessedDifference.WdpBatch10": "docs/wdp_batch10_verification.json",
    "WitnessedDifference.BalancePreservingEdits": "docs/wdp_balance_preserving_edits_verification.json",
    "WitnessedDifference.AdmissionCount": "docs/wdp_admission_count_verification.json",
    "WitnessedDifference.FunctionalClassification": "docs/wdp_functional_classification_verification.json",
    "WitnessedDifference.SelfReferenceBridges": "docs/wdp_self_reference_bridges_verification.json",
    "WitnessedDifference.DyadicPresentation": "docs/wdp_dyadic_presentation_verification.json",
    "WitnessedDifference.FiniteConstraintRepresentation": "docs/wdp_finite_constraint_representation_verification.json",
    "WitnessedDifference.MeronThermoLimitConstants": "docs/wdp_meron_thermo_limit_constants_verification.json",
    "WitnessedDifference.MarkedGaugeTransport": "docs/wdp_marked_gauge_transport_verification.json",
    "WitnessedDifference.ComplexTensorBalancing": "docs/wdp_complex_tensor_balancing_verification.json",
    "WitnessedDifference.GaussianIntQuantumReadout": "docs/wdp_gaussian_int_quantum_readout_verification.json",
    "WitnessedDifference.DaggerObserverPairing": "docs/wdp_dagger_observer_pairing_verification.json",
    "WitnessedDifference.AdditiveTensorCompletion": "docs/wdp_additive_tensor_completion_verification.json",
    "WitnessedDifference.ObserverAdapterCompleteness": "docs/wdp_observer_adapter_completeness_verification.json",
    "WitnessedDifference.FoundationalBridges": "docs/wdp_foundational_bridges_verification.json",
    "WitnessedDifference.GuardedScheduleTopology": "docs/wdp_guarded_schedule_topology_verification.json",
    "WitnessedDifference.CountingCost": "docs/wdp_counting_cost_verification.json",
    "WitnessedDifference.CountingFailure": "docs/wdp_counting_failure_verification.json",
    "WitnessedDifference.ReadoutPlurality": "docs/wdp_readout_plurality_verification.json",
    "WitnessedDifference.BookkeepingObstruction": "docs/wdp_bookkeeping_obstruction_verification.json",
    "WitnessedDifference.TwoMoves": "docs/wdp_two_moves_verification.json",
    "WitnessedDifference.Descent": "docs/wdp_descent_verification.json",
    "WitnessedDifference.Difference": "docs/wdp_difference_verification.json",
    "WitnessedDifference.Measurement": "docs/wdp_measurement_verification.json",
    "WitnessedDifference.Observer": "docs/wdp_observer_verification.json",
    "WitnessedDifference.ObserverResolution": "docs/wdp_observer_resolution_verification.json",
    "WitnessedDifference.PacketAdapter": "docs/wdp_packet_adapter_verification.json",
    "WitnessedDifference.PointedRelation": "docs/wdp_pointed_relation_verification.json",
    "WitnessedDifference.Probability": "docs/wdp_probability_verification.json",
    "WitnessedDifference.ReconstructionClassification": "docs/wdp_reconstruction_classification_verification.json",
    "WitnessedDifference.SemiringCoarseGraining": "docs/wdp_semiring_coarse_graining_verification.json",
    "WitnessedDifference.Succession": "docs/wdp_succession_verification.json",
    "WitnessedDifference.Symmetry": "docs/wdp_symmetry_verification.json",
    "WitnessedDifference.WdpBatch6": "docs/wdp_batch6_verification.json",
    "ProjectionObstruction.CAQD.Core": "docs/po_caqd_core_verification.json",
    "ProjectionObstruction.CAQD.Duhamel": "docs/po_caqd_duhamel_verification.json",
    "ProjectionObstruction.Curvature.CurvedDerivation": "docs/po_curvature_curved_derivation_verification.json",
    "ProjectionObstruction.DualWitness.WeakDuality": "docs/po_dual_witness_weak_duality_verification.json",
    "ProjectionObstruction.DualWitness.ZeroGap": "docs/po_dual_witness_zero_gap_verification.json",
    "ProjectionObstruction.Factorization.AuthorizationBoundary": "docs/po_factorization_authorization_boundary_verification.json",
    "ProjectionObstruction.Factorization.ProjectionFactor": "docs/po_factorization_projection_factor_verification.json",
    "ProjectionObstruction.Factorization.ShortTimeJets": "docs/po_factorization_short_time_jets_verification.json",
    "ProjectionObstruction.GaugeRigidity.CycleQuotient": "docs/po_gauge_rigidity_cycle_quotient_verification.json",
    "ProjectionObstruction.GaugeRigidity.DiscreteCoordinateL1": "docs/po_gauge_rigidity_discrete_coordinate_l1_verification.json",
    "ProjectionObstruction.HigherCell.Theorem41_Idempotence": "docs/po_higher_cell_theorem41_idempotence_verification.json",
    "ProjectionObstruction.OperatorNorm.SchattenOrthogonal": "docs/po_operator_norm_schatten_orthogonal_verification.json",
    "ProjectionObstruction.Presheaf.PrimeTriadRouter": "docs/po_presheaf_prime_triad_router_verification.json",
    "ProjectionObstruction.Presheaf.SheafContextuality": "docs/po_presheaf_sheaf_contextuality_verification.json",
    "ProjectionObstruction.Presheaf.StrictCompletion": "docs/po_presheaf_strict_completion_verification.json",
    "ProjectionObstruction.CAQD.ErrorBound": "docs/po_caqd_error_bound_verification.json",
    "ProjectionObstruction.CAQD.LocalDecomposition": "docs/po_caqd_local_decomposition_verification.json",
    "ProjectionObstruction.CAQD.ShortTimeRate": "docs/po_caqd_short_time_rate_verification.json",
    "ProjectionObstruction.Curvature.ReggeBianchi": "docs/po_curvature_regge_bianchi_verification.json",
    "ProjectionObstruction.Curvature.SU2Curvature": "docs/po_curvature_su2_curvature_verification.json",
    "ProjectionObstruction.Factorization.EvalAuthFactor": "docs/po_factorization_eval_auth_factor_verification.json",
    "ProjectionObstruction.HigherCell.Theorem42_Isolation": "docs/po_higher_cell_theorem42_isolation_verification.json",
    "WitnessedDifference.AmplitudeBridge": "docs/wdp_amplitude_bridge_verification.json",
    "WitnessedDifference.BeliefGameQuotient": "docs/wdp_belief_game_quotient_verification.json",
    "WitnessedDifference.CARResponseWitness": "docs/wdp_car_response_witness_verification.json",
    "WitnessedDifference.CertifiedPreservers": "docs/wdp_certified_preservers_verification.json",
    "WitnessedDifference.CertifiedProgress": "docs/wdp_certified_progress_verification.json",
    "WitnessedDifference.ClassicalCorner": "docs/wdp_classical_corner_verification.json",
    "WitnessedDifference.ClassicalPackage": "docs/wdp_classical_package_verification.json",
    "WitnessedDifference.ComplexGrowth": "docs/wdp_complex_growth_verification.json",
    "WitnessedDifference.ComponentCompletion": "docs/wdp_component_completion_verification.json",
    "WitnessedDifference.ComponentQuantum": "docs/wdp_component_quantum_verification.json",
    "WitnessedDifference.ComponentRepair": "docs/wdp_component_repair_verification.json",
    "WitnessedDifference.ComponentReports": "docs/wdp_component_reports_verification.json",
    "WitnessedDifference.Composition": "docs/wdp_composition_verification.json",
    "WitnessedDifference.Core": "docs/wdp_core_verification.json",
    "WitnessedDifference.DistinctImageCompletion": "docs/wdp_distinct_image_completion_verification.json",
    "WitnessedDifference.DyadicCompactOpen": "docs/wdp_dyadic_compact_open_verification.json",
    "WitnessedDifference.EmpiricalModel": "docs/wdp_empirical_model_verification.json",
    "WitnessedDifference.EmpiricalRepair": "docs/wdp_empirical_repair_verification.json",
    "WitnessedDifference.ExactProgressQuotient": "docs/wdp_exact_progress_quotient_verification.json",
    "WitnessedDifference.ExecutableReasoning": "docs/wdp_executable_reasoning_verification.json",
    "WitnessedDifference.FiniteHermitianization": "docs/wdp_finite_hermitianization_verification.json",
    "WitnessedDifference.FiniteProcessComposition": "docs/wdp_finite_process_composition_verification.json",
    "WitnessedDifference.FiniteRouting": "docs/wdp_finite_routing_verification.json",
    "WitnessedDifference.FiniteStateEffectReadout": "docs/wdp_finite_state_effect_readout_verification.json",
    "WitnessedDifference.GenesisIncidence": "docs/wdp_genesis_incidence_verification.json",
    "WitnessedDifference.GuardedChainTransport": "docs/wdp_guarded_chain_transport_verification.json",
    "WitnessedDifference.History": "docs/wdp_history_verification.json",
    "WitnessedDifference.InstrumentAdapter": "docs/wdp_instrument_adapter_verification.json",
    "WitnessedDifference.InstrumentRepeatability": "docs/wdp_instrument_repeatability_verification.json",
    "WitnessedDifference.Interference": "docs/wdp_interference_verification.json",
    "WitnessedDifference.LegacyObserverAdapters": "docs/wdp_legacy_observer_adapters_verification.json",
    "WitnessedDifference.LocalObservationCompletion": "docs/wdp_local_observation_completion_verification.json",
    "WitnessedDifference.NativeFutureCompression": "docs/wdp_native_future_compression_verification.json",
    "WitnessedDifference.PolicyObserverAdapter": "docs/wdp_policy_observer_adapter_verification.json",
    "WitnessedDifference.PresentationCompletion": "docs/wdp_presentation_completion_verification.json",
    "WitnessedDifference.PresentationDuality": "docs/wdp_presentation_duality_verification.json",
    "WitnessedDifference.ProjectiveFrameRigidity": "docs/wdp_projective_frame_rigidity_verification.json",
    "WitnessedDifference.ProposalAdmissionBridge": "docs/wdp_proposal_admission_bridge_verification.json",
    "WitnessedDifference.ProtectedCharacterQuotient": "docs/wdp_protected_character_quotient_verification.json",
    "WitnessedDifference.QuantumImports": "docs/wdp_quantum_imports_verification.json",
    "WitnessedDifference.RationalPhaseBoundary": "docs/wdp_rational_phase_boundary_verification.json",
    "WitnessedDifference.RationalUnitaryReachability": "docs/wdp_rational_unitary_reachability_verification.json",
    "WitnessedDifference.RefinementFactorization": "docs/wdp_refinement_factorization_verification.json",
    "WitnessedDifference.RejectionReuse": "docs/wdp_rejection_reuse_verification.json",
    "WitnessedDifference.RelationLaws": "docs/wdp_relation_laws_verification.json",
    "WitnessedDifference.Routing": "docs/wdp_routing_verification.json",
    "WitnessedDifference.SemiringTransport": "docs/wdp_semiring_transport_verification.json",
    "WitnessedDifference.ToleranceAdapter": "docs/wdp_tolerance_adapter_verification.json",
    "WitnessedDifference.ToricSyndromeCorrespondence": "docs/wdp_toric_syndrome_correspondence_verification.json",
    "WitnessedDifference.TransferLaws": "docs/wdp_transfer_laws_verification.json",
    "WitnessedDifference.TrotterObservableFiltering": "docs/wdp_trotter_observable_filtering_verification.json",
    "WitnessedDifference.WdpBatch2": "docs/wdp_batch2_verification.json",
    "WitnessedDifference.WdpBatch3": "docs/wdp_batch3_verification.json",
    "WitnessedDifference.WdpBatch4": "docs/wdp_batch4_verification.json",
    "WitnessedDifference.WdpBatch5": "docs/wdp_batch5_verification.json",
    "WitnessedDifference.WdpBatch7": "docs/wdp_batch7_verification.json",
    "WitnessedDifference.WdpBatch8": "docs/wdp_batch8_verification.json",
    "WitnessedDifference.WitnessedReasoning": "docs/wdp_witnessed_reasoning_verification.json",
    "OmegaCodex.Core": "docs/omega_codex_core_verification.json",
    "OmegaCodex.Recovery": "docs/omega_codex_recovery_verification.json",
    "OmegaCodex.Bridge": "docs/omega_codex_bridge_verification.json",
    "WitnessedDifference.IdentificationObstruction": "docs/wdp_identification_obstruction_verification.json",
    "WitnessedDifference.PairExcessCost": "docs/wdp_pair_excess_cost_verification.json",
    "WitnessedDifference.LocalToGlobalConfluence": "docs/wdp_local_to_global_confluence_verification.json",
    "WitnessedDifference.ApartnessSchemaPrices": "docs/wdp_apartness_schema_prices_verification.json",
    "WitnessedDifference.GeneralBoundaryCancellation": "docs/wdp_general_boundary_cancellation_verification.json",
    "RequirementChannel": "docs/requirement_channel_verification.json",
    "AdmissionAcyclicity": "docs/admission_acyclicity_verification.json",
    "WitnessedDifference.CabelloParity": "docs/wdp_cabello_parity_verification.json",
    # Legacy integration wave 2 (19L57G1@217130a, H3V7N5QF@e38945d); core only, no Mathlib.
    "WitnessedDifference.ObstructionReadings": "docs/wdp_obstruction_readings_verification.json",
    "WitnessedDifference.ObstructionProtocolWitnesses": "docs/wdp_obstruction_protocol_witnesses_verification.json",
    "WitnessedDifference.GaugeCostDistance": "docs/wdp_gauge_cost_distance_verification.json",
    "WitnessedDifference.TriangleBlindness": "docs/wdp_triangle_blindness_verification.json",
    "WitnessedDifference.TwoRelationChangeCost": "docs/wdp_two_relation_change_cost_verification.json",
    "LocalStrategyCapacity": "docs/local_strategy_capacity_verification.json",
    "WitnessedDifference.FamilyKnowledge": "docs/wdp_family_knowledge_verification.json",
    "WitnessedDifference.PointedInitiality": "docs/wdp_pointed_initiality_verification.json",
    "WitnessedDifference.NineReadings": "docs/wdp_nine_readings_verification.json",
    "RuleCoverageBlindness": "docs/rule_coverage_blindness_verification.json",
    "Regime4Renaming": "docs/regime4_renaming_verification.json",
    "WitnessedDifference.RungIso": "docs/wdp_rung_iso_verification.json",
    "WitnessedDifference.DiscreteNoetherLadder": "docs/wdp_discrete_noether_ladder_verification.json",
    "WitnessedDifference.DiagonalFlip": "docs/wdp_diagonal_flip_verification.json",
    "WitnessedDifference.ObserverRedundancy": "docs/wdp_observer_redundancy_verification.json",
    "WitnessedDifference.ObserverVisibility": "docs/wdp_observer_visibility_verification.json",
    "WitnessedDifference.PhaseMultiplicity": "docs/wdp_phase_multiplicity_verification.json",
    "HornSoundnessTransfer": "docs/horn_soundness_transfer_verification.json",
    "WitnessedDifference.FiniteCommutatorTrace": "docs/wdp_finite_commutator_trace_verification.json",
    # LGGR/PFP/CW integration wave A (LGGR@0b026fa, PFP@8050c66, CW@15df75f).
    "WitnessedDifference.CycleL1Minimum": "docs/wdp_cycle_l1_minimum_verification.json",
    "ProjectionObstruction.DualWitness.GeneralCertificate": "docs/po_dual_witness_general_certificate_verification.json",
    "WitnessedDifference.ContextParityCertificates": "docs/wdp_context_parity_certificates_verification.json",
    "WitnessedDifference.ActionSufficiency": "docs/wdp_action_sufficiency_verification.json",
    "WitnessedDifference.UniversalImageDescent": "docs/wdp_universal_image_descent_verification.json",
    "WitnessedDifference.RepresentativeCalibration": "docs/wdp_representative_calibration_verification.json",
    "ProjectionObstruction.Curvature.CurvatureCochain": "docs/po_curvature_curvature_cochain_verification.json",
    "WitnessedDifference.ToleranceHolonomyBound": "docs/wdp_tolerance_holonomy_bound_verification.json",
    "PricedObservation": "docs/priced_observation_verification.json",
    # Legacy integration wave 3 (19L57G1@217130a, H3V7N5QF@e38945d).
    "WitnessedDifference.ProbeAcquisition": "docs/wdp_probe_acquisition_verification.json",
    "WitnessedDifference.ScopedAuthorization": "docs/wdp_scoped_authorization_verification.json",
    "WitnessedDifference.Regime4Uncollapse": "docs/wdp_regime4_uncollapse_verification.json",
    "WitnessedDifference.PathDependentCost": "docs/wdp_path_dependent_cost_verification.json",
    "WitnessedDifference.PrefixThreads": "docs/wdp_prefix_threads_verification.json",
    "WitnessedDifference.SimulationCycleCollapse": "docs/wdp_simulation_cycle_collapse_verification.json",
    "WitnessedDifference.FootprintCommutation": "docs/wdp_footprint_commutation_verification.json",
    "WitnessedDifference.CancellationCertificate": "docs/wdp_cancellation_certificate_verification.json",
    "WitnessedDifference.FamilyClosureNaturality": "docs/wdp_family_closure_naturality_verification.json",
    "WitnessedDifference.FamilyEmbedding": "docs/wdp_family_embedding_verification.json",
    "WitnessedDifference.NaturalSectionHolonomy": "docs/wdp_natural_section_holonomy_verification.json",
    "WitnessedDifference.ChordSquareRepairPrice": "docs/wdp_chord_square_repair_price_verification.json",
    "WitnessedDifference.RungRoundCounts": "docs/wdp_rung_round_counts_verification.json",
    "WitnessedDifference.GenesisIsoTransport": "docs/wdp_genesis_iso_transport_verification.json",
    "WitnessedDifference.StakeDemandInertia": "docs/wdp_stake_demand_inertia_verification.json",
    "WitnessedDifference.TwoNessFloor": "docs/wdp_two_ness_floor_verification.json",
    "WitnessedDifference.SeparationNeedsMention": "docs/wdp_separation_needs_mention_verification.json",
    "WitnessedDifference.RungSuccessionCount": "docs/wdp_rung_succession_count_verification.json",
    "WitnessedDifference.BinaryVisibility": "docs/wdp_binary_visibility_verification.json",
    "WitnessedDifference.RungAutomorphismMeet": "docs/wdp_rung_automorphism_meet_verification.json",
    "WitnessedDifference.LawfulDiagonal": "docs/wdp_lawful_diagonal_verification.json",
    "InterpreterVerdict": "docs/interpreter_verdict_verification.json",
    "WitnessedDifference.FeedbackRecordCost": "docs/wdp_feedback_record_cost_verification.json",
    "WitnessedDifference.FeedbackRecordReach": "docs/wdp_feedback_record_reach_verification.json",
    "WitnessedDifference.IdentificationUndo": "docs/wdp_identification_undo_verification.json",
    "WitnessedDifference.CarryingMapObstruction": "docs/wdp_carrying_map_obstruction_verification.json",
    "WitnessedDifference.FilledMarkCost": "docs/wdp_filled_mark_cost_verification.json",
    "WitnessedDifference.AdditiveReachContainment": "docs/wdp_additive_reach_containment_verification.json",
    # LGGR/PFP/CW integration wave B (LGGR@0b026fa, PFP@8050c66, CW@15df75f).
    "ProjectionObstruction.DualWitness.CertificateCountermodels": "docs/po_dual_witness_certificate_countermodels_verification.json",
    "WitnessedDifference.ObserverCoverage": "docs/wdp_observer_coverage_verification.json",
    "WitnessedDifference.AdaptiveQueryBudget": "docs/wdp_adaptive_query_budget_verification.json",
    "WitnessedDifference.FiberMinimaxAcceptor": "docs/wdp_fiber_minimax_acceptor_verification.json",
    "ReportGroundedImprovement": "docs/report_grounded_improvement_verification.json",
    "WitnessedDifference.SignedGraphBalance": "docs/wdp_signed_graph_balance_verification.json",
    "WitnessedDifference.InvolutionCancellation": "docs/wdp_involution_cancellation_verification.json",
    "WitnessedDifference.DetectorAdmissionLemmas": "docs/wdp_detector_admission_lemmas_verification.json",
    "WitnessedDifference.KernelJoin": "docs/wdp_kernel_join_verification.json",
    "WitnessedDifference.AnnulusRepairMinimum": "docs/wdp_annulus_repair_minimum_verification.json",
    "WitnessedDifference.RecordDetermination": "docs/wdp_record_determination_verification.json",
    "WitnessedDifference.TseitinParity": "docs/wdp_tseitin_parity_verification.json",
    "WitnessedDifference.EvaluatorGluingDefect": "docs/wdp_evaluator_gluing_defect_verification.json",
    "WitnessedDifference.CompletionRelativeObstruction": "docs/wdp_completion_relative_obstruction_verification.json",
    "WitnessedDifference.CfNegativeMassFixtures": "docs/wdp_cf_negative_mass_fixtures_verification.json",
    "FiniteToContinuum.FiniteCyclicDuality": "docs/ftc_finite_cyclic_duality_verification.json",
    "FiniteToContinuum.CharacterOrthogonality": "docs/ftc_character_orthogonality_verification.json",
    "FiniteToContinuum.DyadicCharacterStabilization": "docs/ftc_dyadic_character_stabilization_verification.json",
    "FiniteToContinuum.DyadicDualThreads": "docs/ftc_dyadic_dual_threads_verification.json",
    "FiniteToContinuum.CochainSymmetry": "docs/ftc_cochain_symmetry_verification.json",
    "FiniteToContinuum.EnclosureAlgebra": "docs/ftc_enclosure_algebra_verification.json",
    "Computation.Rewriting": "docs/computation_rewriting_verification.json",
    "Computation.BooleFromDifference": "docs/computation_boole_from_difference_verification.json",
    "Computation.BinaryCoding": "docs/computation_binary_coding_verification.json",
    "Computation.CircuitCounting": "docs/computation_circuit_counting_verification.json",
    "Computation.WordRewriting": "docs/computation_word_rewriting_verification.json",
    "Computation.TuringRewriting": "docs/computation_turing_rewriting_verification.json",
    "Computation.DiagonalHalting": "docs/computation_diagonal_halting_verification.json",
    "Computation.AuthorizationBoundary": "docs/computation_authorization_boundary_verification.json",
    "Computation.AuthorizationMachines": "docs/computation_authorization_machines_verification.json",
    "Computation.PolyTimeClasses": "docs/computation_poly_time_classes_verification.json",
    "Computation.TagColouring": "docs/computation_tag_colouring_verification.json",
    "Computation.SignedSumCount": "docs/computation_signed_sum_count_verification.json",
    "Computation.FaultToleranceRecurrences": "docs/computation_fault_tolerance_recurrences_verification.json",
    "WitnessedDifference.RelativePhaseWitness": "docs/wdp_relative_phase_witness_verification.json",
    "WitnessedDifference.RelativeHolonomyBridge": "docs/wdp_relative_holonomy_bridge_verification.json",
    "WitnessedDifference.LeibnizianGraph": "docs/wdp_leibnizian_graph_verification.json",
    "WitnessedDifference.DiscreteFisher": "docs/wdp_discrete_fisher_verification.json",
    "WitnessedDifference.ExchangeSignCharacter": "docs/wdp_exchange_sign_character_verification.json",
    "ProjectionObstruction.Curvature.GroupPlaquetteHolonomy": "docs/po_curvature_group_plaquette_holonomy_verification.json",
    "WitnessedDifference.WalkTransportCovariance": "docs/wdp_walk_transport_covariance_verification.json",
    "WitnessedDifference.DiscreteHodgeSplit": "docs/wdp_discrete_hodge_split_verification.json",
    "WitnessedDifference.ChshRepairFloor": "docs/wdp_chsh_repair_floor_verification.json",
    "WitnessedDifference.ContextualFractionCertificates": "docs/wdp_contextual_fraction_certificates_verification.json",
    "ProjectionObstruction.DualWitness.LinearCertificates": "docs/po_dual_witness_linear_certificates_verification.json",
    "ProjectionObstruction.DualWitness.CombinatorialCertificates": "docs/po_dual_witness_combinatorial_certificates_verification.json",
    "WitnessedDifference.TorsionPairingCertificate": "docs/wdp_torsion_pairing_certificate_verification.json",
    "WitnessedDifference.ToricCodeSmallSurfaces": "docs/wdp_toric_code_small_surfaces_verification.json",
    "WitnessedDifference.Z2Associator": "docs/wdp_z2_associator_verification.json",
    "WitnessedDifference.ForwardDifferenceCertificates": "docs/wdp_forward_difference_certificates_verification.json",
    "WitnessedDifference.PrefixEndpointAdmissibility": "docs/wdp_prefix_endpoint_admissibility_verification.json",
    "SideRecordMinimum": "docs/side_record_minimum_verification.json",
    "Computation.SeparatedWordsStateBound": "docs/computation_separated_words_state_bound_verification.json",
    "Computation.SortingNetworkObstructions": "docs/computation_sorting_network_obstructions_verification.json",
    "WitnessedDifference.MinkowskiRepair": "docs/wdp_minkowski_repair_verification.json",
    "WitnessedDifference.AdjointProbing": "docs/wdp_adjoint_probing_verification.json",
    "WitnessedDifference.DetectorCarrierCollapse": "docs/wdp_detector_carrier_collapse_verification.json",
    "WitnessedDifference.ZeroObstructionWithoutFidelity": "docs/wdp_zero_obstruction_without_fidelity_verification.json",
    "WitnessedDifference.ForcedSignSlackness": "docs/wdp_forced_sign_slackness_verification.json",
    "WitnessedDifference.HollowSphereDualities": "docs/wdp_hollow_sphere_dualities_verification.json",
    "WitnessedDifference.RationalRepairMinima": "docs/wdp_rational_repair_minima_verification.json",
    "WitnessedDifference.DecoderMinimax": "docs/wdp_decoder_minimax_verification.json",
    "WitnessedDifference.PrimitivePassage": "docs/wdp_primitive_passage_verification.json",
    "WitnessedDifference.SinkTotalisedDynamics": "docs/wdp_sink_totalised_dynamics_verification.json",
    "WitnessedDifference.SignatureCensus": "docs/wdp_signature_census_verification.json",
    "WitnessedDifference.SmithCertificate": "docs/wdp_smith_certificate_verification.json",
    "WitnessedDifference.F2WitnessTrichotomy": "docs/wdp_f2_witness_trichotomy_verification.json",
    "WitnessedDifference.GammaReconciliation": "docs/wdp_gamma_reconciliation_verification.json",
    "WitnessedDifference.GroupoidCoordinates": "docs/wdp_groupoid_coordinates_verification.json",
    "WitnessedDifference.PointingFloor": "docs/wdp_pointing_floor_verification.json",
    "WitnessedDifference.MorphismClasses": "docs/wdp_morphism_classes_verification.json",
    "WitnessedDifference.Beginning": "docs/wdp_beginning_verification.json",
    "WitnessedDifference.LocatedCellPrices": "docs/wdp_located_cell_prices_verification.json",
    "WitnessedDifference.TwonessSupply": "docs/wdp_twoness_supply_verification.json",
    "WitnessedDifference.PointingExtraction": "docs/wdp_pointing_extraction_verification.json",
    "WitnessedDifference.HornAbovePointConverse": "docs/wdp_horn_above_point_converse_verification.json",
    "WitnessedDifference.TsirelsonOperatorSOS": "docs/wdp_tsirelson_operator_sos_verification.json",
    "WitnessedDifference.NoCloningStorage": "docs/wdp_no_cloning_storage_verification.json",
    "WitnessedDifference.LocalTomographyTensor": "docs/wdp_local_tomography_tensor_verification.json",
    "WitnessedDifference.PauliStrings": "docs/wdp_pauli_strings_verification.json",
    "WitnessedDifference.CarJordanWigner": "docs/wdp_car_jordan_wigner_verification.json",
    "WitnessedDifference.DropOneImports": "docs/wdp_drop_one_imports_verification.json",
    "WitnessedDifference.ShadowPhaseBlindDescent": "docs/wdp_shadow_phase_blind_descent_verification.json",
}


def _dependency_sets(receipt):
    deps = receipt.get("dependencies")
    if not isinstance(deps, dict) or not deps:
        raise RuntimeError("Missing theorem inventory")
    result = {}
    for name, axioms in deps.items():
        if (not isinstance(name, str) or not isinstance(axioms, list)
                or any(not isinstance(a, str) for a in axioms)
                or len(axioms) != len(set(axioms))):
            raise RuntimeError("Malformed theorem dependency inventory")
        result[name] = frozenset(axioms)
    if type(receipt.get("theorems_checked")) is not int or receipt["theorems_checked"] != len(deps):
        raise RuntimeError("Theorem count does not match inventory")
    return result


def verify_receipt(actual, expected, module):
    """Compare the reviewed contract, ignoring platform text in lean --version.

    Explicit receipt regeneration acknowledges drift; it does not establish that
    a changed mathematical statement retains its former strength.
    """
    source = "lean4/" + module.replace(".", "/") + ".lean"
    for item in (actual, expected):
        if item.get("verified") is not True or item.get("source") != source:
            raise RuntimeError("Receipt module identity or verification status mismatch")
        version = re.match(r"^Lean \(version (\d+\.\d+\.\d+),", item.get("lean_version", ""))
        if not version or version[1] != "4.33.0":
            raise RuntimeError("Receipt Lean version mismatch")
        axioms = item.get("allowed_axioms")
        if (not isinstance(axioms, list) or any(not isinstance(a, str) for a in axioms)
                or len(axioms) != len(set(axioms))
                or set(axioms) != MODULES[module]["allowed_axioms"]):
            raise RuntimeError("Receipt axiom policy mismatch")
    for field in ("source_sha256", "toolchain", "theorems_checked"):
        if actual.get(field) != expected.get(field):
            raise RuntimeError("Stored receipt mismatch: " + field)
    # The oldest primitive-difference receipt predates the empty imports field.
    if actual.get("direct_imports", {}) != expected.get("direct_imports", {}):
        raise RuntimeError("Stored receipt mismatch: direct_imports")
    if actual.get("import_closure") != expected.get("import_closure"):
        raise RuntimeError("Stored receipt mismatch: import_closure")
    if _dependency_sets(actual) != _dependency_sets(expected):
        raise RuntimeError("Stored receipt mismatch: theorem names or dependency sets")


def import_closure(module):
    """SHA-256 of every repository Lean source in the transitive import closure of module.

    Imports that do not resolve to a file under lean4/ (Init, Std, Lean) belong to the pinned
    toolchain and are bound by the toolchain and lean_version fields instead.
    """
    seen, stack, out = set(), [module], {}
    while stack:
        mod = stack.pop()
        path = ROOT / "lean4" / (mod.replace(".", "/") + ".lean")
        if not path.is_file():
            continue
        raw = path.read_bytes()
        if mod != module:
            out["lean4/" + mod.replace(".", "/") + ".lean"] = hashlib.sha256(raw).hexdigest()
        for name in lean_imported_modules(raw.decode("utf-8")):
            if name not in seen:
                seen.add(name)
                stack.append(name)
    return dict(sorted(out.items()))


# Lean 4 import commands, with the module-system modifiers `public`, `meta` and `all`
# (`import X`, `public import X`, `meta import X`, `public meta import X`, `import all X`).
LEAN_IMPORT_RE = re.compile(r"^[ \t]*(?:public[ \t]+)?(?:meta[ \t]+)?import[ \t]+(?:all[ \t]+)?([^\r\n]*)", re.M)


def lean_imported_modules(text):
    """Module names named by the import commands of a Lean source, in order."""
    names = []
    for rest in LEAN_IMPORT_RE.findall(text):
        for name in rest.split("--", 1)[0].split():
            if re.fullmatch(r"[A-Za-z_][\w.']*", name) and name not in ("all",):
                names.append(name)
    return names


def _theorem_full_names(source, prefix):
    ns_stack = []
    out = []
    for line in source.splitlines():
        m_ns = re.match(r"^namespace\s+([\w.]+)", line)
        if m_ns:
            ns_stack.append(m_ns.group(1))
            continue
        m_end = re.match(r"^end\s+([\w.]+)", line)
        if m_end and ns_stack and ns_stack[-1] == m_end.group(1):
            ns_stack.pop()
            continue
        m_thm = re.match(r"^theorem\s+([\w.]+)", line)
        if m_thm:
            name = m_thm.group(1)
            full = ".".join(ns_stack + [name]) if ns_stack else (prefix + name)
            out.append((name, full))
    return out


def check(module="PrimitiveDifference"):
    config = MODULES[module]
    source_path = ROOT / "lean4" / (module.replace(".", "/") + ".lean")
    prefix = config["namespace"]
    allowed_axioms = config["allowed_axioms"]
    # Snapshot the module and its whole import closure before the build, so a source changed
    # during the build or the census cannot be certified with the hashes of other bytes.
    source_before = hashlib.sha256(source_path.read_bytes()).hexdigest()
    closure_before = import_closure(module)
    build = subprocess.run(["lake", "build", module], cwd=ROOT, capture_output=True,
                           text=True, encoding="utf-8", errors="replace")
    if build.returncode:
        raise RuntimeError(build.stdout + build.stderr)
    raw = source_path.read_bytes()
    source = raw.decode("utf-8")
    thm_pairs = _theorem_full_names(source, prefix)
    names = [name for name, _ in thm_pairs]
    if not names or len(names) != len(set(names)):
        raise RuntimeError("Missing or duplicate theorem declarations")
    if re.search(r"^\s*(?:axiom|opaque)\s|\b(?:sorry|admit|native_decide)\b", source, re.M):
        raise RuntimeError("Unsupported declaration or proof placeholder in module")
    imports = tuple(name for line in re.findall(r"^import\s+([^\r\n]+)", source, re.M)
                    for name in line.split())
    if imports != config["imports"]:
        raise RuntimeError("Unexpected direct imports: " + repr(imports))
    census = source + "\n" + "\n".join("#print axioms " + full_name for _, full_name in thm_pairs)
    (ROOT / ".lake").mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="omega-lean-", dir=ROOT / ".lake") as temporary:
        path = Path(temporary) / (module.replace(".", "_") + "Census.lean")
        path.write_text(census, encoding="utf-8", newline="")
        result = subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT, capture_output=True,
                                text=True, encoding="utf-8", errors="replace")
    if result.returncode:
        raise RuntimeError(result.stdout + result.stderr)
    dependencies = {}
    for name, full_name in thm_pairs:
        pattern = "'" + re.escape(full_name) + "' (does not depend on any axioms|depends on axioms: \\[([^\\]]*)\\])"
        match = re.search(pattern, result.stdout)
        if not match:
            raise RuntimeError("Missing axiom report for " + name)
        axioms = [] if match[2] is None else [x.strip() for x in match[2].split(",") if x.strip()]
        if set(axioms) - allowed_axioms:
            raise RuntimeError("Unexpected theorem dependencies: " + name + " " + repr(axioms))
        dependencies[name] = axioms
    if (hashlib.sha256(source_path.read_bytes()).hexdigest() != source_before
            or hashlib.sha256(raw).hexdigest() != source_before
            or import_closure(module) != closure_before):
        raise RuntimeError("Lean source or import closure changed during verification")
    version = subprocess.check_output(["lean", "--version"], cwd=ROOT).decode("utf-8").strip()
    toolchain = (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip()
    if toolchain != "leanprover/lean4:v4.33.0" or "version 4.33.0," not in version:
        raise RuntimeError("Unexpected Lean version")
    return {"verified": True, "source": source_path.relative_to(ROOT).as_posix(),
            "source_sha256": hashlib.sha256(raw).hexdigest(),
            "direct_imports": {
                "lean4/" + name.replace(".", "/") + ".lean": hashlib.sha256(
                    (ROOT / "lean4" / (name.replace(".", "/") + ".lean")).read_bytes()).hexdigest()
                for name in config["imports"]
                if not name.startswith("Init")},
            "import_closure": closure_before,
            "toolchain": toolchain,
            "lean_version": version, "theorems_checked": len(names),
            "allowed_axioms": sorted(allowed_axioms), "dependencies": dependencies,
            "scope": "Lean core module and theorem dependency census; no legacy project build, physical execution, or global minimality claim."}


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    output_mode = parser.add_mutually_exclusive_group()
    output_mode.add_argument("--receipt", type=Path, help="Explicitly regenerate a reviewed receipt")
    output_mode.add_argument("--verify-receipt", nargs="?", const="auto",
                             help="Verify the stored receipt; optionally give its path")
    parser.add_argument("--module", choices=MODULES, default="PrimitiveDifference")
    args = parser.parse_args()
    receipt = check(args.module)
    if args.verify_receipt:
        path = (ROOT / RECEIPTS[args.module] if args.verify_receipt == "auto"
                else Path(args.verify_receipt))
        expected = json.loads(path.read_text(encoding="utf-8"))
        verify_receipt(receipt, expected, args.module)
        print("Verified reviewed receipt: " + str(path), file=sys.stderr)
    output = json.dumps(receipt, indent=2) + "\n"
    if args.receipt:
        args.receipt.write_text(output, encoding="utf-8")
    print(output, end="")

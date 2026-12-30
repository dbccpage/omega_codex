import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.AllNumberFields.FromTransfers
import Gln.GaussianModel.FormsAsCovers.MainTheorem.MainTheorem.Main
import Gln.GaussianModel.AllRanks.Main
import Gln.GaussianModel.Foundations.MotivesFromCodes
import Gln.GaussianModel.FiniteCovers.MainTheoremPart03
import Gln.Results.Clauses.IntegralRepresentations.Main

set_option autoImplicit false

namespace Collection.AutomorphicMainTheorems
open NumberField RamanujanSelberg GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Link GeneralLinearForms.Local GeneralLinearForms.Twisted GeneralLinearForms.MainTheorems₃

theorem result_of_transfers : GeneralLinearForms.AdelicTransferComparison.Transfers → GeneralLinearForms.MainTheorems₃.Result := GeneralLinearForms.MainTheorems₃.all_number_fields_of_transfers

theorem exists_group_and_eigenform_isCover (t : GeneralLinearForms.AdelicTransferComparison.Transfers) :
    (∃ (L : GaussianFoundations.Lin) (_ : GaussianFoundations.World L) (_ : GaussianFoundations.Integers.Large L) (Θ : GaussianFoundations.Integers.Theta L) (Z : GaussianFoundations.Flow) (N : GaussianFoundations.Integers.Cover Θ Z)
      (ι : QuaternionForms.WeilReal →ₜ* Z.carrier), LanglandsGroupTheory.Equipped L ∧ LanglandsGroupTheory.IsAbsolute N ∧ FiniteCoverTheory.IsInfinite N ι) ∧
    ∀ (K : Type) [Field K] [NumberField K], ∀ n ≥ 1, ∀ f : FormsOfAllRanks.Statement.Eigenform n K, FormsAsCovers.Statement.IsCover f := by
  obtain ⟨_, _, h⟩ := (GeneralLinearForms.MainTheorems₃.partial_all_number_fields_of_transfers t).2.2.2
  exact ⟨h.group, fun K _ _ => (h.covers K).1⟩

theorem item0_lender : FormsAsCovers.Summit.Tempered.KnownAtInfinity → FormsAsCovers.Statement.Gaussian ∧ FormsAsCovers.Statement.Rational := FormsAsCovers.Summit.Main.every_form

theorem ramanujan_and_selberg_class : GeneralLinearForms.Main.NoPremise ∧ (GeneralLinearForms.AdelicTransferComparison.Transfers → GeneralLinearForms.Main.Laplace ∧
    ∀ (K : Type) [Field K] [NumberField K], GeneralLinearForms.Main.Everywhere K ∧ GeneralLinearForms.Main.SelbergClass ℚ K) :=
  ⟨GeneralLinearForms.main.1, fun t => ⟨(GeneralLinearForms.MainTheorems₃.analytic t).selberg, (GeneralLinearForms.MainTheorems₃.analytic t).ramanujan⟩⟩

theorem riemann_hypothesis_automorphic (t : GeneralLinearForms.AdelicTransferComparison.Transfers) : ∃ (R : Family) (A : ArchFamily), IsRec R ∧ (∀ (K : Type) [Field K] [NumberField K], IsArch (A (K := K))) ∧
    ∀ (K : Type) [Field K] [NumberField K], (Standard K ∧ CompletedRiemannHypothesisSystems K ∧ CompletedRiemannHypothesisForms K ∧ CompletedRiemannHypothesisPairs K) ∧ GeneralLinearForms.EpsilonFactors₂.Conductor K R := by
  obtain ⟨R, A, h⟩ := (GeneralLinearForms.MainTheorems₃.partial_all_number_fields_of_transfers t).2.2.2
  exact ⟨R, A, h.parameters.1, fun K _ _ => (h.parameters.2.2 K).1, fun K _ _ => ⟨(GeneralLinearForms.MainTheorems₃.analytic t).riemann K, h.conductor K⟩⟩

theorem local_constants_godement_jacquet (t : GeneralLinearForms.AdelicTransferComparison.Transfers) (K : Type) [Field K] [NumberField K] [GeneralLinearForms.RankinSelbergDefinitions.AdeleTopologyProperties K] :
    (GeneralLinearForms.EpsilonFactors₂.Local K ∧ GeneralLinearForms.EpsilonFactors₂.Iwahori K ∧ GeneralLinearForms.EpsilonFactors₂.Product K) ∧ ∀ R : Family, IsRec R → GeneralLinearForms.EpsilonFactors₂.Equal K R :=
  ⟨(GeneralLinearForms.MainTheorems₃.all_number_fields_of_transfers t).2.product K, fun R => (GeneralLinearForms.MainTheorems₃.all_number_fields_of_transfers t).2.exponent R K⟩

theorem item2_lender : FormsOfAllRanks.Statement.RiemannHypothesis ∧ FormsOfAllRanks.Statement.RankOne := ⟨FormsOfAllRanks.Main.riemannHypothesis, FormsOfAllRanks.Main.rankOne⟩

theorem automorphic_transfers (t : GeneralLinearForms.AdelicTransferComparison.Transfers) : ∃ (R : Family) (A : ArchFamily), IsRec R ∧ (∀ (K : Type) [Field K] [NumberField K], IsArch (A (K := K))) ∧
    (∀ (K E : Type) [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E],
      (C1 K E ∧ BaseChangeExists K E) ∧ LocalInduction R A K E ∧ LocalBaseChange R A K E) ∧ ∀ (K : Type) [Field K] [NumberField K], StrongArtin R A K := by
  obtain ⟨R, A, h⟩ := (GeneralLinearForms.MainTheorems₃.partial_all_number_fields_of_transfers t).2.2.2
  exact ⟨R, A, h.parameters.1, fun K _ _ => (h.parameters.2.2 K).1, fun K E _ _ _ _ _ => ⟨(GeneralLinearForms.MainTheorems₃.analytic t).transfers K E, h.localTransfers K E⟩, h.strongArtin⟩

theorem item4_lender : GaussianFoundations.SlidingFunctions.Purity ∧ GaussianFoundations.SlidingFunctions.Consequences.RiemannForMotives ∧ GaussianFoundations.SlidingFunctions.Consequences.RiemannForSystems :=
  ⟨GaussianFoundations.Fourth.purity, GaussianFoundations.Fourth.riemann⟩

theorem integralRep_standard_form : MainClauses.IntegralRep.Main := MainClauses.IntegralRep.main

theorem item5_lender : FiniteCoverTheory.Statement.MaassForms := FiniteCoverTheory.Main.maass_forms

theorem maass_cusp_form_weight_zero_level (t : GeneralLinearForms.AdelicTransferComparison.Transfers) : ∃ (R : Family) (A : ArchFamily), IsRec R ∧ (∀ (K : Type) [Field K] [NumberField K], IsArch (A (K := K))) ∧
    LeastEigenvalueAtLevel R A := by
  obtain ⟨R, A, h⟩ := (GeneralLinearForms.MainTheorems₃.partial_all_number_fields_of_transfers t).2.2.2
  exact ⟨R, A, h.parameters.1, fun K _ _ => (h.parameters.2.2 K).1, h.quarter⟩

theorem global_langlands_correspondence (t : GeneralLinearForms.AdelicTransferComparison.Transfers) (K : Type) [Field K] [NumberField K] : (∀ n ≥ 1, ∀ f : FormsOfAllRanks.Statement.Eigenform n K, FormsAsCovers.Statement.IsCover f) ∧
    (∀ (L : GaussianFoundations.Lin) [GaussianFoundations.World L] [GaussianFoundations.Integers.Large L] (Θ : GaussianFoundations.Integers.Theta L), LanglandsGroupTheory.Equipped L → ∀ α : Sys K, LanglandsGroupTheory.Represents Θ α ↔ IsWeaklyAutomorphic α) ∧
    (FiniteCoverTheory.Statement.Always fun _ N ι => ∀ Λ : LanglandsGroupTheory.Labels N K, InfinitePlacesLabelled Λ ι ∧ WeightsMatch Λ ι) ∧ GeneralLinearForms.Link.Corollaries K := by
  obtain ⟨_, _, h⟩ := (GeneralLinearForms.MainTheorems₃.partial_all_number_fields_of_transfers t).2.2.2
  exact h.covers K

theorem functoriality_unitary_lifts (t : GeneralLinearForms.AdelicTransferComparison.Transfers) : ∃ (R : Family) (A : ArchFamily), IsRec R ∧ (∀ (K : Type) [Field K] [NumberField K], IsArch (A (K := K))) ∧
    (Functorial R ∧ FunctorialInf A ∧ ∀ (K : Type) [Field K] [NumberField K], ExactLifts K ∧ LiftsAtInfinity K ∧ LiftsRec K R ∧ ExactLiftsAtFinitePlaces K R) ∧
    TensorInf R A ∧ AsaiInf R A ∧ AsaiPoles := by
  obtain ⟨R, A, h⟩ := (GeneralLinearForms.MainTheorems₃.partial_all_number_fields_of_transfers t).2.2.2
  exact ⟨R, A, h.parameters.1, fun K _ _ => (h.parameters.2.2 K).1, h.functoriality, h.asai⟩

theorem riemannHypothesis_grand : GeneralLinearForms.Link.ST.JoinTwo ∧ (GeneralLinearForms.AdelicTransferComparison.Transfers → ∀ (K : Type) [Field K] [NumberField K],
    (GeneralLinearForms.Link.Grand K ∧ CompletedRiemannHypothesisLifts K) ∧ GeneralLinearForms.Link.ST.AllRanks K ∧ GeneralLinearForms.Link.ST.Exponents K) := by
  refine ⟨GeneralLinearForms.Link.ST.joinTwo, fun t K _ _ => ?_⟩
  obtain ⟨_, _, h⟩ := (GeneralLinearForms.MainTheorems₃.partial_all_number_fields_of_transfers t).2.2.2
  exact ⟨h.grandRiemann K, h.satoTate K⟩

theorem artin_representation_of_eigenform (t : GeneralLinearForms.AdelicTransferComparison.Transfers) : ∃ (R : Family) (A : ArchFamily), IsRec R ∧ (∀ (K : Type) [Field K] [NumberField K], IsArch (A (K := K))) ∧
    ∀ (K : Type) [Field K] [NumberField K], HasArtin R A K := by
  obtain ⟨R, A, h⟩ := (GeneralLinearForms.MainTheorems₃.partial_all_number_fields_of_transfers t).2.2.2
  exact ⟨R, A, h.parameters.1, fun K _ _ => (h.parameters.2.2 K).1, h.artinType⟩

end Collection.AutomorphicMainTheorems

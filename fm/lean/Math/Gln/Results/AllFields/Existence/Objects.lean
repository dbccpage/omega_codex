import Gln.GaussianModel.RankTwo.ClozelConjugation
import Gln.Results.Clauses.NumberFields.ReciprocityModels.Main
import Gln.Results.Clauses.LFunctions.RankinSelberg.Main
import Gln.Results.Clauses.AutomorphicForms.CuspFormCorrespondence.GaloisMain
import Gln.Results.Clauses.GaloisRepresentations.LGroup.Main
import Gln.Results.Clauses.PadicHodgeTheory.PeriodRingComparison.Applications
import Gln.Results.Clauses.EtaleCohomology.SmoothProper.LFunctionMain

set_option autoImplicit false

open NumberField IsDedekindDomain AlgebraicGeometry CategoryTheory

namespace MainClauses.ArithmeticGeometry

structure Existence : Prop where
  pairs : AutomorphicRepresentationsGL.JPSSRankinSelbergLocalFactors
  central : AutomorphicRepresentationsGL.T.CentralCharacterExistsUnique ∧ (∀ (x : WeilDeligneTheory.Pt) (ι : Type) [Fintype ι] [DecidableEq ι] (ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv ι x.v)), ρ.Good → ∃ ω, AutomorphicRepresentationsGL.IsLocalCentralCharacter ρ ω) ∧
    ∀ (x : LocalCorrespondence.LF) (n : ℕ) (σ : LocalCorrespondence.Irr x n), ∃ ω : x.Kˣ →* ℂˣ, Continuous ω ∧ σ.IsCentralCharacter ω
  artin : ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → ∀ (F : Type) [Field F] [NumberField F], CompletedLFunctionResults.ArtinFunctionalEquation F ε
  shifts (k : CharactersWithLocalConditions.Fld) [NumberField k] : Dict.Shifts k
  quadratic (k K : CharactersWithLocalConditions.Fld) [NumberField k] [NumberField K] : k ≤ K → k.relfinrank K = 2 → ∃ s θ η, AutomorphicRepresentationsGL.CycExt k K 2 s θ η
  weight : FunctorialOperations.ForPairs fun i _ _ _ σ ρ A => ∀ (w : ℤ) (Y), AutomorphicTensorProduct.Unit Y → A = Y.map (normTwist (-(w / 2) : ℝ)) →
    IsExact σ (ρ.comp i.autCongr.toMonoidHom) A fun _ => w
  embedding (k : CharactersWithLocalConditions.Fld) [NumberField k] (ℓ : ℕ) [Fact ℓ.Prime] (v : HeightOneSpectrum (𝓞 k)) : (ℓ : 𝓞 k) ∈ v.asIdeal →
    ∃ e : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ, PadicHodge.Ind e (WeilDeligneTheory.ptV k v).P
  frobenius (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] K] : ∃ Φ j, 0 < j ∧ ReciprocityAllWeights.EtaleCohomologyOfVarieties.HasDegree K j Φ
  proper (p : ℕ) [Fact p.Prime] (K : PadicHodge.PadicCoeffField p) [FiniteDimensional ℚ_[p] K] (X : Scheme.{0}) (f : X ⟶ Spec (.of K)) (d : ℕ) : Proper.IsSmoothProper d f →
    ∀ (i r : ℕ) (R : Gal(PadicAlgCl p/K) →* GL (Fin r) (PadicAlgCl p)) (ρ : PadicHodge.Γ p → GL (Fin r) (PadicHodge.Qp p)),
      ReciprocityAllWeights.EtaleCohomologyOfVarieties.IsCohomology f i R → (∀ g : Gal(PadicAlgCl p/K), ρ (g.restrictScalars ℚ_[p]) = R g) → Ring.IsPure K ρ i

theorem existence : Existence where
  pairs := LocalHarmonicAnalysis.rankinSelbergLocalFactors_holds
  central := ⟨AutomorphicRepresentationsGL.cc, fun _ _ _ _ _ => AutomorphicRepresentationsGL.Lt.exists_isLocalCentralCharacter, fun _ _ => LocalCorrespondence.GenericIrreducibleCharacters.auxiliary_fact₂⟩
  artin a ε rec l F _ _ := (Model.inputs.more.1 a ε rec l F).2.2.1
  shifts k _ := (galois_rep_definitions_comparison_holds k).1
  quadratic _ _ _ _ h e := AutomorphicRepresentationsGL.CM.cyc_two (AutomorphicRepresentationsGL.cycOf ClassFieldsTheory.classFieldTheory_of_reciprocity) h ((LGroupGaloisRepresentations.LGroupRepresentations.index_eq h).trans e)
  weight F _ i ℓ n _ σ ρ A c w Y u e := by
    subst e
    obtain ⟨wt, ex⟩ := c.exact
    refine ex.congr_weight fun π mem => Int.cast_injective (α := ℝ) ?_
    have := LGroupGaloisRepresentations.SatakeAux.weight u ex π mem
    linarith
  embedding := ReciprocityAllWeights.MainTheorems₅.rings.1.1
  frobenius _ _ K _ := ReciprocityAllWeights.EtaleCohomologyOfVarieties.exists_hasDegree K
  proper p _ K _ X f d h i r R ρ c e := Ring.Apply.isPure Ring.rings Ring.functors ((Proper.weightMonodromy.2.1 p K X f d h i).2 r R ρ c e).1

end MainClauses.ArithmeticGeometry

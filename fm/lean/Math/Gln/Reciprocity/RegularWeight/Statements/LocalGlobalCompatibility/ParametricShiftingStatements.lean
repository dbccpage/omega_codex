import Gln.Reciprocity.RegularWeight.GaloisRepresentations.AllWeights.RingComparison
import Gln.Reciprocity.RegularWeight.Statements.LocalGlobalCompatibility.HeckeRingsGaloisPoints
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableDeformations.NonpolarisedIwahoriLifting
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableDeformations.SteinbergForms
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineBox.Statements
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.DegreeShifting
import Gln.Reciprocity.RegularWeight.LinearAlgebra.Congruences.ConjugateCongruentToOne
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Eigensystems.TensorCongruences
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.ProductCochains
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.DimensionShiftingFiltration
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryDefinitions.AscentDescent
import Gln.Functoriality.SmallRank.TraceFormula.OrbitalIntegrals.TransferInvariance
import Gln.Functoriality.SmallRank.LFunctions.ArtinConjecture.IntermediateStatements
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Annihilators.CocycleCriterion
import Gln.Reciprocity.RegularWeight.AutomorphicForms.TaylorWilesLevel.LevelProjection
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅)
open FramedDeformation (Trc HasRepresentativeNear TaylorWilesPrimes CyclotomicTowerGroup)
open NormFunctor (TaylorWilesLevelData LvJ levelAwayFromPrime levelArithmeticSubgroup arithmeticSubgroupEmbedding sphericalHeckeMultiset IxS TwOf placesOverSplitPrimes heckeComparisonPlaces₂ AnnihilatesLatticeCohomology IntegersModPrimePow LatOf IsHyperspecialOutsideLevel AdmissibleFieldData IsPrincipalCongruenceLevel IsHeckeEigenvalueOfRep TorsionRepOfLevel TorsionLocalCondition mkT incO elementarySymmetricValue Cmn)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
def ForAllTaylorWilesLevelData (Φ : ∀ (L : Fld) [NumberField L] [IsCMField L] (m l : ℕ) [Fact l.Prime] (E : Cf l) (J : LvJ L m) (S : Finset (Pl L))
    (E₀ : Fld) (q n : ℕ), TaylorWilesPrimes q → TaylorWilesLevelData₂ (l := l) E J S q n → Prop) : Prop :=
  ∀ (L : Fld) [NumberField L] [IsCMField L] (m l : ℕ) [Fact l.Prime] (E : Cf l) (J : LvJ L m) (S : Finset (Pl L))
    (E₀ : Fld) (q n : ℕ) (Q : TaylorWilesPrimes q) (Y : TaylorWilesLevelData₂ (l := l) E J S q n), 0 < m → FiniteDimensional ℚ_[l] E → IsHyperspecialOutsideLevel l J S →
    AdmissibleFieldData l m L E₀ S → TwOf Y Q (placesOverSplitPrimes E₀ L) → Φ L m l E J S E₀ q n Q Y
def HeckePullbackFormalProperties : Prop := ForAllTaylorWilesLevelData fun L _ _ m l _ E J S E₀ q n Q Y => ∀ S₁ : Finset (Pl L),
  (∀ (I : Ideal (HeckeRingGLTaylorWiles l m q S₁)) (A : Type) [CommRing A] (x : Y.T₁ →+* A), (∀ D ∈ centralHeckeMonoid Y, IsUnit (x D)) →
    pullbackHeckeIdeal Y E₀ S₁ I ≤ RingHom.ker x → KillsSplitPolynomials E₀ (extendHeckePoint Y S₁ x) I) ∧
  ∀ t : MvPolynomial (TaylorWilesVariableIndexGL m q S₁) (OE E), (∀ z ∈ t.vars, ∃ z', z = Sum.inl z') → (∀ i, Y.w i ∈ S₁) →
    ∃ (g : MvPolynomial Y.I (OE E)) (D : centralHeckeMonoid Y), algebraMap Y.T₁ (Localization (centralHeckeMonoid Y)) (rename Sum.inl g) =
      algebraMap Y.T₁ (Localization (centralHeckeMonoid Y)) D * extendHeckePoint Y S₁ (algebraMap Y.T₁ (Localization (centralHeckeMonoid Y))) t
def ModCore : Prop := ForAllTaylorWilesLevelData fun L _ _ m l _ E J S E₀ q n Q Y => ∀ (S₂ : Finset (Pl L)) (d b j : ℕ)
  (W : levelArithmeticSubgroup l J →* Matrix (Fin d) (Fin d) (OE E)) (h : arithmeticGroupOfLevel m S₂ J ≤ levelArithmeticSubgroup l J)
  (a : (levelTaylorWiles l m q (l ^ n) S₂ Y.w).Act (HeckeRingGLTaylorWiles l m q (addTaylorWilesPlaces S₂ Y.w))) (I : Ideal (HeckeRingGLTaylorWiles l m q (addTaylorWilesPlaces S₂ Y.w))), S ⊆ S₂ →
  (∀ v ∈ S₂, cP v ∈ S₂) → IsTaylorWilesData S₂ (l ^ n) Y.w Y.ϖ Y.u Q.P Q.φ Q.τ → (∀ i, UnitarySimilitudeShimura.SplitE E₀ (cP (Y.w i))) → IsHeckeActionGLTaylorWiles Y.ϖ Y.u a → Kills I (TaylorWilesCongruenceCohomology a W h b j) →
  ∀ f ∈ pullbackHeckeIdeal Y E₀ (addTaylorWilesPlaces S₂ Y.w) I, AnnihilatesLatticeCohomology Y.a₁ (arithmeticSubgroupEmbedding l J) W (IntegersModPrimePow E b) j f
def CohomologyVanishesAboveTopDegree : Prop := ForAllTaylorWilesLevelData fun L _ _ m l _ E J S E₀ q n Q Y => ∀ (d b j : ℕ) (W : levelArithmeticSubgroup l J →* Matrix (Fin d) (Fin d) (OE E)),
  m ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP L) ≤ j → ∀ f, AnnihilatesLatticeCohomology Y.a₁ (arithmeticSubgroupEmbedding l J) W (IntegersModPrimePow E b) j f
def DnQ : Prop := ∀ (L : Fld) [NumberField L] [IsCMField L] (m l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (E : Cf l) (J : LvJ L m)
  (wt : (L →+* ℂ) → Fin m → ℤ) (V : Type) [AddCommGroup V] [Module ℂ V] (ρC : Representation ℂ (GLq L m) V) (d b : ℕ)
  (W : levelArithmeticSubgroup l J →* Matrix (Fin d) (Fin d) (OE E)), ArithmeticGroupCohomology.IsLev J → AutomorphicCohomology.IsWt wt ρC → LatOf ι ρC W → ∃ r₀ : ℕ,
  ∀ (q M j : ℕ) (S₂ S' : Finset (Pl L)) (w : Fin q → Pl L) (a : (levelTaylorWiles l m q M S₂ w).Act (HeckeRingGLTaylorWiles l m q S')) (mm : Pl L → ℕ)
    (h : arithmeticGroupOfLevel m S₂ J ≤ levelArithmeticSubgroup l J) (I : Ideal (HeckeRingGLTaylorWiles l m q S')), UnitaryTraceFormula.ovP L l ⊆ S₂ → (∀ v, J v ≤ SymplecticTransfer.IntegralGLSubgroup v (Fin m)) →
    (∀ v ∈ S₂, UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v m (mm v) ≤ J v) → (∀ v ∈ UnitaryTraceFormula.ovP L l, r₀ ≤ mm v) → (∀ i ≤ j, Kills I (TaylorWilesLevelCohomology a (cong m S₂ mm) b i)) →
    Kills (I ^ (j + 1)) (TaylorWilesCongruenceCohomology a W h b j)
def DnS : Prop := ∀ (L : Fld) [NumberField L] [IsCMField L] (m l : ℕ) [Fact l.Prime] (E : Cf l) (J : LvJ L m) (iw : Prop)
  (d b q M j : ℕ) (W : levelArithmeticSubgroup l J →* Matrix (Fin d) (Fin d) (OE E)) (W₀ : arithmeticGroupLevelAtP iw L l m →* Matrix (Fin d) (Fin d) (Ol l))
  (S : Finset (Pl L)) (w : Fin q → Pl L) (ϖ u : ∀ i, (Fv L (w i))ˣ) (Pq : Fin q → Ideal Zb) (φ τ : Fin q → G) (m₀ : Pl L → ℕ)
  (a : (levelTaylorWiles l m q M S w).Act (HeckeRingGLTaylorWiles l m q (addTaylorWilesPlaces S w))) (A' : (hyperspecialAwayLevel l m (addTaylorWilesPlaces S w)).Act (HeckeRingGLAwayS l m (addTaylorWilesPlaces S w)))
  (h : arithmeticGroupOfLevel m S J ≤ levelArithmeticSubgroup l J)
  (h' : arithmeticGroupOfLevel m (addTaylorWilesPlaces S w) (fun v => if v ∈ UnitaryTraceFormula.ovP L l then iwahoriOrHyperspecialLevel₂ iw m v else UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v m (m₀ v)) ≤ arithmeticGroupLevelAtP iw L l m)
  (I : Ideal (HeckeRingGLAwayS l m (addTaylorWilesPlaces S w))), UnitaryTraceFormula.ovP L l ⊆ S → (∀ v ∈ S, cP v ∈ S) → (∀ v ∈ UnitaryTraceFormula.ovP L l, J v = iwahoriOrHyperspecialLevel₂ iw m v) →
  (∀ v ∈ S, v ∉ UnitaryTraceFormula.ovP L l → J v = UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v m (m₀ v)) → (∀ v ∉ S, m₀ v = 1) → IsTaylorWilesData S M w ϖ u Pq φ τ →
  (∀ γ hγ hγ', W₀ ⟨γ, hγ⟩ = latticeRepOverIntegers W ⟨γ, hγ'⟩) → IsHeckeActionGLTaylorWiles ϖ u a → IsSphG l A' →
  (∀ i ≤ j, Kills I (AutomorphicCohomology.coefficientCohomology A' (wRep l b d (W₀.comp (Subgroup.inclusion h'))) ((rationalToAdelicGL₅ L m).comp (Subgroup.subtype _)) i)) →
  Kills ((I.map (rename Sum.inl) : Ideal (HeckeRingGLTaylorWiles l m q (addTaylorWilesPlaces S w))) ^ (j + 1)) (TaylorWilesCongruenceCohomology a W h b j)
def GoodOf : Prop := ∀ (L : Fld) [NumberField L] [IsCMField L] (m l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (E₀ : Fld)
  (S : Finset (Pl L)), 1 < m → AdmissibleFieldData l m L E₀ S →
  (UnitarySimilitudeShimura.Base L E₀ ∧ UnitaryTraceFormula.IsLargeCMField L (2 * m) ∧ (∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S) ∧
    ∀ a ∈ UnitaryTraceFormula.ovP L l, 2 * (Finset.univ.filter fun τ => OvA ι τ a).card ≤ Fintype.card (AutomorphicRepresentationsGL.CP L)) ∧
  ((∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → 2 * m ≤ PerfectRingCohomology.deg l L P) → NonPolarizableAndCovers.IsGoodField L l ι (2 * m))
def TaylorWilesDataComparison : Prop := ForAllTaylorWilesLevelData fun L _ _ m l _ E J S E₀ q n Q Y => ∀ T : Finset (Ideal Zb), Q.Ok l n (PolarisedDeformation.kp L) L T →
  (∀ w P, TameTaylorWilesSystems.Ov w P → (PolarisedDeformation.GreenbergWilesCohomology.Out (PolarisedDeformation.kp L) T P ↔ w ∉ S)) → (∀ i, Dec (Q.P i) ≤ Gal L) →
  IsTaylorWilesData S (l ^ n) Y.w Y.ϖ Y.u Q.P Q.φ Q.τ ∧ ∀ i, UnitarySimilitudeShimura.SplitE E₀ (Y.w i) ∧ UnitarySimilitudeShimura.SplitE E₀ (cP (Y.w i)) ∧
    l ^ (n + 2) ∣ Ideal.absNorm (Y.w i).asIdeal - 1 ∧ l ^ (n + 2) ∣ Ideal.absNorm (cP (Y.w i)).asIdeal - 1
def CentralOperatorValueIsUnit : Prop := ForAllTaylorWilesLevelData fun L _ _ m l _ E J S E₀ q n Q Y => ∀ (d b : ℕ) (W : levelArithmeticSubgroup l J →* Matrix (Fin d) (Fin d) (OE E))
  (A : Type) [CommRing A] (x : Y.T₁ →+* A), (∀ f, AnnihilatesCohomology Y W b f → x f = 0) → ∀ D ∈ centralHeckeMonoid Y, IsUnit (x D)
def IdealPowersAnnihilateCohomology : Prop := ∀ m A : ℕ, ∃ B' : ℕ, ∀ (iw : Prop) (L : Fld) [NumberField L] [IsCMField L] (l : ℕ) [Fact l.Prime]
  (ι : Ql l ≃+* ℂ) (wt : (L →+* ℂ) → Fin m → ℤ) (J : LvJ L m) (S S₂ : Finset (Pl L)) (E₀ : Fld) (E : Cf l) (cv : Pl L → (Ol l)ˣ)
  (q₂ : Pl L) (m₀ : Pl L → ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] (ρC : Representation ℂ (GLq L m) V) (d q : ℕ)
  (W : levelArithmeticSubgroup l J →* Matrix (Fin d) (Fin d) (OE E)), 1 < m → (∀ τ i, |wt τ i| ≤ A) → AdmissibleFieldData l m L E₀ S → IsHyperspecialOutsideLevel l J S →
  (∀ w ∈ UnitaryTraceFormula.ovP L l, J w = iwahoriOrHyperspecialLevel₂ iw m w) → FiniteDimensional ℚ_[l] E → AutomorphicCohomology.IsWt wt ρC → LatOf ι ρC W →
  q₂ ∉ S → cP q₂ ≠ q₂ → S₂ = insert q₂ (insert (cP q₂) S) → (∀ v, m₀ (cP v) = m₀ v) →
  (∀ v ∈ S, v ∉ UnitaryTraceFormula.ovP L l → J v = UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v m (m₀ v)) → (∀ v ∉ S, m₀ v = 1) → (∀ v, ((cv v : Ol l) : Ql l) ∈ OE E) →
  (∀ v, (((cv v)⁻¹ : (Ol l)ˣ) : Ol l).1 ∈ OE E) →
  (∀ (k : ℕ) (mm : Pl L → ℕ), 1 ≤ mm q₂ → ExistsTwistingCharacter l m S₂ mm k cv) → ∃ N₁ : ℕ,
  ∀ (n b : ℕ) (Q : TaylorWilesPrimes q) (Y : TaylorWilesLevelData₂ (l := l) E J S q n), TwOf Y Q (placesOverSplitPrimes E₀ L) → IsTaylorWilesData S₂ (l ^ n) Y.w Y.ϖ Y.u Q.P Q.φ Q.τ →
  (∀ i, UnitarySimilitudeShimura.SplitE E₀ (cP (Y.w i))) → ∃ bad : Finset ℕ, ∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ bad → MiddleDegreeVanishing.SplitsCompletelyIn L ℓ →
  ∃ R : GaloisPointFamilies ι E₀ iw m A B' (2 * m + 1) b S S₂ m₀ Y.w Q.φ Q.τ,
    R.All cv (m ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP L)) ℓ N₁ fun S' I => ∀ f ∈ pullbackHeckeIdeal Y E₀ S' I, AnnihilatesCohomology Y W b f
def KillAOf : Prop := (∀ n, 0 < n → HGx n) → (∀ n, 0 < n → DeepLevelAllClasses n) → TwQ → TwF → TwistCharacterExistence.NuEx → GLTaylorWilesActionExists → SphericalOperatorsAct →
  ModCore → CohomologyVanishesAboveTopDegree → DnQ → DnS → GoodOf → IdealPowersAnnihilateCohomology
def thS {L : Fld} [NumberField L] [IsCMField L] {l m : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ) (π' : AutomorphicRepresentationsGL.Cusp L (Fin m))
    (q : ℕ) (S' : Finset (Pl L)) : HeckeRingGLTaylorWiles l m q S' →ₐ[Ol l] Ql l :=
  aeval (Sum.elim (fun x => thP l ι m S' π' (X x)) fun _ => 0)
def GenBd : Prop := ∀ (m A B' : ℕ) (iw : Prop) (L : Fld) [NumberField L] [IsCMField L] (l : ℕ) [Fact l.Prime]
  (ι : Ql l ≃+* ℂ) (wt : (L →+* ℂ) → Fin m → ℤ) (J : LvJ L m) (S : Finset (Pl L)) (E₀ : Fld) (R' : Rep m (Ol l))
  (π' : AutomorphicRepresentationsGL.Cusp L (Fin m)) (cv : Pl L → (Ol l)ˣ) (θ : G → (Ol l)ˣ) (q₂ : Pl L) (l₂ : ℕ), InitialGaloisDatum ι iw A wt J S E₀ R' π' → 0 < l₂ →
  (∀ w, cv w ^ l₂ = 1) → (∀ w P φ, w ≠ q₂ → TameTaylorWilesSystems.Ov w P → IsFrob L P φ → cv w = θ φ⁻¹) →
  (∀ g ∈ Gal L, ∀ h ∈ Gal L, θ (g * h) = θ g * θ h) → (∃ K' : Fld, FiniteDimensional ℚ K' ∧ ∀ g ∈ Gal L ⊓ Gal K', θ g = 1) →
  ∃ cg : ℕ, ∀ bad : Finset ℕ, ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ∉ bad ∧ MiddleDegreeVanishing.SplitsCompletelyIn L ℓ ∧ (∀ k, 0 < k → k ≤ m → ¬ l ^ (cg + 1) ∣ ℓ ^ (2 * k) - 1) ∧ ∀ (q : ℕ) (S' : Finset (Pl L)) (w : Fin q → Pl L),
    (∀ v ∈ S', (ℓ : 𝓞 L) ∉ v.asIdeal) → ‖(l : Ql l)‖ ^ cg ≤ ‖thS ι π' q S' (genAll l m q A B' S' w cv ℓ)‖
def GenericElementValueAtEigensystem : Prop := ForAllTaylorWilesLevelData fun L _ _ m l _ E J S E₀ q n Q Y => ∀ (ι : Ql l ≃+* ℂ) (iw : Prop) (A B' ℓ : ℕ) wt (R' : Rep m (Ol l))
  (π' : AutomorphicRepresentationsGL.Cusp L (Fin m)) (θ' : IxS m S → OE E) (S' : Finset (Pl L)) (cv : Pl L → (Ol l)ˣ) (g : MvPolynomial Y.I (OE E)),
  InitialGaloisDatum ι iw A wt J S E₀ R' π' → (∀ x, IsHeckeEigenvalueOfRep R' x.1.1 (x.2.val + 1) (θ' x)) → S ⊆ S' → (∀ i, Y.w i ∈ S') →
  IsClearedGenericElement Y E₀ A B' S' cv ℓ g → ‖((aeval (θ' ∘ Y.inj) g : OE E) : Ql l)‖ = ‖thS ι π' q S' (genAll l m q A B' S' Y.w cv ℓ)‖
def SepAt {l m : ℕ} [Fact l.Prime] (R' : Rep m (Ol l)) (θ : G → (Ol l)ˣ) (c g : G) : Prop :=
  ∀ α β : Ql l, (AutomorphyLiftingStatement.gen R' g⁻¹).val.charpoly.IsRoot α → (AutomorphyLiftingStatement.gen R' (c * g⁻¹ * c)).val.charpoly.IsRoot β →
    ‖α * β * ((θ g⁻¹ * θ (c * g⁻¹ * c) : (Ol l)ˣ) : Ol l) - 1‖ = 1
def SepTh : Prop := ∀ (L : Fld) [NumberField L] [IsCMField L] (l m l₂ : ℕ) [Fact l.Prime] (R' : Rep m (Ol l)) (M : Fld) (c h : G)
  (θ : G → (Ol l)ˣ), AutomorphicRepresentationsGL.IsCx c → FiniteDimensional ℚ M → CharactersWithLocalConditions.GalOver (PolarisedDeformation.kp L) M → L ≤ M → IsRep (Gal L) R' →
  (∀ g ∈ Gal M, ∀ i j, ‖((AutomorphyLiftingStatement.gen R' g).val - 1) i j‖ < 1) → h ∈ CyclotomicTowerGroup l L → l₂.Prime → m ^ 2 < l₂ → l₂ ≠ l →
  (∀ g ∈ Gal L, ∀ h ∈ Gal L, θ (g * h) = θ g * θ h) → (∀ g ∈ Gal L, θ g ^ l₂ = 1) →
  (∃ K' : Fld, FiniteDimensional ℚ K' ∧ ∀ g ∈ Gal L ⊓ Gal K', θ g = 1) →
  (∀ z₁ z₂ : (Ol l)ˣ, z₁ ^ l₂ = 1 → z₂ ^ l₂ = 1 → ∃ g ∈ Gal M ⊓ CyclotomicTowerGroup l L, θ g = z₁ ∧ θ (c * g * c⁻¹) = z₂) →
  (∃ K : Fld, FiniteDimensional ℚ K ∧ (∀ g ∈ Gal L, ∀ g' ∈ Gal L, g * g' * g⁻¹ * g'⁻¹ ∈ Gal K) ∧
    ∀ g ∈ Gal L ⊓ Gal K, θ g = 1 ∧ θ (c * g * c) = 1) ∧
  ∃ h' ∈ CyclotomicTowerGroup l L, h⁻¹ * h' ∈ Gal M ∧ ∀ g ∈ Gal L, h'⁻¹ * g ∈ Gal M → θ (h'⁻¹ * g) = 1 → θ (c * (h'⁻¹ * g) * c) = 1 → SepAt R' θ c g
def GEx : Prop := ForAllTaylorWilesLevelData fun L _ _ m l _ E J S E₀ q n Q Y => ∀ (A B' ℓ : ℕ) (S' : Finset (Pl L)) (cv : Pl L → (Ol l)ˣ), ℓ.Prime →
  MiddleDegreeVanishing.SplitsCompletelyIn L ℓ → UnitaryTraceFormula.ovP L l ⊆ S' → (∀ i, Y.w i ∈ S') → (∀ v ∈ S', (ℓ : 𝓞 L) ∉ v.asIdeal) → (∀ v, ((cv v : Ol l) : Ql l) ∈ OE E) →
  (∀ v, (((cv v)⁻¹ : (Ol l)ˣ) : Ol l).1 ∈ OE E) → ∃ g, IsClearedGenericElement Y E₀ A B' S' cv ℓ g
def WeightedPointsKillIdeal : Prop := ∀ (m l : ℕ) [Fact l.Prime], 1 < m → ∃ rad : ℕ → ℝ → ℝ → ℝ, (∀ a δ₀ ε, 0 < δ₀ → 0 < ε → 0 < rad a δ₀ ε) ∧
  ∀ (L : Fld) [NumberField L] [IsCMField L] (ι : Ql l ≃+* ℂ) (J : LvJ L m) (S S₂ : Finset (Pl L)) (E₀ : Fld) (R' : Rep m (Ol l))
  (a : ℕ) (δ₀ : ℝ) (cv : Pl L → (Ol l)ˣ) (θ : G → (Ol l)ˣ) (q₂ : Pl L) (Q₂ : Ideal Zb) (l₂ : ℕ) (cx : G) (m₀ : Pl L → ℕ),
  (∀ z : Qb, z ^ l = 1 → z ∈ L) → AdmissibleFieldData l m L E₀ S → IsHyperspecialOutsideLevel l J S → IsRep (Gal L) R' → (∀ w ∉ S, ∀ P, TameTaylorWilesSystems.Ov w P → Unram L P R') → ChangeOfWeight.CyclotomicGramBound L a R' →
  AutomorphicRepresentationsGL.IsCx cx → 0 < δ₀ → 0 < l₂ → q₂ ∉ S → cP q₂ ≠ q₂ → TameTaylorWilesSystems.Ov q₂ Q₂ → S₂ = insert q₂ (insert (cP q₂) S) → (∀ v, m₀ (cP v) = m₀ v) →
  (∀ w, cv w ^ l₂ = 1) → (∀ w P φ, w ≠ q₂ → TameTaylorWilesSystems.Ov w P → IsFrob L P φ → cv w = θ φ⁻¹) →
  (∀ g ∈ Gal L, ∀ h ∈ Gal L, θ (g * h) = θ g * θ h) → (∀ g ∈ Gal L, θ g ^ l₂ = 1) →
  (∃ K' : Fld, FiniteDimensional ℚ K' ∧ ∀ g ∈ Gal L ⊓ Gal K', θ g = 1) →
  (∀ P : Ideal Zb, P.IsMaximal → ¬ AutomorphyLiftingStatement.Same L Q₂ P → ∀ g ∈ Ine P ⊓ Gal L, θ g = 1) → ∃ c₀ : ℕ, ∀ c ≥ c₀,
  ∀ (E : Cf l) (θ' : IxS m S → OE E) (T : Finset (Ideal Zb)) (q A B' N₁ : ℕ) (iw : Prop)
    (Bx : ∀ n, Fld → Ideal Zb → Rep n (Ol l) → Prop), FiniteDimensional ℚ_[l] E →
    (∀ g ∈ Gal L, ∀ i j, (AutomorphyLiftingStatement.gen R' g).val i j ∈ OE E) → (∀ z : Ql l, z ^ l₂ = 1 → z ∈ OE E) →
    (∀ x, IsHeckeEigenvalueOfRep R' x.1.1 (x.2.val + 1) (θ' x)) → (∀ w P, TameTaylorWilesSystems.Ov w P → (PolarisedDeformation.GreenbergWilesCohomology.Out (PolarisedDeformation.kp L) T P ↔ w ∉ S)) →
    CyclotomicTwistLocalCondition (L := L) ι E₀ iw m B' Bx →
  ∃ Kf : ℕ → ℝ → ℕ → ℕ, ∀ (n b : ℕ) (Q : TaylorWilesPrimes q) (Y : TaylorWilesLevelData₂ (l := l) E J S q n), b ≤ n → Q.Ok l n (PolarisedDeformation.kp L) L T →
    TwOf Y Q (placesOverSplitPrimes E₀ L) → IsTaylorWilesData S₂ (l ^ n) Y.w Y.ϖ Y.u Q.P Q.φ Q.τ →
    (∀ i, Dec (Q.P i) ≤ Gal L ∧ SepAt R' θ cx (Q.φ i) ∧ δ₀ ≤ ‖(AutomorphyLiftingStatement.gen R' (Q.φ i)).val.charpoly.discr‖) →
    ∃ bad : Finset ℕ, ∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ bad → MiddleDegreeVanishing.SplitsCompletelyIn L ℓ → ¬ l ^ (c + 1) ∣ ℓ ^ 2 - 1 →
    ∀ (R : GaloisPointFamilies ι E₀ iw m A B' (2 * m + 1) b S S₂ m₀ Y.w Q.φ Q.τ) (g : MvPolynomial Y.I (OE E)),
      IsClearedGenericElement Y E₀ A B' (addTaylorWilesPlaces S₂ Y.w) cv ℓ g →
      LocalGlobalClause Y θ' T (torsionBoxOf m Bx) R' (rad a δ₀) Kf (heckeComparisonPlaces₂ l c E₀ L ∪ Set.range fun i => cP (Y.w i)) (heckeComparisonPlaces₂ l c E₀ L)
        (heckeComparisonPlaces₂ l c E₀ L ∪ Set.range fun i => cP (Y.w i)) b Q g
        fun E' K x => R.All cv (m ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP L)) ℓ N₁ fun S' I => KillsSplitPolynomials E₀ (extendHeckePoint Y S' x) I
def DegreeShiftingOfInputs : Prop := IdealPowersAnnihilateCohomology → WeightedPointsKillIdeal → HeckePullbackFormalProperties → CentralOperatorValueIsUnit → GenBd → GenericElementValueAtEigensystem → GEx → SepTh → ThetaH → TaylorWilesDataComparison → DSp
def CrystallineCompatibilityOfShifting : Prop := DSp → FramedDeformation.CrystallineBox.CrystallineAnyWeight → NormFunctor.DegreeShiftingLocalGlobalCharpoly
def CompatibilityInstanceOfShifting : Prop := DSp → SemistableCompatibility.T.IwahoriCuspFormGaloisRep → GoodOf → SemistableCompatibility.T.IwahoriSemistableGaloisRep
end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open LocalLiftingRing (Cf OE)
open ArithmeticGroupCohomology (GLq)
open NormFunctor (LvJ levelArithmeticSubgroup LatOf)
set_option linter.unusedVariables false
open scoped Classical Matrix
noncomputable section
namespace WeightedShifting
namespace LatticeRepCongruentToOne
theorem triv {L : Fld} [NumberField L] [IsCMField L] {m l : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ) {E : Cf l}
    {J : LvJ L m} {wt : (L →+* ℂ) → Fin m → ℤ} {V : Type} [AddCommGroup V] [Module ℂ V]
    {ρC : Representation ℂ (GLq L m) V} {d : ℕ} {W : levelArithmeticSubgroup l J →* Matrix (Fin d) (Fin d) (OE E)}
    (hw : AutomorphicCohomology.IsWt wt ρC) (hl : LatOf ι ρC W) (b : ℕ) :
    ∃ r₀ : ℕ, ∀ (S₂ : Finset (Pl L)) (mm : Pl L → ℕ), UnitaryTraceFormula.ovP L l ⊆ S₂ → (∀ v ∈ UnitaryTraceFormula.ovP L l, r₀ ≤ mm v) →
      ∀ γ : levelArithmeticSubgroup l J, γ.1 ∈ cong m S₂ mm → ConjugateCongruentToOne.Triv l b (latticeRepOverIntegers W γ) := by
  obtain ⟨lw, e', -, he'⟩ := hw
  obtain ⟨e, he⟩ := hl
  obtain ⟨C, hC⟩ := AutomorphicCohomology.MatrixRepresentationSubring.deep AutomorphicCohomology.embeddingPrincipalCongruence_holds AutomorphicCohomology.polynomialIdentity_holds ι lw
  let f : (lw.δ → ℂ) ≃ₗ[ℂ] (Fin d → ℂ) := e'.symm.trans e
  let B := LinearMap.toMatrix' (f : (lw.δ → ℂ) →ₗ[ℂ] (Fin d → ℂ))
  let B' := LinearMap.toMatrix' (f.symm : (Fin d → ℂ) →ₗ[ℂ] (lw.δ → ℂ))
  have hkey : ∀ γ : levelArithmeticSubgroup l J, (W γ).map (fun o => ι (o : Ql l)) = B * (Matrix.of (AutomorphicCohomology.SphericalLevelStatements.weightEntry lw γ.1)) * B' := by
    intro γ
    apply Matrix.toLin'.injective
    apply LinearMap.ext; intro x
    obtain ⟨v, rfl⟩ := e.surjective x
    rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_toMatrix']
    simp only [LinearMap.comp_apply, Matrix.toLin'_apply]
    rw [← he γ v]
    have h1 : f.symm (e v) = e' v := by simp [f]
    have h2 : (Matrix.of (AutomorphicCohomology.SphericalLevelStatements.weightEntry lw γ.1)) *ᵥ e' v = e' (ρC γ v) := by
      funext p; rw [he' γ v p]; rfl
    simp only [LinearEquiv.coe_coe]
    rw [h1, h2]; simp [f]
  have hBB : B * B' = 1 := by
    have hc : (f : (lw.δ → ℂ) →ₗ[ℂ] (Fin d → ℂ)) ∘ₗ (f.symm : (Fin d → ℂ) →ₗ[ℂ] (lw.δ → ℂ)) = LinearMap.id := by
      ext x; simp
    show LinearMap.toMatrix' _ * LinearMap.toMatrix' _ = 1
    rw [← LinearMap.toMatrix'_comp, hc, LinearMap.toMatrix'_id]
  let Bq := B.map (ι.symm : ℂ →+* Ql l)
  let B'q := B'.map (ι.symm : ℂ →+* Ql l)
  have hBq : Bq * B'q = 1 := by
    rw [← Matrix.map_mul, hBB]; exact Matrix.map_one _ (map_zero _) (map_one _)
  obtain ⟨N, hN⟩ := FramedDeformation.DerivationExistenceScaling.exists_scale (l := l)
    ((Finset.univ.image fun p : Fin d × lw.δ => Bq p.1 p.2) ∪ (Finset.univ.image fun p : lw.δ × Fin d => B'q p.1 p.2))
  have hB : ∀ i a, (l : Ql l) ^ N * Bq i a ∈ Ol l := fun i a =>
    AutomorphyLiftingStatement.mem_padicClosureIntegers_iff_norm_le_one₂.2 (hN _ (Finset.mem_union_left _ (Finset.mem_image.2 ⟨(i, a), Finset.mem_univ _, rfl⟩)))
  have hB' : ∀ a i, (l : Ql l) ^ N * B'q a i ∈ Ol l := fun a i =>
    AutomorphyLiftingStatement.mem_padicClosureIntegers_iff_norm_le_one₂.2 (hN _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(a, i), Finset.mem_univ _, rfl⟩)))
  refine ⟨(b + 2 * N + C) * Module.finrank ℚ L, fun S₂ mm hS hm γ hγ => ?_⟩
  intro i j
  choose z hz1 hz2 using hC (b + 2 * N + C) S₂ mm hS (fun w hw => hm w hw) (by omega) γ.1 hγ
  have hZq : (Matrix.of fun x y => z x y).map (Ol l).subtype = (Matrix.of (AutomorphicCohomology.SphericalLevelStatements.weightEntry lw γ.1)).map (ι.symm : ℂ →+* Ql l) := by
    ext x y; exact hz1 x y
  have hWq : (latticeRepOverIntegers W γ).map (Ol l).subtype = ((W γ).map fun o => ι (o : Ql l)).map (ι.symm : ℂ →+* Ql l) := by
    ext x y; simp [latticeRepOverIntegers, integersInclusion]
  refine ConjugateCongruentToOne.cong_one b N (b + 2 * N + C - C) (by omega) (latticeRepOverIntegers W γ) Bq B'q (Matrix.of fun x y => z x y) hB hB' hBq
    ?_ (fun x y => hz2 x y) i j
  rw [hWq, hkey γ, Matrix.map_mul, Matrix.map_mul, hZq]
end LatticeRepCongruentToOne
end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open ArithmeticGroupCohomology (GLq)
set_option linter.unusedVariables false
open scoped Classical Matrix
noncomputable section
namespace WeightedShifting
namespace CongruenceLevelDescent
theorem cong_le {F : Fld} [NumberField F] {n : ℕ} (S : Finset (Pl F)) (mm : Pl F → ℕ)
    (J : ∀ w : Pl F, Subgroup (GL (Fin n) (Fv F w))) (hK : ∀ v ∈ S, UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v n (mm v) ≤ J v) :
    cong n S mm ≤ arithmeticGroupOfLevel n S J := by
  intro x hx
  simp only [cong, arithmeticGroupOfLevel, Subgroup.mem_iInf, Subgroup.mem_comap] at hx ⊢
  exact fun w hw => hK w hw (hx w hw)
theorem cong_normal {F : Fld} [NumberField F] {n : ℕ} (S : Finset (Pl F)) (mm : Pl F → ℕ)
    (J : ∀ w : Pl F, Subgroup (GL (Fin n) (Fv F w))) (hJ : ∀ v ∈ S, J v ≤ SymplecticTransfer.IntegralGLSubgroup v (Fin n)) :
    ((cong n S mm).subgroupOf (arithmeticGroupOfLevel n S J)).Normal := by
  constructor
  intro x hx g
  rw [Subgroup.mem_subgroupOf] at hx ⊢
  have hg := g.2
  simp only [Subgroup.coe_mul, Subgroup.coe_inv]
  simp only [cong, arithmeticGroupOfLevel, Subgroup.mem_iInf, Subgroup.mem_comap] at hx hg ⊢
  intro w hw
  rw [map_mul, map_mul, map_inv]
  exact UnitaryTraceFormula.LocalRepresentationTraces.conj_mem_principalCongruenceSubgroup₂ UnitaryTraceFormula.os0 _ (hJ w hw (hg w hw)) (hx w hw)
theorem wRep_apply_of_triv {p b d : ℕ} [Fact p.Prime] {Γ : Type} [Group Γ] (Wc : Γ →* Matrix (Fin d) (Fin d) (Ol p)) (g : Γ)
    (hg : ConjugateCongruentToOne.Triv p b (Wc g)) (v : Fin d → Ok p b) : wRep p b d Wc g v = v := by
  have hm : (Wc g).map (algebraMap (Ol p) (Ok p b)) = 1 := by
    ext i j
    have h1 : algebraMap (Ol p) (Ok p b) (Wc g i j) = algebraMap (Ol p) (Ok p b) ((1 : Matrix (Fin d) (Fin d) (Ol p)) i j) :=
      Ideal.Quotient.eq.2 (hg i j)
    rw [Matrix.map_apply, h1, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  show (Wc g).map (algebraMap (Ol p) (Ok p b)) *ᵥ v = v
  rw [hm, Matrix.one_mulVec]
theorem step {F : Fld} [NumberField F] {n p d b : ℕ} [Fact p.Prime] {T : Type} [CommRing T] [Algebra (Ol p) T]
    {Lv : ArithmeticGroupCohomology.Level (Ol p) (ArithmeticGroupCohomology.GLa F n)} (a : Lv.Act T) (Γ C : Subgroup (GLq F n)) (hle : Γ ≤ C)
    (hN : (Γ.subgroupOf C).Normal) (Wc : C →* Matrix (Fin d) (Fin d) (Ol p))
    (htriv : ∀ γ : C, γ.1 ∈ Γ → ConjugateCongruentToOne.Triv p b (Wc γ)) (I : Ideal T) (j : ℕ)
    (hk : ∀ i ≤ j, Kills I (AutomorphicCohomology.coefficientCohomology a (1 : Representation (Ol p) Γ (Ok p b)) ((ArithmeticGroupCohomology.rationalToAdelicGL₅ F n).comp Γ.subtype) i)) :
    Kills (I ^ (j + 1)) (AutomorphicCohomology.coefficientCohomology a (wRep p b d Wc) ((ArithmeticGroupCohomology.rationalToAdelicGL₅ F n).comp C.subtype) j) := by
  have hk' : ∀ i ≤ j, Kills I (AutomorphicCohomology.coefficientCohomology a (1 : Representation (Ol p) Γ (Fin d → Ok p b))
      ((ArithmeticGroupCohomology.rationalToAdelicGL₅ F n).comp Γ.subtype) i) := fun i hi =>
    piKill_holds (Ol p) T (ArithmeticGroupCohomology.GLa F n) Γ (Ok p b) Lv a _ I i (hk i hi) (Fin d) (Fin d → Ok p b) LinearMap.id LinearMap.id
      (fun _ => rfl)
  have key : ∀ i ≤ j, Kills I (groupCohomology (Rep.res (Γ.subgroupOf C).subtype
      (AutomorphicCohomology.coefficientModule a (wRep p b d Wc) ((ArithmeticGroupCohomology.rationalToAdelicGL₅ F n).comp C.subtype))) i) := by
    intro i hi t ht x
    let e := groupCohomology.mapIso
      (B := Rep.res (Γ.subgroupOf C).subtype (AutomorphicCohomology.coefficientModule a (wRep p b d Wc) ((ArithmeticGroupCohomology.rationalToAdelicGL₅ F n).comp C.subtype)))
      (A := AutomorphicCohomology.coefficientModule a (1 : Representation (Ol p) Γ (Fin d → Ok p b)) ((ArithmeticGroupCohomology.rationalToAdelicGL₅ F n).comp Γ.subtype))
      (Subgroup.subgroupOfEquivOfLe hle) (LinearEquiv.refl T _) (fun g => LinearMap.ext fun f => ArithmeticGroupCohomology.Fn.ext (a := a) (N := Fin d → Ok p b) fun y => by
        exact wRep_apply_of_triv Wc g.1 (htriv g.1 g.2) _) i
    have h1 : t • e.toLinearEquiv x = 0 := hk' i hi t ht (e.toLinearEquiv x)
    have h2 := congrArg e.toLinearEquiv.symm h1
    rwa [map_smul, LinearEquiv.symm_apply_apply, map_zero] at h2
  have := hN
  exact nilI_holds T C (Γ.subgroupOf C) _ I j key
end CongruenceLevelDescent
end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
theorem dnA_holds : DnA := by
  intro L _ _ m l _ ι E J wt V _ _ ρC d b W hw hl
  obtain ⟨r₀, hr⟩ := LatticeRepCongruentToOne.triv ι hw hl b
  refine ⟨r₀, fun T _ _ Lv a j S₂ J' mm h I hS hK hr0 hk => ?_⟩
  exact CongruenceLevelDescent.step a (cong m S₂ mm) (arithmeticGroupOfLevel m S₂ J') (CongruenceLevelDescent.cong_le S₂ mm J' fun v hv => (hK v hv).1)
    (CongruenceLevelDescent.cong_normal S₂ mm J' fun v hv => (hK v hv).2) ((latticeRepOverIntegers W).comp (Subgroup.inclusion h))
    (fun γ hγ => by
      have h1 := hr S₂ mm hS hr0 (Subgroup.inclusion h γ) (by rw [Subgroup.coe_inclusion]; exact hγ)
      rw [MonoidHom.comp_apply]; exact h1) I j hk
theorem dnQ_holds : DnQ := by
  intro L _ _ m l _ ι E J wt V _ _ ρC d b W hlev hw hl
  obtain ⟨r₀, hr⟩ := dnA_holds L m l ι E J wt V ρC d b W hw hl
  exact ⟨r₀, fun q M j S₂ S' w a mm h I hS hJ hK hr0 hk =>
    hr _ _ a j S₂ J mm h I hS (fun v hv => ⟨hK v hv, hJ v⟩) hr0 hk⟩
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace AuxiliaryLevelTwistedSatake
variable {L : Fld} [NumberField L] [IsCMField L] (l : ℕ) [Fact l.Prime]
theorem absNorm_conjugatePlace₃ (w : Pl L) : Ideal.absNorm (cP w).asIdeal = Ideal.absNorm w.asIdeal :=
  ArtinSatoTate.Tr.absNorm_comap (NumberField.IsCMField.ringOfIntegersComplexConj L).toRingEquiv.symm w.asIdeal
theorem qu_cP₂ (w : Pl L) : qu l (cP w) = qu l w := by
  unfold qu; rw [absNorm_conjugatePlace₃]
theorem tw_zero (m : ℕ) (S : Finset (Pl L)) : tw l m S 0 = AlgHom.id _ _ := by
  apply MvPolynomial.algHom_ext; intro i; simp [tw]
theorem twist_comp_unitarySatake (m : ℕ) (S : Finset (Pl L)) (j : ℤ) : (tw l m S j).comp (siegelSatake l m S 0) = siegelSatake l m S j := by
  simp only [siegelSatake, tw_zero, AlgHom.id_comp]
theorem heckeOperatorScaling_comp_rename_inl (m q : ℕ) (S : Finset (Pl L)) (w : Fin q → Pl L) (j : ℤ) :
    (heckeOperatorScaling l m q S w (fun v => qu l v ^ j)).comp (rename Sum.inl) = (rename Sum.inl).comp (tw l m S j) := by
  apply MvPolynomial.algHom_ext; intro x
  simp only [AlgHom.comp_apply, heckeOperatorScaling, rename_X, aeval_X, Sum.elim_inl, tw, map_mul, algHom_C, algebraMap_eq]
  congr 3
  split_ifs <;> rw [← zpow_mul] <;> ring_nf
theorem satakeTaylorWiles_tw (m q : ℕ) (S : Finset (Pl L)) (w : Fin q → Pl L) (j : ℤ) :
    (heckeOperatorScaling l m q S w (fun v => qu l v ^ j)).comp (satakeTaylorWiles l m q S w 0) = satakeTaylorWiles l m q S w j := by
  apply MvPolynomial.algHom_ext
  rintro (x | z | z | z)
  · have h := congrArg (fun f => f (siegelSatake l m S 0 (X x))) (heckeOperatorScaling_comp_rename_inl l m q S w j)
    have h2 := congrArg (fun f => f (X x)) (twist_comp_unitarySatake l m S j)
    simp only [AlgHom.comp_apply] at h h2
    simp only [AlgHom.comp_apply, satakeTaylorWiles, aeval_X, Sum.elim_inl, h, h2]
  · simp [satakeTaylorWiles, heckeOperatorScaling]
  · simp only [AlgHom.comp_apply, satakeTaylorWiles, heckeOperatorScaling, aeval_X, Sum.elim_inr, Sum.elim_inl, map_mul, algHom_C, algebraMap_eq]
    rw [← mul_assoc, ← C_mul, ← Units.val_mul, ← zpow_natCast (qu l (w z.1) ^ j), ← zpow_mul, ← zpow_add]
    congr 4; push_cast; ring
  · simp only [AlgHom.comp_apply, satakeTaylorWiles, heckeOperatorScaling, aeval_X, Sum.elim_inr, map_mul, algHom_C, algebraMap_eq, qu_cP₂]
    rw [← mul_assoc, ← C_mul, ← Units.val_mul, ← zpow_natCast (qu l (w z.1) ^ j), ← zpow_mul, ← zpow_add]
    congr 4; push_cast; ring
end AuxiliaryLevelTwistedSatake
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace AnnihilationMonotone
theorem kills_mono {T M : Type} [CommRing T] [AddCommGroup M] [Module T M] {I I' : Ideal T} (h : I ≤ I')
    (hk : Kills I' M) : Kills I M := fun t ht x => hk t (h ht) x
theorem kills_sSup {T M : Type} [CommRing T] [AddCommGroup M] [Module T M] (s : Set (Ideal T))
    (h : ∀ I ∈ s, Kills I M) : Kills (sSup s) M := by
  have hle : sSup s ≤ Module.annihilator T M :=
    sSup_le fun I hI t ht => Module.mem_annihilator.2 (h I hI t ht)
  intro t ht x
  exact Module.mem_annihilator.1 (hle ht) x
theorem kills_pow {T M : Type} [CommRing T] [AddCommGroup M] [Module T M] {I : Ideal T} {N N' : ℕ} (h : N ≤ N')
    (hk : Kills (I ^ N) M) : Kills (I ^ N') M := kills_mono (Ideal.pow_le_pow_right h) hk
variable {L : Fld} [NumberField L] [IsCMField L] {l : ℕ} [Fact l.Prime] {m : ℕ}
theorem faceK_annF {S' : Finset (Pl L)} (A' : (hyperspecialAwayLevel l m S').Act (HeckeRingGLAwayS l m S')) (m' : Pl L → ℕ) (k B : ℕ) :
    KillsFaceCohomology A' m' k B (faceAnnihilator A' m' k B) := by
  intro σ hσ hj q hq
  exact kills_sSup _ fun I hI => hI σ hσ hj q hq
theorem congruenceSubgroup_le_levelGroupAboveP (J : NormFunctor.LvJ L m) {S : Finset (Pl L)} (hS : UnitaryTraceFormula.ovP L l ⊆ S) : arithmeticGroupOfLevel m S J ≤ NormFunctor.levelArithmeticSubgroup l J :=
  le_iInf₂ fun w hw => iInf₂_le w (hS hw)
theorem congruenceSubgroup_ite_le_iwahoriOrIntegralGroup (iw : Prop) {S : Finset (Pl L)} (m₀ : Pl L → ℕ) (hS : UnitaryTraceFormula.ovP L l ⊆ S) :
    arithmeticGroupOfLevel m S (fun w => if w ∈ UnitaryTraceFormula.ovP L l then iwahoriOrHyperspecialLevel₂ iw m w else UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w m (m₀ w)) ≤ arithmeticGroupLevelAtP iw L l m := by
  refine le_iInf₂ fun w hw => (iInf₂_le w (hS hw)).trans (le_of_eq ?_)
  simp only [if_pos hw]
theorem iwahoriOrIntegralGroup_le_levelGroupAboveP (iw : Prop) (J : NormFunctor.LvJ L m) (hJ : ∀ w ∈ UnitaryTraceFormula.ovP L l, J w = iwahoriOrHyperspecialLevel₂ iw m w) :
    arithmeticGroupLevelAtP iw L l m ≤ NormFunctor.levelArithmeticSubgroup l J :=
  le_iInf₂ fun w hw => (iInf₂_le w hw).trans (le_of_eq (by rw [hJ w hw]))
theorem principalCongruence_le_iwahori₂ {F : Type} [Field F] [NumberField F] (w : Pl F) (n : ℕ) {N : ℕ} (hN : 1 ≤ N) : UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w n N ≤ AutomorphicRepresentationsGL.Iw w n := by
  refine (Subgroup.closure_le _).2 fun g hg => Subgroup.subset_closure ⟨hg.1, fun a b hab => ?_⟩
  have h := hg.2 a b
  rw [Matrix.sub_apply, Matrix.one_apply_ne (ne_of_gt hab), sub_zero] at h
  have h0 : 0 ≤ (SymplecticTransfer.qv w)⁻¹ := inv_nonneg.2 (SymplecticTransfer.residueCard_pos₃ w).le
  have h1 : (SymplecticTransfer.qv w)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (SymplecticTransfer.one_lt_residueCard₇ w)
  exact h.trans_lt ((pow_le_of_le_one h0 h1.le (by omega)).trans_lt h1)
theorem principalCongruence_le_integralGL_cm (w : Pl L) (n b : ℕ) : UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w n b ≤ SymplecticTransfer.IntegralGLSubgroup w (Fin n) := (Subgroup.closure_le _).2 fun g hg => hg.1
theorem iwahori_le_integralGL_cm (w : Pl L) (n : ℕ) : AutomorphicRepresentationsGL.Iw w n ≤ SymplecticTransfer.IntegralGLSubgroup w (Fin n) := (Subgroup.closure_le _).2 fun _ hg => hg.1
theorem principalCongruence_le_iwahoriOrIntegralLevel (iw : Prop) (w : Pl L) {N : ℕ} (hN : 1 ≤ N) : UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w m N ≤ iwahoriOrHyperspecialLevel₂ iw m w := by
  unfold iwahoriOrHyperspecialLevel₂; split_ifs
  · exact principalCongruence_le_iwahori₂ w m hN
  · exact principalCongruence_le_integralGL_cm w m N
theorem iwahoriOrIntegralLevel_le_integralGL_cm (iw : Prop) (w : Pl L) : iwahoriOrHyperspecialLevel₂ iw m w ≤ SymplecticTransfer.IntegralGLSubgroup w (Fin m) := by
  unfold iwahoriOrHyperspecialLevel₂; split_ifs
  · exact iwahori_le_integralGL_cm w m
  · exact le_rfl
theorem isTaylorWilesData_of_subset {S S₂ : Finset (Pl L)} {q M : ℕ} {w : Fin q → Pl L} {ϖ u : ∀ i, (Fv L (w i))ˣ} {Pq : Fin q → Ideal Zb}
    {φ τ : Fin q → G} (hS : S ⊆ S₂) (h : IsTaylorWilesData S₂ M w ϖ u Pq φ τ) : IsTaylorWilesData S M w ϖ u Pq φ τ :=
  ⟨fun i => ⟨fun hw => (h.off i).1 (hS hw), (h.off i).2⟩, h.inj, h.auxiliaryLocalDatum₂, h.gal⟩
theorem wOl_apply {E : Cf l} {Γ : Type} [Group Γ] {d : ℕ} (W : Γ →* Matrix (Fin d) (Fin d) (OE E)) (x : Γ) :
    latticeRepOverIntegers W x = (W x).map (integersInclusion E) := rfl
theorem coe_integersInclusion₂ {E : Cf l} (ι : Ql l ≃+* ℂ) : (fun o : Ol l => ι (o : Ql l)) ∘ (integersInclusion E) = fun o : OE E => ι (o : Ql l) :=
  funext fun _ => rfl
end AnnihilationMonotone
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace TwistedGenericVanishing
open AnnihilationMonotone
variable {L : Fld} [NumberField L] [IsCMField L] {l : ℕ} [Fact l.Prime] {m : ℕ}
theorem tw_step (hTQ : TwQ) (hTF : TwF) {S : Finset (Pl L)} {q M : ℕ} {w : Fin q → Pl L} {ϖ u : ∀ i, (Fv L (w i))ˣ}
    {Pq : Fin q → Ideal Zb} {φ τ : Fin q → G} (c : Pl L → (Ol l)ˣ) (mm m' : Pl L → ℕ) (b B N : ℕ)
    (a : (levelTaylorWiles l m q M S w).Act (HeckeRingGLTaylorWiles l m q (addTaylorWilesPlaces S w))) (A' : (hyperspecialAwayLevel l m (addTaylorWilesPlaces S w)).Act (HeckeRingGLAwayS l m (addTaylorWilesPlaces S w)))
    (y : HeckeRingGLTaylorWiles l m q (addTaylorWilesPlaces S w)) (V : Ideal (HeckeRingGLTaylorWiles l m q (addTaylorWilesPlaces S w))) (hcl : ∀ v ∈ S, cP v ∈ S)
    (htw : IsTaylorWilesData S M w ϖ u Pq φ τ) (hsq : IsHeckeActionGLTaylorWiles ϖ u a) (hsph : IsSphG l A') (hc : ExistsTwistingCharacter l m S mm b c)
    (hc' : ExistsTwistingCharacter l m S m' b c)
    (hK : ∀ I₃, KillsFaceCohomology A' m' b B I₃ → ∀ i ≤ B,
      Kills ((Ideal.span {y} * V * I₃.map (rename Sum.inl)) ^ N) (TaylorWilesLevelCohomology a (cong m S mm) b i)) :
    ∀ I₃, KillsFaceCohomology A' m' b B I₃ → ∀ i ≤ B, Kills ((Ideal.span {heckeOperatorScaling l m q _ w c y} * V.map (heckeOperatorScaling l m q _ w c) *
      I₃.map (rename Sum.inl)) ^ N) (TaylorWilesLevelCohomology a (cong m S mm) b i) := by
  intro I₃ hI i hi
  obtain ⟨I', hI', hle⟩ := hTF L l m q b B S m' m' w c A' I₃ (fun _ _ => le_rfl) hsph hc' hI
  have h2 := hTQ L l m q M b i S mm w ϖ u Pq φ τ c a (cong m S mm) _ hcl htw hsq hc le_rfl (hK I' hI' i hi)
  refine kills_mono ?_ h2
  rw [Ideal.map_pow, Ideal.map_mul, Ideal.map_mul, Ideal.map_span, Set.image_singleton]
  exact Ideal.pow_right_mono (mul_le_mul' le_rfl hle) N
theorem heckeOperatorScaling_prime_mul_satake_generic (q : ℕ) (S' : Finset (Pl L)) (w : Fin q → Pl L) (j : ℤ) (ℓ : ℕ) :
    heckeOperatorScaling l m q S' w (fun v => qu l v ^ j) ((l : HeckeRingGLTaylorWiles l m q S') * rename Sum.inl (siegelSatake l m S' 0 (gen l (2 * m) S' ℓ))) =
      rename Sum.inl (twistedSatakeGeneric l m S' j ℓ) := by
  have h := congrArg (fun f => f (siegelSatake l m S' 0 (gen l (2 * m) S' ℓ))) (AuxiliaryLevelTwistedSatake.heckeOperatorScaling_comp_rename_inl l m q S' w j)
  have h2 := congrArg (fun f => f (gen l (2 * m) S' ℓ)) (AuxiliaryLevelTwistedSatake.twist_comp_unitarySatake l m S' j)
  simp only [AlgHom.comp_apply] at h h2
  rw [map_mul, map_natCast, h, h2, twistedSatakeGeneric, map_mul, map_natCast]
theorem map_map_alg {R A B C : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing C] [Algebra R A] [Algebra R B]
    [Algebra R C] (f : A →ₐ[R] B) (g : B →ₐ[R] C) (I : Ideal A) : (I.map f).map g = I.map (g.comp f) :=
  Ideal.map_map (f : A →+* B) (g : B →+* C)
theorem map_satakeTaylorWiles_map_heckeOperatorScaling (q : ℕ) (S' : Finset (Pl L)) (w : Fin q → Pl L) (j : ℤ) (V : Ideal (HeckeRingUnitaryTaylorWiles l (2 * m) q m S')) :
    (V.map (satakeTaylorWiles l m q S' w 0)).map (heckeOperatorScaling l m q S' w (fun v => qu l v ^ j)) = V.map (satakeTaylorWiles l m q S' w j) := by
  rw [map_map_alg, AuxiliaryLevelTwistedSatake.satakeTaylorWiles_tw]
end TwistedGenericVanishing
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace AnnihilationLevelDescent
open AnnihilationMonotone
open NormFunctor (LvJ levelArithmeticSubgroup LatOf IsHyperspecialOutsideLevel AdmissibleFieldData TwOf placesOverSplitPrimes AnnihilatesLatticeCohomology arithmeticSubgroupEmbedding IntegersModPrimePow)
theorem comp_incl {Γ M : Type} [Group Γ] [Monoid M] {A B C : Subgroup Γ} (f : C →* M) (h1 : A ≤ B) (h2 : B ≤ C) :
    (f.comp (Subgroup.inclusion h2)).comp (Subgroup.inclusion h1) = f.comp (Subgroup.inclusion (h1.trans h2)) := rfl
theorem incl_app {Γ M : Type} [Group Γ] [Monoid M] {B C : Subgroup Γ} (f : C →* M) (h2 : B ≤ C) (γ : Γ) (hγ : γ ∈ B)
    (hγ' : γ ∈ C) : (f.comp (Subgroup.inclusion h2)) ⟨γ, hγ⟩ = f ⟨γ, hγ'⟩ := rfl
variable {L : Fld} [NumberField L] [IsCMField L] {l : ℕ} [Fact l.Prime] {m : ℕ}
theorem ann_of (hMC : ModCore) (hTV : CohomologyVanishesAboveTopDegree) {E : Cf l} {J : LvJ L m} {S : Finset (Pl L)} {E₀ : Fld} {q n : ℕ}
    {Q : FramedDeformation.TaylorWilesPrimes q} {Y : TaylorWilesLevelData₂ (l := l) E J S q n} (hm : 0 < m) (hfd : FiniteDimensional ℚ_[l] E) (hJ : IsHyperspecialOutsideLevel l J S)
    (hF : AdmissibleFieldData l m L E₀ S) (hT : TwOf Y Q (placesOverSplitPrimes E₀ L)) (S₂ : Finset (Pl L)) {d : ℕ} (b : ℕ)
    (W : levelArithmeticSubgroup l J →* Matrix (Fin d) (Fin d) (OE E)) (h : arithmeticGroupOfLevel m S₂ J ≤ levelArithmeticSubgroup l J)
    (a : (levelTaylorWiles l m q (l ^ n) S₂ Y.w).Act (HeckeRingGLTaylorWiles l m q (addTaylorWilesPlaces S₂ Y.w))) (I : Ideal (HeckeRingGLTaylorWiles l m q (addTaylorWilesPlaces S₂ Y.w)))
    (hS : S ⊆ S₂) (hc : ∀ v ∈ S₂, cP v ∈ S₂) (htw : IsTaylorWilesData S₂ (l ^ n) Y.w Y.ϖ Y.u Q.P Q.φ Q.τ)
    (hsp : ∀ i, UnitarySimilitudeShimura.SplitE E₀ (cP (Y.w i))) (hsq : IsHeckeActionGLTaylorWiles Y.ϖ Y.u a)
    (hk : ∀ j < m ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP L), Kills I (TaylorWilesCongruenceCohomology a W h b j)) :
    ∀ f ∈ pullbackHeckeIdeal Y E₀ (addTaylorWilesPlaces S₂ Y.w) I, AnnihilatesCohomology Y W b f := by
  intro f hf j
  by_cases hj : j < m ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP L)
  · exact hMC L m l E J S E₀ q n Q Y hm hfd hJ hF hT S₂ d b j W h a I hS hc htw hsp hsq (hk j hj) f hf
  · exact hTV L m l E J S E₀ q n Q Y hm hfd hJ hF hT d b j W (by omega) f
theorem kills_cohW_of_inclusion (hDS : DnS) {E : Cf l} (J : LvJ L m) (iw : Prop) (hJ : ∀ w ∈ UnitaryTraceFormula.ovP L l, J w = iwahoriOrHyperspecialLevel₂ iw m w)
    {d : ℕ} (b : ℕ) (W : levelArithmeticSubgroup l J →* Matrix (Fin d) (Fin d) (OE E)) {S : Finset (Pl L)} (hovS : UnitaryTraceFormula.ovP L l ⊆ S)
    (hcl : ∀ v ∈ S, cP v ∈ S) (m₀ : Pl L → ℕ) (hJS : ∀ v ∈ S, v ∉ UnitaryTraceFormula.ovP L l → J v = UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v m (m₀ v))
    (hm₀ : ∀ v ∉ S, m₀ v = 1) {q M : ℕ} {w : Fin q → Pl L} {ϖ u : ∀ i, (Fv L (w i))ˣ} {Pq : Fin q → Ideal Zb}
    {φ τ : Fin q → G} (htw : IsTaylorWilesData S M w ϖ u Pq φ τ) (a : (levelTaylorWiles l m q M S w).Act (HeckeRingGLTaylorWiles l m q (addTaylorWilesPlaces S w)))
    (hsq : IsHeckeActionGLTaylorWiles ϖ u a) (A' : (hyperspecialAwayLevel l m (addTaylorWilesPlaces S w)).Act (HeckeRingGLAwayS l m (addTaylorWilesPlaces S w))) (hsph : IsSphG l A')
    (h : arithmeticGroupOfLevel m S J ≤ levelArithmeticSubgroup l J)
    (h' : arithmeticGroupOfLevel m (addTaylorWilesPlaces S w) (fun v => if v ∈ UnitaryTraceFormula.ovP L l then iwahoriOrHyperspecialLevel₂ iw m v else UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v m (m₀ v)) ≤ arithmeticGroupLevelAtP iw L l m)
    (K : Ideal (HeckeRingGLAwayS l m (addTaylorWilesPlaces S w))) (B : ℕ)
    (hK : ∀ i ≤ B, Kills K (AutomorphicCohomology.coefficientCohomology A' (wRep l b d ((((latticeRepOverIntegers W).comp (Subgroup.inclusion (iwahoriOrIntegralGroup_le_levelGroupAboveP iw J hJ))).comp
      (Subgroup.inclusion h')))) ((ArithmeticGroupCohomology.rationalToAdelicGL₅ L m).comp (Subgroup.subtype _)) i)) :
    ∀ j ≤ B, Kills ((K.map (rename Sum.inl) : Ideal (HeckeRingGLTaylorWiles l m q (addTaylorWilesPlaces S w))) ^ (j + 1)) (TaylorWilesCongruenceCohomology a W h b j) := by
  intro j hj
  exact hDS L m l E J iw d b q M j W ((latticeRepOverIntegers W).comp (Subgroup.inclusion (iwahoriOrIntegralGroup_le_levelGroupAboveP iw J hJ))) S w ϖ u Pq φ τ m₀ a A' h h' K
    hovS hcl hJ hJS hm₀ htw (fun γ h1 h2 => incl_app _ _ γ h1 h2) hsq hsph (fun i hi => hK i (hi.trans hj))
theorem kill_i0 (hA : DnA) (hDS : DnS) (ι : Ql l ≃+* ℂ) {E : Cf l} (J : LvJ L m) (wt : (L →+* ℂ) → Fin m → ℤ) {V : Type}
    [AddCommGroup V] [Module ℂ V] (ρC : Representation ℂ (ArithmeticGroupCohomology.GLq L m) V) {d : ℕ} (b : ℕ)
    (W : levelArithmeticSubgroup l J →* Matrix (Fin d) (Fin d) (OE E)) (hw : AutomorphicCohomology.IsWt wt ρC) (hL : LatOf ι ρC W) (iw : Prop)
    (hJ : ∀ w ∈ UnitaryTraceFormula.ovP L l, J w = iwahoriOrHyperspecialLevel₂ iw m w) {S : Finset (Pl L)} (hovS : UnitaryTraceFormula.ovP L l ⊆ S)
    (hcl : ∀ v ∈ S, cP v ∈ S) (m₀ : Pl L → ℕ) (hJS : ∀ v ∈ S, v ∉ UnitaryTraceFormula.ovP L l → J v = UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v m (m₀ v))
    (hm₀ : ∀ v ∉ S, m₀ v = 1) {q M : ℕ} {w : Fin q → Pl L} {ϖ u : ∀ i, (Fv L (w i))ˣ} {Pq : Fin q → Ideal Zb}
    {φ τ : Fin q → G} (htw : IsTaylorWilesData S M w ϖ u Pq φ τ) (a : (levelTaylorWiles l m q M S w).Act (HeckeRingGLTaylorWiles l m q (addTaylorWilesPlaces S w)))
    (hsq : IsHeckeActionGLTaylorWiles ϖ u a) (A' : (hyperspecialAwayLevel l m (addTaylorWilesPlaces S w)).Act (HeckeRingGLAwayS l m (addTaylorWilesPlaces S w))) (hsph : IsSphG l A')
    (h : arithmeticGroupOfLevel m S J ≤ levelArithmeticSubgroup l J) (mm : Pl L → ℕ) (hmm1 : ∀ v ∉ UnitaryTraceFormula.ovP L l, mm v = m₀ v)
    (hmm2 : ∀ v ∈ UnitaryTraceFormula.ovP L l, 1 ≤ mm v) (hmm3 : ∀ v ∈ UnitaryTraceFormula.ovP L l, Classical.choose (hA L m l ι E J wt V ρC d b W hw hL) ≤ mm v)
    (K : Ideal (HeckeRingGLAwayS l m (addTaylorWilesPlaces S w))) (B : ℕ) (hK : ∀ i ≤ B, Kills K (HeckeCohomologyGL l A' (cong m (addTaylorWilesPlaces S w) mm) b i)) :
    ∀ j < B, Kills ((K.map (rename Sum.inl) : Ideal (HeckeRingGLTaylorWiles l m q (addTaylorWilesPlaces S w))) ^ ((j + 1) * (j + 1))) (TaylorWilesCongruenceCohomology a W h b j) := by
  intro j hj
  have hS' : UnitaryTraceFormula.ovP L l ⊆ addTaylorWilesPlaces S w := fun v hv => Finset.mem_union_left _ (Finset.mem_union_left _ (hovS hv))
  have h' := congruenceSubgroup_ite_le_iwahoriOrIntegralGroup (m := m) iw m₀ hS'
  have hlev : ∀ v ∈ addTaylorWilesPlaces S w, UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v m (mm v) ≤ (fun v => if v ∈ UnitaryTraceFormula.ovP L l then iwahoriOrHyperspecialLevel₂ iw m v else UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v m (m₀ v)) v ∧
      (fun v => if v ∈ UnitaryTraceFormula.ovP L l then iwahoriOrHyperspecialLevel₂ iw m v else UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v m (m₀ v)) v ≤ SymplecticTransfer.IntegralGLSubgroup v (Fin m) := by
    intro v _
    by_cases hp : v ∈ UnitaryTraceFormula.ovP L l
    · simp only [if_pos hp]; exact ⟨principalCongruence_le_iwahoriOrIntegralLevel iw v (hmm2 v hp), iwahoriOrIntegralLevel_le_integralGL_cm iw v⟩
    · simp only [if_neg hp, hmm1 v hp]; exact ⟨le_rfl, principalCongruence_le_integralGL_cm v m _⟩
  have hD : ∀ i ≤ j, Kills (K ^ (i + 1)) (AutomorphicCohomology.coefficientCohomology A' (wRep l b d ((latticeRepOverIntegers W).comp (Subgroup.inclusion (h'.trans (iwahoriOrIntegralGroup_le_levelGroupAboveP iw J hJ)))))
      ((ArithmeticGroupCohomology.rationalToAdelicGL₅ L m).comp (Subgroup.subtype _)) i) := fun i hi =>
    Classical.choose_spec (hA L m l ι E J wt V ρC d b W hw hL) (HeckeRingGLAwayS l m (addTaylorWilesPlaces S w)) (hyperspecialAwayLevel l m (addTaylorWilesPlaces S w)) A' i (addTaylorWilesPlaces S w)
      _ mm (h'.trans (iwahoriOrIntegralGroup_le_levelGroupAboveP iw J hJ)) K hS' hlev hmm3 (fun i' hi' => hK i' (by omega))
  have hE := kills_cohW_of_inclusion hDS J iw hJ b W hovS hcl m₀ hJS hm₀ htw a hsq A' hsph h h' (K ^ (j + 1)) j
    (fun i hi => by rw [comp_incl]; exact kills_pow (I := K) (by omega) (hD i hi)) j le_rfl
  rwa [Ideal.map_pow, ← pow_mul] at hE
theorem kills_pow_taylorWilesCongruenceCohomology (hQ : DnQ) (ι : Ql l ≃+* ℂ) {E : Cf l} (J : LvJ L m) (wt : (L →+* ℂ) → Fin m → ℤ) {V : Type}
    [AddCommGroup V] [Module ℂ V] (ρC : Representation ℂ (ArithmeticGroupCohomology.GLq L m) V) {d : ℕ} (b : ℕ)
    (W : levelArithmeticSubgroup l J →* Matrix (Fin d) (Fin d) (OE E)) (hlv : ArithmeticGroupCohomology.IsLev J) (hw : AutomorphicCohomology.IsWt wt ρC) (hL : LatOf ι ρC W)
    {S₂ : Finset (Pl L)} {q M : ℕ} {w : Fin q → Pl L} (a : (levelTaylorWiles l m q M S₂ w).Act (HeckeRingGLTaylorWiles l m q (addTaylorWilesPlaces S₂ w)))
    (mm : Pl L → ℕ) (h : arithmeticGroupOfLevel m S₂ J ≤ levelArithmeticSubgroup l J) (I : Ideal (HeckeRingGLTaylorWiles l m q (addTaylorWilesPlaces S₂ w))) (hov : UnitaryTraceFormula.ovP L l ⊆ S₂)
    (hJK : ∀ v, J v ≤ SymplecticTransfer.IntegralGLSubgroup v (Fin m)) (hKm : ∀ v ∈ S₂, UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v m (mm v) ≤ J v)
    (hr : ∀ v ∈ UnitaryTraceFormula.ovP L l, Classical.choose (hQ L m l ι E J wt V ρC d b W hlv hw hL) ≤ mm v) (B : ℕ)
    (hI : ∀ i ≤ B, Kills I (TaylorWilesLevelCohomology a (cong m S₂ mm) b i)) : ∀ j ≤ B, Kills (I ^ (j + 1)) (TaylorWilesCongruenceCohomology a W h b j) := fun j hj =>
  Classical.choose_spec (hQ L m l ι E J wt V ρC d b W hlv hw hL) q M j S₂ (addTaylorWilesPlaces S₂ w) w a mm h I hov hJK hKm hr
    (fun i hi => hI i (hi.trans hj))
theorem existsTwistingCharacter_of_mul_finrank_le (hN : TwistCharacterExistence.NuEx) (S : Finset (Pl L)) (mm : Pl L → ℕ) (k : ℕ) (j : ℤ) (hov : UnitaryTraceFormula.ovP L l ⊆ S)
    (hd : ∀ w ∈ UnitaryTraceFormula.ovP L l, k * Module.finrank ℚ L ≤ mm w) : ExistsTwistingCharacter l m S mm k (fun v => qu l v ^ j) := by
  obtain ⟨ν, h1, h2, h3, h4⟩ := hN L l m S mm k j hov hd
  refine ⟨ν, h1, h2, h3, fun x => ?_⟩
  rw [h4 x, ← zpow_mul]
  congr 1
  split_ifs <;> ring
end AnnihilationLevelDescent
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace AnnihilatingIdealBounds
open AnnihilationMonotone TwistedGenericVanishing AnnihilationLevelDescent
variable {L : Fld} [NumberField L] [IsCMField L] {l : ℕ} [Fact l.Prime] {m : ℕ}
theorem kill_i1 (hTQ : TwQ) (hTF : TwF) (hN : TwistCharacterExistence.NuEx) {S₂ : Finset (Pl L)} {q M : ℕ} {w : Fin q → Pl L}
    {ϖ u : ∀ i, (Fv L (w i))ˣ} {Pq : Fin q → Ideal Zb} {φ τ : Fin q → G} (cv : Pl L → (Ol l)ˣ) (mm m' : Pl L → ℕ)
    (b B N : ℕ) (j : ℤ) (ℓ : ℕ) (a : (levelTaylorWiles l m q M S₂ w).Act (HeckeRingGLTaylorWiles l m q (addTaylorWilesPlaces S₂ w)))
    (A' : (hyperspecialAwayLevel l m (addTaylorWilesPlaces S₂ w)).Act (HeckeRingGLAwayS l m (addTaylorWilesPlaces S₂ w))) (hov : UnitaryTraceFormula.ovP L l ⊆ S₂) (hcl : ∀ v ∈ S₂, cP v ∈ S₂)
    (htw : IsTaylorWilesData S₂ M w ϖ u Pq φ τ) (hsq : IsHeckeActionGLTaylorWiles ϖ u a) (hsph : IsSphG l A')
    (hdm : ∀ v ∈ UnitaryTraceFormula.ovP L l, b * Module.finrank ℚ L ≤ mm v) (hdm' : ∀ v ∈ UnitaryTraceFormula.ovP L l, b * Module.finrank ℚ L ≤ m' v)
    (hcv : ExistsTwistingCharacter l m S₂ mm b cv) (hcv' : ExistsTwistingCharacter l m S₂ m' b cv) (V0 : Ideal (HeckeRingUnitaryTaylorWiles l (2 * m) q m (addTaylorWilesPlaces S₂ w)))
    (hK : ∀ I₃, KillsFaceCohomology A' m' b B I₃ → ∀ i ≤ B, Kills ((genericElementIdeal l m q (addTaylorWilesPlaces S₂ w) ℓ * V0.map (satakeTaylorWiles l m q _ w 0) *
      I₃.map (rename Sum.inl)) ^ N) (TaylorWilesLevelCohomology a (cong m S₂ mm) b i)) :
    ∀ i ≤ B, Kills ((Ideal.span {heckeOperatorScaling l m q _ w cv (rename Sum.inl (twistedSatakeGeneric l m _ j ℓ))} *
      ((V0.map (satakeTaylorWiles l m q _ w j)).map (heckeOperatorScaling l m q _ w cv)) * (faceAnnihilator A' m' b B).map (rename Sum.inl)) ^ N)
      (TaylorWilesLevelCohomology a (cong m S₂ mm) b i) := by
  have h1 := tw_step hTQ hTF (fun v => qu l v ^ j) mm m' b B N a A'
    ((l : HeckeRingGLTaylorWiles l m q (addTaylorWilesPlaces S₂ w)) * rename Sum.inl (siegelSatake l m _ 0 (gen l (2 * m) _ ℓ))) (V0.map (satakeTaylorWiles l m q _ w 0))
    hcl htw hsq hsph (existsTwistingCharacter_of_mul_finrank_le hN S₂ mm b j hov hdm) (existsTwistingCharacter_of_mul_finrank_le hN S₂ m' b j hov hdm') hK
  have h2 := tw_step hTQ hTF cv mm m' b B N a A' _ _ hcl htw hsq hsph hcv hcv' h1
  have h3 := h2 _ (faceK_annF A' m' b B)
  rwa [heckeOperatorScaling_prime_mul_satake_generic, map_satakeTaylorWiles_map_heckeOperatorScaling] at h3
theorem annihilatorIdeal_le {S' : Finset (Pl L)} (q : ℕ) (j₁ j₂ : ℤ) (ℓ : ℕ) (V1 V2 I₃ : Ideal (HeckeRingGLAwayS l m S')) :
    ((Ideal.span {twistedSatakeGeneric l m S' j₁ ℓ * twistedSatakeGeneric l m S' j₂ ℓ} * V1 * V2 * I₃).map (rename Sum.inl) : Ideal (HeckeRingGLTaylorWiles l m q S')) ≤
      (Ideal.span {(l : HeckeRingGLAwayS l m S') * siegelSatake l m S' j₁ (gen l (2 * m) S' ℓ) * siegelSatake l m S' j₂ (gen l (2 * m) S' ℓ)} *
        V1 * V2 * I₃).map (rename Sum.inl) := by
  refine Ideal.map_mono (mul_le_mul' (mul_le_mul' (mul_le_mul' ?_ le_rfl) le_rfl) le_rfl)
  rw [Ideal.span_singleton_le_span_singleton]
  exact ⟨(l : HeckeRingGLAwayS l m S'), by unfold twistedSatakeGeneric; ring⟩
end AnnihilatingIdealBounds
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace LevelExponentInclusions
open AnnihilationMonotone TwistedGenericVanishing AnnihilationLevelDescent AnnihilatingIdealBounds
open NormFunctor (LvJ levelArithmeticSubgroup LatOf IsHyperspecialOutsideLevel AdmissibleFieldData TwOf placesOverSplitPrimes)
theorem exp_le2 {N c j B : ℕ} (h : N ≤ c) (hj : j ≤ B) : N * ((j + 1) * (j + 1)) ≤ c * (B + 1) * (B + 1) := by
  rw [mul_assoc]; exact Nat.mul_le_mul h (Nat.mul_le_mul (by omega) (by omega))
theorem exp_le1 {N c j B : ℕ} (h : N ≤ c) (hj : j ≤ B) : N * (j + 1) ≤ c * (B + 1) * (B + 1) :=
  (Nat.mul_le_mul h (by omega : j + 1 ≤ B + 1)).trans (Nat.le_mul_of_pos_right _ (by omega))
theorem conjugatePlace_involutive {L : Fld} [NumberField L] [IsCMField L] (v : Pl L) : cP (cP v) = v := UnitaryLift.conjPlace_conjPlace₆ v
theorem conjugatePlace_ne_and_mem_addAuxiliaryPlaces {L : Fld} [NumberField L] [IsCMField L] {S : Finset (Pl L)} {q : ℕ} {w : Fin q → Pl L}
    (hS : ∀ v ∈ S, cP v ≠ v ∧ cP v ∈ S) (hw : ∀ i, cP (w i) ≠ w i) : ∀ v ∈ addTaylorWilesPlaces S w, cP v ≠ v ∧ cP v ∈ addTaylorWilesPlaces S w := by
  intro v hv
  simp only [addTaylorWilesPlaces, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hv ⊢
  rcases hv with (hv | ⟨i, rfl⟩) | ⟨i, rfl⟩
  · exact ⟨(hS v hv).1, Or.inl (Or.inl (hS v hv).2)⟩
  · exact ⟨hw i, Or.inr ⟨i, rfl⟩⟩
  · rw [conjugatePlace_involutive]; exact ⟨fun h => hw i h.symm, Or.inl (Or.inr ⟨i, rfl⟩)⟩
theorem placesAbove_subset_addAuxiliaryPlaces {L : Fld} [NumberField L] [IsCMField L] {l : ℕ} {S : Finset (Pl L)} {q : ℕ} (w : Fin q → Pl L)
    (h : UnitaryTraceFormula.ovP L l ⊆ S) : UnitaryTraceFormula.ovP L l ⊆ addTaylorWilesPlaces S w := fun v hv => Finset.mem_union_left _ (Finset.mem_union_left _ (h hv))
theorem cP_stable_insert {L : Fld} [NumberField L] [IsCMField L] {S S₂ : Finset (Pl L)} {q₂ : Pl L}
    (hS : ∀ v ∈ S, cP v ≠ v ∧ cP v ∈ S) (hq : cP q₂ ≠ q₂) (h : S₂ = insert q₂ (insert (cP q₂) S)) :
    ∀ v ∈ S₂, cP v ≠ v ∧ cP v ∈ S₂ := by
  subst h; intro v hv
  simp only [Finset.mem_insert] at hv ⊢
  rcases hv with rfl | rfl | hv
  · exact ⟨hq, Or.inr (Or.inl rfl)⟩
  · rw [conjugatePlace_involutive]; exact ⟨fun h => hq h.symm, Or.inl rfl⟩
  · exact ⟨(hS v hv).1, Or.inr (Or.inr (hS v hv).2)⟩
theorem level_le_integralGL {L : Fld} [NumberField L] [IsCMField L] {l m : ℕ} (iw : Prop) {J : LvJ L m} {S : Finset (Pl L)}
    {m₀ : Pl L → ℕ} (hoff : ∀ w ∉ S, J w = SymplecticTransfer.IntegralGLSubgroup w (Fin m)) (hJl : ∀ w ∈ UnitaryTraceFormula.ovP L l, J w = iwahoriOrHyperspecialLevel₂ iw m w)
    (hJS : ∀ v ∈ S, v ∉ UnitaryTraceFormula.ovP L l → J v = UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v m (m₀ v)) : ∀ v, J v ≤ SymplecticTransfer.IntegralGLSubgroup v (Fin m) := by
  intro v
  by_cases hp : v ∈ UnitaryTraceFormula.ovP L l
  · rw [hJl v hp]; exact iwahoriOrIntegralLevel_le_integralGL_cm iw v
  · by_cases hs : v ∈ S
    · rw [hJS v hs hp]; exact principalCongruence_le_integralGL_cm v m _
    · rw [hoff v hs]
theorem principalCongruence_le_level {L : Fld} [NumberField L] [IsCMField L] {l m : ℕ} (iw : Prop) {J : LvJ L m} {S : Finset (Pl L)}
    {m₀ mm : Pl L → ℕ} (hoff : ∀ w ∉ S, J w = SymplecticTransfer.IntegralGLSubgroup w (Fin m)) (hJl : ∀ w ∈ UnitaryTraceFormula.ovP L l, J w = iwahoriOrHyperspecialLevel₂ iw m w)
    (hJS : ∀ v ∈ S, v ∉ UnitaryTraceFormula.ovP L l → J v = UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v m (m₀ v)) (hmm1 : ∀ v ∉ UnitaryTraceFormula.ovP L l, mm v = m₀ v)
    (hmm2 : ∀ v ∈ UnitaryTraceFormula.ovP L l, 1 ≤ mm v) : ∀ v, UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v m (mm v) ≤ J v := by
  intro v
  by_cases hp : v ∈ UnitaryTraceFormula.ovP L l
  · rw [hJl v hp]; exact principalCongruence_le_iwahoriOrIntegralLevel iw v (hmm2 v hp)
  · rw [hmm1 v hp]
    by_cases hs : v ∈ S
    · rw [hJS v hs hp]
    · rw [hoff v hs]; exact principalCongruence_le_integralGL_cm v m _
end LevelExponentInclusions
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace AllWeightsCriterion
open AnnihilationMonotone
variable {L : Fld} [NumberField L] [IsCMField L] {l : ℕ} [Fact l.Prime] {m : ℕ}
theorem isWtAll_of (iw : Prop) {E : Cf l} (J : NormFunctor.LvJ L m) (ι : Ql l ≃+* ℂ) (wt : (L →+* ℂ) → Fin m → ℤ) {V : Type}
    [AddCommGroup V] [Module ℂ V] (ρC : Representation ℂ (ArithmeticGroupCohomology.GLq L m) V) {d : ℕ}
    (W : NormFunctor.levelArithmeticSubgroup l J →* Matrix (Fin d) (Fin d) (OE E)) (hJ : ∀ w ∈ UnitaryTraceFormula.ovP L l, J w = iwahoriOrHyperspecialLevel₂ iw m w)
    (hL : NormFunctor.LatOf ι ρC W) (hw : AutomorphicCohomology.IsWt wt ρC) :
    IsWtAll ι wt (arithmeticGroupLevelAtP iw L l m) ((latticeRepOverIntegers W).comp (Subgroup.inclusion (iwahoriOrIntegralGroup_le_levelGroupAboveP iw J hJ))) := by
  obtain ⟨e, he⟩ := hL
  refine ⟨V, _, _, ρC, e, hw, fun γ v => ?_⟩
  have h1 := he (Subgroup.inclusion (iwahoriOrIntegralGroup_le_levelGroupAboveP iw J hJ) γ) v
  rw [Subgroup.coe_inclusion] at h1
  rw [MonoidHom.comp_apply, wOl_apply, Matrix.map_map, coe_integersInclusion₂]
  exact h1
end AllWeightsCriterion
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace AnnihilationAssembly
open AnnihilationMonotone TwistedGenericVanishing AnnihilationLevelDescent AnnihilatingIdealBounds LevelExponentInclusions AllWeightsCriterion
open NormFunctor (LvJ levelArithmeticSubgroup LatOf IsHyperspecialOutsideLevel AdmissibleFieldData TwOf placesOverSplitPrimes)
theorem idealPowersAnnihilateCohomology_of_actions (hG : ∀ n, 0 < n → DeepLevelClassesAllTwists n) (hA : DnA) (hHG : ∀ n, 0 < n → HGx n) (hDX : ∀ n, 0 < n → DeepLevelAllClasses n)
    (hTQ : TwQ) (hTF : TwF) (hNu : TwistCharacterExistence.NuEx) (hAQ : GLTaylorWilesActionExists) (hAG : SphericalOperatorsAct) (hMC : ModCore) (hTV : CohomologyVanishesAboveTopDegree)
    (hDQ : DnQ) (hDS : DnS) (hGO : GoodOf) : IdealPowersAnnihilateCohomology := by
  intro m A
  rcases Nat.lt_or_ge 1 m with hm | hm
  swap
  · exact ⟨0, fun iw L _ _ l _ ι wt J S S₂ E₀ E cv q₂ m₀ V _ _ ρC d q W h1 => absurd h1 (by omega)⟩
  obtain ⟨B', hB'⟩ := hHG m (by omega) A
  refine ⟨B', fun iw L _ _ l _ ι wt J S S₂ E₀ E cv q₂ m₀ V _ _ ρC d q W _ hwt hF hJ hJl hfd hw hL hq₂ hq₂c hS₂ hm₀c hJS
    hm₀ hcv hcv' hTC => ?_⟩
  obtain ⟨⟨hBase, hBs, hSp, hOv⟩, -⟩ := hGO L m l ι E₀ S hm hF
  have hovS : UnitaryTraceFormula.ovP L l ⊆ S := fun v hv => hJ.ell v hv
  have hSS₂ : S ⊆ S₂ := by subst hS₂; intro v hv; simp [hv]
  have hclS : ∀ v ∈ S, cP v ∈ S := fun v hv => (hSp v hv).2
  have hspS₂ := cP_stable_insert hSp hq₂c hS₂
  have hovS₂ := hovS.trans hSS₂
  have hWt := isWtAll_of iw J ι wt ρC W hJl hL hw
  obtain ⟨N₀, hN₀⟩ := hB' iw L l ι E₀ wt d (m ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP L)) _ hBase hBs hOv hwt le_rfl hWt
  obtain ⟨N₂, hN₂⟩ := hDX m (by omega) (Fintype.card (AutomorphicRepresentationsGL.CP L)) (m ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP L)) q
  obtain ⟨N₃, hN₃⟩ := hG m (by omega) (Fintype.card (AutomorphicRepresentationsGL.CP L)) (m ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP L))
  refine ⟨(N₀ + N₂ + N₃) * (m ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP L) + 1) * (m ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP L) + 1),
    fun n b Q Y hT htw hsp => ?_⟩
  have hTWS := isTaylorWilesData_of_subset hSS₂ htw
  have hspS' := conjugatePlace_ne_and_mem_addAuxiliaryPlaces hSp fun i => (hTWS.off i).2.1
  have hovS' := placesAbove_subset_addAuxiliaryPlaces (l := l) Y.w hovS
  obtain ⟨bad₀, hbad₀⟩ := hN₀ (addTaylorWilesPlaces S Y.w) m₀ hspS' hovS' hm₀c
  obtain ⟨bad₂, hbad₂⟩ := hN₂ (2 * m + 1) L l ι E₀ S₂ le_rfl rfl hBase hBs hspS₂ hovS₂ m₀ hm₀c n Y.w Y.ϖ Y.u Q.P Q.φ Q.τ htw
  obtain ⟨bad₃, hbad₃⟩ := hN₃ L l ι E₀ (addTaylorWilesPlaces S Y.w) rfl hBase hBs hspS' hovS' m₀ hm₀c
  refine ⟨bad₀ ∪ bad₂ ∪ bad₃, fun ℓ hℓ hbad hsplit => ?_⟩
  simp only [Finset.mem_union, not_or] at hbad
  obtain ⟨⟨hb₀, hb₂⟩, hb₃⟩ := hbad
  have hq₂ov : q₂ ∉ UnitaryTraceFormula.ovP L l := fun h => hq₂ (hovS h)
  have hmm1 : ∀ v ∉ UnitaryTraceFormula.ovP L l, (fun v => if v ∈ UnitaryTraceFormula.ovP L l then max (max (Classical.choose (hA L m l ι E J wt V ρC d b W hw hL))
      (Classical.choose (hDQ L m l ι E J wt V ρC d b W hJ.lev hw hL))) (b * Module.finrank ℚ L + 1) else m₀ v) v = m₀ v :=
    fun v hv => if_neg hv
  set mm : Pl L → ℕ := fun v => if v ∈ UnitaryTraceFormula.ovP L l then max (max (Classical.choose (hA L m l ι E J wt V ρC d b W hw hL))
      (Classical.choose (hDQ L m l ι E J wt V ρC d b W hJ.lev hw hL))) (b * Module.finrank ℚ L + 1) else m₀ v with hmm
  have hmmA : ∀ v ∈ UnitaryTraceFormula.ovP L l, Classical.choose (hA L m l ι E J wt V ρC d b W hw hL) ≤ mm v := fun v hv => by
    simp only [hmm, if_pos hv]; omega
  have hmmQ : ∀ v ∈ UnitaryTraceFormula.ovP L l, Classical.choose (hDQ L m l ι E J wt V ρC d b W hJ.lev hw hL) ≤ mm v := fun v hv => by
    simp only [hmm, if_pos hv]; omega
  have hmmD : ∀ v ∈ UnitaryTraceFormula.ovP L l, b * Module.finrank ℚ L + 1 ≤ mm v := fun v hv => by
    simp only [hmm, if_pos hv]; omega
  have hmm2 : ∀ v ∈ UnitaryTraceFormula.ovP L l, 1 ≤ mm v := fun v hv => by have := hmmD v hv; omega
  have hmm3 : ∀ v ∈ UnitaryTraceFormula.ovP L l, b * Module.finrank ℚ L ≤ mm v := fun v hv => by have := hmmD v hv; omega
  obtain ⟨A₀, hA₀⟩ := hAG L l m (addTaylorWilesPlaces S Y.w)
  obtain ⟨A₁, hA₁⟩ := hAG L l m (addTaylorWilesPlaces S₂ Y.w)
  obtain ⟨a₀, ha₀⟩ := hAQ L l m q (l ^ n) S Y.w Y.ϖ Y.u Q.P Q.φ Q.τ hclS hTWS
  obtain ⟨a₁, ha₁⟩ := hAQ L l m q (l ^ n) S₂ Y.w Y.ϖ Y.u Q.P Q.φ Q.τ (fun v hv => (hspS₂ v hv).2) htw
  obtain ⟨m'₀, J₀, f₀, x₀, hd₀, hoff₀, hu₀, hk₀⟩ := hbad₃ ℓ hℓ hb₃ hsplit b mm hmm1 hmm3 A₀ hA₀
  obtain ⟨m'₁, J₁, f₁, x₁, hd₁, hoff₁, hu₁, hk₁⟩ := hbad₂ ℓ hℓ hb₂ hsplit b mm hmm1 hmm3 a₁ ha₁
  have hH := hbad₀ ℓ hℓ hb₀ hsplit b A₀ (congruenceSubgroup_ite_le_iwahoriOrIntegralGroup (m := m) iw m₀ hovS') hA₀
  have hX : ∀ a : Pl L, ∃ (Ja1 Ja2 : Type) (_ : Fintype Ja1) (_ : Fintype Ja2) (xa1 : Ja1 → GPt l ι E₀ (2 * m) (addTaylorWilesPlaces S Y.w))
      (xa2 : Ja2 → GPt l ι E₀ (2 * m) (addTaylorWilesPlaces S Y.w)) (ja1 ja2 : ℤ) (ma : Pl L → ℕ), (∀ v ∉ UnitaryTraceFormula.ovP L l, ma v = m₀ v) ∧
      (∀ v ∈ UnitaryTraceFormula.ovP L l, b * Module.finrank ℚ L ≤ ma v) ∧ (a ∈ UnitaryTraceFormula.ovP L l → OkJ m A B' ja1 ∧ OkJ m A B' ja2 ∧
        (∀ i, IsRegAlgConjSelfDualCuspidalPoint ι iw B' a (xa1 i)) ∧ (∀ i, IsRegAlgConjSelfDualCuspidalPoint ι iw B' a (xa2 i)) ∧
        ∀ I₃ : Ideal (HeckeRingGLAwayS l m (addTaylorWilesPlaces S Y.w)), KillsFaceCohomology A₀ ma b (m ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP L)) I₃ →
        ∀ q' ≤ m ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP L), Kills ((Ideal.span {(l : HeckeRingGLAwayS l m (addTaylorWilesPlaces S Y.w)) *
          siegelSatake l m (addTaylorWilesPlaces S Y.w) ja1 (gen l (2 * m) (addTaylorWilesPlaces S Y.w) ℓ) * siegelSatake l m (addTaylorWilesPlaces S Y.w) ja2 (gen l (2 * m) (addTaylorWilesPlaces S Y.w) ℓ)} *
          (galoisPointVanishingIdeal l ι xa1).map (siegelSatake l m (addTaylorWilesPlaces S Y.w) ja1) * (galoisPointVanishingIdeal l ι xa2).map (siegelSatake l m (addTaylorWilesPlaces S Y.w) ja2) * I₃) ^ N₀)
          (AutomorphicCohomology.coefficientCohomology A₀ (wRep l b d ((((latticeRepOverIntegers W).comp (Subgroup.inclusion (iwahoriOrIntegralGroup_le_levelGroupAboveP iw J hJl))).comp
            (Subgroup.inclusion (congruenceSubgroup_ite_le_iwahoriOrIntegralGroup (m := m) iw m₀ hovS'))))) ((ArithmeticGroupCohomology.rationalToAdelicGL₅ L m).comp (Subgroup.subtype _)) q')) := by
    intro a
    by_cases ha : a ∈ UnitaryTraceFormula.ovP L l
    · obtain ⟨Ja1, Ja2, i1, i2, xa1, xa2, j1, j2, ma, h1, h2, h3, h4, h5, h6, h7⟩ := hH a ha
      exact ⟨Ja1, Ja2, i1, i2, xa1, xa2, j1, j2, ma, h5, h6, fun _ => ⟨h1, h2, h3, h4, h7⟩⟩
    · exact ⟨PEmpty, PEmpty, inferInstance, inferInstance, PEmpty.elim, PEmpty.elim, 0, 0,
        fun v => if v ∈ UnitaryTraceFormula.ovP L l then b * Module.finrank ℚ L else m₀ v, fun v hv => if_neg hv,
        fun v hv => le_of_eq (if_pos hv).symm, fun h => absurd h ha⟩
  choose Ja1 Ja2 fa1 fa2 xa1 xa2 ja1 ja2 ma hma1 hma2 hma3 using hX
  have hF₁off : ∀ v ∈ addTaylorWilesPlaces S₂ Y.w, v ∉ UnitaryTraceFormula.ovP L l → m'₁ v = m₀ v := by
    intro v _ hv
    rw [hoff₁ v hv]
    split_ifs with h
    · exact hmm1 v hv
    · exact (hm₀ v fun h' => h (hSS₂ h')).symm
  have hq₂S₂ : q₂ ∈ S₂ := by rw [hS₂]; exact Finset.mem_insert_self _ _
  have hmq : 1 ≤ mm q₂ := by rw [hmm1 q₂ hq₂ov, hm₀ q₂ hq₂]
  have hmq' : 1 ≤ m'₁ q₂ := by rw [hoff₁ q₂ hq₂ov, if_pos hq₂S₂]; exact hmq
  have hJK := level_le_integralGL iw hJ.off hJl hJS
  have hKm := principalCongruence_le_level iw hJ.off hJl hJS hmm1 hmm2
  refine ⟨{
      J₀ := J₀, J₁ := J₁, Ja := fun a s => cond s (Ja1 a) (Ja2 a), f₀ := f₀, f₁ := f₁,
      fa := fun a s => Bool.rec (motive := fun s => Fintype (cond s (Ja1 a) (Ja2 a))) (fa2 a) (fa1 a) s,
      X₀ := x₀, X₁ := x₁,
      Xa := fun a s => Bool.rec (motive := fun s => cond s (Ja1 a) (Ja2 a) → GPt l ι E₀ (2 * m) (addTaylorWilesPlaces S Y.w)) (xa2 a) (xa1 a) s,
      ja := fun a s => cond s (ja1 a) (ja2 a),
      F₀ := ⟨A₀, m'₀, hA₀, hoff₀, hd₀⟩, F₁ := ⟨A₁, m'₁, hA₁, hF₁off, hd₁⟩,
      Fa := fun a => ⟨A₀, ma a, hA₀, fun v _ hv => hma1 a v hv, hma2 a⟩, u₀ := hu₀, u₁ := hu₁,
      ok := fun a ha s => by
        cases s
        · exact ⟨(hma3 a ha).2.1, (hma3 a ha).2.2.2.1⟩
        · exact ⟨(hma3 a ha).1, (hma3 a ha).2.2.1⟩ }, fun j hj1 hj2 => ⟨?_, ?_⟩, fun a ha => ?_⟩
  · refine ann_of hMC hTV (by omega) hfd hJ hF hT S b W (congruenceSubgroup_le_levelGroupAboveP J hovS) a₀ _ le_rfl hclS hTWS hsp ha₀ ?_
    intro j' hj'
    have hk := kill_i0 hA hDS ι J wt ρC b W hw hL iw hJl hovS hclS m₀ hJS hm₀ hTWS a₀ ha₀ A₀ hA₀ (congruenceSubgroup_le_levelGroupAboveP J hovS) mm hmm1
      hmm2 hmmA ((Ideal.span {twistedSatakeGeneric l m _ (j : ℤ) ℓ} * (galoisPointVanishingIdeal l ι x₀).map (siegelSatake l m _ (j : ℤ)) * faceAnnihilator A₀ m'₀ b
        (m ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP L))) ^ N₃) _ (fun i hi => hk₀ (j : ℤ) i hi) j' hj'
    refine kills_mono ?_ hk
    rw [Ideal.map_pow, ← pow_mul]
    exact Ideal.pow_le_pow_right (exp_le2 (by omega) hj'.le)
  · refine ann_of hMC hTV (by omega) hfd hJ hF hT S₂ b W (congruenceSubgroup_le_levelGroupAboveP J hovS₂) a₁ _ hSS₂ (fun v hv => (hspS₂ v hv).2) htw
      hsp ha₁ ?_
    intro j' hj'
    have hI := kill_i1 hTQ hTF hNu cv mm m'₁ b (m ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP L)) N₂ (j : ℤ) ℓ a₁ A₁ hovS₂
      (fun v hv => (hspS₂ v hv).2) htw ha₁ hA₁ hmm3 hd₁ (hTC b mm hmq) (hTC b m'₁ hmq') (scaledVanishingIdeal x₁)
      (fun I₃ hI₃ i hi => hk₁ A₁ I₃ hA₁ hI₃ i hi)
    have hk := kills_pow_taylorWilesCongruenceCohomology hDQ ι J wt ρC b W hJ.lev hw hL a₁ mm (congruenceSubgroup_le_levelGroupAboveP J hovS₂) _ hovS₂ hJK (fun v _ => hKm v) hmmQ
      _ hI j' hj'.le
    refine kills_mono ?_ hk
    rw [← pow_mul]
    exact Ideal.pow_le_pow_right (exp_le1 (by omega) hj'.le)
  · refine ann_of hMC hTV (by omega) hfd hJ hF hT S b W (congruenceSubgroup_le_levelGroupAboveP J hovS) a₀ _ le_rfl hclS hTWS hsp ha₀ ?_
    intro j' hj'
    have hk := kills_cohW_of_inclusion hDS J iw hJl b W hovS hclS m₀ hJS hm₀ hTWS a₀ ha₀ A₀ hA₀ (congruenceSubgroup_le_levelGroupAboveP J hovS)
      (congruenceSubgroup_ite_le_iwahoriOrIntegralGroup (m := m) iw m₀ hovS') _ _ (fun i hi => (hma3 a ha).2.2.2.2 _ (faceK_annF A₀ (ma a) b _) i hi) j' hj'.le
    refine kills_mono ((Ideal.pow_right_mono (annihilatorIdeal_le (S' := addTaylorWilesPlaces S Y.w) q (ja1 a) (ja2 a) ℓ
      ((galoisPointVanishingIdeal l ι (xa1 a)).map (siegelSatake l m _ (ja1 a))) ((galoisPointVanishingIdeal l ι (xa2 a)).map (siegelSatake l m _ (ja2 a)))
      (faceAnnihilator A₀ (ma a) b (m ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP L)))) _).trans ?_) hk
    rw [Ideal.map_pow, ← pow_mul]
    exact Ideal.pow_le_pow_right (exp_le1 (by omega) hj'.le)
end AnnihilationAssembly
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localToAdelicGL Level Fn)
open FramedDeformation (TaylorWilesPrimes)
open NormFunctor (LvJ levelAwayFromPrime levelArithmeticSubgroup arithmeticSubgroupEmbedding TwOf placesOverSplitPrimes AnnihilatesLatticeCohomology IntegersModPrimePow IsHyperspecialOutsideLevel AdmissibleFieldData latticeRepBaseChange)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace HeckeOperatorCoefficientChange
section defs
variable {L : Fld} [NumberField L] [IsCMField L] {m l : ℕ} [Fact l.Prime] {E : Cf l} {J : LvJ L m}
  {S : Finset (Pl L)} {q n : ℕ} (Y : TaylorWilesLevelData₂ E J S q n)
abbrev KOne : Subgroup (GLa L m) := Y.D.lev (NormFunctor.IwahoriPowerSubgroupPi Y.w m (l ^ n))
def opJ (S₂ : Finset (Pl L)) : TaylorWilesVariableIndexGL m q (addTaylorWilesPlaces S₂ Y.w) → MonoidAlgebra (Ol l) (GLa L m) :=
  Sum.elim (fun x => ArithmeticGroupCohomology.dbl (Ol l) (localToAdelicGL x.1.1) (SymplecticTransfer.IntegralGLSubgroup x.1.1 (Fin m))
      (if x.2.2 then UnitaryTraceFormula.tk x.1.1 m x.2.1 else (UnitaryTraceFormula.tk x.1.1 m x.2.1)⁻¹))
    (Sum.elim (fun z => MonoidAlgebra.single (localToAdelicGL (Y.w z.1) (TameTaylorWilesSystems.diagonalPowerOnSet (Y.u z.1) {z.2})) 1)
      (Sum.elim (fun z => ArithmeticGroupCohomology.dbl (Ol l) (localToAdelicGL (Y.w z.1)) (NormFunctor.IwahoriPowerSubgroup (v := Y.w z.1) m (l ^ n))
          (TameTaylorWilesSystems.diagonalPowerOnSet (Y.ϖ z.1) (TameTaylorWilesSystems.firstS m ((z.2 : ℕ) + 1))))
        fun z => ArithmeticGroupCohomology.dbl (Ol l) (localToAdelicGL (cP (Y.w z.1))) (SymplecticTransfer.IntegralGLSubgroup (cP (Y.w z.1)) (Fin m)) (UnitaryTraceFormula.tk (cP (Y.w z.1)) m z.2)))
def IsCoefficientComposition {S₂ : Finset (Pl L)} (a' : (Level.triv (Ol l) (KOne Y)).Act (HeckeRingGLTaylorWiles l m q (addTaylorWilesPlaces S₂ Y.w))) (d b : ℕ)
    (e : Fn Y.a₁ (Fin d → IntegersModPrimePow E b) →+ Fn a' (Fin d → quotientByPow (Ol l) l b)) : Prop :=
  ∃ τ : IntegersModPrimePow E b →+* quotientByPow (Ol l) l b, (∀ o : OE E, τ (Ideal.Quotient.mk _ o) = Ideal.Quotient.mk _ (integersInclusion E o)) ∧
    ∀ f g i, (e f).val g i = τ (f.val g i)
end defs
def McK : Prop := ForAllTaylorWilesLevelData fun L _ _ m l _ E J S E₀ q n Q Y => ∀ (S₂ : Finset (Pl L)) (d b j : ℕ)
  (W : levelArithmeticSubgroup l J →* Matrix (Fin d) (Fin d) (OE E)) (h : arithmeticGroupOfLevel m S₂ J ≤ levelArithmeticSubgroup l J)
  (a : (levelTaylorWiles l m q (l ^ n) S₂ Y.w).Act (HeckeRingGLTaylorWiles l m q (addTaylorWilesPlaces S₂ Y.w))) (I : Ideal (HeckeRingGLTaylorWiles l m q (addTaylorWilesPlaces S₂ Y.w))), S ⊆ S₂ →
  (∀ v ∈ S₂, cP v ∈ S₂) → IsTaylorWilesData S₂ (l ^ n) Y.w Y.ϖ Y.u Q.P Q.φ Q.τ → IsHeckeActionGLTaylorWiles Y.ϖ Y.u a → Kills I (TaylorWilesCongruenceCohomology a W h b j) →
  ∃ a' : (Level.triv (Ol l) (KOne Y)).Act (HeckeRingGLTaylorWiles l m q (addTaylorWilesPlaces S₂ Y.w)), (∀ i, a'.op (X i) = opJ Y S₂ i) ∧
    Kills I (AutomorphicCohomology.coefficientCohomology a' (wRep l b d (latticeRepOverIntegers W)) (arithmeticSubgroupEmbedding l J) j)
def EquivariantRetractAnnihilation : Prop := ∀ (Γ O R T ι : Type) [Group Γ] [CommRing O] [CommRing R] [CommRing T] (M : Submonoid R) (A : Rep R Γ)
  (B : Rep T Γ) (e : A.V →+ B.V) (r : B.V →+ A.V) (φ : MvPolynomial ι O →+* Localization M) (μ : MvPolynomial ι O →+* T)
  (P : ι → Prop) (I : Ideal T) (j : ℕ), (∀ v, r (e v) = v) → (∀ γ v, e (A.ρ γ v) = B.ρ γ (e v)) →
  (∀ γ v, r (B.ρ γ v) = A.ρ γ (r v)) → (∀ s ∈ M, Function.Bijective fun v : A.V => s • v) →
  (∀ o, ∃ u : R, φ (C o) = algebraMap R _ u ∧ ∀ v, μ (C o) • e v = e (u • v)) →
  (∀ i, P i → ∃ s ∈ M, ∃ u : R, algebraMap R (Localization M) s * φ (X i) = algebraMap R _ u ∧ ∀ v, μ (X i) • e (s • v) = e (u • v)) →
  Kills I (groupCohomology B j) →
  Kills ((Ideal.span (φ '' {t | μ t ∈ I ∧ ∀ i ∈ t.vars, P i})).comap (algebraMap R (Localization M))) (groupCohomology A j)
def CoefficientChangeMaps : Prop := ForAllTaylorWilesLevelData fun L _ _ m l _ E J S E₀ q n Q Y => ∀ (S₂ : Finset (Pl L)) (d b : ℕ)
  (W : levelArithmeticSubgroup l J →* Matrix (Fin d) (Fin d) (OE E)) (a' : (Level.triv (Ol l) (KOne Y)).Act (HeckeRingGLTaylorWiles l m q (addTaylorWilesPlaces S₂ Y.w))),
  ∃ (e : Fn Y.a₁ (Fin d → IntegersModPrimePow E b) →+ Fn a' (Fin d → quotientByPow (Ol l) l b))
    (r : Fn a' (Fin d → quotientByPow (Ol l) l b) →+ Fn Y.a₁ (Fin d → IntegersModPrimePow E b)), IsCoefficientComposition Y a' d b e ∧ (∀ v, r (e v) = v) ∧
    (∀ γ v, e (AutomorphicCohomology.coefficientRepresentation Y.a₁ (latticeRepBaseChange W (IntegersModPrimePow E b)) (arithmeticSubgroupEmbedding l J) γ v) = AutomorphicCohomology.coefficientRepresentation a' (wRep l b d (latticeRepOverIntegers W)) (arithmeticSubgroupEmbedding l J) γ (e v)) ∧
    (∀ γ v, r (AutomorphicCohomology.coefficientRepresentation a' (wRep l b d (latticeRepOverIntegers W)) (arithmeticSubgroupEmbedding l J) γ v) = AutomorphicCohomology.coefficientRepresentation Y.a₁ (latticeRepBaseChange W (IntegersModPrimePow E b)) (arithmeticSubgroupEmbedding l J) γ (r v)) ∧
    ∀ (o : OE E) v, (C (integersInclusion E o) : HeckeRingGLTaylorWiles l m q (addTaylorWilesPlaces S₂ Y.w)) • e v = e ((C o : Y.T₁) • v)
def CentralOperatorsBijective : Prop := ForAllTaylorWilesLevelData fun L _ _ m l _ E J S E₀ q n Q Y => ∀ (d b : ℕ), ∀ s ∈ centralHeckeMonoid Y,
  Function.Bijective fun v : Fn Y.a₁ (Fin d → IntegersModPrimePow E b) => s • v
def HeckeVariablesCompatible : Prop := ForAllTaylorWilesLevelData fun L _ _ m l _ E J S E₀ q n Q Y => ∀ (S₂ : Finset (Pl L)) (d b : ℕ)
  (a' : (Level.triv (Ol l) (KOne Y)).Act (HeckeRingGLTaylorWiles l m q (addTaylorWilesPlaces S₂ Y.w)))
  (e : Fn Y.a₁ (Fin d → IntegersModPrimePow E b) →+ Fn a' (Fin d → quotientByPow (Ol l) l b)), S ⊆ S₂ → (∀ v ∈ S₂, cP v ∈ S₂) →
  IsTaylorWilesData S₂ (l ^ n) Y.w Y.ϖ Y.u Q.P Q.φ Q.τ → (∀ i, UnitarySimilitudeShimura.SplitE E₀ (cP (Y.w i))) → (∀ i, a'.op (X i) = opJ Y S₂ i) → IsCoefficientComposition Y a' d b e →
  (∀ (z : IxG m (addTaylorWilesPlaces S₂ Y.w)), UnitarySimilitudeShimura.SplitE E₀ z.1.1 → z.2.2 = true → ∀ v,
    (X (Sum.inl z) : HeckeRingGLTaylorWiles l m q (addTaylorWilesPlaces S₂ Y.w)) • e v = e (tY Y z.1.1 z.2.1 • v)) ∧
  (∀ (z : IxG m (addTaylorWilesPlaces S₂ Y.w)), UnitarySimilitudeShimura.SplitE E₀ z.1.1 → z.2.2 = false → tY Y z.1.1 m ∈ centralHeckeMonoid Y ∧ ∀ v,
    (X (Sum.inl z) : HeckeRingGLTaylorWiles l m q (addTaylorWilesPlaces S₂ Y.w)) • e (tY Y z.1.1 m • v) = e (tY Y z.1.1 (m - z.2.1) • v)) ∧
  (∀ z v, (X (Sum.inr (Sum.inl z)) : HeckeRingGLTaylorWiles l m q (addTaylorWilesPlaces S₂ Y.w)) • e v = e ((X (Sum.inr (Sum.inl z)) : Y.T₁) • v)) ∧
  (∀ z v, (X (Sum.inr (Sum.inr (Sum.inl z))) : HeckeRingGLTaylorWiles l m q (addTaylorWilesPlaces S₂ Y.w)) • e v = e ((X (Sum.inr (Sum.inr z)) : Y.T₁) • v)) ∧
  ∀ (z : Fin q × Fin (m + 1)) v,
    (X (Sum.inr (Sum.inr (Sum.inr z))) : HeckeRingGLTaylorWiles l m q (addTaylorWilesPlaces S₂ Y.w)) • e v = e (tY Y (cP (Y.w z.1)) z.2 • v)
def McOf : Prop := McK → EquivariantRetractAnnihilation → CoefficientChangeMaps → CentralOperatorsBijective → HeckeVariablesCompatible → ModCore
end HeckeOperatorCoefficientChange
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localToAdelicGL Level)
open NormFunctor (LvJ levelArithmeticSubgroup arithmeticSubgroupEmbedding AnnihilatesLatticeCohomology IntegersModPrimePow)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
def oY {L : Fld} [NumberField L] [IsCMField L] {m l : ℕ} [Fact l.Prime] {E : Cf l} {J : LvJ L m} {S : Finset (Pl L)} {q n : ℕ}
    (Y : TaylorWilesLevelData₂ E J S q n) (S₂ : Finset (Pl L)) : TaylorWilesVariableIndexGL m q (addTaylorWilesPlaces S₂ Y.w) → MonoidAlgebra (Ol l) (GLa L m) :=
  Sum.elim (fun x => ArithmeticGroupCohomology.dbl (Ol l) (localToAdelicGL x.1.1) (SymplecticTransfer.IntegralGLSubgroup x.1.1 (Fin m))
      (if x.2.2 then UnitaryTraceFormula.tk x.1.1 m x.2.1 else (UnitaryTraceFormula.tk x.1.1 m x.2.1)⁻¹))
    (Sum.elim (fun z => MonoidAlgebra.single (localToAdelicGL (Y.w z.1) (TameTaylorWilesSystems.diagonalPowerOnSet (Y.u z.1) {z.2})) 1)
      (Sum.elim (fun z => ArithmeticGroupCohomology.dbl (Ol l) (localToAdelicGL (Y.w z.1)) (NormFunctor.IwahoriPowerSubgroup (v := Y.w z.1) m (l ^ n))
          (TameTaylorWilesSystems.diagonalPowerOnSet (Y.ϖ z.1) (TameTaylorWilesSystems.firstS m ((z.2 : ℕ) + 1))))
        fun z => ArithmeticGroupCohomology.dbl (Ol l) (localToAdelicGL (cP (Y.w z.1))) (SymplecticTransfer.IntegralGLSubgroup (cP (Y.w z.1)) (Fin m)) (UnitaryTraceFormula.tk (cP (Y.w z.1)) m z.2)))
def CohomologyModelComparison : Prop := ForAllTaylorWilesLevelData fun L _ _ m l _ E J S E₀ q n Q Y => ∀ (S₂ : Finset (Pl L)) (d b j : ℕ)
  (W : levelArithmeticSubgroup l J →* Matrix (Fin d) (Fin d) (OE E))
  (a' : (Level.triv (Ol l) (Y.D.lev (NormFunctor.IwahoriPowerSubgroupPi Y.w m (l ^ n)))).Act (HeckeRingGLTaylorWiles l m q (addTaylorWilesPlaces S₂ Y.w)))
  (I : Ideal (HeckeRingGLTaylorWiles l m q (addTaylorWilesPlaces S₂ Y.w))), S ⊆ S₂ → (∀ v ∈ S₂, cP v ∈ S₂) → IsTaylorWilesData S₂ (l ^ n) Y.w Y.ϖ Y.u Q.P Q.φ Q.τ →
  (∀ i, UnitarySimilitudeShimura.SplitE E₀ (cP (Y.w i))) → (∀ i, a'.op (X i) = oY Y S₂ i) →
  (∀ t ∈ I, ∀ x : AutomorphicCohomology.coefficientCohomology a' (wRep l b d (latticeRepOverIntegers W)) (arithmeticSubgroupEmbedding l J) j, t • x = 0) →
  ∀ f ∈ pullbackHeckeIdeal Y E₀ (addTaylorWilesPlaces S₂ Y.w) I, AnnihilatesLatticeCohomology Y.a₁ (arithmeticSubgroupEmbedding l J) W (IntegersModPrimePow E b) j f
end WeightedShifting
end
end
section
open MvPolynomial
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace PolynomialIntertwiningInduction

theorem poly_induct {O ι : Type} [CommRing O] (P : ι → Prop) (Q : MvPolynomial ι O → Prop)
    (hC : ∀ o, Q (C o)) (hX : ∀ i, P i → Q (X i)) (hadd : ∀ a b, Q a → Q b → Q (a + b))
    (hmul : ∀ a b, Q a → Q b → Q (a * b)) (t : MvPolynomial ι O) (ht : ∀ i ∈ t.vars, P i) : Q t := by
  have h0 : Q 0 := by simpa using hC 0
  have h1 : Q 1 := by simpa using hC 1
  rw [t.as_sum]
  refine Finset.sum_induction _ Q hadd h0 ?_
  intro d hd
  rw [monomial_eq]
  refine hmul _ _ (hC _) ?_
  refine Finset.prod_induction _ Q hmul h1 ?_
  intro i hi
  have hPi : P i := ht i ((mem_vars i).2 ⟨d, hd, hi⟩)
  show Q (X i ^ d i)
  induction d i with
  | zero => simpa using h1
  | succ k ih => rw [pow_succ]; exact hmul _ _ ih (hX i hPi)

section coh
variable {Γ R T : Type} [Group Γ] [CommRing R] [CommRing T]

theorem isCoboundary_smul_of_intertwining (A : Rep R Γ) (B : Rep T Γ) (e : A.V →+ B.V) (r : B.V →+ A.V)
    (hre : ∀ v, r (e v) = v) (he : ∀ γ v, e (A.ρ γ v) = B.ρ γ (e v))
    (hr : ∀ γ v, r (B.ρ γ v) = A.ρ γ (r v)) {j : ℕ} (c : T) (s u : R)
    (hc : ∀ z : (Fin j → Γ) → B.V, ArithmeticGroupCohomology.IsCoc B j z → ArithmeticGroupCohomology.IsCob B j (fun γ => c • z γ)) (h : ∀ v, c • e (s • v) = e (u • v)) :
    ∀ z : (Fin j → Γ) → A.V, ArithmeticGroupCohomology.IsCoc A j z → ArithmeticGroupCohomology.IsCob A j (fun γ => u • z γ) := by
  intro z hz
  let f : A.V →+ B.V := AddMonoidHom.mk' (fun v => e (s • v)) (fun a b => by rw [smul_add, map_add])
  have hf : ∀ γ v, f (A.ρ γ v) = B.ρ γ (f v) := by
    intro γ v
    show e (s • A.ρ γ v) = B.ρ γ (e (s • v))
    rw [← (A.ρ γ).map_smul, he]
  have h1 := hc _ (IntegralDuality.CocycleLevelKilling.isCoc_map_equivariant A B f hf hz)
  have h2 := IntegralDuality.CocycleLevelKilling.cob_map B A r hr h1
  convert h2 using 1
  funext γ
  show u • z γ = r (c • e (s • z γ))
  rw [h, hre]

theorem isCoboundary_smul_of_bijective_smul (A : Rep R Γ) {j : ℕ} (s y : R) (hs : Function.Bijective fun v : A.V => s • v)
    (h : ∀ z : (Fin j → Γ) → A.V, ArithmeticGroupCohomology.IsCoc A j z → ArithmeticGroupCohomology.IsCob A j (fun γ => (s * y) • z γ)) :
    ∀ z : (Fin j → Γ) → A.V, ArithmeticGroupCohomology.IsCoc A j z → ArithmeticGroupCohomology.IsCob A j (fun γ => y • z γ) := by
  intro z hz
  have hg : ∀ w, s • Function.surjInv hs.2 w = w := fun w => Function.surjInv_eq hs.2 w
  let g : A.V →+ A.V := AddMonoidHom.mk' (Function.surjInv hs.2)
    (fun a b => hs.1 (by show s • _ = s • _; rw [smul_add, hg, hg, hg]))
  have hgq : ∀ γ v, g (A.ρ γ v) = A.ρ γ (g v) := by
    intro γ v
    exact hs.1 (by
      show s • Function.surjInv hs.2 (A.ρ γ v) = s • A.ρ γ (Function.surjInv hs.2 v)
      rw [hg, ← (A.ρ γ).map_smul, hg])
  have h1 := h _ (IntegralDuality.CocycleLevelKilling.isCoc_map_equivariant A A g hgq hz)
  convert h1 using 1
  funext γ
  show y • z γ = (s * y) • Function.surjInv hs.2 (z γ)
  rw [mul_comm, mul_smul, hg]

end coh

theorem span_loc {R : Type} [CommRing R] (M : Submonoid R) (N : Ideal R) (G : Set (Localization M))
    (hG : ∀ w ∈ G, ∃ s ∈ M, ∃ u ∈ N, algebraMap R _ s * w = algebraMap R _ u) :
    ∀ w ∈ Ideal.span G, ∃ s ∈ M, ∃ u ∈ N, algebraMap R _ s * w = algebraMap R _ u := by
  intro w hw
  induction hw using Submodule.span_induction with
  | mem x hx => exact hG x hx
  | zero => exact ⟨1, M.one_mem, 0, N.zero_mem, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨s1, hs1, u1, hu1, h1⟩ := hx
    obtain ⟨s2, hs2, u2, hu2, h2⟩ := hy
    refine ⟨s1 * s2, M.mul_mem hs1 hs2, s2 * u1 + s1 * u2,
      N.add_mem (N.mul_mem_left _ hu1) (N.mul_mem_left _ hu2), ?_⟩
    rw [map_mul, map_add, map_mul, map_mul]
    linear_combination (algebraMap R _ s2) * h1 + (algebraMap R _ s1) * h2
  | smul c x _ hx =>
    obtain ⟨s1, hs1, u1, hu1, h1⟩ := hx
    obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective M c
    have hsp := IsLocalization.mk'_spec (Localization M) a b
    refine ⟨b * s1, M.mul_mem b.2 hs1, a * u1, N.mul_mem_left a hu1, ?_⟩
    rw [smul_eq_mul, map_mul, map_mul]
    linear_combination (algebraMap R _ (b : R) * IsLocalization.mk' (Localization M) a b) * h1 +
      (algebraMap R _ u1) * hsp

end PolynomialIntertwiningInduction
end WeightedShifting
end
end
section
open MvPolynomial
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace IntertwiningPolynomials₂

theorem inter_poly {Γ O R T ι : Type} [Group Γ] [CommRing O] [CommRing R] [CommRing T] (M : Submonoid R)
    (A : Rep R Γ) (B : Rep T Γ) (e : A.V →+ B.V) (φ : MvPolynomial ι O →+* Localization M)
    (μ : MvPolynomial ι O →+* T) (P : ι → Prop)
    (hC : ∀ o, ∃ u : R, φ (C o) = algebraMap R _ u ∧ ∀ v, μ (C o) • e v = e (u • v))
    (hX : ∀ i, P i → ∃ s ∈ M, ∃ u : R, algebraMap R (Localization M) s * φ (X i) = algebraMap R _ u ∧
      ∀ v, μ (X i) • e (s • v) = e (u • v))
    (t : MvPolynomial ι O) (ht : ∀ i ∈ t.vars, P i) :
    ∃ s ∈ M, ∃ u : R, algebraMap R (Localization M) s * φ t = algebraMap R _ u ∧
      ∀ v, μ t • e (s • v) = e (u • v) := by
  refine PolynomialIntertwiningInduction.poly_induct P (fun t => ∃ s ∈ M, ∃ u : R, algebraMap R (Localization M) s * φ t =
    algebraMap R _ u ∧ ∀ v, μ t • e (s • v) = e (u • v)) ?_ hX ?_ ?_ t ht
  · intro o
    obtain ⟨u, h1, h2⟩ := hC o
    exact ⟨1, M.one_mem, u, by rw [map_one, one_mul, h1], fun v => by rw [one_smul, h2]⟩
  · intro a b ⟨s1, hs1, u1, h1, k1⟩ ⟨s2, hs2, u2, h2, k2⟩
    refine ⟨s1 * s2, M.mul_mem hs1 hs2, u1 * s2 + u2 * s1, ?_, fun v => ?_⟩
    · rw [map_mul, map_add, map_add, map_mul, map_mul]
      linear_combination (algebraMap R _ s2) * h1 + (algebraMap R _ s1) * h2
    · calc μ (a + b) • e ((s1 * s2) • v) = μ a • e (s1 • s2 • v) + μ b • e (s2 • s1 • v) := by
            rw [map_add, add_smul, ← mul_smul, ← mul_smul, mul_comm s2 s1]
        _ = e (u1 • s2 • v) + e (u2 • s1 • v) := by rw [k1, k2]
        _ = e ((u1 * s2 + u2 * s1) • v) := by rw [← map_add, add_smul, mul_smul, mul_smul]
  · intro a b ⟨s1, hs1, u1, h1, k1⟩ ⟨s2, hs2, u2, h2, k2⟩
    refine ⟨s1 * s2, M.mul_mem hs1 hs2, u1 * u2, ?_, fun v => ?_⟩
    · rw [map_mul, map_mul, map_mul]
      linear_combination (algebraMap R _ s2 * φ b) * h1 + (algebraMap R _ u1) * h2
    · calc μ (a * b) • e ((s1 * s2) • v) = μ a • μ b • e (s2 • s1 • v) := by
            rw [map_mul, mul_smul, mul_comm s1 s2, mul_smul]
        _ = μ a • e (s1 • u2 • v) := by rw [k2, smul_comm u2 s1 v]
        _ = e ((u1 * u2) • v) := by rw [k1, mul_smul]

end IntertwiningPolynomials₂

theorem IntertwiningPolynomials₂.absE : HeckeOperatorCoefficientChange.EquivariantRetractAnnihilation := by
  intro Γ O R T ι _ _ _ _ M A B e r φ μ P I j hre he hr hbij hC hX hB
  have kA : ∀ u : R, (∀ z : (Fin j → Γ) → A.V, ArithmeticGroupCohomology.IsCoc A j z → ArithmeticGroupCohomology.IsCob A j (fun γ => u • z γ)) → u ∈ Module.annihilator R (groupCohomology A j) :=
    fun u h => Module.mem_annihilator.2 ((IntegralDuality.CocycleLevelKilling.kills_iff A j u).2 h)
  have hG : ∀ w ∈ φ '' {t | μ t ∈ I ∧ ∀ i ∈ t.vars, P i}, ∃ s ∈ M,
      ∃ u ∈ Module.annihilator R (groupCohomology A j), algebraMap R _ s * w = algebraMap R _ u := by
    rintro w ⟨t, ⟨hI, hP⟩, rfl⟩
    obtain ⟨s, hs, u, h1, h2⟩ := IntertwiningPolynomials₂.inter_poly M A B e φ μ P hC hX t hP
    refine ⟨s, hs, u, kA u ?_, h1⟩
    exact PolynomialIntertwiningInduction.isCoboundary_smul_of_intertwining A B e r hre he hr (μ t) s u ((IntegralDuality.CocycleLevelKilling.kills_iff B j (μ t)).1 (hB _ hI)) h2
  intro y hy x
  obtain ⟨s, hs, u, hu, h⟩ := PolynomialIntertwiningInduction.span_loc M _ _ hG _ (Ideal.mem_comap.1 hy)
  rw [← map_mul] at h
  obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists M (Localization M)).1 h
  have hcs : (c : R) * s ∈ M := M.mul_mem c.2 hs
  have hk : ∀ z : (Fin j → Γ) → A.V, ArithmeticGroupCohomology.IsCoc A j z → ArithmeticGroupCohomology.IsCob A j (fun γ => ((c * s : R) * y) • z γ) := by
    have := (IntegralDuality.CocycleLevelKilling.kills_iff A j _).1 (Module.mem_annihilator.1
      (Ideal.mul_mem_left _ (c : R) hu))
    rw [← hc] at this
    rw [mul_assoc]
    exact this
  exact (IntegralDuality.CocycleLevelKilling.kills_iff A j y).2 (PolynomialIntertwiningInduction.isCoboundary_smul_of_bijective_smul A _ y (hbij _ hcs) hk) x

end WeightedShifting

end
end
section
open MvPolynomial
open ArithmeticGroupCohomology (Level)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace CoefficientRetractMaps
section abs
variable {R₁ R₂ 𝒢 Γ ι₁ ι₂ : Type} [CommRing R₁] [CommRing R₂] [Group 𝒢] [Group Γ] {K : Subgroup 𝒢}
  (a₁ : (Level.triv R₁ K).Act (MvPolynomial ι₁ R₁)) (a₂ : (Level.triv R₂ K).Act (MvPolynomial ι₂ R₂))
  {N₁ N₂ : Type} [AddCommGroup N₁] [Module R₁ N₁] [AddCommGroup N₂] [Module R₂ N₂]

def mapFn (φ : N₁ →+ N₂) : ArithmeticGroupCohomology.Fn a₁ N₁ →+ ArithmeticGroupCohomology.Fn a₂ N₂ where
  toFun f := ⟨fun g => φ (f.val g), fun k g => by
    show φ (f.1 (g * k)) = _
    exact (congrArg φ ((f.2 ⟨k.1, k.2⟩ g).trans (one_smul R₁ _))).trans (one_smul R₂ _).symm⟩
  map_zero' := ArithmeticGroupCohomology.Fn.ext fun g => map_zero φ
  map_add' f f' := ArithmeticGroupCohomology.Fn.ext fun g => map_add φ _ _

theorem mapFn_val (φ : N₁ →+ N₂) (f : ArithmeticGroupCohomology.Fn a₁ N₁) (g : 𝒢) : (mapFn a₁ a₂ φ f).val g = φ (f.val g) := rfl

theorem C_smul_val (s : R₁) (f : ArithmeticGroupCohomology.Fn a₁ N₁) : ((C s : MvPolynomial ι₁ R₁) • f).val = s • f.val := by
  rw [ArithmeticGroupCohomology.Fn.smul_val, ← MvPolynomial.algebraMap_eq]
  refine (ArithmeticGroupCohomology.Level.Act.congr N₁ (a₁.alg s) f.2).trans ?_
  rw [AlgHom.commutes, Module.algebraMap_end_apply]; rfl
end abs
section coef
variable {R₁ R₂ 𝒢 Γ ι₁ ι₂ : Type} [CommRing R₁] [CommRing R₂] [Group 𝒢] [Group Γ] {K : Subgroup 𝒢}
  (a₁ : (Level.triv R₁ K).Act (MvPolynomial ι₁ R₁)) (a₂ : (Level.triv R₂ K).Act (MvPolynomial ι₂ R₂))
  {f : R₁ →+* R₂} {I₁ : Ideal R₁} {I₂ : Ideal R₂} (τ : R₁ ⧸ I₁ →+* R₂ ⧸ I₂)
  (hτ : ∀ o, τ (Ideal.Quotient.mk I₁ o) = Ideal.Quotient.mk I₂ (f o)) (σ : R₂ ⧸ I₂ →+ R₁ ⧸ I₁)
  (hσ₁ : ∀ o x, σ (Ideal.Quotient.mk I₂ (f o) * x) = Ideal.Quotient.mk I₁ o * σ x)
  (hσ₂ : ∀ o, σ (Ideal.Quotient.mk I₂ (f o)) = Ideal.Quotient.mk I₁ o)
  {d : ℕ} {W : Γ →* Matrix (Fin d) (Fin d) R₁} (ι : Γ →* 𝒢)
  (ρ₁ : Representation R₁ Γ (Fin d → R₁ ⧸ I₁)) (ρ₂ : Representation R₂ Γ (Fin d → R₂ ⧸ I₂))
  (hρ₁ : ∀ γ x i, ρ₁ γ x i = ∑ j, Ideal.Quotient.mk I₁ (W γ i j) * x j)
  (hρ₂ : ∀ γ x i, ρ₂ γ x i = ∑ j, Ideal.Quotient.mk I₂ (f (W γ i j)) * x j)

abbrev coefMap : ArithmeticGroupCohomology.Fn a₁ (Fin d → R₁ ⧸ I₁) →+ ArithmeticGroupCohomology.Fn a₂ (Fin d → R₂ ⧸ I₂) :=
  mapFn a₁ a₂ (AddMonoidHom.compLeft τ.toAddMonoidHom (Fin d))
abbrev coefRet : ArithmeticGroupCohomology.Fn a₂ (Fin d → R₂ ⧸ I₂) →+ ArithmeticGroupCohomology.Fn a₁ (Fin d → R₁ ⧸ I₁) :=
  mapFn a₂ a₁ (AddMonoidHom.compLeft σ (Fin d))

include hτ hσ₂ in
theorem coef_ret (v : ArithmeticGroupCohomology.Fn a₁ (Fin d → R₁ ⧸ I₁)) : coefRet a₁ a₂ σ (coefMap a₁ a₂ τ v) = v :=
  ArithmeticGroupCohomology.Fn.ext fun g => funext fun i => by
    show σ (τ (v.val g i)) = v.val g i
    obtain ⟨o, ho⟩ := Ideal.Quotient.mk_surjective (v.val g i)
    rw [← ho, hτ, hσ₂]

include hτ hρ₁ hρ₂ in
theorem coef_equiv (γ : Γ) (v : ArithmeticGroupCohomology.Fn a₁ (Fin d → R₁ ⧸ I₁)) :
    coefMap a₁ a₂ τ (AutomorphicCohomology.coefficientRepresentation a₁ ρ₁ ι γ v) = AutomorphicCohomology.coefficientRepresentation a₂ ρ₂ ι γ (coefMap a₁ a₂ τ v) :=
  ArithmeticGroupCohomology.Fn.ext fun g => funext fun i => by
    show τ (ρ₁ γ (v.val ((ι γ)⁻¹ * g)) i) = ρ₂ γ (fun j => τ (v.val ((ι γ)⁻¹ * g) j)) i
    rw [hρ₁, hρ₂, map_sum]; simp only [map_mul, hτ]

include hσ₁ hρ₁ hρ₂ in
theorem ret_equiv (γ : Γ) (v : ArithmeticGroupCohomology.Fn a₂ (Fin d → R₂ ⧸ I₂)) :
    coefRet a₁ a₂ σ (AutomorphicCohomology.coefficientRepresentation a₂ ρ₂ ι γ v) = AutomorphicCohomology.coefficientRepresentation a₁ ρ₁ ι γ (coefRet a₁ a₂ σ v) :=
  ArithmeticGroupCohomology.Fn.ext fun g => funext fun i => by
    show σ (ρ₂ γ (v.val ((ι γ)⁻¹ * g)) i) = ρ₁ γ (fun j => σ (v.val ((ι γ)⁻¹ * g) j)) i
    rw [hρ₂, hρ₁, map_sum]; simp only [hσ₁]

include hτ in
theorem coef_C (o : R₁) (v : ArithmeticGroupCohomology.Fn a₁ (Fin d → R₁ ⧸ I₁)) :
    (C (f o) : MvPolynomial ι₂ R₂) • coefMap a₁ a₂ τ v = coefMap a₁ a₂ τ ((C o : MvPolynomial ι₁ R₁) • v) :=
  ArithmeticGroupCohomology.Fn.ext fun g => funext fun i => by
    have h1 := congrFun (congrFun (C_smul_val a₂ (f o) (coefMap a₁ a₂ τ v)) g) i
    have h2 := congrFun (congrFun (C_smul_val a₁ o v) g) i
    refine h1.trans ?_
    show f o • τ (v.val g i) = τ (((C o : MvPolynomial ι₁ R₁) • v).val g i)
    rw [h2]
    show f o • τ (v.val g i) = τ (o • v.val g i)
    rw [Algebra.smul_def, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.algebraMap_eq, map_mul, hτ]
end coef
end CoefficientRetractMaps
end WeightedShifting
end
end
section
open MvPolynomial
open AutomorphyLiftingStatement (Ol)
open LocalLiftingRing (Cf OE)
open NormFunctor (IntegersModPrimePow)
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace CoefficientExtension

theorem le_comap {l : ℕ} [Fact l.Prime] (E : Cf l) (b : ℕ) :
    Ideal.span {((l : OE E)) ^ b} ≤ (Ideal.span {((l : Ol l)) ^ b}).comap (integersInclusion E) := by
  rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap, map_pow, map_natCast]
  exact Ideal.subset_span rfl

theorem quotientMatrixRep_apply {R Γ : Type} [CommRing R] [Group Γ] {d : ℕ} (W : Γ →* Matrix (Fin d) (Fin d) R) (I : Ideal R)
    (γ : Γ) (x : Fin d → R ⧸ I) (i : Fin d) :
    NormFunctor.latticeRepBaseChange W (R ⧸ I) γ x i = ∑ j, Ideal.Quotient.mk I (W γ i j) * x j := by
  simp [NormFunctor.latticeRepBaseChange, Matrix.mulVec, dotProduct, Ideal.Quotient.algebraMap_eq]

theorem wRep_apply {R Γ : Type} [CommRing R] [Group Γ] (p k d : ℕ) (W : Γ →* Matrix (Fin d) (Fin d) R)
    (γ : Γ) (x : Fin d → quotientByPow R p k) (i : Fin d) :
    wRep p k d W γ x i = ∑ j, Ideal.Quotient.mk _ (W γ i j) * x j := by
  simp [wRep, Matrix.mulVec, dotProduct, Ideal.Quotient.algebraMap_eq]

theorem wOl_apply {l : ℕ} [Fact l.Prime] {E : Cf l} {Γ : Type} [Group Γ] {d : ℕ} (W : Γ →* Matrix (Fin d) (Fin d) (OE E))
    (γ : Γ) (i j : Fin d) : latticeRepOverIntegers W γ i j = integersInclusion E (W γ i j) := rfl

end CoefficientExtension

theorem CoefficientExtension.coefficientChangeMaps_holds : HeckeOperatorCoefficientChange.CoefficientChangeMaps := by
  intro L _ _ m l _ E J S E₀ q n Q Y hm hE hJ hF hT S₂ d b W a'
  obtain ⟨σ, hσ₁, hσ₂⟩ := IntegralDuality.splitT l E b hE
  let τ : IntegersModPrimePow E b →+* quotientByPow (Ol l) l b := Ideal.quotientMap _ (integersInclusion E) (CoefficientExtension.le_comap E b)
  have hτ : ∀ o, τ (Ideal.Quotient.mk _ o) = Ideal.Quotient.mk _ (integersInclusion E o) := fun o => Ideal.quotientMap_mk
  have hρ₁ : ∀ γ x i, NormFunctor.latticeRepBaseChange W (IntegersModPrimePow E b) γ x i = ∑ j, Ideal.Quotient.mk _ (W γ i j) * x j :=
    fun γ x i => CoefficientExtension.quotientMatrixRep_apply W _ γ x i
  have hρ₂ : ∀ γ x i, wRep l b d (latticeRepOverIntegers W) γ x i = ∑ j, Ideal.Quotient.mk _ (integersInclusion E (W γ i j)) * x j :=
    fun γ x i => CoefficientExtension.wRep_apply l b d (latticeRepOverIntegers W) γ x i
  exact ⟨CoefficientRetractMaps.coefMap Y.a₁ a' τ, CoefficientRetractMaps.coefRet Y.a₁ a' σ, ⟨τ, hτ, fun _ _ _ => rfl⟩,
    CoefficientRetractMaps.coef_ret Y.a₁ a' (hτ := hτ) (hσ₂ := hσ₂),
    fun γ v => CoefficientRetractMaps.coef_equiv Y.a₁ a' τ hτ _ _ _ hρ₁ hρ₂ γ v,
    fun γ v => CoefficientRetractMaps.ret_equiv Y.a₁ a' σ hσ₁ _ _ _ hρ₁ hρ₂ γ v,
    fun o v => CoefficientRetractMaps.coef_C Y.a₁ a' τ hτ o v⟩

end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅)
open FramedDeformation (Trc HasRepresentativeNear TaylorWilesPrimes CyclotomicTowerGroup)
open NormFunctor (TaylorWilesLevelData LvJ levelAwayFromPrime levelArithmeticSubgroup arithmeticSubgroupEmbedding sphericalHeckeMultiset IxS TwOf placesOverSplitPrimes heckeComparisonPlaces₂ AnnihilatesLatticeCohomology IntegersModPrimePow LatOf IsHyperspecialOutsideLevel AdmissibleFieldData IsPrincipalCongruenceLevel IsHeckeEigenvalueOfRep TorsionRepOfLevel TorsionLocalCondition mkT incO elementarySymmetricValue Cmn)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace AnnihilatorTaylorWilesEnlarge
section defs
variable {L : Fld} [NumberField L] [IsCMField L] {m l : ℕ} [Fact l.Prime] {E : Cf l} {J : LvJ L m} {S : Finset (Pl L)} {q n : ℕ}
def cohomologyAnnihilator₂ {d : ℕ} (Y : TaylorWilesLevelData₂ (l := l) E J S q n) (W : levelArithmeticSubgroup l J →* Matrix (Fin d) (Fin d) (OE E)) (b : ℕ) : Ideal Y.T₁ where
  carrier := {f | AnnihilatesCohomology Y W b f}
  zero_mem' := fun j x => zero_smul _ x
  add_mem' := fun {f g} ha hb j x => by
    have h1 := ha j x
    have h2 := hb j x
    rw [add_smul, h1, h2, add_zero]
  smul_mem' := fun c f hf j x => by
    have h1 := hf j x
    rw [smul_eq_mul, mul_smul, h1, smul_zero]
theorem mem_cohomologyAnnihilator {d : ℕ} (Y : TaylorWilesLevelData₂ (l := l) E J S q n) (W : levelArithmeticSubgroup l J →* Matrix (Fin d) (Fin d) (OE E)) (b : ℕ)
    (f : Y.T₁) : f ∈ cohomologyAnnihilator₂ Y W b ↔ AnnihilatesCohomology Y W b f := Iff.rfl
end defs
theorem all_mono {L : Fld} [NumberField L] [IsCMField L] {m l : ℕ} [Fact l.Prime] {S : Finset (Pl L)} {q : ℕ}
    {ι : Ql l ≃+* ℂ} {E₀ : Fld} {iw : Prop} {A B' Ew b : ℕ} {S₂ : Finset (Pl L)} {m₀ : Pl L → ℕ} {w : Fin q → Pl L}
    {φ τ : Fin q → G} (R : GaloisPointFamilies ι E₀ iw m A B' Ew b S S₂ m₀ w φ τ) (cv : Pl L → (Ol l)ˣ) (B ℓ N : ℕ)
    {Φ Ψ : ∀ S' : Finset (Pl L), Ideal (HeckeRingGLTaylorWiles l m q S') → Prop} (h : ∀ S' I, Φ S' I → Ψ S' I)
    (hR : R.All cv B ℓ N Φ) : R.All cv B ℓ N Ψ :=
  ⟨fun j h1 h2 => ⟨h _ _ (hR.1 j h1 h2).1, h _ _ (hR.1 j h1 h2).2⟩, fun a ha => h _ _ (hR.2 a ha)⟩

theorem taylorWilesData_insert_conj_pair {F : Fld} [NumberField F] [IsCMField F] {S : Finset (Pl F)} {q M : ℕ} {w : Fin q → Pl F}
    {ϖ u : ∀ i, (Fv F (w i))ˣ} {Pq : Fin q → Ideal Zb} {φ τ : Fin q → G} (h : IsTaylorWilesData S M w ϖ u Pq φ τ) (q₂ : Pl F)
    (h1 : ∀ i, w i ≠ q₂) (h2 : ∀ i, w i ≠ cP q₂) : IsTaylorWilesData (insert q₂ (insert (cP q₂) S)) M w ϖ u Pq φ τ where
  off := fun i => ⟨by simp [h1 i, h2 i, (h.off i).1], (h.off i).2.1, (h.off i).2.2⟩
  inj := h.inj
  auxiliaryLocalDatum₂ := h.auxiliaryLocalDatum₂
  gal := h.gal

end AnnihilatorTaylorWilesEnlarge
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open FramedDeformation (Trc HasRepresentativeNear)
open NormFunctor (mkT incO)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace ApproximationGaloisAntitone
variable {l : ℕ} [Fact l.Prime]

theorem approximates_mono {E' : Cf l} {K : ℕ} {r r' : ℝ} (h : r ≤ r') {x : Trc E' K} {w : Ql l} (hx : HasRepresentativeNear r x w) :
    HasRepresentativeNear r' x w := by
  obtain ⟨o, ho, hn⟩ := hx; exact ⟨o, ho, hn.trans h⟩

theorem nOE {E : Cf l} (o : OE E) : ‖(o : Ql l)‖ ≤ 1 := (LocalLiftingRing.mem_coefficientRing_iff.1 o.2).2

theorem norm_prime_lt_one₅ : ‖(l : Ql l)‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[l] (Ql l)), norm_algebraMap']; exact Padic.norm_p_lt_one

theorem norm_l_pos1 : 0 < ‖(l : Ql l)‖ := norm_pos_iff.2 (by exact_mod_cast (Fact.out : l.Prime).ne_zero)

theorem poly_close {E E' : Cf l} (hE : E ≤ E') {K : ℕ} {σ : Type} {r : ℝ} (hr : 0 ≤ r)
    (f : MvPolynomial σ (OE E) →+* Trc E' K) (hC : ∀ o, f (C o) = mkT E' K (incO hE o))
    (v : σ → OE E) (hv : ∀ a, HasRepresentativeNear r (f (X a)) (v a : Ql l)) (p : MvPolynomial σ (OE E)) :
    ∃ o : OE E', mkT E' K o = f p ∧ ‖(o : Ql l) - ((aeval v p : OE E) : Ql l)‖ ≤ r := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨incO hE a, (hC a).symm, ?_⟩
    have : ((incO hE a : OE E') : Ql l) = (a : Ql l) := rfl
    rw [aeval_C, this]; simpa using hr
  | add p q hp hq =>
    obtain ⟨o₁, h₁, n₁⟩ := hp
    obtain ⟨o₂, h₂, n₂⟩ := hq
    refine ⟨o₁ + o₂, by rw [map_add, h₁, h₂, map_add], ?_⟩
    have : ((o₁ + o₂ : OE E') : Ql l) - ((aeval v (p + q) : OE E) : Ql l) =
        ((o₁ : Ql l) - (aeval v p : OE E)) + ((o₂ : Ql l) - (aeval v q : OE E)) := by
      rw [map_add]; push_cast; ring
    rw [this]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le n₁ n₂)
  | mul_X p a hp =>
    obtain ⟨o₁, h₁, n₁⟩ := hp
    obtain ⟨o₂, h₂, n₂⟩ := hv a
    refine ⟨o₁ * o₂, ?_, ?_⟩
    · rw [map_mul, h₁, map_mul]; exact congrArg _ h₂
    have : ((o₁ * o₂ : OE E') : Ql l) - ((aeval v (p * X a) : OE E) : Ql l) =
        (o₁ : Ql l) * ((o₂ : Ql l) - (v a : Ql l)) + ((o₁ : Ql l) - (aeval v p : OE E)) * (v a : Ql l) := by
      rw [map_mul, aeval_X]; push_cast; ring
    rw [this]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (nOE o₁)).trans n₂
    · rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (nOE (v a))).trans n₁

theorem norm_keep {o v : Ql l} {c : ℕ} (hv : ‖(l : Ql l)‖ ^ c ≤ ‖v‖) (h : ‖o - v‖ ≤ ‖(l : Ql l)‖ ^ (c + 1)) :
    ‖(l : Ql l)‖ ^ c ≤ ‖o‖ := by
  have hlt : ‖(l : Ql l)‖ ^ (c + 1) < ‖(l : Ql l)‖ ^ c :=
    pow_lt_pow_right_of_lt_one₀ norm_l_pos1 norm_prime_lt_one₅ (Nat.lt_succ_self c)
  have hm : ‖v‖ ≤ max ‖o‖ ‖v - o‖ := by
    have := IsUltrametricDist.norm_add_le_max o (v - o); simpa using this
  rw [norm_sub_rev] at h
  rcases le_max_iff.1 (hv.trans hm) with h1 | h1
  · exact h1
  · exact absurd (h1.trans h) (not_le.2 hlt)

theorem bad_ex {L : Fld} [NumberField L] (S' : Finset (Pl L)) :
    ∃ bad : Finset ℕ, ∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ bad → ∀ v ∈ S', (ℓ : 𝓞 L) ∉ v.asIdeal := by
  refine ⟨S'.biUnion fun v => if h : ∃ p : ℕ, p.Prime ∧ (p : 𝓞 L) ∈ v.asIdeal then {h.choose} else ∅, ?_⟩
  intro ℓ hℓ hb v hv hm
  apply hb
  rw [Finset.mem_biUnion]
  refine ⟨v, hv, ?_⟩
  have h : ∃ p : ℕ, p.Prime ∧ (p : 𝓞 L) ∈ v.asIdeal := ⟨ℓ, hℓ, hm⟩
  rw [dif_pos h, Finset.mem_singleton]
  by_contra hne
  have hc : Nat.Coprime ℓ h.choose := (Nat.coprime_primes hℓ h.choose_spec.1).2 hne
  have hic : IsCoprime (ℓ : ℤ) (h.choose : ℤ) := Nat.isCoprime_iff_coprime.2 hc
  obtain ⟨a, b, hab⟩ := hic.map (Int.castRingHom (𝓞 L))
  simp only [eq_intCast, Int.cast_natCast] at hab
  apply v.isPrime.ne_top
  rw [Ideal.eq_top_iff_one, ← hab]
  exact v.asIdeal.add_mem (v.asIdeal.mul_mem_left _ hm) (v.asIdeal.mul_mem_left _ h.choose_spec.2)

theorem n0_ex {L : Fld} [NumberField L] (v : Pl L) :
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ¬ l ^ (n + 2) ∣ Ideal.absNorm v.asIdeal - 1 := by
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := fun h => v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 h)
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  refine ⟨Ideal.absNorm v.asIdeal, fun n hn hd => ?_⟩
  have hpos : 0 < Ideal.absNorm v.asIdeal - 1 := by omega
  have h3 := Nat.le_of_dvd hpos hd
  have hl2 : 2 ≤ l := (Fact.out : l.Prime).two_le
  have h4 : n + 2 < l ^ (n + 2) := Nat.lt_pow_self (by omega)
  omega

theorem gal_anti {L M : Fld} (h : L ≤ M) : Gal M ≤ Gal L := by
  intro g hg
  unfold Gal at *
  rw [IntermediateField.mem_fixingSubgroup_iff] at *
  exact fun x hx => hg x (h hx)

theorem e2_ex (l₂ : ℕ) (hl₂ : 0 < l₂) : ∃ E₂ : Cf l, FiniteDimensional ℚ_[l] E₂ ∧
    ∀ E : Cf l, E₂ ≤ E → ∀ z : Ql l, z ^ l₂ = 1 → z ∈ OE E := by
  let p : Polynomial (Ql l) := Polynomial.X ^ l₂ - Polynomial.C 1
  have hp : p ≠ 0 := Polynomial.X_pow_sub_C_ne_zero hl₂ 1
  have hmem : ∀ z : Ql l, z ^ l₂ = 1 → z ∈ (p.roots.toFinset : Set (Ql l)) := by
    intro z hz
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp, Polynomial.IsRoot, p,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, hz, sub_self]
  refine ⟨IntermediateField.adjoin ℚ_[l] (p.roots.toFinset : Set (Ql l)), ?_, ?_⟩
  · apply IntermediateField.finiteDimensional_adjoin
    intro z hz
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp, Polynomial.IsRoot, p,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hz
    refine ⟨Polynomial.X ^ l₂ - Polynomial.C 1, Polynomial.monic_X_pow_sub_C 1 (by omega), ?_⟩
    simp [hz]
  · intro E hE z hz
    refine LocalLiftingRing.mem_coefficientRing_iff.2 ⟨hE (IntermediateField.subset_adjoin _ _ (hmem z hz)), ?_⟩
    have h1 : ‖z‖ ^ l₂ = 1 := by rw [← norm_pow, hz, norm_one]
    exact ((pow_eq_one_iff_of_nonneg (norm_nonneg z) (by omega)).1 h1).le

end ApproximationGaloisAntitone
end WeightedShifting
end
end

import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.NewtonHodge.OneFactor
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DefiniteUnitary.WeightGapEstimate
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.ExactWeights.SeparationStep
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DefiniteUnitary.PolarisedRegularMembers
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TensorAndSymmetricSquare.TensorIrreducible
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TensorAndSymmetricSquare.SymmetricSquareMultiplicative
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.ExactWeights.DeRhamCharacterPurity
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TensorAndSymmetricSquare.SymmetricSquareAlgebra
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TensorAndSymmetricSquare.RankTwoDeterminant
import Gln.Reciprocity.RegularWeight.Assembly.Reciprocity.GaloisRepresentations
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TensorAndSymmetricSquare.StronglyIrreducibleDecomposition
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TensorAndSymmetricSquare.DistinctWeightDifferences
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.ExactWeights.SenOperatorBound
import Gln.Reciprocity.RegularWeight.AutomorphicForms.NonPolarizable.IntegralModelGeometric
import Gln.Reciprocity.RegularWeight.AutomorphicForms.NonPolarizable.LevelsAndLattices
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BaseChange.RegularAlgebraicCuspForm
import Gln.Reciprocity.RegularWeight.AutomorphicForms.IwahoriTower.DeterminantTwist
section
namespace NonPolarizableAndCovers
open UnitaryTraceFormula RegularReciprocity RegularReciprocity.St
theorem worldLaws_holds : WorldLaws W0 := ⟨RegularReciprocity.basic, RegularReciprocity.hodge, RegularReciprocity.hPart _, RegularReciprocity.w0Laws, RegularReciprocity.w0Calc⟩
theorem upW : UpW := weightAscentImplication_holds Top.in1 Top.up (mem strongMultiplicityOneSplit_holds₄) worldLaws_holds
theorem toC {k : Kind} {C : Cls} (h : W0.FontaineMazur₂ k Nice C) : W0.FontaineMazur₂ k IsCMNumberField₂ C := fun p n _ F ι μ ρ a => h p n F ι μ ρ
  (let ⟨i, c⟩ := a; ⟨i, Or.inr c⟩)
theorem exactWeightsForPoints_of {R : ℕ → Prop} (s : ExpectedSenPolynomials R) : ExactWeightsForPoints R := exactWeightsForPoints_holds R pLC locM glue geometricDefinite_holds detD s
theorem geoPolR_of {R : ℕ → Prop} (s : ExpectedSenPolynomials R) : GeoPolR R := geoPol_holds R pLC glue iwahoriBaseChange_holds cuspFormPointExists_holds (exactWeightsForPoints_of s)
theorem senD_of {R : ℕ → Prop} (e : ExactWeightsOfSphericalSeparated R) : ExpectedSenPolynomials R :=
  senWeightsImplication_holds R Top.in1 pLC locF iwLoc slope_holds₂ weightInterpolation_holds glue limG sphericalPointProperty_holds nh0 sep_holds e
theorem geoPol2 (pa : W0.PotentialAutomorphyPolarised .pcr) : GeoPol2 := by
  have e := endWeightsOfOddRank_holds W0 worldLaws_holds deRhamCharacterPure_holds rankTwoSymmetricSquareAlgebra_holds (toC (w0Skel.odd .pcr (RegularReciprocity.hPart _) (ReciprocityAssembly₂.fontaine_mazur_irrInf_pol_of_potential_automorphy pa)).1)
  have g := endGaloisOfEndWeights_holds (· ≤ 2) (fun _ _ h h' => h.trans h') pLC locc' worldLaws_holds glue sphericalPointProperty_holds upW e
  intro k _ _ p _ ι n P a r h
  exact geoPolR_of (senD_of g) k p ι n P a r (Nat.succ_le_succ h)
theorem geoPol_sym (l3 : GaloisRepExistsAlmostEverywhere) (pa : W0.PAs) : GeoPol := by
  have e := endWeightsOfSymmetricCase_holds W0 worldLaws_holds polarisedSymmetricMonodromy_holds (toC (ReciprocityAssembly₂.fontaine_mazur_class_of_potential_automorphy l3 RegularReciprocity.clsUp0.2.2.2.2 pa))
  have g := endGaloisOfEndWeights_holds (fun _ => True) (fun _ _ _ h => h) pLC locc' worldLaws_holds glue sphericalPointProperty_holds upW e
  intro k _ _ p _ ι n P a r
  exact geoPolR_of (senD_of g) k p ι n P a r trivial
theorem geoPol_of (e : PolarisedWeightsProgressionFree W0) : GeoPol := by
  have s := senWeightsAllPlaces_holds Top.in1 pLC locF iwLoc slope_holds₂ weightInterpolation_holds glue limG sphericalPointProperty_holds nh0 sep2_holds
    (galoisExactWeightsConclusion_holds pLC locc' worldLaws_holds glue sphericalPointProperty_holds upW e)
  intro k _ _ p _ ι n P a r
  exact geoPolR_of s k p ι n P a r trivial
end NonPolarizableAndCovers
end
section
namespace NonPolarizableAndCovers
open UnitaryTraceFormula RegularReciprocity RegularReciprocity.St
theorem endW2 (h : W0.FontaineMazur₂ .pcr Nice fun _ _ _ _ _ F ρ => IrrInf F ρ ∧ Pol F ρ) : PolarisedWeightsProgressionFree W0 :=
  exactWeightsConclusion_holds W0 worldLaws_holds (exactWeightsAuxiliary_holds RegularReciprocity.basic RegularReciprocity.hodge pureC2_holds) signIndependentOfConjugation_holds symAltSquareProperties_holds tensorIrreducibility_holds (toC h)
theorem geoPol (pa : W0.PotentialAutomorphyPolarised .pcr) : GeoPol := geoPol_of (endW2 (ReciprocityAssembly₂.fontaine_mazur_irrInf_pol_of_potential_automorphy pa))
end NonPolarizableAndCovers
end
section
namespace NonPolarizableAndCovers
open UnitaryTraceFormula RegularReciprocity RegularReciprocity.St
theorem polarised_tower_holds : RegularAlgebraicBaseChange True := tower_true_of_laws worldLaws_holds
theorem towNF : RegularAlgebraicBaseChange False := regularAlgebraicBaseChange_false_of_laws worldLaws_holds
theorem weightBox_crystalline : J.PolarisedBoxAtPlace True := J.crystallineBoxOfPolarised_holds Top.in1 pLC Top.galW lawN' glue EichlerShimuraIwahori.esW one0 geoBox
theorem boxRegularity_false_of_localGlobal (l : SemistableCompatibility.T.LocalGlobalIwahoriDefinite) : J.PolarisedBoxAtPlace False := J.semistableBoxOfPolarised_holds Top.in1 pLC Top.galW lawN' glue locM EichlerShimuraIwahori.esW cuspFormPointExists_holds l one0 geoBox
theorem regular_of_potentialAutomorphy (pa : W0.PotentialAutomorphyPolarised .pcr) : J.PolarisedRegularInWeightBox True := J.crystallineRegularOfPolarised_holds Top.in1 pLC Top.galW lawN' glue EichlerShimuraIwahori.esW (geoPol pa)
theorem regularity_false_of_potentialAutomorphy (pa : W0.PotentialAutomorphyPolarised .pcr) (l : SemistableCompatibility.T.LocalGlobalIwahoriDefinite) : J.PolarisedRegularInWeightBox False :=
  J.semistableRegularOfPolarised_holds Top.in1 pLC Top.galW lawN' glue locM EichlerShimuraIwahori.esW cuspFormPointExists_holds l (geoPol pa)
theorem fontaineMazur_below_rank_of_irreducible {k : Kind} (h : W0.FontaineMazur₂ k Nice fun _ _ _ _ _ F ρ => St.Irr F ρ) (n : ℕ) : FontaineMazurBelowRank k n :=
  fun p m _ F ι μ ρ a b c d => toC h p m F ι μ ρ a b c d.2.2
theorem geometricCM_of_geometricInRank {k : Kind} {s : Prop} (h : ∀ n, GeometricInRank k s n) : W0.GeoC k s := fun p _ F ι π w n ρ => h n p F ι π w ρ
section
variable (gb : J.GeometricBoxOfLimit) (gn : J.GeometricRegularOfLimit) (hI : ∀ (p : ℕ) [Fact p.Prime], SemistableCompatibility.T.SemistableIntegralPeriods p)
include gb in
theorem crystalline_spherical_of_descent (d : J.DsB True) : W0.CrisC :=
  J.crystallineOfTowerBox_holds worldLaws_holds lawN' polarised_tower_holds (gb True pLC FramedDeformation.CrystallineBox.tQs_holds J.etaWithGaloisCharacterExists_holds d weightBox_crystalline limB_crystalline)
include gb hI in
theorem automorphicPotSemistableCM_of_localGlobalIwahori (l : SemistableCompatibility.T.LocalGlobalIwahoriDefinite) (d : J.DsB False) : J.AutomorphicPotSemistableCM :=
  J.potSemistableOfTowerBox_holds worldLaws_holds towNF (gb False pLC FramedDeformation.CrystallineBox.tQs_holds J.etaWithGaloisCharacterExists_holds d (boxRegularity_false_of_localGlobal l) (limB_semistable hI))
include gn in
theorem geoCr_of (pa : W0.PotentialAutomorphyPolarised .pcr) (d : J.DsB True) (n : ℕ) (f : FontaineMazurBelowRank .pcr n) : GeometricInRank .pcr True n :=
  geometricCrystallineInduction_holds n worldLaws_holds f polarised_tower_holds (gn True pLC FramedDeformation.CrystallineBox.tQs_holds J.etaWithGaloisCharacterExists_holds d (regular_of_potentialAutomorphy pa) limA_crystalline)
include gn hI in
theorem geoSt_of (l : SemistableCompatibility.T.LocalGlobalIwahoriDefinite) (pa : W0.PotentialAutomorphyPolarised .pcr) (d : J.DsB False) (n : ℕ) (f : FontaineMazurBelowRank .pst n) :
    GeometricInRank .pst False n ∧ GeometricInRank .dR False n :=
  geometricSemistableInduction_holds n worldLaws_holds f towNF (gn False pLC FramedDeformation.CrystallineBox.tQs_holds J.etaWithGaloisCharacterExists_holds d (regularity_false_of_potentialAutomorphy pa l) (limA_semistable hI))
include gn in
theorem geometric_potCrystalline_of (pa : W0.PotentialAutomorphyPolarised .pcr) (d : J.DsB True) (l3 : GaloisRepExistsAlmostEverywhere) (p1 : W0.PotentialAutomorphyAll .pcr) : W0.GeoC .pcr True :=
  geometricCM_of_geometricInRank fun n => geoCr_of gn pa d n (fontaineMazur_below_rank_of_irreducible (ReciprocityAssembly₂.fontaineMazur_of_potentialAutomorphy l3 p1) n)
include gn hI in
theorem geometric_deRham_of (l : SemistableCompatibility.T.LocalGlobalIwahoriDefinite) (pa : W0.PotentialAutomorphyPolarised .pcr) (d : J.DsB False) (l3 : GaloisRepExistsAlmostEverywhere) (p1 : W0.PotentialAutomorphyAll .pst) :
    W0.GeoC .pst False ∧ W0.GeoC .dR False :=
  ⟨geometricCM_of_geometricInRank fun n => (geoSt_of gn hI l pa d n (fontaineMazur_below_rank_of_irreducible (ReciprocityAssembly₂.fontaineMazur_of_potentialAutomorphy l3 p1) n)).1,
    geometricCM_of_geometricInRank fun n => (geoSt_of gn hI l pa d n (fontaineMazur_below_rank_of_irreducible (ReciprocityAssembly₂.fontaineMazur_of_potentialAutomorphy l3 p1) n)).2⟩
end
end NonPolarizableAndCovers
end
section
namespace NonPolarizableAndCovers
open RegularReciprocity RegularReciprocity.St
theorem crystalline_spherical (d : J.DsB True) : W0.CrisC := crystalline_spherical_of_descent J.geometricBoxOfLimit_holds d
theorem geoCr (pa : W0.PotentialAutomorphyPolarised .pcr) (d : J.DsB True) (n : ℕ) (f : FontaineMazurBelowRank .pcr n) : GeometricInRank .pcr True n := geoCr_of J.geometricRegularOfLimit_holds pa d n f
theorem geometric_of_potentialAutomorphy (pa : W0.PotentialAutomorphyPolarised .pcr) (d : J.DsB True) (l3 : GaloisRepExistsAlmostEverywhere) (p1 : W0.PotentialAutomorphyAll .pcr) : W0.GeoC .pcr True :=
  geometric_potCrystalline_of J.geometricRegularOfLimit_holds pa d l3 p1
theorem fontaineMazur_below_rank_two (k : Kind) : FontaineMazurBelowRank k 2 := fun _ _ _ _ _ _ _ _ _ _ h => absurd h.2.1 (not_lt.2 h.1)
section
variable (hI : ∀ (p : ℕ) [Fact p.Prime], SemistableCompatibility.T.SemistableIntegralPeriods p) (l : SemistableCompatibility.T.LocalGlobalIwahoriDefinite)
include hI l
theorem automorphicPotSemistableCM_holds₂ (d : J.DsB False) : J.AutomorphicPotSemistableCM := automorphicPotSemistableCM_of_localGlobalIwahori J.geometricBoxOfLimit_holds hI l d
theorem geoSt (pa : W0.PotentialAutomorphyPolarised .pcr) (d : J.DsB False) (n : ℕ) (f : FontaineMazurBelowRank .pst n) : GeometricInRank .pst False n ∧ GeometricInRank .dR False n :=
  geoSt_of J.geometricRegularOfLimit_holds hI l pa d n f
theorem geoSt2 (pa : W0.PotentialAutomorphyPolarised .pcr) (d : J.DsB False) : GeometricInRank .pst False 2 ∧ GeometricInRank .dR False 2 := geoSt hI l pa d 2 (fontaineMazur_below_rank_two _)
theorem geometric_potSemistable_and_deRham (pa : W0.PotentialAutomorphyPolarised .pcr) (d : J.DsB False) (l3 : GaloisRepExistsAlmostEverywhere) (p1 : W0.PotentialAutomorphyAll .pst) : W0.GeoC .pst False ∧ W0.GeoC .dR False :=
  geometric_deRham_of J.geometricRegularOfLimit_holds hI l pa d l3 p1
end
end NonPolarizableAndCovers
end

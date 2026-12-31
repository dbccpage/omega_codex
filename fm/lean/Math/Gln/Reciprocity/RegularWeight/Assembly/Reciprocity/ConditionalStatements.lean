import Gln.Reciprocity.RegularWeight.Assembly.Reciprocity.UnconditionalPurity
import Gln.Reciprocity.RegularWeight.Assembly.Reciprocity.SemistableDegreeShifting
import Gln.Reciprocity.RegularWeight.Assembly.RegularAlgebraic.HeckeValuesRationality
import Gln.Reciprocity.RegularWeight.Assembly.Reciprocity.LocalGlobalAtP02
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Automorphy.CrystallineMatching
import Gln.Reciprocity.RegularWeight.Assembly.Reciprocity.IndependentFormulation
namespace RegularReciprocity.Top
open RegularReciprocity.St
theorem regularGeometric_to_deRham {k : Kind} {p n : ℕ} [Fact p.Prime] {F : DworkFamily.St.Fld} [NumberField F] {μ : HTw p} {ρ : DworkFamily.St.Rep p n}
    (h : RegGeom k F μ ρ) : RegGeom .dR F μ ρ :=
  regGeom_iff.2 ⟨(hodge.kind p n k F μ ρ inferInstance).2 (regGeom_iff.1 h).1, (regGeom_iff.1 h).2⟩
section
variable (t : ChangeOfWeight.T.LiftingWithWeightChange)
include t
theorem l4 (k : Kind) : FontaineMazurIrreducible k := fun p n _ F _ ι μ ρ a b c d => (ReciprocityAssembly.l4d t).1 p n F ι μ ρ a b (regularGeometric_to_deRham c) d
theorem irr : GaloisRepresentationIrreducible := (ReciprocityAssembly.top t).2.2.2.2.1
theorem main : (∀ k, FontaineMazurIrreducible k) ∧ GaloisRepresentationIrreducible ∧ GaloisRepresentationGeometric .pst ∧ GaloisRepresentationGeometric .dR ∧ RegularGlobalReciprocity .pst ∧ RegularGlobalReciprocity .dR ∧ ReciprocityBijection .pst ∧ ReciprocityBijection .dR ∧ AutomorphyPotCrystalline ∧ PotCrystallineBijection ∧
    ∀ k, PureHodgeTateWeights k ∧ OddSign k ∧ OddTwo k ∧ LocalGlobal₂.OddCases k :=
  have h := ReciprocityAssembly.top t
  ⟨l4 t, irr t, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.1, h.2.2.2.1, h.1, h.2.1, (ReciprocityAssembly.automorphyPotCrystalline_and_pure_of_changeOfWeight t).2.1, ReciprocityAssembly.bijCr t,
    fun k => ⟨ReciprocityAssembly₂.purity (l4 t k), ReciprocityAssembly₂.odd (irr t) (l4 t k)⟩⟩
theorem restated_reciprocity_statements : (∀ k, RegularReciprocityRestated.L4 k ∧ RegularReciprocityRestated.RegularFontaineMazur k) ∧ RegularReciprocityRestated.L3irr ∧ RegularReciprocityRestated.L3geo .dR :=
  ⟨fun k => ⟨(restated_l4_of_l4 basic hodge).1 (l4 t _) k, (restated_automorphy_of_fontaineMazur basic hodge).2.2.2.2 (l4 t _) k⟩, restated_l3irr_of_l3irr basic hodge (irr t),
    restated_l3geo_of_l3geo_deRham basic hodge (ReciprocityAssembly.top t).2.2.2.2.2.2.1⟩
theorem away (h : EichlerShimuraIwahori.CharpolyFrobeniusIwahori) : LocalGlobalSemisimple ∧ LocalGlobalFull ∧ GaloisRepresentationExists ∧ ∀ k, ReciprocityAtAllUnramified k ∧ FontaineMazurExactUnramified k :=
  ⟨(ReciprocityAssembly.localGlobalSemisimple_of_charpolyFrobeniusIwahori h).1, (ReciprocityAssembly.lgFull t h).1, (ReciprocityAssembly.localGlobalSemisimple_of_charpolyFrobeniusIwahori h).2, fun k => ⟨ReciprocityAssembly₂.reciprocityAtAllUnramified_of_l4_l3_l3irr (l4 t k) (ReciprocityAssembly.localGlobalSemisimple_of_charpolyFrobeniusIwahori h).2 (irr t),
    fun p n _ F _ ι μ ρ a b c d => (ReciprocityAssembly.lgFull t h).2 p n F ι μ ρ a b (regularGeometric_to_deRham c) d⟩⟩
theorem atP (a : ChangeOfWeight.T.PlainA2) : CrystallineFrobeniusMatch ∧ CrystallineFrobeniusUnramifiedOverP ∧ LocalGlobalSemisimpleAtP :=
  have i := ReciprocityAssembly₂.irrC_of_L3irr (irr t)
  ⟨ReciprocityAssembly₂.crMatch ReciprocityAssembly.galoisRepExistsAlmostEverywhere_holds (NonPolarizableAndCovers.X.crystallineSatakeCompat_false_of_irreducible a i), ReciprocityAssembly₂.crMatchAll ReciprocityAssembly.galoisRepExistsAlmostEverywhere_holds (NonPolarizableAndCovers.X.crystallineSatakeCompat_true_of_irreducible a i), ReciprocityAssembly₂.semisimple_local_global_at_p_of_potSemistable ReciprocityAssembly.galoisRepExistsAlmostEverywhere_holds ReciprocityAssembly.galoisRepPotSemistable_holds (NonPolarizableAndCovers.X.iwM a i)⟩
theorem localGlobal_full_at_p (a : ChangeOfWeight.T.PlainA2) (y : SemistableCompatibility.Z.PotentialAutomorphyLifting) : LocalGlobalFullAtP :=
  SemistableCompatibility.Z.localGlobalFullAtP_semistable t (LocalGlobal₂.localGlobalSemisimpleAtP₂_of ReciprocityAssembly.galoisRepExistsAlmostEverywhere_holds ReciprocityAssembly.galoisRepPotSemistable_holds (NonPolarizableAndCovers.X.iwM a (ReciprocityAssembly₂.irrC_of_L3irr (irr t)))) y
end
end RegularReciprocity.Top

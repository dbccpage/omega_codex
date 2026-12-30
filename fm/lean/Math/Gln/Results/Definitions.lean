import Gln.GaussianModel.Foundations.Defs.TensorSubobjectAxioms
import Gln.GaussianModel.Foundations.Defs.Code
import Gln.GaussianModel.Foundations.Defs.GeneralCode
import Gln.GaussianModel.Foundations.Defs.FactorExchange
import Gln.GaussianModel.Foundations.Statement.FullGaloisGroup
import Gln.GaussianModel.Foundations.Statement.FieldOfIntegers
import Gln.GaussianModel.Foundations.Integers.Defs
import Gln.GaussianModel.LanglandsGroup.Statement
import Gln.GaussianModel.FormsAsCovers.Statement
import Gln.Reciprocity.LocalLanglands.Compatibility.Interface
import Gln.GaussianModel.Cohomology.Statement
import Gln.GaussianModel.Varieties.Statement
import Gln.GaussianModel.Varieties.Pascal.Field
import Gln.GaussianModel.RationalPoints.Main
import Gln.Results.Clauses.RuledForms.IndexInequality
import Gln.Results.Clauses.RuledForms.PairingOfGraphs
import Gln.Results.Clauses.Shtukas.OverIntegers
import Gln.Motives.AbelianVarieties.ClassicalResults.Assembly.MainTheorems.Shtukas
import Gln.Results.Clauses.PadicHodgeTheory.PeriodRings.Main
import Gln.AnabelianGeometry.ReciprocityLaw.Statement
import Gln.AnabelianGeometry.ReciprocityLaw.EntirenessStatement
import Gln.AnabelianGeometry.ReciprocityLaw.LObjectArtinStatement
import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Statement
import Gln.AnabelianGeometry.TeichmullerForms.Ihara.Statement
import Gln.AnabelianGeometry.TeichmullerForms.Statement
import Gln.AnabelianGeometry.ReciprocityLaw.ComplementsStatement
import Gln.AnabelianGeometry.ReciprocityLaw.LObjectEntirenessStatement
import Gln.Results.AllFields.Covers.ExistenceOfData
import Gln.AnabelianGeometry.SectionConjecture.OpenCurves.Statement
import Gln.AnabelianGeometry.ReciprocityLaw.LocalStatement
import Gln.AnabelianGeometry.ReciprocityLaw.StrongStatement
import Gln.AnabelianGeometry.TeichmullerForms.Complements.MultiplicityStatement
import Gln.AnabelianGeometry.TeichmullerForms.Complements.ParametersStatement
import Gln.PCurvature.EquivalentForms.Variants
import Gln.PCurvature.GrothendieckKatz.Statement
import Gln.PCurvature.GrothendieckKatz.StatementFields
import Gln.PCurvature.GrothendieckKatz.StatementLine
import Gln.AnabelianGeometry.ProPReciprocityLaw.Statement
import Gln.PCurvature.GrothendieckKatz.StatementIndependence
import Gln.AnabelianGeometry.ProPReciprocityLaw.Cusps.Statement
import Gln.AnabelianGeometry.CoveringTowers.Surface.OuterStatement
import Gln.AnabelianGeometry.CoveringTowers.Forms.Statement
import Gln.AnabelianGeometry.CoveringTowers.Forms.DeRhamStatement
import Gln.AnabelianGeometry.CoveringTowers.Example.Statement
import Gln.AnabelianGeometry.CoveringTowers.Exact.Forms.Statement
import Gln.AnabelianGeometry.CoveringTowers.Exact.Example.Statement
import Gln.AnabelianGeometry.CoveringTowers.Exact.AsymmetricCurves.Statement
import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.AsymmetricStatement
import Gln.AnabelianGeometry.ProPReciprocityLaw.PuncturedCurves.Statement
import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.Statement
import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.UniqueIsomorphism.Statement
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.Statement
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.Cusps.Statement

set_option autoImplicit false

namespace Results

theorem points_are_zeros_definition : GaussianFoundations.Points.PointsAreZeros ∧ GaussianFoundations.Points.ZerosArePoints ∧ GaussianFoundations.Points.HardExampleExists ∧ MainClauses.ArithmeticGeometry.Zeros.PresentationsExist :=
  ⟨GaussianFoundations.Points.main.1, GaussianFoundations.Points.main.2.1, GaussianFoundations.Points.main.2.2, MainClauses.ArithmeticGeometry.Zeros.presentationsExist_holds⟩

theorem shtukas_definition : AbelianMotives.Shtukas ∧ ∀ B : AbelianMotives.Base, (type_of% (GaussianFoundations.Crossings.κ_spec B.R.curve)) ∧ B.R.curve.square.thin.NeBot :=
  ⟨AbelianMotives.shtukas, fun B => ⟨GaussianFoundations.Crossings.κ_spec B.R.curve, inferInstance⟩⟩

theorem periodRings : MainClauses.ArithmeticGeometry.Ring.Rings ∧ MainClauses.ArithmeticGeometry.Ring.Functors := ⟨MainClauses.ArithmeticGeometry.Ring.rings, MainClauses.ArithmeticGeometry.Ring.functors⟩

end Results

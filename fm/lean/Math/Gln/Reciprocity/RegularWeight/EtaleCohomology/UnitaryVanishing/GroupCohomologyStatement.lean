import Gln.Reciprocity.RegularWeight.Adeles.UnitaryGroup.Defs
import Gln.Functoriality.SmallRank.EtaleCohomology.UniformisedVarieties.Statement
import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.ShimuraVariety
import Gln.Functoriality.SmallRank.Assembly.VanishingBelowMiddleDegree.DoubleCosetFunctions
set_option linter.unusedSectionVars false
open CategoryTheory NumberField
noncomputable section
namespace IwahoriModel
variable [Rank]
open _root_.MiddleDegreeVanishing (ActPush HeckeCoefficientChange HeckeActionOnGroupCohomology HsLevel KillsBelow SimKer SumFib)
open _root_.IwahoriModel.VH 
open _root_.ArithmeticGroupCohomology hiding UUq UUa unitaryRationalToAdelic ix4 reindexGLFour unitaryComponent IsUnitaryLocalEmbedding UnitaryLocalEmbeddingExists unitaryProductLevel₃ siegel resSiegel
open CategoryTheory
def IsUniformiserDiagonal {E : Type} [Field E] [NumberField E] (w : AdelicSymplecticBasics.Pl E) (i : ℕ) (δ : GL (Fin (2 * Rank.r)) (AdelicSymplecticBasics.Fv E w)) : Prop :=
  ∃ ϖ : AdelicSymplecticBasics.Fv E w, Valued.v ϖ = WithZero.exp (-1 : ℤ) ∧
    δ.val = Matrix.diagonal fun r : Fin (2 * Rank.r) => if r.val < i then ϖ else 1
def ActLoc : Prop := ∀ (S : Type) [CommRing S] (E : Type) [Field E] [NumberField E] (ι : Type) [Fintype ι] [DecidableEq ι]
  (w : ι → AdelicSymplecticBasics.Pl E), ∃ a : (Level.triv S (Subgroup.pi Set.univ fun v => UnitarySimilitudeShimura.KOs (w v) (2 * Rank.r))).Act (MvPolynomial (ι × ℕ) S),
    ∀ v i δ, i ≤ 2 * Rank.r → IsUniformiserDiagonal (w v) i δ → a.op (MvPolynomial.X (v, i)) -
      dbl S (MonoidHom.mulSingle (fun v => GL (Fin (2 * Rank.r)) (AdelicSymplecticBasics.Fv E (w v))) v) (UnitarySimilitudeShimura.KOs (w v) (2 * Rank.r)) δ ∈
        (Level.triv S (Subgroup.pi Set.univ fun v => UnitarySimilitudeShimura.KOs (w v) (2 * Rank.r))).ideal
end IwahoriModel

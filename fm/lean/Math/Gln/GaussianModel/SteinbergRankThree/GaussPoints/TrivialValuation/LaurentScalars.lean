import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.Converse.Main
import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.Homomorphisms
import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.Ultrapower
import Gln.GaussianModel.Foundations.Laurent.Series.Scalars
import Gln.GaussianModel.MaassForms.AdicConstants.Completion.Value

noncomputable section
namespace SteinbergRankThree.Gauss.Trivial
open GaussianFoundations GaussianFoundations.Laurent
open GaussianFoundations.Galois (SitedFieldEmbedding SubField)
open Maass.Adic (Scalars)

def toScalars {L : Lin} [Tensor L] [Complete L] [Products L] (c : Scalar (Op L)) : Scalars L :=
  ⟨.ofGraph (algebraMap _ (Op L) c).graph Op.graph_fst Op.graph_inr, show On ∅ _ by rw [Lin.Map.graph_ofGraph]; exact Op.lies_iff.1 c.2⟩

theorem toScalars_injective {L : Lin} [Tensor L] [Complete L] [Products L] : Function.Injective (toScalars (L := L)) := fun _ _ e =>
  (algebraMap _ (Op L)).injective <| Op.graph_inj.1 <|
    ((Lin.Map.graph_ofGraph _ Op.graph_fst Op.graph_inr).symm.trans (congrArg (fun c => (Scalars.val c).graph) e)).trans
      (Lin.Map.graph_ofGraph _ Op.graph_fst Op.graph_inr)

theorem exists_infinite {k : Lin} [Tensor k] (r : (⊤ : SubField k).Rich) : ∃ (K : Lin) (_ : Tensor K) (_ : SitedFieldEmbedding k K), Infinite (Scalars K) := by
  obtain ⟨L, _, _, _, ⟨i⟩⟩ := exists_products r
  have : Infinite (Scalar (Ser (Op L))) := .of_injective (fun n : ℕ => Ser.t _ ^ n) fun a b e => by simpa using congrArg Ser.ord e
  exact ⟨_, _, ((toOp _).comp (Ser.C (F := Op L))).toSitedFieldEmbedding.comp i, .of_injective _ (toScalars_injective.comp (toOp (Ser (Op L))).scalar.injective)⟩

end SteinbergRankThree.Gauss.Trivial

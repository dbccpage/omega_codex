import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Base.SurfaceModel
import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.Homomorphisms

namespace FormsAsCovers.Summit.Total
open Grand GaussianFoundations GaussianFoundations.Laurent NumberField
open GaussianFoundations.Laurent.OpHom (ofFEmb)

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [Subsingleton (InfinitePlace (Fld n))] {𝓖 : Grand.Setting L n} {𝓗 : Grand.Setting L (Graph.base n)}
  {S : Surface L n} {T : Core 𝓖 𝓗 S} (full : T.IsFull)

theorem Core.IsFull.hom_square (x) : ofFEmb full.hom.emb (ofFEmb (full.source.𝓚.emb none) x) = ofFEmb (T.source.𝓚.emb none) x :=
  Op.graph_inj.1 (by simp only [graph_ofFEmb]; exact full.link.same none _)

theorem Core.IsFull.surjective_square (h : Cover.ClassField.Receives n S.F) : Function.Surjective (ofFEmb (full.source.𝓚.emb none)) := fun x =>
  (GaussianFoundations.Laurent.range_graph_iff _).1 ((full.range_eq h x.graph).imp fun _ => .intro trivial)

theorem Core.IsFull.range_square (h : Cover.ClassField.Receives n S.F) : Set.range (ofFEmb full.hom.emb) = .range (ofFEmb (T.source.𝓚.emb none)) :=
  ((full.surjective_square h).range_comp _).symm.trans (congrArg _ (funext full.hom_square))

end FormsAsCovers.Summit.Total

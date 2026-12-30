import Gln.GaussianModel.QuaternionForms.GlobalCurve.TranslationsAndPeriods
import Gln.GaussianModel.QuaternionForms.Specialisation.Points.Defs
import Gln.GaussianModel.Foundations.Statement.Codes

namespace QuaternionForms
open GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Galois Set
variable {Λ : Lin} [World Λ] {L : Type} [CField L]

structure OpsIn.Presents (φ : OpsIn L Λ) (F : SubField Λ) : Prop where
  mem_range {x : Op Λ} : x ∈ range φ ↔ F x.graph
  mem_consts {a : L} : a ∈ consts L ↔ Neutral (φ a).graph

structure OpsIn.PresentsCover {Θ : Integers.Theta Λ} {Z : GaussianFoundations.Flow} (φ : OpsIn L Λ) (N : Integers.Cover Θ Z) (α : Translations L Z) : Prop
    extends φ.Presents N.field where
  act (σ : Z) (a : L) : (φ (α σ a)).graph = N.act σ (φ a).graph

end QuaternionForms

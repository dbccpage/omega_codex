import Gln.Reciprocity.LocalLanglands.GodementJacquet.TensorCharacter
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.GlobalInducedFamily
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.ExactParameters

theorem LocalLanglandsTheory.j_tensor : LocalLanglandsTheory.J_tensor :=
  LocalLanglandsTheory.j_tensor_of (fun x => (LocalCoefficients.wlf.weil.phi x).2.2.1) LocalLanglandsCorrespondence.exP (fun _ φ φ' => (LocalLanglandsCorrespondence.recs.paramChar_eq_iff_support_eq φ φ').1) fun _ φ φ' => LocalLanglandsCorrespondence.recs.chP_tenP φ φ'

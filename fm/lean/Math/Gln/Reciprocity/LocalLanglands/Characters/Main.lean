import Gln.Reciprocity.LocalLanglands.Characters.HeckeTwists
import Gln.Reciprocity.LocalLanglands.Characters.GrunwaldWang

set_option backward.isDefEq.respectTransparency false
open LocalLanglandsTheory.Chars BaseChangeAndInduction in
theorem LocalLanglandsTheory.s_chars : LocalLanglandsTheory.St_chars := fun K =>
  ⟨fun _ _ χ A h u => ⟨unit_isobaricOfHecke h, CuspFormLocalComponents₂.unitary_isobaricTwist h u, CuspFormLocalComponents₂.unitary_isobaricDual u, weakTensor_heckeTwist₂ K.inn.glob χ A,
    fun η => (Multiset.map_singleton _ _).trans (congrArg (fun π => ({AutomorphicTensorProduct.cf π one_pos} : AutomorphicTensorProduct.Isob _)) (cusp_tw χ η)),
    fun v => ⟨CuspFormLocalComponents₂.isobaricSupport_isobaricTwist χ A v, CuspFormLocalComponents₂.isobaricSupport_isobaricDual A v, CuspFormLocalComponents₂.allCuspidal_isobaricSupport A v, CuspFormLocalComponents₂.rank_isobaricSupport A v, fun _ e => satake_isobaricOfHecke K.inn.glob χ v e⟩⟩,
  fun _ _ χ => unr_ae K.inn.glob χ, grunwald, fun x => ⟨quasi, chQ_nu_eq_triv_mul_nrm x⟩⟩

import Gln.Results.AllFields.WeilFormGalois.ChebotarevDensity
import Gln.Results.AllFields.WeilForm.Main

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Topology

noncomputable section
namespace SectionsAndComplements.Close.Gr
open MainClauses.ArithmeticGeometry FunctorialLifts

theorem s_kernel : St_kernel := fun _ _ _ _ 𝒲 W F _ _ J => by
  constructor
  · obtain ⟨L, S, -⟩ := WeilForm.inputs.more.group
    obtain ⟨θ, q⟩ := S.weil.quotient 𝒲 W
    rw [← IsInducing.subtypeVal.isPreconnected_image]
    convert isPreconnected_connectedComponent (x := (1 : L.Z)).image (fun z => ((1 : Γ F), θ z)) (continuous_const.prodMk θ.continuous).continuousOn using 1
    refine Set.ext fun _ => ⟨?_, ?_⟩
    · rintro ⟨⟨⟨g, w⟩, m⟩, rfl : g = 1, rfl⟩
      obtain ⟨z, rfl⟩ := q.onto w
      exact ⟨z, (S.shape.components z).1 ((q.characters z).1.symm.trans (AlgEquiv.ext fun y => J.injective (m y).symm)), rfl⟩
    · rintro ⟨z, m, e⟩
      have o := (q.characters z).1.trans ((S.shape.components z).2 m)
      exact ⟨⟨(1, θ z), fun y => congrArg J (DFunLike.congr_fun o y).symm⟩, rfl, e⟩
  · obtain ⟨k, _, σ, h⟩ := FunctorialLifts.exists_model (J.symm.toRingHom.comp (algebraMap F _))
    replace h : Lies σ J := fun y => (J.symm_apply_eq.1 (h y)).symm
    obtain ⟨onto, -, add, -⟩ := (WeilForm.result.1.2 𝒲 W).2 k
    obtain ⟨z, -, -, hz⟩ := WeilForm.Pieces.central (k := k) WeilForm.inputs (WeilForm.s_norm WeilForm.inputs) W
    have := isCompact_iff_compactSpace.1 (WeilForm.Pieces.compact_ker (k := k) W.pre)
    have c : Continuous fun w : {w : WeilForm.Weil 𝒲 k | WeilForm.logNorm w = 0} => eqv 𝒲 h w := (eqv 𝒲 h).continuous.comp continuous_subtype_val
    have c' : Continuous (gal : Weil 𝒲 J → _) := continuous_fst.comp continuous_subtype_val
    refine .of_comp c c' ((c'.comp c).isClosedMap.isQuotientMap (c'.comp c) fun g => ?_)
    obtain ⟨w, e⟩ := onto ((galOf h).symm g)
    refine ⟨⟨z (-WeilForm.logNorm w) * w, show _ = _ by rw [add, (hz _).2.1, neg_add_cancel]⟩, (galOf h).eq_symm_apply.1 ?_⟩
    rw [map_mul, show WeilForm.toGal 𝒲 k (z _) = 1 from Subtype.ext (hz _).1, one_mul, e]

end SectionsAndComplements.Close.Gr

import Gln.Reciprocity.RegularWeight.HeckeAlgebras.PatchedCohomology.CentralDoubleCosets
import Gln.Reciprocity.RegularWeight.ClassFieldTheory.RayClassCharacters.Statements

open scoped Classical
set_option linter.unusedVariables false

noncomputable section
namespace IntegralDuality
open Classicality

theorem central_element_acts_through_ring_element : Classicality.T.CentralElementsAction := by
  intro L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp hm hG hJ hA hη hl n γ lst a b hlst hk
  refine ⟨⟨_, IntegralDuality.TranslationActionCentral.cen_mem n lst a b⟩, rfl, fun X v => ?_⟩
  refine IntegralDuality.TranslationActionCentral.norm_fix Pk.hD n _ _ X (fun y => ?_) v
  refine IntegralDuality.TranslationActionCentral.quo_fix _ _ _ (Pk.hE.F n) _ _ X (fun x => ?_) y
  exact IntegralDuality.DiagonalCentralTranslation.cen_C Pk.hC hG hm n γ lst a b hlst hk X x

end IntegralDuality

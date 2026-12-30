import Gln.Results.AllFields.Purity.Constituents
import Gln.Results.AllFields.Purity.ArithmeticCriterion
import Gln.Results.AllFields.Purity.UnramifiedPlaces
import Gln.Results.AllFields.Purity.MixedWeights

set_option autoImplicit false

theorem MainClauses.ArithmeticGeometry.Purity.result : MainClauses.ArithmeticGeometry.Purity.Result :=
  have c := st_criterion st_semisimplify st_piece
  ⟨fun F _ _ => ⟨c F, st_unramified st_semisimplify st_arithmetic st_piece F⟩,
    fun a ε rec L F _ _ => ⟨st_pure a ε rec L F, st_systems c st_pure a ε rec L F, st_pieces st_piece st_pure a ε rec L F⟩⟩

import Gln.Results.AllFields.Descent.CuspFormsAlongModels
import Gln.Results.AllFields.Descent.BaseChangeInduction
import Gln.Results.AllFields.Descent.GaloisTheory
import Gln.Results.AllFields.Descent.GaloisArtinRepresentations
import Gln.Results.AllFields.Descent.TrivialBaseChange
import Gln.Results.AllFields.Descent.Descent
import Gln.Results.AllFields.Descent.ArtinType
import Gln.Results.AllFields.Descent.FontaineMazur
import Gln.Results.AllFields.Descent.PlacesAwayFromEll
import Gln.Results.AllFields.Descent.PlacesAboveEll
import Gln.Results.AllFields.Descent.WeightMonodromy

set_option autoImplicit false

theorem MainClauses.ArithmeticGeometry.DescentOverNumberFields.result : MainClauses.ArithmeticGeometry.DescentOverNumberFields.Result :=
  glue st_along st_sums st_moves st_fields st_gal st_trivial st_descent st_artin st_fontaineMazur st_away st_above st_weight

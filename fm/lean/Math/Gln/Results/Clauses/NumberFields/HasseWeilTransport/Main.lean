import Gln.Results.Clauses.NumberFields.HasseWeilTransport.VarietiesSatoTate
import Gln.Results.Clauses.NumberFields.HasseWeilTransport.GaloisRepresentations
import Gln.Results.Clauses.NumberFields.HasseWeilTransport.Factors
import Gln.Results.Clauses.NumberFields.HasseWeilTransport.Varieties
import Gln.Results.Clauses.NumberFields.ReciprocityModels.Main
import Gln.Results.Clauses.LFunctions.Growth.Main
import Gln.Results.Clauses.LFunctions.Growth.SelbergMain

set_option autoImplicit false

namespace MainClauses.ArithmeticGeometry.Field

theorem inputs : HasseWeilTransportHypotheses := ⟨modelsAdic, Growth.result, Growth.selbergClass⟩

theorem result : Result := glue inputs st_galois st_factors st_geometry

end MainClauses.ArithmeticGeometry.Field

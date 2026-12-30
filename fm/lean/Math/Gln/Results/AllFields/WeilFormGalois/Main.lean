import Gln.Results.AllFields.WeilFormLifts.Main
import Gln.Results.AllFields.WeilFormGalois.AdicCharacters
import Gln.Results.AllFields.WeilFormGalois.WeilGroupKernel
import Gln.Results.AllFields.WeilFormGalois.AdicRealisation
import Gln.Results.AllFields.WeilFormGalois.ReciprocityFunctoriality

set_option autoImplicit false

namespace SectionsAndComplements.Close.Gr

theorem resultAdic : ResultAdic := adic_of result s_alg s_dense (s_realise places s_alg s_adic s_kernel)

end SectionsAndComplements.Close.Gr

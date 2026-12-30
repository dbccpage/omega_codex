import Gln.Results.AllFields.LanglandsGroupUniqueness.Splittings
import Gln.Results.AllFields.LanglandsGroupUniqueness.CompactFactorIsogeny
import Gln.Results.AllFields.LanglandsGroupUniqueness.Quotient
import Gln.Results.AllFields.LanglandsGroupUniqueness.FrobeniusClassesCriterion
import Gln.Results.AllFields.LanglandsGroupUniqueness.MapsToWeilGroup

set_option autoImplicit false

namespace SectionsAndComplements.Close.Gr
open Two

theorem uniqueness : Uniqueness := uniqueness_of s_split s_isogenous (s_maps s_quotient frobeniusClasses_criterion)

end SectionsAndComplements.Close.Gr

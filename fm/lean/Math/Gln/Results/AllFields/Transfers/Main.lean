import Gln.Results.AllFields.Transfers.LawsOfLifts
import Gln.Results.AllFields.Transfers.TwistedTransfers
import Gln.Results.AllFields.LGroups.GeometricSemisimplification
import Gln.Results.AllFields.LGroups.Forms
import Gln.Results.AllFields.WeilFormLifts.Main

set_option autoImplicit false

theorem SectionsAndComplements.Close.Gq.result : Result ∧ More ∧ OtherForms := ⟨laws, more_of (a_twisted laws) (a_geometrics laws), otherForms Gr.result laws⟩

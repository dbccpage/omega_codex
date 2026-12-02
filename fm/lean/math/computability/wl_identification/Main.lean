import computability.wl_identification.Hardness

namespace OAI

namespace WLIdentification

theorem main : EXPTIMEComplete dimensionLanguage :=
  ⟨dimensionLanguage_inEXPTIME, dimensionLanguage_hard⟩

end WLIdentification

end OAI

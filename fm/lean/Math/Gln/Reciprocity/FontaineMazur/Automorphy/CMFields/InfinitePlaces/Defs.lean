import Gln.Reciprocity.FontaineMazur.Automorphy.HasseWeil.SerreGammaFactor.HodgeTate.Main

namespace FontaineMazurTheory.Automorphy.CMFields

set_option synthInstance.maxHeartbeats 400000 in
abbrev HasDeRhamCoefficients {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] {ℓ r : ℕ} [Fact ℓ.Prime] (ρ : Gal(Ω/F) →* GL (Fin r) (PadicAlgCl ℓ)) : Prop :=
  DeRham.Kummer.CoefficientsIn (ℓ := ℓ) ⊤ ρ

end FontaineMazurTheory.Automorphy.CMFields

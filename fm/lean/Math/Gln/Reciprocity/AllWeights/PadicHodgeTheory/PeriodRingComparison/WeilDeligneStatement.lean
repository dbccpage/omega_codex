import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.PlacesOverEll.Statement
import Gln.Reciprocity.FontaineMazur.DeRham.Statement
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.TransportToPlaces

open NumberField IsDedekindDomain FontaineMazurTheory.Automorphy.CMFields

noncomputable section

namespace ReciprocityAllWeights.LocalGlobalCompatibility

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ r : ℕ} [Fact ℓ.Prime] (R : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ)) (e : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ)

def localRep : PadicHodge.LRep ℓ r := fun g => Function.extend (AlgEquiv.restrictScalars ℚ) R 1 (PadicHodge.res e g)

def IsFontaineWeilDeligneAt {P : Ideal CharactersWithLocalConditions.Zb} (V : WeilDeligneTheory.WeilDeligneRep₂ F P (PadicAlgCl ℓ) r) : Prop :=
  PadicHodge.IsWeilDeligneRepOf ((CharactersWithLocalConditions.Gal F).comap (PadicHodge.res e)) (localRep R e) (fun g => WeilDeligneTheory.subgroupExtendByZero₃ (fun w => V.ρ w) (PadicHodge.res e g)) V.N

def WeilDeligneDefinitionsAgree : Prop :=
  ∀ (F : CharactersWithLocalConditions.Fld) [NumberField F] (i : CharactersWithLocalConditions.Qb ≃ₐ[F] AlgebraicClosure F) (ℓ : ℕ) [Fact ℓ.Prime] (r : ℕ)
    (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)), Continuous ρ → FontaineMazurTheory.IsDeRham ρ →
    ∀ (v : HeightOneSpectrum (𝓞 F)) (e : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ), PadicHodge.Ind e (WeilDeligneTheory.ptV F v).P → ∀ V : WeilDeligneTheory.WeilDeligneRep₂ F (WeilDeligneTheory.ptV F v).P (PadicAlgCl ℓ) r,
      IsFontaine (WeilDeligneTheory.ptV F v) (matrixOf (ρ.comp i.autCongr.toMonoidHom)) V ↔ IsFontaineWeilDeligneAt (ρ.comp i.autCongr.toMonoidHom) e V

end ReciprocityAllWeights.LocalGlobalCompatibility

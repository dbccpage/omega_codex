import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.FinitePlaces.Statement
import Gln.Reciprocity.FontaineMazur.Local.Parameters.AtEll.Statement

noncomputable section

open PeriodRingTheory NumberField Matrix FontaineMazurTheory.Local FontaineMazurTheory.Local.Parameters.AtEll

namespace FontaineMazurTheory.Automorphy.CMFields

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ r : ℕ} [Fact ℓ.Prime]

structure IsFontaineWith {x : WeilDeligneTheory.Pt} (R : CharactersWithLocalConditions.G → Matrix (Fin r) (Fin r) (PadicAlgCl ℓ)) (V : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P (PadicAlgCl ℓ) r)
    (e : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ) (H : OpenSubgroup (GalK ℚ_[ℓ])) (ι : PeriodRing ℓ → PadicAlgCl ℓ)
    (b : (Fin r → PadicAlgCl ℓ) →ₗ[PadicAlgCl ℓ] Fin r → PeriodRing ℓ) : Prop where
  mem_iff : ∀ z : CharactersWithLocalConditions.Zb, z ∈ x.P ↔ ‖e z‖ < 1
  le : ∀ g ∈ H, Periods.restrict e g ∈ CharactersWithLocalConditions.Gal x.k
  injective : Function.Injective b
  range_eq : LinearMap.range b = weilDeligne (fun g => R (Periods.restrict e g)) H.toSubgroup ι
  monodromy_eq : ∀ y, monodromy ℓ (Fin r) (b y) = b (V.N *ᵥ y)
  action_eq : ∀ (φ : x.W) (g : GalK ℚ_[ℓ]) (j : ℕ), Periods.restrict e g = φ → (∀ z : CharactersWithLocalConditions.Zb, φ.val⁻¹ • z - z ^ ℓ ^ j ∈ x.P) →
    ∀ y, weilAction (fun g => R (Periods.restrict e g)) j g (b y) = b (V.ρ φ *ᵥ y)

def IsFontaine (x : WeilDeligneTheory.Pt) (R : CharactersWithLocalConditions.G → Matrix (Fin r) (Fin r) (PadicAlgCl ℓ)) (V : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P (PadicAlgCl ℓ) r) : Prop :=
  ∃ e H ι b, IsFontaineWith R V e H ι b

def MatchesAbove (σ : PadicAlgCl ℓ →+* ℂ) (ρ : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ)) (w : ℕ) {x : WeilDeligneTheory.Pt} (φ : WeilDeligneTheory.Par x) : Prop :=
  (∃ V, IsFontaine x (matrixOf ρ) V) ∧ ∀ V, IsFontaine x (matrixOf ρ) V → IsParameterOf σ w φ V

end FontaineMazurTheory.Automorphy.CMFields

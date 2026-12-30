import Gln.Results.AllFields.WeilFormLifts.Defs

set_option autoImplicit false

open NumberField Filter Matrix

noncomputable section
namespace SectionsAndComplements.Close.Gr
open MainClauses.ArithmeticGeometry FunctorialLifts
open CharactersWithLocalConditions (Qb)
open RamanujanSelberg (Pl)
open AutomorphicRepresentation (Fam)
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate)

variable (a : LocalCorrespondence.ArtinMapFamily) (rec : LocalCorrespondence.Rec) {𝒲 : Candidate} {F : Type} [Field F] [NumberField F] {J : Qb ≃+* AlgebraicClosure F} {s : ℕ} {E : Fin s → Type} [∀ i, Field (E i)] [∀ i, Algebra F (E i)]
  {n : Fin s → ℕ} {m ℓ : ℕ} [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ) (r : Form 𝒲 J E n →* GL (Fin m) ℂ)

structure IsRealisation (R : LGroup (PadicAlgCl ℓ) F E n →* GL (Fin m) (PadicAlgCl ℓ)) : Prop where
  semisimple : IsSemisimple R
  cont : Continuous fun g => R ⟨1, g⟩
  charpoly : ∀ᶠ v : Pl F in cofinite, ∀ c μ w b, IsOver v c → IsFinMap a v c μ →
    ((R ⟨b, gal (μ w)⟩).val.map ι).charpoly = (r ⟨fun i t => GeneralLinearGroup.map ι.toRingHom (b i t), μ w⟩).val.charpoly

variable (F) in
def HomologicalMotiveRealisations : Prop := ∀ 𝒲 : Candidate, 𝒲.IsWeil → ∀ (J : Qb ≃+* AlgebraicClosure F) (s : ℕ) (E : Fin s → Type) [∀ i, Field (E i)] [∀ i, NumberField (E i)] [∀ i, Algebra F (E i)] (n : Fin s → ℕ)
  (m ℓ : ℕ) [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ),
  (∀ r : Form 𝒲 J E n →* GL (Fin m) ℂ, IsRep r → HasTypeA₀ r → (∃ R, IsRealisation a ι r R) ∧ ∀ R, IsRealisation a ι r R → (∀ R', IsRealisation a ι r R' ↔ ∃ T, ∀ b, R' b = T * R b * T⁻¹) ∧
    ∀ (ψ : ∀ i, Fam (E i) (n i)) j ρ χ, IsAttached ψ rec j ι ρ → (Corresponds rec ι (R.comp ρ.1) χ ↔ IsLiftW r a ψ χ)) ∧
  ∀ r : LGroup ℂ F E n →* GL (Fin m) ℂ, IsHolomorphic r →
    IsRealisation a ι (r.comp galois : Form 𝒲 J E n →* _) ((GeneralLinearGroup.map ι.symm.toRingHom).comp (r.comp (toComplex ι.toRingHom)))

def ResultAdic : Prop := ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → ∀ (F : Type) [Field F] [NumberField F], HomologicalMotiveRealisations a rec F

end SectionsAndComplements.Close.Gr

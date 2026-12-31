import Gln.Results.AllFields.LHomomorphisms.TransferDefs

set_option autoImplicit false

open NumberField Filter Matrix

noncomputable section
namespace SectionsAndComplements.Close.Gq
open MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.Model FunctorialLifts
open RamanujanSelberg (Pl)
open AutomorphicRepresentation (Fam)
open LocalCorrespondence (lf)

section
variable (rec : LocalCorrespondence.Rec) {F : Type} [Field F] {s s' : ℕ} {E : Fin s → Type} {E' : Fin s' → Type} [∀ i, Field (E i)] [∀ i, Algebra F (E i)] [∀ j, Field (E' j)] [∀ j, Algebra F (E' j)]
  {n : Fin s → ℕ} {n' : Fin s' → ℕ} (u : LGroup ℂ F E n →* LGroup ℂ F E' n')
def IsScalar (z : Dual ℂ F E fun _ => 1) (a : Dual ℂ F E n) : Prop := ∀ i t, (a i t).val = (z i t).val.det • 1
def IsCentre (c : LGroup ℂ F E (fun _ => 1) →* LGroup ℂ F E' fun _ => 1) : Prop := ∀ b a, IsScalar b.left a → IsScalar (c b).left (u ⟨a, 1⟩).left
variable [NumberField F] [∀ i, NumberField (E i)] [∀ j, NumberField (E' j)] (ψ : ∀ i, Fam (E i) (n i))

def TwistedTransfers : Prop := ((∀ z a, IsScalar z a → ∃ z', IsScalar z' (u ⟨a, 1⟩).left) ↔ ∃ c, IsLHom c ∧ IsCentre u c) ∧
  ∀ c φ (η : ∀ i, Fam (E i) 1) (ξ : ∀ j, Fam (E' j) 1) ψ' φ', IsLHom c → IsCentre u c → IsTransfer u ψ φ → (∀ i, Isobaric rec (η i) .univ ∧ IsTwisted ![η i] 1 (ψ i) (ψ' i)) → IsTransfer c η ξ →
    (IsTransfer u ψ' φ' ↔ ∀ j, IsTwisted ![ξ j] 1 (φ j) (φ' j))

variable {ℓ : ℕ} [Fact ℓ.Prime] (j : ∀ i, AlgebraicClosure (E i) ≃ₐ[F] AlgebraicClosure F) (ι : PadicAlgCl ℓ ≃+* ℂ) (ρ : Admissible (PadicAlgCl ℓ) F E n)
def IsPaired : Prop := ∃ τ, HasEntries j ρ τ ∧ ∀ i, IsPair rec ι (τ i) (ψ i)

structure GeometricRepresentations₂ : Prop where
  automorphic : (∀ m (r : _ →* GL (Fin m) ℂ), IsHolomorphic r → Geometric (composite r ι ρ)) ↔ ∃ ψ, IsPaired rec ψ j ι ρ
  unique (ψ ψ') : IsPaired rec ψ j ι ρ → (IsPaired rec ψ' j ι ρ ↔ ∀ i, (ψ i).Iso (ψ' i))
  semisimple (ψ : ∀ i, Fam (E i) (n i)) : IsPaired rec ψ j ι ρ → (∃ ρ', IsAttached ψ rec j ι ρ') ∧ ∀ ρ' m (r : _ →* GL (Fin m) ℂ), IsAttached ψ rec j ι ρ' → IsHolomorphic r →
    Rest.WeilDeligneOperations₂.IsSemisimplification (composite r ι ρ) (composite r ι ρ')
  satake (ψ : ∀ i, Fam (E i) (n i)) : IsPaired rec ψ j ι ρ → ∀ᶠ v : Pl F in cofinite, ∀ c (w : (lf v).W) g, IsOver v c → (∀ z, c (g z) = w.1.1 (c z)) →
    (LocalCorrespondence.LF.deg w = 0 → (ρ.1 g).left = 1) ∧ (LocalCorrespondence.LF.deg w = -1 → IsSatake ψ v c (toComplex ι.toRingHom (ρ.1 g)))
  lift (ψ m) (r : _ →* GL (Fin m) ℂ) (χ) : IsPaired rec ψ j ι ρ → IsHolomorphic r → (IsPair rec ι (composite r ι ρ) χ ↔ IsFunctorialLift r ψ χ)
  transfer (ψ : ∀ i, Fam (E i) (n i)) : IsPaired rec ψ j ι ρ → Over F fun E' _ _ _ n' => ∀ u : _ →* LGroup ℂ F E' n', IsLHom u → ∃ ρ' : Admissible (PadicAlgCl ℓ) F E' n',
    (∀ g, toComplex ι.toRingHom (ρ'.1 g) = u (toComplex ι.toRingHom (ρ.1 g))) ∧ ∀ j' φ, IsPaired rec φ j' ι ρ' ↔ IsTransfer u ψ φ
end

def More : Prop := ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → ∀ (F : Type) [Field F] [NumberField F], Over F fun E _ _ _ n =>
  (∀ ψ : ∀ i, Fam (E i) (n i), (∀ i, Isobaric rec (ψ i) .univ) → Over F fun E' _ _ _ n' => ∀ u : _ →* LGroup ℂ F E' n', IsLHom u → TwistedTransfers rec u ψ) ∧
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] j (ι : PadicAlgCl ℓ ≃+* ℂ) (ρ : Admissible _ F E n), GeometricRepresentations₂ rec j ι ρ

end SectionsAndComplements.Close.Gq

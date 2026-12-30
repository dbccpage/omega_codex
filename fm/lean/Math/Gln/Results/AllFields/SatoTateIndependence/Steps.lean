import Gln.Results.AllFields.SatoTateIndependence.Statement
import Gln.Results.Clauses.GaloisRepresentations.SatoTateGroups.Assembly
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTateUniqueness.ImageComparison

set_option autoImplicit false

noncomputable section

open NumberField Filter Function
open GeneralLinearForms.MainStatements₂ (unitaryMatrixEigenvalues)
open GeneralLinearForms.Unique (Cpt Alike Same Generic CentralIsogenyKernel CircleCharacters Good ann IdentityComponentCentre₂ Der Hilbert)

namespace SectionsAndComplements.Close.Gr.Two
open LocalLanglandsTheory MainClauses.ArithmeticGeometry
open CharactersWithLocalConditions (Fld)
open Lift (U)
open Transfer (Grp)
open Joint (image toImage)
open Name (IsRigid down)

structure Sys (ι : Type) (Γ : Cpt) : Type 1 where
  D : Datum
  k : Fld
  Fr : ι → Grp D k → Prop
  γ : Grp D k →ₜ* Γ

section
variable {ι : Type} {Γ : Cpt} (X Y : Sys ι Γ)
abbrev Sys.Z : Type := Grp X.D X.k
def HasSameFrobeniusEigenvalues {d : ℕ} (r : X.Z →ₜ* U d) (r' : Y.Z →ₜ* U d) : Prop := ∀ᶠ v in cofinite, ∀ u u', X.Fr v u → Y.Fr v u' → unitaryMatrixEigenvalues (r u) = unitaryMatrixEigenvalues (r' u')
structure IsSys : Prop where
  ex (v) : ∃ u, X.Fr v u
  dense (d) (r : X.Z →ₜ* U d) (O : Set (U d)) (z) : IsOpen O → r z ∈ O → ∃ᶠ v in cofinite, ∃ u y, X.Fr v u ∧ r (y * u * y⁻¹) ∈ O
  onto : Surjective X.γ
  finite (d) (r : X.Z →ₜ* U d) : (Set.range r).Finite → ∃ a : Γ →ₜ* U d, r = a.comp X.γ
structure IsPair : Prop where
  left : IsSys X
  right : IsSys Y
  forth (d) (r : X.Z →ₜ* U d) : ∃ r', HasSameFrobeniusEigenvalues X Y r r'
  back (d) (r' : Y.Z →ₜ* U d) : ∃ r, HasSameFrobeniusEigenvalues X Y r r'
  gal (d) (a : Γ →ₜ* U d) : HasSameFrobeniusEigenvalues X Y (a.comp X.γ) (a.comp Y.γ)

variable {H H' : Cpt} (φ : X.Z →ₜ* H) (φ' : Y.Z →ₜ* H')
def Cls {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (φ : X.Z →ₜ* H) (v : ι) (u : image φ) : Prop := ∃ z, X.Fr v z ∧ IsConj (toImage φ z) u
def Matched : Prop := ∃ (I : Type) (d : I → ℕ) (j : ∀ i, H →ₜ* U (d i)) (j' : ∀ i, H' →ₜ* U (d i)), (∀ h, (∀ i, j i h = 1) → h = 1) ∧ (∀ h, (∀ i, j' i h = 1) → h = 1) ∧
  ∀ i, HasSameFrobeniusEigenvalues X Y ((j i).comp φ) ((j' i).comp φ')
def Conj {d : ℕ} (ρ : X.Z →ₜ* U d) (ρ' : Y.Z →ₜ* U d) : Prop := ∃ B : U d, (∀ x g, (x, g) ∈ image (ρ.prod X.γ) ↔ (B * x * B⁻¹, g) ∈ image (ρ'.prod Y.γ)) ∧
  ∀ᶠ v in cofinite, ∀ u u', X.Fr v u → Y.Fr v u' → ∃ y ∈ image ρ', B * ρ u * B⁻¹ = y * ρ' u' * y⁻¹
end

def Abelian (G : Cpt) : Prop := (∀ [(IdentityComponentCentre₂ G).Normal], ∃ X : Subgroup (CircleCharacters (IdentityComponentCentre₂ G)), Good X ∧ ann X = IdentityComponentCentre₂ G ⊓ Der G) ∧ Hilbert G
def Splits {Z : Type} [Group Z] [TopologicalSpace Z] {G : Cpt} (p : Z →ₜ* G) : Prop :=
  (∃ s : G →ₜ* Z, ∀ g, p (s g) = g) ∧ p.toMonoidHom.ker ≤ Subgroup.center Z ∧ IsPreconnected (p.toMonoidHom.ker : Set Z)

def St_alike : Prop := ∀ (ι : Type) (Γ : Cpt) (X Y : Sys ι Γ) (H H' : Cpt) (φ : X.Z →ₜ* H) (φ' : Y.Z →ₜ* H'), IsPair X Y → Matched X Y φ φ' → Alike (Cls X φ) (Cls Y φ') ∧
  ∀ d (r : image φ →ₜ* U d), ∃ r' : image φ' →ₜ* U d, HasSameFrobeniusEigenvalues X Y (r.comp (toImage φ)) (r'.comp (toImage φ'))
def St_same : Prop := ∀ (ι : Type) (Γ : Cpt) (X Y : Sys ι Γ) (H H' : Cpt) (φ : X.Z →ₜ* H) (φ' : Y.Z →ₜ* H'), Generic Γ → IsPair X Y → Matched X Y φ φ' →
  Same (Cls X (φ.prod X.γ)) (Cls Y (φ'.prod Y.γ)) (down _) (down _)
def St_line : Prop := ∀ (G G₀ : Cpt) (p : G →ₜ* G₀), Splits p → Abelian G₀ → Abelian G
def ExistsCompactGroupOverGalois : Prop := ∃ D : Datum, D.IsLanglands ∧ ∀ (k : Fld) [NumberField k], ∃ (G : Cpt) (p : Grp D k →ₜ* G), Splits p ∧ Abelian G
def St_rigid : Prop := ∀ (ι : Type) (Γ : Cpt) (W X Y : Sys ι Γ) (G : Cpt) (p : W.Z →ₜ* G) d (ρ : X.Z →ₜ* U d) (ρ' : Y.Z →ₜ* U d), Generic Γ → IsPair W X → IsPair W Y → Splits p → Abelian G →
  HasSameFrobeniusEigenvalues X Y ρ ρ' → IsRigid (image ρ) → Conj X Y ρ ρ'

section
variable (F : Type) [Field F] [NumberField F] [CompactSpace Gal(AlgebraicClosure F/F)] [T2Space Gal(AlgebraicClosure F/F)] [SecondCountableTopology Gal(AlgebraicClosure F/F)]
abbrev AuxiliaryCompactGroup : Cpt := ⟨Gal(AlgebraicClosure F/F)⟩
variable {F} {D : Datum} {k : Fld} [NumberField k] (σ : k ≃+* F)
abbrev sys (γ : Grp D k →ₜ* AuxiliaryCompactGroup F) : Sys (RamanujanSelberg.Pl F) (AuxiliaryCompactGroup F) := ⟨D, k, Gb.IsFrobenius σ, γ⟩
def Along (θ : Gal(Qb/k) ≃* Gal(AlgebraicClosure F/F)) (γ : Grp D k →ₜ* AuxiliaryCompactGroup F) : Prop := Field.IsChart σ θ ∧ ∀ z, γ z = θ (k.fixingSubgroupEquiv ⟨D.gal z, z.2⟩)
end

def ForPairs (P : ∀ {F : Type} [Field F] [NumberField F] [CompactSpace Gal(AlgebraicClosure F/F)] [T2Space Gal(AlgebraicClosure F/F)] [SecondCountableTopology Gal(AlgebraicClosure F/F)]
    {D D' : Datum} {k k' : Fld} [NumberField k] [NumberField k'] (_ : k ≃+* F) (_ : k' ≃+* F) (_ : Gal(Qb/k) ≃* Gal(AlgebraicClosure F/F)) (_ : Gal(Qb/k') ≃* Gal(AlgebraicClosure F/F)),
    (Grp D k →ₜ* AuxiliaryCompactGroup F) → (Grp D' k' →ₜ* AuxiliaryCompactGroup F) → Prop) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [CompactSpace Gal(AlgebraicClosure F/F)] [T2Space Gal(AlgebraicClosure F/F)] [SecondCountableTopology Gal(AlgebraicClosure F/F)]
    (D D' : Datum) (k k' : Fld) [NumberField k] [NumberField k'] (σ : k ≃+* F) (σ' : k' ≃+* F) θ θ' (γ : Grp D k →ₜ* AuxiliaryCompactGroup F) (γ' : Grp D' k' →ₜ* AuxiliaryCompactGroup F),
    D.IsLanglands → D'.IsLanglands → Along σ θ γ → Along σ' θ' γ' → P σ σ' θ θ' γ γ'

def St_generic : Prop := ∀ (F : Type) [Field F] [NumberField F], ∃ (_ : CompactSpace Gal(AlgebraicClosure F/F)) (_ : T2Space Gal(AlgebraicClosure F/F))
  (_ : SecondCountableTopology Gal(AlgebraicClosure F/F)), Generic (AuxiliaryCompactGroup F) ∧ ∀ (D : Datum) (k : Fld) [NumberField k] (σ : k ≃+* F) θ, Field.IsChart σ θ → ∃ γ : Grp D k →ₜ* AuxiliaryCompactGroup F, Along σ θ γ
def St_system : Prop := ForPairs fun σ σ' _ _ γ γ' => IsPair (sys σ γ) (sys σ' γ') ∧ ∀ n ψ (ρ : Param.Rep _ _ n) ρ', Gb.IsParameter σ ψ ρ → (Gb.IsParameter σ' ψ ρ' ↔ HasSameFrobeniusEigenvalues (sys σ γ) (sys σ' γ') ρ ρ')
def St_agree : Prop := ForPairs fun σ σ' θ θ' γ γ' => ∀ (H : Cpt) (I : Type) [Fintype I] (n : I → ℕ) (p : ∀ i, H →ₜ* U (n i)) (φ : _ →ₜ* H) (φ' : _ →ₜ* H), (Bijective fun h i => p i h) →
  (∀ i, HasSameFrobeniusEigenvalues (sys σ γ) (sys σ' γ') ((p i).comp φ) ((p i).comp φ')) →
  ∃ L q q' e, Agree σ σ' θ θ' φ φ' (∃ (N : ℕ) (j : H →ₜ* U N), Injective j ∧ Conj (sys σ γ) (sys σ' γ') (j.comp φ) (j.comp φ')) L q q' e

end SectionsAndComplements.Close.Gr.Two

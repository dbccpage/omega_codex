import Gln.Results.AllFields.LHomomorphisms.TransferDefs
import Gln.Results.AllFields.WeilFormLifts.GlobalParameterDefs

set_option autoImplicit false

open NumberField Matrix

noncomputable section
namespace SectionsAndComplements.Close.Gq
open MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.Model FunctorialLifts
open Gr (IsGlobal IsParameter)
open CharactersWithLocalConditions (Fld Qb)
open AutomorphicRepresentation (Fam)
open Transfer (Grp)

section
variable {F : Type} [Field F] {s m : ℕ} (E : Fin s → Type) [∀ i, Field (E i)] [∀ i, Algebra F (E i)] (n : Fin s → ℕ) {H : Type} [Group H] [TopologicalSpace H] (p : H →* Γ F)
abbrev Form : Type := Dual ℂ F E n ⋊[(permute ℂ F E n).comp p] H
def compactForm : Subgroup (Form E n p) := (compact F E n).comap (SemidirectProduct.map (.id _) p fun _ => rfl)
variable {E n p}
def IsUnitaryRep (r : Form E n p →* GL (Fin m) ℂ) : Prop := (Continuous fun b : Dual ℂ F E n × H => r ⟨b.1, b.2⟩) ∧
  (∀ x y, ∃ f : (∀ i, Emb F (E i) → Fin (n i) → Fin (n i) → ℂ) → ℂ, ∀ b : Dual ℂ F E n, DifferentiableAt ℂ f (fun i t => (b i t).val) ∧ (r ⟨b, 1⟩).val x y = f fun i t => (b i t).val) ∧
  ∀ b ∈ compactForm E n p, (r b).val ∈ unitaryGroup (Fin m) ℂ
end

variable (ε : LocalCorrespondence.EpsilonFactorFunction) (rec : LocalCorrespondence.Rec) (D : LocalLanglandsTheory.Datum) {k : Fld} [NumberField k] {F : Type} [Field F] [NumberField F] (σ : k ≃+* F) (J : Qb ≃+* AlgebraicClosure F)
  {s : ℕ} {E : Fin s → Type} [∀ i, Field (E i)] [∀ i, NumberField (E i)] [∀ i, Algebra F (E i)] {n : Fin s → ℕ} (ψ : ∀ i, Fam (E i) (n i))

structure Forms : Prop where
  global : (∃ φ : Grp D k →* LGroup ℂ F E n, IsGlobal J ψ φ) ∧ ((∀ i, Isobaric rec (ψ i) {0}) ↔ ∃ φ : Grp D k →* LGroup ℂ F E n, IsGlobal J ψ φ ∧ ∀ z, φ z ∈ compact F E n)
  transfer (φ : Grp D k →* LGroup ℂ F E n) : IsGlobal J ψ φ → Over F fun E' _ _ _ n' => ∀ (u : _ →* LGroup ℂ F E' n') ψ', IsLHom u → (IsTransfer u ψ ψ' ↔ IsGlobal J ψ' (u.comp φ))
  trick (H : Type) [Group H] [TopologicalSpace H] (p : H →* Γ F) (m) (r₀ : compactForm E n p →* unitaryGroup (Fin m) ℂ) :
    (Continuous fun b : {b : Dual ℂ F E n × H // ⟨b.1, b.2⟩ ∈ compactForm E n p} => r₀ ⟨_, b.2⟩) → ∃! r : Form E n p →* GL (Fin m) ℂ, IsUnitaryRep r ∧ ∀ b, (r b.1).val = r₀ b
  lift (H : Type) [Group H] [TopologicalSpace H] (p : H →* Γ F) (w : Grp D k →* H) (m) (r : Form E n p →* GL (Fin m) ℂ) : Continuous w → (∀ z y, p (w z) (J y) = J (D.gal z y)) → IsUnitaryRep r →
    ∃ χ : Fam F m, Isobaric rec χ .univ ∧ ((∀ i, Isobaric rec (ψ i) {0}) → Isobaric rec χ {0} ∧ ∃ T, HasPoles ε χ T) ∧ ∀ φ : Grp D k →* LGroup ℂ F E n, IsGlobal J ψ φ →
      ∃ ρ : Grp D k →* GL (Fin m) ℂ, (∀ z, ρ z = r ⟨(φ z).left, w z⟩) ∧ (∀ χ', IsParameter σ ρ χ' ↔ χ.Iso χ') ∧ (IsIrreducible ρ ↔ ∃ π : AutomorphicRepresentation.Rep F m, π.Cuspidal ∧ π.Rec rec χ)

def OtherForms : Prop := ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → ∀ D : LocalLanglandsTheory.Datum, D.IsLanglands → GeneralLinearForms.Langlands.Compact D → ∀ (F : Type) [Field F] [NumberField F] (k : Fld) [NumberField k] (σ : k ≃+* F) J, Gr.Lies σ J →
  Over F fun E _ _ _ n => ∀ ψ : ∀ i, Fam (E i) (n i), (∀ i, Isobaric rec (ψ i) .univ) → Forms ε rec D σ J ψ

end SectionsAndComplements.Close.Gq

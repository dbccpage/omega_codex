import Gln.Results.AllFields.WeilFormLifts.Defs
import Gln.Results.AllFields.WeilFormLifts.GlobalParameterDefs
import Gln.Results.AllFields.Lifts.Statement
import Gln.Results.AllFields.SatoTate.GrandRiemannStatement

set_option autoImplicit false

open NumberField Filter Matrix Complex
open scoped Classical

noncomputable section
namespace SectionsAndComplements.Close.Gr
open MainClauses.ArithmeticGeometry FunctorialLifts
open Model (Has Isobaric Geometric)
open CharactersWithLocalConditions (Fld Qb)
open RamanujanSelberg (Pl)
open AutomorphicRepresentation (Fam Rep)
open LocalLanglandsTheory (Datum)
open Transfer (Grp)
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate IdeleClass)
open GeneralLinearForms.Langlands (Compact)
open WeilForm (IsTied)
open Gb (HasExponents)

variable (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (rec : LocalCorrespondence.Rec) (𝒲 : Candidate) {F : Type} [Field F] [NumberField F] (J : Qb ≃+* AlgebraicClosure F)

structure Places : Prop where
  onto : Function.Surjective (gal : Weil 𝒲 J → _)
  norm : Continuous (logNorm : Weil 𝒲 J → ℝ) ∧ ∀ w w' : Weil 𝒲 J, logNorm (w * w') = logNorm w + logNorm w'
  fin (v c) : IsOver v c → (∃ μ : _ →* Weil 𝒲 J, IsFinMap a v c μ) ∧ ∀ μ : _ →* Weil 𝒲 J, IsFinMap a v c μ → ∀ w (z : ℂ), exp (z * logNorm (μ w)) = LocalCorrespondence.LF.nrm z w
  inf (θ) : (∃ μ : _ →* Weil 𝒲 J, IsInfMap θ μ) ∧ ∀ μ : _ →* Weil 𝒲 J, IsInfMap θ μ → ∀ w, logNorm (μ w) = 2 * Real.log ‖w.1.val‖
  unique (𝒲' : Candidate) (J' : Qb ≃+* AlgebraicClosure F) : 𝒲'.IsWeil → ∃ Θ : Weil 𝒲 J ≃ₜ* Weil 𝒲' J', ∀ w, gal (Θ w) = gal w ∧
    ∀ (K : Type) [Field K] [NumberField K] [Algebra F K] (t : Emb F K), act (gal w) t = t → artin t (Θ w) = artin t w

def Poles (D : Datum) {k : Fld} [NumberField k] (σ : k ≃+* F) : Prop := (∀ z, ∃! ν : Grp D k → ℂ, IsNorm z ν) ∧ ∀ m (ρ : Grp D k →* GL (Fin m) ℂ) χ, IsParameter σ ρ χ →
  (IsIrreducible ρ ↔ ∃ π : Rep F m, π.Cuspidal ∧ π.Rec rec χ) ∧
  (∃ (c : ℕ) (d : Fin c → ℕ) (π : ∀ j, Rep F (d j)) (y : _) (φ : _) (P : _), χ.IsIsobaricSum rec π y ∧ (∀ j, (π j).Rec rec (φ j)) ∧ NonUnitaryPairs.Mixed ε χ φ y P ∧
    ∀ z ν, IsNorm (-z) ν → (∑ j, P j).count z = multiplicity ρ ν) ∧
  ∀ T (τ : ℝ) ν, Isobaric rec χ {0} → HasPoles ε χ T → IsNorm (-(τ * I)) ν → T.count τ = multiplicity ρ ν

variable {s : ℕ} (E : Fin s → Type) [∀ i, Field (E i)] [∀ i, NumberField (E i)] [∀ i, Algebra F (E i)] (n : Fin s → ℕ)

structure Representations (m : ℕ) : Prop where
  galois (r : LGroup ℂ F E n →* GL (Fin m) ℂ) : IsHolomorphic r → IsRep (r.comp galois : Form 𝒲 J E n →* _) ∧ HasExponent (r.comp galois : Form 𝒲 J E n →* _) 0 ∧ HasTypeA₀ (r.comp galois : Form 𝒲 J E n →* _)
  operations (r : Form 𝒲 J E n →* GL (Fin m) ℂ) : IsRep r → IsRep (dual r) ∧ (IsIrreducible r → ∃ y, HasExponent r y) ∧
    ∀ ξ : IdeleClass F →ₜ* ℂˣ, ∃ r' : Form 𝒲 J E n →* GL (Fin m) ℂ, IsRep r' ∧ ∀ b, (r' b).val = (ξ (artin (Algebra.ofId F _) b.right) : ℂ) • (r b).val
  trick (r₀ : (compact F E n).comap (Gr.galois : Form 𝒲 J E n →* _) →* unitaryGroup (Fin m) ℂ) :
    (Continuous fun b : {b : Dual ℂ F E n × Weil 𝒲 J // ⟨b.1, gal b.2⟩ ∈ compact F E n} => r₀ ⟨⟨b.1.1, b.1.2⟩, b.2⟩) → ∃! r : Form 𝒲 J E n →* GL (Fin m) ℂ, IsRep r ∧ ∀ b, (r b.1).val = r₀ b

section
variable {𝒲 J E n} {m : ℕ} (r : Form 𝒲 J E n →* GL (Fin m) ℂ) (ψ : ∀ i, Fam (E i) (n i)) (χ : Fam F m)
structure IsLFunction : Prop where
  riemann : ∃ (c : ℕ) (d : Fin c → ℕ) (π : ∀ j, Rep F (d j)) (y : _) (φ : _) (P : _), χ.IsIsobaricSum rec π y ∧ Isobaric rec χ (Set.range y) ∧ (∀ j, (π j).Rec rec (φ j)) ∧
    NonUnitaryPairs.Mixed ε χ φ y P ∧ ∀ j z, (P j).count z = if NonUnitaryPairs.IsAbs (π j) z then 1 else 0
  exponents (ξ : ∀ i, Fin (n i) → ℝ) (η : Fin m → ℝ) : (∀ i, HasExponents rec (ψ i) (ξ i)) → HasExponents rec χ η → ∀ b : Form 𝒲 J E n,
    (∀ i t, (b.left i t).val = diagonal fun p => exp (logNorm b.right * ξ i p)) → (r b).val.charpoly.roots.map norm = Finset.univ.val.map fun p => Real.exp (logNorm b.right * η p)
  line : (∀ x : Fin s → ℝ, (∀ i, Isobaric rec (ψ i) {x i}) → IsIrreducible r → ∃ y, Isobaric rec χ {y}) ∧ (∀ y, (∀ i, Isobaric rec (ψ i) {0}) → HasExponent r y → Isobaric rec χ {y}) ∧
    (∀ y, Isobaric rec χ {y} → ∃ P, NonUnitaryPairs.Riemann ε χ {y} P (CompletedLFunctionResults.globalConductorNorm χ ^ (-y))) ∧ (Isobaric rec χ {0} → ∃ T, HasPoles ε χ T)
  contragredient (χ') : CompletedLFunctionResults.IsDualParameterFamily χ χ' ↔ IsLiftW (dual r) a ψ χ'

def IsGaloisSide : Prop := ∀ (ℓ : ℕ) [Fact ℓ.Prime] j (ι : PadicAlgCl ℓ ≃+* ℂ) ρ, IsAttached ψ rec j ι ρ → ((∃ τ, Corresponds rec ι τ χ) ↔ HasTypeA₀ r) ∧ ∀ τ : AdicRepresentation F ℓ m,
  Corresponds rec ι τ χ ↔ Geometric τ ∧ IsSemisimple τ ∧ ∀ᶠ v : Pl F in cofinite, ∀ c μ w, IsOver v c → IsFinMap a v c μ → LocalCorrespondence.LF.deg w = -1 →
    ((τ (gal (μ w))).val.map ι).charpoly = (r ⟨(toComplex ι.toRingHom (ρ.1 (gal (μ w)))).left, μ w⟩).val.charpoly
end

def Lifts : Prop := ∀ ψ : ∀ i, Fam (E i) (n i), (∀ i, Isobaric rec (ψ i) .univ) → Parameters F ψ ∧ ∀ m,
  (∀ r : Form 𝒲 J E n →* GL (Fin m) ℂ, IsRep r → One (IsLiftW r a ψ) ∧ ∀ χ, (IsLiftW r a ψ χ ↔ Isobaric rec χ .univ ∧ ∀ᶠ v in cofinite, IsLiftAt r a ψ χ v) ∧
    (IsLiftW r a ψ χ → IsLFunction a ε rec r ψ χ ∧ IsGaloisSide a rec r ψ χ ∧
      ∀ l (r' : GL (Fin m) ℂ →* GL (Fin l) ℂ) Z, FunctorialOperations.IsAlgebraic r' → IsRep (r'.comp r) ∧ (IsLiftW (r'.comp r) a ψ Z ↔ IsLift r' χ Z))) ∧
  ∀ (r : LGroup ℂ F E n →* GL (Fin m) ℂ) χ, IsLiftW (r.comp galois : Form 𝒲 J E n →* _) a ψ χ ↔ IsFunctorialLift r ψ χ

def Charts : Prop := (∃ C : Chart F E n, C.J = J) ∧ ∀ C : Chart F E n, ∃ e : WeilForm.Weil 𝒲 C.k ≃ₜ* Weil 𝒲 C.J, (∀ w, (e w).1.2 = w ∧ logNorm (e w) = WeilForm.logNorm w) ∧
  ∀ m (r : Form 𝒲 C.J E n →* GL (Fin m) ℂ) ψ A (S : BlockLifts.Splitting C.k A n) χ, IsRep r → (∀ i, Has (C.τ i) (ψ i) (A i)) → (IsLiftW r a ψ χ ↔ ∃ Y, Has C.σ χ Y ∧
    WeilForm.IsLift (fun b : WeilForm.L 𝒲 C.k S.f => (r ⟨(C.Φ (S.β (WeilForm.complexWeilFormToGalois (WeilForm.twist S.x b)))).left, e b.right⟩).val) Y)

def Global (D : Datum) {k : Fld} [NumberField k] (σ : k ≃+* F) : Prop := ∀ ψ : ∀ i, Fam (E i) (n i), (∀ i, Isobaric rec (ψ i) .univ) →
  (∃ φ : Grp D k →* LGroup ℂ F E n, IsGlobal J ψ φ) ∧ ∀ φ : Grp D k →* LGroup ℂ F E n, IsGlobal J ψ φ → (∀ φ', IsGlobal J ψ φ' ↔ IsConjugate φ φ') ∧ ∀ m χ,
    (∀ r : LGroup ℂ F E n →* GL (Fin m) ℂ, IsHolomorphic r → (IsFunctorialLift r ψ χ ↔ IsParameter σ (r.comp φ) χ)) ∧
    ∀ w : Grp D k →* WeilForm.Weil 𝒲 k, IsTied D w → ∃ Φ : Grp D k →* Form 𝒲 J E n, (∀ z, galois (Φ z) = φ z ∧ (Φ z).right.1.2 = w z) ∧ (∀ c, IsNorm c fun z => exp (c * logNorm (Φ z).right)) ∧
      ∀ r : Form 𝒲 J E n →* GL (Fin m) ℂ, IsRep r → (IsLiftW r a ψ χ ↔ IsParameter σ (r.comp Φ) χ)

variable (F) in
def OverField : Prop := (∃ 𝒲 : Candidate, 𝒲.IsWeil) ∧ Nonempty (Qb ≃+* AlgebraicClosure F) ∧ ∀ 𝒲 : Candidate, 𝒲.IsWeil →
  (∃ D : Datum, D.IsLanglands ∧ Compact D ∧ ∀ (k : Fld) [NumberField k], ∃ w : Grp D k →* WeilForm.Weil 𝒲 k, IsTied D w) ∧
  ∀ J : Qb ≃+* AlgebraicClosure F, Places a 𝒲 J ∧ (∃ (k : Fld) (_ : NumberField k) (σ : k ≃+* F), Lies σ J) ∧
    ∀ (s : ℕ) (E : Fin s → Type) [∀ i, Field (E i)] [∀ i, NumberField (E i)] [∀ i, Algebra F (E i)] (n : Fin s → ℕ), (∀ m, Representations 𝒲 J E n m) ∧ Lifts a ε rec 𝒲 J E n ∧ Charts a 𝒲 J E n ∧
      ∀ D : Datum, D.IsLanglands → Compact D → ∀ (k : Fld) [NumberField k] (σ : k ≃+* F), Lies σ J → Poles ε rec D σ ∧ Global a rec 𝒲 J E n D σ

def Result : Prop := ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → ∀ (F : Type) [Field F] [NumberField F], OverField a ε rec F

end SectionsAndComplements.Close.Gr

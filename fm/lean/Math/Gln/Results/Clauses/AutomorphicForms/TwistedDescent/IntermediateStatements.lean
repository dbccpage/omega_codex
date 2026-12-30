import Gln.Results.Clauses.AutomorphicForms.TwistedDescent.Statement
import Gln.Results.Clauses.AutomorphicForms.Transfer.CharacterMultiplicity
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupIsogeny.Steps

set_option autoImplicit false

open NumberField Function

noncomputable section
namespace MainClauses.ArithmeticGeometry.Twist
open AutomorphicRepresentationsGL WeilDeligneTheory LocalLanglandsTheory Transfer
open CharactersWithLocalConditions (Fld Gal GalOver)
open AutomorphicTensorProduct (CF Isob twI)
open BaseChangeAndInduction (cjI)
open Lift (U)
open Global (mat)

def St_split : Prop := ∀ (G : GeneralLinearForms.Unique.Cpt) [TotallyDisconnectedSpace G] (H : Subgroup G) (c : H → H → Circle), GeneralLinearForms.Unique.Hilbert G → IsOpen (H : Set G) → Continuous (uncurry c) →
  (∀ x y z, c x y * c (x * y) z = c y z * c x (y * z)) → ∃ b : H → Circle, Continuous b ∧ ∀ x y, c x y * b (x * y) = b x * b y
def St_clifford : Prop := ∀ (Z Δ : Type) [Group Z] [TopologicalSpace Z] [IsTopologicalGroup Z] [Group Δ] (H M : Subgroup Z) (q : H →* Δ) (n : ℕ) (r : M →* U n), M ≤ H → IsOpen (M : Set Z) →
  Surjective q → (∀ g : H, q g = 1 ↔ g.val ∈ M) → Continuous r → Irred (mat r) → (∀ g ∈ H, ∀ x y : M, y.val = g⁻¹ * x * g → (r y).val.trace = (r x).val.trace) →
  ∃ (c : Δ → Δ → Circle) (R : H → U n), (∀ x, c 1 x = 1 ∧ c x 1 = 1) ∧ (∀ x y z, c x y * c (x * y) z = c y z * c x (y * z)) ∧ Continuous R ∧
    (∀ (x : M) (g : H), g.val = x.val → R g = r x) ∧ ∀ g h, (R g).val * (R h).val = (c (q g) (q h) : ℂ) • (R (g * h)).val
def St_group : Prop := ∀ (Z : Type) [Group Z] [TopologicalSpace Z] [IsTopologicalGroup Z] (γ : Z →* GQ) (k K : Fld) [NumberField k] [NumberField K] (n : ℕ) (r : (Gal K).comap γ →* U n),
  Continuous γ → Surjective γ → GalOver k K → Continuous r → Irred (mat r) →
  (∀ g ∈ (Gal k).comap γ, ∀ x y : (Gal K).comap γ, y.val = g⁻¹ * x * g → (r y).val.trace = (r x).val.trace) →
  ∃ (ν : (Gal K).comap γ →* Circle) (ρ : (Gal k).comap γ →* U n), Continuous ν ∧ IsOfFinOrder ν ∧ (∀ g ∈ (Gal k).comap γ, ∀ x y : (Gal K).comap γ, y.val = g⁻¹ * x * g → ν y = ν x) ∧
    Continuous ρ ∧ ∀ (x : (Gal K).comap γ) (g : (Gal k).comap γ), g.val = x.val → (ρ g).val = (ν x : ℂ) • (r x).val
def IsInvariantCharacter₂ (D : Datum) (k K : Fld) {n : ℕ} (r : D.Z → LocalLanglandsTheory.Mat n) : Prop := ∀ g, D.H (inc k) g → ∀ x, D.H (inc K) x → (r (g⁻¹ * x * g)).trace = (r x).trace
def St_invariant : Prop := ∀ D : Datum, D.IsLanglands → ForAll fun k K _ _ h => GalOver k K → ∀ (B : Isob K) n (r : D.Z → LocalLanglandsTheory.Mat n), IsAttachedParameter B D r →
  (∀ σ ∈ aut h, cjI σ.toRingEquiv B = B) → IsInvariantCharacter₂ D k K r
def St_fixed : Prop := ∀ D : Datum, D.IsLanglands → ForAll fun k K _ _ h => GalOver k K → ∀ (π : CF K) n (r : D.Z → LocalLanglandsTheory.Mat n), IsAttachedParameter {π} D r →
  IsInvariantCharacter₂ D k K r → ∀ σ ∈ aut h, π.f.cj σ.toRingEquiv = π.f
def St_character : Prop := ∀ D : Datum, D.IsLanglands → ∀ (K : Fld) [NumberField K] (ν : Grp D K →* Circle), Continuous ν → IsOfFinOrder ν →
  ∃ (χ : Hecke K) (t : D.Z → LocalLanglandsTheory.Mat 1), IsOfFinOrder χ.χ ∧ IsAttachedParameter (isobaricOfHecke χ) D t ∧ (∀ x : Grp D K, (t x).trace = ν x) ∧
    ∀ (B : Isob K) n (r r' : D.Z → LocalLanglandsTheory.Mat n), IsAttachedParameter B D r → D.IsRep (inc K) r' → (∀ x : Grp D K, r' x = (ν x : ℂ) • r x) → IsAttachedParameter (twI χ B) D r'
def St_unitary : Prop := ForAll fun k K _ _ h => GalOver k K → ∀ π : CF K, π.f.Unitary → (∀ σ ∈ aut h, π.f.cj σ.toRingEquiv = π.f) →
  ∃ (χ : Hecke K) (τ : CF k), IsOfFinOrder χ.χ ∧ (∀ σ ∈ aut h, χ.cusp.cj σ.toRingEquiv = χ.cusp) ∧ τ.f.Unitary ∧ IsBaseChange h {τ} (twI χ {π})

end MainClauses.ArithmeticGeometry.Twist

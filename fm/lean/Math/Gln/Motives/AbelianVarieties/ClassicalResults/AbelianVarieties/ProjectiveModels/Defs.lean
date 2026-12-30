import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.InAbelianSchemes.Statements
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.ComplexFibresDefs
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.Statements

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Cv
open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian MvPolynomial
open ShtukaTheory.Abelian (Qbar)
open VersalFamily (Framed sp PP IsCoords Univ Data)

attribute [local instance] MvPolynomial.gradedAlgebra

theorem sp_comp {R S T : Type} [CommRing R] [CommRing S] [CommRing T] (ψ : S →+* T) (φ : R →+* S) : sp ψ ≫ sp φ = sp (ψ.comp φ) := by
  rw [← Spec.map_comp]; rfl

variable {g N n k : ℕ} {R : Type} [CommRing R]

def SPt (X : Framed g N R) {S : Type} [CommRing S] (φ : R →+* S) : Type := SchemeHomOver (sp φ) X.f

instance (X : Framed g N R) {S : Type} [CommRing S] (φ : R →+* S) : CommGroup (SPt X φ) :=
  { X.L.pointGroup (sp φ) with mul_comm := fun x y => X.comm (sp φ) x y }

def pre (X : Framed g N R) (j : X.A ⟶ PP R n) (G : Fin k → MvPolynomial (Fin (n + 1)) R) : Pre R n where
  Pt φ := Additive (SPt X φ)
  grp _ := inferInstance
  map ψ φ χ h := AddMonoidHom.mk' (fun P => schemeHomOverComp (sp ψ) (by rw [sp_comp, h]) P)
    fun P Q => X.L.mul_natural _ _ _ _ P Q
  map_id _ P := Subtype.ext (by
    change Spec.map (𝟙 _) ≫ _ = _
    rw [Spec.map_id, Category.id_comp])
  map_comp ψ ψ' _ _ _ _ _ _ P := Subtype.ext (by
    change sp ψ' ≫ sp ψ ≫ _ = sp (ψ'.comp ψ) ≫ _
    rw [← Category.assoc, sp_comp])
  Has {S} _ _ P p := Ideal.span (Set.range p) = ⊤ ∧ ∀ (T : Type) [CommRing T] (ψ : S →+* T), (∃ i, IsUnit (ψ (p i))) →
    IsCoords (sp ψ ≫ P.1 ≫ j) (ψ ∘ p)
  k := k
  G := G

structure Cuts (X : Framed g N R) (j : X.A ⟶ PP R n) (G : Fin k → MvPolynomial (Fin (n + 1)) R) : Prop where
  closed : IsClosedImmersion j
  comp_π : j ≫ ProjSpace.π R n = X.f
  homog (a) : ∃ e, (G a).IsHomogeneous e
  factor (S : Type) [CommRing S] (φ : R →+* S) (y : Spec (.of S) ⟶ PP R n) (p : V n S) : y ≫ ProjSpace.π R n = sp φ →
    IsCoords y p → ((∃ x : Spec (.of S) ⟶ X.A, x ≫ j = y) ↔ ∀ a, eval₂ φ p (G a) = 0)

def WSegre : Prop := ∀ (g N : ℕ) (R : Type) [CommRing R] (X : Framed g N R), ∃ (n : ℕ) (e : Fin (n + 1) ≃ Fin (N + 1) × Fin (N + 1))
  (j : X.A ⟶ PP R n), IsClosedImmersion j ∧ j ≫ ProjSpace.π R n = X.f ∧ ∀ (K : Type) [Field K] (φ : R →+* K) (P : SPt X φ) x x',
    IsCoords (P.1 ≫ X.frame.toProj) x → IsCoords ((P⁻¹).1 ≫ X.frame.toProj) x' → IsCoords (P.1 ≫ j) fun i => x (e i).1 * x' (e i).2

def ClosedSubschemeCutOutByForms : Prop := ∀ (g N n : ℕ) (R : Type) [CommRing R] [IsNoetherianRing R] (X : Framed g N R) (j : X.A ⟶ PP R n),
  IsClosedImmersion j → j ≫ ProjSpace.π R n = X.f → ∃ (k : ℕ) (G : Fin k → MvPolynomial (Fin (n + 1)) R), Cuts X j G

def WModel : Prop := ∀ (g N n k : ℕ) (R : Type) [CommRing R] [IsNoetherianRing R] (X : Framed g N R) (j : X.A ⟶ PP R n)
  (G : Fin k → MvPolynomial (Fin (n + 1)) R), 0 < g → Cuts X j G → (pre X j G).IsModel g

def UniversalFamilyGlobalModel (ℓ : ℕ) [Fact ℓ.Prime] : Prop := ∀ (g : ℕ) (U : Univ g 3) (ζ : ℕ → Qbar) (ε : ℤ) (D : Data ℓ U ζ ε), 0 < g → ε * ε = 1 →
  ∃ k : Link D.family, k.f = 1

def CurvesHead (ℓ : ℕ) [Fact ℓ.Prime] : Prop := ∀ (g : ℕ) (U : Univ g 3) (ζ : ℕ → Qbar) (ε : ℤ) (D : Data ℓ U ζ ε), 0 < g →
  ε * ε = 1 → Curves.HasCurves' D.family

theorem curvesHead_of {ℓ : ℕ} [Fact ℓ.Prime] (h₀ : UniversalFamilyGlobalModel ℓ) (h₁ : LShrink ℓ) (h₂ : LPatch ℓ) : CurvesHead ℓ :=
  fun g U ζ ε D hg hε => let ⟨k, hk⟩ := h₀ g U ζ ε D hg hε; hasCurves'_of h₁ h₂ k hk

end AbelianMotives.ClassicalResults₂.Cv

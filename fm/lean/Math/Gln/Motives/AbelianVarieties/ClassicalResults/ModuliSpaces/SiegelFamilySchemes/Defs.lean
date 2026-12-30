import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.Defs
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.Statements
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.ComplexFibresDefs

noncomputable section
namespace AbelianMotives.ClassicalResults₂.SiegelFamily
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian MvPolynomial
open ShtukaTheory.Abelian (HomologyBasisIndex Qbar Family)
open VersalFamily (Framed sp PP IsCoords Univ Versal Data)

attribute [local instance] MvPolynomial.gradedAlgebra

def vanishingForms {S : Type} [CommRing S] {N : ℕ} {Z : Scheme.{0}} (ι : Z ⟶ PP S N) (e : ℕ) : Set (MvPolynomial (Fin (N + 1)) S) :=
  {F | ∃ hF : F.IsHomogeneous e, ∀ i : Fin (N + 1), ι.app (Proj.basicOpen (homogeneousSubmodule (Fin (N + 1)) S) (X i))
    ((Proj.awayToSection (homogeneousSubmodule (Fin (N + 1)) S) (X i)) (HomogeneousLocalization.mk
      { deg := e
        num := ⟨F, (mem_homogeneousSubmodule e F).mpr hF⟩
        den := ⟨X i ^ e, (mem_homogeneousSubmodule e _).mpr (isHomogeneous_X_pow i e)⟩
        den_mem := ⟨e, rfl⟩ })) = 0}

def pmap {S T : Type} [CommRing S] [CommRing T] (h : S →+* T) (N : ℕ) : PP T N ⟶ PP S N :=
  letI := h.toAlgebra; ProjSpace.map S T N

def origin {g N : ℕ} {S : Type} [CommRing S] (Y : Framed g N S) : Spec (.of S) ⟶ PP S N := (Y.L.one (𝟙 _)).1 ≫ Y.frame.toProj

def IsFib {g N : ℕ} {S T : Type} [CommRing S] [CommRing T] (h : S →+* T) {Z : Scheme.{0}} (ι : Z ⟶ PP S N) (Y : Framed g N T)
    (e : Y.A ⟶ Z) : Prop := IsPullback e Y.f (ι ≫ ProjSpace.π S N) (sp h) ∧ e ≫ ι = Y.frame.toProj ≫ pmap h N

structure GotzmannDegree (g N D : ℕ) : Prop where
  base {S T : Type} [CommRing S] [CommRing T] (h : S →+* T) (Y : Framed g N S) (Y' : Framed g N T) :
    FramedPolarisedAbelianScheme.IsPullback h Y Y' →
    Ideal.span (vanishingForms Y'.frame.toProj D) = (Ideal.span (vanishingForms Y.frame.toProj D)).map (MvPolynomial.map h)
  gen {S : Type} [CommRing S] (Y : Framed g N S) (e : ℕ) (F) : D ≤ e → F.IsHomogeneous e →
    (F ∈ vanishingForms Y.frame.toProj e ↔ F ∈ Ideal.span (vanishingForms Y.frame.toProj D))
  rank {k : Type} [Field k] (Y : Framed g N k) (e : ℕ) : D ≤ e → FreePiece (.span (vanishingForms Y.frame.toProj D)) e ((N + 1) * e ^ g)
  iso {S : Type} [CommRing S] (Y Y' : Framed g N S) : vanishingForms Y.frame.toProj D = vanishingForms Y'.frame.toProj D → origin Y = origin Y' → Y.Iso Y'
  flat {O k : Type} [CommRing O] [Field k] (h : O →+* k) (S : Set (MvPolynomial (Fin (N + 1)) O)) (Y : Framed g N k) :
    (∀ p ∈ S, p.IsHomogeneous D) → FreePiece (.span S) D ((N + 1) * D ^ g) → FreePiece (.span S) (D + 1) ((N + 1) * (D + 1) ^ g) →
    Ideal.span (vanishingForms Y.frame.toProj D) = (Ideal.span S).map (MvPolynomial.map h) →
    ∃ (Z : Scheme.{0}) (ι : Z ⟶ PP O N) (e : Y.A ⟶ Z), IsClosedImmersion ι ∧ Flat (ι ≫ ProjSpace.π O N) ∧
      LocallyOfFinitePresentation (ι ≫ ProjSpace.π O N) ∧ IsFib h ι Y e ∧
      ∀ (n : ℕ) (F), D ≤ n → F.IsHomogeneous n → (F ∈ vanishingForms ι n ↔ F ∈ Ideal.span S)

def HilbertDegreeExists : Prop := ∀ g N : ℕ, ∃ D, 2 ≤ D ∧ GotzmannDegree g N D

def SPoints : Prop :=
  (∀ (S T : Type) [CommRing S] [CommRing T] (N D : ℕ) (Z : Scheme.{0}) (ι : Z ⟶ PP S N) (φ : S →+* T) (y : Spec (.of T) ⟶ PP S N) (P),
    IsClosedImmersion ι → y ≫ ProjSpace.π S N = sp φ → IsCoords y P →
    ((∃ z, z ≫ ι = y) ↔ ∀ e, D ≤ e → ∀ F ∈ vanishingForms ι e, eval₂ φ P F = 0)) ∧
  (∀ (S T O : Type) [CommRing S] [CommRing T] [CommRing O] (N : ℕ) (h : S →+* T) (y : Spec (.of O) ⟶ PP T N) (P),
    IsCoords y P ↔ IsCoords (y ≫ pmap h N) P) ∧
  ∀ (g N e : ℕ) (k : Type) [Field k] [IsAlgClosed k] (Y : Framed g N k) (F : MvPolynomial (Fin (N + 1)) k), F.IsHomogeneous e →
    (∀ y : SchemeHomOver (𝟙 _) Y.f, ∃ P, IsCoords (y.1 ≫ Y.frame.toProj) P ∧ eval P F = 0) → F ∈ vanishingForms Y.frame.toProj e

def AbelianClosedFibreOpenness : Prop := ∀ (g N : ℕ) (O k : Type) [CommRing O] [IsLocalRing O] [Field k] [IsAlgClosed k] (h : O →+* k) (Z : Scheme.{0})
    (ι : Z ⟶ PP O N) (s : Spec (.of O) ⟶ Z) (Y : Framed g N k) (e : Y.A ⟶ Z), Function.Surjective h → IsClosedImmersion ι →
    Flat (ι ≫ ProjSpace.π O N) → LocallyOfFinitePresentation (ι ≫ ProjSpace.π O N) → IsFib h ι Y e →
    s ≫ ι ≫ ProjSpace.π O N = 𝟙 _ → (Y.L.one (𝟙 _)).1 ≫ e = sp h ≫ s →
    ∃ (𝒴 : Framed g N O) (j : 𝒴.A ≅ Z), j.hom ≫ ι = 𝒴.frame.toProj ∧ origin 𝒴 = s ≫ ι ∧
      FramedPolarisedAbelianScheme.IsPullback h 𝒴 Y

def SLocal : Prop := ∀ (S B : Type) [CommRing S] [CommRing B] (N : ℕ) (ψ : S →+* B) (y : Spec (.of B) ⟶ PP S N),
  y ≫ ProjSpace.π S N = sp ψ → (∃ (r : ℕ) (o : Fin r → Fin (N + 1) → B), ∀ (T : Type) [CommRing T] [IsLocalRing T] (φ : B →+* T) (P),
    IsCoords (sp φ ≫ y) P → (∀ j, ∃ c : T, φ ∘ o j = c • P) ∧ ∃ j i, IsUnit (φ (o j i))) ∧
  (IsClosedImmersion y → ∀ (b : B) (i), ∃ (e : ℕ) (G : MvPolynomial (Fin (N + 1)) S), G.IsHomogeneous e ∧
    ∀ (k : Type) [Field k] (φ : B →+* k) (P), IsCoords (sp φ ≫ y) P → φ b * P i ^ e = eval₂ (φ.comp ψ) P G)

section
variable {ℓ : ℕ} [Fact ℓ.Prime] {g d : ℕ} {U : Univ g d} {ζ : ℕ → Qbar} {ε : ℤ} {D : Data ℓ U ζ ε}

structure Link (Φ : Frames D.family d) where
  φ : Pts D.family ≃ (U.R →+* ℂ)
  co (z) : U.co (φ z) = z.1
  pt (z) : AppellHumbert₂.E g → SchemeHomOver (sp (φ z)) U.𝒜.f
  surj (z) : Function.Surjective (pt z)
  add (z v w) : pt z (v + w) = U.𝒜.L.mul _ (pt z v) (pt z w)
  eq_iff (z v w) : pt z v = pt z w ↔ ∃ a, v = w + AppellHumbert₂.lat (Φ.fr z).Ω a
  coords (z w) : IsCoords ((pt z w).1 ≫ U.𝒜.frame.toProj) ((Φ.fr z).θ w)
end

def VersalFamilyInputs : Prop := VersalFamily.LCoords ∧ VersalFamily.AbelianSchemeFibreProperties ∧ VersalFamily.LType ∧ VersalFamily.LInvariant ∧ VersalFamily.LVersal ∧ VersalFamily.LOn

def AllL (p : ∀ {ℓ : ℕ} [Fact ℓ.Prime] {g d : ℕ} {X : Family ℓ g}, Frames X d → Prop) : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (g d : ℕ) (U : Univ g d) (ζ ε) (D : Data ℓ U ζ ε) (Φ : Frames D.family d), Versal U → Link Φ → p Φ

def UniformisationEmbeddingImmersion : Prop := ∀ (ℓ : ℕ) [Fact ℓ.Prime] (g d : ℕ) (U : Univ g d) (ζ ε) (C : VersalFamily.Choice ℓ U ζ ε) (φ : U.R →+* ℂ)
  (θ : AppellHumbert₂.E g → Fin (U.N + 1) → ℂ), Differentiable ℂ θ → (∀ w, IsCoords (C.up φ w ≫ U.𝒜.frame.toProj) (θ w)) →
  ∀ z v (c : ℂ), fderiv ℂ θ z v = c • θ z → v = 0

def SFrames : Prop := ∀ (ℓ : ℕ) [Fact ℓ.Prime] (g d : ℕ) (U : Univ g d) (ζ ε) (D : Data ℓ U ζ ε), 2 ≤ d → ε * ε = 1 →
  ∃ Φ : Frames D.family d, Nonempty (Link Φ)

def SEquations : Prop := AllL fun Φ => Nonempty (Equations Φ)
def SFibres : Prop := AllL fun Φ => Nonempty (Fibres Φ)
def SAdd : Prop := AllL fun Φ => AddClosed Φ
def STorsion : Prop := AllL fun Φ => ∀ N, 0 < N → Nonempty (Torsion Φ N)

theorem model_of (h₁ : SFrames) (h₂ : SEquations) (h₃ : SFibres) (h₄ : SAdd) (h₅ : STorsion) {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {d : ℕ}
    (W : VersalFamily.Witness ℓ d) (hd : 2 ≤ d) (g : ℕ) : Nonempty (Model (W.family g) d) := by
  obtain ⟨Φ, ⟨L⟩⟩ := h₁ ℓ g d _ _ _ (W.D g) hd W.sign
  exact ⟨{ toFrames := Φ
           radical := Ideal.radical_isRadical _
           eqns := (h₂ ℓ g d _ _ _ _ Φ (W.versal g) L).some
           fib := (h₃ ℓ g d _ _ _ _ Φ (W.versal g) L).some
           add := h₄ ℓ g d _ _ _ _ Φ (W.versal g) L
           tor := fun j => (h₅ ℓ g d _ _ _ _ Φ (W.versal g) L _ (pow_pos hℓ.out.pos j)).some }⟩

end AbelianMotives.ClassicalResults₂.SiegelFamily

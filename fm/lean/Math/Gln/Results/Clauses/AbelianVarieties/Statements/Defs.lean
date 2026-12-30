import Mathlib

set_option autoImplicit false

noncomputable section
namespace MainClauses.AbelianCuspForms
open CategoryTheory AlgebraicGeometry MonObj NumberField IsDedekindDomain Filter Matrix Polynomial
open scoped ComplexConjugate Classical

section eigenvalues
variable {F : Type} [Field F] [NumberField F]

variable (F) in
abbrev GaloisGroup := AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F

def HasPolynomial {d : ℕ} {k : Type} [Field k] (r : GaloisGroup F → GL (Fin d) k) (v : HeightOneSpectrum (𝓞 F)) (P : k[X]) : Prop :=
  ∀ 𝔓 : Ideal (𝓞 (AlgebraicClosure F)), 𝔓.IsPrime → 𝔓.LiesOver v.asIdeal → ∀ σ : GaloisGroup F,
    ((∀ x, σ • x - x ∈ 𝔓) → r σ = 1) ∧ ((∀ x, σ • x - x ^ v.asIdeal.absNorm ∈ 𝔓) → (r σ).1.charpoly = P)

variable (α : HeightOneSpectrum (𝓞 F) → Multiset ℂ) (d a : ℕ)

def polynomial (v : HeightOneSpectrum (𝓞 F)) : ℂ[X] := ((α v).map fun z => X - C ((√(v.asIdeal.absNorm : ℝ) : ℂ) ^ a * z)).prod

def IsWeil : Prop := ∃ E : Subfield ℂ, NumberField E ∧ ∀ᶠ v in cofinite, (∀ i, (polynomial α a v).coeff i ∈ E) ∧
  ∀ z ∈ (polynomial α a v).roots, IsIntegral ℤ z ∧ ∀ z' ∈ (minpoly ℚ z).aroots ℂ, ‖z'‖ = √(v.asIdeal.absNorm : ℝ) ^ a

def IsCompatible : Prop := ∃ (E : Subfield ℂ) (P : HeightOneSpectrum (𝓞 F) → E[X]), NumberField E ∧
  (∀ᶠ v in cofinite, (P v).map E.subtype = polynomial α a v) ∧ ∀ (ℓ : ℕ) [Fact ℓ.Prime] (ψ : E →+* PadicAlgCl ℓ),
    ∃ r : GaloisGroup F →ₜ* GL (Fin d) (PadicAlgCl ℓ), ∀ᶠ v in cofinite, HasPolynomial r v ((P v).map ψ)

variable (F) in
abbrev Place := HeightOneSpectrum (𝓞 F)
variable (F) in
abbrev System := Place F → Multiset ℂ
end eigenvalues

structure AbelianVariety (K : Type) [Field K] where
  X : Over (Spec (.of K))
  [grp : GrpObj X]
  [isProper : IsProper X.hom]
  [geomIntegral : GeometricallyIntegral X.hom]
attribute [instance] AbelianVariety.grp AbelianVariety.isProper AbelianVariety.geomIntegral

section geometry
variable {K : Type} [Field K]
abbrev specAlong {R : Type} [CommRing R] (f : K →+* R) : Over (Spec (.of K)) := .mk (Spec.map (CommRingCat.ofHom f))

def AbelianVariety.Simple (A : AbelianVariety K) : Prop := 𝟙 A.X ≠ 1 ∧
  ∀ (B : AbelianVariety K) (f : B.X ⟶ A.X), IsMonHom f → IsClosedImmersion f.left → f = 1 ∨ IsIso f
example (A : AbelianVariety K) : (1 : A.X ⟶ A.X) = CartesianMonoidalCategory.toUnit _ ≫ η := rfl
def AbelianVariety.Centre (A : AbelianVariety K) : Type :=
  {e : A.X ⟶ A.X // IsMonHom e ∧ ∀ f : A.X ⟶ A.X, IsMonHom f → e ≫ f = f ≫ e}
def AbelianVariety.EndRank (A : AbelianVariety K) (N : ℕ) : Prop :=
  ∃ b : Multiplicative (Fin N → ℤ) →* (A.X ⟶ A.X), Function.Injective b ∧ ∀ f, f ∈ Set.range b ↔ IsMonHom f

variable (K) in
structure Pair (k : Type) [Field k] where
  A : AbelianVariety K
  simple : A.Simple
  φ : A.Centre → k
  map_one (e : A.Centre) : e.1 = 𝟙 A.X → φ e = 1
  map_add (a b c : A.Centre) : c.1 = a.1 * b.1 → φ c = φ a + φ b
  map_mul (a b c : A.Centre) : c.1 = a.1 ≫ b.1 → φ c = φ a * φ b

variable {k : Type} [Field k]
def Pair.Isogenous (P P' : Pair K k) : Prop := ∃ f : P.A.X ⟶ P'.A.X, IsMonHom f ∧ IsFinite f.left ∧ Surjective f.left ∧
  ∀ (e : P.A.Centre) (e' : P'.A.Centre), e.1 ≫ f = f ≫ e'.1 → P.φ e = P'.φ e'
def Pair.E (P : Pair K k) : Subfield k := Subfield.closure (Set.range P.φ)
def Pair.toImageField (P : Pair K k) (e : P.A.Centre) : P.E := ⟨P.φ e, Subfield.subset_closure ⟨e, rfl⟩⟩
def Pair.Index (P : Pair K ℂ) (d : ℕ) : Prop := P.A.EndRank (d ^ 2 * Module.finrank ℚ P.E)

def Pair.bar (P : Pair K ℂ) : Pair K ℂ :=
  { P with
    φ := fun e => conj (P.φ e)
    map_one := fun e h => by rw [P.map_one e h, _root_.map_one]
    map_add := fun a b c h => by rw [P.map_add a b c h, _root_.map_add]
    map_mul := fun a b c h => by rw [P.map_mul a b c h, _root_.map_mul] }

def scale (c : ℂ) : Spec (.of (DualNumber ℂ)) ⟶ Spec (.of (DualNumber ℂ)) :=
  Spec.map (CommRingCat.ofHom (TrivSqZeroExt.map (R' := ℂ) (c • LinearMap.id : ℂ →ₗ[ℂ] ℂ)).toRingHom)
def Pair.LieDim (P : Pair K ℂ) (τ : K →+* ℂ) (m : ℕ) : Prop :=
  ∃ i : Multiplicative (Fin m → ℂ) →* (specAlong ((algebraMap ℂ (DualNumber ℂ)).comp τ) ⟶ P.A.X), Function.Injective i ∧
    (∀ (c : ℂ) (x : Fin m → ℂ), (i (.ofAdd (c • x))).left = scale c ≫ (i (.ofAdd x)).left) ∧
    ∀ y, y ∈ Set.range i ↔ scale 0 ≫ y.left = (1 : specAlong ((algebraMap ℂ (DualNumber ℂ)).comp τ) ⟶ P.A.X).left ∧
      ∀ e : P.A.Centre, (y ≫ e.1).left = scale (P.φ e) ≫ y.left
end geometry

section representations
variable {G k : Type} [Field k] {n : ℕ}
def Stable (r : G → GL (Fin n) k) (V : Submodule k (Fin n → k)) : Prop := ∀ g, ∀ x ∈ V, (r g).val *ᵥ x ∈ V
def Irreducible (r : G → GL (Fin n) k) : Prop := 0 < n ∧ ∀ V, Stable r V → V = ⊥ ∨ V = ⊤
def Semisimple (r : G → GL (Fin n) k) : Prop := ∀ V, Stable r V → ∃ W, Stable r W ∧ IsCompl V W
def Isomorphic (r r' : G → GL (Fin n) k) : Prop := ∃ A : GL (Fin n) k, ∀ g, r' g = A * r g * A⁻¹
end representations

variable {K : Type} [Field K] [NumberField K] {ℓ : ℕ} [Fact ℓ.Prime]
abbrev Rep (K : Type) [Field K] [NumberField K] (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) : Type := GaloisGroup K →ₜ* GL (Fin n) (PadicAlgCl ℓ)

variable (ℓ) in
structure Tate (A : AbelianVariety K) where
  N : ℕ
  ρ : GaloisGroup K →* GL (Fin N) ℚ_[ℓ]
  p : Multiplicative (Fin N → ℚ_[ℓ]) →* (specAlong (algebraMap K (AlgebraicClosure K)) ⟶ A.X)
  ker (x) : p (.ofAdd x) = 1 ↔ ∀ i, ‖x i‖ ≤ 1
  range (y) : y ∈ Set.range p ↔ ∃ m : ℕ, y ^ ℓ ^ m = 1
  gal (σ x) : (p (.ofAdd ((ρ σ).val *ᵥ x))).left =
    Spec.map (CommRingCat.ofHom (σ : AlgebraicClosure K →+* AlgebraicClosure K)) ≫ (p (.ofAdd x)).left

def Constituent (A : AbelianVariety K) (lam : A.Centre → PadicAlgCl ℓ) (d : ℕ) {n : ℕ} (t : Rep K ℓ n) : Prop :=
  0 < d ∧ Irreducible t ∧ ∃ (T : Tate ℓ A) (j : (Fin d → Fin n → PadicAlgCl ℓ) →ₗ[PadicAlgCl ℓ] (Fin T.N → PadicAlgCl ℓ)), Function.Injective j ∧
    (∀ σ x, j (fun a => (t σ).val *ᵥ x a) = (T.ρ σ).val.map (algebraMap _ _) *ᵥ j x) ∧
    ∀ y, y ∈ Set.range j ↔ ∀ (e : A.Centre) (M : Matrix (Fin T.N) (Fin T.N) ℚ_[ℓ]),
      (∀ x, T.p (.ofAdd (M *ᵥ x)) = T.p (.ofAdd x) ≫ e.1) → M.map (algebraMap _ _) *ᵥ y = lam e • y

def MatchesSystem (P : Pair K ℂ) (α : System K) : Prop :=
  ∃ Q : Place K → P.E[X], (∀ᶠ v in cofinite, (Q v).map P.E.subtype = polynomial α 1 v) ∧
    ∀ (ℓ : ℕ) [Fact ℓ.Prime] (ψ : P.E →+* PadicAlgCl ℓ), ∃ (n d : ℕ) (t : Rep K ℓ n),
      Constituent P.A (fun e => ψ (P.toImageField e)) d t ∧ ∀ᶠ v in cofinite, HasPolynomial t v ((Q v).map ψ)

def IsConjugation (c : GaloisGroup K) : Prop := ∃ κ : AlgebraicClosure K →+* ℂ, ∀ x, κ (c x) = conj (κ x)

end MainClauses.AbelianCuspForms

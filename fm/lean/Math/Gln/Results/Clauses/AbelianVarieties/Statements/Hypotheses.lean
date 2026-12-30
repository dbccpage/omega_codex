import Gln.Results.Clauses.AbelianVarieties.Statements.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AbelianCuspForms
open CategoryTheory AlgebraicGeometry MonObj NumberField Filter Topology Polynomial

section tate
variable {K L : Type} [Field K] [Field L] [Algebra K L]

variable (K L) in
abbrev specOver : Over (Spec (.of K)) := specAlong (algebraMap K L)

def specAut (σ : Gal(L/K)) : specOver K L ⟶ specOver K L :=
  Over.homMk (Spec.map (CommRingCat.ofHom (σ : L →+* L))) <| by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    congr 1
    ext a
    exact σ.commutes a

variable {ℓ : ℕ} [Fact ℓ.Prime] {V W : Type} [AddCommGroup V] [Module ℚ_[ℓ] V] [AddCommGroup W] [Module ℚ_[ℓ] W]

structure TateModule (A : AbelianVariety K) (ρ : Representation ℚ_[ℓ] Gal(L/K) V) where
  point : V → (specOver K L ⟶ A.X)
  point_add (a b) : point (a + b) = point a * point b
  range (P) : (∃ a, point a = P) ↔ ∃ n : ℕ, P ^ ℓ ^ n = 1
  kernel : ∃ (n : ℕ) (b : Module.Basis (Fin n) ℚ_[ℓ] V), ∀ a, point a = 1 ↔ ∀ i, ‖b.repr a i‖ ≤ 1
  galois (σ a) : point (ρ σ a) = specAut σ ≫ point a

def TateModule.Induces {A B : AbelianVariety K} {ρ : Representation ℚ_[ℓ] Gal(L/K) V}
    {τ : Representation ℚ_[ℓ] Gal(L/K) W} (S : TateModule A ρ) (T : TateModule B τ) (φ : A.X ⟶ B.X)
    (f : V →ₗ[ℚ_[ℓ]] W) : Prop :=
  ∀ a, S.point a ≫ φ = T.point (f a)
end tate

section
variable {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
def IsContinuous [TopologicalSpace G] [TopologicalSpace k] (ρ : Representation k G V) : Prop :=
  ∀ (v : V) (l : V →ₗ[k] k), Continuous fun σ => l (ρ σ v)
def SmallTrace (g : Module.End k V) (r : ℝ) : Prop := ∃ a : ℤ, LinearMap.trace k V g = a ∧ |(a : ℝ)| ≤ r
end

def DensityOne {I : Type} (N : I → ℕ) (P : I → Prop) : Prop :=
  Tendsto (fun x : ℕ => (Nat.card {i // N i ≤ x ∧ P i} / Nat.card {i // N i ≤ x} : ℝ)) atTop (𝓝 1)

section
variable {K : Type} [Field K] [NumberField K] {k V : Type} [Field k] [TopologicalSpace k] [AddCommGroup V] [Module k V]
def ResidueFieldCard₂ (v : Place K) : ℕ := Ideal.absNorm v.asIdeal
def IsFrobeniusAt (v : Place K) (σ : GaloisGroup K) : Prop :=
  ∃ P : Ideal (𝓞 (AlgebraicClosure K)), P.IsPrime ∧ P.LiesOver v.asIdeal ∧ ∀ x, σ • x - x ^ ResidueFieldCard₂ v ∈ P
def IsInertiaAt (v : Place K) (σ : GaloisGroup K) : Prop :=
  ∃ P : Ideal (𝓞 (AlgebraicClosure K)), P.IsPrime ∧ P.LiesOver v.asIdeal ∧ ∀ x, σ • x - x ∈ P
structure IsAlmostUnramifiedGaloisRep (ρ : Representation k (GaloisGroup K) V) : Prop where
  continuous : IsContinuous ρ
  unramified : ∀ᶠ v : Place K in cofinite, ∀ σ, IsInertiaAt v σ → ρ σ = 1
def HasSmallIntegralTracesDensityOne (ρ : Representation k (GaloisGroup K) V) (θ : ℝ) : Prop :=
  0 ≤ θ ∧ ∃ C : ℝ, DensityOne (ResidueFieldCard₂ (K := K)) fun v => ∀ σ, IsFrobeniusAt v σ → SmallTrace (ρ σ) (C * (ResidueFieldCard₂ v : ℝ) ^ θ)
end

def TheoremB (ℓ : ℕ) [Fact ℓ.Prime] : Prop :=
  ∀ (K V : Type) [Field K] [NumberField K] [AddCommGroup V] [Module ℚ_[ℓ] V] [FiniteDimensional ℚ_[ℓ] V]
    (ρ : Representation ℚ_[ℓ] (GaloisGroup K) V), IsAlmostUnramifiedGaloisRep ρ → ρ.IsSemisimpleRepresentation → HasSmallIntegralTracesDensityOne ρ (1 / 2) →
    ∃ V₀ V₁ : Subrepresentation ρ, IsCompl V₀ V₁ ∧ (Set.range V₀.toRepresentation).Finite ∧
      ∃ (n : ℕ) (A : AbelianVariety K), 0 < n ∧
        Nonempty (TateModule A (Representation.directSum fun _ : Fin n => V₁.toRepresentation))

variable {K : Type} [Field K] [NumberField K]

structure AbelianVariety.CitedProperties (A : AbelianVariety K) : Prop where
  homology : ∃ (g : ℕ) (r : (A.X ⟶ A.X) → Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ), topologicalKrullDim A.X.left = g ∧
    ∀ (ℓ) [Fact ℓ.Prime], ∃ (ρ : Representation ℚ_[ℓ] (GaloisGroup K) (Fin (2 * g) → ℚ_[ℓ])) (S : TateModule A ρ),
      IsContinuous ρ ∧ ∀ φ, IsMonHom φ → S.Induces S φ ((r φ).map Int.cast).toLin'
  semisimple {ℓ} [Fact ℓ.Prime] {n} {ρ : Representation ℚ_[ℓ] (GaloisGroup K) (Fin n → ℚ_[ℓ])} :
    TateModule A ρ → ρ.IsSemisimpleRepresentation
  tate {ℓ} [Fact ℓ.Prime] {n} {ρ : Representation ℚ_[ℓ] (GaloisGroup K) (Fin n → ℚ_[ℓ])} (S : TateModule A ρ) (u) :
    (∀ σ, Commute (ρ σ) u) → u ∈ Submodule.span ℚ_[ℓ] {f | ∃ φ, IsMonHom φ ∧ S.Induces S φ f}

def CitedAbelianVarietyFacts : Prop := ∀ (K : Type) [Field K] [NumberField K] (A : AbelianVariety K), A.CitedProperties

def Weil : Prop := ∀ (K : Type) [Field K] [NumberField K] (A : AbelianVariety K), ∀ᶠ v : Place K in cofinite,
  ∃ (P : ℤ[X]) (t : (A.X ⟶ A.X) → ℕ → ℤ), (∀ z : ℂ, aeval z P = 0 → ‖z‖ ^ 2 = ResidueFieldCard₂ v) ∧
    ∀ (ℓ) [Fact ℓ.Prime] (n) (ρ : Representation ℚ_[ℓ] (GaloisGroup K) (Fin n → ℚ_[ℓ])) (S : TateModule A ρ), ↑ℓ ∉ v.asIdeal →
      (∀ σ, IsInertiaAt v σ → ρ σ = 1) ∧ ∀ σ, IsFrobeniusAt v σ → (ρ σ).charpoly = P.map (Int.castRingHom _) ∧
        ∀ φ f j, IsMonHom φ → S.Induces S φ f → LinearMap.trace _ _ (f * ρ σ ^ j) = t φ j

variable (K) in
structure ClassicalOver : Prop where
  torsion (A B : AbelianVariety K) (ℓ : ℕ) (φ : A.X ⟶ B.X) : ℓ.Prime → IsMonHom φ →
    (∀ y : specOver K (AlgebraicClosure K) ⟶ A.X, (∃ m : ℕ, y ^ ℓ ^ m = 1) → y ≫ φ = 1) → φ = 1
  isogeny (A B : AbelianVariety K) (φ : A.X ⟶ B.X) : A.Simple → B.Simple → IsMonHom φ → φ ≠ 1 → IsFinite φ.left ∧ Surjective φ.left
  inverse (A B : AbelianVariety K) (φ : A.X ⟶ B.X) : IsMonHom φ → IsFinite φ.left → Surjective φ.left →
    ∃ (ψ : B.X ⟶ A.X) (m : ℕ), IsMonHom ψ ∧ 0 < m ∧ φ ≫ ψ = 𝟙 A.X ^ m ∧ ψ ≫ φ = 𝟙 B.X ^ m
  poincare (A : AbelianVariety K) : ∃ (r m : ℕ) (B : Fin r → AbelianVariety K) (i : ∀ a, (B a).X ⟶ A.X) (p : ∀ a, A.X ⟶ (B a).X), 0 < m ∧
    (∀ a, (B a).Simple ∧ IsMonHom (i a) ∧ IsMonHom (p a) ∧ i a ≫ p a = 𝟙 (B a).X ^ m) ∧ (∀ a b, a ≠ b → i a ≫ p b = 1) ∧
    (List.ofFn fun a => p a ≫ i a).prod = 𝟙 A.X ^ m

def ClassicalFacts : Prop := ∀ (K : Type) [Field K] [NumberField K], ClassicalOver K

def FrobeniusDetermines : Prop := ∀ (K : Type) [Field K] [NumberField K] (ℓ : ℕ) [Fact ℓ.Prime] (d : ℕ) (r r' : Rep K ℓ d),
  Semisimple r → Semisimple r' → (∀ᶠ v in cofinite, ∃ P, HasPolynomial r v P ∧ HasPolynomial r' v P) → Isomorphic r r'

def FrobeniusDense : Prop := ∀ (K : Type) [Field K] [NumberField K] (S : Set (Place K)), S.Finite → Dense {σ | ∃ v ∉ S, IsFrobeniusAt v σ}

end MainClauses.AbelianCuspForms

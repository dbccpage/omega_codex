import Gln.Motives.AbelianVarieties.ClassicalResults.Families.Properties.Defs
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.GroupLaws
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.PolarisationType

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.VersalFamily
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj Matrix Polynomial NeronModelInfra GoodReductionJacobian
open ShtukaTheory.Abelian (HomologyBasisIndex Qbar GalQ Same HaveSameReduction Near intMat Family IsPrimeOver IsFrob)
open MainClauses.AbelianCuspForms (Coord AbelianScheme IsBaseChange IsForm IsRootSystem Ample Analytic law homAsPoint specAlongRingHom)
open scoped ComplexConjugate

attribute [local instance] MvPolynomial.gradedAlgebra

abbrev AV := MainClauses.AbelianCuspForms.AbelianVariety
abbrev Framed (g N : ℕ) (S : Type) [CommRing S] := FramedPolarisedAbelianScheme g N 1 S
abbrev sp {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) : Spec (.of S) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom φ)
abbrev PP (R : Type) [CommRing R] (n : ℕ) : Scheme.{0} := Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)
abbrev E (g : ℕ) := EuclideanSpace ℂ (Fin g)

def IsCoords {R S : Type} [CommRing R] [CommRing S] {n : ℕ} (y : Spec (.of S) ⟶ PP R n) (P : Fin (n + 1) → S) : Prop :=
  ∃ (i : Fin (n + 1)) (ψ : HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (MvPolynomial.X i) →+* S),
    y = sp ψ ≫ Proj.awayι _ (MvPolynomial.X i) (ProjSpace.X_mem_one R n i) one_pos ∧ IsUnit (P i) ∧ ∀ j, ψ (ProjSpace.ratio R n i j) * P i = P j

def toAbelianScheme {g N : ℕ} {S : Type} [CommRing S] (X : Framed g N S) : AbelianScheme S :=
  @AbelianScheme.mk S _ (Over.mk X.f) X.L.grpObjOverMk (MainClauses.AbelianCuspForms.of_bundle.2 S _ X.f X.L X.bundle).choose
    (MainClauses.AbelianCuspForms.of_bundle.2 S _ X.f X.L X.bundle).choose_spec.choose
    (MainClauses.AbelianCuspForms.of_bundle.2 S _ X.f X.L X.bundle).choose_spec.choose_spec.choose

def GoodAt (d : ℕ) {g N : ℕ} {S k : Type} [CommRing S] [Field k] (X : Framed g N S) (φ : S →+* k) : Prop :=
  ∀ y : SchemeHomOver (sp φ) X.f, Polarisation.MemKernel X.f X.L X.pol (sp φ) y → X.L.nsmul (sp φ) d y = X.L.one (sp φ)

def Good (d : ℕ) {g N : ℕ} {S : Type} [CommRing S] (X : Framed g N S) : Prop :=
  IsUnit (d : S) ∧ ∀ (k : Type) [Field k] [IsAlgClosed k] (φ : S →+* k), GoodAt d X φ

structure Univ (g d : ℕ) where
  N : ℕ
  hN : N + 1 = d ^ g
  m : ℕ
  I : Ideal (MvPolynomial (Fin m) ℤ)
  𝒜 : Framed g N (MvPolynomial (Fin m) ℤ ⧸ I)
  good : Good d 𝒜

namespace Univ
variable {g d : ℕ} (U : Univ g d)
abbrev R : Type := MvPolynomial (Fin U.m) ℤ ⧸ U.I
def co {S : Type} [CommRing S] (φ : U.R →+* S) (i : Fin U.m) : S := φ (Ideal.Quotient.mk _ (MvPolynomial.X i))
def base : Ideal (MvPolynomial (Fin U.m) ℚ) := (U.I.map (MvPolynomial.map (Int.castRingHom ℚ))).radical
end Univ

structure IsCover {H : Scheme.{0}} {n r m : ℕ} (em : H ⟶ PP ℤ n) (V : H.Opens) (f : Fin r → MvPolynomial (Fin (n + 1)) ℤ)
    (e : Fin (n + 1) ⊕ Fin r ≃ Fin m) (I : Ideal (MvPolynomial (Fin m) ℤ)) (q : Spec (.of (MvPolynomial (Fin m) ℤ ⧸ I)) ⟶ H) : Prop where
  homogeneous : ∃ k, 0 < k ∧ ∀ i, (f i).IsHomogeneous k
  points (S : Type) [CommRing S] [IsLocalRing S] (u : Spec (.of S) ⟶ H) (x : Fin (n + 1) → S) (y : Fin r → S) :
    (∃ φ : (MvPolynomial (Fin m) ℤ ⧸ I) →+* S, sp φ ≫ q = u ∧ ∀ i, φ (Ideal.Quotient.mk _ (MvPolynomial.X (e i))) = Sum.elim x y i) ↔
      (⊤ ≤ u ⁻¹ᵁ V ∧ IsCoords (u ≫ em) x ∧ ∑ i, y i * MvPolynomial.aeval x (f i) = 1)
  unit (S : Type) [CommRing S] [IsLocalRing S] (u : Spec (.of S) ⟶ H) (x : Fin (n + 1) → S) :
    ⊤ ≤ u ⁻¹ᵁ V → IsCoords (u ≫ em) x → ∃ i, IsUnit (MvPolynomial.aeval x (f i))

abbrev PtMap (g N : ℕ) {H : Scheme.{0}} (π : H ⟶ Spec (.of ℤ)) :=
  ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℤ)), Framed g N S → SchemeHomOver s π

def PtMap.cl {g N : ℕ} {H : Scheme.{0}} {π : H ⟶ Spec (.of ℤ)} (pt : PtMap g N π) {S : Type} [CommRing S] (X : Framed g N S) :
    Spec (.of S) ⟶ H := (pt S (sp (Int.castRingHom S)) X).1

structure Versal {g d : ℕ} (U : Univ g d) where
  H : Scheme.{0}
  π : H ⟶ Spec (.of ℤ)
  pt : PtMap g U.N π
  fine : FramedPolarisedAbelianScheme.IsFineModuli g U.N 1 H π pt
  qc : QuasiCompact π
  lfp : LocallyOfFinitePresentation π
  n : ℕ
  em : H ⟶ PP ℤ n
  immersion : IsImmersion em
  V : H.Opens
  mem (S : Type) [CommRing S] (X : Framed g U.N S) : ⊤ ≤ pt.cl X ⁻¹ᵁ V ↔ Good d X
  r : ℕ
  f : Fin r → MvPolynomial (Fin (n + 1)) ℤ
  e : Fin (n + 1) ⊕ Fin r ≃ Fin U.m
  cover : IsCover em V f e U.I (pt.cl U.𝒜)

structure Fibre {R k : Type} [CommRing R] [Field k] (𝒳 : AbelianScheme R) (φ : R →+* k) where
  B : AV k
  pr : B.X.left ⟶ 𝒳.X.left
  isBase : IsBaseChange φ 𝒳.X B.X pr

namespace Fibre
variable {R k : Type} [CommRing R] [Field k] {𝒳 : AbelianScheme R} {φ : R →+* k} (F : Fibre 𝒳 φ)
def pt (y : F.B.Pt) : Spec (.of k) ⟶ 𝒳.X.left := y.left ≫ F.pr
def pull (𝓛 : 𝒳.X.left.Modules) : F.B.X.left.Modules := (Scheme.Modules.pullback F.pr).obj 𝓛
end Fibre

structure OfType {k : Type} [Field k] (B : AV k) (𝓛 : B.X.left.Modules) (g d : ℕ) : Prop where
  dim : SmoothOfRelativeDimension g B.X.hom
  ample : Ample B 𝓛
  veryAmple : 𝓛.ClosedImmersionBySections B.X.hom
  h0 : MainClauses.AbelianCuspForms.h0 B 𝓛 = d ^ g
  kernel (x : B.Pt) : Nonempty ((Scheme.Modules.pullback (RiemannForm.translation B.X.hom (law B.X) (homAsPoint x))).obj 𝓛 ≅ 𝓛) ↔ x ^ d = 1

section
variable {ℓ : ℕ} [Fact ℓ.Prime] {g : ℕ}

def cpt {M : Type} [Group M] (S : Coord ℓ (g + g) M) (a : HomologyBasisIndex g → ℚ_[ℓ]) : M := S.p (.ofAdd (a ∘ finSumFinEquiv.symm))

def Form {k : Type} [Field k] (B : AV k) (S : Coord ℓ (g + g) B.Pt) (𝓛 : B.X.left.Modules) (ζ : ℕ → k) (Ψ : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ_[ℓ]) : Prop :=
  IsForm B S 𝓛 ζ (reindex finSumFinEquiv finSumFinEquiv (Ψ.map (↑)))

def Moves {R O k k' : Type} [CommRing R] [CommRing O] [Field k] [Field k'] {𝒳 : AbelianScheme R} (φ : R →+* O) (h : O →+* k) (h' : O →+* k')
    {ψ : R →+* k} {ψ' : R →+* k'} (F : Fibre 𝒳 ψ) (F' : Fibre 𝒳 ψ') (S : Coord ℓ (g + g) F.B.Pt) (S' : Coord ℓ (g + g) F'.B.Pt) : Prop :=
  ∀ a, ∃ y : Spec (.of O) ⟶ 𝒳.X.left, y ≫ 𝒳.X.hom = sp φ ∧ F.pt (cpt S a) = sp h ≫ y ∧ F'.pt (cpt S' a) = sp h' ≫ y
end

structure Unif (B : AV ℂ) (g : ℕ) where
  period : (HomologyBasisIndex g → ℝ) ≃ₗ[ℝ] E g
  e : Multiplicative (E g) →* B.Pt
  surjective : Function.Surjective e
  ker (a) : e (.ofAdd (period a)) = 1 ↔ ∀ i, ∃ k : ℤ, a i = k
  analytic : Analytic fun v : Fin g → ℂ => (e (.ofAdd (WithLp.toLp 2 v))).left

def Unif.Normal {B : AV ℂ} {g : ℕ} (u : Unif B g) (𝓛 : B.X.left.Modules) (d : ℕ) (ε : ℤ) : Prop :=
  ∃ ψ : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ, ψ.det = 1 ∧ (∀ a b, (inner ℂ (u.period a) (u.period b)).im = a ⬝ᵥ intMat ℝ ψ *ᵥ b) ∧
    ∀ (n : ℕ) (a b : HomologyBasisIndex g → ℤ), 0 < n → RiemannForm.IsLevelPairingValue B.X.hom (law B.X) 𝓛 n
      (homAsPoint (u.e (.ofAdd (u.period fun i => a i / n)))) (homAsPoint (u.e (.ofAdd (u.period fun i => b i / n))))
      (Complex.exp (2 * Real.pi * Complex.I * (ε * d * (a ⬝ᵥ ψ *ᵥ b) : ℤ) / n))

def AppellHumbertWeilPairing (d : ℕ) : Prop := ∃ ε : ℤ, ε * ε = 1 ∧ ∀ (g : ℕ) (B : AV ℂ) (𝓛 : B.X.left.Modules), OfType B 𝓛 g d → ∃ u : Unif B g, u.Normal 𝓛 d ε

def SameRed {A : Scheme.{0}} (v : AbsoluteValue Qbar ℝ) (s t : Spec (.of Qbar) ⟶ A) : Prop :=
  ∃ O : ValuationSubring Qbar, (∀ a, a ∈ O ↔ v a ≤ 1) ∧ ∃ s' t' : Spec (.of O) ⟶ A, sp O.subtype ≫ s' = s ∧ sp O.subtype ≫ t' = t ∧
    sp (IsLocalRing.residue O) ≫ s' = sp (IsLocalRing.residue O) ≫ t'

variable (ℓ : ℕ) [Fact ℓ.Prime]

structure Choice {g d : ℕ} (U : Univ g d) (ζ : ℕ → Qbar) (ε : ℤ) where
  fq (φ : U.R →+* Qbar) : Fibre (toAbelianScheme U.𝒜) φ
  tate (φ : U.R →+* Qbar) : Coord ℓ (g + g) (fq φ).B.Pt
  form (φ : U.R →+* Qbar) : Form (fq φ).B (tate φ) ((fq φ).pull U.𝒜.pol) ζ (J (Fin g) ℤ_[ℓ])
  fc (φ : U.R →+* ℂ) : Fibre (toAbelianScheme U.𝒜) φ
  unif (φ : U.R →+* ℂ) : Unif (fc φ).B g
  normal (φ : U.R →+* ℂ) : (unif φ).Normal ((fc φ).pull U.𝒜.pol) d ε

namespace Choice
variable {ℓ} {g d : ℕ} {U : Univ g d} {ζ : ℕ → Qbar} {ε : ℤ} (C : Choice ℓ U ζ ε)
def tp (φ : U.R →+* Qbar) (a : HomologyBasisIndex g → ℚ_[ℓ]) : Spec (.of Qbar) ⟶ U.𝒜.A := (C.fq φ).pt (cpt (C.tate φ) a)
def up (φ : U.R →+* ℂ) (w : E g) : Spec (.of ℂ) ⟶ U.𝒜.A := (C.fc φ).pt ((C.unif φ).e (.ofAdd w))
def IsGal (σ : GalQ) (φ : U.R →+* Qbar) (F : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ_[ℓ]) : Prop :=
  ∀ a, C.tp ((σ : Qbar →+* Qbar).comp φ) (F.map (↑) *ᵥ a) = sp (σ : Qbar →+* Qbar) ≫ C.tp φ a
def IsRed (v : AbsoluteValue Qbar ℝ) (φ φ' : U.R →+* Qbar) (F : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ_[ℓ]) : Prop :=
  ∀ a b, SameRed v (C.tp φ a) (C.tp φ' b) ↔ ‖F.map (↑) *ᵥ a - b‖ ≤ 1
def IsBetti (φ : U.R →+* Qbar) (e : Qbar →+* ℂ) (F : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ_[ℓ]) : Prop := ∀ (a : HomologyBasisIndex g → ℤ) (j : ℕ),
  sp e ≫ C.tp φ (F.map (↑) *ᵥ fun i => a i / ℓ ^ j) = C.up (e.comp φ) ((C.unif (e.comp φ)).period fun i => a i / ℓ ^ j)
end Choice

structure Data {g d : ℕ} (U : Univ g d) (ζ : ℕ → Qbar) (ε : ℤ) extends Choice ℓ U ζ ε where
  torsion (x : Fin U.m → Qbar) : (HomologyBasisIndex g → ℚ_[ℓ]) → Fin (U.N + 1) → Qbar
  gal (σ : GalQ) (x : Fin U.m → Qbar) : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ_[ℓ]
  red (v : AbsoluteValue Qbar ℝ) (x y : Fin U.m → Qbar) : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ_[ℓ]
  period (z : Fin U.m → ℂ) : (HomologyBasisIndex g → ℝ) ≃ₗ[ℝ] E g
  theta (z : Fin U.m → ℂ) : E g → Fin (U.N + 1) → ℂ
  betti (x : Fin U.m → Qbar) (e : Qbar →+* ℂ) : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ_[ℓ]
  torsion_spec (φ a) : IsCoords (toChoice.tp φ a ≫ U.𝒜.frame.toProj) (torsion (U.co φ) a)
  gal_spec (σ φ) : toChoice.IsGal σ φ (gal σ (U.co φ))
  red_spec {p v} (φ φ') : IsPrimeOver p v → p ≠ ℓ → Near v (U.co φ) (U.co φ') →
    toChoice.IsRed v φ φ' (red v (U.co φ) (U.co φ')) ∧ red v (U.co φ) (U.co φ') ∈ symplecticGroup (Fin g) ℤ_[ℓ]
  period_spec (φ) : period (U.co φ) = (unif φ).period
  theta_spec (φ w) : IsCoords (toChoice.up φ w ≫ U.𝒜.frame.toProj) (theta (U.co φ) w)
  betti_spec (φ e) : toChoice.IsBetti φ e (betti (U.co φ) e)

variable {ℓ} in
def Data.family {g d : ℕ} {U : Univ g d} {ζ : ℕ → Qbar} {ε : ℤ} (D : Data ℓ U ζ ε) : Family ℓ g :=
  ⟨U.m, U.N, U.base, ℓ + d + 1, D.torsion, D.gal, D.red, D.period, D.theta, D.betti⟩

structure Witness (d : ℕ) where
  ζ : ℕ → Qbar
  roots : IsRootSystem ℓ ζ
  ε : ℤ
  sign : ε * ε = 1
  U (g : ℕ) : Univ g d
  versal (g : ℕ) : Versal (U g)
  D (g : ℕ) : Data ℓ (U g) ζ ε

variable {ℓ} in
def Witness.family {d : ℕ} (W : Witness ℓ d) (g : ℕ) : Family ℓ g := (W.D g).family

end AbelianMotives.ClassicalResults₂.VersalFamily

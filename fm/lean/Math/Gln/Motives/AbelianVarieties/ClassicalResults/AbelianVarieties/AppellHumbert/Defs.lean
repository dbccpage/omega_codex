import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.AnalyticStatements
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.RiemannForm
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.PolarisationRosati
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.FramedPolarisedAbelianScheme
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.PullbackLocalSection
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.SectionsTensorBasic

noncomputable section
namespace AbelianMotives.ClassicalResults₂.AppellHumbert₂
open ShtukaTheory.Abelian Matrix Complex CategoryTheory MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
  NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation AlgebraicGeometry.RiemannForm
open scoped Real Classical

attribute [local instance] MvPolynomial.gradedAlgebra

abbrev CPt (A : Scheme.{0}) := Spec (CommRingCat.of ℂ) ⟶ A

abbrev pb {A B : Scheme.{0}} (φ : A ⟶ B) (𝓛 : B.Modules) : A.Modules := (Scheme.Modules.pullback φ).obj 𝓛

variable {A B : Scheme.{0}} {g : ℕ}

abbrev In (x : CPt A) (U : A.Opens) : Prop := ⊤ ≤ x ⁻¹ᵁ U

def val (x : CPt A) (U : A.Opens) (s : Γ(A, U)) : ℂ :=
  if h : In x U then (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (x.appLE U ⊤ h s) else 0

def Hol (e : E g → CPt A) : Prop :=
  ∀ (U : A.Opens) (s : Γ(A, U)), IsOpen {v | In (e v) U} ∧ DifferentiableOn ℂ (fun v => val (e v) U s) {v | In (e v) U}

abbrev SectionEvaluation₂ (𝓛 : A.Modules) := ∀ U : A.Opens, Γ(𝓛, U) → ℂ

structure IsEv (x : CPt A) (𝓛 : A.Modules) (ε : SectionEvaluation₂ 𝓛) : Prop where
  add (U s t) : ε U (s + t) = ε U s + ε U t
  smul (U) (a : Γ(A, U)) (s) : ε U (a • s) = val x U a * ε U s
  res (U W : A.Opens) (h : W ≤ U) (s : Γ(𝓛, U)) : In x W → ε W (𝓛.presheaf.map (homOfLE h).op s) = ε U s
  ne : ε ≠ 0

structure TrivOn (D : Set (E g)) (e : E g → CPt A) (𝓛 : A.Modules) (τ : E g → SectionEvaluation₂ 𝓛) : Prop where
  isEv : ∀ v ∈ D, IsEv (e v) 𝓛 (τ v)
  diff (U s) : DifferentiableOn ℂ (fun v => τ v U s) (D ∩ {v | In (e v) U})

def homEv {𝓛 𝓜 : A.Modules} (j : 𝓛 ⟶ 𝓜) (ε : SectionEvaluation₂ 𝓜) : SectionEvaluation₂ 𝓛 := fun U s => ε U (j.app U s)

def pushEv (φ : A ⟶ B) {𝓛 : B.Modules} (ε : SectionEvaluation₂ (pb φ 𝓛)) : SectionEvaluation₂ 𝓛 := fun U s => ε (φ ⁻¹ᵁ U) (pullbackLocalSection φ s)

def pullEv (φ : A ⟶ B) (x : CPt A) {𝓛 : B.Modules} (ε : SectionEvaluation₂ 𝓛) : SectionEvaluation₂ (pb φ 𝓛) :=
  if h : ∃ ε', IsEv x (pb φ 𝓛) ε' ∧ pushEv φ ε' = ε then h.choose else 0

def tensorEv (x : CPt A) {𝓛 𝓜 : A.Modules} (ε : SectionEvaluation₂ 𝓛) (ε' : SectionEvaluation₂ 𝓜) : SectionEvaluation₂ (𝓛 ⊗ 𝓜) :=
  if h : ∃ η, IsEv x (𝓛 ⊗ 𝓜) η ∧ ∀ U s t, η U (tensorSections s t) = ε U s * ε' U t then h.choose else 0

def powEv (x : CPt A) {𝓛 : A.Modules} (ε : SectionEvaluation₂ 𝓛) : (n : ℕ) → SectionEvaluation₂ (𝓛.tensorPow n)
  | 0 => fun U s => val x U s
  | n + 1 => tensorEv x (powEv x ε n) ε

structure StLine : Prop where
  exists_frame {A : Scheme.{0}} {𝓛 : A.Modules} (x : CPt A) : IsInvertible 𝓛 → ∃ (U : A.Opens) (s : Γ(𝓛, U)), IsFrameOn s U ∧ In x U
  exists_ev {A : Scheme.{0}} {𝓛 : A.Modules} {x : CPt A} {U : A.Opens} {s : Γ(𝓛, U)} : IsFrameOn s U → In x U →
    ∃ ε, IsEv x 𝓛 ε ∧ ε U s = 1
  frame_ne {A : Scheme.{0}} {𝓛 : A.Modules} {x : CPt A} {U : A.Opens} {s : Γ(𝓛, U)} {ε} : IsFrameOn s U → In x U →
    IsEv x 𝓛 ε → ε U s ≠ 0
  eq_smul {A : Scheme.{0}} {𝓛 : A.Modules} {x : CPt A} {U : A.Opens} {s : Γ(𝓛, U)} {ε ε'} : IsFrameOn s U → In x U →
    IsEv x 𝓛 ε → IsEv x 𝓛 ε' → ε' = (ε' U s / ε U s) • ε
  smul {A : Scheme.{0}} {𝓛 : A.Modules} {x : CPt A} {ε} {c : ℂ} : IsEv x 𝓛 ε → c ≠ 0 → IsEv x 𝓛 (c • ε)
  iso {A : Scheme.{0}} {𝓛 𝓜 : A.Modules} (j : 𝓛 ≅ 𝓜) {x : CPt A} {ε} : IsEv x 𝓜 ε → IsEv x 𝓛 (homEv j.hom ε)
  triv_of {A : Scheme.{0}} {g : ℕ} {𝓛 : A.Modules} {D : Set (E g)} {e : E g → CPt A} {τ : E g → SectionEvaluation₂ 𝓛} : IsOpen D → Hol e →
    (∀ v ∈ D, IsEv (e v) 𝓛 (τ v)) → (∀ v ∈ D, ∃ (U : A.Opens) (s : Γ(𝓛, U)), IsFrameOn s U ∧ In (e v) U ∧
      DifferentiableAt ℂ (fun w => τ w U s) v) → TrivOn D e 𝓛 τ
  ratio {A : Scheme.{0}} {g : ℕ} {𝓛 : A.Modules} {D : Set (E g)} {e : E g → CPt A} {τ τ' : E g → SectionEvaluation₂ 𝓛} : IsInvertible 𝓛 →
    IsOpen D → Hol e → TrivOn D e 𝓛 τ → TrivOn D e 𝓛 τ' →
    ∃ b : E g → ℂ, DifferentiableOn ℂ b D ∧ ∀ v ∈ D, b v ≠ 0 ∧ τ' v = b v • τ v
  triv_smul {A : Scheme.{0}} {g : ℕ} {𝓛 : A.Modules} {D : Set (E g)} {e : E g → CPt A} {τ : E g → SectionEvaluation₂ 𝓛} {b : E g → ℂ} :
    TrivOn D e 𝓛 τ → DifferentiableOn ℂ b D → (∀ v ∈ D, b v ≠ 0) → TrivOn D e 𝓛 fun v => b v • τ v
  triv_iso {A : Scheme.{0}} {g : ℕ} {𝓛 𝓜 : A.Modules} (j : 𝓛 ≅ 𝓜) {D : Set (E g)} {e : E g → CPt A} {τ : E g → SectionEvaluation₂ 𝓜} :
    TrivOn D e 𝓜 τ → TrivOn D e 𝓛 fun v => homEv j.hom (τ v)
  triv_comp {A : Scheme.{0}} {g : ℕ} {𝓛 : A.Modules} {D : Set (E g)} {e : E g → CPt A} {τ : E g → SectionEvaluation₂ 𝓛} {a : E g → E g} :
    TrivOn D e 𝓛 τ → Differentiable ℂ a → TrivOn (a ⁻¹' D) (e ∘ a) 𝓛 (τ ∘ a)
  hol_comp {A : Scheme.{0}} {g : ℕ} {e : E g → CPt A} {a : E g → E g} : Hol e → Differentiable ℂ a → Hol (e ∘ a)

structure StPull : Prop where
  hol {A B : Scheme.{0}} {g : ℕ} (φ : A ⟶ B) {e : E g → CPt A} : Hol e → Hol fun v => e v ≫ φ
  pull {A B : Scheme.{0}} (φ : A ⟶ B) {𝓛 : B.Modules} {x : CPt A} {ε} : IsInvertible 𝓛 → IsEv (x ≫ φ) 𝓛 ε →
    IsEv x (pb φ 𝓛) (pullEv φ x ε) ∧ pushEv φ (pullEv φ x ε) = ε ∧ ∀ c : ℂ, c ≠ 0 → pullEv φ x (c • ε) = c • pullEv φ x ε
  push {A B : Scheme.{0}} (φ : A ⟶ B) {𝓛 : B.Modules} {x : CPt A} {ε} : IsInvertible 𝓛 → IsEv x (pb φ 𝓛) ε →
    IsEv (x ≫ φ) 𝓛 (pushEv φ ε) ∧ pullEv φ x (pushEv φ ε) = ε
  triv_pull {A B : Scheme.{0}} {g : ℕ} (φ : A ⟶ B) {𝓛 : B.Modules} {D : Set (E g)} {e : E g → CPt A} {τ : E g → SectionEvaluation₂ 𝓛} :
    IsInvertible 𝓛 → IsOpen D → Hol e → TrivOn D (fun v => e v ≫ φ) 𝓛 τ → TrivOn D e (pb φ 𝓛) fun v => pullEv φ (e v) (τ v)
  triv_push {A B : Scheme.{0}} {g : ℕ} (φ : A ⟶ B) {𝓛 : B.Modules} {D : Set (E g)} {e : E g → CPt A} {τ : E g → SectionEvaluation₂ (pb φ 𝓛)} :
    IsInvertible 𝓛 → TrivOn D e (pb φ 𝓛) τ → TrivOn D (fun v => e v ≫ φ) 𝓛 fun v => pushEv φ (τ v)
  map {A B : Scheme.{0}} (φ : A ⟶ B) {𝓛 𝓜 : B.Modules} (j : 𝓛 ≅ 𝓜) {x : CPt A} {ε} : IsInvertible 𝓛 → IsInvertible 𝓜 →
    IsEv (x ≫ φ) 𝓜 ε → homEv ((Scheme.Modules.pullback φ).map j.hom) (pullEv φ x ε) = pullEv φ x (homEv j.hom ε)
  transport {A : Scheme.{0}} {t φ : A ⟶ A} (h : t ≫ φ = φ) {𝓛 : A.Modules} {x : CPt A} {ε} : IsInvertible 𝓛 →
    IsEv (x ≫ φ) 𝓛 ε → homEv (transportIso h 𝓛).hom (pullEv φ x ε) = pullEv t x (pullEv φ (x ≫ t) ε)

structure StTensor : Prop where
  tensor {A : Scheme.{0}} {𝓛 𝓜 : A.Modules} {x : CPt A} {ε ε'} : IsInvertible 𝓛 → IsInvertible 𝓜 → IsEv x 𝓛 ε → IsEv x 𝓜 ε' →
    IsEv x (𝓛 ⊗ 𝓜) (tensorEv x ε ε') ∧ (∀ U s t, tensorEv x ε ε' U (tensorSections s t) = ε U s * ε' U t) ∧
    ∀ c c' : ℂ, c ≠ 0 → c' ≠ 0 → tensorEv x (c • ε) (c' • ε') = (c * c') • tensorEv x ε ε'
  pow {A : Scheme.{0}} {𝓛 : A.Modules} {x : CPt A} {ε} (n : ℕ) : IsInvertible 𝓛 → IsEv x 𝓛 ε →
    IsEv x (𝓛.tensorPow n) (powEv x ε n) ∧ (∀ U s, In x U → powEv x ε n U (tensorPowSection s n) = ε U s ^ n) ∧
    ∀ c : ℂ, c ≠ 0 → powEv x (c • ε) n = c ^ n • powEv x ε n
  triv_tensor {A : Scheme.{0}} {g : ℕ} {𝓛 𝓜 : A.Modules} {D : Set (E g)} {e : E g → CPt A} {τ τ'} : IsInvertible 𝓛 →
    IsInvertible 𝓜 → IsOpen D → Hol e → TrivOn D e 𝓛 τ → TrivOn D e 𝓜 τ' →
    TrivOn D e (𝓛 ⊗ 𝓜) fun v => tensorEv (e v) (τ v) (τ' v)
  triv_pow {A : Scheme.{0}} {g : ℕ} {𝓛 : A.Modules} {D : Set (E g)} {e : E g → CPt A} {τ} (n : ℕ) : IsInvertible 𝓛 →
    IsOpen D → Hol e → TrivOn D e 𝓛 τ → TrivOn D e (𝓛.tensorPow n) fun v => powEv (e v) (τ v) n

structure AV (g : ℕ) where
  A : Scheme.{0}
  f : A ⟶ Spec (CommRingCat.of ℂ)
  L : RelativeGroupLaw ℂ f
  comm : L.IsCommutative
  bundle : AbelianSchemePropertyBundle ℂ f
  dim : ∀ s : ↥(Spec (CommRingCat.of ℂ)), topologicalKrullDim ↥(f.base ⁻¹' {s}) = g

structure Unif (X : AV g) where
  Ω : Period g
  pt : E g → Pt X.f
  surj : Function.Surjective pt
  add (v w) : pt (v + w) = X.L.mul _ (pt v) (pt w)
  eq_iff (v w) : pt v = pt w ↔ ∃ a, v = w + lat Ω a
  hol : Hol fun v => (pt v).1
  chart (v) : ∃ (U : X.A.Opens) (t : Fin g → Γ(X.A, U)) (D : E g ≃L[ℂ] (Fin g → ℂ)), In (pt v).1 U ∧
    HasFDerivAt (fun w i => val (pt w).1 U (t i)) (D : E g →L[ℂ] (Fin g → ℂ)) v

variable {X : AV g}

abbrev Unif.e (u : Unif X) (v : E g) : CPt X.A := (u.pt v).1

structure IsAppellHumbertTrivialisation (u : Unif X) (𝓛 : X.A.Modules) (T : E g →L[ℂ] E g) (χ : (HomologyBasisIndex g → ℤ) → ℂ) (τ : E g → SectionEvaluation₂ 𝓛) : Prop where
  inv : IsInvertible 𝓛
  herm : Herm T
  norm (a) : ‖χ a‖ = 1
  triv : TrivOn Set.univ u.e 𝓛 τ
  shift (a v) : τ (v + lat u.Ω a) = (χ a * fac T (lat u.Ω a) v) • τ v

def AV.const (X : AV g) (c : ℂ) : Γ(X.A, ⊤) := (X.f.appLE ⊤ ⊤ le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom c)

def AV.Indep (X : AV g) {𝓛 : X.A.Modules} {m : ℕ} (σ : Fin m → Γ(𝓛, ⊤)) : Prop :=
  ∀ c : Fin m → ℂ, ∑ i, X.const (c i) • σ i = 0 → c = 0

def AV.KernelIs (X : AV g) (𝓛 : X.A.Modules) (d : ℕ) : Prop :=
  ∀ y : Pt X.f, Nonempty (pb (translation X.f X.L y) 𝓛 ≅ 𝓛) ↔ X.L.nsmul _ d y = X.L.one _

structure StUnif : Prop where
  nonempty {g : ℕ} (X : AV g) : Nonempty (Unif X)
  zero {g : ℕ} {X : AV g} (u : Unif X) : u.pt 0 = X.L.one _
  nsmul_pt {g : ℕ} {X : AV g} (u : Unif X) (n : ℕ) (v) : u.pt (n • v) = X.L.nsmul _ n (u.pt v)
  nsmul {g : ℕ} {X : AV g} (u : Unif X) (n : ℕ) (v) : u.e v ≫ X.L.schemeNsmul n = u.e (n • v)
  neg {g : ℕ} {X : AV g} (u : Unif X) (v) : u.e v ≫ negMor X.f X.L = u.e (-v)
  translate {g : ℕ} {X : AV g} (u : Unif X) (v w) : u.e v ≫ translation X.f X.L (u.pt w) = u.e (v + w)
  const {g : ℕ} {X : AV g} (x : Pt X.f) (c : ℂ) : val x.1 ⊤ (X.const c) = c
  change {g : ℕ} {X : AV g} (u : Unif X) (S : E g ≃L[ℂ] E g) (Ω' : Period g) : (∀ a, Ω' a = S (u.Ω a)) →
    ∃ u' : Unif X, u'.Ω = Ω' ∧ (∀ v, u'.pt (S v) = u.pt v) ∧ ∀ 𝓛 T T' χ τ, (∀ x y, inner ℂ (S x) (T' (S y)) = inner ℂ x (T y)) →
      IsAppellHumbertTrivialisation u 𝓛 T χ τ → IsAppellHumbertTrivialisation u' 𝓛 T' χ fun v => τ (S.symm v)

def StCube : Prop := ∀ (g : ℕ) (X : AV g) (𝓛 : X.A.Modules), IsInvertible 𝓛 →
  Nonempty (pb (X.L.schemeNsmul 2) 𝓛 ≅ 𝓛.tensorPow 3 ⊗ pb (negMor X.f X.L) 𝓛)

def StTrivial : Prop := ∀ (g : ℕ) (X : AV g) (u : Unif X) (𝓛 : X.A.Modules), IsInvertible 𝓛 →
  ∃ (τ : E g → SectionEvaluation₂ 𝓛) (e : (HomologyBasisIndex g → ℤ) → E g → ℂ) (p : E g → ℂ), TrivOn Set.univ u.e 𝓛 τ ∧ IsFactor u.Ω e ∧ Quad p ∧
    Doubles u.Ω e p ∧ ∀ a v, τ (v + lat u.Ω a) = e a v • τ v

def AppellHumbert : Prop := ∀ (g : ℕ) (X : AV g) (u : Unif X) (𝓛 : X.A.Modules), IsInvertible 𝓛 → ∃ T χ τ, IsAppellHumbertTrivialisation u 𝓛 T χ τ

structure StFunctor : Prop where
  semi {g : ℕ} {X : AV g} {u : Unif X} {𝓛 T χ τ} : IsAppellHumbertTrivialisation u 𝓛 T χ τ → Integral u.Ω T ∧ ∀ a, χ a * χ (-a) = 1
  unique {g : ℕ} {X : AV g} {u : Unif X} {𝓛 T χ τ T' χ' τ'} : IsAppellHumbertTrivialisation u 𝓛 T χ τ → IsAppellHumbertTrivialisation u 𝓛 T' χ' τ' →
    T = T' ∧ χ = χ' ∧ ∃ c : ℂ, c ≠ 0 ∧ ∀ v, τ' v = c • τ v
  smul {g : ℕ} {X : AV g} {u : Unif X} {𝓛 T χ τ} {c : ℂ} : IsAppellHumbertTrivialisation u 𝓛 T χ τ → c ≠ 0 → IsAppellHumbertTrivialisation u 𝓛 T χ fun v => c • τ v
  iso {g : ℕ} {X : AV g} {u : Unif X} {𝓛 𝓜 T χ τ} (j : 𝓛 ≅ 𝓜) : IsAppellHumbertTrivialisation u 𝓜 T χ τ → IsAppellHumbertTrivialisation u 𝓛 T χ fun v => homEv j.hom (τ v)
  tensor {g : ℕ} {X : AV g} {u : Unif X} {𝓛 T χ τ 𝓜 T' χ' τ'} : IsAppellHumbertTrivialisation u 𝓛 T χ τ → IsAppellHumbertTrivialisation u 𝓜 T' χ' τ' →
    IsAppellHumbertTrivialisation u (𝓛 ⊗ 𝓜) (T + T') (χ * χ') fun v => tensorEv (u.e v) (τ v) (τ' v)
  pow {g : ℕ} {X : AV g} {u : Unif X} {𝓛 T χ τ} (n : ℕ) : IsAppellHumbertTrivialisation u 𝓛 T χ τ →
    IsAppellHumbertTrivialisation u (𝓛.tensorPow n) ((n : ℂ) • T) (χ ^ n) fun v => powEv (u.e v) (τ v) n
  neg {g : ℕ} {X : AV g} {u : Unif X} {𝓛 T χ τ} : IsAppellHumbertTrivialisation u 𝓛 T χ τ →
    IsAppellHumbertTrivialisation u (pb (negMor X.f X.L) 𝓛) T (fun a => χ (-a)) fun v => pullEv (negMor X.f X.L) (u.e v) (τ (-v))
  nsmul {g : ℕ} {X : AV g} {u : Unif X} {𝓛 T χ τ} (n : ℕ) : IsAppellHumbertTrivialisation u 𝓛 T χ τ →
    IsAppellHumbertTrivialisation u (pb (X.L.schemeNsmul n) 𝓛) ((n ^ 2 : ℂ) • T) (fun a => χ (n • a)) fun v =>
      pullEv (X.L.schemeNsmul n) (u.e v) (τ (n • v))
  theta {g : ℕ} {X : AV g} {u : Unif X} {𝓛 : X.A.Modules} {T χ τ} (s : Γ(𝓛, ⊤)) : IsAppellHumbertTrivialisation u 𝓛 T χ τ → Theta u.Ω T χ fun v => τ v ⊤ s

def WeilRiemann : Prop := ∀ (g : ℕ) (X : AV g) (u : Unif X) (𝓛 : X.A.Modules) T χ τ (n : ℕ) (a b : HomologyBasisIndex g → ℤ) (c : ℂ),
  IsAppellHumbertTrivialisation u 𝓛 T χ τ → 0 < n →
  (IsLevelPairingValue X.f X.L 𝓛 n (u.pt (u.Ω fun i => (a i : ℝ) / n)) (u.pt (u.Ω fun i => (b i : ℝ) / n)) c ↔
    c = exp (2 * π * I * (inner ℂ (lat u.Ω a) (T (lat u.Ω b))).im / n))

structure StKernel : Prop where
  torsion {g : ℕ} {X : AV g} {u : Unif X} {𝓛 T χ τ} (n : ℕ) (b : HomologyBasisIndex g → ℤ) : IsAppellHumbertTrivialisation u 𝓛 T χ τ → 0 < n →
    (Nonempty (pb (translation X.f X.L (u.pt (u.Ω fun i => (b i : ℝ) / n))) 𝓛 ≅ 𝓛) ↔
      ∀ a, ∃ m : ℤ, (inner ℂ (lat u.Ω a) (T (lat u.Ω b))).im = n * m)
  unimodular {g : ℕ} {X : AV g} {u : Unif X} {𝓛 T χ τ} (d : ℕ) : IsAppellHumbertTrivialisation u 𝓛 T χ τ → 0 < d → X.KernelIs 𝓛 d →
    Integral u.Ω ((d : ℂ)⁻¹ • T) ∧ Unimodular u.Ω ((d : ℂ)⁻¹ • T)

structure StSections : Prop where
  eq_zero {g : ℕ} {X : AV g} {𝓛 : X.A.Modules} (s : Γ(𝓛, ⊤)) : IsInvertible 𝓛 →
    (∀ x : Pt X.f, ∃ ε, IsEv x.1 𝓛 ε ∧ ε ⊤ s = 0) → s = 0
  indep {g : ℕ} {X : AV g} {u : Unif X} {𝓛 : X.A.Modules} {τ} {m : ℕ} (σ : Fin m → Γ(𝓛, ⊤)) : IsInvertible 𝓛 →
    TrivOn Set.univ u.e 𝓛 τ → X.Indep σ → LinearIndependent ℂ fun i v => τ v ⊤ (σ i)
  coord {g : ℕ} {X : AV g} {𝓛 : X.A.Modules} {N : ℕ} (P : ProjPresentation 𝓛 X.f N) {x : CPt X.A} {ε} : IsEv x 𝓛 ε →
    (∃ i, ε ⊤ (P.σ i) ≠ 0) ∧ ∀ i,
      (ε ⊤ (P.σ i) ≠ 0 ↔ In (x ≫ P.toProj) (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ) (MvPolynomial.X i))) ∧
      ∀ j, ε ⊤ (P.σ i) ≠ 0 → val (x ≫ P.toProj) (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ) (MvPolynomial.X i))
        (Proj.awayToSection _ (MvPolynomial.X i) (ProjSpace.ratio ℂ N i j)) = ε ⊤ (P.σ j) / ε ⊤ (P.σ i)

def Polarised : Prop := ∀ (g : ℕ) (X : AV g) (𝓛 : X.A.Modules) (d : ℕ) (s : Γ(𝓛, ⊤)), IsInvertible 𝓛 → 0 < d → s ≠ 0 →
  X.KernelIs 𝓛 d → ∃ (u : Unif X) (χ : (HomologyBasisIndex g → ℤ) → ℂ) (τ : E g → SectionEvaluation₂ 𝓛), Principal u.Ω ∧ IsAppellHumbertTrivialisation u 𝓛 ((d : ℂ) • 1) χ τ

def StRiemannRoch : Prop := ∀ (g : ℕ) (X : AV g) (𝓛 : X.A.Modules) (d : ℕ) (s : Γ(𝓛, ⊤)), IsInvertible 𝓛 → 0 < d → s ≠ 0 →
  X.KernelIs 𝓛 d → ∃ σ : Fin (d ^ g) → Γ(𝓛, ⊤), X.Indep σ

def StKernelIs : Prop := ∀ (g : ℕ) (X : AV g) (u : Unif X) (𝓛 : X.A.Modules) (d : ℕ) χ τ, 0 < d → Principal u.Ω →
  IsAppellHumbertTrivialisation u 𝓛 ((d : ℂ) • 1) χ τ → X.KernelIs 𝓛 d

def ThetaAlgebraic : Prop := ∀ (g : ℕ) (X : AV g) (u : Unif X) (𝓛 : X.A.Modules) (d : ℕ) χ τ (s₀ : Γ(𝓛, ⊤)) (θ : E g → ℂ),
  0 < d → s₀ ≠ 0 → Principal u.Ω → IsAppellHumbertTrivialisation u 𝓛 ((d : ℂ) • 1) χ τ → Theta u.Ω ((d : ℂ) • 1) χ θ →
  ∃ s : Γ(𝓛, ⊤), ∀ v, θ v = τ v ⊤ s

end AbelianMotives.ClassicalResults₂.AppellHumbert₂

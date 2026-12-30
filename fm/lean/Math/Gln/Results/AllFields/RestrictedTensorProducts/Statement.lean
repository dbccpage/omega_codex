import Gln.Functoriality.Statements.Statements.LanglandsQuotients.Statement
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.CuspidalTransfers
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.LanglandsConverse

set_option autoImplicit false

open NumberField Filter Matrix PiTensorProduct NumberField.InfinitePlace.Completion
open scoped TensorProduct Classical

noncomputable section
namespace MainClauses.ArithmeticGeometry.FlathDecomposition
open RamanujanSelberg AutomorphicRepresentation
open LocalCorrespondence (lf)
open LanglandsQuotient (IsGKSubmodule)

def restricted {ι : Type} {Y : ι → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Module ℂ (Y i)] (e : ∀ i, Y i) : Submodule ℂ (⨂[ℂ] i, Y i) :=
  Submodule.span ℂ {t | ∃ y, (∀ᶠ i in cofinite, y i = e i) ∧ t = PiTensorProduct.tprod ℂ y}

def Universal : Prop := ∀ (ι Z : Type) (Y : ι → Type) [∀ i, AddCommGroup (Y i)] [∀ i, Module ℂ (Y i)] [AddCommGroup Z] [Module ℂ Z]
  (e : ∀ i, Y i) (m : (∀ i, Y i) → Z), (∀ y, (∀ᶠ i in cofinite, y i = e i) → ∀ i, IsLinearMap ℂ fun a => m (Function.update y i a)) →
  ∃! L : restricted e →ₗ[ℂ] Z, ∀ y (t : restricted e), (∀ᶠ i in cofinite, y i = e i) → t.1 = PiTensorProduct.tprod ℂ y → L t = m y

section
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {H : Type} [Group H]

variable (𝕜 n) in
structure IrreducibleGKModule where
  Q : Submodule ℂ (GL (Fin n) 𝕜 → ℂ)
  N : Submodule ℂ (GL (Fin n) 𝕜 → ℂ)
  smooth : ∀ f ∈ Q, SmoothAt (.id _) f ∧ FiniteDimensional ℂ (Submodule.span ℂ {f' | ∃ k ∈ UnitaryMatrices n 𝕜, f' = rt k f})
  irr : IsGKSubmodule N ∧ IsGKSubmodule Q ∧ N < Q ∧ ∀ U, IsGKSubmodule U → N ≤ U → U ≤ Q → U = N ∨ U = Q

def act (j : GL (Fin n) 𝕜 →* H) : UnitaryMatrices n 𝕜 ⊕ Matrix (Fin n) (Fin n) 𝕜 → (H → ℂ) → H → ℂ := Sum.elim (fun k => rt (j k.1)) (lie j)

def HasNonzeroGKModuleMap (j : GL (Fin n) 𝕜 →* H) (W V : Submodule ℂ (H → ℂ)) (N : Submodule ℂ (GL (Fin n) 𝕜 → ℂ)) (M : Set (GL (Fin n) 𝕜 → ℂ)) : Prop :=
  ∃ T : (GL (Fin n) 𝕜 → ℂ) →ₗ[ℂ] H → ℂ, (∃ f ∈ M, T f ∉ W) ∧ (∀ f ∈ N, T f ∈ W) ∧
    ∀ f ∈ M, T f ∈ V ∧ ∀ o, T (act (.id _) o f) - act j o (T f) ∈ W
end

variable (F : Type) [Field F] [NumberField F] (n : ℕ)
abbrev RealPlace := {w : InfinitePlace F // w.IsReal}
abbrev ComplexPlace := {w : InfinitePlace F // w.IsComplex}
abbrev Place := Pl F ⊕ RealPlace F ⊕ ComplexPlace F

structure Components where
  fin : ∀ v : Pl F, LocalCorrespondence.Irr (lf v) n
  re : RealPlace F → IrreducibleGKModule ℝ n
  co : ComplexPlace F → IrreducibleGKModule ℂ n

variable {F n}
abbrev realPlaceEmbedding₂ (w : RealPlace F) : GL (Fin n) ℝ →* G F n := infinitePlaceEmbedding w.1 (ringEquivRealOfIsReal w.2)
abbrev complexPlaceAdelicEmbedding (w : ComplexPlace F) : GL (Fin n) ℂ →* G F n := infinitePlaceEmbedding w.1 (ringEquivComplexOfIsComplex w.2)

namespace Components
variable (c : Components F n)
def V : Place F → ModuleCat.{0} ℂ
  | .inl v => .of ℂ (c.fin v).V
  | .inr (.inl w) => .of ℂ ((c.re w).Q ⧸ (c.re w).N.submoduleOf (c.re w).Q)
  | .inr (.inr w) => .of ℂ ((c.co w).Q ⧸ (c.co w).N.submoduleOf (c.co w).Q)
def HasLocalComponents (π : Rep F n) : Prop := (∀ v, π.Loc v (c.fin v).π) ∧ (∀ w, HasNonzeroGKModuleMap (realPlaceEmbedding₂ w) π.W π.V (c.re w).N (c.re w).Q) ∧
  ∀ w, HasNonzeroGKModuleMap (complexPlaceAdelicEmbedding w) π.W π.V (c.co w).N (c.co w).Q
def Iso (c' : Components F n) : Prop := (∀ v, (c.fin v).Iso (c'.fin v)) ∧ (∀ w, HasNonzeroGKModuleMap (.id _) (c'.re w).N (c'.re w).Q (c.re w).N (c.re w).Q) ∧
  ∀ w, HasNonzeroGKModuleMap (.id _) (c'.co w).N (c'.co w).Q (c.co w).N (c.co w).Q
def Rec (rec : LocalCorrespondence.Rec) (φ : Fam F n) : Prop := (∀ v, (rec _ _ (c.fin v)).Iso (φ.fin v)) ∧
  (∀ w, ArchimedeanLanglandsParameter.IsRealParameterOf (HasNonzeroGKModuleMap (.id _) (c.re w).N (c.re w).Q ⊥) (φ.inf w.1.embedding)) ∧
  ∀ w, ArchimedeanLanglandsParameter.IsComplexParameterOf (HasNonzeroGKModuleMap (.id _) (c.co w).N (c.co w).Q ⊥) (φ.inf w.1.embedding)
def Spherical (e : ∀ p, c.V p) : Prop := ∀ᶠ v in cofinite, e (.inl v) ≠ 0 ∧
  ∀ y : c.V (.inl v), (∀ k ∈ KO v n, (c.fin v).π k y = y) ↔ ∃ a : ℂ, y = a • e (.inl v)

structure IsProduct (π : Rep F n) (e : ∀ p, c.V p) (T : (⨂[ℂ] p, c.V p) →ₗ[ℂ] AdelicFunction F n) : Prop where
  onto : (restricted e).map T ⊔ π.W = π.V
  injective : ∀ t ∈ restricted e, T t ∈ π.W → t = 0
  finite (h : GL (Fin n) (FiniteAdeleRingOf F)) (g : ∀ v : Pl F, GL (Fin n) (v.adicCompletion F)) (y y' : ∀ p, c.V p) : (∀ᶠ p in cofinite, y p = e p) →
    (∀ v a b, (g v).val a b = h.val a b v) → (∀ v, y' (.inl v) = (c.fin v).π (g v) (y (.inl v))) → (∀ w, y' (.inr w) = y (.inr w)) →
    T (tprod ℂ y') - rt (finiteAdelicInclusion h) (T (tprod ℂ y)) ∈ π.W
  real (w o) (f f' : (c.re w).Q) (y : ∀ p, c.V p) : (∀ᶠ p in cofinite, y p = e p) → f'.1 = act (.id _) o f.1 →
    T (tprod ℂ (Function.update y (.inr (.inl w)) (Submodule.mkQ _ f'))) -
      act (realPlaceEmbedding₂ w) o (T (tprod ℂ (Function.update y (.inr (.inl w)) (Submodule.mkQ _ f)))) ∈ π.W
  complex (w o) (f f' : (c.co w).Q) (y : ∀ p, c.V p) : (∀ᶠ p in cofinite, y p = e p) → f'.1 = act (.id _) o f.1 →
    T (tprod ℂ (Function.update y (.inr (.inr w)) (Submodule.mkQ _ f'))) -
      act (complexPlaceAdelicEmbedding w) o (T (tprod ℂ (Function.update y (.inr (.inr w)) (Submodule.mkQ _ f)))) ∈ π.W
end Components

variable (F)
def Factorisation : Prop := ∀ n (π : Rep F n), π.Admissible ∧ (∃ c : Components F n, c.HasLocalComponents π) ∧ ∀ c : Components F n,
  (∀ e T, c.IsProduct π e T → c.HasLocalComponents π) ∧ (c.HasLocalComponents π → (∃ e, c.Spherical e) ∧ (∀ e, c.Spherical e → ∃ T, c.IsProduct π e T) ∧
    (∀ c', c'.HasLocalComponents π ↔ c.Iso c') ∧ ∀ π' : Rep F n, c.HasLocalComponents π' ↔ π'.IsoTo π.W π.V)

def Uniqueness (rec : LocalCorrespondence.Rec) : Prop := ∀ n (π : Rep F n), (∃ φ, π.Rec rec φ) ∧ ∀ φ, π.Rec rec φ → (∀ φ', π.Rec rec φ' ↔ φ.Iso φ') ∧
  (∀ c : Components F n, c.HasLocalComponents π ↔ c.Rec rec φ) ∧ ∀ π' : Rep F n, π'.Rec rec φ ↔ π'.IsoTo π.W π.V

def Result : Prop := Universal ∧ ∀ (F : Type) [Field F] [NumberField F], Factorisation F ∧ ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → Uniqueness F rec

end MainClauses.ArithmeticGeometry.FlathDecomposition

import Gln.Results.Clauses.EtaleCohomology.Mixed.Defs
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.ExtFunctoriality

set_option autoImplicit false

noncomputable section

open CategoryTheory Limits Abelian Opposite Function

namespace MainClauses.ArithmeticGeometry.Mixed

section

variable {G K : Type} [Field K] (P : ℤ → OperatorSpace G K → Prop)

structure IsClass : Prop where
  sq {w T V} : OperatorSpace.IsSubquotient T V → P w V → P w T
  zero {w} {T : OperatorSpace G K} : Subsingleton T.V → P w T
  pair {w} {A B C : OperatorSpace G K} (φ : A.V →ₗ[K] B.V) (ψ : A.V →ₗ[K] C.V) : A.IsMap B φ → A.IsMap C ψ → (∀ x, φ x = 0 → ψ x = 0 → x = 0) → P w B → P w C → P w A
  finite {w T} : P w T → Module.Finite K T.V

def IsMixed (b : ℤ) (A : OperatorSpace G K) : Prop := ∃ W, A.IsFiltration P W ∧ W b = ⊤

end

structure St_Filt : Prop where
  inj {G K : Type} [Field K] {A B : OperatorSpace G K} (φ : A.V →ₗ[K] B.V) : A.IsMap B φ → Injective φ → A.IsSubquotient B
  surj {G K : Type} [Field K] {A B : OperatorSpace G K} (φ : A.V →ₗ[K] B.V) : A.IsMap B φ → Surjective φ → B.IsSubquotient A
  trans {G K : Type} [Field K] {A B C : OperatorSpace G K} : A.IsSubquotient B → B.IsSubquotient C → A.IsSubquotient C
  graded {G K : Type} [Field K] {A : OperatorSpace G K} (W W' : Submodule K A.V) : W' ≤ W → (∀ g, ∀ x ∈ W, A.act g x ∈ W) → (∀ g, ∀ x ∈ W', A.act g x ∈ W') →
    ∃ T, A.IsQuotient T W W'
  sq {G K : Type} [Field K] {P} (_ : IsClass P) {b} {A B : OperatorSpace G K} : A.IsSubquotient B → IsMixed P b B → IsMixed P b A
  zero {G K : Type} [Field K] {P} (_ : IsClass P) {b} {A : OperatorSpace G K} : Subsingleton A.V → IsMixed P b A
  ext {G K : Type} [Field K] {P} (_ : IsClass P) {b} {A B C : OperatorSpace G K} (φ : A.V →ₗ[K] B.V) (ψ : B.V →ₗ[K] C.V) : A.IsMap B φ → B.IsMap C ψ → Exact φ ψ →
    IsMixed P (b - 1) A → P b C → IsMixed P b B
  finite {G K : Type} [Field K] {P} (_ : IsClass P) {b} {A : OperatorSpace G K} : IsMixed P b A → Module.Finite K A.V

namespace Tower

variable {G : Type} {ℓ : ℕ} [Fact ℓ.Prime] (A B : Tower G ℓ)

structure Lawful : Prop where
  refl (n x) : A.red (le_refl n) x = x
  trans {n m k} (h : m ≤ n) (h' : k ≤ m) (x) : A.red h' (A.red h x) = A.red (h'.trans h) x
  act (g) {n m} (h : m ≤ n) (x) : A.red h (A.act g n x) = A.act g m (A.red h x)

structure IsHom (u : ∀ n, A.M n →ₗ[ℤ_[ℓ]] B.M n) : Prop where
  left : A.Lawful
  right : B.Lawful
  red {n m} (h : m ≤ n) (x) : B.red h (u n x) = u m (A.red h x)
  act (g n x) : u n (A.act g n x) = B.act g n (u n x)

def IsFinite : Prop := ∀ n, Finite (A.M n)

def Iso : Prop := ∃ u, A.IsHom B u ∧ ∀ n, Bijective (u n)

def Lifts : Prop := ∃ N : ℕ, ∀ n (y : A.M n), ∃ x : A.lim, x.1 n = (ℓ : ℤ_[ℓ]) ^ N • y

variable (P : ℤ → OperatorSpace G ℚ_[ℓ] → Prop) (w : ℤ)

def IsPure : Prop := A.IsFinite ∧ P w A.space

def IsMixed : Prop := A.IsFinite ∧ Mixed.IsMixed P w A.space

end Tower

open Tower in
structure St_Tow (G : Type) (ℓ : ℕ) [Fact ℓ.Prime] : Prop where
  apply {A B : Tower G ℓ} {u} : A.IsHom B u → ∀ x n, (A.limMap B u x).1 n = u n (x.1 n)
  act {A : Tower G ℓ} : A.Lawful → ∀ g x n, (A.limMap A (A.act g) x).1 n = A.act g n (x.1 n)
  map {A B : Tower G ℓ} {u} : A.IsHom B u → A.space.IsMap B.space (A.spaceMap B u)
  comp {A B C : Tower G ℓ} {u v} : A.IsHom B u → B.IsHom C v → A.IsHom C (fun n => v n ∘ₗ u n) ∧ A.spaceMap C (fun n => v n ∘ₗ u n) = B.spaceMap C v ∘ₗ A.spaceMap B u
  exact {A B C : Tower G ℓ} {u v} : A.IsHom B u → B.IsHom C v → A.IsFinite → (∀ n, Exact (u n) (v n)) → Exact (A.spaceMap B u) (B.spaceMap C v)
  inj {A B : Tower G ℓ} {u} : A.IsHom B u → (∀ n, Injective (u n)) → Injective (A.spaceMap B u)
  surj {A B : Tower G ℓ} {u} : A.IsHom B u → A.IsFinite → (∀ n, Surjective (u n)) → Surjective (A.spaceMap B u)
  symm {A B : Tower G ℓ} : A.Iso B → B.Iso A
  trans {A B C : Tower G ℓ} : A.Iso B → B.Iso C → A.Iso C
  iso {A B : Tower G ℓ} : A.Iso B → A.space.Iso B.space ∧ (A.Lifts → B.Lifts)
  pure_inj {P} (_ : IsClass P) {w} {A B : Tower G ℓ} {u} : A.IsHom B u → (∀ n, Injective (u n)) → B.IsPure P w → A.IsPure P w
  pure_zero {P} (_ : IsClass P) {w} {A : Tower G ℓ} : (∀ n, Subsingleton (A.M n)) → A.IsPure P w
  pure_pi {P} (_ : IsClass P) {w} {ι : Type} [Finite ι] {A : Tower G ℓ} {B : ι → Tower G ℓ} {u : ∀ a n, A.M n →ₗ[ℤ_[ℓ]] (B a).M n} :
    (∀ a, A.IsHom (B a) (u a)) → (∀ n x, (∀ a, u a n x = 0) → x = 0) → (∀ a, (B a).IsPure P w) → A.IsPure P w
  mixed_inj {P} (_ : IsClass P) {w} {A B : Tower G ℓ} {u} : A.IsHom B u → (∀ n, Injective (u n)) → B.IsMixed P w → A.IsMixed P w
  mixed_surj {P} (_ : IsClass P) {w} {A B : Tower G ℓ} {u} : A.IsHom B u → (∀ n, Surjective (u n)) → A.IsMixed P w → B.IsMixed P w
  mixed_pure {P} (_ : IsClass P) {w} {A : Tower G ℓ} : A.IsPure P w → A.IsMixed P w
  mixed_ext {P} (_ : IsClass P) {w} {A B C : Tower G ℓ} {u v} : A.IsHom B u → B.IsHom C v → (∀ n, Exact (u n) (v n)) →
    A.IsMixed P (w - 1) → C.IsPure P w → B.IsMixed P w

def zmodPowSystem (ℓ : ℕ) [Fact ℓ.Prime] : ℕᵒᵖ ⥤ ModuleCat.{0} ℤ_[ℓ] where
  obj n := EtaleCohomologyTheory.Zn ℓ n.unop
  map h := EtaleCohomologyTheory.Zn.r (leOfHom h.unop)
  map_id n := EtaleCohomologyTheory.zn_r_refl n.unop
  map_comp _ _ := (EtaleCohomologyTheory.zn_r_comp _ _).symm

section

variable {ℓ : ℕ} [Fact ℓ.Prime] {C₀ C : Type 1} [Category.{1} C₀] [Category.{1} C] [Abelian C₀] [Abelian C]

structure ExactFunctorData (C₀ C : Type 1) [Category.{1} C₀] [Category.{1} C] [Abelian C₀] [Abelian C] where
  F : C₀ ⥤ C
  add : F.Additive
  lex : PreservesFiniteLimits F
  auxiliaryDatum : PreservesFiniteColimits F

attribute [local instance] ExactFunctorData.add ExactFunctorData.lex ExactFunctorData.auxiliaryDatum

def ExactFunctorData.exactFunctorOnComplexes (E : ExactFunctorData C₀ C) : ExactFunctorData (CochainComplex C₀ ℤ) (CochainComplex C ℤ) where
  F := E.F.mapHomologicalComplex _
  add := inferInstance
  lex := ⟨fun J _ _ => HomologicalComplex.preservesLimitsOfShape_of_eval _ fun i =>
    inferInstanceAs (PreservesLimitsOfShape J (HomologicalComplex.eval C₀ _ i ⋙ E.F))⟩
  auxiliaryDatum := ⟨fun J _ _ => HomologicalComplex.preservesColimitsOfShape_of_eval _ fun i =>
    inferInstanceAs (PreservesColimitsOfShape J (HomologicalComplex.eval C₀ _ i ⋙ E.F))⟩

variable [Linear ℤ_[ℓ] C]

variable (ℓ C₀ C) in
structure Act (G : Type) where
  p : ExactFunctorData C₀ C
  σ : G → ExactFunctorData C C
  lin : ∀ g, (σ g).F.Linear ℤ_[ℓ]
  e : ∀ g, p.F ⋙ (σ g).F ≅ p.F

attribute [local instance] Act.lin

variable {G : Type} (α : Act ℓ C₀ C G)

def Act.actionOnComplexes : Act ℓ (CochainComplex C₀ ℤ) (CochainComplex C ℤ) G where
  p := α.p.exactFunctorOnComplexes
  σ g := (α.σ g).exactFunctorOnComplexes
  lin g := inferInstanceAs (((α.σ g).F.mapHomologicalComplex _).Linear ℤ_[ℓ])
  e g := Functor.mapHomologicalComplexCompIso (α.e g) _

def Act.ext [HasExt.{0} C] (A : C₀) (B : ℕᵒᵖ ⥤ C₀) (i : ℕ) : Tower G ℓ where
  M n := .of ℤ_[ℓ] (Ext.{0} (α.p.F.obj A) (α.p.F.obj (B.obj (op n))) i)
  red h := (Ext.mk₀ (α.p.F.map (B.map (homOfLE h).op))).postcompOfLinear ℤ_[ℓ] _ (add_zero i)
  act g n := (Ext.mk₀ ((α.e g).hom.app (B.obj (op n)))).postcompOfLinear ℤ_[ℓ] _ (add_zero i) ∘ₗ
    (Ext.mk₀ ((α.e g).inv.app A)).precompOfLinear ℤ_[ℓ] _ (zero_add i) ∘ₗ (α.σ g).F.mapExtLinearMap ℤ_[ℓ] _ _ i

variable [IsGrothendieckAbelian.{0} C₀] [IsGrothendieckAbelian.{0} C]

structure Act.ExtLaws : Prop where
  lawful (A B i) : (α.ext A B i).Lawful
  pre {A' A : C₀} (B) {j i k : ℕ} (y : Ext.{0} A' A j) (h : j + i = k) :
    (α.ext A B i).IsHom (α.ext A' B k) fun _ => (y.mapExactFunctor α.p.F).precompOfLinear ℤ_[ℓ] _ h
  post (A : C₀) {B B' : ℕᵒᵖ ⥤ C₀} {j i k : ℕ} (y : ∀ n, Ext.{0} (B.obj n) (B'.obj n) j) (h : i + j = k) :
    (∀ n m (a : n ⟶ m), (y n).comp (Ext.mk₀ (B'.map a)) (add_zero j) = (Ext.mk₀ (B.map a)).comp (y m) (zero_add j)) →
    (α.ext A B i).IsHom (α.ext A B' k) fun n => ((y (op n)).mapExactFunctor α.p.F).postcompOfLinear ℤ_[ℓ] _ h
  iso {A' A : C₀} {B B' : ℕᵒᵖ ⥤ C₀} (i) : (A ≅ A') → (B ≅ B') → (α.ext A B i).Iso (α.ext A' B' i)

end

def ForAll (Q : ∀ {ℓ : ℕ} [Fact ℓ.Prime] {C₀ C : Type 1} [Category.{1} C₀] [Category.{1} C] [Abelian C₀] [Abelian C] [Linear ℤ_[ℓ] C] {G : Type}
    (_ : Act ℓ C₀ C G) [IsGrothendieckAbelian.{0} C₀] [IsGrothendieckAbelian.{0} C], Prop) : Prop :=
  ∀ {ℓ : ℕ} [Fact ℓ.Prime] {C₀ C : Type 1} [Category.{1} C₀] [Category.{1} C] [Abelian C₀] [Abelian C] [Linear ℤ_[ℓ] C] {G : Type}
    (α : Act ℓ C₀ C G) [IsGrothendieckAbelian.{0} C₀] [IsGrothendieckAbelian.{0} C], Q α

def St_Ext : Prop := ForAll fun α => α.ExtLaws
def TowerLimitLaws : Prop := ∀ (G : Type) (ℓ : ℕ) [Fact ℓ.Prime], St_Tow G ℓ

end MainClauses.ArithmeticGeometry.Mixed

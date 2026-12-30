import Gln.Reciprocity.AllWeights.EtaleCohomology.WeightMonodromy.CohomologyStatements
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.DerivedAdjunction

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Abelian TensorProduct UnitarySimilitudeShimura ReciprocityAllWeights.EtaleCohomologyOfVarieties
open scoped Classical

namespace MainClauses.ArithmeticGeometry.Mixed

structure OperatorSpace (G K : Type) [Field K] where
  V : ModuleCat.{0} K
  act : G → Module.End K V

namespace OperatorSpace

variable {G K : Type} [Field K] (A B : OperatorSpace G K)

def IsMap (φ : A.V →ₗ[K] B.V) : Prop := ∀ g x, φ (A.act g x) = B.act g (φ x)

def Iso : Prop := ∃ e : A.V ≃ₗ[K] B.V, A.IsMap B e.toLinearMap

def IsQuotient (W W' : Submodule K A.V) : Prop :=
  ∃ p : A.V →ₗ[K] B.V, W.map p = ⊤ ∧ W ⊓ LinearMap.ker p = W' ∧ ∀ g, ∀ x ∈ W, A.act g x ∈ W ∧ p (A.act g x) = B.act g (p x)

def IsSubquotient : Prop := ∃ W W', B.IsQuotient A W W'

def pi {n : ℕ} (C : Fin n → OperatorSpace G K) : OperatorSpace G K := ⟨.of K (∀ a, (C a).V), fun g => LinearMap.piMap fun a => (C a).act g⟩

def twist (χ : G → K) : OperatorSpace G K := ⟨A.V, fun g => χ g • A.act g⟩

def IsFiltration (P : ℤ → OperatorSpace G K → Prop) (W : ℤ → Submodule K A.V) : Prop :=
  (∃ a, W a = ⊥) ∧ (∃ b, W b = ⊤) ∧ ∀ w, ∃ T, A.IsQuotient T (W w) (W (w - 1)) ∧ P w T

def HasMatrix {ℓ r : ℕ} [Fact ℓ.Prime] [Group G] (A : OperatorSpace G ℚ_[ℓ]) (ρ : G →* GL (Fin r) (PadicAlgCl ℓ)) : Prop :=
  ∃ b : Module.Basis (Fin r) ℚ_[ℓ] A.V, ∀ g, (ρ g).val = (LinearMap.toMatrix b b (A.act g)).map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ))

end OperatorSpace

structure Tower (G : Type) (ℓ : ℕ) [Fact ℓ.Prime] where
  M : ℕ → ModuleCat.{0} ℤ_[ℓ]
  red : ∀ {n m : ℕ}, m ≤ n → (M n →ₗ[ℤ_[ℓ]] M m)
  act : G → ∀ n, M n →ₗ[ℤ_[ℓ]] M n

namespace Tower

variable {G : Type} {ℓ : ℕ} [Fact ℓ.Prime] (A B : Tower G ℓ)

def lim : Submodule ℤ_[ℓ] (∀ n, A.M n) :=
  ⨅ (n) (m) (h : m ≤ n), LinearMap.eqLocus (A.red h ∘ₗ LinearMap.proj n) (LinearMap.proj m)

def limMap (u : ∀ n, A.M n →ₗ[ℤ_[ℓ]] B.M n) : A.lim →ₗ[ℤ_[ℓ]] B.lim :=
  if h : ∀ x ∈ A.lim, LinearMap.piMap u x ∈ B.lim then (LinearMap.piMap u).restrict h else 0

def space : OperatorSpace G ℚ_[ℓ] := ⟨.of ℚ_[ℓ] (ℚ_[ℓ] ⊗[ℤ_[ℓ]] A.lim), fun g => (A.limMap A (A.act g)).baseChange ℚ_[ℓ]⟩

def spaceMap (u : ∀ n, A.M n →ₗ[ℤ_[ℓ]] B.M n) : A.space.V →ₗ[ℚ_[ℓ]] B.space.V := (A.limMap B u).baseChange ℚ_[ℓ]

end Tower

section

open EtaleCohomologyTheory

variable (Λ : Type) [CommRing Λ] {X Y : Scheme.{0}}

abbrev sub (U : X.Opens) : Sh Λ X ⥤ Sh Λ X := pb Λ U.ι ⋙ etaleLowerShriek U.ι Λ

def subι (U : X.Opens) : sub Λ U ⟶ 𝟭 _ := (shriekPullbackAdj U.ι Λ).counit

variable {Λ}

def subPull (γ : Y ⟶ X) (U : X.Opens) (V : Y.Opens) (F : Sh Λ X) : (pb Λ γ).obj ((sub Λ U).obj F) ⟶ (sub Λ V).obj ((pb Λ γ).obj F) :=
  if h : ∃ a, a ≫ (subι Λ V).app _ = (pb Λ γ).map ((subι Λ U).app F) then h.choose else 0

abbrev RelativeEtaleCohomology₂ (U : X.Opens) (M : ModuleCat.{0} Λ) (i : ℕ) : Type := Ext (one Λ X) ((sub Λ U).obj ((cst Λ X).obj M)) i

def RelativeEtaleCohomology₂.map (U : X.Opens) {M N : ModuleCat.{0} Λ} (a : M ⟶ N) (i : ℕ) : RelativeEtaleCohomology₂ U M i →ₗ[Λ] RelativeEtaleCohomology₂ U N i :=
  (Ext.mk₀ ((sub Λ U).map ((cst Λ X).map a))).postcompOfLinear Λ _ (add_zero i)

def RelativeEtaleCohomology₂.pull (γ : Y ⟶ X) (U : X.Opens) (V : Y.Opens) (M : ModuleCat.{0} Λ) (i : ℕ) : RelativeEtaleCohomology₂ U M i →ₗ[Λ] RelativeEtaleCohomology₂ V M i :=
  (Ext.mk₀ (subPull γ U V _ ≫ (sub Λ V).map ((constantSheafPullbackIso Λ γ).hom.app M))).postcompOfLinear Λ _ (add_zero i) ∘ₗ
    (Ext.mk₀ ((constantSheafPullbackIso Λ γ).inv.app (ModuleCat.of Λ Λ))).precompOfLinear Λ _ (zero_add i) ∘ₗ (pb Λ γ).mapExtLinearMap Λ _ _ i

def RelativeEtaleCohomology₂.forget (U : X.Opens) (M : ModuleCat.{0} Λ) (i : ℕ) : RelativeEtaleCohomology₂ U M i →ₗ[Λ] ConstantSheafCohomology X M i :=
  (Ext.mk₀ ((subι Λ U).app ((cst Λ X).obj M))).postcompOfLinear Λ _ (add_zero i)

end

variable {k : CharactersWithLocalConditions.Fld} {X Y : Scheme.{0}} (f : X ⟶ Spec (.of k)) (U : X.Opens) (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ)

abbrev fibre : Scheme.{0} := bc f (algebraMap k CharactersWithLocalConditions.Qb)

abbrev fibreOpen : (fibre f).Opens := (Limits.pullback.fst f (spectrumMap₂ (algebraMap k CharactersWithLocalConditions.Qb)) : fibre f ⟶ X) ⁻¹ᵁ U

abbrev gal (g : Gal(CharactersWithLocalConditions.Qb/k)) : fibre f ⟶ fibre f := galMap f (algebraMap k CharactersWithLocalConditions.Qb) (g : CharactersWithLocalConditions.Qb →+* CharactersWithLocalConditions.Qb)

def cohomology : OperatorSpace Gal(CharactersWithLocalConditions.Qb/k) ℚ_[ℓ] := ⟨(EtaleCohomologyTheory.W ℓ).H (fibre f) i, fun g => (EtaleCohomologyTheory.W ℓ).pull (gal f g) i⟩

def relTower : Tower Gal(CharactersWithLocalConditions.Qb/k) ℓ where
  M n := .of ℤ_[ℓ] (RelativeEtaleCohomology₂ (fibreOpen f U) (EtaleCohomologyTheory.Zn ℓ n) i)
  red h := RelativeEtaleCohomology₂.map _ (EtaleCohomologyTheory.Zn.r h) i
  act g n := RelativeEtaleCohomology₂.pull (gal f g) _ _ (EtaleCohomologyTheory.Zn ℓ n) i

variable (k) in
def cyclotomic (g : Gal(CharactersWithLocalConditions.Qb/k)) : ℚ_[ℓ] := ((cyclotomicCharacter CharactersWithLocalConditions.Qb ℓ g.toRingEquiv : ℤ_[ℓ]ˣ) : ℤ_[ℓ])

variable {ℓ}

def negTateTwist (A : OperatorSpace Gal(CharactersWithLocalConditions.Qb/k) ℚ_[ℓ]) (m : ℤ) : OperatorSpace Gal(CharactersWithLocalConditions.Qb/k) ℚ_[ℓ] := A.twist fun g => (cyclotomic k ℓ g)⁻¹ ^ m

variable (k) in
structure Variety where
  Y : Scheme.{0}
  g : Y ⟶ Spec (.of k)
  d : ℕ
  variety : IsVariety d g

def IsSeparatedOfFiniteType {S : Scheme.{0}} (f : X ⟶ S) : Prop := IsSeparated f ∧ LocallyOfFiniteType f ∧ QuasiCompact f

end MainClauses.ArithmeticGeometry.Mixed

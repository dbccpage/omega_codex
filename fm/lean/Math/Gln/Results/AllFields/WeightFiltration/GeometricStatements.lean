import Gln.Results.AllFields.WeightFiltration.Defs
import Gln.Results.Clauses.EtaleCohomology.Mixed.GeometricSteps

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Abelian Opposite Function EtaleCohomologyTheory NumberField

namespace MainClauses.ArithmeticGeometry.Mixed

def IsGlued {X M M₁ M₂ : Scheme.{0}} (m : M ⟶ X) (m₁ : M₁ ⟶ X) (m₂ : M₂ ⟶ X) : Prop :=
  ∃ (N₁ N₂ N : Scheme.{0}) (a₁ : N₁ ⟶ M) (a₂ : N₂ ⟶ M) (p₁ : N₁ ⟶ M₁) (p₂ : N₂ ⟶ M₂) (n₁ n₂ : ℕ) (t₁ : Fin n₁ → Γ(N₁, ⊤)) (t₂ : Fin n₂ → Γ(N₂, ⊤))
    (b₁ : N ⟶ N₁) (b₂ : N ⟶ N₂), IsClosedImmersion a₁ ∧ IsClosedImmersion a₂ ∧ Set.range a₁ ∪ Set.range a₂ = Set.univ ∧ IsAff p₁ t₁ ∧ IsAff p₂ t₂ ∧
    a₁ ≫ m = p₁ ≫ m₁ ∧ a₂ ≫ m = p₂ ≫ m₂ ∧ IsPullback b₁ b₂ a₁ a₂ ∧ IsPullback (b₁ ≫ p₁) (b₂ ≫ p₂) m₁ m₂

def St_AffGeom : Prop := ∀ (κ : Type) [Field κ] {X M₁ M₂ : Scheme.{0}} (f : X ⟶ Sp κ) [IsAffine M₁] [IsAffine M₂] (m₁ : M₁ ⟶ X) (m₂ : M₂ ⟶ X)
  [LocallyOfFiniteType m₁] [LocallyOfFiniteType m₂], IsSeparatedOfFiniteType f → ∃ (M : Scheme.{0}) (m : M ⟶ X), IsAffine M ∧ LocallyOfFiniteType m ∧ IsGlued m m₁ m₂

def IsAcyclicOn {X M : Scheme.{0}} (U : X.Opens) (m : M ⟶ X) : Prop := (∀ y, m y ∈ U) ∧
  ∀ (Λ : Type) [CommRing Λ] {l n : ℕ} [Coef Λ l n] {T T' : Scheme.{0}} [IsQuasiCompactSeparated T] (t : T ⟶ X) (t' : T' ⟶ M) (m' : T' ⟶ T), Inv l T → (∀ y, t y ∈ U) →
    IsPullback t' m' m t → ∀ i, Bijective (ConstantSheafCohomology.pull m' (ModuleCat.of Λ Λ) i)

def St_AffCoh : Prop := ∀ (κ : Type) [Field κ] {X M M₁ M₂ : Scheme.{0}} (f : X ⟶ Sp κ) [IsAffine M] [IsAffine M₁] [IsAffine M₂] (m : M ⟶ X) (m₁ : M₁ ⟶ X) (m₂ : M₂ ⟶ X)
  (U₁ U₂ : X.Opens), IsSeparatedOfFiniteType f → IsGlued m m₁ m₂ → IsAcyclicOn U₁ m₁ → IsAcyclicOn U₂ m₂ → IsAcyclicOn (U₁ ⊔ U₂) m

def IsEmbedded {S M A : Scheme.{0}} (f : M ⟶ S) (V : M.Opens) (a : A ⟶ S) (W : A.Opens) : Prop :=
  ∃ (L : Scheme.{0}) (e : M ⟶ A) (l : L ⟶ A) (N : ℕ) (t : Fin N → Γ(L, ⊤)), IsClosedImmersion e ∧ IsClosedImmersion l ∧ e ≫ a = f ∧ IsAff (l ≫ a) t ∧
    e ⁻¹' Set.range l = (V : Set M)ᶜ ∧ (W : Set A) = (Set.range e ∪ Set.range l)ᶜ

def St_Embed : Prop := ∀ (κ : Type) [Field κ] {M : Scheme.{0}} [IsAffine M] (f : M ⟶ Sp κ) [LocallyOfFiniteType f] (V : M.Opens),
  ∃ (A : Scheme.{0}) (a : A ⟶ Sp κ) (N : ℕ) (t : Fin N → Γ(A, ⊤)) (W : A.Opens), IsAff a t ∧ (W : Set A).Nonempty ∧ IsEmbedded f V a W

section

variable {Y : Scheme.{0}} (Q : ∀ Z : Scheme.{0}, (Z ⟶ Y) → Prop)

structure IsFamily : Prop where
  closed (Z i) : Q Z i → IsClosedImmersion i
  top : Q Y (𝟙 Y)
  inter (Z i Z' i') : Q Z i → Q Z' i' → ∃ Z'' i'', Q Z'' i'' ∧ Set.range i'' = Set.range i ∩ Set.range i'

def IsCovered (U : Y.Opens) : Prop := ∃ (n : ℕ) (Z : Fin n → Scheme.{0}) (i : ∀ a, Z a ⟶ Y), (∀ a, Q _ (i a)) ∧ (U : Set Y)ᶜ = ⋃ a, Set.range (i a)

inductive IsSum (Λ : Type) [CommRing Λ] : (Sh Λ Y ⥤ Sh Λ Y) → Prop
  | res (Z i) : Q Z i → IsSum Λ (res Λ i)
  | zero (P) : IsZero P → IsSum Λ P
  | add (P P') : IsSum Λ P → IsSum Λ P' → IsSum Λ (P ⊞ P')
  | iso (P P') : (P ≅ P') → IsSum Λ P → IsSum Λ P'

def IsSmoothFamily {κ : Type} [Field κ] (g : Y ⟶ Spec (.of κ)) : Prop := IsFamily Q ∧ ∀ Z i, Q Z i → ∃ d, ReciprocityAllWeights.EtaleCohomologyOfVarieties.IsVariety d (i ≫ g)

end

def St_Koszul : Prop := ∀ (Λ : Type) [CommRing Λ] {Y : Scheme.{0}} (Q), IsFamily Q → ∀ U : Y.Opens, IsCovered Q U →
  ∃ (K : Sh Λ Y ⥤ CochainComplex (Sh Λ Y) ℤ) (ε : sub Λ U ⟶ K ⋙ HomologicalComplex.eval _ _ 0) (N : ℕ),
    (∀ F, IsResolution (A := K.obj F) (ε.app F) N) ∧ ∀ q, IsSum Q Λ (K ⋙ HomologicalComplex.eval _ _ q)

def St_Config : Prop := ∀ (κ : Type) [Field κ] [CharZero κ] {A : Scheme.{0}} (a : A ⟶ Sp κ) (N : ℕ) (t : Fin N → Γ(A, ⊤)) (W : A.Opens), IsAff a t → (W : Set A).Nonempty →
  ∃ (Y O : Scheme.{0}) (g : Y ⟶ Sp κ) (Q : ∀ Z : Scheme.{0}, (Z ⟶ Y) → Prop) (j : O ⟶ Y) (_ : IsOpenImmersion j) (W' : Y.Opens) (π : O ⟶ A),
    IsSmoothFamily Q g ∧ IsCovered Q j.opensRange ∧ IsCovered Q W' ∧ j ≫ g = π ≫ a ∧ j ⁻¹ᵁ W' = π ⁻¹ᵁ W ∧ IsModif a N π W

section

variable {k : CharactersWithLocalConditions.Fld} {X : Scheme.{0}} (f : X ⟶ Spec (.of k)) (ℓ : ℕ) [Fact ℓ.Prime]

def chi (k : CharactersWithLocalConditions.Fld) (d : ℕ) (g : Gal(CharactersWithLocalConditions.Qb/k)) : ℤ_[ℓ] := ((cyclotomicCharacter CharactersWithLocalConditions.Qb ℓ g.toRingEquiv : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) ^ d

def IsDual (d : ℕ) (S : Sh ℤ_[ℓ] X ⥤ Sh ℤ_[ℓ] X) : Prop :=
  (∀ i j, i + j = 2 * d → ∃ b, ((galAct f ℓ).ext (S.obj (one _ X)) (constantZModSheaves ℓ X) i).IsPairing ((galAct f ℓ).ext (one _ X) (constantZModSheaves ℓ X ⋙ S) j) (chi ℓ k d) b ∧
    ∀ n, Bijective (b n)) ∧ ∀ i n, 2 * d < i → Subsingleton (((galAct f ℓ).ext (S.obj (one _ X)) (constantZModSheaves ℓ X) i).M n)

end

def St_Adj : Prop := ∀ (k : CharactersWithLocalConditions.Fld) (ℓ : ℕ) [Fact ℓ.Prime] {X Y : Scheme.{0}} (f : X ⟶ Spec (.of k)) (b : Y ⟶ X) (m : ℕ),
  (IsClosedImmersion b → ∀ A B, ((galAct f ℓ).ext A (B ⋙ push _ b) m).Iso ((galAct (b ≫ f) ℓ).ext ((pb _ b).obj A) B m)) ∧
  ∀ [IsOpenImmersion b] (B), ((galAct f ℓ).ext ((sub _ b.opensRange).obj (one _ X)) B m).Iso ((galAct (b ≫ f) ℓ).ext (one _ Y) (B ⋙ pb _ b) m)

def St_PairRes : Prop := ∀ (k : CharactersWithLocalConditions.Fld) (ℓ : ℕ) [Fact ℓ.Prime] (Y : Variety k) {Z : Scheme.{0}} (c : Z ⟶ Y.Y) [IsClosedImmersion c], IsDual Y.g ℓ Y.d (res _ c)

def St_PairSub : Prop := ∀ (k : CharactersWithLocalConditions.Fld) (ℓ : ℕ) [Fact ℓ.Prime] (Y : Variety k) (U : Y.Y.Opens), IsDual Y.g ℓ Y.d (sub _ U)

def PoincareDualityWithGaloisAction : Prop := ∀ (k : CharactersWithLocalConditions.Fld) (ℓ : ℕ) [Fact ℓ.Prime] (Y : Variety k) (i j : ℕ), i + j = 2 * Y.d →
  Module.Finite ℚ_[ℓ] (cohomology Y.g ℓ i).V ∧ (∀ g, Bijective ((cohomology Y.g ℓ i).act g)) ∧
  ∃ β : (cohomology Y.g ℓ i).V →ₗ[ℚ_[ℓ]] (cohomology Y.g ℓ j).V →ₗ[ℚ_[ℓ]] ℚ_[ℓ], Bijective β ∧
    ∀ g x y, cyclotomic k ℓ g ^ Y.d * β ((cohomology Y.g ℓ i).act g x) ((cohomology Y.g ℓ j).act g y) = β x y

def St_Class : Prop := ∀ (k : CharactersWithLocalConditions.Fld) (ℓ : ℕ) [Fact ℓ.Prime], IsClass (IsMotivic (k := k) (ℓ := ℓ)) ∧
  ∀ (Y : Variety k) (j : ℕ) (m : ℤ), IsMotivic (j + 2 * m) (negTateTwist (cohomology Y.g ℓ j) m)

def St_Pure : Prop := ∀ (k : CharactersWithLocalConditions.Fld) (ℓ : ℕ) [Fact ℓ.Prime] {Y : Scheme.{0}} (g : Y ⟶ Spec (.of k)) (Q), IsSmoothFamily Q g → ∀ S S', IsSum Q ℤ_[ℓ] S → IsSum Q ℤ_[ℓ] S' →
  ∀ m : ℕ, ((galAct g ℓ).ext (S.obj (one _ Y)) (constantZModSheaves ℓ Y ⋙ S') m).IsPure IsMotivic m

def St_Master : Prop := ∀ (k : CharactersWithLocalConditions.Fld) (ℓ : ℕ) [Fact ℓ.Prime] {Y O : Scheme.{0}} (g : Y ⟶ Spec (.of k)) (Q) (j : O ⟶ Y) [IsOpenImmersion j] (W : Y.Opens),
  IsSmoothFamily Q g → IsCovered Q j.opensRange → IsCovered Q W → ∀ i, ∃ b, (relTower (j ≫ g) (j ⁻¹ᵁ W) ℓ i).IsMixed IsMotivic b

structure St_Over (k : CharactersWithLocalConditions.Fld) (ℓ : ℕ) [Fact ℓ.Prime] : Prop where
  exc {X Y : Scheme.{0}} (f : X ⟶ Spec (.of k)) (π : Y ⟶ X) (V) : IsSeparatedOfFiniteType f → IsRelProj f π → IsIso (π ∣_ V) → ∀ i n, Bijective (relPull f ℓ π rfl V (π ⁻¹ᵁ V) i n)
  inj {X Y : Scheme.{0}} (f : X ⟶ Spec (.of k)) (d) (π : Y ⟶ X) (W V) : IsSeparatedOfFiniteType f → SmoothOfRelativeDimension d f → IsModif f d π W →
    ∀ i n, Injective (relPull f ℓ π rfl V (π ⁻¹ᵁ V) i n)

def OverCategoriesStatement : Prop := ∀ (k : CharactersWithLocalConditions.Fld) (ℓ : ℕ) [Fact ℓ.Prime], St_Over k ℓ

def St_Aff : Prop := ∀ (k : CharactersWithLocalConditions.Fld) {X : Scheme.{0}} (f : X ⟶ Spec (.of k)), IsSeparatedOfFiniteType f → ∃ (M : Scheme.{0}) (m : M ⟶ X), IsAffine M ∧ LocallyOfFiniteType m ∧
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (V i n), Bijective (relPull f ℓ m rfl V (m ⁻¹ᵁ V) i n)

def St_Shift : Prop := ∀ (k : CharactersWithLocalConditions.Fld) (ℓ : ℕ) [Fact ℓ.Prime] {M A : Scheme.{0}} (f : M ⟶ Spec (.of k)) (V) (a : A ⟶ Spec (.of k)) (N : ℕ) (t : Fin N → Γ(A, ⊤)) (W),
  IsAff a t → IsEmbedded f V a W → ∀ i, (relTower f V ℓ i).Iso (relTower a W ℓ (i + 1))

def St_Cont : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (ℓ : ℕ) [Fact ℓ.Prime] {X : Scheme.{0}} (f : X ⟶ Spec (.of k)) (U), IsSeparatedOfFiniteType f →
  (∀ i, (relTower f U ℓ i).IsFinite) → ∀ i, (relTower f U ℓ i).Lifts ∧
    ∃ (r : ℕ) (ρ : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin r) (PadicAlgCl ℓ)), (relative f U ℓ i).HasMatrix ρ ∧ Continuous ρ

def St_Reduce : Prop := ∀ (k : CharactersWithLocalConditions.Fld) {X : Scheme.{0}} (f : X ⟶ Spec (.of k)) (U), IsSeparatedOfFiniteType f →
  ∃ (Y O : Scheme.{0}) (g : Y ⟶ Spec (.of k)) (Q : ∀ Z : Scheme.{0}, (Z ⟶ Y) → Prop) (j : O ⟶ Y) (_ : IsOpenImmersion j) (W : Y.Opens),
    IsSmoothFamily Q g ∧ IsCovered Q j.opensRange ∧ IsCovered Q W ∧ ∀ (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ),
      ∃ u, (relTower f U ℓ i).IsHom (relTower (j ≫ g) (j ⁻¹ᵁ W) ℓ (i + 1)) u ∧ ∀ n, Injective (u n)

def St_All : Prop := ∀ (k : CharactersWithLocalConditions.Fld) (ℓ : ℕ) [Fact ℓ.Prime] {X : Scheme.{0}} (f : X ⟶ Spec (.of k)) (U), IsSeparatedOfFiniteType f → ∀ i, ∃ b, (relTower f U ℓ i).IsMixed IsMotivic b

end MainClauses.ArithmeticGeometry.Mixed

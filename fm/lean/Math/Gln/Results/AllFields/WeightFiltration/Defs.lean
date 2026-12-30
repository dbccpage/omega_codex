import Gln.Results.Clauses.EtaleCohomology.Mixed.AlgebraicSteps

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Abelian Opposite Function

namespace MainClauses.ArithmeticGeometry.Mixed

section

variable {k : CharactersWithLocalConditions.Fld} {X : Scheme.{0}} (f : X ⟶ Spec (.of k)) (U : X.Opens) (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ)

def relative : OperatorSpace Gal(CharactersWithLocalConditions.Qb/k) ℚ_[ℓ] := (relTower f U ℓ i).space

variable {ℓ}

def IsMotivic (w : ℤ) (T : OperatorSpace Gal(CharactersWithLocalConditions.Qb/k) ℚ_[ℓ]) : Prop :=
  ∃ (n : ℕ) (Y : Fin n → Variety k) (j : Fin n → ℕ) (m : Fin n → ℤ), (∀ a, j a + 2 * m a = w) ∧
    T.IsSubquotient (.pi fun a => negTateTwist (cohomology (Y a).g ℓ (j a)) (m a))

def IsWeightFiltration (A : OperatorSpace Gal(CharactersWithLocalConditions.Qb/k) ℚ_[ℓ]) (W : ℤ → Submodule ℚ_[ℓ] A.V) : Prop := A.IsFiltration IsMotivic W

end

namespace Tower

variable {G : Type} {ℓ : ℕ} [Fact ℓ.Prime] (A B : Tower G ℓ)

structure IsPairing (χ : G → ℤ_[ℓ]) (b : ∀ n, A.M n →ₗ[ℤ_[ℓ]] B.M n →ₗ[ℤ_[ℓ]] EtaleCohomologyTheory.Zn ℓ n) : Prop where
  left : A.Lawful
  right : B.Lawful
  red {n m} (h : m ≤ n) (x y) : EtaleCohomologyTheory.Zn.r h (b n x y) = b m (A.red h x) (B.red h y)
  act (g n x y) : χ g • b n (A.act g n x) (B.act g n y) = b n x y

end Tower

def St_Dual : Prop := ∀ (G : Type) (ℓ : ℕ) [Fact ℓ.Prime] (A B : Tower G ℓ) (χ b), A.IsPairing B χ b →
  (B.IsFinite → (∀ n, Injective (b n)) → A.IsFinite) ∧
  ∃ β : A.space.V →ₗ[ℚ_[ℓ]] B.space.V →ₗ[ℚ_[ℓ]] ℚ_[ℓ], (∀ g x y, (χ g : ℚ_[ℓ]) * β (A.space.act g x) (B.space.act g y) = β x y) ∧
    (B.Lifts → (∀ n, Injective (b n)) → Injective β) ∧ (A.Lifts → (∀ n, Injective (b n).flip) → Injective β.flip)

section

variable {ℓ : ℕ} [Fact ℓ.Prime] {C₀ C : Type 1} [Category.{1} C₀] [Category.{1} C] [Abelian C₀] [Abelian C]

def IsResolution {A₀ : C₀} {A : CochainComplex C₀ ℤ} (ε : A₀ ⟶ A.X 0) (N : ℕ) : Prop :=
  (∀ i : ℤ, i < 0 ∨ N < i → IsZero (A.X i)) ∧ Mono ε ∧ (∃ h : ε ≫ A.d 0 1 = 0, (ShortComplex.mk _ _ h).Exact) ∧ ∀ i : ℤ, 0 < i → A.ExactAt i

variable [Linear ℤ_[ℓ] C] {G : Type} (α : Act ℓ C₀ C G) [IsGrothendieckAbelian.{0} C₀] [IsGrothendieckAbelian.{0} C]

def Act.ExtFilteredByTerms : Prop := ∀ P, IsClass P → ∀ (A : CochainComplex C₀ ℤ) (B : ℕᵒᵖ ⥤ CochainComplex C₀ ℤ) (N : ℕ), (∀ i : ℤ, i < 0 ∨ N < i → IsZero (A.X i)) →
  (∀ (q p : ℤ) (m : ℕ), (α.ext (A.X q) (B ⋙ HomologicalComplex.eval _ _ p) m).IsPure P m) →
  ∀ (m : ℕ) (s : ℤ), (α.actionOnComplexes.ext A (B ⋙ shiftFunctor _ s) m).IsMixed P m

def Act.ExtQuotientOfResolutions : Prop := ∀ (A₀ : C₀) (B₀ : ℕᵒᵖ ⥤ C₀) (A : CochainComplex C₀ ℤ) (B : ℕᵒᵖ ⥤ CochainComplex C₀ ℤ) (ε : A₀ ⟶ A.X 0)
  (η : B₀ ⟶ B ⋙ HomologicalComplex.eval _ _ 0) (N N' : ℕ), IsResolution ε N → (∀ n, IsResolution (A := B.obj n) (η.app n) N') → ∀ i : ℕ,
  ∃ u, (α.actionOnComplexes.ext A (B ⋙ shiftFunctor _ (-N : ℤ)) (i + N)).IsHom (α.ext A₀ B₀ i) u ∧ ∀ n, Surjective (u n)

end

def ExtFilteredByTermsStatement : Prop := ForAll fun α => α.ExtFilteredByTerms
def ExtQuotientOfResolutionsStatement : Prop := ForAll fun α => α.ExtQuotientOfResolutions

def St_Lift : Prop := ∀ (G : Type) (ℓ : ℕ) [Fact ℓ.Prime] (C : Type 1) [Category.{1} C] [Abelian C] [Linear ℤ_[ℓ] C] [HasExt.{0} C]
  (Φ : ModuleCat.{0} ℤ_[ℓ] ⥤ C) [Φ.Additive] [Φ.Linear ℤ_[ℓ]] [PreservesFiniteLimits Φ] [PreservesFiniteColimits Φ] (A : C),
  (∀ n i, Finite (Ext.{0} A (Φ.obj (EtaleCohomologyTheory.Zn ℓ n)) i)) → ∀ (i : ℕ) (act), let T : Tower G ℓ :=
    ⟨fun n => .of ℤ_[ℓ] (Ext.{0} A (Φ.obj (EtaleCohomologyTheory.Zn ℓ n)) i), fun h => (Ext.mk₀ (Φ.map (EtaleCohomologyTheory.Zn.r h))).postcompOfLinear ℤ_[ℓ] _ (add_zero i), act⟩
    T.Lifts ∧ Module.Finite ℤ_[ℓ] T.lim ∧ ∀ n (x : T.lim), x.1 n = 0 → ∃ y : T.lim, x = (ℓ : ℤ_[ℓ]) ^ n • y

end MainClauses.ArithmeticGeometry.Mixed

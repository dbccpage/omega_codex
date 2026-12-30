import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.TateModule.Statements

noncomputable section
namespace AbelianMotives.ClassicalResults₂.WeilRes
open CategoryTheory AlgebraicGeometry MonObj ShtukaTheory.Abelian
open Weights.Statement (NumberFieldGaloisGroup)

abbrev spec {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) : Spec (.of S) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom f)

def origin {K : Type} [Field K] (A : AbelianVariety K) : Spec (.of K) ⟶ A.X.left :=
  (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ A.X).left

def IsAdditive {K L : Type} [Field K] [Field L] (Y : AbelianVariety L) (B : AbelianVariety K)
    (q : Y.X.left ⟶ B.X.left) : Prop :=
  ∀ (T : Scheme.{0}) (t : T ⟶ Spec (.of L)) (s : T ⟶ Spec (.of K)) (x y : Over.mk t ⟶ Y.X) (x' y' : Over.mk s ⟶ B.X),
    x'.left = x.left ≫ q → y'.left = y.left ≫ q → (x' * y').left = (x * y).left ≫ q

structure IsProduct {K L I : Type} [Field K] [Field L] (u : I → K →+* L) (A : AbelianVariety K) (Y : AbelianVariety L)
    (p : I → (Y.X.left ⟶ A.X.left)) : Prop where
  comm (i) : p i ≫ A.X.hom = Y.X.hom ≫ spec (u i)
  additive (i) : IsAdditive Y A (p i)
  lift (T : Scheme.{0}) (t : T ⟶ Spec (.of L)) (a : I → (T ⟶ A.X.left)) : (∀ i, a i ≫ A.X.hom = t ≫ spec (u i)) →
    ∃! y : T ⟶ Y.X.left, y ≫ Y.X.hom = t ∧ ∀ i, y ≫ p i = a i

structure IsAction (K : Type) {L : Type} [Field K] [Field L] [Algebra K L] {M : Scheme.{0}} (π : M ⟶ Spec (.of L))
    (r : Gal(L/K) → (M ⟶ M)) : Prop where
  one : r 1 = 𝟙 M
  mul (σ τ) : r (σ * τ) = r σ ≫ r τ
  comm (σ) : r σ ≫ π = π ≫ spec (σ : L →+* L)

structure IsCoinduced {K K' Ω : Type} [Field K] [Field K'] [Field Ω] [Algebra K K'] [Algebra K' Ω] [Algebra K Ω]
    [IsScalarTower K K' Ω] (A : AbelianVariety K') (B : AbelianVariety K)
    (π : (specOver K Ω ⟶ B.X) →* (specOver K' Ω ⟶ A.X)) : Prop where
  equivariant (h : Gal(Ω/K')) (b) : π (specAut (h.restrictScalars K) ≫ b) = specAut h ≫ π b
  unique (F : Gal(Ω/K) → (specOver K' Ω ⟶ A.X)) :
    (∀ (h : Gal(Ω/K')) σ, F (h.restrictScalars K * σ) = specAut h ≫ F σ) → ∃! b, ∀ σ, π (specAut σ ≫ b) = F σ

def StProduct : Prop := ∀ (K L I : Type) [Field K] [Field L] [Finite I] (u : I → K →+* L) (A : AbelianVariety K),
  ∃ (Y : AbelianVariety L) (p : I → (Y.X.left ⟶ A.X.left)), IsProduct u A Y p

def StAction : Prop := ∀ (K K' L : Type) [Field K] [Field K'] [Field L] [Algebra K K'] [Algebra K L]
  (A : AbelianVariety K') (Y : AbelianVariety L) (p : (K' →ₐ[K] L) → (Y.X.left ⟶ A.X.left)),
  IsProduct (fun j : K' →ₐ[K] L => (j : K' →+* L)) A Y p → ∃ r : Gal(L/K) → (Y.X.left ⟶ Y.X.left),
    IsAction K Y.X.hom r ∧ (∀ σ j, r σ ≫ p j = p ((σ : L →ₐ[K] L).comp j)) ∧
      ∀ σ, origin Y ≫ r σ = spec (σ : L →+* L) ≫ origin Y

def StAffine : Prop := ∀ (L : Type) [Field L] (Y : AbelianVariety L) (F : Finset Y.X.left),
  ∃ U : Y.X.left.Opens, IsAffineOpen U ∧ ∀ x ∈ F, x ∈ U

def StQuotient : Prop := ∀ (K L : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
  (M : Scheme.{0}) (π : M ⟶ Spec (.of L)) (r : Gal(L/K) → (M ⟶ M)), IsSeparated π →
  (∀ F : Finset M, ∃ U : M.Opens, IsAffineOpen U ∧ ∀ x ∈ F, x ∈ U) → IsAction K π r →
  ∃ (N : Scheme.{0}) (ν : N ⟶ Spec (.of K)) (q : M ⟶ N), (∀ σ, r σ ≫ q = q) ∧ IsPullback q π ν (spec (algebraMap K L))

def StDescend : Prop := ∀ (K L : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
  (Y : AbelianVariety L) (N : Scheme.{0}) (ν : N ⟶ Spec (.of K)) (q : Y.X.left ⟶ N),
  IsPullback q Y.X.hom ν (spec (algebraMap K L)) →
  (∀ σ : Gal(L/K), spec (σ : L →+* L) ≫ origin Y ≫ q = origin Y ≫ q) →
  ∃ (B : AbelianVariety K) (e : N ⟶ B.X.left),
    IsPullback (q ≫ e) Y.X.hom B.X.hom (spec (algebraMap K L)) ∧ IsAdditive Y B (q ≫ e)

def StPoints : Prop := ∀ (K K' L Ω : Type) [Field K] [Field K'] [Field L] [Field Ω] [Algebra K K'] [Algebra K L]
  [Algebra K' Ω] [Algebra L Ω] [Algebra K Ω] [IsScalarTower K K' Ω] [IsScalarTower K L Ω] [Normal K L] [Normal K Ω]
  (A : AbelianVariety K') (Y : AbelianVariety L) (B : AbelianVariety K) (p : (K' →ₐ[K] L) → (Y.X.left ⟶ A.X.left))
  (r : Gal(L/K) → (Y.X.left ⟶ Y.X.left)) (q : Y.X.left ⟶ B.X.left) (j₀ : K' →ₐ[K] L),
  (∀ x, algebraMap L Ω (j₀ x) = algebraMap K' Ω x) →
  IsProduct (fun j : K' →ₐ[K] L => (j : K' →+* L)) A Y p → IsAction K Y.X.hom r →
  (∀ σ j, r σ ≫ p j = p ((σ : L →ₐ[K] L).comp j)) → (∀ σ, r σ ≫ q = q) →
  IsPullback q Y.X.hom B.X.hom (spec (algebraMap K L)) → IsAdditive Y B q →
  ∃ π : (specOver K Ω ⟶ B.X) →* (specOver K' Ω ⟶ A.X), IsCoinduced A B π

def StTate : Prop := ∀ (ℓ : ℕ) [Fact ℓ.Prime] (K K' Ω : Type) [Field K] [Field K'] [Field Ω] [Algebra K K'] [Algebra K' Ω]
  [Algebra K Ω] [IsScalarTower K K' Ω] [FiniteDimensional K K'] (A : AbelianVariety K') (B : AbelianVariety K)
  (π : (specOver K Ω ⟶ B.X) →* (specOver K' Ω ⟶ A.X)) (n : ℕ) (ρ : Representation ℚ_[ℓ] Gal(Ω/K') (Fin n → ℚ_[ℓ])),
  IsCoinduced A B π → TateModule A ρ →
  ∃ (m : ℕ) (τ : Representation ℚ_[ℓ] Gal(Ω/K) (Fin m → ℚ_[ℓ])) (g : (Fin m → ℚ_[ℓ]) →ₗ[ℚ_[ℓ]] Fin n → ℚ_[ℓ]),
    Nonempty (TateModule B τ) ∧ ∀ F : Gal(Ω/K) → Fin n → ℚ_[ℓ],
      (∀ (h : Gal(Ω/K')) σ, F (h.restrictScalars K * σ) = ρ h (F σ)) → ∃! w, ∀ σ, g (τ σ w) = F σ

theorem join (h₁ : StProduct) (h₂ : StAction) (h₃ : StAffine) (h₄ : StQuotient) (h₅ : StDescend) (h₆ : StPoints)
    (h₇ : StTate) : StWeilRestriction := by
  intro K _ _ ℓ _ K' _ _ _ _ _ A n ρ S
  have : FiniteDimensional K K' := .right ℚ K K'
  let L := IntermediateField.normalClosure K K' (AlgebraicClosure K)
  have : IsGalois K L := {}
  let i := IsScalarTower.toAlgHom K K' (AlgebraicClosure K)
  let j₀ : K' →ₐ[K] L := i.codRestrict L.toSubalgebra fun x => i.fieldRange_le_normalClosure ⟨x, rfl⟩
  obtain ⟨Y, p, hp⟩ := h₁ K' L (K' →ₐ[K] L) (fun j => (j : K' →+* L)) A
  obtain ⟨r, hr, rp, ro⟩ := h₂ K K' L A Y p hp
  obtain ⟨N, ν, q, rq, hq⟩ := h₄ K L _ Y.X.hom r inferInstance (h₃ L Y) hr
  obtain ⟨B, e, he, add⟩ := h₅ K L Y N ν q hq fun σ => by rw [← Category.assoc, ← ro, Category.assoc, rq]
  obtain ⟨π, hπ⟩ := h₆ K K' L (AlgebraicClosure K) A Y B p r (q ≫ e) j₀ (fun _ => rfl) hp hr rp
    (fun σ => by rw [← Category.assoc, rq]) he add
  exact ⟨B, h₇ ℓ K K' (AlgebraicClosure K) A B π n ρ hπ S⟩

end AbelianMotives.ClassicalResults₂.WeilRes

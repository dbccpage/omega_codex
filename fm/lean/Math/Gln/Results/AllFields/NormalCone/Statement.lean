import Gln.Results.AllFields.CohomologyOfPairs.Statement
import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.Statement

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Function EtaleCohomologyTheory NumberField

namespace MainClauses.ArithmeticGeometry.Mixed

section

variable {S O : Scheme.{0}} {m : ℕ}

def IsChart (f : O ⟶ S) (D : Fin m → O.IdealSheafData) {U : Scheme.{0}} [IsAffine U] (j : U ⟶ O) (u : Fin m → Γ(U, ⊤)) : Prop :=
  IsOpenImmersion j ∧ (∀ a, ((D a).comap j).ideal ⟨⊤, isAffineOpen_top U⟩ = Ideal.span {u a}) ∧ ∃ I : Finset (Fin m), (∀ a ∉ I, IsUnit (u a)) ∧
    ∃ (A : Scheme.{0}) (α : A ⟶ S) (t : I → Γ(A, ⊤)) (φ : U ⟶ A), IsAff α t ∧ φ ≫ α = j ≫ f ∧ Smooth φ ∧ ∀ a : I, fn φ (t a) = u a

def IsCrossing (f : O ⟶ S) (D : Fin m → O.IdealSheafData) : Prop :=
  ∀ x : O, ∃ (U : Scheme.{0}) (_ : IsAffine U) (j : U ⟶ O) (u : Fin m → Γ(U, ⊤)), x ∈ Set.range j ∧ IsChart f D j u

def IsComplement (D : Fin m → O.IdealSheafData) (V : O.Opens) : Prop := (V : Set O)ᶜ = ⋃ a, ((D a).support : Set O)

def IsGm {G : Scheme.{0}} (q : G ⟶ O) (s : Γ(G, ⊤)) : Prop :=
  IsUnit s ∧ ∀ (T : Scheme.{0}) (g : T ⟶ O) (σ : Γ(T, ⊤)), IsUnit σ → ∃! a : T ⟶ G, a ≫ q = g ∧ fn a s = σ

def IsConic {W : Scheme.{0}} (p : W ⟶ O) (s t : Γ(W, ⊤)) (u : Γ(O, ⊤)) : Prop :=
  s * t = fn p u ∧ ∀ (T : Scheme.{0}) (g : T ⟶ O) (σ τ : Γ(T, ⊤)), σ * τ = fn g u → ∃! a : T ⟶ W, a ≫ p = g ∧ fn a s = σ ∧ fn a t = τ

def IsDeformation (f : O ⟶ S) (D : Fin (m + 1) → O.IdealSheafData) {W : Scheme.{0}} (p : W ⟶ O) (s : Γ(W, ⊤)) : Prop :=
  IsGm ((W.basicOpen s).ι ≫ p) (fn (W.basicOpen s).ι s) ∧ ∀ x : O, ∃ (U : Scheme.{0}) (_ : IsAffine U) (j : U ⟶ O) (u : Fin (m + 1) → Γ(U, ⊤)),
    x ∈ Set.range j ∧ IsChart f D j u ∧ ∃ t, IsConic (pullback.snd p j) (fn (pullback.fst p j) s) t (u 0)

end

def St_Crossing : Prop := ∀ (κ : Type) [Field κ] [CharZero κ] {A : Scheme.{0}} (a : A ⟶ Sp κ) (N : ℕ) (t : Fin N → Γ(A, ⊤)) (W : A.Opens), IsAff a t → (W : Set A).Nonempty →
  ∃ (O : Scheme.{0}) (π : O ⟶ A) (m : ℕ) (D : Fin m → O.IdealSheafData), IsIntegral O ∧ IsRelProj a π ∧ IsIso (π ∣_ W) ∧ IsCrossing (π ≫ a) D ∧ IsComplement D (π ⁻¹ᵁ W)

def St_DeformExists : Prop := ∀ (κ : Type) [Field κ] {O : Scheme.{0}} [IsIntegral O] (f : O ⟶ Sp κ) (m) (D : Fin (m + 1) → O.IdealSheafData), IsCrossing f D →
  ∃ (W : Scheme.{0}) (p : W ⟶ O) (s : Γ(W, ⊤)), IsIntegral W ∧ IsDeformation f D p s

structure St_Deform : Prop where
  smooth {S O : Scheme.{0}} (f : O ⟶ S) (m) (D : Fin m → O.IdealSheafData) : IsCrossing f D → Smooth f
  affine {S O W : Scheme.{0}} (f : O ⟶ S) (m) (D : Fin (m + 1) → O.IdealSheafData) (p : W ⟶ O) (s) : IsDeformation f D p s → IsAffineHom p ∧ LocallyOfFiniteType p
  crossing {S O W : Scheme.{0}} (f : O ⟶ S) (m) (D : Fin (m + 1) → O.IdealSheafData) (p : W ⟶ O) (s) : IsDeformation f D p s →
    IsCrossing (p ≫ f) fun a : Fin m => (D a.succ).comap p
  bc {S S' O O' W W' : Scheme.{0}} (f : O ⟶ S) (f' : O' ⟶ S') (b : S' ⟶ S) [IsAffineHom b] (e : O' ⟶ O) (m) (D : Fin (m + 1) → O.IdealSheafData) (p : W ⟶ O) (s)
    (p' : W' ⟶ O') (e' : W' ⟶ W) : IsPullback e f' f b → IsPullback e' p' p e → IsDeformation f D p s → IsDeformation f' (fun a => (D a).comap e) p' (fn e' s)

def St_Fibre : Prop := ∀ (Λ : Type) [CommRing Λ] {l n : ℕ} [Coef Λ l n] {S O W Z F : Scheme.{0}} [IsQuasiCompactSeparated O] (f : O ⟶ S) (m) (D : Fin (m + 1) → O.IdealSheafData)
  (p : W ⟶ O) (s) (i : Z ⟶ O) [IsClosedImmersion i] (i' : F ⟶ W) (p' : F ⟶ Z), Inv l O → IsDeformation f D p s → Set.range i ⊆ (D 0).support → IsPullback i' p' p i →
    ∀ (K : EtaleCohomologyTheory.D Λ F) (L : EtaleCohomologyTheory.D Λ Z) (φ : DerivedArrowOver p' 0 K L), φ.IsCartesianOfDegree → Bdd L → φ.IsPush

def St_GmVan : Prop := ∀ (Λ : Type) [CommRing Λ] {l n : ℕ} [Coef Λ l n] {O G : Scheme.{0}} [IsQuasiCompactSeparated O] (q : G ⟶ O) (s), Inv l O → IsGm q s →
  ∀ (K : D Λ G) (L L' : D Λ O) (ψ : DerivedArrowOver q 0 K L) (φ : DerivedArrowOver q 0 K L') (T : Set O), ψ.IsCartesianOfDegree → φ.IsPush → Bdd L → VanOn L T → VanOn L' T

def St_Conic : Prop := ∀ (Λ : Type) [CommRing Λ] {l n : ℕ} [Coef Λ l n] (κ : Type) [Field κ] [IsAlgClosed κ], (l : κ) ≠ 0 →
  ∀ {O W A : Scheme.{0}} [IsAffine O] (α : A ⟶ Sp κ) (x) (φ : O ⟶ A) [Smooth φ] (p : W ⟶ O) (s t), IsAffineLineOver α x → IsConic p s t (fn φ x) →
    ∀ (L C : D Λ O) (ψ : DerivedArrowOver p 0 (done Λ W) L) (T : Tri (done Λ O) L C), ψ.IsPush → ψ.comp T.a p 0 = DerivedArrowOver.u p → VanOn C (O.basicOpen (fn φ x) : Set O)ᶜ

def St_Restrict : Prop := ∀ (Λ : Type) [CommRing Λ] {l n : ℕ} [Coef Λ l n] (κ : Type) [Field κ] [IsAlgClosed κ], (l : κ) ≠ 0 →
  ∀ {O W : Scheme.{0}} [IsQuasiCompactSeparated O] (f : O ⟶ Sp κ) (m) (D : Fin (m + 1) → O.IdealSheafData) (p : W ⟶ O) (s) (V : O.Opens), IsDeformation f D p s →
    IsComplement D V → ∀ i, Bijective (RelativeEtaleCohomology₂.pull (W.basicOpen s).ι (p ⁻¹ᵁ V) (((W.basicOpen s).ι ≫ p) ⁻¹ᵁ V) (ModuleCat.of Λ Λ) i)

def St_GmLevel : Prop := ∀ (k : CharactersWithLocalConditions.Fld) (ℓ : ℕ) [Fact ℓ.Prime] {O G : Scheme.{0}} (f : O ⟶ Spec (.of k)) (q : G ⟶ O) (s) (V : O.Opens) (i n : ℕ),
  IsSeparatedOfFiniteType f → IsGm q s → ∃ u : (relTower f V ℓ i).M n →+ (relTower (q ≫ f) (q ⁻¹ᵁ V) ℓ (i + 1)).M n, Injective u ∧
    (∀ g x, u ((relTower f V ℓ i).act g n x) = chi ℓ k 1 g • (relTower (q ≫ f) (q ⁻¹ᵁ V) ℓ (i + 1)).act g n (u x)) ∧
    ∀ (e : O ⟶ G) (h : e ≫ q ≫ f = f), e ≫ q = 𝟙 O → fn e s = 1 → ∀ x, relPull (q ≫ f) ℓ e h (q ⁻¹ᵁ V) V (i + 1) n (u x) = 0

def St_Gm : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (ℓ : ℕ) [Fact ℓ.Prime] {O G : Scheme.{0}} (f : O ⟶ Spec (.of k)) (q : G ⟶ O) (s) (V : O.Opens) (i : ℕ),
  IsSeparatedOfFiniteType f → IsGm q s → (negTateTwist (relative f V ℓ i) 1).IsSubquotient (relative (q ≫ f) (q ⁻¹ᵁ V ⊓ G.basicOpen (s - 1)) ℓ (i + 1))

def St_Step : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (ℓ : ℕ) [Fact ℓ.Prime] {O W : Scheme.{0}} (f : O ⟶ Spec (.of k)) (m)
  (D : Fin (m + 1) → O.IdealSheafData) (p : W ⟶ O) (s) (V' V : O.Opens) (i : ℕ), IsSeparatedOfFiniteType f → IsDeformation f D p s → IsComplement D V' → IsComplement (fun a : Fin m => D a.succ) V →
    (negTateTwist (relative f V' ℓ i) 1).IsSubquotient (relative (p ≫ f) (p ⁻¹ᵁ V) ℓ (i + 1))

def St_ToSmooth : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] {X : Scheme.{0}} (f : X ⟶ Spec (.of k)) (U), IsSeparatedOfFiniteType f →
  ∃ (O : Scheme.{0}) (g : O ⟶ Spec (.of k)) (m : ℕ), IsSeparatedOfFiniteType g ∧ IsIntegral O ∧ Smooth g ∧
    ∀ (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ), (negTateTwist (relative f U ℓ i) m).IsSubquotient (cohomology g ℓ (i + m + 1))

def St_Core : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (ℓ : ℕ) [Fact ℓ.Prime] {Y : Scheme.{0}} (g : Y ⟶ Spec (.of k)) (Q) (W : Y.Opens), IsSmoothFamily Q g → IsCovered Q W →
  ∀ (i r : ℕ) (ρ : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin r) (PadicAlgCl ℓ)) (c : CharactersWithLocalConditions.Qb ≃ₐ[k] AlgebraicClosure k), (relative g W ℓ i).HasMatrix ρ →
    FontaineMazurTheory.IsDeRham (ρ.comp c.autCongr.symm.toMonoidHom)

def KisinDeRhamStatement : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (ℓ : ℕ) [Fact ℓ.Prime] {X : Scheme.{0}} (f : X ⟶ Spec (.of k)) (U : X.Opens), IsSeparatedOfFiniteType f →
  ∀ (i r : ℕ) (ρ : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin r) (PadicAlgCl ℓ)) (c : CharactersWithLocalConditions.Qb ≃ₐ[k] AlgebraicClosure k), (relative f U ℓ i).HasMatrix ρ →
    FontaineMazurTheory.IsDeRham (ρ.comp c.autCongr.symm.toMonoidHom)

end MainClauses.ArithmeticGeometry.Mixed

import Gln.Results.AllFields.TensorMotives.Defs
import Gln.Results.Clauses.AutomorphicForms.Functoriality.Statement

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Functor.LaxMonoidal TensorProduct ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace MainClauses.ArithmeticGeometry.Chow

attribute [local instance] Place.prime

def Kunneth : Prop := ∀ (ℓ : ℕ) [Fact ℓ.Prime] (d e : ℕ) (W X Y : Scheme.{0}) (f : X ⟶ Spec (.of CharactersWithLocalConditions.Qb)) (g : Y ⟶ Spec (.of CharactersWithLocalConditions.Qb)) (a : W ⟶ X) (b : W ⟶ Y), IsPullback a b f g →
  (IsVariety d f → IsVariety e g → Function.Bijective (TensorProduct.lift ((cupTotal ℓ W).compl₁₂ (pullTotal ℓ a) (pullTotal ℓ b)))) ∧
  (IsPure d f → IsPure e g → IsPure (d + e) (a ≫ f) ∧ ∀ (h : Hyper ℓ CharactersWithLocalConditions.Qb) x y,
    integral h (d + e) (a ≫ f) (adicCupProduct _ (mul_add 2 d e).symm (pull a _ x) (pull b _ y)) = integral h d f x * integral h e g y)

section

variable {k : CharactersWithLocalConditions.Fld} {E : Type} [Field E] [Category.{0} (Motive k E)] [Preadditive (Motive k E)] [Linear E (Motive k E)] [MonoidalCategory (Motive k E)]
  [HasBinaryBiproducts (Motive k E)]

structure IsTensorCategory [SymmetricCategory (Motive k E)] (φ : ∀ M N : Motive k E, (M ⟶ N) ≃ M.Hom N) (Q : ∀ M N : Motive k E, (M ⊗ N).X.Product M.X N.X) : Prop where
  id (M v) : (φ M M (𝟙 M)).app v = M.π v
  comp {M N P} (u : M ⟶ N) (w : N ⟶ P) (v) : (φ M P (u ≫ w)).app v = (φ N P w).app v ∘ₗ (φ M N u).app v
  add {M N} (u u' : M ⟶ N) (a : E) (v) : (φ M N (a • u + u')).app v = v.j a • (φ M N u).app v + (φ M N u').app v
  complete : IsIdempotentComplete (Motive k E)
  sums : HasFiniteBiproducts (Motive k E)
  bilinear : ∃ _ : MonoidalPreadditive (Motive k E), MonoidalLinear E (Motive k E)
  rigid : Nonempty (RigidCategory (Motive k E))
  unit : (∃ X : Variety k, IsIso X.f ∧ X.d = 0 ∧ 𝟙_ _ = X.motive E) ∧ (Nonempty (Place E) → Function.Bijective fun a : E => a • 𝟙 (𝟙_ (Motive k E)))
  tensor {M N M' N'} (u : M ⟶ M') (w : N ⟶ N') : (M ⊗ N).m = M.m + N.m ∧
    ∀ v x y, (φ _ _ (u ⊗ₘ w)).app v ((Q M N).cross v x y) = (Q M' N').cross v ((φ _ _ u).app v x) ((φ _ _ w).app v y)
  symmetry (M N v) (i j : ℕ) : ∀ x ∈ M.X.degree v i, ∀ y ∈ N.X.degree v j,
    (φ _ _ (β_ M N).hom).app v ((Q M N).cross v x y) = (-1) ^ (i * j) • (Q N M).cross v (N.π v y) (M.π v x)
  dual (M : Motive k E) : ∃ q a b, let N : Motive k E := ⟨M.X, q, -M.m - M.X.d, a, b⟩
    (∀ v x y, M.X.integral v (M.X.mul v (N.π v x) y) = M.X.integral v (M.X.mul v x (M.π v y))) ∧
    ∃ _ : ExactPairing M N, ∀ v x y, (φ _ _ (ε_ M N)).app v ((Q N M).cross v x y) = M.X.integral v (M.X.mul v x (M.π v y)) • Variety.one _ v
  twist (M : Motive k E) (n) : ∃ e : M ⊗ (𝟙_ (Motive k E)).twist n ≅ M.twist n, ∀ v x, (φ _ _ e.hom).app v ((Q _ _).cross v x (Variety.one _ v)) = M.π v x
  varieties : ∃ h : ∀ {X Y : Variety k}, (Y ⟶ X) → (X.motive E ⟶ Y.motive E), (∀ X Y (a : Y ⟶ X) v, (φ _ _ (h a)).app v = Variety.pull a v) ∧
    (∀ X, h (𝟙 X) = 𝟙 _) ∧ (∀ X Y W (a : W ⟶ Y) (b : Y ⟶ X), h (a ≫ b) = h b ≫ h a) ∧ ∀ X Y : Variety k, X.motive E ⊗ Y.motive E = (X.motive E ⊗ Y.motive E).X.motive E ∧
      (X.d = Y.d → ∃ (W : _) (a : X ⟶ W) (b : Y ⟶ W), Variety.IsUnion a b) ∧ ∀ W (a : X ⟶ W) (b : Y ⟶ W), Variety.IsUnion a b → IsIso (biprod.lift (h a) (h b))
  line : ∃ s, Nonempty (Variety.motive E ⟨Space k 1, Space.π k 1, 1, s⟩ ≅ 𝟙_ _ ⊞ (𝟙_ (Motive k E)).twist 1)
  realisation (v : Place E) : ∃ (F : Motive k E ⥤ Rep.{0} (PadicAlgCl v.ℓ) Gal(CharactersWithLocalConditions.Qb/k)) (_ : F.Monoidal) (ι : ∀ M, (F.obj M).V →ₗ[PadicAlgCl v.ℓ] M.X.Coh v), F.Additive ∧
    (∀ M, Module.Finite (PadicAlgCl v.ℓ) (F.obj M).V ∧ Function.Injective (ι M) ∧ (ι M).range = LinearMap.range (M.π v) ∧ ∀ g x, ι M ((F.obj M).ρ g x) = M.ρ v g (ι M x)) ∧
    (∀ M N (u : M ⟶ N) x, ι N ((F.map u).hom x) = (φ M N u).app v (ι M x)) ∧ ι _ ((ε F).hom (1 : PadicAlgCl v.ℓ)) = Variety.one _ v ∧
    ∀ M N x y, ι _ ((μ F M N).hom (x ⊗ₜ y)) = (Q M N).cross v (ι M x) (ι N y)

structure IsMotiveOf (φ : ∀ M N : Motive k E, (M ⟶ N) ≃ M.Hom N) (Q : ∀ M N : Motive k E, (M ⊗ N).X.Product M.X N.X) (h : ProperChow.Variety k → Motive k E)
    (c : ∀ (X : ProperChow.Variety k) (v : Place E), X.Coh v →ₗ[PadicAlgCl v.ℓ] (h X).X.Coh v) : Prop where
  realisation (X v) : Function.Injective (c X v) ∧ (c X v).range = ((h X).π v).range ∧ ∀ g x, c X v (X.ρ v g x) = (h X).ρ v g (c X v x)
  chart (X) (C : ProperChow.Chart X) : ∃ (u : h X ⟶ C.Y.motive E) (w : C.Y.motive E ⟶ h X), u ≫ w = 𝟙 _ ∧
    ∀ v, (φ _ _ u).app v ∘ₗ c X v = C.pull v ∧ (φ _ _ w).app v = c X v ∘ₗ C.push v
  roofs (X Y : ProperChow.Variety k) (r) (t : ∀ v : Place E, X.Coh v →ₗ[PadicAlgCl v.ℓ] Y.Coh v) : (∃ u : h X ⟶ (h Y).twist (-r), ∀ v, (φ _ _ u).app v ∘ₗ c X v = c Y v ∘ₗ t v) ↔
    ∃ p : ProperChow.Roof X Y r →₀ E, ∀ v, t v = p.sum fun z a => v.j a • z.app v
  pull (X Y : ProperChow.Variety k) (a) (w : a ≫ X.f = Y.f) : ∃ u : h X ⟶ h Y, ∀ v, (φ _ _ u).app v ∘ₗ c X v = c Y v ∘ₗ ProperChow.Variety.pull v w
  product (X Y : ProperChow.Variety k) : Proper.IsSmoothProper (X.d + Y.d) (pullback.fst X.f Y.f ≫ X.f) ∧ ∀ (W : ProperChow.Variety k) (a b) (wa : a ≫ X.f = W.f) (wb : b ≫ Y.f = W.f), IsPullback a b X.f Y.f → W.d = X.d + Y.d →
    ∃ e : h X ⊗ h Y ≅ h W, ∀ v x y, (φ _ _ e.hom).app v ((Q _ _).cross v (c X v x) (c Y v y)) = c W v (W.mul v (ProperChow.Variety.pull v wa x) (ProperChow.Variety.pull v wb y))
  dual (X) : Nonempty (ExactPairing (h X) ((h X).twist (-X.d)))

structure IsReciprocity [NumberField k] (τ : E →+* ℂ) (A : Motive k E → ℤ → AutomorphicTensorProduct.Isob k) : Prop where
  finite (M) : {w | A M w ≠ 0}.Finite
  part (M w) : ∃ n U D t, Projector.IsLFunction (n := n) τ w (A M w) U D t ∧ ∀ v : Place E, (∃ R, M.IsPart v w (n := n) R) ∧
    ∀ c (σ : PadicAlgCl v.ℓ ≃+* ℂ) R, (∀ a, σ (v.j a) = τ a) → M.IsPart v w R → Projector.IsGaloisSide w (A M w) U D t c σ R
  iso {M N} (e : M ≅ N) : A M = A N
  sum (M N) : A (M ⊞ N) = A M + A N
  tensor (M N) : ∃ Y : ℤ → ℤ → AutomorphicTensorProduct.Isob k, (∀ a b, FunctorialOperations.IsProduct (A M a) (A N b) (Y a b)) ∧ ∀ w, A (M ⊗ N) w = ∑ᶠ a, Y a (w - a)
  dual (M N) [ExactPairing M N] (w) : A N w = AutomorphicTensorProduct.dualI (A M (-w))
  twist (M) (n w : ℤ) : A (M.twist n) (w + 2 * n) = (A M w).map (normTwist (-n))

end

def TensorResult : Prop := Kunneth ∧ ∀ (k : CharactersWithLocalConditions.Fld) (E : Type) [Field E] [CharZero E],
  ∃ (_ : Category.{0} (Motive k E)) (_ : Preadditive (Motive k E)) (_ : Linear E (Motive k E)) (_ : MonoidalCategory (Motive k E)) (_ : HasBinaryBiproducts (Motive k E))
    (_ : SymmetricCategory (Motive k E)) (φ : _) (Q : _), IsTensorCategory (k := k) (E := E) φ Q ∧
      ∀ [NumberField k], (∃ h c, IsMotiveOf φ Q h c) ∧ ∀ [NumberField E] (τ : E →+* ℂ), ∃! A, IsReciprocity (k := k) τ A

end MainClauses.ArithmeticGeometry.Chow

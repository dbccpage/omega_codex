import Gln.Results.AllFields.Kunneth.CrossProductIntegrals

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory ReciprocityAllWeights.EtaleCohomologyOfVarieties
open CharactersWithLocalConditions (Qb)

namespace MainClauses.ArithmeticGeometry.Chow.Tensor.Kun

open Tot

attribute [local irreducible] EtaleCohomologyTheory.W adicCupProduct pullTotal integral cupTotal int totalPushPull

variable (ku : Kunneth) {ℓ : ℕ} [Fact ℓ.Prime] (h : Hyper ℓ Qb) {W X Y W' X' Y' T Z Z' : Scheme.{0}} {d d' e e' n : ℕ}
  {w : W ⟶ Spec (.of Qb)} {f : X ⟶ Spec (.of Qb)} {g : Y ⟶ Spec (.of Qb)} {a : W ⟶ X} {b : W ⟶ Y}

theorem pull_square {A : T ⟶ W} {q : T ⟶ Z} {α : Z ⟶ X} (s : A ≫ a = q ≫ α) (x) : pullTotal ℓ A (pullTotal ℓ a x) = pullTotal ℓ q (pullTotal ℓ α x) := by
  rw [← LinearMap.comp_apply, ← Category.pullTotal_comp, s, Category.pullTotal_comp, LinearMap.comp_apply]

variable (sq : IsPullback a b f g) (hf : IsVariety d f) (hg : IsVariety d' g) (hw : a ≫ f = w) (hn : n = d + d')
include ku sq hf hg hw hn

theorem int_product (x y) : int n h w (cupTotal ℓ W (pullTotal ℓ a x) (pullTotal ℓ b y)) = int d h f x * int d' h g y := by
  subst hw hn
  exact int_cross (GradedCompositionPairing.isPure hf) (GradedCompositionPairing.isPure hg) (((ku ℓ d d' W X Y f g a b sq).2 (GradedCompositionPairing.isPure hf) (GradedCompositionPairing.isPure hg)).2 h) x y

theorem totalPushPull_crossProduct (vw : IsVariety n w) {z : Z ⟶ Spec (.of Qb)} {z' : Z' ⟶ Spec (.of Qb)} {q : T ⟶ Z} {q' : T ⟶ Z'} (sT : IsPullback q q' z z') (hz : IsPure e z) (hz' : IsPure e' z')
    {a' : W' ⟶ X'} {b' : W' ⟶ Y'} {α : Z ⟶ X'} {α' : Z' ⟶ Y'} {β : Z ⟶ X} {β' : Z' ⟶ Y} {A : T ⟶ W'} {B : T ⟶ W} (hβ : β ≫ f = z) (hβ' : β' ≫ g = z')
    (s₁ : A ≫ a' = q ≫ α) (s₂ : A ≫ b' = q' ≫ α') (s₃ : B ≫ a = q ≫ β) (s₄ : B ≫ b = q' ≫ β') (x y) :
    totalPushPull h (e + e') n w A B (cupTotal ℓ W' (pullTotal ℓ a' x) (pullTotal ℓ b' y)) = cupTotal ℓ W (pullTotal ℓ a (totalPushPull h e d f α β x)) (pullTotal ℓ b (totalPushPull h e' d' g α' β' y)) := by
  subst hw hn
  have pf := GradedCompositionPairing.isPure hf
  have pg := GradedCompositionPairing.isPure hg
  obtain ⟨pT, F⟩ := (ku ℓ e e' T Z Z' z z' q q' sT).2 hz hz'
  refine eq_of_pairing ((ku ℓ d' d W Y X g f b a sq.flip).1 hg hf).2 (perfect h vw).1 fun y' x' => ?_
  rw [LinearMap.compl₁₂_apply, int_pair pf pg (((ku ℓ d d' W X Y f g a b sq).2 pf pg).2 h), (adjoint h vw pT A (by rw [reassoc_of% s₃, hβ]) _ _).1, (adjoint h hf hz α hβ _ _).1,
    (adjoint h hg hz' α' hβ' _ _).1, pull_cup, pull_cup, pull_square s₁, pull_square s₂, pull_square s₃, pull_square s₄, int_pair hz hz' (F h)]

end MainClauses.ArithmeticGeometry.Chow.Tensor.Kun

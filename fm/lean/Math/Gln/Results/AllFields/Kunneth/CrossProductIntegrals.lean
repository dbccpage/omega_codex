import Gln.Results.AllFields.TensorMotives.Statement
import Gln.Results.AllFields.Kunneth.CohomologyRing
import Gln.Results.AllFields.Kunneth.Vanishing
import Gln.Results.AllFields.Kunneth.CrossProductLinearAlgebra

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory DirectSum
open CharactersWithLocalConditions (Qb)

namespace MainClauses.ArithmeticGeometry.Chow.Tensor.Kun

open Tot
open Category (pullTotal_lof)
open ProperChow.Calculus (ind)

attribute [local irreducible] EtaleCohomologyTheory.W adicCupProduct pullTotal integral cupTotal int

variable {ℓ : ℕ} [Fact ℓ.Prime] {h : Hyper ℓ Qb} {W X Y : Scheme.{0}} {w : W ⟶ Spec (.of Qb)} {f : X ⟶ Spec (.of Qb)} {g : Y ⟶ Spec (.of Qb)} {a : W ⟶ X} {b : W ⟶ Y} {d e : ℕ}
  (hf : IsPure d f) (hg : IsPure e g) (F : ∀ x y, integral h (d + e) w (adicCupProduct _ (mul_add 2 d e).symm (pull a _ x) (pull b _ y)) = integral h d f x * integral h e g y)
include hf hg F

theorem int_cross (x y) : int (d + e) h w (cupTotal ℓ W (pullTotal ℓ a x) (pullTotal ℓ b y)) = int d h f x * int e h g y := by
  refine ind (F := ℚ_[ℓ]) x (fun i x => ?_) fun a b ha hb => by rw [map_add, map_add, LinearMap.add_apply, map_add, map_add, ha, hb, add_mul]
  refine ind (F := ℚ_[ℓ]) y (fun j y => ?_) fun a b ha hb => by rw [map_add, map_add, map_add, map_add, ha, hb, mul_add]
  rcases lt_or_ge (2 * d) i with hi | hi
  · rw [(vanish_pure ℓ hf hi).elim x 0, map_zero, map_zero, map_zero, map_zero, LinearMap.zero_apply, map_zero, zero_mul]
  rcases lt_or_ge (2 * e) j with hj | hj
  · rw [(vanish_pure ℓ hg hj).elim y 0, map_zero, map_zero, map_zero, map_zero, map_zero, mul_zero]
  rw [pullTotal_lof, pullTotal_lof]
  rcases hi.lt_or_eq with hi | rfl
  · rw [cup_lof rfl, int_neg h w (by omega), int_neg h f hi.ne, zero_mul]
  rcases hj.lt_or_eq with hj | rfl
  · rw [cup_lof rfl, int_neg h w (by omega), int_neg h g hj.ne, mul_zero]
  · rw [cup_lof (mul_add 2 d e).symm, int_lof, int_lof, int_lof, F]

theorem int_pair (x y x' y') : int (d + e) h w (cupTotal ℓ W (cupTotal ℓ W (pullTotal ℓ a x) (pullTotal ℓ b y)) (cupTotal ℓ W (pullTotal ℓ b y') (pullTotal ℓ a x'))) =
    int d h f (cupTotal ℓ X x x') * int e h g (cupTotal ℓ Y y y') := by
  rw [assoc, ← assoc (pullTotal ℓ b y), ← pull_cup]
  generalize cupTotal ℓ Y y y' = z
  refine ind (F := ℚ_[ℓ]) x' (fun i x' => ?_) fun a b ha hb => by rw [map_add, map_add, map_add, map_add, map_add, map_add, ha, hb, add_mul]
  refine ind (F := ℚ_[ℓ]) z (fun j z => ?_) fun a b ha hb => by rw [map_add, map_add, LinearMap.add_apply, map_add, map_add, map_add, ha, hb, mul_add]
  rw [pullTotal_lof, pullTotal_lof, Tot.comm, ← pullTotal_lof, ← pullTotal_lof, map_smul, map_smul, ← assoc, ← pull_cup, int_cross hf hg F]
  by_cases hj : j = 2 * e
  · rw [Even.neg_one_pow ⟨e * i, by rw [hj]; ring⟩, one_smul]
  · rw [int_neg h g hj, mul_zero, smul_zero]

end MainClauses.ArithmeticGeometry.Chow.Tensor.Kun

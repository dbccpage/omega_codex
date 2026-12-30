import Gln.Results.AllFields.TensorMotives.Steps
import Gln.Results.AllFields.Kunneth.PureSchemeProducts

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits ReciprocityAllWeights.EtaleCohomologyOfVarieties
open UnitarySimilitudeShimura (Sp)
open CharactersWithLocalConditions (Qb)

namespace MainClauses.ArithmeticGeometry.Chow.Tensor.Kun

attribute [local irreducible] EtaleCohomologyTheory.W adicCupProduct integral primeTrace

variable {ℓ : ℕ} [Fact ℓ.Prime] (h : Hyper ℓ Qb) {W X Y : Scheme.{0}} {f : X ⟶ Sp Qb} {g : Y ⟶ Sp Qb} {a : W ⟶ X} {b : W ⟶ Y} {d e : ℕ}

theorem integral_iso (ε : X ⟶ Y) [IsIso ε] (hf : IsPrime d f) (hg : IsPrime d g) (w : ε ≫ g = f) (y) : integral h d f (pull ε _ y) = integral h d g y := by
  have := Natural.primeTrace_pull Leaves.prime GradedCompositionPairing.cast_ne (𝟙 _) (𝟙 _) (by simp) ε hg hf (w.trans (Category.comp_id _).symm) y
  rw [Natural.pull_id, GradedCompositionPairing.prime_eq h st_sheets Leaves.prime Leaves.push hf, GradedCompositionPairing.prime_eq h st_sheets Leaves.prime Leaves.push hg] at this
  exact smul_left_injective _ (h.top d).1 this

theorem pull_cross {T C A B : Scheme.{0}} {ε : T ⟶ C} {c : C ⟶ W} {p : T ⟶ A} {q : T ⟶ B} {α : A ⟶ X} {β : B ⟶ Y} {i j n : ℕ} (s : i + j = n) (ea : ε ≫ c ≫ a = p ≫ α)
    (eb : ε ≫ c ≫ b = q ≫ β) (x : H ℓ X i) (y : H ℓ Y j) : pull ε n (pull c n (adicCupProduct n s (pull a i x) (pull b j y))) = adicCupProduct n s (pull p i (pull α i x)) (pull q j (pull β j y)) := by
  rw [(st_cup ℓ).pull_cup, (st_cup ℓ).pull_cup, Natural.pull_pull c, Natural.pull_pull c, Natural.pull_pull ε, Natural.pull_pull ε, ea, eb, Natural.pull_pull p, Natural.pull_pull q]

theorem fubini (one : St_one) (sq : IsPullback a b f g) (hf : IsPure d f) (hg : IsPure e g) (x y) :
    integral h (d + e) (a ≫ f) (adicCupProduct _ (mul_add 2 d e).symm (pull a _ x) (pull b _ y)) = integral h d f x * integral h e g y := by
  obtain ⟨σ, hσ⟩ := exists_equiv sq hf hg
  obtain ⟨_, pf, -⟩ := (st_sheets Qb d X).2 f hf
  obtain ⟨_, pg, -⟩ := (st_sheets Qb e Y).2 g hg
  obtain ⟨_, pw, -⟩ := (st_sheets Qb _ W).2 _ (pure sq hf hg)
  have := Fintype.ofFinite (irreducibleComponents X)
  have := Fintype.ofFinite (irreducibleComponents Y)
  have := Fintype.ofFinite (irreducibleComponents W)
  rw [GradedGaloisDescent.integral_sum h st_sheets Leaves.prime Leaves.push (pure sq hf hg), GradedGaloisDescent.integral_sum h st_sheets Leaves.prime Leaves.push hf,
    GradedGaloisDescent.integral_sum h st_sheets Leaves.prime Leaves.push hg, Finset.sum_mul_sum, ← Fintype.sum_prod_type', ← σ.sum_comp]
  refine Finset.sum_congr rfl fun p _ => ?_
  obtain ⟨ε, _, ea, eb⟩ := hσ p
  refine (integral_iso h ε (Product.isPrime st_maps (pf p.1) (pg p.2)) (pw _) (by rw [reassoc_of% ea]) _).symm.trans (Eq.trans (congrArg _ ?_) (one ℓ d e _ _ _ _ (pf p.1) (pg p.2) h _ _))
  exact pull_cross _ ea eb x y

end MainClauses.ArithmeticGeometry.Chow.Tensor.Kun

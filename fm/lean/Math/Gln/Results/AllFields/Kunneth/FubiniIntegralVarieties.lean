import Gln.Results.AllFields.TensorMotives.Steps
import Gln.Results.AllFields.Kunneth.BirationalModel
import Gln.Results.AllFields.Kunneth.HyperplaneClasses

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits ReciprocityAllWeights.EtaleCohomologyOfVarieties
open CharactersWithLocalConditions (Qb)

namespace MainClauses.ArithmeticGeometry.Chow.Tensor

open Formula (pull_pull)
open GradedCompositionPairing (cast_ne prime_eq)

attribute [local irreducible] EtaleCohomologyTheory.W adicCupProduct integral primeTrace

namespace One

variable {ℓ : ℕ} [Fact ℓ.Prime] (h : Hyper ℓ Qb) {d m : ℕ} {X : Scheme.{0}} {f : X ⟶ Spec (.of Qb)} (hf : IsPrime d f)

include hf

theorem integral_eq {x s} (e : primeTrace ℓ d f x = s • prod d fun _ => h.h d) : integral h d f x = s :=
  smul_left_injective _ (h.top d).1 ((prime_eq h st_sheets Leaves.prime Leaves.push hf x).symm.trans e)

theorem line : ∃ (φ : X ⟶ Space Qb d) (m : ℕ), φ ≫ Space.π Qb d = f ∧ m ≠ 0 ∧ HasDegree φ m ∧
    ∀ x, ∃ s : ℚ_[ℓ], x = s • prod d (fun _ => pull φ 2 (h.h d)) ∧ integral h d f x = s * m := by
  obtain ⟨n, e, he, rfl⟩ := hf.2.1
  obtain ⟨M, φ, V, hl, _, hV, hE, hD, -⟩ := Leaves.proj Qb d n X e hf.2 ⊥ (by simp)
  obtain ⟨m, hm, h0⟩ := (st_degreeAt Qb d X φ).2.2 V hV hE
  have := hf.1
  have ne := (h0 hD.nonempty.to_subtype).ne'
  obtain ⟨tr, -, bij, -⟩ := (Leaves.prime Qb ℓ cast_ne d X).1 _ hf
  refine ⟨φ, m, hl.1, ne, hm, fun x => ⟨_, bij.1 ?_, (div_mul_cancel₀ _ (Nat.cast_ne_zero.2 ne)).symm⟩⟩
  rw [map_smul, ← (st_cup ℓ).pull_prod φ d fun _ => h.h d, tr φ hl.1 m hm, smul_smul, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 ne)]
  exact prime_eq h st_sheets Leaves.prime Leaves.push hf x

end One

open Tensor.One

theorem constant_one : St_one := by
  intro ℓ _ d e X Y f g hf hg h x y
  obtain ⟨φ, m, rfl, m0, hm, hx⟩ := line h hf
  obtain ⟨ψ, m', rfl, m0', hm', hy⟩ := line h hg
  obtain ⟨s, rfl, hs⟩ := hx x
  obtain ⟨t, rfl, ht⟩ := hy y
  obtain ⟨T, ρ, k, hT, bir, base, deg, L, _, p, a, _, c, c₁, c₂⟩ := model hf hg hm hm' (mul_ne_zero m0 m0')
  have hP := Product.isPrime st_maps hf hg
  have := hT.1
  obtain ⟨U, u, hU⟩ := agree h (by simp only [base, Category.assoc]) c c₁
  obtain ⟨V, v, hV⟩ := agree h (by simp only [base, Category.assoc, pullback.condition]) c c₂
  have key := (cup_prod (pull (ρ ≫ pullback.fst _ _ ≫ φ) 2 (h.h d)) (pull (ρ ≫ pullback.snd _ _ ≫ ψ) 2 (h.h e)) d e _ rfl (mul_add 2 d e).symm).trans
      (prod_eq h (k := k) cast_ne _ fun i => by
    cases i using Fin.addCases with
    | left i => exact ⟨U, by rwa [ite_eq_left (show (i.castAdd e).1 < d from i.2)], hU 0, hU i.succ⟩
    | right i => exact ⟨V, by rwa [ite_eq_right (show ¬(i.natAdd d).1 < d by simp)], hV 0, hV i.succ⟩)
  rw [hs, ht]
  refine integral_eq h hP ?_
  rw [← ((Leaves.prime Qb ℓ cast_ne _ _).1 _ hP).2.2.2 T ρ hT bir, LinearMap.comp_apply, (st_cup ℓ).pull_cup]
  simp only [map_smul, LinearMap.smul_apply, (st_cup ℓ).pull_prod, pull_pull]
  rw [key, ← (st_cup ℓ).pull_prod k _ fun _ => h.h _, ((Leaves.prime Qb ℓ cast_ne _ _).1 _ hT).1 k base _ deg, smul_smul, smul_smul, Nat.cast_mul]
  congr 1
  ring

end MainClauses.ArithmeticGeometry.Chow.Tensor

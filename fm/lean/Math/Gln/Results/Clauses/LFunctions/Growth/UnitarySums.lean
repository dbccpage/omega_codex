import Gln.Results.Clauses.LFunctions.Growth.Statement
import Gln.Results.Clauses.LFunctions.Growth.FunctionalEquationSteps
import Gln.Results.Clauses.LFunctions.GrandRiemannHypothesis.Main

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Complex
open scoped Classical ComplexConjugate Pointwise

noncomputable section
namespace MainClauses.ArithmeticGeometry.Growth
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF Isob dualI)

variable {k : Fld} [NumberField k] {A : Isob k} {μ : Multiset ℂ} {C : ℝ} {η : ℂ} {Λ f : ℂ → ℂ}

theorem group : LanglandsGroup := Collection.Top.langlandsGroup.2.1.imp fun _ h => h.1

theorem card_shifts (A : Isob k) : (shifts A).card = AutomorphicTensorProduct.rank A * Module.finrank ℚ k := by
  have e (τ) : (BaseChangeAndInduction.pE A τ).card = AutomorphicTensorProduct.rank A :=
    (Multiset.card_bind ..).trans (congrArg Multiset.sum (Multiset.map_congr rfl fun π _ => ReciprocityAllWeights.GaloisAwayFromEll.card_archimedeanParameter π.f τ))
  have r (w) : ((realParameter A w).bind LocalLanglandsTheory.Arch.shR).card = AutomorphicTensorProduct.rank A := by
    rw [← e w.1.embedding, Factor.pE_real_eq_resRC_recR, restrictRealParameterToComplex, Multiset.card_bind, Multiset.card_bind]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun a _ => ?_)
    rcases a with ⟨a | a, x⟩ <;> rfl
  have c (w) : ((complexParameter A w).bind LocalLanglandsTheory.Arch.shC).card = AutomorphicTensorProduct.rank A * 2 := by
    rw [← e w.1.embedding, Factor.pE_complex_eq_recC, Multiset.card_bind]
    simp [LocalLanglandsTheory.Arch.shC]
  rw [LocalLanglandsTheory.Arch.shifts_eq, Multiset.card_add, Multiset.card_sum, Multiset.card_sum, ← InfinitePlace.card_add_two_mul_card_eq_rank]
  simp only [r, c, Finset.sum_const, Finset.card_univ, smul_eq_mul, InfinitePlace.nrRealPlaces, InfinitePlace.nrComplexPlaces, ← Nat.card_eq_fintype_card]
  show Nat.card (RP k) * AutomorphicTensorProduct.rank A + Nat.card (CP k) * (AutomorphicTensorProduct.rank A * 2) = AutomorphicTensorProduct.rank A * (Nat.card (RP k) + 2 * Nat.card (CP k))
  ring

theorem completed_functional_equation_of_unitary_sum (u : AutomorphicTensorProduct.Unit A) (c : Completes (localLFactorInv A) μ (poles A) C η Λ) (df : Differentiable ℂ f) (poly : RankinSelbergTheory.Poly f)
    (hf : ∀ s : ℂ, 1 < s.re → HasProd (fun v => (localLFactorInv A v s)⁻¹) (f s / ((poles A).map fun τ : ℝ => s - 1 - τ * I).prod)) : Data μ (poles A) C η Λ f := by
  have c0 : (C : ℂ) ≠ 0 := ofReal_ne_zero.2 c.2.1.ne'
  obtain ⟨M, hM⟩ := Grand.euler poles_main.2.1 k A fun v => ⟨Grand.dim A v, Pairs.bounded group u v⟩
  have split (s) : Two.R (poles A) s = ((poles A).map fun τ : ℝ => s - τ * I).prod * ((poles A).map fun τ : ℝ => s - 1 - τ * I).prod := Multiset.prod_map_mul
  have Q0 (s : ℂ) (hs : 1 < s.re) : ((poles A).map fun τ : ℝ => s - 1 - τ * I).prod ≠ 0 := right_ne_zero_of_mul (split s ▸ Two.R_ne _ hs)
  have dQ : Differentiable ℂ fun s => ((poles A).map fun τ : ℝ => s - τ * I).prod := Two.differentiable_multiset_prod₂ _ (fun (τ : ℝ) s => s - τ * I) fun _ _ => by fun_prop
  have all := Two.half (F := fun s => Λ s * Two.G μ s) (G := fun s => f s * (C : ℂ) ^ (s / 2) * ((poles A).map fun τ : ℝ => s - τ * I).prod)
    (c.2.2.2.1.mul (Two.G_diff _)) ((df.mul (Differentiable.const_cpow (by fun_prop) (.inl c0))).mul dQ) 1 fun s hs => by
      have e : Λ s * Two.G μ s / ((C : ℂ) ^ (s / 2) * Two.R (poles A) s) = _ := (c.2.2.2.2.2 s hs).unique (hf s hs)
      rw [div_eq_iff (mul_ne_zero (cpow_ne_zero_iff.2 (.inl c0)) (Two.R_ne _ hs)), split] at e
      refine e.trans ?_
      rw [show ∀ a b c d : ℂ, a / b * (c * (d * b)) = a * c * d * (b / b) from fun a b c d => by ring, div_self (Q0 s hs), mul_one]
  refine ⟨c.1, c.2.1, c.2.2.1, df, c.2.2.2.2.1, poly, ⟨M, fun s hs => ?_⟩, congrFun all⟩
  have := hM s _ hs (hf s (by linarith))
  rwa [norm_div, div_le_iff₀ (norm_pos_iff.2 (Q0 s (by linarith)))] at this

theorem moderate (S : St_strips) (A : Isob k) (u : AutomorphicTensorProduct.Unit A) : IsModerate k (localLFactorInv A) (poles A) (AutomorphicTensorProduct.rank A) := by
  obtain ⟨⟨C, η, Λ, c, z⟩, -, f, df, poly, ne, hf⟩ := poles_main.2.1 k A u
  refine ⟨⟨_, C, η, Λ, c, z⟩, fun μ C η Λ c => ?_, f, df, (S _ _ _ _ _ _ (completed_functional_equation_of_unitary_sum u c df poly hf)).2.1, poly, ne, hf⟩
  obtain rfl := (((ofInterface group).2.rootNumber k A u).2.2 _ _ _ _ _ c).1
  obtain ⟨o, -, r⟩ := S _ _ _ _ _ _ (completed_functional_equation_of_unitary_sum u c df poly hf)
  refine ⟨card_shifts A, o, fun pos => r (Multiset.card_pos.1 ?_)⟩
  rw [card_shifts]
  exact mul_pos pos Module.finrank_pos

end MainClauses.ArithmeticGeometry.Growth

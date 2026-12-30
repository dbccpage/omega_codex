import Gln.Results.AllFields.NonUnitaryPairs.IsobaricLFunction
import Gln.Results.AllFields.NonUnitaryPairs.FiniteProducts

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Complex
open scoped Classical Pointwise

noncomputable section
namespace SectionsAndComplements.Close.NonUnitaryPairs
open MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.Model MainClauses.ArithmeticGeometry.Growth AutomorphicRepresentationsGL LocalLanglandsTheory
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF Isob)
open AutomorphicRepresentation (Fam)
open CompletedLFunctionResults (Aux InverseLocalLFactor₂ globalEpsilon HasCompletedEulerProduct globalConductorNorm pol)

theorem prod_of_add {α ι : Type} [AddCommMonoid α] (g : α → ℂ) (zero : g 0 = 1) (add : ∀ a b, g (a + b) = g a * g b) (S : Finset ι) (A : ι → α) :
    g (∑ i ∈ S, A i) = ∏ i ∈ S, g (A i) := by
  induction S using Finset.induction_on with
  | empty => simpa using zero
  | insert i S no ih => rw [Finset.sum_insert no, Finset.prod_insert no, add, ih]

theorem sum_bind {α β ι : Type} (S : Finset ι) (A : ι → Multiset α) (f : α → Multiset β) : (∑ i ∈ S, A i).bind f = ∑ i ∈ S, (A i).bind f := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S no ih => rw [Finset.sum_insert no, Finset.sum_insert no, Multiset.add_bind, ih]

variable {k : Fld} [NumberField k] {F : Type} [Field F] [NumberField F] {σ : k ≃+* F} {n : ℕ} {ψ : Fam F n} {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {rec : LocalCorrespondence.Rec}
  {ι : Type} [Fintype ι] {m : ι → ℕ} {φ : ∀ i, Fam F (m i)} {x : ι → ℝ} {A : ι → Isob k}

theorem exponents_sum (hx : ∀ i, exponents (A i) ⊆ {x i}) : exponents (∑ i, A i) ⊆ Set.range x := fun _ ⟨π, u, p⟩ => by
  obtain ⟨i, -, p⟩ := Multiset.mem_sum.1 p
  exact ⟨i, (hx i ⟨π, u, p⟩).symm⟩

theorem exponents_sum_eq (hx : ∀ i, exponents (A i) = {x i}) : exponents (∑ i, A i) = Set.range x := by
  refine (exponents_sum fun i => (hx i).subset).antisymm ?_
  rintro _ ⟨i, rfl⟩
  obtain ⟨π, u, p⟩ := (hx i).superset rfl
  exact ⟨π, u, Multiset.mem_sum.2 ⟨i, Finset.mem_univ i, p⟩⟩

theorem mixed (L : LocalCorrespondence.IsLocalLanglandsData a ε rec) (h : Has σ ψ (∑ i, A i)) (hφ : ∀ i, Has σ (φ i) (A i)) (hx : ∀ i, exponents (A i) ⊆ {x i}) :
    Mixed ε ψ φ x fun i => allPoles (A i) := by
  have e (s) : epsilon (∑ i, A i) s = ∏ i, epsilon (A i) s := prod_of_add (epsilon · s) ((result.2.2.1 k 0).2.2.1 s)
    (fun B C => epsilon_add (result.2.2.1 k B).2.1 (result.2.2.1 k C).2.1 s) _ A
  have l (X : Aux F) (s v) : InverseLocalLFactor₂ X ψ v s = ∏ i, InverseLocalLFactor₂ X (φ i) v s := by
    rcases v with v | w
    · simp only [((factors L h).finite X v).1, fun i => ((factors L (hφ i)).finite X v).1]
      exact prod_of_add (localLFactorInv · _ s) (Loc.prods 0 _ s).1 (fun B C => localLFactorInv_isobaric_add B C _ s) _ A
    · rw [((CompletedLFunctionTheory.dIc k F σ n ψ _ h).2.2.2 X s).1 w, Finset.prod_congr rfl fun i _ => ((CompletedLFunctionTheory.dIc k F σ _ _ _ (hφ i)).2.2.2 X s).1 w]
      exact prod_of_add (fun B => CompletedLFunctionTheory.InfinitePlaceLFactor (family B) _ s) (lFactor_family_zero _ s) (fun B C => lFactor_family_add B C _ s) _ A
  refine ⟨fun i => modulus L (hφ i) (hx i) ▸ riemann_of_has L (hφ i) (hx i), ?_, fun X s => ⟨l X s, ?_⟩, ⟨?_, fun i => conductorNorm_pos _⟩, fun X E E' b c => ?_⟩
  · have := riemann_of_has L h (exponents_sum hx)
    rwa [e, norm_prod, Finset.prod_congr rfl fun i _ => modulus L (hφ i) (hx i), show allPoles (∑ i, A i) = ∑ i, allPoles (A i) from sum_bind _ A _] at this
  · rw [((global L h).1 X).2, e]
    exact Finset.prod_congr rfl fun i _ => (congrFun ((global L (hφ i)).1 X).2 s).symm
  · have := eps_step L h
    rw [e (-(1 / 2)), Finset.prod_congr rfl fun i _ => eps_step L (hφ i), Finset.prod_mul_distrib, ← e, ← ofReal_prod] at this
    exact ofReal_injective (mul_left_cancel₀ (eps_ne _) this).symm
  · obtain ⟨t, ht⟩ := (Set.finite_range fun i => 1 - x i).bddAbove
    refine congrFun (Two.half (G := fun s => ∏ i, E' i s) b.1 (Differentiable.fun_finsetProd fun i _ => (c i).1) t fun s hs => ?_)
    have lt (i) : 1 - x i < s.re := (ht ⟨i, rfl⟩).trans_lt hs
    obtain ⟨y, p, q⟩ := b.2.2.2 s (by rintro _ ⟨i, rfl⟩; exact lt i)
    choose y' p' q' using fun i => (c i).2.2.2 s (by rintro _ rfl; exact lt i)
    have all : HasProd (fun v => ∏ i, (InverseLocalLFactor₂ X (φ i) v s)⁻¹) (∏ i, y' i) := hasProd_all p'
    simp only [Finset.prod_inv_distrib, ← l X s] at all
    show E s = ∏ i, E' i s
    rw [q, HasProd.unique p all, Finset.prod_congr rfl fun i _ => q' i, Finset.prod_mul_distrib]
    exact congrArg (· * _) (prod_of_add (fun P => pol (edge P) s) rfl (fun B C => prod_bind_add B C _ _) _ _)

end SectionsAndComplements.Close.NonUnitaryPairs

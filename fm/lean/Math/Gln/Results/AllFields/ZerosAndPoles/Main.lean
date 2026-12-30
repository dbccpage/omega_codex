import Gln.Results.AllFields.ZerosAndPoles.UnitaryLifts
import Gln.Results.AllFields.ZerosAndPoles.WeightMultiplicities
import Gln.Results.AllFields.ZerosAndPoles.InfinitelyManyZeros

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Complex Matrix
open scoped Classical

noncomputable section
namespace MainClauses.ArithmeticGeometry.Rest.ZerosAndPoles
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory MainClauses.ArithmeticGeometry.Growth FunctorialOperations
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (CF Isob)

theorem part_twist {k : Fld} [NumberField k] {A : Isob k} (u : AutomorphicTensorProduct.Unit A) (x y : ℝ) : part (A.map (normTwist x)) y = if x = y then A.map (normTwist x) else 0 := by
  have e (π) (m : π ∈ A.map (normTwist x)) : y ∈ exponents {π} ↔ x = y := by
    obtain ⟨π', m', rfl⟩ := Multiset.mem_map.1 m
    rw [exponents_single (u π' m')]
    exact eq_comm
  split_ifs with h
  · exact Multiset.filter_eq_self.2 fun π m => (e π m).2 h
  · exact Multiset.filter_eq_nil.2 fun π m c => h ((e π m).1 c)

theorem part_sum {k : Fld} [NumberField k] {ι : Type} (S : Finset ι) (A : ι → Isob k) (y : ℝ) : part (∑ i ∈ S, A i) y = ∑ i ∈ S, part (A i) y :=
  map_sum (⟨⟨fun A => part A y, rfl⟩, fun _ _ => Multiset.filter_add ..⟩ : Isob k →+ Isob k) A S

theorem complexLifts : ComplexLifts := fun D hD k _ s E _ f hf φ g x m r Y y h b => by
  obtain ⟨⟨l⟩, -, -, G⟩ := ((transfers_holds.2.2.2.2.2.2.2.2.2.2.2.2.2 D hD).2 k).2 s E f hf
  obtain ⟨⟨r₀, -, M, e₀⟩, ⟨c, d, w, T, cT, -, e⟩, -⟩ := blocks x st_blocks h
  have lift (j) : ∃ X, Transfer.IsLift (T j) X ∧ AutomorphicTensorProduct.rank X = d j := by
    obtain ⟨F, Y, -, -, -, -, o, -, -, -, -, -, -, u, n, a, b, c, -⟩ := (grand_riemann_langlands_lFunctions_holds.2 k s E f hf).2.2 _ _ (cT j)
    exact ⟨Y, ⟨u, F, o, a, b, c⟩, n⟩
  choose X hX n using lift
  obtain rfl := b.unique l (isComplexLift_sum hX e)
  choose γ hγ using central_compact (k := k) (E := E) (n := fun i => AutomorphicTensorProduct.rank (f i)) x
  have key {H : Type} [Group H] := finrank_weight (G := H) (γ := γ) (y := w) (T := T) e₀
    (fun t t' => compact_injective (by rw [map_mul, hγ, hγ, hγ, ← central_add, ofReal_add, add_mul]))
    (fun t a => compact_injective (by rw [map_mul, map_mul, hγ, central_comm])) fun a t => by rw [map_mul, hγ, e]
  have diff (p q) : Differentiable ℂ fun z => (r (central x z)).val p q := fun z => by
    obtain ⟨φ, hφ⟩ := h.2 p q
    let _ := fun i => Fintype.ofFinite (Emb k (E i))
    have d : Differentiable ℂ fun (z : ℂ) i (t : Emb k (E i)) p q => ((central x z : ComplexLGroup k E fun i => AutomorphicTensorProduct.rank (f i)).left i t).val p q := by
      simp only [central_val, Matrix.smul_apply, smul_eq_mul]
      fun_prop
    exact ((hφ (central x z).left).1.comp z (d z)).congr_of_eventuallyEq (.of_forall fun z => (hφ (central x z).left).2)
  have ext (v : Fin m → ℂ) (a : ∀ t : ℝ, (r (central x (t * I))).val *ᵥ v = exp (t * I * y) • v) (z) : (r (central x z)).val *ᵥ v = exp (z * y) • v := funext fun p =>
    sub_eq_zero.1 (SatoTateMaximalCompact.SelfAdj.entire (F := fun z => ((r (central x z)).val *ᵥ v) p - exp (z * y) * v p)
      ((Differentiable.fun_sum fun q _ => (diff p q).mul_const _).fun_sub (by fun_prop)) (fun t => sub_eq_zero.2 (congrFun (a t) p)) z)
  intro V
  refine ⟨?_, fun τ ν hν => ?_⟩
  · rw [key (H := Unit) 1 1 (by simp) y V fun v => mem_ker.trans ⟨fun a _ t => by simpa [hγ] using a _, fun a => ext v fun t => by simpa [hγ] using a () t⟩,
      part_sum, rank_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [part_twist (hX j).1]
    split_ifs
    · rw [rank_twist, n, Transfer.multiplicity]
      exact (Module.finrank_fin_fun ℂ).symm.trans ((finrank_top ℂ _).symm.trans (congrArg (fun V : Submodule ℂ (Fin (d j) → ℂ) => Module.finrank ℂ V)
        (Submodule.eq_top_iff'.2 fun v => mem_ker.2 fun _ => by simp).symm))
    · rfl
  · rw [key φ ν hν.2.1 y _ fun v => ?_, Multiset.count_sum']
    · refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs with c
      · rw [← (((G _ _ (cT j)).2 _ (hX j)).2.2.1 φ g).2.2 τ ν hν, MainClauses.ArithmeticGeometry.LFunctionPoles.count_poles, ← neg_sub, ← count_allPoles, count_twist, c, sub_add_cancel]
      · refine Multiset.count_eq_zero.2 fun a => ?_
        have : normPower k (y - τ * I) ∈ part ((X j).map (normTwist (w j))) y := Multiset.mem_filter.2 ⟨a, by simpa using power_mem (Multiset.mem_singleton_self (normPower k (y - τ * I)))⟩
        rw [part_twist (hX j).1, if_neg c] at this
        exact Multiset.notMem_zero _ this
    · rw [Submodule.mem_inf, mem_ker, mem_ker]
      simp only [map_mul, hγ, Units.val_mul, ← mulVec_mulVec]
      refine ⟨fun a g t => by rw [a.1, mulVec_smul, a.2, smul_smul], fun a => ?_⟩
      have b := ext v fun t => by simpa using a 1 t
      exact ⟨b, fun g => by simpa [b] using a g 0⟩

theorem result : Result := ⟨Growth.result, transfers_holds, grand_riemann_langlands_lFunctions_holds, exactLifts.2.2.2.2.2.2.1, orders s_zeros, lifts s_zeros, complexLifts⟩

end MainClauses.ArithmeticGeometry.Rest.ZerosAndPoles

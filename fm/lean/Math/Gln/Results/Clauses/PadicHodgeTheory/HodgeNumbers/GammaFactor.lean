import Gln.Results.Clauses.PadicHodgeTheory.HodgeNumbers.Statement

set_option autoImplicit false

noncomputable section

open NumberField AlgebraicGeometry CategoryTheory Complex ReciprocityAllWeights.EtaleCohomologyOfVarieties GeneralLinearForms.MainStatements₂
open scoped Classical

namespace MainClauses.ArithmeticGeometry.Hodge

theorem prod_map_sum_replicate (s : Finset ℕ) (h : ℕ → ℕ) (g : ℤ → ℂ) :
    ((∑ a ∈ s, Multiset.replicate (h a) (a : ℤ)).map g).prod = ∏ a ∈ s, g a ^ h a := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Multiset.map_add, Multiset.prod_add, ih, Multiset.map_replicate, Multiset.prod_replicate]

theorem filter_sum_replicate (s : Finset ℕ) (h : ℕ → ℕ) (p : ℤ → Prop) [DecidablePred p] (q : ℕ → Prop) [DecidablePred q] (hpq : ∀ a : ℕ, p a ↔ q a) :
    (∑ a ∈ s, Multiset.replicate (h a) (a : ℤ)).filter p = ∑ a ∈ s with q a, Multiset.replicate (h a) (a : ℤ) := by
  rw [Finset.sum_filter]
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.filter_add, ih]
    congr 1
    by_cases hq : q a
    · rw [if_pos hq]
      exact Multiset.filter_eq_self.2 fun b hb => Multiset.eq_of_mem_replicate hb ▸ (hpq a).2 hq
    · rw [if_neg hq]
      exact Multiset.filter_eq_nil.2 fun b hb hp => hq ((hpq a).1 (Multiset.eq_of_mem_replicate hb ▸ hp))

theorem countP_hodgeTypes {ι : Type} [Fintype ι] (Z : Set (ι → ℂ)) (i : ℕ) :
    (hodgeTypes Z i).countP (2 * · = (i : ℤ)) = if Even i then hodgeNumber Z i (i / 2) else 0 := by
  rw [Multiset.countP_eq_card_filter, hodgeTypes, filter_sum_replicate _ _ _ (fun a => 2 * a = i) fun a => by omega]
  by_cases hi : Even i
  · have hs : (Finset.range (i + 1)).filter (fun a => 2 * a = i) = {i / 2} := by
      obtain ⟨m, hm⟩ := hi
      ext a
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      omega
    rw [if_pos hi, hs, Finset.sum_singleton, Multiset.card_replicate]
  · have hs : (Finset.range (i + 1)).filter (fun a => 2 * a = i) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun a _ ha => hi ⟨a, by omega⟩
    rw [if_neg hi, hs, Finset.sum_empty, Multiset.card_zero]

theorem gamma_eq {k : CharactersWithLocalConditions.Fld} [NumberField k] {X : Scheme.{0}} {n : ℕ} (e : X ⟶ Space k n) (i : ℕ) (D : LocalFactors k)
    (h : ∀ τ, D.hodge τ = hodgeTypes (cone e τ) i) :
    (∀ v : AutomorphicRepresentationsGL.RP k, (D.hodge v.1.embedding).countP (2 * · = (i : ℤ)) = if Even i then hodgeNumber (cone e v.1.embedding) i (i / 2) else 0) ∧
      D.gamma i = gamma e i D.plus D.minus := by
  refine ⟨fun v => by rw [h, countP_hodgeTypes], funext fun s => ?_⟩
  unfold LocalFactors.gamma gamma
  congr 1
  · refine Finset.prod_congr rfl fun v _ => ?_
    rw [LocalFactors.lower, h, hodgeTypes, filter_sum_replicate _ _ _ (fun a => 2 * a < i) (fun a => by omega), prod_map_sum_replicate]
    simp only [Int.cast_natCast]
  · refine Finset.prod_congr rfl fun v _ => ?_
    rw [h, hodgeTypes, prod_map_sum_replicate]
    refine Finset.prod_congr rfl fun a ha => ?_
    have hm : min (a : ℤ) ((i : ℤ) - a) = (min a (i - a) : ℕ) := by
      have := Finset.mem_range.1 ha
      omega
    rw [hm, Int.cast_natCast]

end MainClauses.ArithmeticGeometry.Hodge

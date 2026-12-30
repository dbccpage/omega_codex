import Gln.Results.AllFields.Constituents.Defs
import Gln.Results.AllFields.Constituents.JordanHolderFactors
import Gln.Results.Clauses.AutomorphicForms.IsobaricReciprocity.SemisimpleDecomposition

set_option autoImplicit false

open scoped Classical

namespace MainClauses.ArithmeticGeometry.FiniteType

namespace Character

open IsobaricReciprocityDirectSums SemiBrauer

variable {G E : Type} [Group G] [Field E]

theorem isCharacter_total (M : Multiset (WeilDeligneTheory.IrreducibleCharacters E G)) : IsCharacter (total M) := by
  obtain ⟨l, rfl⟩ := Quot.exists_rep M
  obtain ⟨D, σ, h⟩ := st_assemble G E _ _ _ (fun i => rep (l.get i)) rfl
  have e := sum_chr D h fun i => rep_irreducible _
  simp only [chr_rep] at e
  rw [Fin.univ_val_map, List.ofFn_get] at e
  exact ⟨_, σ, congrFun e⟩

variable [CharZero E] {c : ℕ} {m : Fin c → ℕ} {σ : ∀ a, G →* GL (Fin (m a)) E}

theorem isCharacter_sub {M N : Multiset (WeilDeligneTheory.IrreducibleCharacters E G)} : (IsCharacter fun g => total M g - total N g) ↔ N ≤ M := by
  rw [Multiset.le_iff_exists_add]
  refine ⟨fun ⟨_, σ, h⟩ => ⟨factors σ, total_injective (funext fun g => ?_)⟩, ?_⟩
  · rw [map_add, Pi.add_apply, ← trace_factors, ← h, add_sub_cancel]
  · rintro ⟨P, rfl⟩
    simpa using isCharacter_total P

theorem chr_injective (h : AreDistinct σ) : Function.Injective fun a => irreducibleCharacter (σ a) (h a).1 := fun a b e => (h a).2 b (of_chr_eq _ _ e).1

end Character

open Character

theorem characters : St_Characters := by
  intro G E _ _ _ _
  refine ⟨fun T _ r ρ => ?_, fun τ z h e => ?_, fun τ ν ρ => ?_, fun τ ν ρ h e => ?_, fun τ ρ h => ?_, fun τ ρ h h' => ?_⟩
  · have := Fintype.ofFinite T
    let s := Finset.univ.biUnion fun t => (factors (ρ t)).toFinset
    let x : Fin s.card → WeilDeligneTheory.IrreducibleCharacters E G := fun a => (s.equivFin.symm a).1
    have inj : x.Injective := Subtype.val_injective.comp s.equivFin.symm.injective
    refine ⟨s.card, _, fun a => rep (x a), fun t a => (factors (ρ t)).count (x a), fun a => ⟨rep_irreducible _, fun b h => inj ?_⟩, fun a => ?_, fun t g => ?_⟩
    · rwa [isSubquotient_iff (rep_irreducible _), factors_eq (rep_irreducible _), chr_rep, chr_rep, Multiset.mem_singleton] at h
    · obtain ⟨t, -, ht⟩ := Finset.mem_biUnion.1 (s.equivFin.symm a).2
      exact ⟨t, Multiset.count_ne_zero.2 (Multiset.mem_toFinset.1 ht)⟩
    · have e := eq_sum_count inj (M := factors (ρ t)) fun y m =>
        ⟨s.equivFin ⟨y, Finset.mem_biUnion.2 ⟨t, Finset.mem_univ t, Multiset.mem_toFinset.2 m⟩⟩, congrArg Subtype.val (s.equivFin.symm_apply_apply _)⟩
      rw [charpoly_iff.2 e, poly_sum]
      simp only [poly, Multiset.map_singleton, Multiset.prod_singleton]
  · have li : LinearIndependent E fun a g => (τ a g).val.trace := (WeilDeligneTheory.linearIndependent_irreducibleCharacters (E := E) (H := G)).comp _ (chr_injective h)
    refine funext fun a => (Int.cast_eq_zero (α := E)).1 (Fintype.linearIndependent_iff.1 li (fun a => (z a : E)) (funext fun g => ?_) a)
    rw [Finset.sum_apply]
    exact e g
  · simp only [total_sum, trace_iff]
    simp only [← charpoly_iff, poly_sum, ← charpoly_factors]
  · have one (a) := factors_eq (h a).1
    simp only [total_sum, trace_factors (ρ := ρ), isCharacter_sub, one] at e
    refine ⟨fun a => (factors ρ).count _, fun a => (Multiset.count_le_of_le _ e).trans (count_sum (chr_injective h) ν a).le, ?_⟩
    simp only [total_sum, trace_iff, one]
    refine eq_sum_count (chr_injective h) fun y m => ?_
    obtain ⟨a, -, ha⟩ := Multiset.mem_sum.1 (Multiset.mem_of_le e m)
    exact ⟨a, (Multiset.mem_singleton.1 (Multiset.mem_of_mem_nsmul ha)).symm⟩
  · simp only [trace_factors, isCharacter_sub, isSubquotient_iff h, factors_eq h, Multiset.singleton_le]
  · simp only [charpoly_factors (ρ := ρ), charpoly_iff, isSubquotient_iff h, factors_eq h, factors_eq h', Multiset.mem_singleton, Multiset.singleton_inj]

end MainClauses.ArithmeticGeometry.FiniteType

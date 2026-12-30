import Gln.Results.AllFields.ProperMotives.SubquotientCharpoly
import Gln.Results.Clauses.AutomorphicForms.IsobaricReciprocity.BrauerNesbitt

set_option autoImplicit false

noncomputable section

open Matrix Polynomial
open scoped Classical

namespace MainClauses.ArithmeticGeometry.FiniteType

namespace Character

open IsobaricReciprocityDirectSums SemiBrauer Complete

theorem count_sum {α : Type} [DecidableEq α] {c : ℕ} {x : Fin c → α} (inj : x.Injective) (ν : Fin c → ℕ) (b : Fin c) : (∑ a, ν a • ({x a} : Multiset α)).count (x b) = ν b := by
  simp [Multiset.count_sum', Multiset.count_singleton, inj.eq_iff]

theorem eq_sum_count {α : Type} [DecidableEq α] {c : ℕ} {x : Fin c → α} (inj : x.Injective) {M : Multiset α} (h : ∀ y ∈ M, ∃ a, x a = y) : M = ∑ a, M.count (x a) • {x a} := by
  ext y
  by_cases hy : ∃ a, x a = y
  · obtain ⟨a, rfl⟩ := hy
    exact (count_sum inj (fun a => M.count (x a)) a).symm
  · rw [Multiset.count_eq_zero_of_notMem fun m => hy (h y m), Multiset.count_sum']
    refine (Finset.sum_eq_zero fun a _ => ?_).symm
    rw [Multiset.count_nsmul, Multiset.count_singleton, ite_eq_right fun e => hy ⟨a, e.symm⟩, mul_zero]

variable {G E : Type} [Group G] [Field E] {n r : ℕ} {τ : G →* GL (Fin n) E} {ρ : G →* GL (Fin r) E}

def rep (θ : WeilDeligneTheory.IrreducibleCharacters E G) : G →* GL (Fin θ.2.choose) E := θ.2.choose_spec.choose.toHomUnits

theorem rep_irreducible (θ : WeilDeligneTheory.IrreducibleCharacters E G) : IsIrreducible (rep θ) := θ.2.choose_spec.choose_spec.1

theorem chr_rep (θ : WeilDeligneTheory.IrreducibleCharacters E G) : irreducibleCharacter (rep θ) (rep_irreducible θ) = θ := Subtype.ext θ.2.choose_spec.choose_spec.2.symm

def total : Multiset (WeilDeligneTheory.IrreducibleCharacters E G) →+ G → E := Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom Subtype.val)

def poly (M : Multiset (WeilDeligneTheory.IrreducibleCharacters E G)) (g : G) : E[X] := (M.map fun θ => (rep θ g).val.charpoly).prod

theorem total_singleton (θ : WeilDeligneTheory.IrreducibleCharacters E G) : total {θ} = θ.1 := by simp [total]

theorem poly_sum {c : ℕ} (ν : Fin c → ℕ) (M : Fin c → Multiset (WeilDeligneTheory.IrreducibleCharacters E G)) (g : G) (s : Finset (Fin c)) : poly (∑ a ∈ s, ν a • M a) g = ∏ a ∈ s, poly (M a) g ^ ν a := by
  induction s using Finset.induction_on with
  | empty => simp [poly]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, ← ih, poly, Multiset.map_add, Multiset.prod_add, Multiset.map_nsmul, Multiset.prod_nsmul]; rfl

theorem total_eq (M : Multiset (WeilDeligneTheory.IrreducibleCharacters E G)) (g : G) : total M g = -(poly M g).nextCoeff := by
  rw [poly, Monic.nextCoeff_multiset_prod _ _ fun _ _ => charpoly_monic _]
  induction M using Multiset.induction_on with
  | empty => simp
  | cons θ M ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, neg_add, ← ih, ← Multiset.singleton_add, map_add, total_singleton, ← trace_eq_neg_charpoly_nextCoeff]
    exact congrArg (· + total M g) (congrFun (congrArg Subtype.val (chr_rep θ).symm) g)

variable [CharZero E]

theorem total_injective : Function.Injective (total (G := G) (E := E)) := WeilDeligneTheory.multiset_map_sum_injective WeilDeligneTheory.linearIndependent_irreducibleCharacters

theorem of_chr_eq (h : IsIrreducible τ) (h' : IsIrreducible ρ) (e : irreducibleCharacter τ h = irreducibleCharacter ρ h') : IsSubquotient τ ρ ∧ ∀ g, (τ g).val.charpoly = (ρ g).val.charpoly := by
  have e' := congrArg Subtype.val e
  obtain rfl : n = r := by
    have : (τ 1).val.trace = (ρ 1).val.trace := congrFun e' 1
    simpa using this
  obtain ⟨A, B, AB, BA, hA⟩ := WeilDeligneTheory.bn' (ρ := mat τ) (ρ' := mat ρ) h h' e'
  replace hA (g) : (τ g).val * A = A * (ρ g).val := hA g
  refine ⟨Sub.IsMap.quotient (q := A.mulVecLin) (fun g x => ?_) fun x => ⟨B *ᵥ x, ?_⟩, fun g => ?_⟩
  · rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, mulVec_mulVec, hA]
  · rw [mulVecLin_apply, mulVec_mulVec, AB, one_mulVec]
  · rw [← mul_one (τ g).val, ← AB, ← mul_assoc, hA, charpoly_mul_comm, ← mul_assoc, BA, one_mul]

theorem exists_factors (r : ℕ) (ρ : G →* GL (Fin r) E) : ∃ M, (∀ g, (ρ g).val.charpoly = poly M g) ∧ ∀ θ ∈ M, IsSubquotient (rep θ) ρ := by
  induction r using Nat.strong_induction_on with | _ r ih => ?_
  rcases r.eq_zero_or_pos with rfl | pos
  · exact ⟨0, fun g => by simp [poly, Matrix.charpoly], by simp⟩
  by_cases h : IsIrreducible ρ
  · have e := of_chr_eq _ h (chr_rep (irreducibleCharacter ρ h))
    exact ⟨{irreducibleCharacter ρ h}, fun g => by simp [poly, e.2], fun θ m => Multiset.mem_singleton.1 m ▸ e.1⟩
  obtain ⟨a, ha, b, hb, S, T, hS, hT, e⟩ := Sub.exists_smaller pos h
  obtain ⟨M, hM, sM⟩ := ih a ha S
  obtain ⟨N, hN, sN⟩ := ih b hb T
  refine ⟨M + N, fun g => ?_, fun θ m => (Multiset.mem_add.1 m).elim (fun m => Sub.trans (sM θ m) hS) fun m => Sub.trans (sN θ m) hT⟩
  rw [e, hM, hN, poly, poly, poly, Multiset.map_add, Multiset.prod_add]

variable (ρ) in
def factors : Multiset (WeilDeligneTheory.IrreducibleCharacters E G) := (exists_factors r ρ).choose

theorem charpoly_factors (g : G) : (ρ g).val.charpoly = poly (factors ρ) g := (exists_factors r ρ).choose_spec.1 g

theorem trace_factors (g : G) : (ρ g).val.trace = total (factors ρ) g := by rw [total_eq, ← charpoly_factors, trace_eq_neg_charpoly_nextCoeff]

theorem trace_iff {M} : (∀ g, (ρ g).val.trace = total M g) ↔ factors ρ = M :=
  ⟨fun h => total_injective (funext fun g => (trace_factors g).symm.trans (h g)), fun h => h ▸ trace_factors⟩

theorem charpoly_iff {M} : (∀ g, (ρ g).val.charpoly = poly M g) ↔ factors ρ = M :=
  ⟨fun h => trace_iff.1 fun g => by rw [total_eq, ← h, trace_eq_neg_charpoly_nextCoeff], fun h => h ▸ charpoly_factors⟩

theorem factors_eq (h : IsIrreducible τ) : factors τ = {irreducibleCharacter τ h} := trace_iff.1 fun g => by rw [total_singleton]; rfl

theorem isSubquotient_iff (h : IsIrreducible τ) : IsSubquotient τ ρ ↔ irreducibleCharacter τ h ∈ factors ρ := by
  refine ⟨fun s => ?_, fun m => Sub.trans (of_chr_eq h _ (chr_rep _).symm).1 ((exists_factors r ρ).choose_spec.2 _ m)⟩
  obtain ⟨_, _, _, W, U, Q, -, -, e, e'⟩ := Sub.exists_complement s
  have : factors ρ = factors U + factors τ + factors Q := charpoly_iff.1 fun g => by
    rw [e', e, charpoly_factors, charpoly_factors, charpoly_factors]
    simp only [poly, Multiset.map_add, Multiset.prod_add]
  simp [this, factors_eq h]

variable {c : ℕ} {m : Fin c → ℕ} {σ : ∀ a, G →* GL (Fin (m a)) E}

theorem total_sum (ν : Fin c → ℕ) (g : G) : ∑ a, (ν a : E) * (σ a g).val.trace = total (∑ a, ν a • factors (σ a)) g := by
  simp [trace_factors]

end Character

end MainClauses.ArithmeticGeometry.FiniteType

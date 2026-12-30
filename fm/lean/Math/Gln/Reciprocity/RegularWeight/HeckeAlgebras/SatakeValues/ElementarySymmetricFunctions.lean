import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
section

namespace Classicality
namespace EsymmOfSumsAndRoots
open Polynomial
theorem esymm_cons {R : Type} [CommRing R] (a : R) (s : Multiset R) (k : ℕ) :
    (a ::ₘ s).esymm (k + 1) = s.esymm (k + 1) + a * s.esymm k := by
  simp [Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_map, Multiset.prod_cons,
    Multiset.sum_map_mul_left]
theorem esymm_zero' {R : Type} [CommRing R] (s : Multiset R) : s.esymm 0 = 1 := by simp [Multiset.esymm]
theorem esymm_big {R : Type} [CommRing R] (s : Multiset R) (k : ℕ) (h : Multiset.card s < k) : s.esymm k = 0 := by
  simp [Multiset.esymm, Multiset.powersetCard_eq_empty _ h]
theorem esymm_nil {R : Type} [CommRing R] (k : ℕ) : (0 : Multiset R).esymm (k + 1) = 0 := esymm_big _ _ (by simp)
theorem esymm_card {R : Type} [CommRing R] (s : Multiset R) : s.esymm (Multiset.card s) = s.prod := by
  simp [Multiset.esymm, Multiset.powersetCard_self]
theorem esymm_add {R : Type} [CommRing R] (s t : Multiset R) (d : ℕ) :
    (s + t).esymm d = ∑ k ∈ Finset.range (d + 1), s.esymm k * t.esymm (d - k) := by
  induction t using Multiset.induction_on generalizing d with
  | empty =>
    rw [add_zero, Finset.sum_range_succ, Finset.sum_eq_zero]
    · simp [esymm_zero']
    intro k hk
    rw [Finset.mem_range] at hk
    obtain ⟨j, hj⟩ : ∃ j, d - k = j + 1 := ⟨d - k - 1, by omega⟩
    rw [hj, esymm_nil, mul_zero]
  | cons a t ih =>
    cases d with
    | zero => simp [esymm_zero']
    | succ d =>
      rw [Multiset.add_cons, esymm_cons, ih, ih]
      rw [Finset.sum_range_succ (fun k => s.esymm k * (a ::ₘ t).esymm (d + 1 - k)),
        Finset.sum_range_succ (fun k => s.esymm k * t.esymm (d + 1 - k))]
      simp only [Nat.sub_self, esymm_zero']
      have e : ∀ k ∈ Finset.range (d + 1), s.esymm k * (a ::ₘ t).esymm (d + 1 - k) =
          s.esymm k * t.esymm (d + 1 - k) + a * (s.esymm k * t.esymm (d - k)) := by
        intro k hk
        rw [Finset.mem_range] at hk
        rw [show d + 1 - k = (d - k) + 1 by omega, esymm_cons]
        ring
      rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.mul_sum]
      ring
theorem exists_roots {K : Type} [Field K] [IsAlgClosed K] (r : ℕ) (c : ℕ → K) :
    ∃ s : Multiset K, Multiset.card s = r ∧ ∀ d, d ≤ r → d ≠ 0 → s.esymm d = c d := by
  set a : ℕ → K := fun k => (-1) ^ (r - k) * c (r - k) with ha
  set p : K[X] := X ^ r + ∑ k : Fin r, C (a k) * X ^ (k : ℕ) with hp
  have hlt : (∑ k : Fin r, C (a k) * X ^ (k : ℕ)).degree < (r : WithBot ℕ) := degree_sum_fin_lt _
  have hm : p.Monic := monic_X_pow_add hlt
  have hdeg : p.natDegree = r := by
    rw [hp, natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]
  have hs : p.Splits := IsAlgClosed.splits p
  refine ⟨p.roots, by rw [(splits_iff_card_roots).1 hs, hdeg], fun d hd h0 => ?_⟩
  have hc := coeff_eq_esymm_roots_of_splits hs (k := r - d) (by omega)
  rw [hm.leadingCoeff, hdeg, show r - (r - d) = d by omega, one_mul] at hc
  have hk : p.coeff (r - d) = a (r - d) := by
    rw [hp, coeff_add, coeff_X_pow, if_neg (by omega), zero_add, finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single ⟨r - d, by omega⟩]
    · simp
    · intro b _ hb; rw [if_neg]; intro e; exact hb (Fin.ext e.symm)
    · simp
  rw [hk, ha] at hc
  simp only [show r - (r - d) = d by omega] at hc
  have hu : ((-1 : K) ^ d) ≠ 0 := pow_ne_zero _ (by norm_num)
  exact (mul_left_cancel₀ hu hc).symm
theorem exists_map {α K : Type} [DecidableEq α] [Zero K] (S : Finset α) (m : Multiset K) (h : S.card = Multiset.card m) :
    ∃ f : α → K, S.val.map f = m := by
  classical
  induction S using Finset.induction_on generalizing m with
  | empty => exact ⟨fun _ => 0, by simp_all [eq_comm]⟩
  | insert a S ha ih =>
    obtain ⟨x, hx⟩ : ∃ x, x ∈ m := Multiset.card_pos_iff_exists_mem.1 (by rw [← h, Finset.card_insert_of_notMem ha]; omega)
    obtain ⟨f, hf⟩ := ih (m.erase x) (by rw [Multiset.card_erase_of_mem hx, ← h, Finset.card_insert_of_notMem ha]; simp)
    refine ⟨Function.update f a x, ?_⟩
    have hS : S.val.map (Function.update f a x) = S.val.map f :=
      Multiset.map_congr rfl (fun y hy => Function.update_of_ne (fun e => ha (by rw [← e]; exact hy)) _ _)
    rw [Finset.insert_val_of_notMem ha, Multiset.map_cons, Function.update_self, hS, hf, Multiset.cons_erase hx]
theorem eq_of_esymm {K : Type} [Field K] (s t : Multiset K) (h : Multiset.card s = Multiset.card t)
    (he : ∀ d, d ≤ Multiset.card s → d ≠ 0 → s.esymm d = t.esymm d) : s = t := by
  have hp : (s.map fun a => X - C a).prod = (t.map fun a => X - C a).prod := by
    ext k
    by_cases hk : k ≤ Multiset.card s
    · rw [Multiset.prod_X_sub_C_coeff s hk, Multiset.prod_X_sub_C_coeff t (h ▸ hk), ← h]
      by_cases h0 : Multiset.card s - k = 0
      · rw [h0, esymm_zero', esymm_zero']
      · rw [he _ (by omega) h0]
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [natDegree_multiset_prod_X_sub_C_eq_card]; omega),
        coeff_eq_zero_of_natDegree_lt (by rw [natDegree_multiset_prod_X_sub_C_eq_card]; omega)]
  rw [← roots_multiset_prod_X_sub_C s, hp, roots_multiset_prod_X_sub_C]
end EsymmOfSumsAndRoots
end Classicality
end
section

open MvPolynomial

noncomputable section
namespace AutomorphicCohomology
namespace BlockVariableSplitting

def blockwisePermPosition {q m : ℕ} (σ : Fin q → Equiv.Perm (Fin m)) (z : Fin q × Fin m) : Fin q × Fin m := (z.1, σ z.1 z.2)

def blockwiseEsymm (R : Type) [CommRing R] {q : ℕ} (m : ℕ) (i : Fin q) (k : ℕ) : MvPolynomial (Fin q × Fin m) R :=
  rename (fun a : Fin m => (i, a)) (esymm (Fin m) R k)

def gens (R : Type) [CommRing R] (q m : ℕ) : Set (MvPolynomial (Fin q × Fin m) R) :=
  Set.range fun x : Fin q × Fin m => blockwiseEsymm R m x.1 (x.2.val + 1)

def BlkSym (q m : ℕ) : Prop := ∀ (R : Type) [CommRing R] (p : MvPolynomial (Fin q × Fin m) R),
  (∀ σ : Fin q → Equiv.Perm (Fin m), rename (blockwisePermPosition σ) p = p) → p ∈ Algebra.adjoin R (gens R q m)

theorem blk_zero (m : ℕ) : BlkSym 0 m := by
  intro R _ p hp
  clear hp
  induction p using MvPolynomial.induction_on with
  | C c => exact Subalgebra.algebraMap_mem _ c
  | add a b ha hb => exact Subalgebra.add_mem _ ha hb
  | mul_X a z _ => exact z.1.elim0

section step
variable (R : Type) [CommRing R] (q m : ℕ)

abbrev RqC : Type := MvPolynomial (Fin q × Fin m) R

def splitOffFirstBlock : MvPolynomial (Fin (q + 1) × Fin m) R →ₐ[R] MvPolynomial (Fin m) (RqC R q m) :=
  aeval fun z => if h : z.1 = 0 then X z.2 else C (X (z.1.pred h, z.2))

def glue : MvPolynomial (Fin m) (RqC R q m) →+* MvPolynomial (Fin (q + 1) × Fin m) R :=
  eval₂Hom (rename fun y : Fin q × Fin m => (y.1.succ, y.2)).toRingHom fun a => X (0, a)

theorem glue_split_eq_self (p : MvPolynomial (Fin (q + 1) × Fin m) R) : glue R q m (splitOffFirstBlock R q m p) = p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [splitOffFirstBlock, glue]
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | mul_X a z ha =>
    rw [map_mul, map_mul, ha]; congr 1
    rcases z with ⟨i, a'⟩
    by_cases h : i = 0
    · subst h; simp [splitOffFirstBlock, glue]
    · simp [splitOffFirstBlock, glue, h]

def sZero (π : Equiv.Perm (Fin m)) : Fin (q + 1) → Equiv.Perm (Fin m) := fun i => if i = 0 then π else 1

theorem rename_split_eq_split_rename (π : Equiv.Perm (Fin m)) (p : MvPolynomial (Fin (q + 1) × Fin m) R) :
    rename ⇑π (splitOffFirstBlock R q m p) = splitOffFirstBlock R q m (rename (blockwisePermPosition (sZero q m π)) p) := by
  have : (rename ⇑π).toRingHom.comp (splitOffFirstBlock R q m).toRingHom =
      (splitOffFirstBlock R q m).toRingHom.comp (rename (blockwisePermPosition (sZero q m π))).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [splitOffFirstBlock]
    intro z; rcases z with ⟨i, a⟩
    by_cases h : i = 0
    · subst h; simp [splitOffFirstBlock, blockwisePermPosition, sZero]
    · simp [splitOffFirstBlock, blockwisePermPosition, sZero, h]
  exact DFunLike.congr_fun this p

def tSucc (τ : Fin q → Equiv.Perm (Fin m)) : Fin (q + 1) → Equiv.Perm (Fin m) :=
  fun i => if h : i = 0 then 1 else τ (i.pred h)

theorem map_rename_split_eq_split_rename (τ : Fin q → Equiv.Perm (Fin m)) (p : MvPolynomial (Fin (q + 1) × Fin m) R) :
    map (rename (blockwisePermPosition τ)).toRingHom (splitOffFirstBlock R q m p) = splitOffFirstBlock R q m (rename (blockwisePermPosition (tSucc q m τ)) p) := by
  have : (map (rename (blockwisePermPosition τ)).toRingHom).comp (splitOffFirstBlock R q m).toRingHom =
      (splitOffFirstBlock R q m).toRingHom.comp (rename (blockwisePermPosition (tSucc q m τ))).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [splitOffFirstBlock]
    · intro z; rcases z with ⟨i, a⟩
      by_cases h : i = 0
      · subst h; simp [splitOffFirstBlock, blockwisePermPosition, tSucc]
      · simp [splitOffFirstBlock, blockwisePermPosition, tSucc, h]
  exact DFunLike.congr_fun this p

end step
end BlockVariableSplitting
end AutomorphicCohomology
end
end
section

open MvPolynomial AutomorphicCohomology.BlockVariableSplitting

noncomputable section
namespace AutomorphicCohomology
namespace BlockSymmetricPolynomials

theorem map_aeval_esymm {S : Type} [CommRing S] {m : ℕ} (f : S →+* S) (Q : MvPolynomial (Fin m) S) :
    map f (aeval (fun i : Fin m => esymm (Fin m) S (i + 1)) Q) = aeval (fun i : Fin m => esymm (Fin m) S (i + 1)) (map f Q) := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp [algebraMap_eq]
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul_X a i ha => simp only [map_mul, ha, aeval_X, map_X, map_esymm]

section
variable (R : Type) [CommRing R] (q m : ℕ)

theorem rename_succ_mem (c : RqC R q m) (hc : c ∈ Algebra.adjoin R (gens R q m)) :
    rename (fun y : Fin q × Fin m => (y.1.succ, y.2)) c ∈ Algebra.adjoin R (gens R (q + 1) m) := by
  have : Algebra.adjoin R (gens R q m) ≤
      (Algebra.adjoin R (gens R (q + 1) m)).comap (rename fun y : Fin q × Fin m => (y.1.succ, y.2)) := by
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨⟨i, k⟩, rfl⟩
    refine Algebra.subset_adjoin ⟨(i.succ, k), ?_⟩
    simp only [blockwiseEsymm]
    exact (rename_rename (R := R) (fun a : Fin m => (i, a)) (fun y : Fin q × Fin m => (y.1.succ, y.2)) _).symm
  exact this hc

theorem glue_esymm (k : ℕ) : glue R q m (esymm (Fin m) (RqC R q m) k) = blockwiseEsymm R m (0 : Fin (q + 1)) k := by
  simp [esymm, blockwiseEsymm, glue, map_sum, map_prod]

theorem glue_mem (Q : MvPolynomial (Fin m) (RqC R q m))
    (hQ : ∀ d, Q.coeff d ∈ Algebra.adjoin R (gens R q m)) :
    glue R q m (aeval (fun i : Fin m => esymm (Fin m) (RqC R q m) (i + 1)) Q) ∈ Algebra.adjoin R (gens R (q + 1) m) := by
  rw [Q.as_sum, map_sum, map_sum]
  refine Subalgebra.sum_mem _ fun d _ => ?_
  rw [aeval_monomial, map_mul]
  refine Subalgebra.mul_mem _ ?_ ?_
  · rw [algebraMap_eq]
    simp only [glue, eval₂Hom_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact rename_succ_mem R q m _ (hQ d)
  · rw [Finsupp.prod, map_prod]
    refine Subalgebra.prod_mem _ fun i _ => ?_
    rw [map_pow]
    refine Subalgebra.pow_mem _ ?_ _
    rw [glue_esymm]
    exact Algebra.subset_adjoin ⟨(0, i), rfl⟩

end

theorem blk_succ (q m : ℕ) (ih : BlkSym q m) : BlkSym (q + 1) m := by
  intro R _ p hp
  have hs : splitOffFirstBlock R q m p ∈ symmetricSubalgebra (Fin m) (RqC R q m) :=
    (mem_symmetricSubalgebra _).2 fun π => by rw [rename_split_eq_split_rename, hp]
  obtain ⟨Q, hQ⟩ := esymmAlgHom_surjective (RqC R q m) (σ := Fin m) (n := m) (by simp) ⟨_, hs⟩
  have hQ' : aeval (fun i : Fin m => esymm (Fin m) (RqC R q m) (i + 1)) Q = splitOffFirstBlock R q m p := by
    rw [← esymmAlgHom_apply, hQ]
  have hc : ∀ d, Q.coeff d ∈ Algebra.adjoin R (gens R q m) := by
    intro d
    refine ih R _ fun τ => ?_
    have hinj := esymmAlgHom_injective (RqC R q m) (σ := Fin m) (n := m) (by simp)
    have hm : map (rename (blockwisePermPosition τ)).toRingHom Q = Q := by
      apply hinj; apply Subtype.ext
      rw [esymmAlgHom_apply, esymmAlgHom_apply, ← map_aeval_esymm, hQ', map_rename_split_eq_split_rename, hp]
    have := congrArg (fun P => AddMonoidAlgebra.coeff P d) hm
    beta_reduce at this
    rwa [MvPolynomial.coeff_map] at this
  rw [← glue_split_eq_self R q m p, ← hQ']
  exact glue_mem R q m Q hc

theorem blk_all (m : ℕ) : ∀ q, BlkSym q m
  | 0 => blk_zero m
  | q + 1 => blk_succ q m (blk_all m q)

end BlockSymmetricPolynomials
end AutomorphicCohomology
end
end

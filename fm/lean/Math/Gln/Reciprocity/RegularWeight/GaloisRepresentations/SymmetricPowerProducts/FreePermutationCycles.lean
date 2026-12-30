import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.FieldTheory.Separable
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RankTwoBlocks.Statements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeilDeligne.SymmetricPowerMatrix
import Gln.Reciprocity.RegularWeight.EllipticCurves.CMBase.PlaneCubicPointCounts
section

set_option linter.unusedSectionVars false

namespace DeRhamReciprocity.F.FreePermutationCycles

variable {I : Type} [Fintype I] [DecidableEq I]

def PowersFixedPointFree (π : Equiv.Perm I) : Prop := ∀ k : ℕ, (∃ i, (π ^ k) i = i) → π ^ k = 1

abbrev Orb (π : Equiv.Perm I) : Type := Quotient (Equiv.Perm.SameCycle.setoid π)

noncomputable def rep (π : Equiv.Perm I) (u : I) : I :=
  (Quotient.mk (Equiv.Perm.SameCycle.setoid π) u).out

theorem rep_same (π : Equiv.Perm I) (u : I) : π.SameCycle (rep π u) u :=
  Quotient.mk_out (s := Equiv.Perm.SameCycle.setoid π) u

theorem ex_pos (π : Equiv.Perm I) (u : I) : ∃ j, j < orderOf π ∧ (π ^ j) (rep π u) = u :=
  (rep_same π u).exists_pow_eq'

open Classical in
noncomputable def pos (π : Equiv.Perm I) (u : I) : ℕ := Nat.find (ex_pos π u)

theorem pos_lt (π : Equiv.Perm I) (u : I) : pos π u < orderOf π := by
  classical
  exact (Nat.find_spec (ex_pos π u)).1

theorem pow_pos_rep (π : Equiv.Perm I) (u : I) : (π ^ pos π u) (rep π u) = u := by
  classical
  exact (Nat.find_spec (ex_pos π u)).2

theorem pos_unique {π : Equiv.Perm I} (h : PowersFixedPointFree π) {r : I} {j j' : ℕ} (hj : j < orderOf π)
    (hj' : j' < orderOf π) (e : (π ^ j) r = (π ^ j') r) : j = j' := by
  wlog hle : j ≤ j' generalizing j j'
  · exact (this hj' hj e.symm (le_of_not_ge hle)).symm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  have h1 : (π ^ k) ((π ^ j) r) = (π ^ j) r := by
    rw [← Equiv.Perm.mul_apply, ← pow_add, add_comm, e]
  have h3 : orderOf π ∣ k := orderOf_dvd_of_pow_eq_one (h k ⟨_, h1⟩)
  have : k = 0 := Nat.eq_zero_of_dvd_of_lt h3 (by omega)
  omega

theorem rep_eq_of {π : Equiv.Perm I} {u v : I} (h : π.SameCycle u v) : rep π u = rep π v := by
  unfold rep
  rw [Quotient.sound (s := Equiv.Perm.SameCycle.setoid π) h]

theorem rep_pow (π : Equiv.Perm I) (j : ℕ) (u : I) : rep π ((π ^ j) u) = rep π u :=
  (rep_eq_of (Equiv.Perm.sameCycle_pow_right.2 (Equiv.Perm.SameCycle.refl π u))).symm

theorem rep_apply (π : Equiv.Perm I) (u : I) : rep π (π u) = rep π u := by
  simpa using rep_pow π 1 u

theorem rep_rep (π : Equiv.Perm I) (u : I) : rep π (rep π u) = rep π u :=
  rep_eq_of (rep_same π u)

theorem pos_eq {π : Equiv.Perm I} (h : PowersFixedPointFree π) {u : I} {j : ℕ} (hj : j < orderOf π)
    (e : (π ^ j) (rep π u) = u) : pos π u = j :=
  pos_unique h (pos_lt π u) hj ((pow_pos_rep π u).trans e.symm)

theorem ord_pos (π : Equiv.Perm I) : 0 < orderOf π := _root_.orderOf_pos π

theorem pos_apply {π : Equiv.Perm I} (h : PowersFixedPointFree π) (u : I) :
    pos π (π u) = if pos π u + 1 < orderOf π then pos π u + 1 else 0 := by
  have e1 : (π ^ (pos π u + 1)) (rep π (π u)) = π u := by
    rw [rep_apply, pow_succ', Equiv.Perm.mul_apply, pow_pos_rep]
  split_ifs with hc
  · exact pos_eq h hc e1
  · have hc' : pos π u + 1 = orderOf π := by have := pos_lt π u; omega
    refine pos_eq h (ord_pos π) ?_
    conv_rhs => rw [← e1]
    rw [hc', pow_orderOf_eq_one, pow_zero]

end DeRhamReciprocity.F.FreePermutationCycles
end
section

set_option linter.unusedSectionVars false

namespace DeRhamReciprocity.F.BlockMonomialMatrix
open DeRhamReciprocity.F.FreePermutationCycles Matrix Polynomial

variable {F : Type} [Field F] {I : Type} [Fintype I] [DecidableEq I] {d : ℕ}

def bm (π : Equiv.Perm I) (A : I → Matrix (Fin d) (Fin d) F) : Matrix (I × Fin d) (I × Fin d) F :=
  fun u v => if π u.1 = v.1 then A u.1 u.2 v.2 else 0

theorem blockPermMatrix_mulVec_apply (π : Equiv.Perm I) (A : I → Matrix (Fin d) (Fin d) F) (v : I × Fin d → F)
    (u : I × Fin d) : (bm π A *ᵥ v) u = (A u.1 *ᵥ fun b => v (π u.1, b)) u.2 := by
  simp only [mulVec, dotProduct, bm, Fintype.sum_prod_type, ite_mul, zero_mul]
  rw [Finset.sum_eq_single (π u.1)]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

noncomputable def pf (π : Equiv.Perm I) (A : I → Matrix (Fin d) (Fin d) F) (r : I) (j : ℕ) : Matrix (Fin d) (Fin d) F :=
  ((List.range (orderOf π - j)).map fun i => A ((π ^ (j + i)) r)).prod

theorem cycleProd_succ (π : Equiv.Perm I) (A : I → Matrix (Fin d) (Fin d) F) (r : I) {j : ℕ}
    (hj : j < orderOf π) : pf π A r j = A ((π ^ j) r) * pf π A r (j + 1) := by
  obtain ⟨n, hn⟩ : ∃ n, orderOf π - j = n + 1 := ⟨orderOf π - (j + 1), by omega⟩
  have hn' : orderOf π - (j + 1) = n := by omega
  unfold pf
  rw [hn, hn', List.range_succ_eq_map]
  simp only [List.map_cons, List.map_map, List.prod_cons, add_zero]
  congr 2
  congr 1
  funext i
  simp only [Function.comp_apply]
  rw [show j + (i + 1) = j + 1 + i by omega]

theorem cycleProduct_orderOf (π : Equiv.Perm I) (A : I → Matrix (Fin d) (Fin d) F) (r : I) :
    pf π A r (orderOf π) = 1 := by
  simp [pf]

end DeRhamReciprocity.F.BlockMonomialMatrix
end
section

set_option linter.unusedSectionVars false

namespace DeRhamReciprocity.F.BlockMonomialEigenvectors
open DeRhamReciprocity.F.FreePermutationCycles DeRhamReciprocity.F.BlockMonomialMatrix Matrix Polynomial

variable {F : Type} [Field F] {I : Type} [Fintype I] [DecidableEq I] {d : ℕ}

noncomputable def ev (π : Equiv.Perm I) (A : I → Matrix (Fin d) (Fin d) F) (r : I) (l : F)
    (w : Fin d → F) (u : I) : Fin d → F :=
  if rep π u = r then (l⁻¹) ^ (orderOf π - pos π u) • (pf π A r (pos π u) *ᵥ w) else 0

theorem ev_eq {π : Equiv.Perm I} (h : PowersFixedPointFree π) {A : I → Matrix (Fin d) (Fin d) F} {r : I} {l : F}
    {w : Fin d → F} (hl : l ≠ 0) (hw : pf π A r 0 *ᵥ w = (l ^ orderOf π) • w) (u : I) :
    A u *ᵥ ev π A r l w (π u) = l • ev π A r l w u := by
  unfold ev
  rw [rep_apply]
  split_ifs with hu
  · have hj := pos_lt π u
    have hpu : (π ^ pos π u) r = u := by rw [← hu]; exact pow_pos_rep π u
    rw [pos_apply h u]
    split_ifs with hc
    · rw [cycleProd_succ π A r hj, hpu]
      have e : orderOf π - pos π u = (orderOf π - (pos π u + 1)) + 1 := by omega
      rw [e, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec, smul_smul, pow_succ]
      congr 1
      field_simp
    · have hc' : pos π u + 1 = orderOf π := by omega
      rw [Nat.sub_zero, hw, smul_smul, ← mul_pow, inv_mul_cancel₀ hl, one_pow, one_smul]
      rw [cycleProd_succ π A r hj, hc', cycleProduct_orderOf, Matrix.mul_one, hpu,
        show orderOf π - pos π u = 1 by omega, pow_one, smul_smul, mul_inv_cancel₀ hl, one_smul]
  · simp

theorem isRoot {π : Equiv.Perm I} (h : PowersFixedPointFree π) {A : I → Matrix (Fin d) (Fin d) F} {r : I} {l : F}
    {w : Fin d → F} (hr : rep π r = r) (hl : l ≠ 0) (hw0 : w ≠ 0)
    (hw : pf π A r 0 *ᵥ w = (l ^ orderOf π) • w) : (bm π A).charpoly.IsRoot l := by
  set v : I × Fin d → F := fun u => ev π A r l w u.1 u.2 with hvdef
  have hv : bm π A *ᵥ v = l • v := by
    funext u
    rw [blockPermMatrix_mulVec_apply]
    exact congrFun (ev_eq h hl hw u.1) u.2
  have hv0 : v ≠ 0 := by
    intro h0
    apply hw0
    have hp : pos π r = 0 := pos_eq h (ord_pos π) (by rw [hr, pow_zero, Equiv.Perm.one_apply])
    funext a
    have := congrFun h0 (r, a)
    simp only [hvdef, ev, hr, if_true, hp, Nat.sub_zero, hw, smul_smul, ← mul_pow,
      inv_mul_cancel₀ hl, one_pow, one_smul] at this
    exact this
  rw [IsRoot, eval_charpoly, ← exists_mulVec_eq_zero_iff]
  refine ⟨v, hv0, ?_⟩
  rw [sub_mulVec, hv]
  funext u
  simp [Matrix.scalar_apply, mulVec_diagonal]

end DeRhamReciprocity.F.BlockMonomialEigenvectors
end
section

set_option linter.unusedSectionVars false

namespace DeRhamReciprocity.F.BlockMonomialRoots
open DeRhamReciprocity.F.FreePermutationCycles DeRhamReciprocity.F.BlockMonomialMatrix DeRhamReciprocity.F.BlockMonomialEigenvectors Matrix Polynomial

variable {F : Type} [Field F] {I : Type} [Fintype I] [DecidableEq I] {d : ℕ}

theorem card_I {π : Equiv.Perm I} (h : PowersFixedPointFree π) [Fintype (Orb π)] :
    Fintype.card I = Fintype.card (Orb π) * orderOf π := by
  rw [← Fintype.card_fin (orderOf π), ← Fintype.card_prod]
  symm
  apply Fintype.card_of_bijective (f := fun p : Orb π × Fin (orderOf π) => (π ^ (p.2 : ℕ)) p.1.out)
  constructor
  · rintro ⟨ω, j⟩ ⟨ω', j'⟩ e
    simp only at e
    have s1 : π.SameCycle ω.out ((π ^ (j : ℕ)) ω.out) :=
      Equiv.Perm.sameCycle_pow_right.2 (Equiv.Perm.SameCycle.refl _ _)
    have s2 : π.SameCycle ω'.out ((π ^ (j' : ℕ)) ω'.out) :=
      Equiv.Perm.sameCycle_pow_right.2 (Equiv.Perm.SameCycle.refl _ _)
    have hs : π.SameCycle ω.out ω'.out := s1.trans (e ▸ s2.symm)
    have hω : ω = ω' := by
      rw [← Quotient.out_eq ω, ← Quotient.out_eq ω']
      exact Quotient.sound hs
    subst hω
    exact Prod.ext rfl (Fin.ext (pos_unique h j.2 j'.2 e))
  · intro u
    exact ⟨(Quotient.mk _ u, ⟨pos π u, pos_lt π u⟩), pow_pos_rep π u⟩

theorem card_roots_toFinset_of_separable [DecidableEq F] [IsAlgClosed F] {p : F[X]} (hp : p.Separable) : p.roots.toFinset.card = p.natDegree := by
  rw [Multiset.toFinset_card_of_nodup (nodup_roots hp), splits_iff_card_roots.1 (IsAlgClosed.splits p)]

theorem ex_ev {P : Matrix (Fin d) (Fin d) F} {μ : F} (hμ : P.charpoly.IsRoot μ) :
    ∃ w ≠ 0, P *ᵥ w = μ • w := by
  rw [IsRoot, eval_charpoly, ← exists_mulVec_eq_zero_iff] at hμ
  obtain ⟨w, hw0, hw⟩ := hμ
  refine ⟨w, hw0, ?_⟩
  rw [sub_mulVec, sub_eq_zero] at hw
  rw [← hw]
  funext a
  simp [Matrix.scalar_apply]

theorem mem_roots_X_pow_sub_C [DecidableEq F] [CharZero F] {c : ℕ} (hc : 0 < c) (μ l : F) :
    l ∈ (X ^ c - C μ).roots.toFinset ↔ l ^ c = μ := by
  rw [Multiset.mem_toFinset, mem_roots (X_pow_sub_C_ne_zero hc μ), IsRoot, eval_sub, eval_pow, eval_X,
    eval_C, sub_eq_zero]

end DeRhamReciprocity.F.BlockMonomialRoots
end
section

set_option linter.unusedSectionVars false

namespace DeRhamReciprocity.F.BlockMonomialSeparable
open DeRhamReciprocity.F.FreePermutationCycles DeRhamReciprocity.F.BlockMonomialMatrix DeRhamReciprocity.F.BlockMonomialEigenvectors DeRhamReciprocity.F.BlockMonomialRoots Matrix Polynomial

variable {F : Type} [Field F] {I : Type} [Fintype I] [DecidableEq I] {d : ℕ}

theorem separable_charpoly_bm [CharZero F] [IsAlgClosed F] {π : Equiv.Perm I} (h : PowersFixedPointFree π)
    (A : I → Matrix (Fin d) (Fin d) F)
    (hP : ∀ ω : Orb π, (pf π A ω.out 0).charpoly.Separable ∧ ¬ (pf π A ω.out 0).charpoly.IsRoot 0)
    (hD : ∀ ω ω' : Orb π, ω ≠ ω' → ∀ z, (pf π A ω.out 0).charpoly.IsRoot z →
      ¬ (pf π A ω'.out 0).charpoly.IsRoot z) :
    (bm π A).charpoly.Separable := by
  classical
  letI : Fintype (Orb π) := Fintype.ofFinite _
  have hc : 0 < orderOf π := ord_pos π
  have hc0 : ((orderOf π : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.2 hc.ne'
  have f0 : ∀ ω : Orb π, (pf π A ω.out 0).charpoly ≠ 0 := fun ω => (hP ω).1.ne_zero
  set L : Finset F := Finset.univ.biUnion (fun ω : Orb π => (pf π A ω.out 0).charpoly.roots.toFinset.biUnion
    (fun μ => (X ^ orderOf π - C μ).roots.toFinset)) with hL
  have hroot : ∀ l ∈ L, (bm π A).charpoly.IsRoot l := by
    intro l hl
    simp only [hL, Finset.mem_biUnion, Finset.mem_univ, true_and, Multiset.mem_toFinset] at hl
    obtain ⟨ω, μ, hμ, hlμ⟩ := hl
    rw [mem_roots (f0 ω)] at hμ
    rw [← Multiset.mem_toFinset, mem_roots_X_pow_sub_C hc] at hlμ
    have hμ0 : μ ≠ 0 := fun e => (hP ω).2 (e ▸ hμ)
    have hl0 : l ≠ 0 := by
      rintro rfl
      exact hμ0 (by rw [← hlμ, zero_pow hc.ne'])
    obtain ⟨w, hw0, hw⟩ := ex_ev hμ
    refine isRoot h (r := ω.out) ?_ hl0 hw0 (by rw [hw, hlμ])
    show (Quotient.mk _ ω.out).out = ω.out
    rw [Quotient.out_eq]
  have inner : ∀ ω : Orb π, ((pf π A ω.out 0).charpoly.roots.toFinset.biUnion
      (fun μ => (X ^ orderOf π - C μ).roots.toFinset)).card = d * orderOf π := by
    intro ω
    rw [Finset.card_biUnion]
    · have key : ∀ μ ∈ (pf π A ω.out 0).charpoly.roots.toFinset,
          ((X ^ orderOf π - C μ).roots.toFinset).card = orderOf π := by
        intro μ hμ
        rw [Multiset.mem_toFinset, mem_roots (f0 ω)] at hμ
        have hμ0 : μ ≠ 0 := fun e => (hP ω).2 (e ▸ hμ)
        rw [card_roots_toFinset_of_separable (separable_X_pow_sub_C μ hc0 hμ0), natDegree_X_pow_sub_C]
      rw [Finset.sum_const_nat key, card_roots_toFinset_of_separable (hP ω).1, charpoly_natDegree_eq_dim, Fintype.card_fin]
    · intro μ _ μ' _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro l h1 h2
      rw [mem_roots_X_pow_sub_C hc] at h1 h2
      exact hne (h1.symm.trans h2)
  have hcardL : L.card = Fintype.card (I × Fin d) := by
    rw [hL, Finset.card_biUnion]
    · rw [Finset.sum_const_nat (fun ω _ => inner ω), Finset.card_univ, Fintype.card_prod, card_I h,
        Fintype.card_fin]
      ring
    · intro ω _ ω' _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro l h1 h2
      simp only [Finset.mem_biUnion, Multiset.mem_toFinset] at h1 h2
      obtain ⟨μ, hμ, hl1⟩ := h1
      obtain ⟨μ', hμ', hl2⟩ := h2
      rw [← Multiset.mem_toFinset, mem_roots_X_pow_sub_C hc] at hl1 hl2
      rw [mem_roots (f0 _)] at hμ hμ'
      exact hD ω ω' hne μ hμ (hl1.symm.trans hl2 ▸ hμ')
  have hne : (bm π A).charpoly ≠ 0 := (charpoly_monic _).ne_zero
  have hle : L.val ≤ (bm π A).charpoly.roots :=
    (Multiset.le_iff_subset L.nodup).2 (fun l hl => (mem_roots hne).2 (hroot l hl))
  have heq : L.val = (bm π A).charpoly.roots := Multiset.eq_of_le_of_card_le hle (by
    rw [Finset.card_val, hcardL]
    exact (card_roots' _).trans (charpoly_natDegree_eq_dim _).le)
  rw [← nodup_roots_iff_of_splits hne (IsAlgClosed.splits _), ← heq]
  exact L.nodup

end DeRhamReciprocity.F.BlockMonomialSeparable
end
section

set_option linter.unusedSectionVars false

namespace DeRhamReciprocity.F.CycleScalarChoice
open DeRhamReciprocity.F.FreePermutationCycles DeRhamReciprocity.F.BlockMonomialMatrix Matrix Polynomial

theorem choose_t {Ω α F : Type} [Fintype Ω] [Field F] (S : Set α) (f : Ω → α → F[X])
    (hyp : ∀ ω (T : Finset F), ∃ m ∈ S, (f ω m).Separable ∧ ∀ t ∈ T, ¬ (f ω m).IsRoot t) :
    ∃ g : Ω → α, (∀ ω, g ω ∈ S) ∧ (∀ ω, (f ω (g ω)).Separable ∧ ¬ (f ω (g ω)).IsRoot 0) ∧
      ∀ ω ω', ω ≠ ω' → ∀ z, (f ω (g ω)).IsRoot z → ¬ (f ω' (g ω')).IsRoot z := by
  classical
  have key : ∀ U : Finset Ω, ∃ g : Ω → α, (∀ ω, g ω ∈ S) ∧
      (∀ ω ∈ U, (f ω (g ω)).Separable ∧ ¬ (f ω (g ω)).IsRoot 0) ∧
      ∀ ω ∈ U, ∀ ω' ∈ U, ω ≠ ω' → ∀ z, (f ω (g ω)).IsRoot z → ¬ (f ω' (g ω')).IsRoot z := by
    intro U
    induction U using Finset.induction_on with
    | empty =>
      choose g hg _ using fun ω => hyp ω ∅
      exact ⟨g, hg, by simp, by simp⟩
    | insert a U ha ih =>
      obtain ⟨g, hgS, hg1, hg2⟩ := ih
      obtain ⟨m, hmS, hm1, hm2⟩ :=
        hyp a (insert 0 (U.biUnion fun ω => (f ω (g ω)).roots.toFinset))
      have e1 : ∀ ω ∈ U, Function.update g a m ω = g ω := fun ω hω =>
        Function.update_of_ne (fun h : ω = a => ha (by rw [← h]; exact hω)) _ _
      have ea : Function.update g a m a = m := Function.update_self _ _ _
      have avoid : ∀ ω ∈ U, ∀ z, (f ω (g ω)).IsRoot z → ¬ (f a m).IsRoot z := by
        intro ω hω z hz
        refine hm2 z (Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨ω, hω, ?_⟩))
        rw [Multiset.mem_toFinset, mem_roots (hg1 ω hω).1.ne_zero]
        exact hz
      refine ⟨Function.update g a m, fun ω => ?_, fun ω hω => ?_, fun ω hω ω' hω' hne z hz => ?_⟩
      · by_cases h : ω = a
        · rw [h, ea]; exact hmS
        · rw [Function.update_of_ne h]; exact hgS ω
      · rcases Finset.mem_insert.1 hω with rfl | hω
        · rw [ea]; exact ⟨hm1, hm2 0 (Finset.mem_insert_self _ _)⟩
        · rw [e1 ω hω]; exact hg1 ω hω
      · rcases Finset.mem_insert.1 hω with h1 | h1 <;> rcases Finset.mem_insert.1 hω' with h2 | h2
        · exact absurd (h1.trans h2.symm) hne
        · subst h1; rw [ea] at hz; rw [e1 ω' h2]
          exact fun h3 => avoid ω' h2 z h3 hz
        · subst h2; rw [e1 ω h1] at hz; rw [ea]
          exact avoid ω h1 z hz
        · rw [e1 ω h1] at hz; rw [e1 ω' h2]
          exact hg2 ω h1 ω' h2 hne z hz
  obtain ⟨g, h1, h2, h3⟩ := key Finset.univ
  exact ⟨g, h1, fun ω => h2 ω (Finset.mem_univ _),
    fun ω ω' hne => h3 ω (Finset.mem_univ _) ω' (Finset.mem_univ _) hne⟩

theorem prod_mem {α : Type} [Monoid α] (G : Set α) (hG : ∀ y z, y ∈ G → z ∈ G → y * z ∈ G) :
    ∀ L : List α, (∀ a ∈ L, a ∈ G) → ∀ z ∈ G, L.prod * z ∈ G := by
  intro L
  induction L with
  | nil => intro _ z hz; simpa using hz
  | cons a L ih =>
    intro hL z hz
    rw [List.prod_cons, mul_assoc]
    exact hG _ _ (hL a (List.mem_cons_self ..)) (ih (fun b hb => hL b (List.mem_cons_of_mem _ hb)) z hz)

end DeRhamReciprocity.F.CycleScalarChoice
end
section

set_option linter.unusedSectionVars false

namespace DeRhamReciprocity.F.CycleProductChoice
open DeRhamReciprocity.F.FreePermutationCycles DeRhamReciprocity.F.BlockMonomialMatrix Matrix

theorem cycleProd_choice {F : Type} [Field F] {I : Type} [Fintype I] [DecidableEq I] {d : ℕ}
    {π : Equiv.Perm I} (h : PowersFixedPointFree π) (x s0 : I → Matrix (Fin d) (Fin d) F)
    (g : Orb π → Matrix (Fin d) (Fin d) F) (ω : Orb π) :
    pf π (fun u => x u * (if pos π u + 1 = orderOf π then g (Quotient.mk _ u) else s0 u)) ω.out 0 =
      (((List.range (orderOf π - 1)).map fun i => x ((π ^ i) ω.out) * s0 ((π ^ i) ω.out)).prod *
        x ((π ^ (orderOf π - 1)) ω.out)) * g ω := by
  have hc := ord_pos π
  have hr : rep π ω.out = ω.out := by
    show (Quotient.mk _ ω.out).out = ω.out
    rw [Quotient.out_eq]
  have hpos : ∀ i, i < orderOf π → pos π ((π ^ i) ω.out) = i := fun i hi =>
    pos_eq h hi (by rw [rep_pow, hr])
  have hq : ∀ i, Quotient.mk (Equiv.Perm.SameCycle.setoid π) ((π ^ i) ω.out) = ω := fun i =>
    (Quotient.sound (s := Equiv.Perm.SameCycle.setoid π)
      (Equiv.Perm.sameCycle_pow_left.2 (Equiv.Perm.SameCycle.refl π ω.out))).trans (Quotient.out_eq ω)
  obtain ⟨n, hn⟩ : ∃ n, orderOf π = n + 1 := ⟨orderOf π - 1, by omega⟩
  have e1 : orderOf π - 0 = n + 1 := by omega
  have e2 : orderOf π - 1 = n := by omega
  unfold pf
  rw [e1, e2, List.range_succ, List.map_append, List.prod_append, List.map_singleton,
    List.prod_singleton]
  rw [List.map_congr_left (l := List.range n)
    (g := fun i => x ((π ^ i) ω.out) * s0 ((π ^ i) ω.out)) ?_]
  · simp only [zero_add]
    rw [hpos n (by omega), if_pos (by omega), hq n, mul_assoc]
  · intro i hi
    rw [List.mem_range] at hi
    simp only [zero_add]
    rw [hpos i (by omega), if_neg (by omega)]

end DeRhamReciprocity.F.CycleProductChoice
end
section

namespace DeRhamReciprocity.F
open DeRhamReciprocity.F.FreePermutationCycles DeRhamReciprocity.F.BlockMonomialMatrix DeRhamReciprocity.F.BlockMonomialSeparable DeRhamReciprocity.F.CycleScalarChoice DeRhamReciprocity.F.CycleProductChoice Matrix Polynomial

theorem regM_holds : BlockMonomialRegularity := by
  intro F _ _ _ I _ _ d N e π x Gh Gs hπ hx hGh hGs hsel
  choose s0 hs0 _ using fun u => hsel (x u) (hx u) ∅
  let y : Orb π → Matrix (Fin d) (Fin d) F := fun ω =>
    ((List.range (orderOf π - 1)).map fun i => x ((π ^ i) ω.out) * s0 ((π ^ i) ω.out)).prod *
      x ((π ^ (orderOf π - 1)) ω.out)
  have hy : ∀ ω, y ω ∈ Gh := fun ω => prod_mem Gh hGh _ (by
      intro a ha
      obtain ⟨i, _, rfl⟩ := List.mem_map.1 ha
      exact hGs _ _ (hx _) (hs0 _)) _ (hx _)
  letI : Fintype (Orb π) := Fintype.ofFinite _
  obtain ⟨g, hgS, hg1, hg2⟩ :=
    choose_t Gs (fun ω m => (y ω * m).charpoly) (fun ω T => hsel (y ω) (hy ω) T)
  refine ⟨fun u => if pos π u + 1 = orderOf π then g (Quotient.mk _ u) else s0 u, fun u => ?_, ?_⟩
  · dsimp only
    split_ifs
    exacts [hgS _, hs0 u]
  · have key := separable_charpoly_bm (F := F) hπ
      (fun u => x u * (if pos π u + 1 = orderOf π then g (Quotient.mk _ u) else s0 u))
      (fun ω => by rw [cycleProd_choice hπ]; exact hg1 ω)
      (fun ω ω' hne z => by rw [cycleProd_choice hπ, cycleProd_choice hπ]; exact hg2 ω ω' hne z)
    rw [← Matrix.charpoly_reindex e.symm] at key
    exact key

end DeRhamReciprocity.F

end
section

open scoped Matrix Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
namespace GaloisImageSpans
variable {p n : ℕ} [Fact p.Prime]

theorem eps_mul' (g h : G) : eps p (g * h) = eps p g * eps p h := by
  have : (g * h).toRingEquiv = g.toRingEquiv * h.toRingEquiv := rfl
  simp only [AutomorphyLiftingStatement.eps, this, map_mul, Units.val_mul, PadicInt.coe_mul]

theorem gal_anti {K N : Fld} (h : K ≤ N) : Gal N ≤ Gal K := fun g hg => by
  unfold CharactersWithLocalConditions.Gal at hg ⊢
  rw [IntermediateField.mem_fixingSubgroup_iff] at hg ⊢
  exact fun x hx => hg x (h hx)

theorem lin_eq (f : Module.Dual (Ql p) (Matrix (Fin n) (Fin n) (Ql p))) (X : Matrix (Fin n) (Fin n) (Ql p)) :
    f X = ∑ i, ∑ j, X i j * f (Matrix.single i j 1) := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single X]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← smul_eq_mul, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]

theorem lin_cont (f : Module.Dual (Ql p) (Matrix (Fin n) (Fin n) (Ql p))) : Continuous fun X => f X := by
  rw [show (fun X => f X) = fun X => ∑ i, ∑ j, X i j * f (Matrix.single i j 1) from funext (lin_eq f)]
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (continuous_id.matrix_elem i j).mul continuous_const

theorem spans_of (K : Fld) (ρ B : Rep n (Ol p)) (hρ : IsRep (Gal K) ρ) (hR : RegularElementsDense K B) (hI : IsIrreducibleOnCyclotomicTower K ρ) :
    Spans (RegularElements K B) (gen ρ) := by
  set W := Submodule.span (Ql p) ((fun g => (gen ρ g).val) '' RegularElements K B) with hW
  have hI' : Submodule.span (Ql p) ((fun g => (gen ρ g).val) '' CyclotomicTowerGalois p K) = ⊤ := hI
  show W = ⊤
  rw [eq_top_iff, ← hI', Submodule.span_le]
  rintro _ ⟨g₀, hg₀, rfl⟩
  show (gen ρ g₀).val ∈ (W : Set _)
  rw [SetLike.mem_coe, ← Subspace.dualAnnihilator_dualCoannihilator_eq (W := W), Submodule.mem_dualCoannihilator]
  intro f hf
  rw [Submodule.mem_dualAnnihilator] at hf
  by_contra hne
  have hc : ContinuousWithinAt (fun g => f (gen ρ g).val) (Gal K) g₀ :=
    ((lin_cont f).comp_continuousOn hρ.2) g₀ hg₀.1
  have ht := hc.preimage_mem_nhdsWithin (isOpen_ne.mem_nhds hne)
  obtain ⟨u, hu, hgu, hus⟩ := mem_nhdsWithin.1 ht
  have hV : (fun h => g₀ * h) ⁻¹' u ∈ 𝓝 (1 : G) :=
    (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds (hu.mem_nhds (by simpa using hgu))
  obtain ⟨E, hE, hEs⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb _).1 hV
  obtain ⟨g, hg, hsep⟩ := hR E hE g₀ hg₀
  have hgE : g ∈ Gal E := gal_anti le_sup_right hg.1
  have hgK : g ∈ Gal K := gal_anti le_sup_left hg.1
  have hmK : g₀ * g ∈ Gal K := (Gal K).mul_mem hg₀.1 hgK
  have hmu : g₀ * g ∈ u := hEs hgE
  have hne' := hus ⟨hmu, hmK⟩
  apply hne'
  apply hf
  apply Submodule.subset_span
  refine ⟨g₀ * g, ⟨⟨hmK, ?_⟩, hsep⟩, rfl⟩
  rw [eps_mul', hg₀.2, hg.2, one_mul]

end GaloisImageSpans

theorem spanD_holds : SpanningFromDensity := fun _ _ _ K ρ B _ hρ hB hR hIρ hIB =>
  ⟨GaloisImageSpans.spans_of K ρ B hρ hR hIρ, GaloisImageSpans.spans_of K B B hB hR hIB⟩

end DeRhamReciprocity.F
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
namespace PureMonodromyGeneric
variable {p n : ℕ} [Fact p.Prime]

def grS (ι : Ql p ≃+* ℂ) (q : ℝ) {d : ℕ} (Φ : Matrix (Fin d) (Fin d) (Ql p)) (r : ℝ) :
    Submodule (Ql p) (Fin d → Ql p) :=
  ⨆ (α : Ql p) (_ : ‖ι α‖ ^ 2 = q ^ r), Module.End.maxGenEigenspace (Matrix.toLin' Φ) α

def IsMonodromyPure (ι : Ql p ≃+* ℂ) (q c : ℝ) {d : ℕ} (Φ Nm : Matrix (Fin d) (Fin d) (Ql p)) : Prop :=
  (∀ r, grS ι q Φ r ≠ ⊥ → ∃ j : ℤ, r = c + j) ∧
  ∀ j : ℕ, Set.BijOn (fun v => (Nm ^ j) *ᵥ v) (grS ι q Φ (c - j)) (grS ι q Φ (c + j))

def PureLoweringOperatorVanishes : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (d q : ℕ) (c : ℝ) (Φ Nm T : Matrix (Fin d) (Fin d) (Ql p)),
  1 < q → IsUnit Φ → Φ * Nm = (q : Ql p) • (Nm * Φ) → T * Φ = (q : Ql p) • (Φ * T) → T * Nm = Nm * T →
  IsMonodromyPure ι q c Φ Nm → T = 0

def PreG (ι : Ql p ≃+* ℂ) (K : Fld) (P : Ideal Zb) (r : Rep n (Ol p)) : Prop :=
  ∀ (m : ℕ) (L' : Fld) (A : Rep m (Ol p)), K ≤ L' → FiniteDimensional ℚ L' → IsRep (Gal L') A → IsPotentiallyUnramifiedPure ι L' P A →
    ∀ N : Fld, FiniteDimensional ℚ N → ∃ φ ∈ loc L' P ⊓ Gal N, ∃ τ ∈ loc L' P ⊓ Gal N, eps p τ = 1 ∧
      ∃ q : ℕ, 1 < q ∧ eps p φ = (q : Ql p) ∧ ∃ (c : ℝ) (Nm : Matrix (Fin (n * m)) (Fin (n * m)) (Ql p)),
        (∀ X, X * (gen (tn r A) τ).val = (gen (tn r A) τ).val * X → X * Nm = Nm * X) ∧
        (gen (tn r A) φ).val * Nm = (q : Ql p) • (Nm * (gen (tn r A) φ).val) ∧
        IsMonodromyPure ι q c (gen (tn r A) φ).val Nm

def GalPure : Prop := ∀ (p s D N : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (L M : Fld) (I : Type) [Fintype I] (σ : I → G)
  (Y : Fin s → Rep 2 (Ol p)) (w : Fin s → ℤ) (θ : G → (Ol p)ˣ) (wθ : ℤ) (k : Fin s → ℕ) (eZ : Fin D ≃ ∀ t, Fin (k t + 1))
  (eB : Fin N ≃ I × Fin D) (Z : Rep D (Ol p)) (B : Rep N (Ol p)) (P : Ideal Zb), Fd L → Fd M → GalOver L M → IsCosetRepresentativeSystem L M σ →
  P.IsMaximal → (p : Zb) ∉ P → IsPrd (Gal M) θ Y k eZ Z → IsInducedInBasis L M σ eB Z B → IsRep (Gal L) B → IsRep (Gal M) Z →
  (∀ t, IsRep (Gal M) (Y t)) → IsRep (Gal M) (c1 θ) →
  (∀ i, (∀ t, IsPureOfWeightAt ι M ((σ i)⁻¹ • P) (Y t) (w t)) ∧ ChW ι M ((σ i)⁻¹ • P) θ wθ ∧
    ∀ t t', InertiaImageInfinite M ((σ i)⁻¹ • P) (Y t) → InertiaImageInfinite M ((σ i)⁻¹ • P) (Y t') → t = t') → PreG ι L P B

theorem isGenericAfterTensoring_of (hLA : PureLoweringOperatorVanishes) {ι : Ql p ≃+* ℂ} {K : Fld} {P : Ideal Zb} {r : Rep n (Ol p)} (h : PreG ι K P r) :
    IsGenericAfterTensoring ι K P r := by
  intro m L' A hKL hfd hA hU N T hN hT
  obtain ⟨φ, hφ, τ, hτ, hετ, q, hq, hεφ, c, Nm, hcomm, hΦN, hpure⟩ := h m L' A hKL hfd hA hU N hN
  have h1 : T * (gen (tn r A) τ).val = (gen (tn r A) τ).val * T := by
    rw [hT τ hτ, hετ, one_smul]
  have h2 := hT φ hφ
  rw [hεφ] at h2
  exact hLA p ι (n * m) q c _ Nm T hq (gen (tn r A) φ).isUnit hΦN h2 (hcomm T h1) hpure

theorem genericityFromPurity_of (hLA : PureLoweringOperatorVanishes) (hG : GalPure) : GenericityFromPurity := by
  intro p s D N _ ι L M I _ σ Y w θ wθ k eZ eB Z B P h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  exact isGenericAfterTensoring_of hLA (hG p s D N ι L M I σ Y w θ wθ k eZ eB Z B P h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13)

end PureMonodromyGeneric
end DeRhamReciprocity.F
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
namespace GaloisPurity
variable {p n : ℕ} [Fact p.Prime]

def lg {d : ℕ} (U : Matrix (Fin d) (Fin d) (Ql p)) : Matrix (Fin d) (Fin d) (Ql p) :=
  ∑ j ∈ Finset.range d, ((-1 : Ql p) ^ j / ((j + 1 : ℕ) : Ql p)) • (U - 1) ^ (j + 1)

def FrobeniusScalesUnipotentLog : Prop := ∀ (p : ℕ) [Fact p.Prime] (d q : ℕ) (Φ U : Matrix (Fin d) (Fin d) (Ql p)),
  IsNilpotent (U - 1) → Φ * U = U ^ q * Φ → Φ * lg U = (q : Ql p) • (lg U * Φ)

def HasLocalMonodromyPurity (ι : Ql p ≃+* ℂ) (K : Fld) (P : Ideal Zb) (r : Rep n (Ol p)) : Prop :=
  ∀ (m : ℕ) (L' : Fld) (A : Rep m (Ol p)), K ≤ L' → FiniteDimensional ℚ L' → IsRep (Gal L') A → IsPotentiallyUnramifiedPure ι L' P A →
    ∀ N : Fld, FiniteDimensional ℚ N → ∃ φ ∈ loc L' P ⊓ Gal N, ∃ τ ∈ loc L' P ⊓ Gal N, eps p τ = 1 ∧
      ∃ q : ℕ, 1 < q ∧ eps p φ = (q : Ql p) ∧ ∃ c : ℝ, IsNilpotent ((gen (tn r A) τ).val - 1) ∧
        (gen (tn r A) φ).val * (gen (tn r A) τ).val = (gen (tn r A) τ).val ^ q * (gen (tn r A) φ).val ∧
        PureMonodromyGeneric.IsMonodromyPure ι q c (gen (tn r A) φ).val (lg (gen (tn r A) τ).val)

def LocalMonodromyPurityReduction : Prop := ∀ (p s D N : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (L M : Fld) (I : Type) [Fintype I] (σ : I → G)
  (Y : Fin s → Rep 2 (Ol p)) (w : Fin s → ℤ) (θ : G → (Ol p)ˣ) (wθ : ℤ) (k : Fin s → ℕ) (eZ : Fin D ≃ ∀ t, Fin (k t + 1))
  (eB : Fin N ≃ I × Fin D) (Z : Rep D (Ol p)) (B : Rep N (Ol p)) (P : Ideal Zb), Fd L → Fd M → GalOver L M → IsCosetRepresentativeSystem L M σ →
  P.IsMaximal → (p : Zb) ∉ P → IsPrd (Gal M) θ Y k eZ Z → IsInducedInBasis L M σ eB Z B → IsRep (Gal L) B → IsRep (Gal M) Z →
  (∀ t, IsRep (Gal M) (Y t)) → IsRep (Gal M) (c1 θ) →
  (∀ i, (∀ t, IsPureOfWeightAt ι M ((σ i)⁻¹ • P) (Y t) (w t)) ∧ ChW ι M ((σ i)⁻¹ • P) θ wθ ∧
    ∀ t t', InertiaImageInfinite M ((σ i)⁻¹ • P) (Y t) → InertiaImageInfinite M ((σ i)⁻¹ • P) (Y t') → t = t') → HasLocalMonodromyPurity ι L P B

namespace GaloisPurityAssembly
theorem mul_lg_comm_of_comm {d : ℕ} {X U : Matrix (Fin d) (Fin d) (Ql p)} (h : X * U = U * X) :
    X * lg U = lg U * X := by
  have hc : Commute X (U - 1) := (Commute.sub_right h (Commute.one_right X))
  unfold lg
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, (hc.pow_right (j + 1)).eq]
end GaloisPurityAssembly

theorem galPure_of (hL : FrobeniusScalesUnipotentLog) (hR : LocalMonodromyPurityReduction) : PureMonodromyGeneric.GalPure := by
  intro p s D N₀ _ ι L M I _ σ Y w θ wθ k eZ eB Z B P h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 m L' A hKL hfd hA hU N hN
  obtain ⟨φ, hφ, τ, hτ, hετ, q, hq, hεφ, c, hnil, hrel, hpure⟩ :=
    hR p s D N₀ ι L M I σ Y w θ wθ k eZ eB Z B P h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
      m L' A hKL hfd hA hU N hN
  exact ⟨φ, hφ, τ, hτ, hετ, q, hq, hεφ, c, lg _, fun X hX => GaloisPurityAssembly.mul_lg_comm_of_comm hX,
    hL p _ q _ _ hnil hrel, hpure⟩

end GaloisPurity
end DeRhamReciprocity.F
end
end
section

open scoped Matrix
open Polynomial AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.F.GaloisPurity
namespace TruncatedLogPolynomial
variable {K : Type} [Field K] [CharZero K]

def lgP (K : Type) [Field K] (d : ℕ) : K[X] :=
  ∑ j ∈ Finset.range d, C ((-1 : K) ^ j / ((j + 1 : ℕ) : K)) * X ^ (j + 1)

theorem derivative_lgP (d : ℕ) : derivative (lgP K d) = ∑ j ∈ Finset.range d, (-X : K[X]) ^ j := by
  unfold lgP
  rw [derivative_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [derivative_C_mul_X_pow]
  have h : ((j + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero j)
  rw [Nat.add_sub_cancel, div_mul_cancel₀ _ h, neg_pow (X : K[X]), map_pow, map_neg, map_one]

omit [CharZero K] in
theorem eval_zero_lgP (d : ℕ) : (lgP K d).eval 0 = 0 := by
  simp [lgP, eval_finsetSum]

theorem dvd_deriv (d q : ℕ) :
    X ^ d ∣ derivative ((lgP K d).comp ((1 + X) ^ q - 1) - C (q : K) * lgP K d) := by
  set y : K[X] := (1 + X) ^ q - 1 with hy
  have hXy : X ∣ y := by
    rw [X_dvd_iff, coeff_zero_eq_eval_zero]; simp [hy]
  rcases q with _ | q
  · simp [hy]
  have hD : (1 + X) ^ (q + 1) * derivative ((lgP K d).comp y - C ((q + 1 : ℕ) : K) * lgP K d) =
      C ((q + 1 : ℕ) : K) * (1 + X) ^ q * ((-X) ^ d - (-y) ^ d) := by
    rw [derivative_sub, derivative_comp, derivative_C_mul, derivative_lgP, hy, derivative_sub,
      derivative_pow, derivative_one, derivative_add, derivative_one, derivative_X,
      Polynomial.sum_comp]
    simp only [neg_comp, pow_comp, X_comp, Nat.add_sub_cancel]
    have g1 := geom_sum_mul (-((1 + X : K[X]) ^ (q + 1) - 1)) d
    have g2 := geom_sum_mul (-X : K[X]) d
    linear_combination (-(C ((q + 1 : ℕ) : K)) * (1 + X) ^ q) * g1 +
      (C ((q + 1 : ℕ) : K) * (1 + X) ^ q) * g2
  have hc : IsCoprime (X ^ d : K[X]) ((1 + X) ^ (q + 1)) := by
    refine IsCoprime.pow ⟨-1, 1, by ring⟩
  refine hc.dvd_of_dvd_mul_left ?_
  rw [hD]
  refine dvd_mul_of_dvd_right (dvd_sub ?_ ?_) _
  · rw [neg_pow]; exact dvd_mul_left _ _
  · rw [neg_pow]; exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hXy d) _

theorem dvd_key (d q : ℕ) : X ^ d ∣ (lgP K d).comp ((1 + X) ^ q - 1) - C (q : K) * lgP K d := by
  set D := (lgP K d).comp ((1 + X) ^ q - 1) - C (q : K) * lgP K d with hDdef
  have h1 := (X_pow_dvd_iff).1 (dvd_deriv (K := K) d q)
  refine (X_pow_dvd_iff).2 fun i hi => ?_
  rcases i with _ | i
  · rw [coeff_zero_eq_eval_zero, hDdef, eval_sub, eval_comp, eval_mul, eval_zero_lgP]
    simp [eval_zero_lgP]
  · have h2 := h1 i (by omega)
    rw [coeff_derivative] at h2
    have h3 : ((i : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
    exact (mul_eq_zero.1 h2).resolve_right h3

variable {p : ℕ} [Fact p.Prime]

theorem lg_eq {d : ℕ} (U : Matrix (Fin d) (Fin d) (Ql p)) : lg U = aeval (U - 1) (lgP (Ql p) d) := by
  simp only [lg, lgP, map_sum, map_mul, aeval_C, map_pow, aeval_X, Algebra.smul_def]

theorem nil_pow {d : ℕ} {V : Matrix (Fin d) (Fin d) (Ql p)} (h : IsNilpotent V) : V ^ d = 0 := by
  have h1 : V.charpoly = X ^ d := by
    have := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent h
    simpa [sub_eq_zero] using this.eq_zero
  have := Matrix.aeval_self_charpoly V
  rwa [h1, map_pow, aeval_X] at this

theorem semi_aeval {d : ℕ} {Φ V W : Matrix (Fin d) (Fin d) (Ql p)} (h : Φ * V = W * Φ) (f : (Ql p)[X]) :
    Φ * aeval V f = aeval W f * Φ := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, map_add, mul_add, add_mul, hf, hg]
  | monomial n a =>
    rw [aeval_monomial, aeval_monomial, ← Algebra.smul_def, ← Algebra.smul_def, mul_smul_comm,
      smul_mul_assoc, (SemiconjBy.pow_right h n).eq]

end TruncatedLogPolynomial

theorem frobeniusScalesUnipotentLog_holds : FrobeniusScalesUnipotentLog := by
  intro p _ d q Φ U hN hrel
  have hV := TruncatedLogPolynomial.nil_pow hN
  have hs : Φ * (U - 1) = (U ^ q - 1) * Φ := by rw [mul_sub, sub_mul, hrel, mul_one, one_mul]
  have e1 : aeval (U ^ q - 1) (TruncatedLogPolynomial.lgP (Ql p) d) =
      aeval (U - 1) ((TruncatedLogPolynomial.lgP (Ql p) d).comp ((1 + X) ^ q - 1)) := by
    rw [aeval_comp]; congr 1; simp
  obtain ⟨g, hg⟩ := TruncatedLogPolynomial.dvd_key (K := Ql p) d q
  have e2 : aeval (U - 1) ((TruncatedLogPolynomial.lgP (Ql p) d).comp ((1 + X) ^ q - 1)) =
      (q : Ql p) • aeval (U - 1) (TruncatedLogPolynomial.lgP (Ql p) d) := by
    rw [eq_add_of_sub_eq hg, map_add, map_mul, map_pow, aeval_X, hV, zero_mul, zero_add, map_mul, aeval_C,
      Algebra.smul_def]
  rw [TruncatedLogPolynomial.lg_eq, TruncatedLogPolynomial.semi_aeval hs, e1, e2, smul_mul_assoc]

end DeRhamReciprocity.F.GaloisPurity
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
namespace GaloisPurity
variable {p : ℕ} [Fact p.Prime]

def symPowerSumTensorMatrix {I : Type} {s D N m : ℕ} (k : Fin s → ℕ) (eZ : Fin D ≃ ∀ t, Fin (k t + 1)) (eB : Fin N ≃ I × Fin D)
    (a : I → Ql p) (y : I → Fin s → Matrix (Fin 2) (Fin 2) (Ql p)) (Am : Matrix (Fin m) (Fin m) (Ql p)) :
    Matrix (Fin (N * m)) (Fin (N * m)) (Ql p) := fun x x' =>
  (if (eB (finProdFinEquiv.symm x).1).1 = (eB (finProdFinEquiv.symm x').1).1 then
    a (eB (finProdFinEquiv.symm x).1).1 * ∏ t, symMat (k t) (y (eB (finProdFinEquiv.symm x).1).1 t)
      (eZ (eB (finProdFinEquiv.symm x).1).2 t) (eZ (eB (finProdFinEquiv.symm x').1).2 t) else 0) *
    Am (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm x').2

def LocalMatrixHypotheses {I : Type} {s m : ℕ} (ι : Ql p ≃+* ℂ) (q : ℕ) (w : Fin s → ℤ) (wθ : ℤ) (aA : ℝ)
    (aφ aτ : I → Ql p) (yφ yτ : I → Fin s → Matrix (Fin 2) (Fin 2) (Ql p))
    (Aφ Aτ : Matrix (Fin m) (Fin m) (Ql p)) : Prop :=
  (∀ i, ‖ι (aφ i)‖ ^ 2 = (q : ℝ) ^ (-(wθ : ℝ))) ∧ (∀ i, aτ i = 1) ∧ Aτ = 1 ∧
  (∀ α, Aφ.charpoly.IsRoot α → ‖ι α‖ ^ 2 = (q : ℝ) ^ aA) ∧
  (∀ i t, IsNilpotent (yτ i t - 1) ∧ yφ i t * yτ i t = yτ i t ^ q * yφ i t ∧
    ∀ α, (yφ i t).charpoly.IsRoot α → ∃ j : ℤ, |j| ≤ 1 ∧ ‖ι α‖ ^ 2 = (q : ℝ) ^ ((j - w t : ℤ) : ℝ) ∧
      (yτ i t = 1 → j = 0)) ∧
  ∀ i t t', yτ i t ≠ 1 → yτ i t' ≠ 1 → t = t'

def BlockMatrixLogPure : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (I : Type) [Fintype I] (s D N m q : ℕ)
  (k : Fin s → ℕ) (eZ : Fin D ≃ ∀ t, Fin (k t + 1)) (eB : Fin N ≃ I × Fin D) (w : Fin s → ℤ) (wθ : ℤ) (aA : ℝ)
  (aφ aτ : I → Ql p) (yφ yτ : I → Fin s → Matrix (Fin 2) (Fin 2) (Ql p)) (Aφ Aτ : Matrix (Fin m) (Fin m) (Ql p)),
  1 < q → LocalMatrixHypotheses ι q w wθ aA aφ aτ yφ yτ Aφ Aτ →
  ∃ c : ℝ, IsNilpotent (symPowerSumTensorMatrix k eZ eB aτ yτ Aτ - 1) ∧
    symPowerSumTensorMatrix k eZ eB aφ yφ Aφ * symPowerSumTensorMatrix k eZ eB aτ yτ Aτ = symPowerSumTensorMatrix k eZ eB aτ yτ Aτ ^ q * symPowerSumTensorMatrix k eZ eB aφ yφ Aφ ∧
    PureMonodromyGeneric.IsMonodromyPure ι q c (symPowerSumTensorMatrix k eZ eB aφ yφ Aφ) (lg (symPowerSumTensorMatrix k eZ eB aτ yτ Aτ))

def cθ {I : Type} (σ : I → G) (θ : G → (Ol p)ˣ) (g : G) (i : I) : Ql p :=
  ((θ ((σ i)⁻¹ * g * σ i) : Ol p) : Ql p)
def cY {s : ℕ} {J : Type} (σ : J → G) (Y : Fin s → Rep 2 (Ol p)) (g : G) (i : J) (t : Fin s) :
    Matrix (Fin 2) (Fin 2) (Ql p) := (gen (Y t) ((σ i)⁻¹ * g * σ i)).val

def GaloisLocalMatrixData : Prop := ∀ (p s D N : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (L M : Fld) (I : Type) [Fintype I] (σ : I → G)
  (Y : Fin s → Rep 2 (Ol p)) (w : Fin s → ℤ) (θ : G → (Ol p)ˣ) (wθ : ℤ) (k : Fin s → ℕ) (eZ : Fin D ≃ ∀ t, Fin (k t + 1))
  (eB : Fin N ≃ I × Fin D) (Z : Rep D (Ol p)) (B : Rep N (Ol p)) (P : Ideal Zb), Fd L → Fd M → GalOver L M → IsCosetRepresentativeSystem L M σ →
  P.IsMaximal → (p : Zb) ∉ P → IsPrd (Gal M) θ Y k eZ Z → IsInducedInBasis L M σ eB Z B → IsRep (Gal L) B → IsRep (Gal M) Z →
  (∀ t, IsRep (Gal M) (Y t)) → IsRep (Gal M) (c1 θ) →
  (∀ i, (∀ t, IsPureOfWeightAt ι M ((σ i)⁻¹ • P) (Y t) (w t)) ∧ ChW ι M ((σ i)⁻¹ • P) θ wθ ∧
    ∀ t t', InertiaImageInfinite M ((σ i)⁻¹ • P) (Y t) → InertiaImageInfinite M ((σ i)⁻¹ • P) (Y t') → t = t') →
  ∀ (m : ℕ) (L' : Fld) (A : Rep m (Ol p)), L ≤ L' → FiniteDimensional ℚ L' → IsRep (Gal L') A → IsPotentiallyUnramifiedPure ι L' P A →
    ∀ N' : Fld, FiniteDimensional ℚ N' → ∃ φ ∈ loc L' P ⊓ Gal N', ∃ τ ∈ loc L' P ⊓ Gal N', eps p τ = 1 ∧
      ∃ q : ℕ, 1 < q ∧ eps p φ = (q : Ql p) ∧ ∃ aA : ℝ,
        (gen (tn B A) φ).val = symPowerSumTensorMatrix k eZ eB (cθ σ θ φ) (cY σ Y φ) (gen A φ).val ∧
        (gen (tn B A) τ).val = symPowerSumTensorMatrix k eZ eB (cθ σ θ τ) (cY σ Y τ) (gen A τ).val ∧
        LocalMatrixHypotheses ι q w wθ aA (cθ σ θ φ) (cθ σ θ τ) (cY σ Y φ) (cY σ Y τ) (gen A φ).val (gen A τ).val

theorem localMonodromyPurityReduction_of (hG : GaloisLocalMatrixData) (hA : BlockMatrixLogPure) : LocalMonodromyPurityReduction := by
  intro p s D N _ ι L M I _ σ Y w θ wθ k eZ eB Z B P h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
    m L' A hKL hfd hAr hU N' hN'
  obtain ⟨φ, hφ, τ, hτ, hετ, q, hq, hεφ, aA, e1, e2, hM⟩ :=
    hG p s D N ι L M I σ Y w θ wθ k eZ eB Z B P h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
      m L' A hKL hfd hAr hU N' hN'
  obtain ⟨c, hc⟩ := hA p ι I s D N m q k eZ eB w wθ aA _ _ _ _ _ _ hq hM
  refine ⟨φ, hφ, τ, hτ, hετ, q, hq, hεφ, c, ?_⟩
  rw [e1, e2]
  exact hc

end GaloisPurity
end DeRhamReciprocity.F
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.F
namespace GaloisPurity
variable {p : ℕ} [Fact p.Prime]

section gen
variable {n : Type} [Fintype n] [DecidableEq n]
def grT (ι : Ql p ≃+* ℂ) (q : ℝ) (Φ : Matrix n n (Ql p)) (r : ℝ) : Submodule (Ql p) (n → Ql p) :=
  ⨆ (α : Ql p) (_ : ‖ι α‖ ^ 2 = q ^ r), Module.End.maxGenEigenspace (Matrix.toLin' Φ) α
def IsMonodromyPureFintype (ι : Ql p ≃+* ℂ) (q c : ℝ) (Φ Nm : Matrix n n (Ql p)) : Prop :=
  (∀ r, grT ι q Φ r ≠ ⊥ → ∃ j : ℤ, r = c + j) ∧
  ∀ j : ℕ, Set.BijOn (fun v => (Nm ^ j) *ᵥ v) (grT ι q Φ (c - j)) (grT ι q Φ (c + j))
def IsPureOfWeight (ι : Ql p ≃+* ℂ) (q a : ℝ) (Φ : Matrix n n (Ql p)) : Prop :=
  ∀ α, Φ.charpoly.IsRoot α → ‖ι α‖ ^ 2 = q ^ a
def lgT (U : Matrix n n (Ql p)) : Matrix n n (Ql p) :=
  ∑ j ∈ Finset.range (Fintype.card n), ((-1 : Ql p) ^ j / ((j + 1 : ℕ) : Ql p)) • (U - 1) ^ (j + 1)
end gen

def CommutingGradingShift : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (n : Type) [Fintype n] [DecidableEq n] (q a : ℝ)
  (S₁ S₂ : Matrix n n (Ql p)), 1 < q → S₁ * S₂ = S₂ * S₁ → IsPureOfWeight ι q a S₂ →
  ∀ r, grT ι q (S₁ * S₂) (r + a) = grT ι q S₁ r
def PureWeightMul : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (n : Type) [Fintype n] [DecidableEq n] (q a b : ℝ)
  (S₁ S₂ : Matrix n n (Ql p)), 1 < q → S₁ * S₂ = S₂ * S₁ → IsPureOfWeight ι q a S₁ → IsPureOfWeight ι q b S₂ → IsPureOfWeight ι q (a + b) (S₁ * S₂)
def SymPowerMonodromyPure : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (q k : ℕ) (e : ℝ) (Φ U : Matrix (Fin 2) (Fin 2) (Ql p)),
  1 < q → U ≠ 1 → IsNilpotent (U - 1) → Φ * U = U ^ q * Φ →
  (∀ α, Φ.charpoly.IsRoot α → ∃ j : ℤ, |j| ≤ 1 ∧ ‖ι α‖ ^ 2 = (q : ℝ) ^ ((j : ℝ) + e)) →
  IsMonodromyPureFintype ι q (k * e) (symMat k Φ) (lgT (symMat k U))
def SymPowerPureWeight₃ : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (q k : ℕ) (a : ℝ) (Φ : Matrix (Fin 2) (Fin 2) (Ql p)),
  1 < q → IsPureOfWeight ι q a Φ → IsPureOfWeight ι q (k * a) (symMat k Φ)

def SymPowerUnipotent : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : ℕ) (U : Matrix (Fin 2) (Fin 2) (Ql p)),
  IsNilpotent (U - 1) → IsNilpotent (symMat k U - 1)

end GaloisPurity
end DeRhamReciprocity.F
end
end
section

open scoped Matrix
open Polynomial AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.F.GaloisPurity
namespace TruncatedLogBlockDiagonal
variable {p : ℕ} [Fact p.Prime] {n n' o κ : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  [Fintype o] [DecidableEq o] [Fintype κ] [DecidableEq κ]

def lgN (e : ℕ) (U : Matrix n n (Ql p)) : Matrix n n (Ql p) :=
  ∑ j ∈ Finset.range e, ((-1 : Ql p) ^ j / ((j + 1 : ℕ) : Ql p)) • (U - 1) ^ (j + 1)

theorem lgT_eq_lgN_card (U : Matrix n n (Ql p)) : lgT U = lgN (Fintype.card n) U := rfl

theorem lgN_eq_of_pow_eq_zero {e₀ e : ℕ} {U : Matrix n n (Ql p)} (h : (U - 1) ^ e₀ = 0) (he : e₀ ≤ e) :
    lgN e U = lgN e₀ U := by
  unfold lgN
  rw [← Finset.sum_range_add_sum_Ico _ he, add_eq_left]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [Finset.mem_Ico] at hj
  rw [pow_eq_zero_of_le (by omega) h, smul_zero]

theorem nil_pow' {V : Matrix n n (Ql p)} (h : IsNilpotent V) : V ^ Fintype.card n = 0 := by
  have h1 : V.charpoly = X ^ Fintype.card n :=
    sub_eq_zero.1 (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent h).eq_zero
  have := Matrix.aeval_self_charpoly V
  rwa [h1, map_pow, aeval_X] at this

theorem reindex_lgN (e : n ≃ n') (k : ℕ) (U : Matrix n n (Ql p)) :
    Matrix.reindex e e (lgN k U) = lgN k (Matrix.reindex e e U) := by
  show Matrix.reindexAlgEquiv (Ql p) (Ql p) e (lgN k U) = lgN k (Matrix.reindexAlgEquiv (Ql p) (Ql p) e U)
  simp only [lgN, map_sum, map_smul, map_pow, map_sub, map_one]

theorem lgT_reindex (e : n ≃ n') (U : Matrix n n (Ql p)) :
    lgT (Matrix.reindex e e U) = Matrix.reindex e e (lgT U) := by
  rw [lgT_eq_lgN_card, lgT_eq_lgN_card, reindex_lgN, Fintype.card_congr e]

theorem nil_reindex (e : n ≃ n') {U : Matrix n n (Ql p)} (h : IsNilpotent (U - 1)) :
    IsNilpotent (Matrix.reindex e e U - 1) := by
  have := h.map (Matrix.reindexAlgEquiv (Ql p) (Ql p) e)
  simpa [map_sub, map_one] using this

theorem isPureOfWeight_reindex (ι : Ql p ≃+* ℂ) (q a : ℝ) (e : n ≃ n') (Φ : Matrix n n (Ql p)) :
    IsPureOfWeight ι q a (Matrix.reindex e e Φ) ↔ IsPureOfWeight ι q a Φ := by
  unfold IsPureOfWeight; rw [Matrix.charpoly_reindex]

theorem charpoly_bd (M : o → Matrix κ κ (Ql p)) :
    (Matrix.blockDiagonal M).charpoly = ∏ b, (M b).charpoly := by
  unfold Matrix.charpoly
  rw [← Matrix.det_blockDiagonal]
  congr 1
  ext ⟨i, b⟩ ⟨j, b'⟩
  by_cases hb : b = b'
  · subst hb
    by_cases hi : i = j
    · subst hi; simp [Matrix.blockDiagonal_apply_eq]
    · simp [Matrix.blockDiagonal_apply_eq, hi]
  · have : (i, b) ≠ (j, b') := fun h => hb (congrArg Prod.snd h)
    simp [Matrix.charmatrix_apply, Matrix.blockDiagonal_apply_ne _ _ _ hb, Matrix.diagonal_apply_ne _ this]

theorem isPureOfWeight_blockDiagonal (ι : Ql p ≃+* ℂ) (q a : ℝ) (M : o → Matrix κ κ (Ql p)) (h : ∀ b, IsPureOfWeight ι q a (M b)) :
    IsPureOfWeight ι q a (Matrix.blockDiagonal M) := by
  intro α hα
  rw [charpoly_bd, IsRoot, eval_prod, Finset.prod_eq_zero_iff] at hα
  obtain ⟨b, -, hb⟩ := hα
  exact h b α hb

theorem lgN_blockDiagonal (k : ℕ) (U : o → Matrix κ κ (Ql p)) :
    lgN k (Matrix.blockDiagonal U) = Matrix.blockDiagonal fun b => lgN k (U b) := by
  have e1 : ∀ M : o → Matrix κ κ (Ql p), Matrix.blockDiagonal M = Matrix.blockDiagonalRingHom κ o (Ql p) M :=
    fun _ => rfl
  unfold lgN
  rw [e1, e1]
  simp only [← map_one (Matrix.blockDiagonalRingHom κ o (Ql p)), ← map_sub, ← map_pow]
  simp only [← e1, ← Matrix.blockDiagonal_smul]
  ext ⟨i, b⟩ ⟨j, b'⟩
  simp only [Matrix.sum_apply, Matrix.blockDiagonal_apply]
  split_ifs with hb
  · subst hb; simp
  · simp

theorem lgT_blockDiagonal (U : o → Matrix κ κ (Ql p)) (h : ∀ b, IsNilpotent (U b - 1)) :
    lgT (Matrix.blockDiagonal U) = Matrix.blockDiagonal fun b => lgT (U b) := by
  rw [lgT_eq_lgN_card, lgN_blockDiagonal]
  congr 1
  funext b
  rw [lgT_eq_lgN_card]
  refine lgN_eq_of_pow_eq_zero (nil_pow' (h b)) ?_
  rw [Fintype.card_prod]
  exact Nat.le_mul_of_pos_right _ (Fintype.card_pos_iff.2 ⟨b⟩)

theorem nil_bd (U : o → Matrix κ κ (Ql p)) (h : ∀ b, IsNilpotent (U b - 1)) :
    IsNilpotent (Matrix.blockDiagonal U - 1) := by
  refine ⟨Fintype.card κ, ?_⟩
  rw [← Matrix.blockDiagonal_one, ← Matrix.blockDiagonal_sub, ← Matrix.blockDiagonal_pow]
  rw [show (U - 1) ^ Fintype.card κ = 0 from funext fun b => by simpa using nil_pow' (h b)]
  exact Matrix.blockDiagonal_zero

end TruncatedLogBlockDiagonal
end DeRhamReciprocity.F.GaloisPurity
end
end
section

open scoped Matrix
open Polynomial AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.F.GaloisPurity
namespace PurityReindex
variable {p : ℕ} [Fact p.Prime] {n n' o κ : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  [Fintype o] [DecidableEq o] [Fintype κ] [DecidableEq κ]

theorem toLin_sub_smul_pow_apply (Φ : Matrix n n (Ql p)) (μ : Ql p) (k : ℕ) (v : n → Ql p) :
    ((Matrix.toLin' Φ - μ • (1 : Module.End (Ql p) (n → Ql p))) ^ k) v = ((Φ - μ • 1) ^ k) *ᵥ v := by
  induction k generalizing v with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih, pow_succ', ← Matrix.mulVec_mulVec]
    simp [sub_mul, Matrix.sub_mulVec, Matrix.smul_mulVec]

theorem mem_maxGenEigenspace_toLin_iff₂ (Φ : Matrix n n (Ql p)) (μ : Ql p) (v : n → Ql p) :
    v ∈ Module.End.maxGenEigenspace (Matrix.toLin' Φ) μ ↔ ∃ k : ℕ, ((Φ - μ • 1) ^ k) *ᵥ v = 0 := by
  rw [Module.End.mem_maxGenEigenspace]
  simp only [toLin_sub_smul_pow_apply]

def rL (e : n ≃ n') : (n → Ql p) ≃ₗ[Ql p] (n' → Ql p) := LinearEquiv.funCongrLeft (Ql p) (Ql p) e.symm

theorem reindexLinear_apply (e : n ≃ n') (v : n → Ql p) : rL e v = v ∘ e.symm := rfl
theorem rL_symm_apply_eq_comp (e : n ≃ n') (w : n' → Ql p) : (rL e).symm w = w ∘ e := rfl

theorem reindex_mulVec (e : n ≃ n') (M : Matrix n n (Ql p)) (w : n' → Ql p) :
    Matrix.reindex e e M *ᵥ w = (M *ᵥ (w ∘ e)) ∘ e.symm := by
  rw [Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv, Equiv.symm_symm]

theorem comp_symm_eq_zero (e : n ≃ n') (v : n → Ql p) : v ∘ e.symm = 0 ↔ v = 0 := by
  constructor
  · intro h; funext i; simpa using congrFun h (e i)
  · intro h; rw [h]; rfl

theorem ge_reindex (e : n ≃ n') (Φ : Matrix n n (Ql p)) (μ : Ql p) :
    Module.End.maxGenEigenspace (Matrix.toLin' (Matrix.reindex e e Φ)) μ =
      (Module.End.maxGenEigenspace (Matrix.toLin' Φ) μ).map (rL e).toLinearMap := by
  ext w
  rw [show (rL e).toLinearMap = ((rL e : (n → Ql p) ≃ₗ[Ql p] (n' → Ql p)) : (n → Ql p) →ₗ[Ql p] (n' → Ql p)) from rfl,
    Submodule.mem_map_equiv, mem_maxGenEigenspace_toLin_iff₂, mem_maxGenEigenspace_toLin_iff₂, rL_symm_apply_eq_comp]
  have h : ∀ k : ℕ, (Matrix.reindex e e Φ - μ • 1) ^ k = Matrix.reindex e e ((Φ - μ • 1) ^ k) := fun k => by
    show _ = Matrix.reindexAlgEquiv (Ql p) (Ql p) e _
    rw [map_pow, map_sub, map_smul, map_one]; rfl
  simp only [h, reindex_mulVec, comp_symm_eq_zero]

theorem grT_reindex (ι : Ql p ≃+* ℂ) (q r : ℝ) (e : n ≃ n') (Φ : Matrix n n (Ql p)) :
    grT ι q (Matrix.reindex e e Φ) r = (grT ι q Φ r).map (rL e).toLinearMap := by
  unfold grT
  simp only [Submodule.map_iSup, ge_reindex]

theorem mem_grT_reindex (ι : Ql p ≃+* ℂ) (q r : ℝ) (e : n ≃ n') (Φ : Matrix n n (Ql p)) (w : n' → Ql p) :
    w ∈ grT ι q (Matrix.reindex e e Φ) r ↔ w ∘ e ∈ grT ι q Φ r := by
  rw [grT_reindex]
  exact Submodule.mem_map_equiv (e := rL e) (p := grT ι q Φ r) (x := w)

theorem isMonodromyPureFintype_reindex (ι : Ql p ≃+* ℂ) (q c : ℝ) (e : n ≃ n') {Φ Nm : Matrix n n (Ql p)}
    (h : IsMonodromyPureFintype ι q c Φ Nm) : IsMonodromyPureFintype ι q c (Matrix.reindex e e Φ) (Matrix.reindex e e Nm) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun r hr => h1 r fun h0 => hr ?_, fun j => ?_⟩
  · rw [grT_reindex, h0, Submodule.map_bot]
  have hp : ∀ w : n' → Ql p, (Matrix.reindex e e Nm) ^ j *ᵥ w = ((Nm ^ j) *ᵥ (w ∘ e)) ∘ e.symm := fun w => by
    rw [show (Matrix.reindex e e Nm) ^ j = Matrix.reindex e e (Nm ^ j) from
      (map_pow (Matrix.reindexAlgEquiv (Ql p) (Ql p) e) Nm j).symm, reindex_mulVec]
  obtain ⟨m1, m2, m3⟩ := h2 j
  refine ⟨fun w hw => ?_, fun w₁ hw₁ w₂ hw₂ hq => ?_, fun y hy => ?_⟩
  · rw [SetLike.mem_coe, mem_grT_reindex] at hw ⊢
    simp only [hp]
    simpa [Function.comp_def] using m1 hw
  · rw [SetLike.mem_coe, mem_grT_reindex] at hw₁ hw₂
    simp only [hp] at hq
    have : Nm ^ j *ᵥ (w₁ ∘ e) = Nm ^ j *ᵥ (w₂ ∘ e) := by
      funext i; simpa using congrFun hq (e i)
    have := m2 hw₁ hw₂ this
    funext i; simpa using congrFun this (e.symm i)
  · rw [SetLike.mem_coe, mem_grT_reindex] at hy
    obtain ⟨x, hx, hx'⟩ := m3 hy
    refine ⟨x ∘ e.symm, ?_, ?_⟩
    · rw [SetLike.mem_coe, mem_grT_reindex]; simpa [Function.comp_def] using hx
    · simp only [hp]
      have : x ∘ e.symm ∘ e = x := by funext i; simp
      simp only [Function.comp_assoc, this]
      simp only at hx'
      rw [hx']; funext i; simp

end PurityReindex
end DeRhamReciprocity.F.GaloisPurity
end
end
section

open scoped Matrix
open Polynomial AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.F.GaloisPurity
namespace PurityBlockDiagonal
variable {p : ℕ} [Fact p.Prime] {o κ : Type} [Fintype o] [DecidableEq o] [Fintype κ] [DecidableEq κ]

def prj (b : o) : (κ × o → Ql p) →ₗ[Ql p] (κ → Ql p) where
  toFun v i := v (i, b)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def ins (b : o) : (κ → Ql p) →ₗ[Ql p] (κ × o → Ql p) where
  toFun w x := if x.2 = b then w x.1 else 0
  map_add' _ _ := by funext x; split_ifs <;> simp_all
  map_smul' _ _ := by funext x; split_ifs <;> simp_all

theorem prj_apply (b : o) (v : κ × o → Ql p) (i : κ) : prj b v i = v (i, b) := rfl

theorem bd_mulVec (N : o → Matrix κ κ (Ql p)) (v : κ × o → Ql p) (b : o) :
    prj b (Matrix.blockDiagonal N *ᵥ v) = N b *ᵥ prj b v := by
  funext i
  simp only [prj_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.blockDiagonal_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [ite_mul]

theorem blockProj_blockIncl₂ (b b' : o) (w : κ → Ql p) : prj b' (ins b w) = if b' = b then w else 0 := by
  funext i; by_cases h : b' = b <;> simp [prj_apply, ins, h]

theorem ext_prj {v v' : κ × o → Ql p} (h : ∀ b, prj b v = prj b v') : v = v' := by
  funext x; exact congrFun (h x.2) x.1

theorem blockDiagonal_mulVec_blockIncl (N : o → Matrix κ κ (Ql p)) (b : o) (w : κ → Ql p) :
    Matrix.blockDiagonal N *ᵥ ins b w = ins b (N b *ᵥ w) := by
  refine ext_prj fun b' => ?_
  rw [bd_mulVec, blockProj_blockIncl₂, blockProj_blockIncl₂]
  split_ifs with h
  · subst h; rfl
  · simp

theorem eq_sum_ins_prj (v : κ × o → Ql p) : v = ∑ b, ins b (prj b v) := by
  funext x
  simp [Finset.sum_apply, ins, prj_apply]

theorem pow_bd (M : o → Matrix κ κ (Ql p)) (μ : Ql p) (k : ℕ) :
    (Matrix.blockDiagonal M - μ • 1) ^ k = Matrix.blockDiagonal fun b => (M b - μ • 1) ^ k := by
  rw [← Matrix.blockDiagonal_one, ← Matrix.blockDiagonal_smul, ← Matrix.blockDiagonal_sub,
    ← Matrix.blockDiagonal_pow]
  congr 1

theorem ge_bd (M : o → Matrix κ κ (Ql p)) (μ : Ql p) (v : κ × o → Ql p) :
    v ∈ Module.End.maxGenEigenspace (Matrix.toLin' (Matrix.blockDiagonal M)) μ ↔
      ∀ b, prj b v ∈ Module.End.maxGenEigenspace (Matrix.toLin' (M b)) μ := by
  simp only [PurityReindex.mem_maxGenEigenspace_toLin_iff₂, pow_bd]
  constructor
  · rintro ⟨k, hk⟩ b
    refine ⟨k, ?_⟩
    have := congrArg (prj b) hk
    rwa [bd_mulVec, map_zero] at this
  · intro h
    choose k hk using h
    refine ⟨∑ b, k b, ext_prj fun b => ?_⟩
    rw [bd_mulVec, map_zero]
    have hle : k b ≤ ∑ b, k b := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
    rw [← Nat.sub_add_cancel hle, pow_add, ← Matrix.mulVec_mulVec, hk b, Matrix.mulVec_zero]

theorem mem_grT_blockDiagonal (ι : Ql p ≃+* ℂ) (q r : ℝ) (M : o → Matrix κ κ (Ql p)) (v : κ × o → Ql p) :
    v ∈ grT ι q (Matrix.blockDiagonal M) r ↔ ∀ b, prj b v ∈ grT ι q (M b) r := by
  constructor
  · intro hv b
    have : grT ι q (Matrix.blockDiagonal M) r ≤ (grT ι q (M b) r).comap (prj b) := by
      refine iSup₂_le fun α hα => fun x hx => ?_
      exact (le_iSup₂ (f := fun α (_ : ‖ι α‖ ^ 2 = q ^ r) =>
        Module.End.maxGenEigenspace (Matrix.toLin' (M b)) α) α hα) ((ge_bd M α x).1 hx b)
    exact this hv
  · intro h
    rw [eq_sum_ins_prj v]
    refine Submodule.sum_mem _ fun b _ => ?_
    have : grT ι q (M b) r ≤ (grT ι q (Matrix.blockDiagonal M) r).comap (ins b) := by
      refine iSup₂_le fun α hα => fun x hx => ?_
      refine (le_iSup₂ (f := fun α (_ : ‖ι α‖ ^ 2 = q ^ r) =>
        Module.End.maxGenEigenspace (Matrix.toLin' (Matrix.blockDiagonal M)) α) α hα) ?_
      refine (ge_bd M α _).2 fun b' => ?_
      rw [blockProj_blockIncl₂]
      split_ifs with hb
      · subst hb; exact hx
      · exact Submodule.zero_mem _
    exact this (h b)

theorem isMonodromyPureFintype_blockDiagonal (ι : Ql p ≃+* ℂ) (q c : ℝ) (M Nm : o → Matrix κ κ (Ql p)) (h : ∀ b, IsMonodromyPureFintype ι q c (M b) (Nm b)) :
    IsMonodromyPureFintype ι q c (Matrix.blockDiagonal M) (Matrix.blockDiagonal Nm) := by
  refine ⟨fun r hr => ?_, fun j => ?_⟩
  · obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hr
    have : ∃ b, prj b v ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hv0 (ext_prj fun b => by rw [hc b, map_zero])
    obtain ⟨b, hb⟩ := this
    exact (h b).1 r ((Submodule.ne_bot_iff _).2 ⟨_, (mem_grT_blockDiagonal ι q r M v).1 hv b, hb⟩)
  have hp : Matrix.blockDiagonal Nm ^ j = Matrix.blockDiagonal fun b => Nm b ^ j := by
    rw [← Matrix.blockDiagonal_pow]; congr 1
  refine ⟨fun v hv => ?_, fun v₁ hv₁ v₂ hv₂ he => ?_, fun y hy => ?_⟩
  · simp only [SetLike.mem_coe, mem_grT_blockDiagonal] at hv ⊢
    intro b
    rw [hp, bd_mulVec]
    exact ((h b).2 j).1 (hv b)
  · simp only [SetLike.mem_coe, mem_grT_blockDiagonal] at hv₁ hv₂
    simp only [hp] at he
    refine ext_prj fun b => ((h b).2 j).2.1 (hv₁ b) (hv₂ b) ?_
    have := congrArg (prj b) he
    rwa [bd_mulVec, bd_mulVec] at this
  · simp only [SetLike.mem_coe, mem_grT_blockDiagonal] at hy
    have := fun b => ((h b).2 j).2.2 (hy b)
    choose x hx hx' using this
    refine ⟨fun z => x z.2 z.1, ?_, ?_⟩
    · simp only [SetLike.mem_coe, mem_grT_blockDiagonal]
      intro b; exact hx b
    · simp only [hp]
      refine ext_prj fun b => ?_
      rw [bd_mulVec]
      exact hx' b

end PurityBlockDiagonal
end DeRhamReciprocity.F.GaloisPurity
end
end
section

open scoped Matrix Kronecker
open Polynomial AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.F.GaloisPurity
namespace TensorBlockMatrix
variable {p : ℕ} [Fact p.Prime] {s : ℕ} (k : Fin s → ℕ)

def Tm (y : Fin s → Matrix (Fin 2) (Fin 2) (Ql p)) : Matrix (∀ t, Fin (k t + 1)) (∀ t, Fin (k t + 1)) (Ql p) :=
  fun u u' => ∏ t, symMat (k t) (y t) (u t) (u' t)

theorem symPowerTensor_mul (y y' : Fin s → Matrix (Fin 2) (Fin 2) (Ql p)) : Tm k y * Tm k y' = Tm k (y * y') := by
  ext u u''
  simp only [Tm, Matrix.mul_apply, ← Finset.prod_mul_distrib]
  rw [← Fintype.piFinset_univ]
  have hs := Finset.prod_univ_sum (fun t => (Finset.univ : Finset (Fin (k t + 1))))
    (fun t v => symMat (k t) (y t) (u t) v * symMat (k t) (y' t) v (u'' t))
  rw [← hs]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [Pi.mul_apply, PhiModuleTheory.G.SymmetricPowerMatrixProperties.symMat_mul, Matrix.mul_apply]

theorem symPowerTensor_one : Tm k (1 : Fin s → Matrix (Fin 2) (Fin 2) (Ql p)) = 1 := by
  ext u u'
  simp only [Tm, Pi.one_apply, PhiModuleTheory.G.SymmetricPowerMatrixProperties.symMat_one, Matrix.one_apply]
  rw [Finset.prod_boole]
  by_cases h : u = u'
  · subst h; simp
  · rw [if_neg h, if_neg]
    intro h'; exact h (funext fun t => h' t (Finset.mem_univ t))

def spl (t₀ : Fin s) : (∀ t, Fin (k t + 1)) ≃ Fin (k t₀ + 1) × ∀ t : {t // t ≠ t₀}, Fin (k t + 1) :=
  Equiv.piSplitAt t₀ fun t => Fin (k t + 1)

theorem Tm_eq_reindex_blockDiagonal (t₀ : Fin s) (y : Fin s → Matrix (Fin 2) (Fin 2) (Ql p)) (hy : ∀ t, t ≠ t₀ → y t = 1) :
    Tm k y = Matrix.reindex (spl k t₀).symm (spl k t₀).symm
      (Matrix.blockDiagonal fun _ : (∀ t : {t // t ≠ t₀}, Fin (k t + 1)) => symMat (k t₀) (y t₀)) := by
  ext u u'
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Tm,
    Fintype.prod_eq_mul_prod_subtype_ne _ t₀]
  simp only [spl, Equiv.piSplitAt_apply, Matrix.blockDiagonal_apply]
  have h1 : ∀ t : {t // t ≠ t₀}, symMat (k t) (y t) (u t) (u' t) = if u t = u' t then 1 else 0 := by
    intro t; rw [hy t t.2, PhiModuleTheory.G.SymmetricPowerMatrixProperties.symMat_one, Matrix.one_apply]
  simp only [h1]
  rw [Finset.prod_boole]
  split_ifs with ha hb hb
  · simp
  · exact absurd (funext fun t => ha t (Finset.mem_univ t)) hb
  · exact absurd (fun t _ => congrFun hb t) ha
  · simp

variable {I : Type} [Fintype I] [DecidableEq I] {m : ℕ}

def BlockSymPowerTensor (a : I → Ql p) (y : I → Fin s → Matrix (Fin 2) (Fin 2) (Ql p)) :
    Matrix ((∀ t, Fin (k t + 1)) × I) ((∀ t, Fin (k t + 1)) × I) (Ql p) :=
  Matrix.blockDiagonal fun i => a i • Tm k (y i)

def SymmetricPowerSumKronecker (a : I → Ql p) (y : I → Fin s → Matrix (Fin 2) (Fin 2) (Ql p)) (A : Matrix (Fin m) (Fin m) (Ql p)) :
    Matrix (((∀ t, Fin (k t + 1)) × I) × Fin m) (((∀ t, Fin (k t + 1)) × I) × Fin m) (Ql p) :=
  BlockSymPowerTensor k a y ⊗ₖ A

theorem Zm_mul_Zm (a a' : I → Ql p) (y y' : I → Fin s → Matrix (Fin 2) (Fin 2) (Ql p)) :
    BlockSymPowerTensor k a y * BlockSymPowerTensor k a' y' = BlockSymPowerTensor k (a * a') (y * y') := by
  rw [BlockSymPowerTensor, BlockSymPowerTensor, BlockSymPowerTensor, ← Matrix.blockDiagonal_mul]
  congr 1
  funext i
  rw [smul_mul_smul_comm, symPowerTensor_mul]; rfl

theorem Mk_mul (a a' : I → Ql p) (y y' : I → Fin s → Matrix (Fin 2) (Fin 2) (Ql p))
    (A A' : Matrix (Fin m) (Fin m) (Ql p)) : SymmetricPowerSumKronecker k a y A * SymmetricPowerSumKronecker k a' y' A' = SymmetricPowerSumKronecker k (a * a') (y * y') (A * A') := by
  rw [SymmetricPowerSumKronecker, SymmetricPowerSumKronecker, SymmetricPowerSumKronecker, ← Matrix.mul_kronecker_mul, Zm_mul_Zm]

def nE {D N : ℕ} (eZ : Fin D ≃ ∀ t, Fin (k t + 1)) (eB : Fin N ≃ I × Fin D) :
    Fin (N * m) ≃ ((∀ t, Fin (k t + 1)) × I) × Fin m :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (eB.trans ((Equiv.prodComm I (Fin D)).trans
    (Equiv.prodCongr eZ (Equiv.refl I)))) (Equiv.refl (Fin m)))

theorem symPowerSumTensorMatrix_eq_reindex {D N : ℕ} (eZ : Fin D ≃ ∀ t, Fin (k t + 1)) (eB : Fin N ≃ I × Fin D) (a : I → Ql p)
    (y : I → Fin s → Matrix (Fin 2) (Fin 2) (Ql p)) (A : Matrix (Fin m) (Fin m) (Ql p)) :
    symPowerSumTensorMatrix k eZ eB a y A = Matrix.reindex (nE k eZ eB).symm (nE k eZ eB).symm (SymmetricPowerSumKronecker k a y A) := by
  ext x x'
  simp only [symPowerSumTensorMatrix, SymmetricPowerSumKronecker, BlockSymPowerTensor, Tm, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    Matrix.kroneckerMap_apply, Matrix.blockDiagonal_apply, nE, Equiv.trans_apply, Equiv.prodCongr_apply,
    Equiv.prodComm_apply, Prod.map, Equiv.refl_apply, Prod.swap, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp_all

end TensorBlockMatrix
end DeRhamReciprocity.F.GaloisPurity
end
end
section

open scoped Matrix Kronecker
open Polynomial AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.F.GaloisPurity
namespace ScalarKroneckerWeights
variable {p : ℕ} [Fact p.Prime] {n J : Type} [Fintype n] [DecidableEq n] [Fintype J] [DecidableEq J]

theorem rpow_inj {q x y : ℝ} (hq : 1 < q) (h : q ^ x = q ^ y) : x = y := by
  rcases lt_trichotomy x y with hxy | hxy | hxy
  · exact absurd h (ne_of_lt ((Real.rpow_lt_rpow_left_iff hq).2 hxy))
  · exact hxy
  · exact absurd h (ne_of_gt ((Real.rpow_lt_rpow_left_iff hq).2 hxy))

theorem isPureOfWeight_smul_one (ι : Ql p ≃+* ℂ) (q a : ℝ) (c : Ql p) (hc : ‖ι c‖ ^ 2 = q ^ a) :
    IsPureOfWeight ι q a (c • (1 : Matrix n n (Ql p))) := by
  intro α hα
  rw [Matrix.smul_one_eq_diagonal, Matrix.charpoly_diagonal, IsRoot, eval_prod,
    Finset.prod_eq_zero_iff] at hα
  obtain ⟨i, -, hi⟩ := hα
  simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at hi
  rw [hi]; exact hc

theorem isPureOfWeight_zero_one (ι : Ql p ≃+* ℂ) (q : ℝ) : IsPureOfWeight ι q 0 (1 : Matrix n n (Ql p)) := by
  have := isPureOfWeight_smul_one (n := n) ι q 0 1 (by simp)
  rwa [one_smul] at this

theorem ge_one_ne (α : Ql p) (hα : α ≠ 1) :
    Module.End.maxGenEigenspace (Matrix.toLin' (1 : Matrix n n (Ql p))) α = ⊥ := by
  rw [eq_bot_iff]
  intro v hv
  obtain ⟨k, hk⟩ := (PurityReindex.mem_maxGenEigenspace_toLin_iff₂ _ α v).1 hv
  rw [show (1 : Matrix n n (Ql p)) - α • 1 = (1 - α) • 1 by rw [sub_smul, one_smul], _root_.smul_pow, one_pow,
    Matrix.smul_mulVec, Matrix.one_mulVec, smul_eq_zero] at hk
  rcases hk with hk | hk
  · exact absurd (sub_eq_zero.1 (pow_eq_zero_iff'.1 hk).1).symm hα
  · rw [hk]; exact Submodule.zero_mem _

theorem grT_one_eq_bot (ι : Ql p ≃+* ℂ) {q : ℝ} (hq : 1 < q) {r : ℝ} (hr : r ≠ 0) :
    grT ι q (1 : Matrix n n (Ql p)) r = ⊥ := by
  unfold grT
  refine le_antisymm (iSup₂_le fun α hα => ?_) bot_le
  have : α ≠ 1 := by
    rintro rfl
    rw [map_one, norm_one, one_pow, show (1 : ℝ) = q ^ (0 : ℝ) by simp] at hα
    exact hr (rpow_inj hq hα).symm
  rw [ge_one_ne α this]

theorem isMonodromyPureFintype_one (ι : Ql p ≃+* ℂ) {q : ℝ} (hq : 1 < q) : IsMonodromyPureFintype ι q 0 (1 : Matrix n n (Ql p)) 0 := by
  refine ⟨fun r hr => ⟨0, ?_⟩, fun j => ?_⟩
  · by_contra h
    exact hr (grT_one_eq_bot ι hq (by simpa using h))
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp only [pow_zero, Matrix.one_mulVec, Nat.cast_zero, sub_zero, add_zero]
    exact Set.bijOn_id _
  · have h1 : grT ι q (1 : Matrix n n (Ql p)) (0 - j) = ⊥ :=
      grT_one_eq_bot ι hq (by have : (0 : ℝ) < j := by exact_mod_cast hj
                              linarith)
    have h2 : grT ι q (1 : Matrix n n (Ql p)) (0 + j) = ⊥ :=
      grT_one_eq_bot ι hq (by have : (0 : ℝ) < j := by exact_mod_cast hj
                              linarith)
    rw [h1, h2, Submodule.bot_coe]
    refine ⟨fun v hv => ?_, fun v hv w hw _ => ?_, fun v hv => ⟨0, rfl, ?_⟩⟩
    · rw [Set.mem_singleton_iff] at hv ⊢; rw [hv]; exact Matrix.mulVec_zero _
    · rw [Set.mem_singleton_iff] at hv hw; rw [hv, hw]
    · rw [Set.mem_singleton_iff] at hv; rw [hv]; exact Matrix.mulVec_zero _

theorem isMonodromyPureFintype_shift (ι : Ql p ≃+* ℂ) (q c a : ℝ) {Φ Φ' Nm : Matrix n n (Ql p)}
    (hs : ∀ r, grT ι q Φ' (r + a) = grT ι q Φ r) (h : IsMonodromyPureFintype ι q c Φ Nm) : IsMonodromyPureFintype ι q (c + a) Φ' Nm := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun r hr => ?_, fun j => ?_⟩
  · have e := hs (r - a)
    rw [sub_add_cancel] at e
    rw [e] at hr
    obtain ⟨j, hj⟩ := h1 _ hr
    exact ⟨j, by linarith⟩
  · have e1 := hs (c - j)
    have e2 := hs (c + j)
    rw [show c - (j : ℝ) + a = c + a - j by ring] at e1
    rw [show c + (j : ℝ) + a = c + a + j by ring] at e2
    rw [e1, e2]
    exact h2 j

theorem lgT_one : lgT (1 : Matrix n n (Ql p)) = 0 := by
  unfold lgT
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [sub_self, zero_pow (Nat.succ_ne_zero j), smul_zero]

theorem kron_one_right {m : ℕ} (X : Matrix J J (Ql p)) :
    X ⊗ₖ (1 : Matrix (Fin m) (Fin m) (Ql p)) = Matrix.blockDiagonal fun _ : Fin m => X := by
  ext ⟨a, c⟩ ⟨b, d⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.blockDiagonal_apply]
  split_ifs <;> simp

theorem kron_one_left {m : ℕ} (A : Matrix (Fin m) (Fin m) (Ql p)) :
    (1 : Matrix J J (Ql p)) ⊗ₖ A = Matrix.reindex (Equiv.prodComm (Fin m) J) (Equiv.prodComm (Fin m) J)
      (Matrix.blockDiagonal fun _ : J => A) := by
  ext ⟨a, c⟩ ⟨b, d⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.blockDiagonal_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap]
  split_ifs <;> simp

theorem symMat_smul (k : ℕ) (z : Ql p) (x : Matrix (Fin 2) (Fin 2) (Ql p)) :
    symMat k (z • x) = symMat k x * (z ^ k • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) (Ql p))) := by
  rw [show z • x = x * (z • (1 : Matrix (Fin 2) (Fin 2) (Ql p))) by rw [Matrix.mul_smul, Matrix.mul_one],
    PhiModuleTheory.G.SymmetricPowerMatrixProperties.symMat_mul, DeRhamReciprocity.F.BlockFamilyCore.BlockPairIdentity.symMat_scal]

end ScalarKroneckerWeights
end DeRhamReciprocity.F.GaloisPurity
end
end

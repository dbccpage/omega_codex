import Mathlib
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriHecke.BruhatDecomposition
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriHecke.RelationsAndIntertwiners
import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.CocyclesAsFunctions
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.StarRingDefs
import Mathlib.Tactic.NoncommRing
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Defs
section

open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace RightCosetRepresentatives
section
variable {G : Type} [Group G]

def IsRep (H H' : Subgroup G) (S : Finset G) : Prop := (∀ s ∈ S, s ∈ H) ∧ ∀ g ∈ H, ∃! s, s ∈ S ∧ g * s⁻¹ ∈ H'

theorem isRep_ex (H H' : Subgroup G) (hle : H' ≤ H) [Finite (H ⧸ H'.subgroupOf H)] : ∃ S, IsRep H H' S := by
  have : Fintype (H ⧸ H'.subgroupOf H) := Fintype.ofFinite _
  refine ⟨Finset.univ.image fun c : H ⧸ H'.subgroupOf H => ((Quotient.out c : H) : G)⁻¹, ?_, ?_⟩
  · intro s hs
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hs
    exact H.inv_mem (Quotient.out c).2
  · intro g hg
    set c₀ : H ⧸ H'.subgroupOf H := QuotientGroup.mk (⟨g, hg⟩ : H)⁻¹ with hc₀
    refine ⟨((Quotient.out c₀ : H) : G)⁻¹, ⟨Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩, ?_⟩, ?_⟩
    · obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (H'.subgroupOf H) ((⟨g, hg⟩ : H)⁻¹)
      have e : ((Quotient.out c₀ : H) : G) = g⁻¹ * ((k : H) : G) := by
        have := congrArg Subtype.val hk
        rw [Subgroup.coe_mul, Subgroup.coe_inv] at this
        exact this
      rw [inv_inv, e, ← mul_assoc, mul_inv_cancel, one_mul]
      exact k.2
    · rintro s ⟨hs, hgs⟩
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hs
      have hc : c = c₀ := by
        rw [← QuotientGroup.out_eq' c, hc₀]
        refine (QuotientGroup.eq (s := H'.subgroupOf H)).2 ?_
        show (((Quotient.out c)⁻¹ * (⟨g, hg⟩ : H)⁻¹ : H) : G) ∈ H'
        have := H'.inv_mem hgs
        simpa [mul_inv_rev] using this
      rw [hc]
end

section
variable {G Z V : Type} [Group G] [MulAction G Z] [AddCommGroup V] {H H' : Subgroup G} {S : Finset G}

def repOf (hR : IsRep H H' S) (g : G) : G := if hg : g ∈ H then (hR.2 g hg).exists.choose else 1

theorem rep_spec (hR : IsRep H H' S) {g : G} (hg : g ∈ H) : repOf hR g ∈ S ∧ g * (repOf hR g)⁻¹ ∈ H' := by
  unfold repOf; rw [dif_pos hg]; exact (hR.2 g hg).exists.choose_spec

theorem rep_eq (hR : IsRep H H' S) {g s : G} (hg : g ∈ H) (hs : s ∈ S) (h : g * s⁻¹ ∈ H') : repOf hR g = s :=
  (hR.2 g hg).unique (rep_spec hR hg) ⟨hs, h⟩

theorem sum_inv (hR : IsRep H H' S) (f : Z → V) (hf : ∀ k ∈ H', ∀ y, f (k • y) = f y) {x : G} (hx : x ∈ H) (z : Z) :
    ∑ s ∈ S, f (s • x • z) = ∑ s ∈ S, f (s • z) := by
  have hS := hR.1
  refine Finset.sum_bij' (fun s _ => repOf hR (s * x)) (fun s _ => repOf hR (s * x⁻¹)) (fun s hs => (rep_spec hR (H.mul_mem (hS s hs) hx)).1)
    (fun s hs => (rep_spec hR (H.mul_mem (hS s hs) (H.inv_mem hx))).1) ?_ ?_ ?_
  · intro s hs
    have h₁ := rep_spec hR (H.mul_mem (hS s hs) hx)
    refine rep_eq hR (H.mul_mem (hS _ h₁.1) (H.inv_mem hx)) hs ?_
    have : repOf hR (s * x) * x⁻¹ * s⁻¹ = (s * x * (repOf hR (s * x))⁻¹)⁻¹ := by group
    rw [this]; exact H'.inv_mem h₁.2
  · intro s hs
    have h₁ := rep_spec hR (H.mul_mem (hS s hs) (H.inv_mem hx))
    refine rep_eq hR (H.mul_mem (hS _ h₁.1) hx) hs ?_
    have : repOf hR (s * x⁻¹) * x * s⁻¹ = (s * x⁻¹ * (repOf hR (s * x⁻¹))⁻¹)⁻¹ := by group
    rw [this]; exact H'.inv_mem h₁.2
  · intro s hs
    have h₁ := (rep_spec hR (H.mul_mem (hS s hs) hx)).2
    rw [← mul_smul, ← hf _ h₁ (repOf hR (s * x) • z), ← mul_smul, inv_mul_cancel_right]

theorem isRep_image [DecidableEq G] (hR : IsRep H H' S) (φ : G → G) (hφ : ∀ s ∈ S, φ s ∈ H ∧ φ s * s⁻¹ ∈ H') : IsRep H H' (S.image φ) := by
  refine ⟨fun t ht => ?_, fun g hg => ?_⟩
  · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ht; exact (hφ s hs).1
  · obtain ⟨s, ⟨hs, hgs⟩, hu⟩ := hR.2 g hg
    refine ⟨φ s, ⟨Finset.mem_image.2 ⟨s, hs, rfl⟩, ?_⟩, ?_⟩
    · have : g * (φ s)⁻¹ = g * s⁻¹ * (φ s * s⁻¹)⁻¹ := by group
      rw [this]; exact H'.mul_mem hgs (H'.inv_mem (hφ s hs).2)
    · rintro t ⟨ht, hgt⟩
      obtain ⟨s', hs', rfl⟩ := Finset.mem_image.1 ht
      have : g * s'⁻¹ = g * (φ s')⁻¹ * (φ s' * s'⁻¹) := by group
      rw [hu s' ⟨hs', by rw [this]; exact H'.mul_mem hgt (hφ s' hs').2⟩]

theorem card_pos (hR : IsRep H H' S) : 0 < S.card := by
  obtain ⟨s, ⟨hs, -⟩, -⟩ := hR.2 1 H.one_mem
  exact Finset.card_pos.2 ⟨s, hs⟩

theorem sum_const (hR : IsRep H H' S) (f : Z → V) (hf : ∀ k ∈ H, ∀ y, f (k • y) = f y) (z : Z) :
    ∑ s ∈ S, f (s • z) = S.card • f z := by
  rw [Finset.sum_congr rfl fun s hs => hf s (hR.1 s hs) z, Finset.sum_const]
end
end RightCosetRepresentatives
end IntegralDuality
end
end
section

noncomputable section
namespace IntegralDuality
namespace PermutationInversionInduction

variable {N : ℕ}

def invs (σ : Equiv.Perm (Fin N)) : Finset (Fin N × Fin N) :=
  Finset.univ.filter fun p => p.1 < p.2 ∧ σ p.2 < σ p.1

def adjacentTransposition₂ (j : ℕ) (h : j + 1 < N) : Equiv.Perm (Fin N) := Equiv.swap ⟨j, by omega⟩ ⟨j + 1, h⟩

theorem adjacentTransposition_val (j : ℕ) (h : j + 1 < N) (p : Fin N) :
    ((adjacentTransposition₂ j h p : Fin N) : ℕ) = if (p : ℕ) = j then j + 1 else if (p : ℕ) = j + 1 then j else p := by
  unfold adjacentTransposition₂
  rw [Equiv.swap_apply_def]
  split_ifs with h1 h2 h3 h4 h5 <;> simp_all [Fin.ext_iff] <;> omega

theorem adjacentTransposition_lt₂ (j : ℕ) (h : j + 1 < N) {p q : Fin N} (hpq : p < q) (hne : ¬ ((p : ℕ) = j ∧ (q : ℕ) = j + 1)) :
    adjacentTransposition₂ j h p < adjacentTransposition₂ j h q := by
  rw [Fin.lt_def, adjacentTransposition_val, adjacentTransposition_val]
  rw [Fin.lt_def] at hpq
  split_ifs <;> omega

theorem adjacentTransposition_mul_self (j : ℕ) (h : j + 1 < N) : adjacentTransposition₂ j h * adjacentTransposition₂ j h = 1 := Equiv.swap_mul_self _ _

theorem card_invs_mul_adjacentTransposition_lt {σ : Equiv.Perm (Fin N)} (j : ℕ) (h : j + 1 < N) (hd : σ ⟨j + 1, h⟩ < σ ⟨j, by omega⟩) :
    (invs (σ * adjacentTransposition₂ j h)).card < (invs σ).card := by
  have hj : (⟨(⟨j, by omega⟩ : Fin N), ⟨j + 1, h⟩⟩ : Fin N × Fin N) ∈ invs σ := by
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Fin.mk_lt_mk.2 (Nat.lt_succ_self j), hd⟩
  refine lt_of_le_of_lt (b := ((invs σ).erase ⟨⟨j, by omega⟩, ⟨j + 1, h⟩⟩).card) ?_
    (Finset.card_erase_lt_of_mem hj)
  refine Finset.card_le_card_of_injOn (fun p => (adjacentTransposition₂ j h p.1, adjacentTransposition₂ j h p.2)) ?_ ?_
  · intro p hp
    have hp := (Finset.mem_filter.1 (Finset.mem_coe.1 hp)).2
    simp only [Equiv.Perm.coe_mul, Function.comp_apply] at hp
    have hne : ¬ ((p.1 : ℕ) = j ∧ (p.2 : ℕ) = j + 1) := by
      rintro ⟨e1, e2⟩
      have a1 : adjacentTransposition₂ j h p.1 = ⟨j + 1, h⟩ := Fin.ext (by rw [adjacentTransposition_val]; simp [e1])
      have a2 : adjacentTransposition₂ j h p.2 = ⟨j, by omega⟩ := Fin.ext (by rw [adjacentTransposition_val]; simp [e2])
      rw [a1, a2] at hp
      exact lt_asymm hp.2 hd
    refine Finset.mem_coe.2 (Finset.mem_erase.2 ⟨fun e => ?_,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, adjacentTransposition_lt₂ j h hp.1 hne, hp.2⟩⟩)
    have e1 := congrArg (fun x => ((x.1 : Fin N) : ℕ)) e
    have e2 := congrArg (fun x => ((x.2 : Fin N) : ℕ)) e
    simp only [adjacentTransposition_val] at e1 e2
    have := Fin.lt_def.1 hp.1
    split_ifs at e1 e2 <;> omega
  · intro p _ q _ e
    simp only [Prod.mk.injEq] at e
    exact Prod.ext ((adjacentTransposition₂ j h).injective e.1) ((adjacentTransposition₂ j h).injective e.2)

theorem exists_desc {σ : Equiv.Perm (Fin N)} (hσ : σ ≠ 1) :
    ∃ j, ∃ h : j + 1 < N, σ ⟨j + 1, h⟩ < σ ⟨j, by omega⟩ := by
  by_contra hn
  push Not at hn
  apply hσ
  cases N with
  | zero => exact Subsingleton.elim _ _
  | succ n =>
    have hm : StrictMono σ := by
      refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
      have h1 := hn i (by omega)
      have e1 : (⟨(i : ℕ), by omega⟩ : Fin (n + 1)) = Fin.castSucc i := rfl
      have e2 : (⟨(i : ℕ) + 1, by omega⟩ : Fin (n + 1)) = i.succ := rfl
      rw [e1, e2] at h1
      exact lt_of_le_of_ne h1 fun e => by
        have := σ.injective e
        exact absurd (congrArg Fin.val this) (by simp)
    exact Equiv.ext fun x => congrFun hm.eq_id x

theorem perm_ind (P : Equiv.Perm (Fin N) → Prop) (h1 : P 1)
    (hs : ∀ σ j (h : j + 1 < N), σ ⟨j, by omega⟩ < σ ⟨j + 1, h⟩ → P σ → P (σ * adjacentTransposition₂ j h)) :
    ∀ σ, P σ := by
  intro σ
  induction hk : (invs σ).card using Nat.strong_induction_on generalizing σ with
  | _ k ih =>
  by_cases hσ : σ = 1
  · rw [hσ]; exact h1
  obtain ⟨j, h, hd⟩ := exists_desc hσ
  have hP := ih _ (hk ▸ card_invs_mul_adjacentTransposition_lt j h hd) (σ * adjacentTransposition₂ j h) rfl
  have e : σ * adjacentTransposition₂ j h * adjacentTransposition₂ j h = σ := by rw [mul_assoc, adjacentTransposition_mul_self, mul_one]
  have asc : (σ * adjacentTransposition₂ j h) ⟨j, by omega⟩ < (σ * adjacentTransposition₂ j h) ⟨j + 1, h⟩ := by
    have a1 : adjacentTransposition₂ j h ⟨j, by omega⟩ = ⟨j + 1, h⟩ := Equiv.swap_apply_left _ _
    have a2 : adjacentTransposition₂ j h ⟨j + 1, h⟩ = ⟨j, by omega⟩ := Equiv.swap_apply_right _ _
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, a1, a2]
    exact hd
  have := hs _ j h asc hP
  rwa [e] at this

end PermutationInversionInduction
end IntegralDuality
end
end
section

open scoped Classical NumberField Matrix
open IsDedekindDomain Matrix
open TameTaylorWilesSystems (Fv Gv IwahoriSubgroup₃ Kx)
set_option linter.unusedSimpArgs false

noncomputable section
namespace IntegralDuality
namespace IwahoriAscentProduct
open TameTaylorWilesSystems.ParahoricHeckeTheory NormFunctor.ParahoricBruhatDecomposition
open NormFunctor (permutationElement₂)

variable {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)} {a : ℕ}

theorem iwahori_factorisation_of_not_mem_iwahori {j0 j1 : Fin a} (hj : j1.val = j0.val + 1) {p : Gv v a} (hp : p ∈ TameTaylorWilesSystems.Par v (simpleTranspositionBlocks j0))
    (hn : p ∉ IwahoriSubgroup₃ v a) : ∃ t : Fv v, Valued.v t ≤ 1 ∧ ∃ hc : (Pi.single j0 t : Fin a → Fv v) j1 = 0,
      (permutationElement₂ v (Equiv.swap j0 j1))⁻¹ * ((uL (Pi.single j0 t) j1 hc 1)⁻¹ * p) ∈ IwahoriSubgroup₃ v a := by
  have j01 : j0 ≠ j1 := fun h => by rw [h] at hj; omega
  have hpP := hp
  rw [par_eq] at hp
  have hp' := mem_Pb'.1 hp
  have hbad : ¬ Valued.v (p.val j1 j0) < 1 := by
    intro hlt; apply hn; rw [iwahori_eq_blockParahoric, mem_Pb']
    refine ⟨hp'.1, fun i k hik => ?_⟩
    by_cases e : i = j1 ∧ k = j0
    · obtain ⟨rfl, rfl⟩ := e; exact hlt
    · have : ¬ (i.val = j1.val ∧ k.val = j0.val) := fun h => e ⟨Fin.ext h.1, Fin.ext h.2⟩
      exact hp'.2 i k (by simp only [simpleTranspositionBlocks]; split_ifs <;> omega)
  have h1 : Valued.v (p.val j1 j0) = 1 := le_antisymm (hp'.1 j1 j0).1 (not_lt.1 hbad)
  have hne : p.val j1 j0 ≠ 0 := fun h => by rw [h, map_zero] at h1; exact zero_ne_one h1
  set t := p.val j0 j0 / p.val j1 j0 with ht_def
  have ht : Valued.v t ≤ 1 := valuation_div_le_one hne (by rw [h1]; exact (hp'.1 j0 j0).1)
  set cv : Fin a → Fv v := Pi.single j0 t with hcv
  have hc : cv j1 = 0 := by rw [hcv, Pi.single_apply, if_neg j01.symm]
  have hcv0 : ∀ i, i ≠ j0 → cv i = 0 := fun i h => by rw [hcv, Pi.single_apply, if_neg h]
  have hcI : uL cv j1 hc 1 ∈ IwahoriSubgroup₃ v a := by
    rw [iwahori_eq_blockParahoric]
    refine rowOperation_mem_iwahori cv j1 hc (fun i => ?_) (fun i hi => ?_) 1 (map_one _)
    · by_cases e : i = j0
      · subst e; rw [hcv, Pi.single_eq_same]; exact ht
      · rw [hcv0 i e]; simp
    · rw [hcv0 i (fun e => by rw [e] at hi; exact absurd hi (by rw [Fin.lt_def]; omega))]; simp
  refine ⟨t, ht, hc, ?_⟩
  set g := (permutationElement₂ v (Equiv.swap j0 j1))⁻¹ * ((uL cv j1 hc 1)⁻¹ * p) with hg
  have hgP : g ∈ ParahoricUnitGroup (Valued.v : Valuation (Fv v) _) (simpleTranspositionBlocks j0) := by
    have := (TameTaylorWilesSystems.Par v (simpleTranspositionBlocks j0)).mul_mem ((TameTaylorWilesSystems.Par v (simpleTranspositionBlocks j0)).inv_mem (swap_mem hj))
      ((TameTaylorWilesSystems.Par v (simpleTranspositionBlocks j0)).mul_mem ((TameTaylorWilesSystems.Par v (simpleTranspositionBlocks j0)).inv_mem (iwahori_le_parahoric_simpleTransposition j0 hcI)) hpP)
    rwa [par_eq] at this
  have hent : ∀ i k, g.val i k = p.val (Equiv.swap j0 j1 i) k - cv (Equiv.swap j0 j1 i) * p.val j1 k := by
    intro i k
    rw [hg, inv_prm_swap_eq_pw hj, uL_inv_eq_uL_neg, Units.val_mul, Matrix.mul_apply]
    simp only [permGL_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [Units.val_mul, uL_neg_one_mul_apply]
  rw [iwahori_eq_blockParahoric, mem_parahoricUnitGroup]
  refine ⟨⟨hgP.1.1, fun i k hik => ?_⟩, hgP.2⟩
  simp only at hik
  rw [hent]
  by_cases hi1 : i = j1
  · subst hi1
    rw [Equiv.swap_apply_right, hcv, Pi.single_eq_same]
    by_cases hk : k = j0
    · subst hk; rw [ht_def, dc2 hne, map_zero]; exact zero_lt_one
    · have hk' : k.val < j0.val := by
        have : k.val ≠ j0.val := fun h => hk (Fin.ext h)
        omega
      refine sub_small (hp'.2 _ _ (by simp only [simpleTranspositionBlocks]; split_ifs <;> omega)) ?_
      rw [map_mul]
      exact mul_lt_r ht (hp'.2 _ _ (by simp only [simpleTranspositionBlocks]; split_ifs <;> omega))
  · by_cases hi0 : i = j0
    · subst hi0
      rw [Equiv.swap_apply_left, hc, zero_mul, sub_zero]
      exact hp'.2 _ _ (by simp only [simpleTranspositionBlocks]; split_ifs <;> omega)
    · rw [Equiv.swap_apply_of_ne_of_ne hi0 hi1, hcv0 i hi0, zero_mul, sub_zero]
      have a0 : i.val ≠ j0.val := fun h => hi0 (Fin.ext h)
      have a1 : i.val ≠ j1.val := fun h => hi1 (Fin.ext h)
      exact hp'.2 _ _ (by simp only [simpleTranspositionBlocks]; split_ifs <;> omega)

theorem pw_mul_val_apply (τ : Equiv.Perm (Fin a)) (M : Gv v a) (i k : Fin a) :
    (pw τ * M).val i k = M.val (τ i) k := by
  rw [Units.val_mul, Matrix.mul_apply]
  simp only [permGL_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem mul_permMatrix_apply₇ (τ : Equiv.Perm (Fin a)) (M : Gv v a) (i k : Fin a) :
    (M * pw τ).val i k = M.val i (τ.symm k) := by
  rw [Units.val_mul, Matrix.mul_apply]
  have e : ∀ l, (pw τ : Gv v a).val l k = if l = τ.symm k then 1 else 0 := fun l => by
    rw [permGL_apply]; congr 1; exact propext ⟨fun h => by rw [← h]; simp, fun h => by rw [h]; simp⟩
  simp only [e, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem prm_conj_uL (σ : Equiv.Perm (Fin a)) (cv : Fin a → Fv v) (j1 : Fin a) (hc : cv j1 = 0) :
    permutationElement₂ v σ * uL cv j1 hc 1 * (permutationElement₂ v σ)⁻¹ =
      uL (fun i => cv (σ.symm i)) (σ j1) (by simpa using hc) 1 := by
  apply Units.ext; ext i k
  rw [permutationElement_eq_permMatrix_inv, ← permGL_inv, inv_inv, mul_permMatrix_apply₇, pw_mul_val_apply, uL_apply, uL_apply]
  have e1 : σ⁻¹ i = σ.symm i := rfl
  rw [e1]
  simp only [Equiv.symm_apply_eq, Equiv.apply_symm_apply]

theorem ascProd {j0 j1 : Fin a} (hj : j1.val = j0.val + 1) {σ : Equiv.Perm (Fin a)} (hσ : σ j0 < σ j1)
    {g : Gv v a} (hg : g ∈ IwahoriSubgroup₃ v a) : ∃ b ∈ IwahoriSubgroup₃ v a, ∃ b' ∈ IwahoriSubgroup₃ v a,
      permutationElement₂ v σ * g * permutationElement₂ v (Equiv.swap j0 j1) = b * permutationElement₂ v (σ * Equiv.swap j0 j1) * b' := by
  have j01 : j0 ≠ j1 := fun h => by rw [h] at hj; omega
  set s := permutationElement₂ v (Equiv.swap j0 j1) with hs
  have hpP : g * s ∈ TameTaylorWilesSystems.Par v (simpleTranspositionBlocks j0) := (TameTaylorWilesSystems.Par v (simpleTranspositionBlocks j0)).mul_mem (iwahori_le_parahoric_simpleTransposition j0 hg) (swap_mem hj)
  have hpn : g * s ∉ IwahoriSubgroup₃ v a := fun h => permutationElement_swap_notMem_iwahori hj (by
    have := (IwahoriSubgroup₃ v a).mul_mem ((IwahoriSubgroup₃ v a).inv_mem hg) h
    rwa [← mul_assoc, inv_mul_cancel, one_mul] at this)
  obtain ⟨t, ht, hc, hI⟩ := iwahori_factorisation_of_not_mem_iwahori hj hpP hpn
  set c := uL (Pi.single j0 t) j1 hc 1 with hcdef
  refine ⟨permutationElement₂ v σ * c * (permutationElement₂ v σ)⁻¹, ?_, s⁻¹ * (c⁻¹ * (g * s)), hI, ?_⟩
  · rw [hcdef, prm_conj_uL, iwahori_eq_blockParahoric]
    refine rowOperation_mem_iwahori _ _ _ (fun i => ?_) (fun i hi => ?_) 1 (map_one _)
    · simp only [Pi.single_apply]; split_ifs <;> simp [ht]
    · have : σ.symm i ≠ j0 := fun e => by
        rw [← e, Equiv.apply_symm_apply] at hσ
        exact lt_asymm hσ hi
      simp [Pi.single_apply, this]
  · rw [permutationElement_mul₂, ← hs]; group

end IwahoriAscentProduct
end IntegralDuality
end
end
section

set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality
namespace ElementarySymmetricMembership
open EichlerShimuraIwahori.IwahoriHeckeStatements

section ring
variable {Ω : Type} [Ring Ω] [Algebra ℚ Ω]

theorem comm_of_inv {x y y' : Ω} (h : x * y = y * x) (h1 : y * y' = 1) (h2 : y' * y = 1) : x * y' = y' * x := by
  have := (Commute.units_inv_right (u := (⟨y, y', h1, h2⟩ : Ωˣ)) h)
  exact this

theorem mul_mul_eq_smul_add_smul_of_hecke_relation (q : ℚ) {T a b c a' b' : Ω} (ha : a * a' = 1) (ha' : a' * a = 1) (hb : b * b' = 1) (hb' : b' * b = 1)
    (hac : a * c = c * a) (hbc : b * c = c * b) (hTb : T * b = b * T)
    (rel : a * (T * a) + a * a = q • (a * a) + q • (b * c * T)) :
    T * (a * b') = q • (c * a' * T) + (q - 1) • (a * b') := by
  have hTb2 : T * b' = b' * T := comm_of_inv hTb hb hb'
  have hcb2 : c * b' = b' * c := comm_of_inv hbc.symm hb hb'
  have hca2 : c * a' = a' * c := comm_of_inv hac.symm ha ha'
  have e0 : T * (a * b') = a' * (a * (T * a)) * b' := by
    simp only [mul_assoc]; rw [← mul_assoc a' a, ha', one_mul]
  have e1 : a * (T * a) = q • (a * a) + q • (b * c * T) - a * a := eq_sub_of_add_eq rel
  have h1 : a' * (a * a) * b' = a * b' := by rw [← mul_assoc a' a a, ha', one_mul]
  have h2 : a' * (b * c * T) * b' = c * a' * T := by
    simp only [mul_assoc]
    rw [hTb2, ← mul_assoc c b', hcb2]
    simp only [mul_assoc]
    rw [← mul_assoc b b', hb, one_mul, ← mul_assoc, ← hca2, mul_assoc]
  rw [e0, e1]
  simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, h1, h2]
  module

theorem mul_eq_sub_smul_of_quadratic_relation {q : ℚ} (hq : q ≠ 0) {T θ θ' : Ω} (quad : T * T = (q - 1) • T + q • 1)
    (h : T * θ = θ' * T + (q - 1) • θ) : T * θ' = θ * T - (q - 1) • θ := by
  have hP : T * T - (q - 1) • T = q • 1 := by rw [quad]; abel
  have h' : θ' * T = T * θ - (q - 1) • θ := by rw [h]; abel
  have k1 : T * θ' * T = q • θ := by
    rw [mul_assoc, h', mul_sub, mul_smul_comm, ← mul_assoc, ← smul_mul_assoc, ← sub_mul, hP, smul_mul_assoc, one_mul]
  have k2 : q • (T * θ') = q • (θ * T - (q - 1) • θ) := by
    calc q • (T * θ') = T * θ' * (q • 1) := by rw [mul_smul_comm, mul_one]
      _ = (T * θ' * T) * T - (q - 1) • (T * θ' * T) := by
          rw [← hP, mul_sub, mul_smul_comm, ← mul_assoc]
      _ = q • (θ * T - (q - 1) • θ) := by
          rw [k1, smul_mul_assoc, smul_sub, smul_comm q (q - 1)]
  exact smul_right_injective Ω hq k2

theorem alg_add {q : ℚ} (hq : q ≠ 0) {T θ θ' : Ω} (quad : T * T = (q - 1) • T + q • 1)
    (h : T * θ = θ' * T + (q - 1) • θ) : T * (θ + θ') = (θ + θ') * T := by
  rw [mul_add, h, mul_eq_sub_smul_of_quadratic_relation hq quad h, add_mul]; abel

theorem alg_mul {q : ℚ} (hq : q ≠ 0) {T θ θ' : Ω} (quad : T * T = (q - 1) • T + q • 1)
    (h : T * θ = θ' * T + (q - 1) • θ) (hc : θ * θ' = θ' * θ) : T * (θ * θ') = θ * θ' * T := by
  rw [← mul_assoc, h, add_mul, mul_assoc, mul_eq_sub_smul_of_quadratic_relation hq quad h, mul_sub, ← mul_assoc, smul_mul_assoc, mul_smul_comm,
    hc]
  abel
end ring

theorem comm_inv {Ω : Type} [MonoidWithZero Ω] {a b : Ω} (hb : IsUnit b) (h : Commute a b) :
    Commute a (Ring.inverse b) := by
  rw [← hb.unit_spec, Ring.inverse_unit]
  rw [← hb.unit_spec] at h
  exact h.units_inv_right

section rep
variable {K : Type} [Field K] (L : DiscretelyValuedFieldData K) {m : ℕ} {M : Type} [AddCommGroup M] [Module ℚ M]
  (R : HeckeRingModule (iwahoriSubgroup L m) ℚ M)

theorem good_ind (g : GL (Fin m) K) : GoodK (iwahoriSubgroup L m) (doubleCosetIndicator₃ (A := ℚ) (iwahoriSubgroup L m) g) := by
  refine ⟨fun a ha b hb x => ?_, {g}, fun x hx => ?_⟩
  · simp only [doubleCosetIndicator₃]
    congr 1
    apply propext
    constructor
    · rintro ⟨a', ha', b', hb', e⟩
      exact ⟨a⁻¹ * a', (iwahoriSubgroup L m).mul_mem ((iwahoriSubgroup L m).inv_mem ha) ha', b' * b⁻¹,
        (iwahoriSubgroup L m).mul_mem hb' ((iwahoriSubgroup L m).inv_mem hb), by
        rw [show x = a⁻¹ * (a * x * b) * b⁻¹ by group, e]; group⟩
    · rintro ⟨a', ha', b', hb', e⟩
      exact ⟨a * a', (iwahoriSubgroup L m).mul_mem ha ha', b' * b, (iwahoriSubgroup L m).mul_mem hb' hb, by rw [e]; group⟩
  · have : ∃ a ∈ iwahoriSubgroup L m, ∃ b ∈ iwahoriSubgroup L m, x = a * g * b := by
      by_contra h; exact hx (by rw [doubleCosetIndicator₃, if_neg h])
    obtain ⟨a, ha, b, hb, e⟩ := this
    exact ⟨g, Finset.mem_singleton_self _, a, ha, b, hb, e⟩

theorem good_smul {f : GL (Fin m) K → ℚ} (c : ℚ) (hf : GoodK (iwahoriSubgroup L m) f) : GoodK (iwahoriSubgroup L m) (c • f) := by
  obtain ⟨h1, S, hS⟩ := hf
  refine ⟨fun a ha b hb x => by simp [h1 a ha b hb x], S, fun x hx => hS x fun h => hx (by simp [h])⟩

theorem q_unit : IsUnit (L.q : ℚ) := by
  obtain ⟨r, ⟨hr, -⟩, -⟩ := L.rep_uniq 0 L.O.zero_mem
  refine isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 ?_)
  rw [← L.rep_card]
  exact Finset.card_ne_zero.2 ⟨r, hr⟩

variable {L}

theorem rho_indK_iwahori_mul (g h : GL (Fin m) K) : R.rho (cosetKernelConvolution₂ (iwahoriSubgroup L m) (doubleCosetIndicator₃ (iwahoriSubgroup L m) g) (doubleCosetIndicator₃ (iwahoriSubgroup L m) h)) =
    R.rho (doubleCosetIndicator₃ (iwahoriSubgroup L m) g) * R.rho (doubleCosetIndicator₃ (iwahoriSubgroup L m) h) := R.mul _ _ (good_ind L g) (good_ind L h)

theorem rel3 (hF : IwahoriHeckeKernelRelations) (i : ℕ) (hi : i + 1 < m) :
    iwahoriOperatorU₂ L R (i + 1) * (simpleReflectionHeckeOperator L R i * iwahoriOperatorU₂ L R (i + 1)) + iwahoriOperatorU₂ L R (i + 1) * iwahoriOperatorU₂ L R (i + 1) =
      (L.q : ℚ) • (iwahoriOperatorU₂ L R (i + 1) * iwahoriOperatorU₂ L R (i + 1)) +
        (L.q : ℚ) • (iwahoriOperatorU₂ L R i * iwahoriOperatorU₂ L R (i + 1 + 1) * simpleReflectionHeckeOperator L R i) := by
  have hh := hF K L m ℚ
  dsimp only at hh
  obtain ⟨h1, h2, -, h4⟩ := hh
  have e0 := (h4 i hi).2.2
  rw [← h2 i (i + 2)] at e0
  have e := congrArg R.rho e0
  have gi := good_ind L (m := m)
  rw [R.add _ _ (h1 _ _ (gi _) (h1 _ _ (gi _) (gi _))) (h1 _ _ (gi _) (gi _)),
    R.add _ _ (good_smul L _ (h1 _ _ (gi _) (gi _))) (good_smul L _ (h1 _ _ (h1 _ _ (gi _) (gi _)) (gi _))),
    R.smul _ _ (h1 _ _ (gi _) (gi _)), R.smul _ _ (h1 _ _ (h1 _ _ (gi _) (gi _)) (gi _)),
    R.mul _ _ (gi _) (h1 _ _ (gi _) (gi _)), R.mul _ _ (h1 _ _ (gi _) (gi _)) (gi _),
    rho_indK_iwahori_mul, rho_indK_iwahori_mul, rho_indK_iwahori_mul] at e
  simpa [iwahoriOperatorU₂, simpleReflectionHeckeOperator, mul_assoc] using e

theorem commute_iwahoriT_iwahoriU (hF : IwahoriHeckeKernelRelations) (i : ℕ) (hi : i + 1 < m) (j : ℕ) (hj : j ≠ i + 1) :
    Commute (simpleReflectionHeckeOperator L R i) (iwahoriOperatorU₂ L R j) := by
  have hh := hF K L m ℚ
  dsimp only at hh
  have e := congrArg R.rho ((hh.2.2.2 i hi).2.1 j hj)
  rw [rho_indK_iwahori_mul, rho_indK_iwahori_mul] at e
  exact e

theorem th_rel (hF : IwahoriHeckeKernelRelations) (hT : IwahoriHeckeIntertwinerRelations) (i : ℕ) (hi : i + 1 < m) :
    simpleReflectionHeckeOperator L R i * thM L R i = thM L R (i + 1) * simpleReflectionHeckeOperator L R i + ((L.q : ℚ) - 1) • thM L R i := by
  obtain ⟨hu, hc, -⟩ := hT K L m ℚ M R (q_unit L)
  have key := mul_mul_eq_smul_add_smul_of_hecke_relation (L.q : ℚ) (T := simpleReflectionHeckeOperator L R i) (a := iwahoriOperatorU₂ L R (i + 1)) (b := iwahoriOperatorU₂ L R i)
    (c := iwahoriOperatorU₂ L R (i + 1 + 1)) (a' := Ring.inverse (iwahoriOperatorU₂ L R (i + 1))) (b' := Ring.inverse (iwahoriOperatorU₂ L R i))
    (Ring.mul_inverse_cancel _ (hu _)) (Ring.inverse_mul_cancel _ (hu _)) (Ring.mul_inverse_cancel _ (hu _))
    (Ring.inverse_mul_cancel _ (hu _)) (hc _ _).eq (hc _ _).eq (commute_iwahoriT_iwahoriU R hF i hi i (by omega)).eq (rel3 R hF i hi)
  unfold thM
  rw [mul_smul_comm, key, smul_mul_assoc, pow_succ]
  module

theorem th_comm (hT : IwahoriHeckeIntertwinerRelations) (j k : ℕ) : Commute (thM L R j) (thM L R k) := by
  obtain ⟨hu, hc, -⟩ := hT K L m ℚ M R (q_unit L)
  have h1 : ∀ a b, Commute (iwahoriOperatorU₂ L R a) (Ring.inverse (iwahoriOperatorU₂ L R b)) := fun a b => comm_inv (hu b) (hc a b)
  have h2 : ∀ a b, Commute (Ring.inverse (iwahoriOperatorU₂ L R a)) (Ring.inverse (iwahoriOperatorU₂ L R b)) :=
    fun a b => comm_inv (hu b) (h1 b a).symm
  unfold thM
  refine ((Commute.mul_right ?_ ?_).smul_right _).smul_left _
  · exact Commute.mul_left (hc _ _) (h1 _ _).symm
  · exact Commute.mul_left (h1 _ _) (h2 _ _)

theorem T_comm_th (hF : IwahoriHeckeKernelRelations) (hT : IwahoriHeckeIntertwinerRelations) (i : ℕ) (hi : i + 1 < m) (j : ℕ) (hj : j ≠ i) (hj' : j ≠ i + 1) :
    Commute (simpleReflectionHeckeOperator L R i) (thM L R j) := by
  obtain ⟨hu, -, -⟩ := hT K L m ℚ M R (q_unit L)
  unfold thM
  refine Commute.smul_right (Commute.mul_right (commute_iwahoriT_iwahoriU R hF i hi _ (by omega)) ?_) _
  exact comm_inv (hu _) (commute_iwahoriT_iwahoriU R hF i hi _ hj')

theorem T_comm_add (hF : IwahoriHeckeKernelRelations) (hT : IwahoriHeckeIntertwinerRelations) (i : ℕ) (hi : i + 1 < m) :
    Commute (simpleReflectionHeckeOperator L R i) (thM L R i + thM L R (i + 1)) := by
  have quad := ((hT K L m ℚ M R (q_unit L)).2.2 i hi).1
  exact alg_add (q_unit L).ne_zero quad (th_rel R hF hT i hi)

theorem T_comm_mul (hF : IwahoriHeckeKernelRelations) (hT : IwahoriHeckeIntertwinerRelations) (i : ℕ) (hi : i + 1 < m) :
    Commute (simpleReflectionHeckeOperator L R i) (thM L R i * thM L R (i + 1)) := by
  have quad := ((hT K L m ℚ M R (q_unit L)).2.2 i hi).1
  exact alg_mul (q_unit L).ne_zero quad (th_rel R hF hT i hi) (th_comm R hT _ _).eq
end rep

section poly
open MvPolynomial

variable {σ : Type} [DecidableEq σ]

def esymmOfFinset (s : Finset σ) (n : ℕ) : MvPolynomial σ ℚ := ∑ t ∈ s.powersetCard n, ∏ j ∈ t, X j

theorem esymmOfFinset_zero (s : Finset σ) : esymmOfFinset s 0 = 1 := by simp [esymmOfFinset]

theorem esymmOfFinset_insert {s : Finset σ} {x : σ} (hx : x ∉ s) (n : ℕ) :
    esymmOfFinset (insert x s) (n + 1) = esymmOfFinset s (n + 1) + X x * esymmOfFinset s n := by
  unfold esymmOfFinset
  rw [Finset.powersetCard_succ_insert hx, Finset.sum_union, Finset.sum_image, Finset.mul_sum]
  · congr 1
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [Finset.prod_insert]
    exact fun h => hx ((Finset.mem_powersetCard.1 ht).1 h)
  · intro t ht u hu e
    have ht' := (Finset.mem_powersetCard.1 (Finset.mem_coe.1 ht)).1
    have hu' := (Finset.mem_powersetCard.1 (Finset.mem_coe.1 hu)).1
    rw [← Finset.erase_insert (fun h => hx (ht' h)), ← Finset.erase_insert (fun h => hx (hu' h))]
    exact congrArg (fun w => Finset.erase w x) e
  · rw [Finset.disjoint_left]
    intro t ht ht2
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 ht2
    exact hx ((Finset.mem_powersetCard.1 ht).1 (Finset.mem_insert_self x u))

def gens (a b : σ) : Set (MvPolynomial σ ℚ) :=
  {p | ∃ j, j ≠ a ∧ j ≠ b ∧ p = X j} ∪ {X a * X b, X a + X b}

theorem esymmOfFinset_other (a b : σ) (s : Finset σ) (hs : ∀ j ∈ s, j ≠ a ∧ j ≠ b) :
    ∀ n, esymmOfFinset s n ∈ Algebra.adjoin ℚ (gens a b) := by
  induction s using Finset.induction_on with
  | empty =>
    intro n
    cases n with
    | zero => rw [esymmOfFinset_zero]; exact Subalgebra.one_mem _
    | succ n => rw [esymmOfFinset, Finset.powersetCard_eq_empty.2 (by simp), Finset.sum_empty]; exact zero_mem _
  | insert x s hx ih =>
    have ih' := ih fun j hj => hs j (Finset.mem_insert_of_mem hj)
    intro n
    cases n with
    | zero => rw [esymmOfFinset_zero]; exact Subalgebra.one_mem _
    | succ n =>
      rw [esymmOfFinset_insert hx]
      refine add_mem (ih' _) (mul_mem (Algebra.subset_adjoin ?_) (ih' _))
      have := hs x (Finset.mem_insert_self x s)
      exact Or.inl ⟨x, this.1, this.2, rfl⟩

theorem esymmOfFinset_pair (a b : σ) (hab : a ≠ b) (s : Finset σ) (hs : ∀ j ∈ s, j ≠ a ∧ j ≠ b) :
    ∀ n, esymmOfFinset (insert a (insert b s)) n ∈ Algebra.adjoin ℚ (gens a b) := by
  have hb : b ∉ s := fun h => (hs b h).2 rfl
  have ha : a ∉ insert b s := by
    rw [Finset.mem_insert]; rintro (h | h); exact hab h; exact (hs a h).1 rfl
  have o := esymmOfFinset_other a b s hs
  have gab : X a * X b ∈ Algebra.adjoin ℚ (gens a b) := Algebra.subset_adjoin (Or.inr (Or.inl rfl))
  have gpl : X a + X b ∈ Algebra.adjoin ℚ (gens a b) := Algebra.subset_adjoin (Or.inr (Or.inr rfl))
  intro n
  rcases n with _ | _ | n
  · rw [esymmOfFinset_zero]; exact Subalgebra.one_mem _
  · rw [esymmOfFinset_insert ha, esymmOfFinset_insert hb]; simp only [esymmOfFinset_zero]
    have e : esymmOfFinset s (0 + 1) + X b * 1 + X a * 1 = esymmOfFinset s (0 + 1) + (X a + X b) := by ring
    rw [e]
    exact add_mem (o _) gpl
  · rw [esymmOfFinset_insert ha, esymmOfFinset_insert hb, esymmOfFinset_insert hb]
    have e : esymmOfFinset s (n + 1 + 1) + X b * esymmOfFinset s (n + 1) + X a * (esymmOfFinset s (n + 1) + X b * esymmOfFinset s n) =
        esymmOfFinset s (n + 1 + 1) + (X a + X b) * esymmOfFinset s (n + 1) + (X a * X b) * esymmOfFinset s n := by ring
    rw [e]
    exact add_mem (add_mem (o _) (mul_mem gpl (o _))) (mul_mem gab (o _))

theorem esymm_mem [Fintype σ] (a b : σ) (hab : a ≠ b) (n : ℕ) :
    esymm σ ℚ n ∈ Algebra.adjoin ℚ (gens a b) := by
  have e : (Finset.univ : Finset σ) = insert a (insert b (Finset.univ.filter fun j => j ≠ a ∧ j ≠ b)) := by
    ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]; tauto
  have h := esymmOfFinset_pair a b hab (Finset.univ.filter fun j => j ≠ a ∧ j ≠ b) (fun j hj => (Finset.mem_filter.1 hj).2) n
  rw [← e] at h
  exact h

end poly

end ElementarySymmetricMembership
end IntegralDuality

end
end
section
open CategoryTheory groupCohomology
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.CoinducedInclusionBijective
variable {Λ G H : Type} [CommRing Λ] [Group G] [Group H]

def coindF (e : H →* G) (a : Rep.{0} Λ H) : Submodule Λ (G → a.V) where
  carrier := {φ | ∀ c g, φ (g * e c) = a.ρ c⁻¹ (φ g)}
  add_mem' {φ ψ} hφ hψ c g := by simp only [Pi.add_apply, hφ c g, hψ c g, map_add]
  zero_mem' c g := by simp
  smul_mem' t φ h c g := by simp only [Pi.smul_apply, h c g, map_smul]

def coindRho (e : H →* G) (a : Rep.{0} Λ H) : Representation Λ G (coindF e a) where
  toFun γ := (LinearMap.funLeft Λ a.V (γ⁻¹ * ·)).restrict fun φ h c g => by
    show φ (γ⁻¹ * (g * e c)) = a.ρ c⁻¹ (φ (γ⁻¹ * g))
    rw [← mul_assoc]
    exact h c _
  map_one' := by
    ext φ g
    simp
  map_mul' γ δ := by
    ext φ g
    show φ.1 ((γ * δ)⁻¹ * g) = φ.1 (δ⁻¹ * (γ⁻¹ * g))
    rw [mul_inv_rev, mul_assoc]

abbrev coindR (e : H →* G) (a : Rep.{0} Λ H) : Rep.{0} Λ G := Rep.of (coindRho e a)

theorem coindR_apply (e : H →* G) (a : Rep.{0} Λ H) (γ : G) (φ : coindF e a) (g : G) :
    ((coindR e a).ρ γ φ).1 g = φ.1 (γ⁻¹ * g) := rfl

def evOne (e : H →* G) (a : Rep.{0} Λ H) : Rep.res e (coindR e a) ⟶ a :=
  Rep.ofHom ⟨(LinearMap.proj (1 : G)).comp (Submodule.subtype _), fun c => LinearMap.ext fun φ => by
    show φ.1 ((e c)⁻¹ * 1) = a.ρ c (φ.1 1)
    have := φ.2 c⁻¹ 1
    rw [one_mul, inv_inv, map_inv] at this
    rwa [mul_one]⟩

section shap
variable (e : H →* G) (a : Rep.{0} Λ H) (hinj : Function.Injective e)

abbrev aRange : Rep.{0} Λ e.range := Rep.res (MonoidHom.ofInjective hinj).symm.toMonoidHom a

theorem coe_sym (p : e.range) : (p : G) = e ((MonoidHom.ofInjective hinj).symm p) := by
  rw [← MonoidHom.ofInjective_apply hinj, MulEquiv.apply_symm_apply]

def flipEq : coindF e a ≃ₗ[Λ] Representation.coindV e.range.subtype (aRange e a hinj).ρ where
  toFun φ := ⟨fun g => φ.1 g⁻¹, fun p h => by
    show φ.1 (p * h)⁻¹ = a.ρ ((MonoidHom.ofInjective hinj).symm p) (φ.1 h⁻¹)
    rw [mul_inv_rev, coe_sym e hinj p, ← map_inv, φ.2, inv_inv]⟩
  invFun F := ⟨fun g => F.1 g⁻¹, fun c g => by
    show F.1 (g * e c)⁻¹ = a.ρ c⁻¹ (F.1 g⁻¹)
    have h1 : F.1 (e c⁻¹ * g⁻¹) = a.ρ ((MonoidHom.ofInjective hinj).symm (MonoidHom.ofInjective hinj c⁻¹)) (F.1 g⁻¹) :=
      F.2 (MonoidHom.ofInjective hinj c⁻¹) g⁻¹
    rw [MulEquiv.symm_apply_apply] at h1
    rw [mul_inv_rev, ← map_inv, h1]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv φ := Subtype.ext (funext fun g => by simp)
  right_inv F := Subtype.ext (funext fun g => by simp)

theorem flipEq_eqv (γ : G) : (flipEq e a hinj).toLinearMap ∘ₗ (coindR e a).ρ γ =
    (Rep.coind e.range.subtype (aRange e a hinj)).ρ ((MulEquiv.refl G) γ) ∘ₗ (flipEq e a hinj).toLinearMap :=
  LinearMap.ext fun φ => Subtype.ext (funext fun g => by
    show φ.1 (γ⁻¹ * g⁻¹) = φ.1 (g * γ)⁻¹
    rw [mul_inv_rev])

def idRange : LinearEquiv (RingHom.id Λ) (aRange e a hinj).V a.V := LinearEquiv.refl Λ a.V

theorem psi_eq (n : ℕ) : map e (evOne e a) n =
    (mapIso (MulEquiv.refl G) (flipEq e a hinj) (flipEq_eqv e a hinj) n).hom ≫
      map e.range.subtype (ArithmeticGroupCohomology.CocyclesAsFunctions.evC e.range (aRange e a hinj)) n ≫
      (mapIso (MonoidHom.ofInjective hinj).symm (idRange e a hinj) (fun _ => LinearMap.ext fun _ => rfl) n).hom := by
  rw [mapIso_hom, mapIso_hom, ← map_comp, ← map_comp]
  refine map_congr (MonoidHom.ext fun c => ?_) (LinearMap.ext fun φ => ?_) n
  · simp
  · show φ.1 1 = φ.1 1⁻¹
    rw [inv_one]

include hinj in
theorem psi_bij (n : ℕ) : Function.Bijective (map e (evOne e a) n).hom := by
  rw [psi_eq e a hinj n, ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.coe_comp, LinearMap.coe_comp]
  exact ((mapIso _ _ _ n).toLinearEquiv.bijective.comp (ArithmeticGroupCohomology.CocyclesAsFunctions.bijective_map_coindEval e.range n _)).comp
    (mapIso _ _ _ n).toLinearEquiv.bijective
end shap

section sub
variable {K : Type} [Group K] (e : H →* G) (a : Rep.{0} Λ H) (i : K →* H)

def incl : coindR e a ⟶ coindR (e.comp i) (Rep.res i a) :=
  Rep.ofHom ⟨⟨⟨fun φ => ⟨φ.1, fun c g => by
    show φ.1 (g * e (i c)) = a.ρ (i c⁻¹) (φ.1 g)
    rw [map_inv]
    exact φ.2 (i c) g⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

theorem incl_val (φ : coindF e a) : ((incl e a i).hom φ).1 = φ.1 := rfl

theorem square (n : ℕ) : map (A := coindR e a) (B := coindR (e.comp i) (Rep.res i a)) (MonoidHom.id G) (incl e a i) n ≫
    map (e.comp i) (evOne _ _) n = map e (evOne e a) n ≫ map i (𝟙 (Rep.res i a)) n := by
  rw [← map_comp, ← map_comp]
  exact map_congr (MonoidHom.ext fun _ => rfl) (LinearMap.ext fun _ => rfl) n

theorem incl_bij (hinj : Function.Injective e) (hi : Function.Injective i) (n : ℕ)
    (hres : Function.Bijective (map i (𝟙 (Rep.res i a)) n).hom) :
    Function.Bijective (map (A := coindR e a) (B := coindR (e.comp i) (Rep.res i a)) (MonoidHom.id G) (incl e a i) n).hom := by
  have hL := psi_bij (e.comp i) (Rep.res i a) (hinj.comp hi) n
  have hG := psi_bij e a hinj n
  have hc : Function.Bijective ((map (e.comp i) (evOne _ _) n).hom ∘
      (map (A := coindR e a) (B := coindR (e.comp i) (Rep.res i a)) (MonoidHom.id G) (incl e a i) n).hom) := by
    rw [← LinearMap.coe_comp, ← ModuleCat.hom_comp, square, ModuleCat.hom_comp, LinearMap.coe_comp]
    exact hres.comp hG
  refine ⟨hc.1.of_comp, fun y => ?_⟩
  obtain ⟨x, hx⟩ := hc.2 ((map (e.comp i) (evOne _ _) n).hom y)
  exact ⟨x, hL.1 hx⟩
end sub
end IntegralDuality.CoinducedInclusionBijective
end
end
section
open Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality
namespace BlockIntegralUnitaryMatrices
variable {R : Type} [CommRing R] [StarRing R] {r : ℕ}

theorem toBlocks21_mul₃ (A B : Matrix (UnitaryLift.EvenUnitaryIndex r) (UnitaryLift.EvenUnitaryIndex r) R) :
    (A * B).toBlocks₂₁ = A.toBlocks₂₁ * B.toBlocks₁₁ + A.toBlocks₂₂ * B.toBlocks₂₁ := by
  ext i j; simp [toBlocks₂₁, toBlocks₁₁, toBlocks₂₂, mul_apply, Fintype.sum_sum_type]

theorem toBlocks22_mul₄ (A B : Matrix (UnitaryLift.EvenUnitaryIndex r) (UnitaryLift.EvenUnitaryIndex r) R) :
    (A * B).toBlocks₂₂ = A.toBlocks₂₁ * B.toBlocks₁₂ + A.toBlocks₂₂ * B.toBlocks₂₂ := by
  ext i j; simp [toBlocks₂₁, toBlocks₁₂, toBlocks₂₂, mul_apply, Fintype.sum_sum_type]

theorem toBlocks22_mul_SH_mul_conjTranspose (k : Matrix (UnitaryLift.EvenUnitaryIndex r) (UnitaryLift.EvenUnitaryIndex r) R) :
    (k * UnitaryLift.EvenFormMatrix r R * kᴴ).toBlocks₂₂ = k.toBlocks₂₂ * k.toBlocks₂₁ᴴ + k.toBlocks₂₁ * k.toBlocks₂₂ᴴ := by
  conv_lhs => rw [← fromBlocks_toBlocks k]
  simp [UnitaryLift.EvenFormMatrix, fromBlocks_multiply, fromBlocks_conjTranspose]

theorem toBlocks22_mul_SH_mul_conjTranspose_eq_zero (c : Matrix (UnitaryLift.EvenUnitaryIndex r) (UnitaryLift.EvenUnitaryIndex r) R) (hc : c.toBlocks₂₁ = 0) :
    (c * UnitaryLift.EvenFormMatrix r R * cᴴ).toBlocks₂₂ = 0 := by
  rw [toBlocks22_mul_SH_mul_conjTranspose, hc]; simp

def kMat (x y u v : Matrix (Fin r) (Fin r) R) : Matrix (UnitaryLift.EvenUnitaryIndex r) (UnitaryLift.EvenUnitaryIndex r) R :=
  fromBlocks (vᴴ - vᴴ * u * x) (uᴴ - vᴴ * u * y) x y

theorem kMat_unit (x y u v : Matrix (Fin r) (Fin r) R) (hI : x * u + y * v = 1) (hZ : y * xᴴ + x * yᴴ = 0) :
    kMat x y u v * UnitaryLift.EvenFormMatrix r R * (kMat x y u v)ᴴ = UnitaryLift.EvenFormMatrix r R := by
  have hI' : uᴴ * xᴴ + vᴴ * yᴴ = 1 := by
    have := congrArg conjTranspose hI
    simpa [conjTranspose_add, conjTranspose_mul] using this
  have hI2 : y * v + x * u = 1 := by rw [add_comm]; exact hI
  simp only [kMat, UnitaryLift.EvenFormMatrix, fromBlocks_multiply, fromBlocks_conjTranspose, conjTranspose_sub, conjTranspose_mul,
    conjTranspose_conjTranspose, Matrix.mul_zero, Matrix.mul_one, add_zero, zero_add]
  congr 1
  · calc _ = (uᴴ * v + vᴴ * u) - (uᴴ * xᴴ + vᴴ * yᴴ) * (uᴴ * v) - (vᴴ * u) * (y * v + x * u)
          + (vᴴ * u) * (y * xᴴ + x * yᴴ) * (uᴴ * v) := by noncomm_ring
      _ = 0 := by rw [hI', hI2, hZ]; noncomm_ring
  · calc _ = (uᴴ * xᴴ + vᴴ * yᴴ) - (vᴴ * u) * (y * xᴴ + x * yᴴ) := by noncomm_ring
      _ = 1 := by rw [hI', hZ]; noncomm_ring
  · calc _ = (x * u + y * v) - (y * xᴴ + x * yᴴ) * (uᴴ * v) := by noncomm_ring
      _ = 1 := by rw [hI, hZ]; noncomm_ring
def kUni (x y u v : Matrix (Fin r) (Fin r) R) (hI : x * u + y * v = 1) (hZ : y * xᴴ + x * yᴴ = 0) : UnitaryLift.EvenUnitaryGroup r R :=
  UnitaryLift.mkU UnitaryLift.evenFormMatrix_mul_self (kMat x y u v) (kMat_unit x y u v hI hZ)

theorem kUni_mat (x y u v : Matrix (Fin r) (Fin r) R) (hI : x * u + y * v = 1) (hZ : y * xᴴ + x * yᴴ = 0) :
    UnitaryLift.mat (kUni x y u v hI hZ) = kMat x y u v := rfl

theorem kUni_inv (x y u v : Matrix (Fin r) (Fin r) R) (hI : x * u + y * v = 1) (hZ : y * xᴴ + x * yᴴ = 0) :
    UnitaryLift.mat (kUni x y u v hI hZ)⁻¹ = UnitaryLift.EvenFormMatrix r R * (kMat x y u v)ᴴ * UnitaryLift.EvenFormMatrix r R := rfl

theorem toBlocks21_one : (1 : Matrix (UnitaryLift.EvenUnitaryIndex r) (UnitaryLift.EvenUnitaryIndex r) R).toBlocks₂₁ = 0 := by
  ext i j; simp [toBlocks₂₁, one_apply]

theorem toBlocks22_one₂ : (1 : Matrix (UnitaryLift.EvenUnitaryIndex r) (UnitaryLift.EvenUnitaryIndex r) R).toBlocks₂₂ = 1 := by
  ext i j; simp [toBlocks₂₂, one_apply]

theorem iwasawa_toBlocks21_mul_inv_eq_zero (h : UnitaryLift.EvenUnitaryGroup r R) (b c k a : Matrix (UnitaryLift.EvenUnitaryIndex r) (UnitaryLift.EvenUnitaryIndex r) R) (hbk : UnitaryLift.mat h = b * k) (hcb : c * b = 1)
    (hb : b.toBlocks₂₁ = 0) (hc : c.toBlocks₂₁ = 0) (hka : k * a = 1) :
    ∃ (hI : k.toBlocks₂₁ * a.toBlocks₁₂ + k.toBlocks₂₂ * a.toBlocks₂₂ = 1)
      (hZ : k.toBlocks₂₂ * k.toBlocks₂₁ᴴ + k.toBlocks₂₁ * k.toBlocks₂₂ᴴ = 0),
      (UnitaryLift.mat (h * (kUni _ _ _ _ hI hZ)⁻¹)).toBlocks₂₁ = 0 := by
  have hI : k.toBlocks₂₁ * a.toBlocks₁₂ + k.toBlocks₂₂ * a.toBlocks₂₂ = 1 := by
    rw [← toBlocks22_mul₄, hka, toBlocks22_one₂]
  have hk : k = c * UnitaryLift.mat h := by rw [hbk, ← Matrix.mul_assoc, hcb, Matrix.one_mul]
  have hU : UnitaryLift.mat h * UnitaryLift.EvenFormMatrix r R * (UnitaryLift.mat h)ᴴ = UnitaryLift.EvenFormMatrix r R := h.2
  have e : k * UnitaryLift.EvenFormMatrix r R * kᴴ = c * UnitaryLift.EvenFormMatrix r R * cᴴ := by
    rw [hk, conjTranspose_mul]
    calc c * UnitaryLift.mat h * UnitaryLift.EvenFormMatrix r R * ((UnitaryLift.mat h)ᴴ * cᴴ) = c * (UnitaryLift.mat h * UnitaryLift.EvenFormMatrix r R * (UnitaryLift.mat h)ᴴ) * cᴴ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU]
  have hZ : k.toBlocks₂₂ * k.toBlocks₂₁ᴴ + k.toBlocks₂₁ * k.toBlocks₂₂ᴴ = 0 := by
    rw [← toBlocks22_mul_SH_mul_conjTranspose, e, toBlocks22_mul_SH_mul_conjTranspose_eq_zero c hc]
  refine ⟨hI, hZ, ?_⟩
  set k' := kUni _ _ _ _ hI hZ
  have e1 : UnitaryLift.mat (h * k'⁻¹) = b * (k * UnitaryLift.mat k'⁻¹) := by
    show UnitaryLift.mat h * UnitaryLift.mat k'⁻¹ = _
    rw [hbk, Matrix.mul_assoc]
  have e2 : UnitaryLift.mat k' * UnitaryLift.mat k'⁻¹ = 1 := by
    show UnitaryLift.mat (k' * k'⁻¹) = 1
    rw [mul_inv_cancel]; rfl
  have e3 : (k * UnitaryLift.mat k'⁻¹).toBlocks₂₁ = 0 := by
    rw [toBlocks21_mul₃, ← toBlocks21_one (R := R) (r := r), ← e2, toBlocks21_mul₃, kUni_mat]
    simp [kMat]
  rw [e1, toBlocks21_mul₃, hb, e3]; simp

def HasEntriesInSubring {ι κ : Type} (R₀ : Subring R) (M : Matrix ι κ R) : Prop := ∀ i j, M i j ∈ R₀

section mi
variable {ι κ μ : Type} [Fintype κ] (R₀ : Subring R)
theorem HasEntriesInSubring.mulI {M : Matrix ι κ R} {N : Matrix κ μ R} (hM : HasEntriesInSubring R₀ M) (hN : HasEntriesInSubring R₀ N) : HasEntriesInSubring R₀ (M * N) :=
  fun i j => R₀.sum_mem fun k _ => R₀.mul_mem (hM i k) (hN k j)
theorem HasEntriesInSubring.hasEntriesInSubring_sub {M N : Matrix ι κ R} (hM : HasEntriesInSubring R₀ M) (hN : HasEntriesInSubring R₀ N) : HasEntriesInSubring R₀ (M - N) :=
  fun i j => R₀.sub_mem (hM i j) (hN i j)
theorem HasEntriesInSubring.hasEntriesInSubring_conjTranspose (hs : ∀ a ∈ R₀, star a ∈ R₀) {M : Matrix ι κ R} (hM : HasEntriesInSubring R₀ M) : HasEntriesInSubring R₀ Mᴴ :=
  fun i j => hs _ (hM j i)
theorem HasEntriesInSubring.fromBlk {A : Matrix (Fin r) (Fin r) R} {B C D : Matrix (Fin r) (Fin r) R} (hA : HasEntriesInSubring R₀ A) (hB : HasEntriesInSubring R₀ B)
    (hC : HasEntriesInSubring R₀ C) (hD : HasEntriesInSubring R₀ D) : HasEntriesInSubring R₀ (fromBlocks A B C D) := by
  rintro (i | i) (j | j)
  · exact hA i j
  · exact hB i j
  · exact hC i j
  · exact hD i j
theorem HasEntriesInSubring.blocks {M : Matrix (UnitaryLift.EvenUnitaryIndex r) (UnitaryLift.EvenUnitaryIndex r) R} (hM : HasEntriesInSubring R₀ M) :
    HasEntriesInSubring R₀ M.toBlocks₁₁ ∧ HasEntriesInSubring R₀ M.toBlocks₁₂ ∧ HasEntriesInSubring R₀ M.toBlocks₂₁ ∧ HasEntriesInSubring R₀ M.toBlocks₂₂ :=
  ⟨fun _ _ => hM _ _, fun _ _ => hM _ _, fun _ _ => hM _ _, fun _ _ => hM _ _⟩
theorem HasEntriesInSubring.shMat : HasEntriesInSubring R₀ (UnitaryLift.EvenFormMatrix r R) := by
  rintro (i | i) (j | j) <;> simp [UnitaryLift.EvenFormMatrix, one_apply] <;> split_ifs <;> simp [R₀.zero_mem, R₀.one_mem]
end mi

theorem kUni_int (R₀ : Subring R) (hs : ∀ a ∈ R₀, star a ∈ R₀) (x y u v : Matrix (Fin r) (Fin r) R)
    (hI : x * u + y * v = 1) (hZ : y * xᴴ + x * yᴴ = 0) (hx : HasEntriesInSubring R₀ x) (hy : HasEntriesInSubring R₀ y) (hu : HasEntriesInSubring R₀ u)
    (hv : HasEntriesInSubring R₀ v) : HasEntriesInSubring R₀ (UnitaryLift.mat (kUni x y u v hI hZ)) ∧ HasEntriesInSubring R₀ (UnitaryLift.mat (kUni x y u v hI hZ)⁻¹) := by
  have hk : HasEntriesInSubring R₀ (kMat x y u v) := by
    have hC : HasEntriesInSubring R₀ (vᴴ * u) := (hv.hasEntriesInSubring_conjTranspose R₀ hs).mulI R₀ hu
    exact HasEntriesInSubring.fromBlk R₀ ((hv.hasEntriesInSubring_conjTranspose R₀ hs).hasEntriesInSubring_sub R₀ (hC.mulI R₀ hx)) ((hu.hasEntriesInSubring_conjTranspose R₀ hs).hasEntriesInSubring_sub R₀ (hC.mulI R₀ hy)) hx hy
  refine ⟨hk, ?_⟩
  rw [kUni_inv]
  exact ((HasEntriesInSubring.shMat R₀).mulI R₀ (hk.hasEntriesInSubring_conjTranspose R₀ hs)).mulI R₀ (HasEntriesInSubring.shMat R₀)
end BlockIntegralUnitaryMatrices
end IntegralDuality
end
end
section

open Filter CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace IntegralDuality
def ZLim : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (U : Ultrafilter ℕ) (H : ℕ → Type) [∀ n, CommRing (H n)]
  (s : ∀ n, OE E →+* H n) (T : Type) [CommRing T] (ι : (∀ n, H n) →+* T) (z : T →+* Ql l) (a : ℕ → ℕ) (α : Ql l),
  (∀ o : OE E, z (ι fun n => s n o) = (o : Ql l)) →
  (∀ f : ∀ n, H n, (∀ᶠ n in (U : Filter ℕ), f n = 0) → z (ι f) = 0) →
  Tendsto (fun n => (a n : Ql l)) (U : Filter ℕ) (nhds α) →
  z (ι fun n => (a n : H n)) = α
end IntegralDuality
end
end

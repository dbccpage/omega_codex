import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Fintype.Basic
import Mathlib.Order.Fin.Basic
import Mathlib
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.IdempotentFactorisation
import Gln.Functoriality.SmallRank.Statements.AutomorphyLifting.GaloisModel
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedPair.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.UnipotentTensorKernel
section

namespace DeRhamReciprocity.W
namespace DecreasingMultisetSort

def nthLargest (m : Multiset ℤ) (i : ℕ) : ℤ := (m.sort (· ≥ ·)).getD i 0

theorem pw (m : Multiset ℤ) : (m.sort (· ≥ ·)).Pairwise (· ≥ ·) := Multiset.pairwise_sort _ _

theorem len (m : Multiset ℤ) : (m.sort (· ≥ ·)).length = m.card := Multiset.length_sort _

theorem sortedDesc_eq_getElem (m : Multiset ℤ) {i : ℕ} (h : i < m.card) :
    nthLargest m i = (m.sort (· ≥ ·))[i]'(by rw [len]; exact h) := by
  simp [nthLargest, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [len]; exact h)]

theorem strict {m : Multiset ℤ} (hm : m.Nodup) {i i' : ℕ} (h : i < i') (h' : i' < m.card) :
    nthLargest m i' < nthLargest m i := by
  have hn : (m.sort (· ≥ ·)).Nodup := by
    rw [← Multiset.coe_nodup, Multiset.sort_eq]; exact hm
  have hp := (pw m).and hn
  rw [List.pairwise_iff_getElem] at hp
  rw [sortedDesc_eq_getElem m h', sortedDesc_eq_getElem m (h.trans h')]
  have := hp i i' (by rw [len]; omega) (by rw [len]; exact h') h
  exact lt_of_le_of_ne this.1 (Ne.symm this.2)

theorem gap {m : Multiset ℤ} (hm : m.Nodup) : ∀ d i : ℕ, i + d < m.card → nthLargest m (i + d) + d ≤ nthLargest m i := by
  intro d
  induction d with
  | zero => intro i _; simp
  | succ d ih =>
    intro i h
    have a := ih i (by omega)
    have b := strict hm (i := i + d) (i' := i + (d + 1)) (by omega) h
    push_cast
    omega

theorem univ_map {n : ℕ} {m : Multiset ℤ} (hc : m.card = n) :
    (Finset.univ : Finset (Fin n)).val.map (fun i : Fin n => nthLargest m i.val) = m := by
  subst hc
  have e : List.ofFn (fun i : Fin m.card => nthLargest m i.val) = m.sort (· ≥ ·) :=
    List.ext_getElem (by simp) fun i h1 _ => by
      simp only [List.getElem_ofFn]
      exact sortedDesc_eq_getElem m (by simpa using h1)
  rw [Fin.univ_val_map, e, Multiset.sort_eq]

theorem srt_map_const_sub (c : ℤ) {m : Multiset ℤ} {i : ℕ} (h : i < m.card) :
    nthLargest (m.map (c - ·)) i = c - nthLargest m (m.card - 1 - i) := by
  have e : (m.map (c - ·)).sort (· ≥ ·) = ((m.sort (· ≥ ·)).map (c - ·)).reverse := by
    apply List.Perm.eq_of_pairwise' (r := (· ≥ ·)) (pw _)
    · rw [List.pairwise_reverse, List.pairwise_map]
      exact (pw m).imp fun {a b} hab => by simp only [ge_iff_le]; omega
    · rw [← Multiset.coe_eq_coe, Multiset.sort_eq, Multiset.coe_reverse, ← Multiset.map_coe, Multiset.sort_eq]
  have h' : i < (m.map (c - ·)).card := by simpa using h
  rw [sortedDesc_eq_getElem _ h', sortedDesc_eq_getElem m (by omega)]
  simp only [e, List.getElem_reverse, List.getElem_map, List.length_map, len]

end DecreasingMultisetSort
end DeRhamReciprocity.W
end
section

noncomputable section
namespace DeRhamReciprocity.W
namespace DoubleCosetTransversal

variable {Γ : Type} [Group Γ] (Δ U : Subgroup Γ)

def dc (x z : Γ) : Prop := ∃ δ ∈ Δ, ∃ u ∈ U, z = δ * x * u

theorem doubleCoset_mul_left_right (x δ u : Γ) (hδ : δ ∈ Δ) (hu : u ∈ U) : dc Δ U (δ * x * u) = dc Δ U x := by
  funext z; apply propext; constructor
  · rintro ⟨δ', hδ', u', hu', rfl⟩
    exact ⟨δ' * δ, Δ.mul_mem hδ' hδ, u * u', U.mul_mem hu hu', by simp only [mul_assoc]⟩
  · rintro ⟨δ', hδ', u', hu', rfl⟩
    exact ⟨δ' * δ⁻¹, Δ.mul_mem hδ' (Δ.inv_mem hδ), u⁻¹ * u', U.mul_mem (U.inv_mem hu) hu', by group⟩

def rep (x : Γ) : Γ := Classical.epsilon (dc Δ U x)

theorem rep_spec (x : Γ) : dc Δ U x (rep Δ U x) :=
  Classical.epsilon_spec ⟨x, 1, Δ.one_mem, 1, U.one_mem, by simp⟩

theorem rep_move (x δ u : Γ) (hδ : δ ∈ Δ) (hu : u ∈ U) : rep Δ U (δ * x * u) = rep Δ U x := by
  unfold rep; rw [doubleCoset_mul_left_right Δ U x δ u hδ hu]

theorem rep_left (x δ : Γ) (hδ : δ ∈ Δ) : rep Δ U (δ * x) = rep Δ U x := by
  simpa using rep_move Δ U x δ 1 hδ U.one_mem

theorem rep_right (x u : Γ) (hu : u ∈ U) : rep Δ U (x * u) = rep Δ U x := by
  simpa using rep_move Δ U x 1 u Δ.one_mem hu

def tS (x y : Γ) : Set Γ := {w | w ∈ U ∧ ∃ δ ∈ Δ, x * w = δ * y}

def stab (y : Γ) : Subgroup Γ := U ⊓ Δ.map (MulAut.conj y⁻¹).toMonoidHom

theorem tS_mul_left_of_mem (x y δ : Γ) (hδ : δ ∈ Δ) : tS Δ U (δ * x) y = tS Δ U x y := by
  ext w; constructor
  · rintro ⟨hw, δ', hδ', e⟩
    exact ⟨hw, δ⁻¹ * δ', Δ.mul_mem (Δ.inv_mem hδ) hδ', by rw [mul_assoc, ← e]; group⟩
  · rintro ⟨hw, δ', hδ', e⟩
    exact ⟨hw, δ * δ', Δ.mul_mem hδ hδ', by rw [mul_assoc, mul_assoc, e]⟩

theorem mem_tS_mul_right_iff (x y u w : Γ) (hu : u ∈ U) : w ∈ tS Δ U (x * u) y ↔ u * w ∈ tS Δ U x y := by
  constructor
  · rintro ⟨hw, δ, hδ, e⟩
    exact ⟨U.mul_mem hu hw, δ, hδ, by rw [← mul_assoc, e]⟩
  · rintro ⟨hw, δ, hδ, e⟩
    refine ⟨?_, δ, hδ, by rw [mul_assoc, e]⟩
    simpa using U.mul_mem (U.inv_mem hu) hw

def tEquiv (x y δ0 u0 : Γ) (hδ : δ0 ∈ Δ) (hu : u0 ∈ U) (hy : y = δ0 * x * u0) :
    tS Δ U x y ≃ stab Δ U y where
  toFun w := ⟨u0⁻¹ * w.1, U.mul_mem (U.inv_mem hu) w.2.1, by
    obtain ⟨hw, δ, hδ', e⟩ := w.2
    refine Subgroup.mem_map.mpr ⟨δ0 * δ, Δ.mul_mem hδ hδ', ?_⟩
    have hw' : (w : Γ) = x⁻¹ * (δ * y) := by rw [← e]; group
    rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, hw', hy]; group⟩
  invFun v := ⟨u0 * v.1, U.mul_mem hu v.2.1, by
    obtain ⟨δ', hδ', e⟩ := Subgroup.mem_map.mp v.2.2
    rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at e
    refine ⟨δ0⁻¹ * δ', Δ.mul_mem (Δ.inv_mem hδ) hδ', ?_⟩
    rw [← e, hy]; group⟩
  left_inv w := by ext; simp
  right_inv v := by ext; simp

end DoubleCosetTransversal
end DeRhamReciprocity.W
end
end
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity.W
namespace DoubleCosetSumTerms
open DoubleCosetTransversal

variable {Γ : Type} [Group Γ] (Δ U : Subgroup Γ) {K : Type} [Field K]
  {I I' : Type} [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']

def tF (hfin : ∀ x, (tS Δ U x (rep Δ U x)).Finite) (x : Γ) : Finset Γ := (hfin x).toFinset

theorem mem_finset_iff_mem_set_rep (hfin : ∀ x, (tS Δ U x (rep Δ U x)).Finite) (x w : Γ) :
    w ∈ tF Δ U hfin x ↔ w ∈ tS Δ U x (rep Δ U x) := Set.Finite.mem_toFinset _

def fS (hfin : ∀ x, (tS Δ U x (rep Δ U x)).Finite) (η : Γ → K) (τ' : Γ → Matrix I' I' K)
    (f : Γ → I → K) (i0 : I) (e0 : I') (x : Γ) : I' → K :=
  ((tF Δ U hfin x).card : K)⁻¹ • ∑ w ∈ tF Δ U hfin x, η w • (τ' w *ᵥ Pi.single e0 (f (rep Δ U x) i0))

theorem tF_mul_left_of_mem (hfin : ∀ x, (tS Δ U x (rep Δ U x)).Finite) (x δ : Γ) (hδ : δ ∈ Δ) :
    tF Δ U hfin (δ * x) = tF Δ U hfin x := by
  ext w; rw [mem_finset_iff_mem_set_rep, mem_finset_iff_mem_set_rep, rep_left Δ U x δ hδ, tS_mul_left_of_mem Δ U x _ δ hδ]

theorem term_eq (a b : K) (M N : Matrix I' I' K) (P : I' → K) :
    (a • M) *ᵥ (b • (N *ᵥ P)) = (a * b) • ((M * N) *ᵥ P) := by
  rw [Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec, smul_smul]

theorem fS_mem (hfin : ∀ x, (tS Δ U x (rep Δ U x)).Finite) (η : Γ → K) (τ' : Γ → Matrix I' I' K)
    (f : Γ → I → K) (i0 : I) (e0 : I') (hη : ∀ x ∈ U, ∀ y ∈ U, η (x * y) = η x * η y)
    (hτ : TameTaylorWilesSystems.RepOn U τ') : fS Δ U hfin η τ' f i0 e0 ∈ TameTaylorWilesSystems.AlgebraicForms₃ Δ U (fun g => η g • τ' g) := by
  refine ⟨fun δ hδ x => ?_, fun u hu x => ?_⟩
  · simp only [fS, tF_mul_left_of_mem Δ U hfin x δ hδ, rep_left Δ U x δ hδ]
  · have hy : rep Δ U (x * u) = rep Δ U x := rep_right Δ U x u hu
    have mem : ∀ v, v ∈ tF Δ U hfin (x * u) ↔ u * v ∈ tF Δ U hfin x := by
      intro v; rw [mem_finset_iff_mem_set_rep, mem_finset_iff_mem_set_rep, hy, mem_tS_mul_right_iff Δ U x _ u v hu]
    have hcard : (tF Δ U hfin (x * u)).card = (tF Δ U hfin x).card := by
      refine Finset.card_nbij' (fun v => u * v) (fun w => u⁻¹ * w) (fun v hv => (mem v).mp hv)
        (fun w hw => (mem _).mpr (by simpa using hw)) (fun v _ => by simp) (fun w _ => by simp)
    simp only [fS, hy, hcard, Matrix.mulVec_smul, Matrix.mulVec_sum]
    congr 1
    refine Finset.sum_nbij' (fun v => u * v) (fun w => u⁻¹ * w) (fun v hv => (mem v).mp hv)
      (fun w hw => (mem _).mpr (by simpa using hw)) (fun v _ => by simp) (fun w _ => by simp) ?_
    intro v hv
    have hv' : v ∈ U := ((mem_finset_iff_mem_set_rep Δ U hfin _ v).mp hv).1
    rw [hη u hu v hv', hτ.2 u hu v hv', Matrix.smul_mulVec, Matrix.mulVec_mulVec, smul_smul, mul_comm (η v)]

end DoubleCosetSumTerms
end DeRhamReciprocity.W
end
end
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity.W
namespace UltrametricSumBound

variable {K : Type} [NormedField K] [IsUltrametricDist K]

theorem add_le {a b : K} {C : ℝ} (ha : ‖a‖ ≤ C) (hb : ‖b‖ ≤ C) : ‖a + b‖ ≤ C :=
  (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)

theorem sum_le {ι : Type} (s : Finset ι) (f : ι → K) {C : ℝ} (hC : 0 ≤ C) (h : ∀ i ∈ s, ‖f i‖ ≤ C) :
    ‖∑ i ∈ s, f i‖ ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hC
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact add_le (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem mulVec_le {I : Type} [Fintype I] (M : Matrix I I K) (v : I → K) {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hM : ∀ i j, ‖M i j‖ ≤ A) (hv : ∀ j, ‖v j‖ ≤ C) (i : I) : ‖(M *ᵥ v) i‖ ≤ A * C := by
  simp only [Matrix.mulVec, dotProduct]
  refine sum_le _ _ (mul_nonneg hA hC) fun j _ => ?_
  rw [norm_mul]
  exact mul_le_mul (hM i j) (hv j) (norm_nonneg _) hA

theorem one_entry {I : Type} [DecidableEq I] (i j : I) : ‖(1 : Matrix I I K) i j‖ ≤ 1 := by
  rw [Matrix.one_apply]; split_ifs <;> simp

theorem entry_le_one {I : Type} [DecidableEq I] (M : Matrix I I K) {ε : ℝ} (hε : ε ≤ 1)
    (h : ∀ i j, ‖(M - 1) i j‖ ≤ ε) (i j : I) : ‖M i j‖ ≤ 1 := by
  have : M i j = (M - 1) i j + (1 : Matrix I I K) i j := by simp
  rw [this]
  exact add_le ((h i j).trans hε) (one_entry i j)

theorem near_mulVec {I : Type} [Fintype I] [DecidableEq I] (M : Matrix I I K) (v : I → K) {ε : ℝ}
    (hε : 0 ≤ ε) (hM : ∀ i j, ‖(M - 1) i j‖ ≤ ε) (hv : ∀ j, ‖v j‖ ≤ 1) (i : I) :
    ‖(M *ᵥ v) i - v i‖ ≤ ε := by
  have : (M *ᵥ v) i - v i = ((M - 1) *ᵥ v) i := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]; rfl
  rw [this]
  simpa using mulVec_le (M - 1) v hε zero_le_one hM hv i

theorem single_le {I : Type} [DecidableEq I] (e0 i : I) (c : K) : ‖(Pi.single e0 c : I → K) i‖ ≤ ‖c‖ := by
  rw [Pi.single_apply]; split_ifs <;> simp

theorem core {I I' : Type} [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
    (fy : I → K) (Mt : Matrix I I K) (Mp : Matrix I' I' K) (c : K) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1)
    (hf : ∀ j, ‖fy j‖ ≤ 1) (ht : ∀ i j, ‖(Mt - 1) i j‖ ≤ ε) (hp : ∀ i j, ‖(Mp - 1) i j‖ ≤ ε)
    (hc : ‖c - 1‖ ≤ ε) (i0 : I) (e0 i : I') :
    ‖(c • (Mp *ᵥ Pi.single e0 (fy i0))) i - (Pi.single e0 ((Mt *ᵥ fy) i0) : I' → K) i‖ ≤ ε := by
  set v : I' → K := Pi.single e0 (fy i0)
  have hv : ∀ j, ‖v j‖ ≤ 1 := fun j => (single_le e0 j _).trans (hf i0)
  have hMv : ‖(Mp *ᵥ v) i‖ ≤ 1 := by
    simpa using mulVec_le Mp v zero_le_one zero_le_one (entry_le_one Mp hε hp) hv i
  have e : (c • (Mp *ᵥ v)) i - (Pi.single e0 ((Mt *ᵥ fy) i0) : I' → K) i =
      (c - 1) * (Mp *ᵥ v) i + (((Mp *ᵥ v) i - v i) +
        (Pi.single e0 (fy i0 - (Mt *ᵥ fy) i0) : I' → K) i) := by
    simp only [v, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    split_ifs <;> ring
  rw [e]
  refine add_le ?_ (add_le (near_mulVec Mp v hε0 hp hv i) ?_)
  · rw [norm_mul]
    calc ‖c - 1‖ * ‖(Mp *ᵥ v) i‖ ≤ ε * 1 := mul_le_mul hc hMv (norm_nonneg _) hε0
      _ = ε := mul_one ε
  · refine (single_le e0 i _).trans ?_
    rw [← norm_neg, neg_sub]
    exact near_mulVec Mt fy hε0 ht hf i0

end UltrametricSumBound
end DeRhamReciprocity.W
end
end
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity.W
namespace DoubleCosetSumEstimate
open DoubleCosetTransversal DoubleCosetSumTerms UltrametricSumBound

variable {Γ : Type} [Group Γ] (Δ U : Subgroup Γ) {K : Type} [NormedField K] [IsUltrametricDist K]
  {I I' : Type} [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']

theorem est (hfin : ∀ x, (tS Δ U x (rep Δ U x)).Finite)
    (hcard : ∀ x, 1 ≤ ‖((tF Δ U hfin x).card : K)‖) (τ : Γ → Matrix I I K) (τ' : Γ → Matrix I' I' K)
    (f : Γ → I → K) (hf : f ∈ TameTaylorWilesSystems.AlgebraicForms₃ Δ U τ) (hf1 : ∀ x j, ‖f x j‖ ≤ 1) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1)
    (hτ : ∀ u ∈ U, (∀ i j, ‖(τ u - 1) i j‖ ≤ ε) ∧ ∀ i j, ‖(τ' u - 1) i j‖ ≤ ε)
    {S : Type} [Fintype S] (η : S → Γ → K) (m : S → K) (hm : ∀ u ∈ U, ‖∑ s, m s * η s u - 1‖ ≤ ε)
    (i0 : I) (e0 : I') (x : Γ) (i : I') :
    ‖(∑ s, m s • fS Δ U hfin (η s) τ' f i0 e0 x) i - (Pi.single e0 (f x i0) : I' → K) i‖ ≤ ε := by
  set T := tF Δ U hfin x
  set y := rep Δ U x
  set c : K := (T.card : K)
  have hc : c ≠ 0 := by
    intro h; have := hcard x; rw [show ((tF Δ U hfin x).card : K) = c from rfl, h, norm_zero] at this
    linarith
  have hw : ∀ w ∈ T, τ w *ᵥ f y = f x := by
    intro w hwT
    obtain ⟨hwU, δ, hδ, e⟩ := (mem_finset_iff_mem_set_rep Δ U hfin x w).mp hwT
    rw [← hf.1 δ hδ y, ← e]
    exact hf.2 w hwU x
  have e1 : (∑ s, m s • fS Δ U hfin (η s) τ' f i0 e0 x) i =
      c⁻¹ * ∑ w ∈ T, (∑ s, m s * η s w) * (τ' w *ᵥ Pi.single e0 (f y i0)) i := by
    simp only [fS, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun w _ => Finset.sum_congr rfl (fun s _ => ?_))
    simp only [T, c, y]; ring
  have e2 : (Pi.single e0 (f x i0) : I' → K) i =
      c⁻¹ * ∑ w ∈ T, (Pi.single e0 ((τ w *ᵥ f y) i0) : I' → K) i := by
    rw [Finset.sum_congr rfl (fun w hwT => by rw [hw w hwT]), Finset.sum_const, nsmul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  rw [e1, e2, ← mul_sub, ← Finset.sum_sub_distrib, norm_mul]
  have hinv : ‖c⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ (hcard x)
  have hsum : ‖∑ w ∈ T, ((∑ s, m s * η s w) * (τ' w *ᵥ Pi.single e0 (f y i0)) i -
      (Pi.single e0 ((τ w *ᵥ f y) i0) : I' → K) i)‖ ≤ ε := by
    refine sum_le _ _ hε0 fun w hwT => ?_
    have hwU : w ∈ U := ((mem_finset_iff_mem_set_rep Δ U hfin x w).mp hwT).1
    have := core (f y) (τ w) (τ' w) (∑ s, m s * η s w) hε0 hε (hf1 y) (hτ w hwU).1 (hτ w hwU).2
      (hm w hwU) i0 e0 i
    simpa only [Pi.smul_apply, smul_eq_mul] using this
  calc ‖c⁻¹‖ * _ ≤ 1 * ε := mul_le_mul hinv hsum (norm_nonneg _) zero_le_one
    _ = ε := one_mul ε

end DoubleCosetSumEstimate
end DeRhamReciprocity.W
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.F.StableLatticeExistence
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

lemma mem_integers_iff_norm_le_one₈ {x : Ql p} : x ∈ Ol p ↔ ‖x‖ ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, ← PadicAlgCl.valuation_coe]; exact_mod_cast Iff.rfl

theorem exists_lat {H : Subgroup G} (hH : IsOpen (H : Set G)) {ρ : G → GL (Fin n) (Ql p)}
    (hm : ∀ a ∈ H, ∀ b ∈ H, ρ (a * b) = ρ a * ρ b) (hc : ContinuousOn (fun g => (ρ g).val) H) :
    ∃ X : GL (Fin n) (Ql p), ∀ g ∈ H, ∀ a c, (X * ρ g * X⁻¹).val a c ∈ Ol p := by
  classical
  have hone : ρ 1 = 1 := by
    have := hm 1 H.one_mem 1 H.one_mem
    rw [one_mul] at this
    exact (mul_eq_left.1 this.symm)
  have : IsAlgClosure ℚ Qb := AlgebraicClosure.instIsAlgClosure ℚ
  have : Normal ℚ Qb := IsAlgClosure.normal ℚ Qb
  have : IsGalois ℚ Qb := {}
  have : CompactSpace H := isCompact_iff_compactSpace.1 (H.isClosed_of_isOpen hH).isCompact
  have hc : Continuous fun g : H => (ρ g).val := hc.domRestrict
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover
    (fun x : H => (fun g => x⁻¹ * g) ⁻¹' {g : H | ∀ a b, ‖((ρ g).val - 1) a b‖ < 1})
    (fun x => by
      refine IsOpen.preimage (by fun_prop) ?_
      simp only [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b =>
        isOpen_lt ((hc.sub continuous_const).matrix_elem a b).norm continuous_const)
    (fun g _ => Set.mem_iUnion.2 ⟨g, by simp [hone]⟩)
  let L : Submodule (Ol p) (Fin n → Ql p) :=
    Submodule.span _ (Set.range fun c : T × Fin n => (ρ c.1).val.col c.2)
  have hL : ∀ g ∈ H, ∀ b, (ρ g).val.col b ∈ L := fun g hg b => by
    obtain ⟨x, hx, h1⟩ := Set.mem_iUnion₂.1 (hT (Set.mem_univ ⟨g, hg⟩))
    have e : ρ g = ρ x * ρ (x⁻¹ * ⟨g, hg⟩ : H) := by
      rw [← hm _ x.2 _ (Subtype.prop _)]; simp
    have i : ∀ c, (ρ (x⁻¹ * ⟨g, hg⟩ : H)).val c b ∈ Ol p := fun c => by
      have h2 := IsUltrametricDist.norm_add_le_max
        (((ρ (x⁻¹ * ⟨g, hg⟩ : H)).val - 1) c b) ((1 : Matrix (Fin n) (Fin n) (Ql p)) c b)
      rw [Matrix.sub_apply, sub_add_cancel] at h2
      refine mem_integers_iff_norm_le_one₈.2 (h2.trans (max_le (h1 c b).le ?_))
      rw [Matrix.one_apply]; split_ifs <;> simp
    have e2 : (ρ g).val.col b = ∑ c, (⟨_, i c⟩ : Ol p) • (ρ x).val.col c := by
      ext a
      rw [e, Units.val_mul, Matrix.col_apply, Matrix.mul_apply, Finset.sum_apply]
      exact Finset.sum_congr rfl fun c _ => mul_comm _ _
    rw [e2]
    exact sum_mem fun c _ => L.smul_mem _ (Submodule.subset_span ⟨(⟨x, hx⟩, c), rfl⟩)
  have st : ∀ g ∈ H, ∀ v ∈ L, (ρ g).val *ᵥ v ∈ L := fun g hg v hv => by
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨c, rfl⟩ := hv
      have := hL _ (mul_mem hg c.1.1.2) c.2
      rwa [hm _ hg _ c.1.1.2] at this
    | zero => simp
    | add x y _ _ a b => rw [Matrix.mulVec_add]; exact add_mem a b
    | smul c x _ a => rw [Matrix.mulVec_smul]; exact L.smul_mem _ a
  have : Module.Finite (Ol p) L := Module.Finite.span_of_finite _ (Set.finite_range _)
  have : Module.Flat (Ol p) L := Module.Flat.flat_iff_torsion_eq_bot_of_isBezout.2
    (Submodule.isTorsionFree_iff_torsion_eq_bot.1 inferInstance)
  have : Module.Free (Ol p) L := Module.free_of_flat_of_isLocalRing
  let b := Module.Free.chooseBasis (Ol p) L
  have li : LinearIndependent (Ql p) fun i => (b i : Fin n → Ql p) :=
    (LinearIndependent.iff_fractionRing (Ol p) (Ql p)).1 (b.linearIndependent.map' L.subtype L.ker_subtype)
  have sp : ∀ v (hv : v ∈ L), v = ∑ i, (b.repr ⟨v, hv⟩ i : Ql p) • (b i : Fin n → Ql p) := fun v hv => by
    have := congrArg L.subtype (b.sum_repr ⟨v, hv⟩)
    rw [map_sum] at this
    exact this.symm
  let B₀ := Module.Basis.mk li (by
    rw [← (Pi.basisFun (Ql p) (Fin n)).span_eq, Submodule.span_le]
    rintro _ ⟨c, rfl⟩
    have := hL 1 H.one_mem c
    rw [hone] at this
    have e : Pi.basisFun (Ql p) (Fin n) c = (1 : GL (Fin n) (Ql p)).val.col c := by
      ext a; simp [Matrix.one_apply, Pi.single_apply]
    rw [e, sp _ this]
    exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  let e := B₀.indexEquiv (Pi.basisFun (Ql p) (Fin n))
  let B := B₀.reindex e
  have hB : ∀ i, B i = b (e.symm i) := fun i => by simp [B, B₀]
  refine ⟨⟨B.toMatrix (Pi.basisFun _ _), (Pi.basisFun _ _).toMatrix B, by simp, by simp⟩,
    fun g hg a c => ?_⟩
  have h2 : (ρ g).val * (Pi.basisFun _ _).toMatrix B = (Pi.basisFun _ _).toMatrix B *
      Matrix.of fun a c => (b.repr ⟨_, st g hg _ (b (e.symm c)).2⟩ (e.symm a) : Ql p) := by
    ext a c
    have h1 := congrFun (sp _ (st g hg _ (b (e.symm c)).2)) a
    rw [Finset.sum_apply, ← e.symm.sum_comp] at h1
    simp only [Matrix.mul_apply, Module.Basis.toMatrix_apply, Pi.basisFun_repr, hB, Matrix.of_apply]
    exact h1.trans (Finset.sum_congr rfl fun c _ => mul_comm _ _)
  simp only [Units.val_mul, Units.inv_mk, mul_assoc, h2]
  rw [← mul_assoc, Module.Basis.toMatrix_mul_toMatrix_flip, one_mul]
  exact Subtype.prop _

end DeRhamReciprocity.F.StableLatticeExistence
end
end
section

open scoped Matrix
open Polynomial

noncomputable section
namespace DeRhamReciprocity
namespace CharpolyScalingSeparable

section gen
variable {R S : Type*} [CommRing R] [CommRing S] {a : Type*} [Fintype a] [DecidableEq a]

def dd (M : Matrix a a R) : R := (aeval M (derivative M.charpoly)).det

theorem charpolyDiscr_map (φ : R →+* S) (M : Matrix a a R) : φ (dd M) = dd (M.map φ) := by
  have h : (algebraMap S (Matrix a a S)).comp φ = (φ.mapMatrix).comp (algebraMap R (Matrix a a R)) := by
    ext r i j
    simp [Matrix.algebraMap_matrix_apply]
    split_ifs <;> simp
  have h2 := Polynomial.map_aeval_eq_aeval_map h (derivative M.charpoly) M
  unfold dd
  rw [RingHom.map_det, h2, RingHom.mapMatrix_apply, Matrix.charpoly_map, Polynomial.derivative_map]

end gen

universe u
variable {F : Type u} [Field F] {a : Type*} [Fintype a] [DecidableEq a]

theorem separable_charpoly_of_discr_ne_zero [IsAlgClosed F] (M : Matrix a a F) (h : dd M ≠ 0) : M.charpoly.Separable := by
  unfold Polynomial.Separable
  rw [Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed F F]
  intro r
  by_contra hc
  push Not at hc
  obtain ⟨h1, h2⟩ := hc
  have hr : r ∈ spectrum F M := Matrix.mem_spectrum_iff_isRoot_charpoly.2 (by simpa [Polynomial.IsRoot] using h1)
  have h3 : (derivative M.charpoly).eval r ∈ spectrum F (aeval M (derivative M.charpoly)) :=
    spectrum.subset_polynomial_aeval M (derivative M.charpoly) ⟨r, hr, rfl⟩
  have h4 : (derivative M.charpoly).eval r = 0 := by simpa using h2
  rw [h4, spectrum.zero_mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at h3
  exact h3 h

theorem dd_ne_zero_of_separable_charpoly (M : Matrix a a F) (h : M.charpoly.Separable) : dd M ≠ 0 := by
  obtain ⟨u, v, huv⟩ := h
  have h1 := congrArg (aeval M) huv
  rw [map_add, map_mul, map_mul, Matrix.aeval_self_charpoly, mul_zero, zero_add, map_one] at h1
  have h2 := congrArg Matrix.det h1
  rw [Matrix.det_mul, Matrix.det_one] at h2
  intro h0
  unfold dd at h0
  rw [h0, mul_zero] at h2
  exact zero_ne_one h2

theorem ex_eig [IsAlgClosed F] (M : Matrix a a F) :
    ∃ (i : Type u) (_ : Fintype i) (l : i → F), M.charpoly = ∏ k, (X - C (l k)) := by
  classical
  refine ⟨M.charpoly.roots.ToType, inferInstance, fun x => (x : F), ?_⟩
  have h1 := (IsAlgClosed.splits M.charpoly).eq_prod_roots_of_monic (Matrix.charpoly_monic M)
  have h2 : ∏ k : M.charpoly.roots.ToType, (X - C (k : F)) =
      (M.charpoly.roots.map fun r => X - C r).prod := by
    conv_rhs => rw [← Multiset.map_univ_coe M.charpoly.roots, Multiset.map_map]
    rfl
  rw [h2]
  exact h1

theorem charpoly_smul_eq {i : Type*} [Fintype i] (M : Matrix a a F) (l : i → F) (t : F) (ht : t ≠ 0)
    (h : M.charpoly = ∏ k, (X - C (l k))) : (t • M).charpoly = ∏ k, (X - C (t * l k)) := by
  have hc : Fintype.card i = Fintype.card a := by
    have := congrArg natDegree h
    rw [Matrix.charpoly_natDegree_eq_dim, natDegree_prod_of_monic _ _ (fun k _ => monic_X_sub_C _)] at this
    simpa using this.symm
  have ht' : (C t⁻¹ : F[X]) ≠ 0 := by simpa using ht
  let φ : F[X] →+* F[X] := compRingHom (C t⁻¹ * X)
  have e : ∀ z : F, (C t⁻¹ : F[X]) * C (t * z) = C z := fun z => by rw [← C_mul, inv_mul_cancel_left₀ ht]
  have h1 : φ M.charpoly = (C t⁻¹) ^ Fintype.card a * (t • M).charpoly := by
    have h2 : φ.mapMatrix M.charmatrix = (C t⁻¹ : F[X]) • (t • M).charmatrix := by
      ext p q
      by_cases hpq : p = q
      · subst hpq
        simp [φ, Matrix.charmatrix_apply, mul_sub, -map_mul, -C_mul, e]
      · simp [φ, Matrix.charmatrix_apply, hpq, mul_sub, -map_mul, -C_mul, e]
    unfold Matrix.charpoly
    rw [RingHom.map_det, h2, Matrix.det_smul]
  have h3 : φ M.charpoly = (C t⁻¹) ^ Fintype.card a * ∏ k, (X - C (t * l k)) := by
    rw [h, map_prod, ← hc, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    simp [φ, mul_sub, -map_mul, -C_mul, e]
  rw [h1] at h3
  exact mul_left_cancel₀ (pow_ne_zero _ ht') h3

theorem sep_smul [IsAlgClosed F] (M : Matrix a a F) (t : F) (ht : t ≠ 0) (h : M.charpoly.Separable) :
    (t • M).charpoly.Separable := by
  obtain ⟨i, _, l, hl⟩ := ex_eig M
  rw [charpoly_smul_eq M l t ht hl, separable_prod_X_sub_C_iff]
  rw [hl, separable_prod_X_sub_C_iff] at h
  exact fun x y hxy => h (mul_left_cancel₀ ht hxy)

end CharpolyScalingSeparable
end DeRhamReciprocity
end
end
section

open scoped Matrix
open Polynomial

noncomputable section
namespace DeRhamReciprocity
namespace KroneckerSpanIrreducible
open CharpolyScalingSeparable
universe u

section gen
variable {R S : Type*} [CommRing R] [CommRing S] {n m : ℕ}

def kr (y : Matrix (Fin n) (Fin n) R) (x : Matrix (Fin m) (Fin m) R) : Matrix (Fin (n * m)) (Fin (n * m)) R :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv (Matrix.kroneckerMap (· * ·) y x)

theorem kronecker_map_ringHom (φ : R →+* S) (y : Matrix (Fin n) (Fin n) R) (x : Matrix (Fin m) (Fin m) R) :
    (kr y x).map φ = kr (y.map φ) (x.map φ) := by
  ext i j
  simp [kr, Matrix.kroneckerMap_apply]

end gen

variable {F : Type u} [Field F] {n m : ℕ} {a : Type*} [Fintype a] [DecidableEq a] {σ : Type*}

theorem linearForm_eq_sum_single (φ : Matrix a a F →ₗ[F] F) (Y : Matrix a a F) :
    φ Y = ∑ i, ∑ j, Y i j * φ (Matrix.single i j 1) := by
  conv_lhs => rw [Y.matrix_eq_sum_single]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have : Matrix.single i j (Y i j) = Y i j • Matrix.single i j (1 : F) := by
    rw [Matrix.smul_single]; simp
  rw [this, map_smul, smul_eq_mul]

def lfp (φ : Matrix a a F →ₗ[F] F) (M : Matrix a a (MvPolynomial σ F)) : MvPolynomial σ F :=
  ∑ i, ∑ j, MvPolynomial.C (φ (Matrix.single i j 1)) * M i j

theorem eval_lfp (φ : Matrix a a F →ₗ[F] F) (M : Matrix a a (MvPolynomial σ F)) (v : σ → F) :
    MvPolynomial.eval v (lfp φ M) = φ (M.map (MvPolynomial.eval v)) := by
  rw [linearForm_eq_sum_single φ (M.map _)]
  simp [lfp, map_sum, mul_comm]

def gm (f : a → a → σ) : Matrix a a (MvPolynomial σ F) := Matrix.of fun i j => MvPolynomial.X (f i j)

theorem gm_map (f : a → a → σ) (v : σ → F) :
    (gm f : Matrix a a (MvPolynomial σ F)).map (MvPolynomial.eval v) = Matrix.of fun i j => v (f i j) := by
  ext i j
  simp [gm]

theorem cm_map (y : Matrix a a F) (v : σ → F) :
    (y.map (MvPolynomial.C : F →+* MvPolynomial σ F)).map (MvPolynomial.eval v) = y := by
  ext i j
  simp

theorem lin_zero [CharZero F] (ψ : Matrix a a F →ₗ[F] F) (E : MvPolynomial (a × a) F) (hE : E ≠ 0)
    (hz : ∀ x : Matrix a a F, x.det ≠ 0 → ψ x * MvPolynomial.eval (fun q => x q.1 q.2) E = 0) : ψ = 0 := by
  haveI : Infinite F := Infinite.of_injective _ (Nat.cast_injective (R := F))
  let G : Matrix a a (MvPolynomial (a × a) F) := gm fun i j => (i, j)
  have hG : ∀ x : Matrix a a F, G.map (MvPolynomial.eval fun q => x q.1 q.2) = x := fun x => by
    rw [gm_map]; rfl
  have hd : ∀ x : Matrix a a F, MvPolynomial.eval (fun q => x q.1 q.2) G.det = x.det := fun x => by
    rw [RingHom.map_det]
    exact congrArg Matrix.det (hG x)
  have h0 : lfp ψ G * E * G.det = 0 := by
    refine MvPolynomial.funext fun v => ?_
    let x : Matrix a a F := Matrix.of fun i j => v (i, j)
    have hv : v = fun q => x q.1 q.2 := rfl
    rw [hv, map_zero, map_mul, map_mul, hd, eval_lfp, hG]
    by_cases h : x.det = 0
    · rw [h, mul_zero]
    · rw [hz x h, zero_mul]
  have h1 : G.det ≠ 0 := fun h => by
    have := hd 1
    rw [h] at this
    simp at this
  have h2 : lfp ψ G = 0 := by
    rcases mul_eq_zero.1 h0 with h | h
    · exact (mul_eq_zero.1 h).resolve_right hE
    · exact absurd h h1
  ext1 x
  have := eval_lfp ψ G fun q => x q.1 q.2
  rw [h2, hG, map_zero] at this
  simpa using this.symm

def krL (y : Matrix (Fin n) (Fin n) F) : Matrix (Fin m) (Fin m) F →ₗ[F] Matrix (Fin (n * m)) (Fin (n * m)) F where
  toFun := kr y
  map_add' a b := by ext i j; simp [kr, Matrix.kroneckerMap_apply, mul_add]
  map_smul' t b := by ext i j; simp [kr, Matrix.kroneckerMap_apply, mul_left_comm]

def krR (x : Matrix (Fin m) (Fin m) F) : Matrix (Fin n) (Fin n) F →ₗ[F] Matrix (Fin (n * m)) (Fin (n * m)) F where
  toFun y := kr y x
  map_add' a b := by ext i j; simp [kr, Matrix.kroneckerMap_apply, add_mul]
  map_smul' t b := by ext i j; simp [kr, Matrix.kroneckerMap_apply, mul_assoc]

theorem kronecker_smul_right₃ (y : Matrix (Fin n) (Fin n) F) (x : Matrix (Fin m) (Fin m) F) (t : F) :
    kr y (t • x) = t • kr y x := (krL y).map_smul t x

theorem charpoly_kronecker_diagonal (y : Matrix (Fin n) (Fin n) F) (t : Fin m → F) :
    (kr y (Matrix.diagonal t)).charpoly = ∏ k, (t k • y).charpoly := by
  have h1 : Matrix.kroneckerMap (· * ·) y (Matrix.diagonal t) = Matrix.blockDiagonal fun k => t k • y := by
    ext ⟨i, k⟩ ⟨j, l⟩
    by_cases h : k = l
    · subst h; simp [Matrix.blockDiagonal_apply, mul_comm]
    · simp [Matrix.blockDiagonal_apply, h]
  have h2 : (Matrix.blockDiagonal fun k => t k • y).charmatrix =
      Matrix.blockDiagonal fun k => (t k • y).charmatrix := by
    ext ⟨i, k⟩ ⟨j, l⟩
    by_cases h : k = l
    · subst h
      by_cases h' : i = j
      · subst h'; simp [Matrix.blockDiagonal_apply, Matrix.charmatrix_apply]
      · simp [Matrix.blockDiagonal_apply, Matrix.charmatrix_apply, h']
    · simp [Matrix.blockDiagonal_apply, Matrix.charmatrix_apply, h]
  unfold kr
  rw [Matrix.charpoly_reindex, h1]
  unfold Matrix.charpoly
  rw [h2, Matrix.det_blockDiagonal]

theorem exists_t [CharZero F] {i b : Type*} [Fintype i] [Fintype b] (l : i → F) (hl : Function.Injective l)
    (h0 : ∀ k, l k ≠ 0) : ∃ t : b → F, (∀ k, t k ≠ 0) ∧ Function.Injective fun q : i × b => t q.2 * l q.1 := by
  classical
  haveI : Infinite F := Infinite.of_injective _ (Nat.cast_injective (R := F))
  let fac : i × b → i × b → MvPolynomial b F := fun q r => if q = r then 1 else
    MvPolynomial.X q.2 * MvPolynomial.C (l q.1) - MvPolynomial.X r.2 * MvPolynomial.C (l r.1)
  let P : MvPolynomial b F := (∏ k, MvPolynomial.X k) * ∏ q, ∏ r, fac q r
  have hf : ∀ q r, fac q r ≠ 0 := fun q r h => by
    by_cases hqr : q = r
    · simp [fac, hqr] at h
    · simp only [fac, if_neg hqr] at h
      by_cases h2 : q.2 = r.2
      · have h3 := congrArg (MvPolynomial.eval fun _ => (1 : F)) h
        simp at h3
        have : q.1 = r.1 := hl (sub_eq_zero.1 h3)
        exact hqr (Prod.ext this h2)
      · have h3 := congrArg (MvPolynomial.eval (Pi.single q.2 (1 : F))) h
        simp [Pi.single_apply, Ne.symm h2] at h3
        exact h0 _ h3
  have hP : P ≠ 0 := mul_ne_zero (Finset.prod_ne_zero_iff.2 fun k _ => MvPolynomial.X_ne_zero k)
    (Finset.prod_ne_zero_iff.2 fun q _ => Finset.prod_ne_zero_iff.2 fun r _ => hf q r)
  obtain ⟨t, ht⟩ : ∃ t, MvPolynomial.eval t P ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hP (MvPolynomial.funext fun t => by simpa using hc t)
  simp only [P, map_mul, map_prod] at ht
  have h1 := left_ne_zero_of_mul ht
  have h2 := right_ne_zero_of_mul ht
  refine ⟨t, fun k => by
    have := Finset.prod_ne_zero_iff.1 h1 k (Finset.mem_univ _)
    simpa using this, fun q r hqr => ?_⟩
  by_contra hne
  have := Finset.prod_ne_zero_iff.1 (Finset.prod_ne_zero_iff.1 h2 q (Finset.mem_univ _)) r (Finset.mem_univ _)
  simp only [fac, if_neg hne] at this
  apply this
  simp only [map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C]
  exact sub_eq_zero.2 hqr

theorem exists_reg [CharZero F] [IsAlgClosed F] (y : Matrix (Fin n) (Fin n) F) (hs : y.charpoly.Separable)
    (hd : y.det ≠ 0) : ∃ x : Matrix (Fin m) (Fin m) F, (kr y x).charpoly.Separable := by
  obtain ⟨i, _, l, hl⟩ := ex_eig y
  have hinj : Function.Injective l := by
    rw [hl, separable_prod_X_sub_C_iff] at hs
    exact hs
  have h0 : ∀ k, l k ≠ 0 := fun k hk => by
    have h1 : (0 : F) ∈ spectrum F y := by
      rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hl, Polynomial.IsRoot, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])
    rw [spectrum.zero_mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at h1
    exact h1 hd
  obtain ⟨t, ht, hti⟩ := exists_t (b := Fin m) l hinj h0
  refine ⟨Matrix.diagonal t, ?_⟩
  rw [charpoly_kronecker_diagonal]
  have h1 : ∀ k, (t k • y).charpoly = ∏ j, (X - C (t k * l j)) := fun k => charpoly_smul_eq y l _ (ht k) hl
  simp only [h1]
  rw [← Fintype.prod_prod_type', separable_prod_X_sub_C_iff]
  intro q r hqr
  have := @hti (q.2, q.1) (r.2, r.1) hqr
  exact Prod.ext (congrArg Prod.snd this) (congrArg Prod.fst this)

theorem kronecker_single_single (i j : Fin n) (k l : Fin m) :
    kr (Matrix.single i j (1 : F)) (Matrix.single k l 1) =
      Matrix.single (finProdFinEquiv (i, k)) (finProdFinEquiv (j, l)) 1 := by
  ext c d
  obtain ⟨⟨c1, c2⟩, rfl⟩ := finProdFinEquiv.surjective c
  obtain ⟨⟨d1, d2⟩, rfl⟩ := finProdFinEquiv.surjective d
  simp only [kr, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Matrix.kroneckerMap_apply, Matrix.single_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
  by_cases h1 : i = c1 <;> by_cases h2 : j = d1 <;> by_cases h3 : k = c2 <;> by_cases h4 : l = d2 <;>
    simp [h1, h2, h3, h4]

theorem eq_zero_of_forall_kronecker (φ : Matrix (Fin (n * m)) (Fin (n * m)) F →ₗ[F] F)
    (h : ∀ y x, φ (kr y x) = 0) : φ = 0 := by
  ext1 Y
  rw [linearForm_eq_sum_single φ Y]
  refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => ?_
  obtain ⟨⟨c1, c2⟩, rfl⟩ := finProdFinEquiv.surjective c
  obtain ⟨⟨d1, d2⟩, rfl⟩ := finProdFinEquiv.surjective d
  rw [← kronecker_single_single, h, mul_zero]

theorem mem_of_dual (V : Submodule F (Matrix a a F)) (Y : Matrix a a F)
    (h : ∀ φ : Matrix a a F →ₗ[F] F, (∀ y ∈ V, φ y = 0) → φ Y = 0) : Y ∈ V := by
  rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := V), Submodule.mem_dualCoannihilator]
  exact fun φ hφ => h φ ((Submodule.mem_dualAnnihilator φ).1 hφ)

theorem span_top (T : Set (Matrix a a F)) (h : ∀ φ : Matrix a a F →ₗ[F] F, (∀ y ∈ T, φ y = 0) → φ = 0) :
    Submodule.span F T = ⊤ := by
  rw [eq_top_iff]
  intro Y _
  refine mem_of_dual _ Y fun φ hφ => ?_
  have : φ = 0 := h φ fun y hy => hφ y (Submodule.subset_span hy)
  simp [this]

theorem ex_scale [IsAlgClosed F] (hm : 0 < m) (x u : Matrix (Fin m) (Fin m) F) (hx : x.det ≠ 0) (hu : u.det ≠ 0) :
    ∃ (t : F) (s : Matrix (Fin m) (Fin m) F), t ≠ 0 ∧ s.det = 1 ∧ t • x = u * s := by
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (u.det / x.det) hm
  have ht0 : t ≠ 0 := fun h => by
    rw [h, zero_pow hm.ne'] at ht
    exact div_ne_zero hu hx ht.symm
  have hU : IsUnit u.det := isUnit_iff_ne_zero.2 hu
  refine ⟨t, u⁻¹ * (t • x), ht0, ?_, (Matrix.mul_nonsing_inv_cancel_left _ _ hU).symm⟩
  rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_nonsing_inv, Fintype.card_fin, ht]
  rw [Ring.inverse_eq_inv']
  field_simp

theorem core' [CharZero F] [IsAlgClosed F] (φ : Matrix (Fin (n * m)) (Fin (n * m)) F →ₗ[F] F)
    (y : Matrix (Fin n) (Fin n) F) (hz : ∀ x : Matrix (Fin m) (Fin m) F, x.det ≠ 0 → φ (kr y x) = 0)
    (x : Matrix (Fin m) (Fin m) F) : φ (kr y x) = 0 := by
  have := lin_zero (φ ∘ₗ krL y) 1 one_ne_zero fun x hx => by
    simpa [krL] using hz x hx
  exact congrArg (· x) this

theorem core [CharZero F] [IsAlgClosed F] (φ : Matrix (Fin (n * m)) (Fin (n * m)) F →ₗ[F] F)
    (y y' : Matrix (Fin n) (Fin n) F) (hs : y'.charpoly.Separable) (hd : y'.det ≠ 0)
    (hz : ∀ x : Matrix (Fin m) (Fin m) F, x.det ≠ 0 → φ (kr y x) * dd (kr y' x) = 0)
    (x : Matrix (Fin m) (Fin m) F) : φ (kr y x) = 0 := by
  let G : Matrix (Fin m) (Fin m) (MvPolynomial (Fin m × Fin m) F) := gm fun i j => (i, j)
  let E : MvPolynomial (Fin m × Fin m) F := dd (kr (y'.map MvPolynomial.C) G)
  have hE : ∀ x : Matrix (Fin m) (Fin m) F, MvPolynomial.eval (fun q => x q.1 q.2) E = dd (kr y' x) := fun x => by
    rw [charpolyDiscr_map, kronecker_map_ringHom, cm_map, gm_map]
    rfl
  have hE0 : E ≠ 0 := fun h => by
    obtain ⟨x, hx⟩ := exists_reg (m := m) y' hs hd
    have := hE x
    rw [h, map_zero] at this
    exact dd_ne_zero_of_separable_charpoly _ hx this.symm
  have := lin_zero (φ ∘ₗ krL y) E hE0 fun x hx => by
    rw [hE]
    exact hz x hx
  exact congrArg (· x) this

theorem irr_of_span (T : Set (Matrix (Fin n) (Fin n) F)) (hT : Submodule.span F T = ⊤)
    (V : Submodule F (Fin n → F)) (hV : ∀ M ∈ T, ∀ v ∈ V, M *ᵥ v ∈ V) : V = ⊥ ∨ V = ⊤ := by
  let U : Submodule F (Matrix (Fin n) (Fin n) F) :=
    { carrier := {M | ∀ v ∈ V, M *ᵥ v ∈ V}
      add_mem' := fun {A B} hA hB v hv => by
        rw [Matrix.add_mulVec]; exact V.add_mem (hA v hv) (hB v hv)
      zero_mem' := fun v _ => by simp
      smul_mem' := fun c A hA v hv => by
        rw [Matrix.smul_mulVec]; exact V.smul_mem c (hA v hv) }
  have hU : U = ⊤ := top_le_iff.1 (hT ▸ Submodule.span_le.2 fun M hM => hV M hM)
  by_cases hb : V = ⊥
  · exact Or.inl hb
  right
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff V).1 hb
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hv0
  have hi' : v i ≠ 0 := by simpa using hi
  rw [eq_top_iff]
  intro w _
  have hM : (Matrix.of fun a b => if b = i then w a / v i else 0 : Matrix (Fin n) (Fin n) F) ∈ U := hU ▸ Submodule.mem_top
  have := hM v hv
  have h2 : (Matrix.of fun a b => if b = i then w a / v i else 0 : Matrix (Fin n) (Fin n) F) *ᵥ v = w := by
    ext c
    simp [Matrix.mulVec, dotProduct, hi']
  rwa [h2] at this

end KroneckerSpanIrreducible
end DeRhamReciprocity
end
end
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity
namespace TracelessConjugationIrreducible
open KroneckerSpanIrreducible
universe u
variable {F : Type u} [Field F] [CharZero F] {a : Type*} [Fintype a] [DecidableEq a]

abbrev ee (i j : a) : Matrix a a F := Matrix.single i j 1

section stable
variable (V : Submodule F (Matrix a a F))
  (hV : ∀ s : Matrix a a F, s.det = 1 → ∀ Y ∈ V, s * Y * s⁻¹ ∈ V)
include hV

theorem conj_mem {i j : a} (h : i ≠ j) (c : F) {Y : Matrix a a F} (hY : Y ∈ V) :
    Y + c • (ee i j * Y - Y * ee i j) - (c * c) • (ee i j * Y * ee i j) ∈ V := by
  have h1 : (Matrix.transvection i j c).det = 1 := Matrix.det_transvection_of_ne i j h c
  have h4 : ∀ d : F, Matrix.transvection i j d = 1 + d • ee i j := fun d => by
    simp [Matrix.transvection, ee, Matrix.smul_single]
  have hee : (ee i j * ee i j : Matrix a a F) = 0 := by
    simp [ee, Matrix.single_mul_single_of_ne, h.symm]
  have h2 : (Matrix.transvection i j c)⁻¹ = Matrix.transvection i j (-c) := by
    apply Matrix.inv_eq_right_inv
    rw [h4, h4]
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, hee, smul_zero]
    simp
  have h3 := hV _ h1 Y hY
  rw [h2] at h3
  rw [h4, h4] at h3
  convert h3 using 1
  simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, neg_smul,
    mul_neg, smul_neg, smul_smul]
  abel

theorem commutator_elementary_mem {i j : a} (h : i ≠ j) {Y : Matrix a a F} (hY : Y ∈ V) : ee i j * Y - Y * ee i j ∈ V := by
  have h1 := conj_mem V hV h 1 hY
  have h2 := conj_mem V hV h (-1) hY
  have h3 := V.sub_mem h1 h2
  have h4 := V.smul_mem (2⁻¹ : F) h3
  convert h4 using 1
  generalize ee i j * Y - Y * ee i j = B₀
  generalize ee i j * Y * ee i j = C₀
  match_scalars <;> norm_num

theorem entry_smul_elementary_mem {i j : a} (h : i ≠ j) {Y : Matrix a a F} (hY : Y ∈ V) : Y j i • (ee i j : Matrix a a F) ∈ V := by
  have h1 := conj_mem V hV h 1 hY
  have h2 := commutator_elementary_mem V hV h hY
  have h3 : Y + (1 : F) • (ee i j * Y - Y * ee i j) - ((1 : F) * 1) • (ee i j * Y * ee i j) -
      Y - (ee i j * Y - Y * ee i j) = - (Y j i • (ee i j : Matrix a a F)) := by
    rw [Matrix.single_mul_mul_single]
    simp only [one_smul, mul_one, one_mul, Matrix.smul_single, smul_eq_mul]
    abel
  have h4 := V.sub_mem (V.sub_mem h1 hY) h2
  rw [h3] at h4
  simpa using V.neg_mem h4

theorem e_mem_of {X : Matrix a a F} (hX : X ∈ V) (h0 : X ≠ 0) (ht : X.trace = 0) : ∃ i j, i ≠ j ∧ ee i j ∈ V := by
  by_cases hoff : ∃ i j, i ≠ j ∧ X j i ≠ 0
  · obtain ⟨i, j, hij, hne⟩ := hoff
    exact ⟨i, j, hij, (V.smul_mem_iff hne).1 (entry_smul_elementary_mem V hV hij hX)⟩
  push Not at hoff
  have hdiag : X = Matrix.diagonal fun i => X i i := by
    ext i j
    by_cases h : i = j
    · subst h; simp
    · simp [h, hoff j i (Ne.symm h)]
  have hne : ∃ i, X i i ≠ 0 := by
    by_contra hc
    push Not at hc
    apply h0
    rw [hdiag]
    simp [hc]
  obtain ⟨i, hi⟩ := hne
  have hj : ∃ j, X j j ≠ X i i := by
    by_contra hc
    push Not at hc
    have hT : X.trace = Fintype.card a * X i i := by
      simp [Matrix.trace, hc]
    rw [ht] at hT
    have : Nonempty a := ⟨i⟩
    have hc0 : (Fintype.card a : F) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    exact (mul_ne_zero hc0 hi) hT.symm
  obtain ⟨j, hj⟩ := hj
  have hij : i ≠ j := fun h => hj (by rw [h])
  have h1 := commutator_elementary_mem V hV hij hX
  have h2 : ee i j * X - X * ee i j = (X j j - X i i) • (ee i j : Matrix a a F) := by
    conv_lhs => rw [hdiag]
    ext p q
    simp [Matrix.single_apply, Matrix.diagonal_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, sub_mul]
    by_cases h3 : i = p <;> by_cases h4 : j = q <;> simp [h3, h4]
  rw [h2] at h1
  exact ⟨i, j, hij, (V.smul_mem_iff (sub_ne_zero.2 hj)).1 h1⟩

theorem e_swap {i j : a} (h : i ≠ j) (hE : ee i j ∈ V) : ee j i ∈ V ∧ (ee j j - ee i i : Matrix a a F) ∈ V := by
  have h1 := commutator_elementary_mem V hV h.symm hE
  have h2 : ee j i * ee i j - ee i j * ee j i = (ee j j - ee i i : Matrix a a F) := by
    simp [ee, Matrix.single_mul_single_same]
  rw [h2] at h1
  refine ⟨?_, h1⟩
  have h3 := commutator_elementary_mem V hV h.symm h1
  have h4 : ee j i * (ee j j - ee i i) - (ee j j - ee i i) * ee j i = (-2 : F) • (ee j i : Matrix a a F) := by
    simp [ee, mul_sub, sub_mul, Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne, h, h.symm]
    ext p q
    simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.single_apply]
    split_ifs <;> norm_num
  rw [h4] at h3
  exact (V.smul_mem_iff (by norm_num)).1 h3

theorem e_step {i j k : a} (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) (hE : ee i j ∈ V) : ee i k ∈ V := by
  have h1 := commutator_elementary_mem V hV hjk hE
  have h2 : ee j k * ee i j - ee i j * ee j k = -(ee i k : Matrix a a F) := by
    simp [ee, Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne, hki]
  rw [h2] at h1
  simpa using V.neg_mem h1

theorem e_all {i j k l : a} (hij : i ≠ j) (hE : ee i j ∈ V) (hkl : k ≠ l) : ee k l ∈ V := by
  obtain ⟨b, hb, hbl⟩ : ∃ b, b ≠ l ∧ ee b l ∈ V := by
    by_cases h1 : l = j
    · exact ⟨i, h1 ▸ hij, h1 ▸ hE⟩
    by_cases h2 : l = i
    · exact ⟨j, fun h => hij (h2.symm.trans h.symm), h2 ▸ (e_swap V hV hij hE).1⟩
    · exact ⟨i, Ne.symm h2, e_step V hV hij (Ne.symm h1) h2 hE⟩
  by_cases h3 : k = b
  · exact h3 ▸ hbl
  have h4 := (e_swap V hV hb hbl).1
  exact (e_swap V hV (Ne.symm hkl) (e_step V hV (Ne.symm hb) (Ne.symm h3) hkl h4)).1

theorem sl_irr {X : Matrix a a F} (hX : X ∈ V) (h0 : X ≠ 0) (hsl : ∀ Y ∈ V, Y.trace = 0) (Y : Matrix a a F)
    (hY : Y.trace = 0) : Y ∈ V := by
  obtain ⟨i, j, hij, hE⟩ := e_mem_of V hV hX h0 (hsl X hX)
  have hall : ∀ k l, k ≠ l → ee k l ∈ V := fun k l h => e_all V hV hij hE h
  refine mem_of_dual V Y fun φ hφ => ?_
  have h1 : ∀ k l, k ≠ l → φ (ee k l) = 0 := fun k l h => hφ _ (hall k l h)
  have h2 : ∀ k, φ (ee k k) = φ (ee i i) := fun k => by
    by_cases h : k = i
    · rw [h]
    · have := hφ _ (e_swap V hV (Ne.symm h) (hall i k (Ne.symm h))).2
      rw [map_sub] at this
      exact sub_eq_zero.1 this
  rw [linearForm_eq_sum_single φ Y]
  have h3 : ∀ k, ∑ l, Y k l * φ (Matrix.single k l 1) = Y k k * φ (ee i i) := fun k => by
    rw [Finset.sum_eq_single k (fun l _ hl => by rw [h1 k l (Ne.symm hl), mul_zero]) (by simp), h2 k]
  simp only [h3]
  rw [← Finset.sum_mul]
  have : ∑ k, Y k k = 0 := hY
  rw [this, zero_mul]

end stable

theorem sl_zero [IsAlgClosed F] {m : ℕ} (hm : 0 < m) (ψ : Matrix (Fin m) (Fin m) F →ₗ[F] F)
    (h : ∀ s : Matrix (Fin m) (Fin m) F, s.det = 1 → ψ s = 0) : ψ = 0 := by
  refine lin_zero ψ 1 one_ne_zero fun x hx => ?_
  obtain ⟨t, s, ht, hs, hts⟩ := ex_scale hm x 1 hx (by simp)
  rw [one_mul] at hts
  have h1 := h s hs
  rw [← hts, map_smul, smul_eq_mul] at h1
  rw [(mul_eq_zero.1 h1).resolve_left ht, zero_mul]

end TracelessConjugationIrreducible
end DeRhamReciprocity
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity
namespace JointDensityTwoBlocks
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open CharpolyScalingSeparable KroneckerSpanIrreducible TracelessConjugationIrreducible
variable {p n m : ℕ} [Fact p.Prime]

theorem eps_id : eps p 1 = 1 := by
  have h : AlgEquiv.toRingEquiv (1 : G) = (1 : Qb ≃+* Qb) := rfl
  simp [eps, h]

theorem one_mem_cyclotomicTowerGalois (K : Fld) : (1 : G) ∈ CyclotomicTowerGalois p K := ⟨one_mem _, eps_id⟩

theorem gen_mul' {K : Fld} {r : Rep n (Ol p)} (h : IsRep (Gal K) r) {a b : G} (ha : a ∈ Gal K) (hb : b ∈ Gal K) :
    gen r (a * b) = gen r a * gen r b := by
  simp only [gen, h.1 a ha b hb, map_mul]

theorem gen_id {K : Fld} {r : Rep n (Ol p)} (h : IsRep (Gal K) r) : gen r 1 = 1 := by
  have h1 := gen_mul' h (one_mem _) (one_mem _)
  rw [mul_one] at h1
  exact mul_eq_left.1 h1.symm

theorem det_gen (r : Rep n (Ol p)) (g : G) : ((gen r g).val).det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).1 (gen r g).isUnit).ne_zero

variable (p n m) in
def firstBlockGenericMatrix : Matrix (Fin m) (Fin m) (MvPolynomial ((Fin m × Fin m) ⊕ (Fin n × Fin n)) (Ql p)) :=
  gm fun i j => Sum.inl (i, j)
variable (p n m) in
def secondBlockGenericMatrix : Matrix (Fin n) (Fin n) (MvPolynomial ((Fin m × Fin m) ⊕ (Fin n × Fin n)) (Ql p)) :=
  gm fun i j => Sum.inr (i, j)

theorem gX_map_eval_co2 (x : Matrix (Fin m) (Fin m) (Ql p)) (y : Matrix (Fin n) (Fin n) (Ql p)) :
    (firstBlockGenericMatrix p n m).map (MvPolynomial.eval (co2 x y)) = x := by
  rw [firstBlockGenericMatrix, gm_map]
  rfl

theorem genericMatrix_map_eval_snd (x : Matrix (Fin m) (Fin m) (Ql p)) (y : Matrix (Fin n) (Fin n) (Ql p)) :
    (secondBlockGenericMatrix p n m).map (MvPolynomial.eval (co2 x y)) = y := by
  rw [secondBlockGenericMatrix, gm_map]
  rfl

theorem dens_zero {K : Fld} {A : Rep m (Ol p)} {ρ : Rep n (Ol p)} (hm : 0 < m) (hD : Dens K A ρ) (N : Fld)
    (hN : FiniteDimensional ℚ N) (g₀ : G) (hg : g₀ ∈ Gal K) (ψ : Matrix (Fin m) (Fin m) (Ql p) →ₗ[Ql p] Ql p)
    (hz : ∀ g ∈ CyclotomicTowerGalois p (K ⊔ N), ψ (gen A (g₀ * g)).val = 0) : ψ = 0 := by
  have h1 : ∀ s : Matrix (Fin m) (Fin m) (Ql p), s.det = 1 → ψ ((gen A g₀).val * s) = 0 := fun s hs => by
    have := hD N hN g₀ hg (lfp ψ (firstBlockGenericMatrix p n m)) (fun g hg' => by rw [eval_lfp, gX_map_eval_co2]; exact hz g hg') 1
      (one_mem_cyclotomicTowerGalois _) s hs
    rwa [eval_lfp, gX_map_eval_co2, mul_one] at this
  have h2 : ψ ∘ₗ LinearMap.mulLeft (Ql p) (gen A g₀).val = 0 :=
    sl_zero hm _ fun s hs => by simpa using h1 s hs
  refine LinearMap.ext fun y => ?_
  have h3 := LinearMap.congr_fun h2 ((gen A g₀).val⁻¹ * y)
  have hU : IsUnit ((gen A g₀).val).det := isUnit_iff_ne_zero.2 (det_gen A g₀)
  simpa [Matrix.mul_nonsing_inv_cancel_left _ _ hU] using h3

theorem span_H {K : Fld} {A : Rep m (Ol p)} {ρ : Rep n (Ol p)} (hm : 0 < m) (hD : Dens K A ρ) (N : Fld)
    (hN : FiniteDimensional ℚ N) : Spans (CyclotomicTowerGalois p (K ⊔ N)) (gen A) :=
  span_top _ fun φ hφ => dens_zero hm hD N hN 1 (one_mem _) φ fun g hg => by
    rw [one_mul]
    exact hφ _ ⟨g, hg, rfl⟩

theorem irr_of_spans {K : Fld} {r : Rep n (Ql p)} {S : Set G} (hS : S ⊆ Gal K) (h : Spans S r) : Irr (Gal K) r :=
  fun V hV => irr_of_span _ h V fun _ ⟨g, hg, e⟩ v hv => e ▸ hV g (hS hg) v hv

theorem H_le (K : Fld) : CyclotomicTowerGalois p K ⊆ Gal K := fun _ h => h.1

theorem not_adjointQuotient_of_lt {K : Fld} {S : Subgroup G} {A : Rep m (Ol p)} {ρ : Rep n (Ol p)} (hn : n + 1 < m)
    (h : AdQuo K S A ρ) : False := by
  obtain ⟨W, f, -, hf, -⟩ := h
  have h1 : Module.finrank (Ql p) (LinearMap.range f) ≤ n * n := by
    refine (LinearMap.finrank_range_le f).trans ((Submodule.finrank_le W).trans ?_)
    simp [Module.finrank_matrix]
  have h2 : LinearMap.range f = LinearMap.ker (Matrix.traceLinearMap (Fin m) (Ql p) (Ql p)) := by
    ext X
    rw [LinearMap.mem_ker, Matrix.traceLinearMap_apply]
    exact (hf X).symm
  have h3 := LinearMap.finrank_range_add_finrank_ker (Matrix.traceLinearMap (Fin m) (Ql p) (Ql p))
  have h4 := Submodule.finrank_le (LinearMap.range (Matrix.traceLinearMap (Fin m) (Ql p) (Ql p)))
  rw [← h2] at h3
  simp only [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one] at h3 h4
  generalize Module.finrank (Ql p) (LinearMap.range f) = u at h1 h3
  generalize Module.finrank (Ql p) (LinearMap.range (Matrix.traceLinearMap (Fin m) (Ql p) (Ql p))) = w at h3 h4
  have h5 : (n + 2) * (n + 2) ≤ m * m := Nat.mul_le_mul hn hn
  nlinarith

theorem adIrr_of {K N : Fld} {A : Rep m (Ol p)} {ρ : Rep n (Ol p)} (hA : IsRep (Gal K) A) (hD : Dens K A ρ)
    (hKN : K ≤ N) (hN : FiniteDimensional ℚ N) : AdIrr (Gal N) (gen A) := by
  intro W htr hst
  by_cases hb : W = ⊥
  · exact Or.inl hb
  obtain ⟨X₀, hX, hX0⟩ := (Submodule.ne_bot_iff W).1 hb
  refine Or.inr fun Y hY => sl_irr W ?_ hX hX0 htr Y hY
  intro s hs Z hZ
  refine mem_of_dual W _ fun φ hφ => ?_
  let q := lfp φ (firstBlockGenericMatrix p n m * Z.map MvPolynomial.C * (firstBlockGenericMatrix p n m).adjugate)
  have hq : ∀ x y, MvPolynomial.eval (co2 x y) q = φ (x * Z * x.adjugate) := fun x y => by
    rw [eval_lfp]
    congr 1
    change (MvPolynomial.eval (co2 x y)).mapMatrix _ = _
    rw [map_mul, map_mul, RingHom.map_adjugate]
    simp only [RingHom.mapMatrix_apply, gX_map_eval_co2, cm_map]
  have h1 := hD N hN 1 (one_mem _) q (fun g hg => by
    rw [hq, one_mul]
    have hg' : g ∈ Gal N := by
      have := hg.1
      rwa [sup_eq_right.2 hKN] at this
    have h2 := hφ _ (hst g hg' Z hZ)
    have hU : IsUnit ((gen A g).val).det := isUnit_iff_ne_zero.2 (det_gen A g)
    have h3 : ((gen A g).val).adjugate = ((gen A g).val).det • (gen A g)⁻¹.val := by
      rw [Matrix.coe_units_inv, Matrix.inv_def, smul_smul, Ring.inverse_eq_inv', mul_inv_cancel₀ hU.ne_zero, one_smul]
    rw [h3, Matrix.mul_smul, map_smul, h2, smul_zero]) 1 (one_mem_cyclotomicTowerGalois _) s hs
  rw [hq, one_mul, gen_id hA] at h1
  have h4 : s⁻¹ = s.adjugate := by simp [Matrix.inv_def, hs]
  rw [h4]
  simpa using h1

def rk0 : Rep 0 (Ol p) := fun _ => 1

theorem isRep_rankZero₂ (K : Fld) : IsRep (Gal K) (rk0 (p := p)) := by
  refine ⟨fun a _ b _ => by simp [rk0], ?_⟩
  have : (fun g => ((gen (rk0 (p := p)) g : GL (Fin 0) (Ql p)) : Matrix (Fin 0) (Fin 0) (Ql p))) = fun _ => 0 :=
    funext fun g => Subsingleton.elim _ _
  rw [this]
  exact continuousOn_const

theorem jointDensityByDimension_proof : JointDensityByDimension := by
  intro hJ p m n _ K A ρ hK hA hρ hB
  obtain ⟨hm, N₀, hKN, hN₀, hAd, hSc⟩ := hB
  have hdn : ∀ (n' : ℕ) (ρ' : Rep n' (Ol p)), IsRep (Gal K) ρ' → n' + 1 < m → Dens K A ρ' := fun n' ρ' hρ' hn =>
    (hJ p m n' K N₀ A ρ' hm hKN hN₀ hA hρ' hAd hSc).resolve_right (not_adjointQuotient_of_lt hn)
  have hD := hdn 0 rk0 (isRep_rankZero₂ K) (by omega)
  have hm0 : 0 < m := by omega
  refine ⟨hdn n ρ hρ, ?_, ?_, fun N hKN' hN => ?_⟩
  · intro K' hKK' hK'
    have := span_H hm0 hD K' hK'
    rw [sup_eq_right.2 hKK'] at this
    exact irr_of_spans (H_le K') this
  · have := span_H hm0 hD K hK
    rwa [sup_idem] at this
  · refine ⟨adIrr_of hA hD hKN' hN, hm, N ⊔ N₀, le_sup_left, inferInstance,
      adIrr_of hA hD (hKN'.trans le_sup_left) inferInstance, fun g hg => hSc g ?_⟩
    exact IntermediateField.fixingSubgroup_antitone le_sup_right hg

end JointDensityTwoBlocks
end DeRhamReciprocity
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity
namespace TensorIrreducibleSpan
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open CharpolyScalingSeparable KroneckerSpanIrreducible JointDensityTwoBlocks
variable {p n m : ℕ} [Fact p.Prime]

theorem gen_tensorRep_val (r : Rep n (Ol p)) (w : Rep m (Ol p)) (g : G) :
    (gen (tn r w) g).val = kr (gen r g).val (gen w g).val := PolarisedDeformation.mt1.gen_tensor_val r w g

theorem gen_dsum_eq_reindex_fromBlocks (ρ : Rep n (Ol p)) (B : Rep m (Ol p)) (g : G) :
    (gen (repDirectSum ρ B) g).val = Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (gen ρ g).val 0 0 (gen B g).val) := by
  ext i j
  obtain ⟨i', rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j', rfl⟩ := finSumFinEquiv.surjective j
  rcases i' with i' | i' <;> rcases j' with j' | j' <;> simp [gen, repDirectSum]

theorem sub_l (ρ B : Rep n (Ol p)) (g : G) :
    (gen (repDirectSum ρ B) g).val.submatrix (Fin.castAdd n) (Fin.castAdd n) = (gen ρ g).val := by
  rw [gen_dsum_eq_reindex_fromBlocks]
  ext i j
  simp

theorem sub_r (ρ B : Rep n (Ol p)) (g : G) :
    (gen (repDirectSum ρ B) g).val.submatrix (Fin.natAdd n) (Fin.natAdd n) = (gen B g).val := by
  rw [gen_dsum_eq_reindex_fromBlocks]
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.reindex_apply, finSumFinEquiv_symm_apply_natAdd,
    Matrix.fromBlocks_apply₂₂]

theorem isRep_dsum₂ {K : Fld} {ρ : Rep n (Ol p)} {B : Rep m (Ol p)} (hρ : IsRep (Gal K) ρ) (hB : IsRep (Gal K) B) :
    IsRep (Gal K) (repDirectSum ρ B) := by
  refine ⟨fun a ha b hb => ?_, ?_⟩
  · apply Units.ext
    simp only [repDirectSum, Units.val_mul, hρ.1 a ha b hb, hB.1 a ha b hb, Matrix.reindex_apply,
      Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
    simp
  · have h1 : (fun g => ((gen (repDirectSum ρ B) g : GL (Fin (n + m)) (Ql p)) : Matrix (Fin (n + m)) (Fin (n + m)) (Ql p))) =
        (fun P : Matrix (Fin n) (Fin n) (Ql p) × Matrix (Fin m) (Fin m) (Ql p) =>
          Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks P.1 0 0 P.2)) ∘
          fun g => ((gen ρ g).val, (gen B g).val) := funext fun g => gen_dsum_eq_reindex_fromBlocks ρ B g
    rw [h1]
    have h2 : Continuous fun P : Matrix (Fin n) (Fin n) (Ql p) × Matrix (Fin m) (Fin m) (Ql p) =>
        Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks P.1 0 0 P.2) := by
      simp only [Matrix.reindex_apply]
      exact (Continuous.matrix_fromBlocks continuous_fst continuous_const continuous_const
        continuous_snd).matrix_submatrix _ _
    exact h2.comp_continuousOn (hρ.2.prodMk hB.2)

theorem irrH_tn_of_dens {K : Fld} {A : Rep m (Ol p)} {ρ : Rep n (Ol p)} (hK : FiniteDimensional ℚ K) (hm : 0 < m)
    (hD : Dens K A ρ) (hI : IsIrreducibleOnCyclotomicTower K ρ) : IsIrreducibleOnCyclotomicTower K (tn ρ A) := by
  refine span_top _ fun φ hφ => eq_zero_of_forall_kronecker φ fun y x => ?_
  let P := lfp φ (kr (secondBlockGenericMatrix p n m) (firstBlockGenericMatrix p n m))
  have hP : ∀ a Y, MvPolynomial.eval (co2 a Y) P = φ (kr Y a) := fun a Y => by
    rw [eval_lfp, kronecker_map_ringHom, gX_map_eval_co2, genericMatrix_map_eval_snd]
  have hH : ∀ g ∈ CyclotomicTowerGalois p K, ∀ s : Matrix (Fin m) (Fin m) (Ql p), s.det = 1 →
      φ (kr (gen ρ g).val ((gen A g).val * s)) = 0 := fun g hg s hs => by
    have := hD K hK 1 (one_mem _) P (fun g' hg' => by
      rw [one_mul, hP, ← gen_tensorRep_val]
      exact hφ _ ⟨g', sup_idem K ▸ hg', rfl⟩) g (by rwa [sup_idem]) s hs
    rwa [hP, one_mul] at this
  have hR : ∀ g ∈ CyclotomicTowerGalois p K, ∀ x, φ (kr (gen ρ g).val x) = 0 := fun g hg => core' φ _ fun x hx => by
    obtain ⟨t, s, ht, hs, hts⟩ := ex_scale hm x (gen A g).val hx (det_gen A g)
    have h1 := hH g hg s hs
    rw [← hts, kronecker_smul_right₃, map_smul, smul_eq_mul] at h1
    exact (mul_eq_zero.1 h1).resolve_left ht
  have hψ : φ ∘ₗ krR x = 0 := LinearMap.ext_on (s := (fun g => (gen ρ g).val) '' CyclotomicTowerGalois p K) hI
    fun M ⟨g, hg, e⟩ => by
      rw [← e]
      exact hR g hg x
  exact LinearMap.congr_fun hψ y

theorem spans_regS_tn {K : Fld} {A : Rep m (Ol p)} {ρ B C : Rep n (Ol p)} (ic ib : Fin n → Fin (n + n))
    (hK : FiniteDimensional ℚ K) (hm : 0 < m) (hD : Dens K A (repDirectSum ρ B))
    (hc : ∀ g, (gen (repDirectSum ρ B) g).val.submatrix ic ic = (gen C g).val)
    (hb : ∀ g, (gen (repDirectSum ρ B) g).val.submatrix ib ib = (gen B g).val)
    (hS : Spans (RegularElements K B) (gen C)) : Spans (RegularElements K (tn B A)) (gen (tn C A)) := by
  refine span_top _ fun φ hφ => eq_zero_of_forall_kronecker φ fun y x => ?_
  let P := lfp φ (kr ((secondBlockGenericMatrix p (n + n) m).submatrix ic ic) (firstBlockGenericMatrix p (n + n) m)) *
    dd (kr ((secondBlockGenericMatrix p (n + n) m).submatrix ib ib) (firstBlockGenericMatrix p (n + n) m))
  have hP : ∀ a Y, MvPolynomial.eval (co2 a Y) P =
      φ (kr (Y.submatrix ic ic) a) * dd (kr (Y.submatrix ib ib) a) := fun a Y => by
    rw [map_mul, eval_lfp, kronecker_map_ringHom, charpolyDiscr_map, kronecker_map_ringHom, gX_map_eval_co2, ← Matrix.submatrix_map, ← Matrix.submatrix_map, genericMatrix_map_eval_snd]
  have hH : ∀ g ∈ CyclotomicTowerGalois p K, ∀ s : Matrix (Fin m) (Fin m) (Ql p), s.det = 1 →
      φ (kr (gen C g).val ((gen A g).val * s)) * dd (kr (gen B g).val ((gen A g).val * s)) = 0 := fun g hg s hs => by
    have := hD K hK 1 (one_mem _) P (fun g' hg' => by
      rw [one_mul, hP, hc, hb]
      have hg'' : g' ∈ CyclotomicTowerGalois p K := sup_idem K ▸ hg'
      by_cases hs' : (kr (gen B g').val (gen A g').val).charpoly.Separable
      · rw [← gen_tensorRep_val, hφ _ ⟨g', ⟨hg'', by rw [gen_tensorRep_val]; exact hs'⟩, rfl⟩, zero_mul]
      · have : dd (kr (gen B g').val (gen A g').val) = 0 := by
          by_contra h
          exact hs' (separable_charpoly_of_discr_ne_zero _ h)
        rw [this, mul_zero]) g (by rwa [sup_idem]) s hs
    rwa [hP, one_mul, hc, hb] at this
  have hR : ∀ g ∈ RegularElements K B, ∀ x, φ (kr (gen C g).val x) = 0 := fun g hg =>
    core φ _ _ hg.2 (det_gen B g) fun x hx => by
      obtain ⟨t, s, ht, hs, hts⟩ := ex_scale hm x (gen A g).val hx (det_gen A g)
      have h1 := hH g hg.1 s hs
      rw [← hts, kronecker_smul_right₃, kronecker_smul_right₃, map_smul, smul_eq_mul] at h1
      by_contra hne
      have h2 := left_ne_zero_of_mul hne
      have h3 := right_ne_zero_of_mul hne
      have h4 : dd (t • kr (gen B g).val x) ≠ 0 := dd_ne_zero_of_separable_charpoly _ (sep_smul _ t ht (separable_charpoly_of_discr_ne_zero _ h3))
      exact (mul_ne_zero (mul_ne_zero ht h2) h4) h1
  have hψ : φ ∘ₗ krR x = 0 := LinearMap.ext_on (s := (fun g => (gen C g).val) '' RegularElements K B) hS
    fun M ⟨g, hg, e⟩ => by
      rw [← e]
      exact hR g hg x
  exact LinearMap.congr_fun hψ y

end TensorIrreducibleSpan
end DeRhamReciprocity
end
end
section

noncomputable section
namespace DeRhamReciprocity
open AutomorphyLiftingStatement CharactersWithLocalConditions PolarisedDeformation

theorem jointDensityByDimension_holds : JointDensityByDimension := JointDensityTwoBlocks.jointDensityByDimension_proof

theorem tensorProductSpans_holds : TensorProductSpans := by
  intro p m n _ K A ρ B hm hK hA hρ hB
  exact ⟨TensorIrreducibleSpan.irrH_tn_of_dens hK hm,
    fun hD hS => ⟨TensorIrreducibleSpan.spans_regS_tn (Fin.castAdd n) (Fin.natAdd n) hK hm hD (TensorIrreducibleSpan.sub_l ρ B) (TensorIrreducibleSpan.sub_r ρ B) hS.1,
      TensorIrreducibleSpan.spans_regS_tn (Fin.natAdd n) (Fin.natAdd n) hK hm hD (TensorIrreducibleSpan.sub_r ρ B) (TensorIrreducibleSpan.sub_r ρ B) hS.2⟩,
    TensorIrreducibleSpan.isRep_dsum₂ hρ hB, fun h => JointDensityTwoBlocks.irr_of_spans (JointDensityTwoBlocks.H_le K) h⟩

end DeRhamReciprocity

end
end

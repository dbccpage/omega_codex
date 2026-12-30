import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finsupp.Basic
import Mathlib.Algebra.Order.Sub.Basic
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Data.Finsupp.Order
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriHecke.RelationsAndIntertwiners
import Mathlib.RingTheory.MvPowerSeries.Evaluation
import Mathlib.RingTheory.MvPowerSeries.LinearTopology
section

namespace ChangeOfWeight.NullFamilyForms

open Finset

abbrev FormCoefficients (ι A : Type*) := Finset ι → (ι →₀ ℕ) → A

variable {ι : Type*} [LinearOrder ι] {A : Type*} [CommRing A]

def cntBelow (i : ι) (K : Finset ι) : ℕ := (K.filter (· < i)).card

def insertionSign₂ (i : ι) (K : Finset ι) : A := (-1) ^ cntBelow i K

noncomputable def deRhamDifferential₂ (ω : FormCoefficients ι A) : FormCoefficients ι A := fun K j =>
  ∑ i ∈ K, insertionSign₂ i K * (((j i : A) + 1) * ω (K.erase i) (j + Finsupp.single i 1))

theorem cntBelow_erase {i l : ι} {K : Finset ι} (hi : i ∈ K) :
    cntBelow l (K.erase i) + (if i < l then 1 else 0) = cntBelow l K := by
  unfold cntBelow
  rw [Finset.filter_erase]
  split_ifs with h
  · rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hi, h⟩)]
    have : 0 < (K.filter (· < l)).card :=
      Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, h⟩⟩
    omega
  · rw [Finset.erase_eq_of_notMem (s := K.filter (· < l)) (a := i)
      (fun hm => h (Finset.mem_filter.mp hm).2)]
    rfl

theorem cntBelow_insert {i l : ι} {K : Finset ι} (hi : i ∉ K) :
    cntBelow l (insert i K) = cntBelow l K + (if i < l then 1 else 0) := by
  unfold cntBelow
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (fun hm => hi (Finset.mem_filter.mp hm).1)]
  · rfl

theorem cntBelow_insert_self (l : ι) (K : Finset ι) :
    cntBelow l (insert l K) = cntBelow l K := by
  unfold cntBelow
  rw [Finset.filter_insert, if_neg (lt_irrefl l)]

theorem cntBelow_erase_self (l : ι) (K : Finset ι) :
    cntBelow l (K.erase l) = cntBelow l K := by
  unfold cntBelow
  rw [Finset.filter_erase, Finset.erase_eq_of_notMem (by simp)]

theorem insertionSign₂_mul_self (i : ι) (K : Finset ι) : insertionSign₂ (A := A) i K * insertionSign₂ i K = 1 := by
  unfold insertionSign₂
  rw [← pow_add, ← two_mul, pow_mul]
  simp

theorem insertionSign₂_swap_erase {i l : ι} {K : Finset ι} (hi : i ∈ K) (hl : l ∈ K) (hil : i ≠ l) :
    insertionSign₂ (A := A) i K * insertionSign₂ l (K.erase i) = -(insertionSign₂ l K * insertionSign₂ i (K.erase l)) := by
  unfold insertionSign₂
  have h1 := cntBelow_erase (l := l) hi
  have h2 := cntBelow_erase (l := i) hl
  rcases lt_or_gt_of_ne hil with h | h
  · rw [if_pos h] at h1
    rw [if_neg (not_lt.mpr h.le)] at h2
    rw [← h1, ← h2]
    simp only [add_zero, pow_add, pow_one]
    ring
  · rw [if_pos h] at h2
    rw [if_neg (not_lt.mpr h.le)] at h1
    rw [← h1, ← h2]
    simp only [add_zero, pow_add, pow_one]
    ring

end ChangeOfWeight.NullFamilyForms
end
section

namespace ChangeOfWeight.RestrictedSeriesDerivative

open Finset ChangeOfWeight.NullFamilyForms

variable {ι : Type*} [LinearOrder ι] {R : Type*} [CommRing R]

abbrev Form (ι R : Type*) := Finset ι → R

def eK (K : Finset ι) : Form ι R := fun L => if L = K then 1 else 0

def wedge1 (α : ι → R) (β : Form ι R) : Form ι R :=
  fun K => ∑ i ∈ K, insertionSign₂ i K * (α i * β (K.erase i))

theorem sum_sum_erase_eq_zero_of_antisymm (K : Finset ι) (F : ι → ι → R)
    (hF : ∀ i ∈ K, ∀ l ∈ K, i ≠ l → F i l + F l i = 0) : ∑ i ∈ K, ∑ l ∈ K.erase i, F i l = 0 := by
  rw [Finset.sum_sigma']
  refine Finset.sum_involution (fun x _ => ⟨x.2, x.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨i, l⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_erase] at hx
    exact hF i hx.1 l hx.2.2 (Ne.symm hx.2.1)
  · rintro ⟨i, l⟩ hx _ heq
    simp only [Finset.mem_sigma, Finset.mem_erase] at hx
    exact hx.2.1 (congrArg Sigma.fst heq)
  · rintro ⟨i, l⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_erase] at hx ⊢
    exact ⟨hx.2.2, Ne.symm hx.2.1, hx.1⟩
  · rintro ⟨i, l⟩ _
    rfl

theorem wedge1_wedge1_self (α : ι → R) (β : Form ι R) : wedge1 α (wedge1 α β) = 0 := by
  funext K
  simp only [wedge1, Pi.zero_apply, Finset.mul_sum]
  refine sum_sum_erase_eq_zero_of_antisymm K _ fun i hi l hl hil => ?_
  rw [Finset.erase_right_comm (s := K) (a := l) (b := i)]
  linear_combination (α i * α l * β ((K.erase i).erase l)) * insertionSign₂_swap_erase (A := R) hi hl hil

theorem wedge1_anticomm (α α' : ι → R) (β : Form ι R) :
    wedge1 α (wedge1 α' β) = -wedge1 α' (wedge1 α β) := by
  funext K
  rw [Pi.neg_apply, eq_neg_iff_add_eq_zero]
  simp only [wedge1, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine sum_sum_erase_eq_zero_of_antisymm K _ fun i hi l hl hil => ?_
  rw [Finset.erase_right_comm (s := K) (a := l) (b := i)]
  linear_combination (α i * α' l + α' i * α l) * β ((K.erase i).erase l) *
    insertionSign₂_swap_erase (A := R) hi hl hil

theorem wedge1_zero_right (α : ι → R) : wedge1 α (0 : Form ι R) = 0 := by
  funext K; simp [wedge1]

theorem wedge1_smul_right (α : ι → R) (r : R) (β : Form ι R) : wedge1 α (r • β) = r • wedge1 α β := by
  funext K
  simp only [wedge1, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem wedge1_neg_right (α : ι → R) (β : Form ι R) : wedge1 α (-β) = -wedge1 α β := by
  funext K; simp [wedge1]

theorem wedge1_sum_right {κ : Type*} (s : Finset κ) (α : ι → R) (β : κ → Form ι R) :
    wedge1 α (∑ m ∈ s, β m) = ∑ m ∈ s, wedge1 α (β m) := by
  funext K
  simp only [wedge1, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

theorem wedge1_sum_left {κ : Type*} (s : Finset κ) (α : κ → ι → R) (β : Form ι R) :
    wedge1 (fun i => ∑ m ∈ s, α m i) β = ∑ m ∈ s, wedge1 (α m) β := by
  funext K
  simp only [wedge1, Finset.sum_apply, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_comm

theorem wedge1_smul_left (r : R) (α : ι → R) (β : Form ι R) :
    wedge1 (fun i => r * α i) β = r • wedge1 α β := by
  funext K
  simp only [wedge1, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

def sortedWedge (a : ι → ι → R) (K : Finset ι) : Form ι R :=
  (K.sort).foldr (fun k β => wedge1 (a k) β) (eK ∅)

theorem sortedWedge_empty (a : ι → ι → R) : sortedWedge a ∅ = eK ∅ := by
  simp [sortedWedge]

theorem sortedWedge_insert_min (a : ι → ι → R) {m : ι} {s : Finset ι} (h : ∀ x ∈ s, m < x) :
    sortedWedge a (insert m s) = wedge1 (a m) (sortedWedge a s) := by
  unfold sortedWedge
  rw [Finset.sort_insert _ (fun b hb => (h b hb).le) (fun hm => lt_irrefl m (h m hm))]
  rfl

theorem psign_insert_min {m : ι} {s : Finset ι} (h : ∀ x ∈ s, m < x) :
    insertionSign₂ (A := R) m (insert m s) = 1 := by
  unfold insertionSign₂ cntBelow
  rw [Finset.filter_eq_empty_iff.mpr, Finset.card_empty, pow_zero]
  intro x hx hxm
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact lt_irrefl _ hxm
  · exact lt_asymm hxm (h x hx)

end ChangeOfWeight.RestrictedSeriesDerivative
end
section

namespace ChangeOfWeight.RestrictedSeriesDerivative

open Finset ChangeOfWeight.NullFamilyForms

variable {ι : Type*} [LinearOrder ι] {R : Type*} [CommRing R]

theorem wedge1_sortedWedge (a : ι → ι → R) (K : Finset ι) : ∀ m : ι,
    wedge1 (a m) (sortedWedge a K) =
      if m ∈ K then 0 else insertionSign₂ (A := R) m (insert m K) • sortedWedge a (insert m K) := by
  induction K using Finset.induction_on_min with
  | empty =>
    intro m
    rw [if_neg (Finset.notMem_empty m), psign_insert_min (s := ∅) (by simp), one_smul,
      sortedWedge_insert_min a (s := ∅) (by simp)]
  | insert c s hc ih =>
    intro m
    rw [sortedWedge_insert_min a hc]
    rcases lt_trichotomy m c with hmc | rfl | hmc
    · have hm : ∀ x ∈ insert c s, m < x := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hmc
        · exact hmc.trans (hc x hx)
      have hmK : m ∉ insert c s := fun h => lt_irrefl m (hm m h)
      rw [if_neg hmK, psign_insert_min hm, one_smul, sortedWedge_insert_min a hm, sortedWedge_insert_min a hc]
    · rw [if_pos (Finset.mem_insert_self _ _), wedge1_wedge1_self]
    · rw [wedge1_anticomm, ih m]
      by_cases hms : m ∈ s
      · rw [if_pos hms, if_pos (Finset.mem_insert_of_mem hms), wedge1_zero_right, neg_zero]
      · have hmK : m ∉ insert c s := by
          simp only [Finset.mem_insert, not_or]; exact ⟨hmc.ne', hms⟩
        have hc' : ∀ x ∈ insert m s, c < x := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact hmc
          · exact hc x hx
        have hcm : c ∉ insert m s := fun h => lt_irrefl c (hc' c h)
        rw [if_neg hms, if_neg hmK, wedge1_smul_right, ← sortedWedge_insert_min a hc',
          Finset.insert_comm m c s]
        funext L
        simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
        unfold insertionSign₂
        rw [cntBelow_insert hcm, if_pos hmc, pow_succ]
        ring

def kron (k i : ι) : R := if k = i then 1 else 0

theorem wedgeOne_kronecker_basisForm {c : ι} {s : Finset ι} (hc : ∀ x ∈ s, c < x) :
    wedge1 (kron c) (eK s) = (eK (insert c s) : Form ι R) := by
  have hcs : c ∉ s := fun h => lt_irrefl c (hc c h)
  funext L
  simp only [wedge1, eK, kron]
  by_cases hcL : c ∈ L
  · rw [Finset.sum_eq_single c (fun i _ hic => by rw [if_neg (Ne.symm hic)]; ring)
      (fun h => absurd hcL h), if_pos rfl, one_mul]
    by_cases h : L.erase c = s
    · have hL : L = insert c s := by rw [← h, Finset.insert_erase hcL]
      rw [if_pos h, if_pos hL, mul_one, hL, psign_insert_min hc]
    · rw [if_neg h, if_neg (fun hL => h (by rw [hL, Finset.erase_insert hcs])), mul_zero]
  · rw [Finset.sum_eq_zero (fun i hi => by
      rw [if_neg (fun (hci : c = i) => hcL (hci ▸ hi))]; ring),
      if_neg (fun (hL : L = insert c s) => hcL (hL ▸ Finset.mem_insert_self c s))]

theorem sortedWedge_kron (K : Finset ι) : sortedWedge (kron (R := R)) K = eK K := by
  induction K using Finset.induction_on_min with
  | empty => exact sortedWedge_empty _
  | insert c s hc ih => rw [sortedWedge_insert_min _ hc, ih, wedgeOne_kronecker_basisForm hc]

def toggleMember (m : ι) (K : Finset ι) : Finset ι := if m ∈ K then K.erase m else insert m K

theorem toggle_toggle₂ (m : ι) (K : Finset ι) : toggleMember m (toggleMember m K) = K := by
  by_cases h : m ∈ K
  · simp [toggleMember, h, Finset.insert_erase h]
  · simp [toggleMember, h, Finset.erase_insert h]

theorem sum_insert_reindex [Fintype ι] {M : Type*} [AddCommMonoid M] (H : ι → Finset ι → M) :
    ∑ K : Finset ι, ∑ m : ι, (if m ∈ K then 0 else H m (insert m K)) =
      ∑ L : Finset ι, ∑ m ∈ L, H m L := by
  have e : ∀ L : Finset ι, ∑ m ∈ L, H m L = ∑ m, (if m ∈ L then H m L else 0) := fun L => by
    rw [← Finset.sum_filter]; congr 1; ext m; simp
  calc _ = ∑ m : ι, ∑ K : Finset ι, (if m ∈ K then 0 else H m (insert m K)) := Finset.sum_comm
    _ = ∑ m : ι, ∑ L : Finset ι, (if m ∈ L then H m L else 0) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      refine Finset.sum_nbij' (toggleMember m) (toggleMember m) (by simp) (by simp) (fun K _ => toggle_toggle₂ m K)
        (fun K _ => toggle_toggle₂ m K) fun K _ => ?_
      by_cases h : m ∈ K
      · simp [toggleMember, h]
      · simp [toggleMember, h]
    _ = _ := by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun L _ => (e L).symm

end ChangeOfWeight.RestrictedSeriesDerivative
end
section

namespace ChangeOfWeight.RestrictedSeriesDerivative

open Finset ChangeOfWeight.NullFamilyForms

variable {ι : Type*} [LinearOrder ι] {A R : Type*} [CommRing A] [CommRing R] [Algebra A R]

def dF (D : ι → Derivation A R R) (β : Form ι R) : Form ι R :=
  fun K => ∑ i ∈ K, insertionSign₂ i K * D i (β (K.erase i))

def grad (D : ι → Derivation A R R) (g : R) : ι → R := fun i => D i g

theorem D_psign (D : Derivation A R R) (l : ι) (K : Finset ι) : D (insertionSign₂ (A := R) l K) = 0 := by
  unfold insertionSign₂
  rw [Derivation.leibniz_pow, map_neg, Derivation.map_one_eq_zero, neg_zero, smul_zero, smul_zero]

theorem D_psign_mul (D : Derivation A R R) (l : ι) (K : Finset ι) (x : R) :
    D (insertionSign₂ l K * x) = insertionSign₂ l K * D x := by
  rw [Derivation.leibniz, D_psign, smul_zero, add_zero, smul_eq_mul]

theorem exteriorDeriv_form_add (D : ι → Derivation A R R) (β β' : Form ι R) : dF D (β + β') = dF D β + dF D β' := by
  funext K
  simp only [dF, Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]

theorem exteriorDeriv_form_sum (D : ι → Derivation A R R) {κ : Type*} (s : Finset κ) (β : κ → Form ι R) :
    dF D (∑ m ∈ s, β m) = ∑ m ∈ s, dF D (β m) := by
  funext K
  simp only [dF, Finset.sum_apply, map_sum, Finset.mul_sum]
  exact Finset.sum_comm

theorem exteriorDeriv_form_smul (D : ι → Derivation A R R) (f : R) (β : Form ι R) :
    dF D (f • β) = wedge1 (grad D f) β + f • dF D β := by
  funext K
  simp only [dF, wedge1, grad, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Derivation.leibniz,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem exteriorDeriv_wedge1_grad (D : ι → Derivation A R R) (hD : ∀ i l x, D i (D l x) = D l (D i x)) (g : R)
    (β : Form ι R) : dF D (wedge1 (grad D g) β) = -wedge1 (grad D g) (dF D β) := by
  funext K
  rw [Pi.neg_apply, eq_neg_iff_add_eq_zero]
  simp only [dF, wedge1, grad, map_sum, Derivation.leibniz, D_psign,
    smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine sum_sum_erase_eq_zero_of_antisymm K _ fun i hi l hl hil => ?_
  rw [Finset.erase_right_comm (s := K) (a := l) (b := i), hD l i]
  linear_combination (D i (D l g) * β ((K.erase i).erase l) + D l g * D i (β ((K.erase i).erase l)) +
    D i g * D l (β ((K.erase i).erase l))) * insertionSign₂_swap_erase (A := R) hi hl hil

theorem exteriorDeriv_eK_empty (D : ι → Derivation A R R) : dF D (eK ∅ : Form ι R) = 0 := by
  funext K
  simp only [dF, eK, Pi.zero_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  split_ifs
  · rw [Derivation.map_one_eq_zero, mul_zero]
  · rw [map_zero, mul_zero]

theorem dF_sortedWedge_grad (D : ι → Derivation A R R) (hD : ∀ i l x, D i (D l x) = D l (D i x))
    (y : ι → R) (K : Finset ι) : dF D (sortedWedge (fun k => grad D (y k)) K) = 0 := by
  induction K using Finset.induction_on_min with
  | empty => rw [sortedWedge_empty, exteriorDeriv_eK_empty]
  | insert c s hc ih => rw [sortedWedge_insert_min _ hc, exteriorDeriv_wedge1_grad D hD, ih, wedge1_zero_right, neg_zero]

end ChangeOfWeight.RestrictedSeriesDerivative
end
section

namespace ChangeOfWeight.RestrictedSeriesDerivative

open Finset ChangeOfWeight.NullFamilyForms

variable {ι : Type*} [LinearOrder ι] [Fintype ι] {R : Type*} [CommRing R]

def pb (φ : R →+* R) (a : ι → ι → R) (ω : Form ι R) : Form ι R :=
  ∑ K : Finset ι, φ (ω K) • sortedWedge a K

theorem formPullback_apply (φ : R →+* R) (a : ι → ι → R) (ω : Form ι R) (L : Finset ι) :
    pb φ a ω L = ∑ K : Finset ι, φ (ω K) * sortedWedge a K L := by
  simp [pb, Finset.sum_apply]

omit [Fintype ι] in
theorem map_psign (φ : R →+* R) (l : ι) (K : Finset ι) : φ (insertionSign₂ l K) = insertionSign₂ l K := by
  unfold insertionSign₂; rw [map_pow, map_neg, map_one]

theorem formPullback_add (φ : R →+* R) (a : ι → ι → R) (ω ω' : Form ι R) :
    pb φ a (ω + ω') = pb φ a ω + pb φ a ω' := by
  simp only [pb, Pi.add_apply, map_add, add_smul, Finset.sum_add_distrib]

theorem formPullback_smul (φ : R →+* R) (a : ι → ι → R) (r : R) (ω : Form ι R) :
    pb φ a (r • ω) = φ r • pb φ a ω := by
  simp only [pb, Pi.smul_apply, smul_eq_mul, map_mul, Finset.smul_sum, mul_smul]

theorem formPullback_sum₂ (φ : R →+* R) (a : ι → ι → R) {κ : Type*} (s : Finset κ) (ω : κ → Form ι R) :
    pb φ a (∑ m ∈ s, ω m) = ∑ m ∈ s, pb φ a (ω m) := by
  simp only [pb, Finset.sum_apply, map_sum, Finset.sum_smul]
  exact Finset.sum_comm

theorem pullback_wedge_one_form (φ : R →+* R) (a : ι → ι → R) (α : ι → R) (β : Form ι R) :
    pb φ a (wedge1 α β) = wedge1 (fun i => ∑ m, φ (α m) * a m i) (pb φ a β) := by
  have hL : pb φ a (wedge1 α β) = ∑ L : Finset ι, ∑ m ∈ L,
      (insertionSign₂ m L * (φ (α m) * φ (β (L.erase m)))) • sortedWedge a L := by
    simp only [pb, wedge1, map_sum, map_mul, map_psign, Finset.sum_smul]
  have hR : wedge1 (fun i => ∑ m, φ (α m) * a m i) (pb φ a β) = ∑ K : Finset ι, ∑ m : ι,
      (if m ∈ K then 0 else (insertionSign₂ m (insert m K) * (φ (α m) * φ (β ((insert m K).erase m)))) •
        sortedWedge a (insert m K)) := by
    rw [wedge1_sum_left Finset.univ (fun m i => φ (α m) * a m i)]
    simp only [wedge1_smul_left, pb, wedge1_sum_right, wedge1_smul_right, wedge1_sortedWedge]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun K _ => Finset.sum_congr rfl fun m _ => ?_
    split_ifs with h
    · simp
    · rw [Finset.erase_insert h, smul_smul, smul_smul]
      congr 1
      ring
  rw [hL, hR]
  exact (sum_insert_reindex (fun m L => (insertionSign₂ m L * (φ (α m) * φ (β (L.erase m)))) • sortedWedge a L)).symm

theorem dF_pullback_comm {A : Type*} [CommRing A] [Algebra A R] (D : ι → Derivation A R R) (φ : R →+* R)
    (a : ι → ι → R) (hφ : ∀ i f, D i (φ f) = ∑ k, φ (D k f) * a k i)
    (hda : ∀ K, dF D (sortedWedge a K) = 0) (ω : Form ι R) :
    dF D (pb φ a ω) = pb φ a (dF D ω) := by
  have hL : dF D (pb φ a ω) = ∑ K : Finset ι, ∑ m : ι,
      (if m ∈ K then 0 else (insertionSign₂ m (insert m K) * φ (D m (ω ((insert m K).erase m)))) •
        sortedWedge a (insert m K)) := by
    simp only [pb, exteriorDeriv_form_sum, exteriorDeriv_form_smul, hda, smul_zero, add_zero]
    refine Finset.sum_congr rfl fun K _ => ?_
    have hg : grad D (φ (ω K)) = fun i => ∑ k, φ (D k (ω K)) * a k i := funext fun i => hφ i _
    rw [hg, wedge1_sum_left Finset.univ (fun k i => φ (D k (ω K)) * a k i)]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [wedge1_smul_left, wedge1_sortedWedge]
    split_ifs with h
    · simp
    · rw [Finset.erase_insert h, smul_smul]
      congr 1
      ring
  rw [hL]
  refine (sum_insert_reindex (fun m L => (insertionSign₂ m L * φ (D m (ω (L.erase m)))) • sortedWedge a L)).trans ?_
  simp only [pb, dF, map_sum, map_mul, map_psign, Finset.sum_smul]

theorem pullback_eK_empty (φ : R →+* R) (a : ι → ι → R) : pb φ a (eK ∅) = eK ∅ := by
  unfold pb
  rw [Finset.sum_eq_single (∅ : Finset ι) (fun K _ hK => by simp [eK, hK]) (by simp)]
  simp [eK, sortedWedge_empty]

theorem pullback_sortedWedge (φ : R →+* R) (a a' : ι → ι → R) (K : Finset ι) :
    pb φ a' (sortedWedge a K) = sortedWedge (fun k i => ∑ m, φ (a k m) * a' m i) K := by
  induction K using Finset.induction_on_min with
  | empty => rw [sortedWedge_empty, sortedWedge_empty, pullback_eK_empty]
  | insert c s hc ih => rw [sortedWedge_insert_min _ hc, sortedWedge_insert_min _ hc, pullback_wedge_one_form, ih]

theorem formPullback_comp (φ φ' : R →+* R) (a a' : ι → ι → R) (ω : Form ι R) :
    pb φ' a' (pb φ a ω) = pb (φ'.comp φ) (fun k i => ∑ m, φ' (a k m) * a' m i) ω := by
  rw [show pb φ a ω = ∑ K, φ (ω K) • sortedWedge a K from rfl, formPullback_sum₂]
  simp only [formPullback_smul, pullback_sortedWedge]
  rfl

theorem formPullback_id (ω : Form ι R) : pb (RingHom.id R) kron ω = ω := by
  funext L
  rw [formPullback_apply]
  simp only [RingHom.id_apply, sortedWedge_kron, eK, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp

end ChangeOfWeight.RestrictedSeriesDerivative
end
section

namespace ChangeOfWeight.NullFamilyForms

open Finset

variable {ι : Type*} [LinearOrder ι] {A : Type*} [CommRing A]

theorem comm_aux {a b c d a' c' w : A} (h : a * c = -(a' * c')) :
    a * (b * (c * (d * w))) + a' * (d * (c' * (b * w))) = 0 := by
  linear_combination (b * d * w) * h

theorem deRhamDifferential_deRhamDifferential (ω : FormCoefficients ι A) : deRhamDifferential₂ (deRhamDifferential₂ ω) = 0 := by
  funext K j
  simp only [deRhamDifferential₂, Pi.zero_apply]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_sigma']
  refine Finset.sum_involution (fun x _ => ⟨x.2, x.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨i, l⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_erase] at hx
    obtain ⟨hi, hli, hl⟩ := hx
    dsimp only
    have e1 : (j + Finsupp.single i 1 : ι →₀ ℕ) l = j l := by
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hli, add_zero]
    have e2 : (j + Finsupp.single l 1 : ι →₀ ℕ) i = j i := by
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hli.symm, add_zero]
    rw [e1, e2, Finset.erase_right_comm (s := K) (a := i) (b := l),
      add_right_comm j (Finsupp.single i 1)]
    exact comm_aux (insertionSign₂_swap_erase hi hl hli.symm)
  · rintro ⟨i, l⟩ hx _ heq
    simp only [Finset.mem_sigma, Finset.mem_erase] at hx
    have : l = i := congrArg Sigma.fst heq
    exact hx.2.1 this
  · rintro ⟨i, l⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_erase] at hx ⊢
    exact ⟨hx.2.2, Ne.symm hx.2.1, hx.1⟩
  · rintro ⟨i, l⟩ _
    rfl

theorem deRhamDifferential_zero : deRhamDifferential₂ (0 : FormCoefficients ι A) = 0 := by
  funext K j
  simp [deRhamDifferential₂]

variable [Fintype ι]

def wt (K : Finset ι) (j : ι →₀ ℕ) : ℕ := (∑ i, j i) + K.card

def scale₃ (g : ℕ → A) (ω : FormCoefficients ι A) : FormCoefficients ι A := fun K j => g (wt K j) * ω K j

theorem sum_add_single (j : ι →₀ ℕ) (l : ι) :
    (∑ i, (j + Finsupp.single l 1 : ι →₀ ℕ) i) = (∑ i, j i) + 1 := by
  simp [Finsupp.add_apply, Finset.sum_add_distrib, Finsupp.single_apply]

theorem wt_erase_add {K : Finset ι} {i : ι} (hi : i ∈ K) (j : ι →₀ ℕ) :
    wt (K.erase i) (j + Finsupp.single i 1) = wt K j := by
  unfold wt
  rw [sum_add_single, Finset.card_erase_of_mem hi]
  have := Finset.card_pos.mpr ⟨i, hi⟩
  omega

theorem dR_scl_comm (g : ℕ → A) (ω : FormCoefficients ι A) : deRhamDifferential₂ (scale₃ g ω) = scale₃ g (deRhamDifferential₂ ω) := by
  funext K j
  simp only [deRhamDifferential₂, scale₃, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [wt_erase_add hi]
  ring

omit [LinearOrder ι] in
theorem scaleForm_zero (g : ℕ → A) : scale₃ g (0 : FormCoefficients ι A) = 0 := by
  funext K j
  simp [scale₃]


end ChangeOfWeight.NullFamilyForms
end
section

namespace ChangeOfWeight.NullFamilyForms

open Finset

variable {ι : Type*} [LinearOrder ι] [Fintype ι] {A : Type*} [CommRing A]

noncomputable def iE (ω : FormCoefficients ι A) : FormCoefficients ι A := fun K j =>
  ∑ l ∈ univ \ K, if 0 < j l then
    insertionSign₂ l (insert l K) * ω (insert l K) (j - Finsupp.single l 1) else 0

omit [LinearOrder ι] in
theorem sdiff_erase_eq [DecidableEq ι] {K : Finset ι} {i : ι} (hi : i ∈ K) :
    univ \ K.erase i = insert i (univ \ K) := by
  ext m
  by_cases h : m = i
  · subst h; simp [hi]
  · simp [h]

omit [LinearOrder ι] [Fintype ι] in
theorem add_single_apply_ne [DecidableEq ι] (j : ι →₀ ℕ) {i l : ι} (h : i ≠ l) :
    (j + Finsupp.single i 1 : ι →₀ ℕ) l = j l := by
  rw [Finsupp.add_apply, Finsupp.single_eq_of_ne h.symm, add_zero]

omit [LinearOrder ι] [Fintype ι] in
theorem sub_single_apply_ne [DecidableEq ι] (j : ι →₀ ℕ) {i l : ι} (h : i ≠ l) :
    (j - Finsupp.single i 1 : ι →₀ ℕ) l = j l := by
  rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne h.symm, Nat.sub_zero]

theorem dR_iE_apply (ω : FormCoefficients ι A) (K : Finset ι) (j : ι →₀ ℕ) :
    deRhamDifferential₂ (iE ω) K j = (∑ i ∈ K, ((j i : A) + 1)) * ω K j +
      ∑ i ∈ K, ∑ l ∈ univ \ K, insertionSign₂ i K * (((j i : A) + 1) *
        (if 0 < j l then insertionSign₂ l (insert l (K.erase i)) *
          ω (insert l (K.erase i)) (j + Finsupp.single i 1 - Finsupp.single l 1) else 0)) := by
  unfold deRhamDifferential₂ iE
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [sdiff_erase_eq hi, Finset.sum_insert (by simp [hi]),
    if_pos (by simp), Finset.insert_erase hi, add_tsub_cancel_right,
    mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · linear_combination ((j i : A) + 1) * ω K j * insertionSign₂_mul_self (A := A) i K
  · refine Finset.sum_congr rfl fun l hl => ?_
    have hli : i ≠ l := by
      rintro rfl
      simp [hi] at hl
    rw [add_single_apply_ne j hli]

theorem iE_dR_apply (ω : FormCoefficients ι A) (K : Finset ι) (j : ι →₀ ℕ) :
    iE (deRhamDifferential₂ ω) K j = (∑ l ∈ univ \ K, (j l : A)) * ω K j +
      ∑ l ∈ univ \ K, ∑ i ∈ K, (if 0 < j l then insertionSign₂ l (insert l K) *
        (insertionSign₂ i (insert l K) * (((j i : A) + 1) *
          ω ((insert l K).erase i) (j - Finsupp.single l 1 + Finsupp.single i 1))) else 0) := by
  unfold deRhamDifferential₂ iE
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hlK : l ∉ K := (Finset.mem_sdiff.mp hl).2
  by_cases h : 0 < j l
  · simp only [if_pos h]
    rw [Finset.sum_insert hlK, Finset.erase_insert hlK,
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr h)]
    have e : ((j - Finsupp.single l 1 : ι →₀ ℕ) l : A) + 1 = (j l : A) := by
      rw [Finsupp.tsub_apply, Finsupp.single_eq_same, ← Nat.cast_succ]
      congr 1
      omega
    rw [e, mul_add, Finset.mul_sum]
    congr 1
    · linear_combination (j l : A) * ω K j * insertionSign₂_mul_self (A := A) l (insert l K)
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hli : l ≠ i := by
        rintro rfl
        exact hlK hi
      rw [sub_single_apply_ne j hli]
  · have h0 : j l = 0 := by omega
    simp [h0]

end ChangeOfWeight.NullFamilyForms
end
section

namespace ChangeOfWeight.NullFamilyForms

open Finset

variable {ι : Type*} [LinearOrder ι] {A : Type*} [CommRing A]

theorem insertionSign₂_swap_insert {i l : ι} {K : Finset ι} (hi : i ∈ K) (hl : l ∉ K) :
    insertionSign₂ (A := A) i K * insertionSign₂ l (insert l (K.erase i)) =
      -(insertionSign₂ l (insert l K) * insertionSign₂ i (insert l K)) := by
  unfold insertionSign₂
  rw [cntBelow_insert_self, cntBelow_insert_self]
  have hil : i ≠ l := by
    rintro rfl
    exact hl hi
  have h1 := cntBelow_erase (l := l) hi
  have h2 := cntBelow_insert (l := i) hl
  rcases lt_or_gt_of_ne hil with h | h
  · rw [if_pos h] at h1
    rw [if_neg (not_lt.mpr h.le)] at h2
    rw [← h1, h2]
    simp only [add_zero, pow_add, pow_one]
    ring
  · rw [if_pos h] at h2
    rw [if_neg (not_lt.mpr h.le)] at h1
    rw [← h1, h2]
    simp only [add_zero, pow_add, pow_one]
    ring

omit [LinearOrder ι] in
theorem add_sub_single_comm [DecidableEq ι] (j : ι →₀ ℕ) {i l : ι} (hil : i ≠ l) :
    j + Finsupp.single i 1 - Finsupp.single l 1 = j - Finsupp.single l 1 + Finsupp.single i 1 := by
  ext m
  simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
  split_ifs with h1 h2 h2 <;> (try subst h1) <;> (try subst h2) <;> first | omega | exact (hil rfl).elim

variable [Fintype ι]

theorem cross_cancel (ω : FormCoefficients ι A) (K : Finset ι) (j : ι →₀ ℕ) :
    (∑ i ∈ K, ∑ l ∈ univ \ K, insertionSign₂ i K * (((j i : A) + 1) *
        (if 0 < j l then insertionSign₂ l (insert l (K.erase i)) *
          ω (insert l (K.erase i)) (j + Finsupp.single i 1 - Finsupp.single l 1) else 0))) +
      (∑ l ∈ univ \ K, ∑ i ∈ K, (if 0 < j l then insertionSign₂ l (insert l K) *
        (insertionSign₂ i (insert l K) * (((j i : A) + 1) *
          ω ((insert l K).erase i) (j - Finsupp.single l 1 + Finsupp.single i 1))) else 0)) = 0 := by
  rw [Finset.sum_comm (s := K) (t := univ \ K), ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun l hl => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hlK : l ∉ K := (Finset.mem_sdiff.mp hl).2
  have hil : i ≠ l := by
    rintro rfl
    exact hlK hi
  by_cases h : 0 < j l
  · simp only [if_pos h]
    rw [Finset.erase_insert_of_ne hil.symm, add_sub_single_comm j hil]
    linear_combination ((j i : A) + 1) *
      ω (insert l (K.erase i)) (j - Finsupp.single l 1 + Finsupp.single i 1) *
      insertionSign₂_swap_insert (A := A) hi hlK
  · simp only [if_neg h, mul_zero, add_zero]

theorem cartan (ω : FormCoefficients ι A) :
    deRhamDifferential₂ (iE ω) + iE (deRhamDifferential₂ ω) = fun K j => (wt K j : A) * ω K j := by
  funext K j
  show deRhamDifferential₂ (iE ω) K j + iE (deRhamDifferential₂ ω) K j = _
  rw [dR_iE_apply, iE_dR_apply]
  have hc := cross_cancel ω K j
  have hs := Finset.sum_sdiff (f := fun i => (j i : A)) (Finset.subset_univ K)
  have hw : (∑ i ∈ K, ((j i : A) + 1)) + ∑ l ∈ univ \ K, (j l : A) = (wt K j : A) := by
    unfold wt
    push_cast
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    linear_combination hs
  linear_combination ω K j * hw + hc

theorem wt_insert_sub {K : Finset ι} {l : ι} (hl : l ∉ K) {j : ι →₀ ℕ} (h : 0 < j l) :
    wt (insert l K) (j - Finsupp.single l 1) = wt K j := by
  unfold wt
  have := sum_add_single (j - Finsupp.single l 1) l
  rw [tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr h)] at this
  rw [Finset.card_insert_of_notMem hl]
  omega

theorem iE_scl_comm (g : ℕ → A) (ω : FormCoefficients ι A) : iE (scale₃ g ω) = scale₃ g (iE ω) := by
  funext K j
  simp only [iE, scale₃, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  split_ifs with h
  · rw [wt_insert_sub (Finset.mem_sdiff.mp hl).2 h]
    ring
  · simp

theorem iE_map_zero : iE (0 : FormCoefficients ι A) = 0 := by
  funext K j
  simp [iE]

end ChangeOfWeight.NullFamilyForms
end
section

namespace ChangeOfWeight.NullFamilyForms

open Finset

variable {ι : Type*} [LinearOrder ι] [Fintype ι] {A : Type*} [CommRing A]

def rho (ϖ : A) (ω : FormCoefficients ι A) : FormCoefficients ι A := scale₃ (fun w => ϖ ^ w) ω

noncomputable def hmt (Q : ℕ → A) (ω : FormCoefficients ι A) : FormCoefficients ι A :=
  iE (scale₃ (fun w => Q (w - 1)) ω)

theorem dR_rho_comm (ϖ : A) (ω : FormCoefficients ι A) : deRhamDifferential₂ (rho ϖ ω) = rho ϖ (deRhamDifferential₂ ω) := dR_scl_comm _ _

omit [LinearOrder ι] in
theorem eq_empty_of_wt {K : Finset ι} {j : ι →₀ ℕ} (h : wt K j = 0) : K = ∅ := by
  unfold wt at h
  exact Finset.card_eq_zero.mp (by omega)

theorem dR_hmt_eq_mul_rho_of_closed {Q : ℕ → A} {ϖ b : A} (hQ : ∀ m : ℕ, ((m : A) + 1) * Q m = ϖ ^ (m + 1) * b)
    {ω : FormCoefficients ι A} (hd : deRhamDifferential₂ ω = 0) (h0 : ω ∅ = 0) :
    deRhamDifferential₂ (hmt Q ω) = fun K j => b * rho ϖ ω K j := by
  have hc := cartan (scale₃ (fun w => Q (w - 1)) ω)
  rw [dR_scl_comm, hd, scaleForm_zero, iE_map_zero, add_zero] at hc
  unfold hmt
  rw [hc]
  funext K j
  simp only [rho, scale₃]
  rcases Nat.eq_zero_or_pos (wt K j) with h | h
  · have hK := eq_empty_of_wt h
    subst hK
    have := congrFun h0 j
    simp only [Pi.zero_apply] at this
    rw [this]
    ring
  · obtain ⟨m, hm⟩ : ∃ m, wt K j = m + 1 := ⟨wt K j - 1, by omega⟩
    rw [hm, Nat.add_sub_cancel]
    push_cast
    linear_combination ω K j * hQ m

omit [LinearOrder ι] [Fintype ι] in
def IsDeg (k : ℕ) (ω : FormCoefficients ι A) : Prop := ∀ K : Finset ι, K.card ≠ k → ω K = 0

omit [Fintype ι] in
theorem IsDeg.deRhamDifferential_isDeg_succ {k : ℕ} {ω : FormCoefficients ι A} (h : IsDeg k ω) : IsDeg (k + 1) (deRhamDifferential₂ ω) := by
  intro K hK
  funext j
  refine Finset.sum_eq_zero fun i hi => ?_
  have hc : (K.erase i).card ≠ k := by
    rw [Finset.card_erase_of_mem hi]
    have := Finset.card_pos.mpr ⟨i, hi⟩
    omega
  rw [h _ hc]
  simp

theorem IsDeg.iE {k : ℕ} {ω : FormCoefficients ι A} (h : IsDeg (k + 1) ω) : IsDeg k (iE ω) := by
  intro K hK
  funext j
  refine Finset.sum_eq_zero fun l hl => ?_
  have hc : (insert l K).card ≠ k + 1 := by
    rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hl).2]
    omega
  rw [h _ hc]
  simp

omit [LinearOrder ι] in
theorem IsDeg.scale₃ {k : ℕ} {ω : FormCoefficients ι A} (h : IsDeg k ω) (g : ℕ → A) : IsDeg k (scale₃ g ω) := by
  intro K hK
  funext j
  simp [ChangeOfWeight.NullFamilyForms.scale₃, h K hK]

theorem IsDeg.hmt {k : ℕ} {ω : FormCoefficients ι A} (h : IsDeg (k + 1) ω) (Q : ℕ → A) :
    IsDeg k (hmt Q ω) :=
  (h.scale₃ _).iE

omit [LinearOrder ι] [Fintype ι] in
theorem IsDeg.empty_eq_zero {k : ℕ} {ω : FormCoefficients ι A} (h : IsDeg k ω) (hk : 1 ≤ k) : ω ∅ = 0 :=
  h ∅ (by rw [Finset.card_empty]; omega)

theorem coeff_empty_eq_zero_of_dR_eq_zero (htf : ∀ (n : ℕ) (a : A), ((n : A) + 1) * a = 0 → a = 0)
    {ω : FormCoefficients ι A} (hd : deRhamDifferential₂ ω = 0) {j : ι →₀ ℕ} (hj : j ≠ 0) : ω ∅ j = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, j i ≠ 0 := by
    by_contra hc
    exact hj (Finsupp.ext fun i => by_contra fun h => hc ⟨i, h⟩)
  have e := congrFun (congrFun hd {i}) (j - Finsupp.single i 1)
  simp only [ChangeOfWeight.NullFamilyForms.deRhamDifferential₂, Finset.sum_singleton, Finset.erase_singleton, Pi.zero_apply] at e
  rw [tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero hi))] at e
  have hs : insertionSign₂ (A := A) i {i} = 1 := by
    unfold insertionSign₂ cntBelow
    rw [Finset.filter_singleton, if_neg (lt_irrefl i)]
    simp
  rw [hs, one_mul] at e
  exact htf _ _ e

end ChangeOfWeight.NullFamilyForms
end
section

namespace ChangeOfWeight.RestrictedSeriesDerivative

open Finset ChangeOfWeight.NullFamilyForms

variable {ι : Type*} [LinearOrder ι] {R : Type*} [CommRing R]

theorem cntBelow_orderEmb {L : Finset ι} {r : ℕ} (hL : L.card = r) (q : Fin r) :
    cntBelow (L.orderEmbOfFin hL q) L = q := by
  unfold cntBelow
  have e : L.filter (· < L.orderEmbOfFin hL q) =
      (Finset.Iio q).map (L.orderEmbOfFin hL).toEmbedding := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_Iio, RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨hx, hlt⟩
      have hx' : x ∈ Set.range (L.orderEmbOfFin hL) := by
        rw [Finset.range_orderEmbOfFin]; exact hx
      obtain ⟨p, rfl⟩ := hx'
      exact ⟨p, (L.orderEmbOfFin hL).lt_iff_lt.mp hlt, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem L hL p, (L.orderEmbOfFin hL).lt_iff_lt.mpr hp⟩
  rw [e, Finset.card_map, Fin.card_Iio]

theorem orderEmb_succAbove {L : Finset ι} {r : ℕ} (hL : L.card = r + 1) (q : Fin (r + 1))
    (hL' : (L.erase (L.orderEmbOfFin hL q)).card = r) (p : Fin r) :
    L.orderEmbOfFin hL (q.succAbove p) = (L.erase (L.orderEmbOfFin hL q)).orderEmbOfFin hL' p := by
  have h := Finset.orderEmbOfFin_unique hL' (f := fun p => L.orderEmbOfFin hL (q.succAbove p))
    (fun p => Finset.mem_erase.mpr ⟨fun h => Fin.succAbove_ne q p ((L.orderEmbOfFin hL).injective h),
      Finset.orderEmbOfFin_mem L hL _⟩)
    ((L.orderEmbOfFin hL).strictMono.comp (Fin.strictMono_succAbove q))
  exact congrFun h p

theorem card_erase_orderEmb {L : Finset ι} {r : ℕ} (hL : L.card = r + 1) (q : Fin (r + 1)) :
    (L.erase (L.orderEmbOfFin hL q)).card = r := by
  rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem L hL q), hL]; rfl

theorem sortedWedge_eq_det (a : ι → ι → R) : ∀ (r : ℕ) (K L : Finset ι) (hK : K.card = r) (hL : L.card = r),
    sortedWedge a K L = (Matrix.of fun p q : Fin r => a (K.orderEmbOfFin hK p) (L.orderEmbOfFin hL q)).det := by
  intro r
  induction r with
  | zero =>
    intro K L hK hL
    obtain rfl := Finset.card_eq_zero.mp hK
    obtain rfl := Finset.card_eq_zero.mp hL
    rw [sortedWedge_empty, Matrix.det_isEmpty]
    simp [eK]
  | succ r ih =>
    intro K L hK hL
    have hcK : K.orderEmbOfFin hK 0 ∈ K := Finset.orderEmbOfFin_mem K hK 0
    have hs := card_erase_orderEmb hK 0
    have hcs : ∀ x ∈ K.erase (K.orderEmbOfFin hK 0), K.orderEmbOfFin hK 0 < x := by
      intro x hx
      obtain ⟨hx0, hxK⟩ := Finset.mem_erase.mp hx
      have hx' : x ∈ Set.range (K.orderEmbOfFin hK) := by
        rw [Finset.range_orderEmbOfFin]; exact hxK
      obtain ⟨p, rfl⟩ := hx'
      refine (K.orderEmbOfFin hK).lt_iff_lt.mpr (lt_of_le_of_ne (Fin.zero_le p) fun h => hx0 ?_)
      rw [← h]
    have e : sortedWedge a K = sortedWedge a (insert (K.orderEmbOfFin hK 0) (K.erase (K.orderEmbOfFin hK 0))) := by
      rw [Finset.insert_erase hcK]
    have hsum : ∀ F : ι → R, ∑ i ∈ L, F i = ∑ q : Fin (r + 1), F (L.orderEmbOfFin hL q) := fun F => by
      have h := Finset.sum_map Finset.univ (L.orderEmbOfFin hL).toEmbedding F
      rw [Finset.map_orderEmbOfFin_univ] at h
      exact h
    rw [e, sortedWedge_insert_min a hcs, Matrix.det_succ_row_zero]
    unfold wedge1
    rw [hsum]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hLq := card_erase_orderEmb hL q
    rw [ih _ _ hs hLq, Matrix.of_apply]
    have hM : (Matrix.of fun p p' : Fin r => a ((K.erase (K.orderEmbOfFin hK 0)).orderEmbOfFin hs p)
        ((L.erase (L.orderEmbOfFin hL q)).orderEmbOfFin hLq p')) =
        (Matrix.of fun p q : Fin (r + 1) => a (K.orderEmbOfFin hK p) (L.orderEmbOfFin hL q)).submatrix
          Fin.succ q.succAbove := by
      ext p p'
      simp only [Matrix.submatrix_apply, Matrix.of_apply]
      rw [orderEmb_succAbove hL q hLq, ← orderEmb_succAbove hK 0 hs, Fin.zero_succAbove]
    rw [hM]
    unfold insertionSign₂
    rw [cntBelow_orderEmb]
    ring

end ChangeOfWeight.RestrictedSeriesDerivative
end
section

noncomputable section
namespace ChangeOfWeight.FiniteLengthDegreeBounds

section
variable {A : Type} [CommRing A]

theorem length_lt_top_of_kill_max (𝔪 : Ideal A) [h𝔪 : 𝔪.IsMaximal] (Q : Type) [AddCommGroup Q] [Module A Q]
    [Module.Finite A Q] (hQ : ∀ r ∈ 𝔪, ∀ q : Q, r • q = 0) : Module.length A Q < ⊤ := by
  have ht : Module.IsTorsionBySet A Q 𝔪 := fun q r => hQ r.1 r.2 q
  let _ : Module (A ⧸ 𝔪) Q := ht.module
  have : IsScalarTower A (A ⧸ 𝔪) Q := ht.isScalarTower
  let _ : Field (A ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  have : Module.Finite (A ⧸ 𝔪) Q := Module.Finite.of_restrictScalars_finite A (A ⧸ 𝔪) Q
  rw [Module.length_eq_of_surjective (R := A ⧸ 𝔪) (S := A) Ideal.Quotient.mk_surjective]
  exact Module.length_ne_top.lt_top

theorem length_lt_top_of_pow (𝔪 : Ideal A) [𝔪.IsMaximal] (𝔟 𝔠 : Ideal A) (h𝔟 : 𝔟.FG) (h𝔪 : 𝔪 ≤ 𝔟 ⊔ 𝔠)
    (k : ℕ) : ∀ (L : Type) [AddCommGroup L] [Module A L] [Module.Finite A L],
      (∀ r ∈ 𝔠, ∀ v : L, r • v = 0) → (∀ r ∈ 𝔟 ^ k, ∀ v : L, r • v = 0) → Module.length A L < ⊤ := by
  induction k with
  | zero =>
    intro L _ _ _ _ hb
    have hsub : Subsingleton L := ⟨fun x y => by
      have hx := hb 1 (by rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top) x
      have hy := hb 1 (by rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top) y
      rw [one_smul] at hx hy
      rw [hx, hy]⟩
    rw [Module.length_eq_zero_iff.mpr hsub]
    exact ENat.natCast_lt_top 0
  | succ k ih =>
    intro L _ _ _ hc hb
    let P : Submodule A L := 𝔟 • ⊤
    have hPfg : Module.Finite A P := Module.Finite.iff_fg.mpr (Submodule.FG.smul h𝔟 Module.Finite.fg_top)
    have hP : Module.length A P < ⊤ := by
      refine ih P (fun r hr v => Subtype.ext ?_) (fun r hr v => Subtype.ext ?_)
      · change r • (v : L) = 0
        exact hc r hr v
      · change r • (v : L) = 0
        have h1 : r • (v : L) ∈ (𝔟 ^ (k + 1) • ⊤ : Submodule A L) := by
          rw [pow_succ, Submodule.mul_smul]
          exact Submodule.smul_mem_smul hr v.2
        have h2 : (𝔟 ^ (k + 1) • ⊤ : Submodule A L) ≤ ⊥ :=
          Submodule.smul_le.mpr (fun r hr n _ => by rw [hb r hr n]; exact zero_mem _)
        exact (Submodule.mem_bot A).mp (h2 h1)
    have hQ : Module.length A (L ⧸ P) < ⊤ := by
      refine length_lt_top_of_kill_max 𝔪 (L ⧸ P) (fun r hr q => ?_)
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp (h𝔪 hr)
      obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective P q
      rw [← LinearMap.map_smul, add_smul, hc z hz v, add_zero, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact Submodule.smul_mem_smul hy Submodule.mem_top
    rw [Module.length_eq_add_of_exact P.subtype P.mkQ Subtype.val_injective (Submodule.mkQ_surjective P)
      (LinearMap.exact_subtype_mkQ P)]
    exact ENat.add_lt_top.mpr ⟨hP, hQ⟩
end

end ChangeOfWeight.FiniteLengthDegreeBounds
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace IwahoriHeckeAction

section
variable {R X : Type} [CommRing R] [AddCommMonoid X] [Module R X] (s : R)

theorem pow_comm (f : X →+ X) (hf : ∀ x, f (s • x) = s • f x) (t : Submonoid.powers s) (x : X) :
    f (t • x) = t • f x := by
  obtain ⟨t, k, rfl⟩ := t
  show f ((s ^ k) • x) = (s ^ k) • f x
  induction k generalizing x with
  | zero => simp
  | succ k ih => rw [pow_succ, mul_smul, ih, hf, ← mul_smul]

def awayLocalizedAddHom (f : X →+ X) (hf : ∀ x, f (s • x) = s • f x) :
    LocalizedModule (Submonoid.powers s) X →+ LocalizedModule (Submonoid.powers s) X where
  toFun y := y.liftOn (fun q => LocalizedModule.mk (f q.1) q.2) (by
    rintro ⟨m, t⟩ ⟨m', t'⟩ ⟨u, hu⟩
    rw [LocalizedModule.mk_eq]
    refine ⟨u, ?_⟩
    rw [← pow_comm s f hf, ← pow_comm s f hf, ← pow_comm s f hf, ← pow_comm s f hf]
    exact congrArg f hu)
  map_zero' := by
    rw [← LocalizedModule.zero_mk 1, LocalizedModule.liftOn_mk, map_zero, LocalizedModule.zero_mk]
  map_add' y y' := by
    induction y using LocalizedModule.induction_on with
    | h m t =>
      induction y' using LocalizedModule.induction_on with
      | h m' t' =>
        rw [LocalizedModule.mk_add_mk, LocalizedModule.liftOn_mk, LocalizedModule.liftOn_mk,
          LocalizedModule.liftOn_mk, LocalizedModule.mk_add_mk, map_add, pow_comm s f hf, pow_comm s f hf]

theorem awayLocalizedAddHom_mk (f : X →+ X) (hf : ∀ x, f (s • x) = s • f x) (m : X) (t : Submonoid.powers s) :
    awayLocalizedAddHom s f hf (LocalizedModule.mk m t) = LocalizedModule.mk (f m) t := by
  rfl

theorem awayLocalizedAddHom_mk_smul (f : X →+ X) (hf : ∀ x, f (s • x) = s • f x) (c : R) (hc : ∀ x, f (c • x) = c • f x)
    (t' : Submonoid.powers s) (y : LocalizedModule (Submonoid.powers s) X) :
    awayLocalizedAddHom s f hf (Localization.mk c t' • y) =
      Localization.mk c t' • awayLocalizedAddHom s f hf y := by
  induction y using LocalizedModule.induction_on with
  | h m t =>
    rw [LocalizedModule.mk_smul_mk, awayLocalizedAddHom_mk, awayLocalizedAddHom_mk, LocalizedModule.mk_smul_mk, hc]

theorem awayLocalizedAddHom_comp (f g : X →+ X) (hf : ∀ x, f (s • x) = s • f x) (hg : ∀ x, g (s • x) = s • g x)
    (y : LocalizedModule (Submonoid.powers s) X) :
    awayLocalizedAddHom s (f.comp g) (fun x => by simp only [AddMonoidHom.comp_apply]; rw [hg, hf]) y = awayLocalizedAddHom s f hf (awayLocalizedAddHom s g hg y) := by
  induction y using LocalizedModule.induction_on with
  | h m t => rw [awayLocalizedAddHom_mk, awayLocalizedAddHom_mk, awayLocalizedAddHom_mk]; rfl

theorem awayLocalizedAddHom_congr (f g : X →+ X) (hf : ∀ x, f (s • x) = s • f x) (hg : ∀ x, g (s • x) = s • g x) (e : ∀ x, f x = g x)
    (y : LocalizedModule (Submonoid.powers s) X) : awayLocalizedAddHom s f hf y = awayLocalizedAddHom s g hg y := by
  induction y using LocalizedModule.induction_on with
  | h m t => rw [awayLocalizedAddHom_mk, awayLocalizedAddHom_mk, e]

end
end IwahoriHeckeAction
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace IwahoriSphericalScalar

section tr
variable {B T M : Type} [CommRing B] [CommRing T] [AddCommGroup M] [Module T M] [Module B M] (f : B →+* T)
  (hf : ∀ (b : B) (x : M), b • x = f b • x)

def tEnd : T →+* Module.End B M where
  toFun t :=
    { toFun := fun x => t • x
      map_add' := smul_add t
      map_smul' := fun b x => by simp only [hf, RingHom.id_apply, smul_smul, mul_comm] }
  map_one' := LinearMap.ext fun x => one_smul T x
  map_mul' a b := LinearMap.ext fun x => mul_smul a b x
  map_zero' := LinearMap.ext fun x => zero_smul T x
  map_add' a b := LinearMap.ext fun x => add_smul a b x

theorem tR_apply (t : T) (x : M) : tEnd f hf t x = t • x := rfl

theorem smul_end (b : B) (φ : Module.End B M) : b • φ = tEnd f hf (f b) * φ :=
  LinearMap.ext fun x => by
    rw [LinearMap.smul_apply, Module.End.mul_apply, tR_apply, hf]

theorem tR_comm (a b : T) : Commute (tEnd f hf a) (tEnd f hf b) := by
  rw [Commute, SemiconjBy, ← map_mul, ← map_mul, mul_comm]

end tr

theorem inv_comm {R : Type} [MonoidWithZero R] {u X : R} (hu : IsUnit u) (h : Commute u X) :
    Commute (Ring.inverse u) X := by
  obtain ⟨u', rfl⟩ := hu
  rw [Ring.inverse_unit]
  exact Commute.units_inv_left h

theorem pull {ι R : Type} [DecidableEq ι] [Monoid R] (F : ι → R) (v : ι) :
    ∀ (l : List ι), v ∈ l → l.Nodup → (∀ w ∈ l, w ≠ v → Commute (F v) (F w)) →
      (l.map F).prod = F v * ((l.erase v).map F).prod
  | [], hv, _, _ => absurd hv List.not_mem_nil
  | a :: t, hv, hnd, hc => by
    by_cases hav : a = v
    · subst hav
      simp
    · have hvt : v ∈ t := by
        rcases List.mem_cons.mp hv with h | h
        · exact absurd h.symm hav
        · exact h
      have ih := pull F v t hvt (List.nodup_cons.mp hnd).2 fun w hw hwv => hc w (List.mem_cons_of_mem _ hw) hwv
      have e : (a :: t).erase v = a :: t.erase v := by simp [hav]
      rw [e, List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, ← mul_assoc, ← mul_assoc,
        (hc a List.mem_cons_self hav).eq]

theorem prod_mul_pow {ι R : Type} [Monoid R] (g : ι → R) (E : R) :
    ∀ l : List ι, (∀ i ∈ l, Commute (g i) E) → (l.map g).prod * E ^ l.length = (l.map fun i => g i * E).prod
  | [], _ => by simp
  | a :: t, h => by
    have ih := prod_mul_pow g E t fun i hi => h i (List.mem_cons_of_mem _ hi)
    have hc : Commute ((t.map g).prod) E := Commute.list_prod_left _ _ fun x hx => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      exact h i (List.mem_cons_of_mem _ hi)
    have h2 : Commute ((t.map g).prod * E ^ t.length) E := hc.mul_left ((Commute.refl E).pow_left _)
    rw [List.map_cons, List.prod_cons, List.length_cons, pow_succ, List.map_cons, List.prod_cons, ← ih]
    calc g a * (t.map g).prod * (E ^ t.length * E) = g a * (((t.map g).prod * E ^ t.length) * E) := by
          simp only [mul_assoc]
      _ = g a * (E * ((t.map g).prod * E ^ t.length)) := by rw [h2.eq]
      _ = _ := by simp only [mul_assoc]

theorem kill_step {B M : Type} [CommRing B] [AddCommGroup M] [Module B M] (C Rest Fv F'v : Module.End B M)
    (Sset : Set (Module.End B M)) (hC : ∀ x, C (Fv (Rest x)) = 0)
    (hspan : ∀ x, F'v x ∈ Submodule.span B {y | ∃ a ∈ Submonoid.closure Sset, ∃ x', y = a (Fv x')})
    (hF'R : Commute F'v Rest) (hFR : Commute Fv Rest) (hS : ∀ s ∈ Sset, Commute s (C * Rest)) :
    ∀ x, C (F'v (Rest x)) = 0 := by
  intro x
  have hcl : Submonoid.closure Sset ≤ Submonoid.centralizer {C * Rest} :=
    Submonoid.closure_le.mpr fun s hs => Submonoid.mem_centralizer_iff.mpr fun g hg => by
      rw [Set.mem_singleton_iff.mp hg]; exact (hS s hs).eq.symm
  have hle : Submodule.span B {y | ∃ a ∈ Submonoid.closure Sset, ∃ x', y = a (Fv x')} ≤
      LinearMap.ker (C * Rest) := Submodule.span_le.mpr (by
    rintro y ⟨a, ha, x', rfl⟩
    have hac : (C * Rest) * a = a * (C * Rest) := Submonoid.mem_centralizer_iff.mp (hcl ha) (C * Rest) rfl
    have h1 : Rest (Fv x') = Fv (Rest x') := (LinearMap.congr_fun hFR.eq x').symm
    show (C * Rest) (a (Fv x')) = 0
    rw [← Module.End.mul_apply, hac, Module.End.mul_apply, Module.End.mul_apply, h1, hC, map_zero])
  have h2 := hle (hspan x)
  rw [LinearMap.mem_ker, Module.End.mul_apply] at h2
  have h3 : F'v (Rest x) = Rest (F'v x) := LinearMap.congr_fun hF'R.eq x
  rw [h3, h2]

end IwahoriSphericalScalar
end ChangeOfWeight
end
end
section

open EichlerShimuraIwahori.IwahoriHeckeStatements

noncomputable section
namespace ChangeOfWeight
namespace IwahoriSphericalScalar

section sc
variable {T : Type} [CommRing T]
def clearedThetaProd (q : ℕ) (U : ℕ → T) (m i : ℕ) : T := (q : T) ^ i * U (i + 1) * ∏ k ∈ (Finset.range (m + 1)).erase i, U k
def prodRangeSucc (U : ℕ → T) (m : ℕ) : T := ∏ k ∈ Finset.range (m + 1), U k
def distinctPairList (m : ℕ) : List (Fin m × Fin m) := ((Finset.univ : Finset (Fin m × Fin m)).filter fun p => p.1 ≠ p.2).toList
def clearedDeltaPow (q : ℕ) (U : ℕ → T) (m N : ℕ) : T :=
  ((distinctPairList m).map fun p => clearedThetaProd q U m p.1 - (q : T) * clearedThetaProd q U m p.2).prod ^ N
end sc

variable {B T M : Type} [CommRing B] [CommRing T] [AddCommGroup M] [Module T M] [Module B M] (f : B →+* T)
  (hf : ∀ (b : B) (x : M), b • x = f b • x) {K : Type} [Field K] (L : DiscretelyValuedFieldData K) (m : ℕ) (R : HeckeRingModule (iwahoriSubgroup L m) B M)
  (U : ℕ → T) (hU : ∀ k ≤ m, ∀ x, iwahoriOperatorU₂ L R k x = U k • x) (hunit : ∀ j, IsUnit (iwahoriOperatorU₂ L R j))

include hU in
theorem opUM_eq_tEnd (k : ℕ) (hk : k ≤ m) : iwahoriOperatorU₂ L R k = tEnd f hf (U k) := LinearMap.ext (hU k hk)

include hU hunit in
theorem th_comm (i : ℕ) (hi : i < m) (t : T) : Commute (thM L R i) (tEnd f hf t) := by
  rw [thM, smul_end f hf, opUM_eq_tEnd f hf L m R U hU (i + 1) hi, opUM_eq_tEnd f hf L m R U hU i hi.le]
  refine Commute.mul_left (tR_comm f hf _ _) (Commute.mul_left (tR_comm f hf _ _) (inv_comm ?_ (tR_comm f hf _ _)))
  rw [← opUM_eq_tEnd f hf L m R U hU i hi.le]; exact hunit i

include hU hunit in
theorem th_mul (i : ℕ) (hi : i < m) : thM L R i * tEnd f hf (prodRangeSucc U m) = tEnd f hf (clearedThetaProd L.q U m i) := by
  have hmem : i ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
  have hinv : Ring.inverse (tEnd f hf (U i)) * tEnd f hf (U i) = 1 := by
    apply Ring.inverse_mul_cancel
    rw [← opUM_eq_tEnd f hf L m R U hU i hi.le]; exact hunit i
  rw [thM, smul_end f hf, opUM_eq_tEnd f hf L m R U hU (i + 1) hi, opUM_eq_tEnd f hf L m R U hU i hi.le, prodRangeSucc,
    ← Finset.mul_prod_erase _ _ hmem, map_mul]
  calc tEnd f hf (f ((L.q : B) ^ i)) * (tEnd f hf (U (i + 1)) * Ring.inverse (tEnd f hf (U i))) *
        (tEnd f hf (U i) * tEnd f hf (∏ k ∈ (Finset.range (m + 1)).erase i, U k))
      = tEnd f hf (f ((L.q : B) ^ i)) * (tEnd f hf (U (i + 1)) *
        ((Ring.inverse (tEnd f hf (U i)) * tEnd f hf (U i)) * tEnd f hf (∏ k ∈ (Finset.range (m + 1)).erase i, U k))) := by
        simp only [mul_assoc]
    _ = tEnd f hf (clearedThetaProd L.q U m i) := by
        rw [hinv, one_mul, ← map_mul, ← map_mul, clearedThetaProd, map_pow, map_natCast, mul_assoc]

include hU hunit in
theorem g_comm (p : Fin m × Fin m) (t : T) :
    Commute (thM L R p.1 - (L.q : B) • thM L R p.2) (tEnd f hf t) := by
  rw [smul_end f hf]
  exact (th_comm f hf L m R U hU hunit p.1 p.1.2 t).sub_left
    ((tR_comm f hf _ _).mul_left (th_comm f hf L m R U hU hunit p.2 p.2.2 t))

include hU hunit in
theorem g_mul (p : Fin m × Fin m) :
    (thM L R p.1 - (L.q : B) • thM L R p.2) * tEnd f hf (prodRangeSucc U m) =
      tEnd f hf (clearedThetaProd L.q U m p.1 - (L.q : T) * clearedThetaProd L.q U m p.2) := by
  rw [sub_mul, smul_mul_assoc, th_mul f hf L m R U hU hunit p.1 p.1.2, th_mul f hf L m R U hU hunit p.2 p.2.2,
    smul_end f hf, map_natCast f, map_sub, map_mul]

include hU hunit in
theorem delta_eq (N : ℕ) :
    ((distinctPairList m).map fun p => thM L R p.1 - (L.q : B) • thM L R p.2).prod ^ N *
      tEnd f hf (prodRangeSucc U m) ^ ((distinctPairList m).length * N) = tEnd f hf (clearedDeltaPow L.q U m N) := by
  have h1 := prod_mul_pow (fun p => thM L R p.1 - (L.q : B) • thM L R p.2) (tEnd f hf (prodRangeSucc U m)) (distinctPairList m)
    (fun p _ => g_comm f hf L m R U hU hunit p _)
  simp only [g_mul f hf L m R U hU hunit] at h1
  have h2 : ((distinctPairList m).map fun p => tEnd f hf (clearedThetaProd L.q U m p.1 - (L.q : T) * clearedThetaProd L.q U m p.2)).prod =
      tEnd f hf (((distinctPairList m).map fun p => clearedThetaProd L.q U m p.1 - (L.q : T) * clearedThetaProd L.q U m p.2).prod) := by
    rw [map_list_prod, List.map_map]; rfl
  have hc : Commute (((distinctPairList m).map fun p => thM L R p.1 - (L.q : B) • thM L R p.2).prod)
      (tEnd f hf (prodRangeSucc U m) ^ (distinctPairList m).length) := by
    refine Commute.pow_right (Commute.list_prod_left _ _ fun x hx => ?_) _
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
    exact g_comm f hf L m R U hU hunit p _
  rw [clearedDeltaPow, map_pow, ← h2, ← h1, hc.mul_pow, pow_mul]

include hU hunit in
theorem span_of (N : ℕ) (S : Submodule B M)
    (hS : ∀ x, (((distinctPairList m).map fun p => thM L R p.1 - (L.q : B) • thM L R p.2).prod ^ N) x ∈ S) :
    ∀ x, tEnd f hf (clearedDeltaPow L.q U m N) x ∈ S := fun x => by
  rw [← delta_eq f hf L m R U hU hunit N, Module.End.mul_apply]
  exact hS _

end IwahoriSphericalScalar
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace IwahoriSphericalScalar

variable {T : Type} [CommRing T]

theorem clearedThetaProd_mem (S : Subring T) (q : ℕ) (U : ℕ → T) (m i : ℕ) (hi : i < m) (h : ∀ k ≤ m, U k ∈ S) :
    clearedThetaProd q U m i ∈ S := by
  refine S.mul_mem (S.mul_mem (S.pow_mem (natCast_mem S q) _) (h _ hi)) (S.prod_mem fun k hk => h k ?_)
  have := Finset.mem_range.mp (Finset.mem_of_mem_erase hk)
  omega

theorem clearedDeltaPow_mem (S : Subring T) (q : ℕ) (U : ℕ → T) (m N : ℕ) (h : ∀ k ≤ m, U k ∈ S) : clearedDeltaPow q U m N ∈ S := by
  refine S.pow_mem (S.list_prod_mem fun x hx => ?_) _
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
  exact S.sub_mem (clearedThetaProd_mem S q U m _ p.1.2 h) (S.mul_mem (natCast_mem S q) (clearedThetaProd_mem S q U m _ p.2.2 h))

variable {F : Type} [Field F] (z : T →+* F) (q : ℕ) (U : ℕ → T) (m : ℕ)

theorem map_clearedThetaProd (hU : ∀ k ≤ m, z (U k) ≠ 0) (i : ℕ) (hi : i < m) :
    z (clearedThetaProd q U m i) = (q : F) ^ i * z (U (i + 1)) / z (U i) * z (prodRangeSucc U m) := by
  have hmem : i ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
  have h0 := hU i hi.le
  rw [clearedThetaProd, prodRangeSucc, ← Finset.mul_prod_erase _ _ hmem, map_mul, map_mul, map_mul, map_pow, map_natCast]
  field_simp

theorem map_prodRangeSucc_ne_zero (hU : ∀ k ≤ m, z (U k) ≠ 0) : z (prodRangeSucc U m) ≠ 0 := by
  rw [prodRangeSucc, map_prod]
  exact Finset.prod_ne_zero_iff.mpr fun k hk => hU k (by have := Finset.mem_range.mp hk; omega)

theorem map_clearedDeltaPow_ne_zero (N : ℕ) (hU : ∀ k ≤ m, z (U k) ≠ 0)
    (hg : ∀ a < m, ∀ b < m, a ≠ b → (q : F) ^ a * z (U (a + 1)) / z (U a) ≠
      (q : F) * ((q : F) ^ b * z (U (b + 1)) / z (U b))) : z (clearedDeltaPow q U m N) ≠ 0 := by
  rw [clearedDeltaPow, map_pow]
  refine pow_ne_zero _ fun h0 => ?_
  rw [map_list_prod, List.prod_eq_zero_iff, List.map_map] at h0
  obtain ⟨p, hp, hz⟩ := List.mem_map.mp h0
  have hne : p.1 ≠ p.2 := by
    simpa [distinctPairList] using hp
  have hne' : (p.1 : ℕ) ≠ p.2 := fun e => hne (Fin.ext e)
  simp only [Function.comp, map_sub, map_mul, map_natCast, map_clearedThetaProd z q U m hU _ p.1.2, map_clearedThetaProd z q U m hU _ p.2.2] at hz
  have hP := map_prodRangeSucc_ne_zero z U m hU
  apply hg _ p.1.2 _ p.2.2 hne'
  have : ((q : F) ^ (p.1 : ℕ) * z (U (p.1 + 1)) / z (U p.1) - (q : F) * ((q : F) ^ (p.2 : ℕ) * z (U (p.2 + 1)) /
    z (U p.2))) * z (prodRangeSucc U m) = 0 := by rw [← hz]; ring
  rcases mul_eq_zero.mp this with h | h
  · exact sub_eq_zero.mp h
  · exact absurd h hP

end IwahoriSphericalScalar
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace ShiftedPointRestriction
open MvPowerSeries MvPowerSeries.WithPiTopology Filter

variable {σ O : Type} [CommRing O] [UniformSpace O] [IsUniformAddGroup O] [IsTopologicalRing O]
  [IsLinearTopology O O] [CompleteSpace O] [T2Space O] [Finite σ]

def shPt (a : σ → O) : σ → MvPowerSeries σ O := fun s => X s + C (a s)

theorem hasEvalSh (a : σ → O) (ha : ∀ s, IsTopologicallyNilpotent (a s)) : HasEval (shPt a) := by
  refine ⟨fun s => MvPowerSeries.LinearTopology.isTopologicallyNilpotent_of_constantCoeff ?_, ?_⟩
  · simpa [shPt] using ha s
  · rw [Filter.cofinite_eq_bot]; exact tendsto_bot

def shift (a : σ → O) (ha : ∀ s, IsTopologicallyNilpotent (a s)) :
    MvPowerSeries σ O →+* MvPowerSeries σ O :=
  eval₂Hom (continuous_C) (hasEvalSh a ha)

theorem shift_X (a : σ → O) (ha : ∀ s, IsTopologicallyNilpotent (a s)) (s : σ) :
    shift a ha (X s) = X s + C (a s) := by
  simp [shift, coe_eval₂Hom, shPt]

theorem shift_C (a : σ → O) (ha : ∀ s, IsTopologicallyNilpotent (a s)) (c : O) :
    shift a ha (C c) = C c := by
  simp [shift, coe_eval₂Hom]

theorem shift_cont (a : σ → O) (ha : ∀ s, IsTopologicallyNilpotent (a s)) : Continuous (shift a ha) := by
  rw [shift, coe_eval₂Hom]; exact continuous_eval₂ continuous_C (hasEvalSh a ha)

theorem homExt {f g : MvPowerSeries σ O →+* MvPowerSeries σ O} (hf : Continuous f) (hg : Continuous g)
    (hC : ∀ c, f (C c) = g (C c)) (hX : ∀ s, f (X s) = g (X s)) : f = g := by
  have h2 : f.comp (MvPolynomial.coeToMvPowerSeries.ringHom) = g.comp (MvPolynomial.coeToMvPowerSeries.ringHom) :=
    MvPolynomial.ringHom_ext (fun c => by simpa using hC c) (fun s => by simpa using hX s)
  have h3 : (f : MvPowerSeries σ O → MvPowerSeries σ O) ∘ MvPolynomial.toMvPowerSeries =
      (g : MvPowerSeries σ O → MvPowerSeries σ O) ∘ MvPolynomial.toMvPowerSeries := by
    funext p; exact RingHom.congr_fun h2 p
  ext1 x
  exact congrFun (denseRange_toMvPowerSeries.equalizer hf hg h3) x

theorem shift_neg (a : σ → O) (ha : ∀ s, IsTopologicallyNilpotent (a s))
    (hb : ∀ s, IsTopologicallyNilpotent ((-a) s)) (f : MvPowerSeries σ O) :
    shift (-a) hb (shift a ha f) = f := by
  have := homExt (f := (shift (-a) hb).comp (shift a ha)) (g := RingHom.id _)
    ((shift_cont _ hb).comp (shift_cont _ ha)) continuous_id (fun c => by simp [shift_C])
    (fun s => by simp [shift_X, shift_C])
  exact RingHom.congr_fun this f

end ShiftedPointRestriction
end ChangeOfWeight
end
end

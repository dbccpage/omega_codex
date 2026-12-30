import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Group.Submonoid.BigOperators
import Mathlib.Algebra.Module.NatInt
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Abel

namespace SteinbergForms.Filling
open Finset
variable {α A : Type*} [LinearOrder α] [AddCommGroup A]

def cech (ω : Finset α → A) (I : Finset α) : A := ∑ i ∈ I, (-1 : ℤ) ^ #(I.filter (· < i)) • ω (I.erase i)

theorem cech_insert (ω : Finset α → A) {m I} (h : ∀ i ∈ I, i < m) : cech ω (insert m I) = (-1 : ℤ) ^ #I • ω I + cech (ω <| insert m ·) I := by
  have n : m ∉ I := fun k => (h m k).false
  rw [cech, sum_insert n]
  congr 1; · simp [filter_insert, filter_true_of_mem h, n]
  exact sum_congr rfl fun i k => by simp [filter_insert, (h i k).not_gt, erase_insert_of_ne (h i k).ne']

theorem cech_congr {ω η : Finset α → A} {I} (h : ∀ J ⊂ I, ω J = η J) : cech ω I = cech η I := sum_congr rfl fun _ m => congrArg _ (h _ (erase_ssubset m))

theorem cech_sub_sign (ω η : Finset α → A) (I) : cech (fun J => ω J - (-1 : ℤ) ^ #J • η J) I = (-1 : ℤ) ^ #I • cech η I + cech ω I := by
  simp only [cech, smul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i m => ?_
  rw [← card_erase_add_one m, pow_succ, mul_neg_one, neg_smul, smul_sub, neg_add_eq_sub, smul_comm]

theorem exists_cech (T : Finset α) {P : Finset α → AddSubgroup A} {ω : Finset α → A} (mono : Monotone P)
    (distrib : ∀ I (S : Finset α) (J : α → Finset α), P I ⊓ (S.sup fun s => P (J s)) ≤ S.sup fun s => P (I ∩ J s)) (mem : ∀ I, ω I ∈ P I)
    (top : ω T ∈ T.sup fun i => P (T.erase i)) (z : ∀ I ⊆ T, cech ω I = 0) : ∃ η : Finset α → A, (∀ I, η I ∈ P I) ∧ ∀ I ⊆ T, cech η I = ω I := by
  induction T using Finset.induction_on_max generalizing P ω with
  | empty => exact ⟨0, by simp, by simpa [cech, eq_comm] using top⟩
  | insert m T l ih =>
    have n : m ∉ T := fun k => (l m k).false
    have sq (k : ℕ) (x : A) : (-1 : ℤ) ^ k • (-1 : ℤ) ^ k • x = x := by rw [smul_smul, ← mul_pow]; simp
    have ins (ω : Finset α → A) {I} (h : I ⊆ T) := cech_insert ω fun i k => l i (h k)
    have z' {I} (h : I ⊆ T) := (ins ω h).symm.trans (z _ (insert_subset_insert m h))
    obtain ⟨η, a, e⟩ := ih mono distrib mem (by
      refine sup_mono_fun (f := fun s => P (T ∩ insert m (T.erase s))) (fun s _ => mono (by grind)) (distrib T T _ ⟨mem T, ?_⟩)
      rw [← sq #T (ω T), eq_neg_of_add_eq_zero_left (z' le_rfl)]
      exact AddSubgroup.zsmul_mem _ (neg_mem (sum_mem fun i k => zsmul_mem (le_sup (f := fun s => P (insert m (T.erase s))) k (mem _)) _)) _)
      fun I h => z I (h.trans (subset_insert ..))
    rw [sup_insert, erase_insert n] at top
    obtain ⟨x, p, y, q, s⟩ := AddSubgroup.mem_sup.1 top
    obtain ⟨η, a, e, t⟩ : ∃ η : Finset α → A, (∀ I, η I ∈ P I) ∧ (∀ I ⊆ T, cech η I = ω I) ∧ η T = (-1 : ℤ) ^ #T • x :=
      ⟨Function.update η T _, (Function.forall_update_iff η fun I x => x ∈ P I).2 ⟨zsmul_mem p _, fun I _ => a I⟩,
        fun I h => (cech_congr fun J k => Function.update_of_ne (k.trans_subset h).ne ..).trans (e I h), Function.update_self ..⟩
    obtain ⟨ζ, b, f⟩ := ih (P := (P <| insert m ·)) (ω := fun I => ω (insert m I) - (-1 : ℤ) ^ #I • η I) (fun _ _ h => mono (insert_subset_insert m h))
      (fun I S J => by simpa only [← insert_inter_distrib] using distrib (insert m I) S (insert m <| J ·))
      (fun I => sub_mem (mem _) (zsmul_mem (mono (subset_insert ..) (a I)) _))
      (by rw [t, sq, ← s, add_sub_cancel_left]; exact sup_mono_fun (fun i k => mono (erase_insert_of_ne (l i k).ne').le) q)
      fun I h => by rw [cech_sub_sign, e I h, z' h]
    refine ⟨fun I => if m ∈ I then ζ (I.erase m) else η I, fun I => ?_, fun I h => ?_⟩
    · dsimp only; split_ifs with k; exacts [by simpa only [insert_erase k] using b (I.erase m), a I]
    · by_cases k : m ∈ I
      · have h := subset_insert_iff.1 h
        rw [← insert_erase k, ins _ h, cech_congr (η := ζ) fun J j => by simp [show m ∉ J from fun x => n (h (j.1 x))], f _ h]; simp
      · exact (cech_congr fun J j => by simp [show m ∉ J from fun x => k (j.1 x)]).trans (e I ((subset_insert_iff_of_notMem k).1 h))

end SteinbergForms.Filling

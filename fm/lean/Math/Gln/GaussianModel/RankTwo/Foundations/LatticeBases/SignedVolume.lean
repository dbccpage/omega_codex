import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.LatticeBasis

noncomputable section
namespace RankTwoForms.ValuedField
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology

variable {K : Lin} [Tensor K] [ValuedField K] {ι κ α : Type} [Finite ι] [Finite κ] {M N P Q : K.Mod ι} {s t : ℝ}

abbrev Comm (M N : K.Mod ι) : Prop := M ≲ N ∧ N ≲ M

@[inherit_doc] scoped infix:50 " ≋ " => Comm

macro_rules | `(tactic| within) => `(tactic| ((with_reducible (intros; refine And.intro ?_ ?_)) <;> within))

namespace Comm

@[refl] protected theorem refl (M : K.Mod ι) : M ≋ M := by within
@[symm] protected theorem symm (h : M ≋ N) : N ≋ M := by within
@[trans] protected theorem trans (h : M ≋ N) (k : N ≋ P) : M ≋ P := by within
theorem span_eq (h : M ≋ N) : span M = span N := h.1.span_le.antisymm h.2.span_le
theorem core_eq (h : M ≋ N) : core M = core N := h.1.core_le.antisymm h.2.core_le
theorem freeRk_eq (h : M ≋ N) : freeRk M = freeRk N := by rw [freeRk, h.span_eq, h.core_eq, freeRk]
theorem exists_pos (h : M ≋ N) : ∃ t, 0 < t ∧ twist t M ≤ N ∧ twist t N ≤ M := ((eventually_gt_atTop 0).and (h.1.eventually.and h.2.eventually)).exists

end Comm

def vol (M N : K.Mod ι) : ℝ := len M N - len N M

@[simp] theorem vol_self (M : K.Mod ι) : vol M M = 0 := sub_self _
theorem vol_swap (M N : K.Mod ι) : vol N M = -vol M N := (neg_sub ..).symm
theorem vol_of_ge (h : N ≤ M) : vol M N = len M N := by simp [vol, len_of_le h]
theorem vol_of_le (h : M ≤ N) : vol M N = -len N M := by simp [vol, len_of_le h]
theorem vol_nonneg (h : N ≤ M) : 0 ≤ vol M N := vol_of_ge h ▸ len_nonneg M N
theorem vol_le_len (M N : K.Mod ι) : vol M N ≤ len M N := sub_le_self _ (len_nonneg ..)
theorem abs_vol_le (M N : K.Mod ι) : |vol M N| ≤ len M N + len N M := by have := len_nonneg M N; have := len_nonneg N M; grind [vol]
@[simp] theorem vol_move (g) (M N : K.Mod ι) : vol (move g M) (move g N) = vol M N := by simp [vol]

theorem vol_add_vol (M N P : K.Mod ι) (w : M ≋ N := by within) (w' : N ≋ P := by within) : vol M N + vol N P = vol M P := len_cocycle M N P

theorem vol_eq_of_le (h : P ≤ M) (h' : P ≤ N) (w : M ⊔ N ≲ P := by within) : vol M N = len M P - len N P := len_sub_len_of_le h h'
theorem vol_eq_of_ge (h : M ≤ P) (h' : N ≤ P) (w : P ≲ M ⊓ N := by within) : vol M N = len P N - len P M := len_sub_len_of_ge h h'

@[gcongr] theorem vol_mono (h : M ≤ P) (h' : Q ≤ N) (w : P ≲ Q := by within) (w' : N ≲ M := by within) : vol M N ≤ vol P Q := sub_le_sub (len_mono h h') (len_mono h' h)

theorem eq_of_le_of_vol_le (h : N ≤ M) (v : vol M N ≤ 0) (w : M ≲ N := by within) : M = N := (le_of_len w (vol_of_ge h ▸ v)).antisymm h

theorem vol_twist (t : ℝ) (M N : K.Mod ι) (w : M ≋ N := by within) : vol (twist t M) (twist t N) = vol M N := by
  rw [vol, len_twist t M N, len_twist t N M, vol]

@[simp] theorem vol_twist_self (t : ℝ) (M : K.Mod ι) : vol M (twist t M) = t * freeRk M := by
  obtain h | h := le_total 0 t
  · rw [vol_of_ge (twist_le M h), len_twist_eq_freeRk M h]
  · rw [vol_of_le (le_twist M h), len_twist_left .., len_twist_eq_freeRk M (by simpa)]; ring

theorem vol_twist_right (t : ℝ) (M N : K.Mod ι) (w : M ≋ N := by within) : vol M (twist t N) = vol M N + t * freeRk M := by
  rw [← vol_add_vol M N _, vol_twist_self, w.freeRk_eq]

theorem vol_twist_left (t : ℝ) (M N : K.Mod ι) (w : M ≋ N := by within) : vol (twist t M) N = vol M N - t * freeRk M := by
  rw [← vol_add_vol M (twist t M) N, vol_twist_self]; ring

theorem vol_le_mul (h : twist t M ≤ N) (w : N ≲ M := by within) : vol M N ≤ t * freeRk M := (vol_mono le_rfl h).trans_eq (vol_twist_self t M)
theorem mul_le_vol (h : N ≤ twist t M) (w : M ≲ N := by within) : t * freeRk M ≤ vol M N := (vol_twist_self t M).ge.trans (vol_mono le_rfl h)

theorem vol_sup_add_inf (M N P : K.Mod ι) (w : M ≋ N := by within) (w' : M ≋ P := by within) : vol M (N ⊔ P) + vol M (N ⊓ P) = vol M N + vol M P := by
  rw [← vol_add_vol M P (N ⊔ P), ← vol_add_vol M N (N ⊓ P), vol_of_le (le_sup_right : P ≤ _), vol_of_ge (inf_le_left : _ ≤ N), len_sup, len_inf]; ring

theorem vol_split (P M N : K.Mod ι) (w : M ≋ N := by within) : vol (M ⊓ P) (N ⊓ P) + vol (M ⊔ P) (N ⊔ P) = vol M N := by
  have k {M Q : K.Mod ι} (h : Q ≤ M) (w : M ≲ Q) : len (M ⊓ P) (Q ⊓ P) + len (M ⊔ P) (Q ⊔ P) = len M Q := by
    rw [len_inf_of_le inf_le_right, len_sup_of_le le_sup_right, len_split P h]
  obtain ⟨Q, m, n, q⟩ : ∃ Q, Q ≤ M ∧ Q ≤ N ∧ M ≲ Q := ⟨M ⊓ N, by simp [w.1]⟩
  rw [vol_eq_of_le (inf_le_inf_right P m) (inf_le_inf_right P n), vol_eq_of_le (sup_le_sup_right m P) (sup_le_sup_right n P), vol_eq_of_le m n]
  linarith [k m q, k n (w.2.trans q)]

theorem vol_exact (f : Mat ι κ) (M N : K.Mod ι) (w : M ≋ N := by within) :
    vol (M ⊓ Lin.Sub.ker f) (N ⊓ Lin.Sub.ker f) + vol (M.map f) (N.map f) = vol M N := by
  rw [← vol_split (Lin.Sub.ker f) M N, add_right_inj, vol, vol, len_map_map f M N, len_map_map f N M, len_sup_of_le le_sup_right,
    len_sup_of_le le_sup_right]

theorem _root_.Maass.GraphIso.vol_relImage {R : K.Mod (ι ⊕ κ)} {E' E F' F} (i : GraphIso R E' E F' F) (m : M ∈ Set.Icc E' E) (n : N ∈ Set.Icc E' E)
    (w : M ≋ N := by within) : vol (R.relImage M) (R.relImage N) = vol M N := by rw [vol, i.len_relImage m.2 n.1, i.len_relImage n.2 m.1, vol]

theorem Basis.vol_down {E : K.Sub κ} (b : Basis M E) (N P : K.Mod ι) (w : M ≋ N := by within) (w' : M ≋ P := by within) :
    vol (b.down N) (b.down P) = vol N P := by rw [vol, b.len_down w.span_eq.ge w'.core_eq.le, b.len_down w'.span_eq.ge w.core_eq.le, vol]

theorem vol_prod (M N : K.Mod ι) (P Q : K.Mod κ) (w : M ≋ N := by within) (w' : P ≋ Q := by within) : vol (M.prod P) (N.prod Q) = vol M N + vol P Q := by
  rw [vol, len_prod M N P Q, len_prod N M Q P, vol, vol]; ring

theorem vol_pi [Fintype α] (M N : α → K.Mod ι) (w : ∀ a, M a ≋ N a := by within) : vol (.pi M) (.pi N) = ∑ a, vol (M a) (N a) := by
  simp [vol, len_pi M N fun a => (w a).1, len_pi N M fun a => (w a).2]

theorem vol_left (M N : K.Mod ι) (w : M ≋ N := by within) : vol (M.left κ) (N.left κ) = Nat.card κ * vol M N := by
  rw [vol, len_left M N, len_left N M, vol, mul_sub]

theorem vol_right (M N : K.Mod ι) (w : M ≋ N := by within) : vol (M.right κ) (N.right κ) = Nat.card κ * vol M N := by
  rw [vol, len_right M N, len_right N M, vol, mul_sub]

theorem vol_reindex (e : ι ≃ κ) (M N : K.Mod ι) (w : M ≋ N := by within) : vol (M.reindex e) (N.reindex e) = vol M N := by
  rw [vol, len_reindex e M N, len_reindex e N M, vol]

theorem len_le_add_of_inf (A : K.Sub ι) (h : 0 ≤ t) (l : twist t M ≤ N) : len M N ≤ len (M ⊓ sub A) N + t * exc (span M) A := by
  have a := len_le_mul_freeRk (M := M ⊔ sub A) (N := M ⊓ N ⊔ sub A) h (by rw [Hom.map_sup, twist_sub]; gcongr; exact le_inf (twist_le M h) l)
  rw [len_sup_of_le le_sup_right] at a
  rw [← len_inf M N, ← len_split (sub A) inf_le_left, inf_comm M N, len_inf_of_le inf_le_left, inf_comm N]
  grw [a]; simp only [freeRk, exc, Hom.map_sup, span_sub, core_sub]; gcongr; simp

theorem len_le_add_of_sup (A : K.Sub ι) (h : 0 ≤ t) (l : twist t M ≤ N) (l' : N ≤ M) : len M N ≤ len M (N ⊔ sub A) + t * rk A := by
  rw [← len_split (sub A) l', add_comm]
  grw [len_le_mul_rk (Y := M ⊓ sub A) h (((twist t).mono inf_le_left).trans l)]; gcongr; simp

theorem abs_vol_le_mul (l : twist t M ≤ N) (l' : twist t N ≤ M) : |vol M N| ≤ t * freeRk M :=
  abs_le.2 ⟨by simpa using mul_le_vol (twist_le_iff.1 l'), vol_le_mul l⟩

theorem abs_vol_sub_inf_le (A : K.Sub ι) (h : 0 ≤ t) (l : twist t M ≤ N) (l' : twist t N ≤ M) :
    |vol M N - vol (M ⊓ sub A) (N ⊓ sub A)| ≤ t * exc (span M) A := by
  rw [← vol_split (sub A) M N, add_sub_cancel_left]
  grw [abs_vol_le_mul (t := t) (by simp [le_sup_of_le_left l]) (by simp [le_sup_of_le_left l'])]
  simp only [freeRk, exc, Hom.map_sup, span_sub, core_sub]; gcongr; simp

theorem abs_vol_sub_sup_le (A : K.Sub ι) (h : 0 ≤ t) (l : twist t M ≤ N) (l' : twist t N ≤ M) : |vol M N - vol (M ⊔ sub A) (N ⊔ sub A)| ≤ t * rk A := by
  rw [← vol_split (sub A) M N, add_sub_cancel_right]
  grw [abs_vol_le_mul (t := t) (by simp [inf_le_of_left_le l]) (by simp [inf_le_of_left_le l']), freeRk_le]; gcongr; simp

end RankTwoForms.ValuedField

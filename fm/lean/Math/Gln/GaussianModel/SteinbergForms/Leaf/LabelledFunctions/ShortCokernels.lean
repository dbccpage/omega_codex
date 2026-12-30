import Gln.GaussianModel.SteinbergRankThree.Adic.OperatorCalculus
import Gln.GaussianModel.SteinbergRankThree.Adic.Lattice.Sites

noncomputable section
namespace SteinbergForms.Leaf
open GaussianFoundations Maass RankTwoForms ValuedField Filter
open SteinbergRankThree (Bop)
open SteinbergRankThree.Datum (ℓ)

variable [SteinbergRankThree.Datum] {K : Lin} [Tensor K] [ValuedField K] {x y e : Bop K} {ε δ t : ℝ}

structure Shrinks (x : Bop K) (ε : ℝ) : Prop where
  norm_le : ‖x‖ ≤ 1
  within : ball 0 ≲ x.lattice
  len_le : len (ball 0) x.lattice ≤ ε

namespace Shrinks

theorem nonneg (h : Shrinks x ε) : 0 ≤ ε := (len_nonneg ..).trans h.len_le
theorem mono (h : Shrinks x ε) (l : ε ≤ δ) : Shrinks x δ := ⟨h.1, h.2, h.3.trans l⟩
theorem one : Shrinks (1 : Bop K) 0 := by constructor <;> simp

theorem mul (h : Shrinks x ε) (k : Shrinks y δ) : Shrinks (x * y) (ε + δ) := by
  have w : x.lattice ≲ (x * y).lattice := k.within.imp fun t l => by rw [Bop.lattice_mul, Bop.lattice, ← act_twist]; gcongr
  refine ⟨(norm_mul_le_of_le h.1 k.1).trans (by simp), h.2.trans w, (len_triangle _ _ _ h.2 w).trans (add_le_add h.3 ?_)⟩
  rw [Bop.lattice_mul]; exact (len_act_le _ _ _ k.2).trans k.3

theorem perm (h : Shrinks x ε) (g : Equiv.Perm Site) : Shrinks (g • x) ε :=
  ⟨by simpa using h.1, by simpa using (move_within_iff (g := g)).2 h.2, by simpa using (len_move g ..).trans_le h.3⟩

theorem power (p : 0 ≤ t) : Shrinks (Bop.power K t).1 t := by
  have e : (Bop.power K t).1.lattice = ball t := by simp [Bop.lattice]
  exact ⟨by simpa using Real.rpow_le_one_of_one_le_of_nonpos Bop.one_lt.le (neg_nonpos.2 p), by simp [e], by simp [e, len_ball_ball p]⟩

theorem exists_le {α : Type} [Finite α] {a : K.Map Unit α} {X Z : K.Mod α} (l : a.act (ball 0) ≤ X) (w : X ≲ Z) :
    ∃ x : Bop K, Shrinks x (len X Z) ∧ a.act x.lattice ≤ Z := by
  obtain ⟨x, e⟩ := Bop.exists_lattice (ball 0 ⊓ a.submodulePreimage Z) inf_le_left.within
  have v := l.trans_within w
  refine ⟨x, ⟨Bop.norm_le_one_iff.2 (e ▸ inf_le_left), ?_, ?_⟩, act_le_iff.2 (e ▸ inf_le_right)⟩ <;> rw [e]
  · exact within_inf_iff.2 ⟨by simp, v.imp fun t h => act_le_iff.1 (by rwa [act_twist])⟩
  · rw [len_inf, ← SteinbergRankThree.len_act_eq _ _ _ v]; exact len_mono_left l _ w

theorem exists_ore (h : Shrinks y δ) (k : ‖x‖ ≤ 1) : ∃ x' y', Shrinks x' δ ∧ ‖y'‖ ≤ 1 ∧ x * x' = y * y' := by
  obtain ⟨x', s, l⟩ := exists_le (Bop.norm_le_one_iff.1 k) h.2
  rw [← Bop.lattice_mul, Bop.lattice_le_iff] at l
  exact ⟨x', l.imp fun _ => .intro (s.mono h.3)⟩

theorem exists_mul_eq (h : Shrinks x ε) (k : Shrinks y δ) : ∃ x' y', Shrinks x' δ ∧ ‖y'‖ ≤ 1 ∧ x * x' = y * y' := k.exists_ore h.1

theorem exists_proj (h : Shrinks x (t * δ)) (p : 0 < t) :
    ∃ x' e : Bop K, ‖x'‖ ≤ 1 ∧ ‖e‖ ≤ 1 ∧ e * e = e ∧ 1 - δ ≤ e.rank ∧ x * x' = (Bop.power K t).1 * e := by
  obtain ⟨A, l, r⟩ := exists_lat_le_lead t x.lattice
  obtain ⟨e, i, j, rfl⟩ := Bop.exists_proj A
  obtain ⟨x', a, b⟩ := (Bop.lattice_le_iff (a := (Bop.power K t).1 * e)).1 <| le_trans (by
    simpa [Bop.lattice_mul, lat, -Hom.map_inf] using And.intro (le_sub_span e.lattice) (Bop.norm_le_one_iff.1 i)) l
  refine ⟨x', e, a, i, j, ?_, b.symm⟩
  have := (len_triangle _ _ (ball t) h.2 (x.lattice_within.trans (by simp))).trans (add_le_add h.3 (len_ball_le_lead (Bop.norm_le_one_iff.1 h.1) p.le))
  rw [len_ball_ball p.le, ← r, red.rk_eq] at this; simp at this; unfold Bop.rank; nlinarith

theorem of_proj (h : ‖e‖ ≤ 1) (k : e * e = e) (p : 0 ≤ t) : Shrinks (e + (Bop.power K t).1 * (1 - e)) (t * (1 - e.rank)) := by
  have tw (y : Bop K) : twist t y.lattice = ((Bop.power K t).1 * y).lattice := by simp [Bop.lattice_mul]
  have c := ((Bop.on_power (K := K) ∅ t).central e).eq
  have i := (power (K := K) p).1
  generalize (Bop.power K t).1 = w at *
  have add {a b : Bop K} (h : ‖a‖ ≤ 1) (k : ‖b‖ ≤ 1) : ‖a + b‖ ≤ 1 := (IsUltrametricDist.norm_add_le_max ..).trans (max_le h k)
  have mul {b : Bop K} (k : ‖b‖ ≤ 1) : ‖w * b‖ ≤ 1 := by simpa using norm_mul_le_of_le i k
  have n : ‖1 - e‖ ≤ 1 := sub_eq_add_neg 1 e ▸ add (by simp) (by simpa)
  have a : (e + w * (1 - e)) * e = e := by simp [add_mul, mul_assoc, sub_mul, k]
  have b : (e + w * (1 - e)) * (1 - e) = w * (1 - e) := by rw [mul_one_sub (_ + _), a]; abel
  have u := add h (mul n)
  generalize e + w * (1 - e) = x at *
  have l : twist t (1 - e).lattice ≤ x.lattice := by rw [tw, ← b]; exact Bop.lattice_mul_le x n
  have m : ball 0 ≤ (1 - e).lattice ⊔ x.lattice := by
    exact le_of_eq_of_le (by rw [sub_add_cancel, Bop.lattice_one]) ((Bop.lattice_add_le (1 - e) e).trans (sup_le_sup_left (a ▸ Bop.lattice_mul_le x h) _))
  have v : (1 - e).lattice ⊔ x.lattice ≲ x.lattice := sup_within_iff.2 ⟨⟨t, l⟩, le_rfl.within⟩
  refine ⟨u, m.trans_within v, (len_mono_left m _ v).trans ?_⟩
  rw [len_sup, ← Bop.rank_one_sub k]; simpa [Bop.rank, -map_sub] using len_le_mul_rk p l

end Shrinks

end SteinbergForms.Leaf

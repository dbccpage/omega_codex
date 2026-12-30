import Gln.GaussianModel.SteinbergForms.FilledFibre.Forms.LinearEquations

noncomputable section
namespace SteinbergForms.Filling
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Lin.Sub
open SteinbergRankThree (Bop)
open SteinbergRankThree.Datum (ℓ)
open Divisor (Ample)
open FilledFibreForms

variable [SteinbergRankThree.Datum] {n : ℕ} {K : Lin} [Tensor K] [ValuedField K] {D E F : Divisor n} {S : Set Site}

structure Forms.Inverse (Y : Forms n K) (D : Divisor n) (a b : Y.Pt → Bop K) : Prop where
  left : Y.Integral D a
  right : Y.Integral (-D) b
  mul : a * b =ᶠ[Y.large] 1

namespace Forms
variable {Y : Forms n K} {a b c d : Y.Pt → Bop K}

namespace Integral
theorem zero : Y.Integral D 0 := ⟨zero_mem _, .of_forall fun _ => norm_zero.trans_le (by positivity)⟩
theorem const {c : Bop K} (l : ‖c‖ ≤ 1) : Y.Integral 0 fun _ => c := ⟨Y.const_mem c, .of_forall (by simp [l])⟩
theorem one : Y.Integral 0 1 := const norm_one.le
theorem add (h : Y.Integral D a) (k : Y.Integral D b) : Y.Integral D (a + b) :=
  ⟨add_mem h.1 k.1, (h.2.and k.2).mono fun _ h => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h.1 h.2)⟩
theorem neg (h : Y.Integral D a) : Y.Integral D (-a) := ⟨neg_mem h.1, by simpa using h.2⟩
theorem mul (h : Y.Integral D a) (k : Y.Integral E b) (e : D + E = F := by first | rfl | abel1) : Y.Integral F (a * b) :=
  e ▸ ⟨Y.mul_mem h.1 k.1, (h.2.and k.2).mono fun _ h => (norm_mul_le_of_le h.1 h.2).trans_eq (by rw [_root_.map_add, Real.rpow_add (one_pos.trans Bop.one_lt)])⟩
protected theorem perm (h : Y.Integral D a) (g : Equiv.Perm Site) : Y.Integral D (g • a) := ⟨Y.perm_mem g h.1, by simpa using h.2⟩
theorem lattice_le (h : Y.Integral D a) : ∀ᶠ y in Y.large, (a y).lattice ≤ ball (-Y.weight y D) := h.2.mono fun _ h => Bop.norm_le_iff.1 (by simpa using h)
end Integral

namespace Inverse
theorem symm (h : Y.Inverse D a b) : Y.Inverse (-D) b a := ⟨h.2, by simpa using h.1, h.3.mono fun _ => mul_eq_one_comm.1⟩
theorem comp (h : Y.Inverse D a b) (k : Y.Inverse E c d) : Y.Inverse (D + E) (a * c) (d * b) :=
  ⟨h.1.mul k.1, k.2.mul h.2, (h.3.and k.3).mono fun y ⟨(h : a y * b y = 1), (k : c y * d y = 1)⟩ => by simp [mul_assoc, ← mul_assoc (c y), k, h]⟩
protected theorem perm (h : Y.Inverse D a b) (g : Equiv.Perm Site) : Y.Inverse D (g • a) (g • b) :=
  ⟨h.1.perm g, h.2.perm g, h.3.mono fun _ e => by simpa using congr(g • $e)⟩

theorem lattice (h : Y.Inverse D a b) : ∀ᶠ y in Y.large, (a y).lattice = ball (-Y.weight y D) := by
  filter_upwards [h.1.lattice_le, h.2.lattice_le, h.3] with y p q (e : a y * b y = 1)
  have := act_mono (Bop.val (a y)) q
  rw [← Bop.lattice_mul, e, act_ball, le_twist_iff] at this
  exact p.antisymm (by simpa [Bop.lattice] using this)
end Inverse
end Forms

theorem Forms.Inverse.act_lattice {Y : Frames n K} {a b} (h : Y.Inverse (E - D) a b) (v : Y.Vertex) (z : Divisor.deg D = Divisor.deg E)
    (o : Off Y.sites a) (p : Off Y.sites b) : (Y.act D E a).act (v.lattice D) = v.lattice E := by
  have i := (Frames.List.integral_of_deg (v := v.toList) (by simp [z])).2 h.1
  have j : v.Integral (D - E) b := (Frames.List.integral_of_deg (by simp [z])).2 (by simpa using h.2)
  refine (v.act_le_lattice i o).antisymm (le_trans ?_ (act_mono _ (v.act_le_lattice j p)))
  rw [← act_comp, ← Y.act_mul i.1 j.1 o p, v.act_congr (.mul ⟨i.1, o⟩ ⟨j.1, p⟩) (.one le_rfl) h.3, Y.act_self (v.lattice_le_sub E)]

namespace Fibre
variable {Y : Fibre n K} {a : Y.Pt → Bop K}

theorem exists_inverse (v : Y.Vertex) [v.Good] {θ} (z : Divisor.deg D = 0) (c : S.Countable) (h : v.Integral D a) (o : Off S a) (p : 0 < θ) (f : θ ≤ v.depth D θ a) :
    ∃ b, Y.Inverse D a b ∧ Off S b := by
  suffices ∃ b : Unit → _, Y.Inverse D a (b ()) ∧ ∀ j, Off S (b j) from let ⟨_, h, o⟩ := this; ⟨_, h, o _⟩
  refine Y.exists_off_of (fun a b => Y.Inverse D a (b ())) c Y.countable ⟨D, h.1⟩ o (fun g _ _ h => h.perm g) (fun _ h _ => ⟨_, h.2.1⟩) fun g o => ?_
  obtain ⟨x, i, e⟩ := v.exists_sum_mul (J := Unit) (D := fun _ => -D) (fun _ => .of_mem (h.perm g).1 o) (.one le_rfl) fun E _ => by
    have i : v.Integral (0 + E - (-D + E)) (g • a) := by simpa using h.perm g
    have l := v.act_le_lattice i o
    have a := v.le_len_act i o θ
    have b := len_eq_of_le_left l (twist θ (v.lattice (0 + E)))
    rw [len_twist_self _ p.le (v.bounded _), v.span_lattice] at b
    rw [show 0 + E - (-D + E) = D by abel, v.depth_perm, Y.rk_frame, Divisor.volume_congr (E := 0 + E) (by simp [z]), ← Y.rk_frame] at a
    rw [Finset.sup_const Finset.univ_nonempty]
    exact (v.act_le_lattice (by simpa using .one) .one).trans <|
      nakayama (le_of_len (by within) (by nlinarith [rk_nonneg (Y.frame (0 + E))])) p (v.bounded _)
  exact ⟨x, (Frames.List.integral_of_deg z).1 (h.perm g), (Frames.List.integral_of_deg (by simp [z])).1 (i ()).1, by simpa using e⟩

private theorem exists_full (Y : Fibre n K) (z : Divisor.deg D = 0) (c : S.Countable) : ∃ a, Y.gauss.Integral D a ∧ Off S a ∧ 1 ≤ Y.gauss.depth D 1 a := by
  have := Y.gauss.neZero
  obtain ⟨a, i, l⟩ := Y.gauss.exists_of_near (J := Unit) (A := Unit) (D := fun _ => D) (.std n 1) (c := fun _ _ => 1) (f := fun _ => 0)
    (fun _ => -Y.gauss.height D) (fun _ => 1 - Y.gauss.height D) (fun _ x => 1 - x) c (fun _ _ => one_mem _) (fun _ => zero_mem _) (by fun_prop) fun _ δ d => by
      have e := (Divisor.ample_std (n := n)).smul d
      obtain ⟨p, a, b, h⟩ := Y.gauss.exists_full e c
      obtain ⟨q, i, o, k⟩ := Y.gauss.exists_full (e.add_left z.ge) c
      refine ⟨δ, p, fun _ => q, (abs_of_pos d).le, ⟨a, b⟩, fun _ => ⟨i, o⟩, by linarith [h 1 zero_le_one], fun _ _ => le_trans ?_ d.le⟩
      simpa [Frames.List.depth, neg_add', sub_sub, -neg_add_rev] using k 1 zero_le_one
  exact ⟨a (), (i _).1, (i _).2, by simpa [Frames.List.depth] using l ()⟩

theorem exists_unit (Y : Fibre n K) (z : Divisor.deg D = 0) (c : S.Countable) : ∃ a b, Y.Inverse D a b ∧ Off S a ∧ Off S b :=
  let ⟨a, i, o, l⟩ := exists_full Y z c
  let ⟨b, h, p⟩ := exists_inverse Y.gauss z c i o one_pos l
  ⟨a, b, h, o, p⟩

theorem exists_monomial (Y : Fibre n K) (p : 0 ≤ E) (z : Divisor.deg D = Divisor.deg E) (c : S.Countable) :
    ∃ a ∈ Y.forms D, Off S a ∧ ∀ᶠ y in Y.large, (a y).lattice = ball (Y.weight y E - Y.weight y D) :=
  let ⟨a, _, h, o, _⟩ := Y.exists_unit (D := D - E) (by simp [z]) c
  ⟨a, Y.forms_mono (sub_le_self D p) h.1.1, o, by simpa using h.lattice⟩
end Fibre

end SteinbergForms.Filling

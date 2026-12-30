import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Balls.SectionCounting.Colength
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Balls.SectionCounting.NegligibleShifts

namespace RankTwoForms.Hybrid.Count
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology SubsystemClass Varieties
variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] {ι : Type} [Fintype ι] (𝓕 : Varieties Ω ι) (K g : ∀ n, SubsystemClass (Ω n)) (W : ∀ n, Sys (Ω n))

structure Vanishing where
  (N A G D J : ∀ n, (Ω n).Sub Unit)
  trivial : ∀ᶠ n in 𝓕.𝒰, subsystemClassMk (G n) (N n) (A n) = full (W n) * g n
  ball : ∀ᶠ n in 𝓕.𝒰, subsystemClassMk (D n) (N n) (A n) = full (W n) * K n
  null : 𝓕.IsSubsystem N A J 0
  ideal : 𝓕.IsSubsystem N A (G ⊓ (D ⊔ J)) 1
  le : NS.cls 𝓕 W ≤ clsMod 𝓕 A (G ⊓ (D ⊔ J)) + divisor 𝓕 K

variable {𝓕 K g W} [∀ n, Complete (Ω n)] [Nonempty ι] {X Y C : ∀ n, SubsystemClass (Ω n)} {N A G D : ∀ n, (Ω n).Sub Unit} {κ : I → ℝ}

theorem isIdeal_iff (r : 𝓕.Rational fun n => sys (N n) (A n)) : (IsIdeal 𝓕 fun n => subsystemClassMk (G n) (N n) (A n)) ↔ 𝓕.IsSubsystem N A G 1 :=
  ⟨fun h => h.share ▸ h.isSubsystem, fun h => ⟨isPart_subsystemClassMk r h.within, limShare_eq (by simpa using h.share)⟩⟩

theorem divisor_subsystemClassMk (h : IsIdeal 𝓕 fun n => subsystemClassMk (G n) (N n) (A n)) : (divisor 𝓕 fun n => subsystemClassMk (G n) (N n) (A n)) = clsMod 𝓕 A N - clsMod 𝓕 A G := by
  simpa using h.divisor_eq

theorem clsMod_le_sup (k : IsIdeal 𝓕 K) (scalar : localShare 𝓕 K K ≤ 0) (x : IsIdeal 𝓕 X) (z : divisor 𝓕 X ≤ 0) (y : IsIdeal 𝓕 Y) (c : divisor 𝓕 (K + Y) ≤ 0)
    (eg : ∀ᶠ n in 𝓕.𝒰, subsystemClassMk (G n) (N n) (A n) = Y n) (ed : ∀ᶠ n in 𝓕.𝒰, subsystemClassMk (D n) (N n) (A n) = X n * K n) : clsMod 𝓕 A N ≤ clsMod 𝓕 A (G ⊔ D) := by
  have ig := y.congr (eg.mono fun _ => Eq.symm)
  have r : 𝓕.Rational fun n => sys (N n) (A n) := by simpa using ig.whole
  have e := (isIdeal_iff r).2 (((isIdeal_iff r).1 ig).sup ((isIdeal_iff r).1 ((x.mul k).congr (ed.mono fun _ => Eq.symm))))
  have a := divisor_anti (k.1.add y.1) (k.1.add e.1) (eg.mono fun n e => SubsystemClass.add_le_add le_rfl (e.ge.trans (subsystemClassMk_le le_sup_left)))
  have b := localShare_anti (x.mul k) e (ed.mono fun n e => e.ge.trans (subsystemClassMk_le le_sup_right)) k.1
  rw [localShare, divisor_add_comm, divisor_subsystemClassMk e] at b
  class_combination a + b + c + localShare_mul_le x k k.1 + localShare_le_divisor x k.1 + divisor_add_le x k.1 + scalar + z + z

theorem divisor_add_mul_le (k : IsIdeal 𝓕 K) (x : IsIdeal 𝓕 X) (y : IsIdeal 𝓕 Y) : divisor 𝓕 (K + X * Y) ≤ divisor 𝓕 (K + X) + divisor 𝓕 (K + Y) := by
  simpa only [divisor_add_comm _ K] using divisor_mul_add_le x y k.1

set_option maxHeartbeats 400000 in
theorem exists_vanishing (k : IsIdeal 𝓕 K) (ig : IsIdeal 𝓕 g) (x : IsIdeal 𝓕 X) (y : IsIdeal 𝓕 Y) (c : IsIdeal 𝓕 C)
    (gk : ∀ n, (g n).whole = (K n).whole) (yx : ∀ n, (Y n).whole = (X n).whole) (cy : ∀ n, (C n).whole = (Y n).sub)
    (w : 𝓕.Rational W) (shift : Shifts 𝓕 W fun n => (X n).sub) (g0 : (NS.cls 𝓕 fun n => (g n).sub) = 0) (x0 : divisor 𝓕 X = 0) (ck : divisor 𝓕 C = divisor 𝓕 K)
    (scalar : localShare 𝓕 K K ≤ 0) (same : localShare 𝓕 K C ≤ 0) (coprime : divisor 𝓕 (K + Y * g) ≤ 0)
    (mass : letI V := NS.cls 𝓕 fun n => (K n).whole; letI y := NS.cls 𝓕 fun n => (Y n).sub
      (NS.cls 𝓕 W + V).vol + (y - divisor 𝓕 K).vol ≤ (NS.cls 𝓕 W + V - divisor 𝓕 K).vol + y.vol)
    (count : ∀ a, Counted 𝓕 (![fun n => (X n).whole * (K n).whole, fun n => (X n).sub * (g n).sub, fun n => (X n).sub * (K n).sub,
      fun n => (Y n).sub * (g n).sub, fun n => (C n).sub * (g n).sub] a) κ) : Nonempty (Vanishing 𝓕 K g W) := by
  obtain ⟨X, N, A, rfl⟩ := exists_subsystemClassMk X
  choose Y' e using fun n => exists_part ((yx n).trans (whole_subsystemClassMk ..))
  obtain rfl := funext e
  choose C' e using fun n => exists_part ((cy n).trans (sub_subsystemClassMk ..))
  obtain rfl := funext e
  have ew := (shift.rational w x.sub.over).2
  obtain ⟨θ, θ0, t, close⟩ := shift
  simp only [sub_subsystemClassMk] at close
  obtain ⟨A', own⟩ := skolem.1 (close.mono fun _ => exists_kernel)
  have (n : I) : ∃ (G D V B : _) (S : Set Site), (∀ a, On S (![N, A, A', X, Y', C'] a n)) ∧ (∀ a, On Sᶜ (![V, B, G, D] a)) ∧ subsystemClassMk G V B = g n ∧ subsystemClassMk D V B = K n := by
    obtain ⟨D, V, B, e⟩ := (K n).exists_rep
    obtain ⟨G, f⟩ := exists_part ((gk n).trans (e ▸ whole_subsystemClassMk ..))
    obtain ⟨-, -, S, s, o, -⟩ := (1 : Sys (Ω n)).exists_apart (![N, A, A', X, Y', C'] · n)
    obtain ⟨p, -, h⟩ := exists_perm_off_family s (X := fun _ : Empty => G) (by simp) ![V, B, G, D]
    exact ⟨perm p G, perm p D, perm p V, perm p B, S, o, fun a => by fin_cases a; exacts [h 0, h 1, h 2, h 3], by simpa, by simpa⟩
  choose G D V B S o o' eg ek using this
  obtain rfl := funext eg
  obtain rfl := funext ek
  simp only [Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, forall_and] at o o'
  obtain ⟨on, oa, oa', ox, oy, oc, -⟩ := o
  obtain ⟨ov, ob, og, od, -⟩ := o'
  clear gk yx cy close eg ek
  have rn : 𝓕.Rational fun n => sys (N n) (A n) := by simpa using x.whole
  have rv : 𝓕.Rational fun n => sys (V n) (B n) := by simpa using k.whole
  have sx := (isIdeal_iff rn).1 x; have sy := (isIdeal_iff rn).1 y; have sg := (isIdeal_iff rv).1 ig; have sk := (isIdeal_iff rv).1 k
  have sn := rn.over.isSubsystem; have sv := rv.over.isSubsystem
  have sc' := (isIdeal_iff (sy.rational rn one_pos)).1 c
  have sc : 𝓕.IsSubsystem N A C' 1 := ⟨sc'.const, (sc'.le.and sy.le).mono fun _ h => h.1.trans h.2, mul_one (1 : ℝ) ▸ (sc'.share.mul sy.share).congr'
    (Eventually.mono (sy.rational rn one_pos).over fun _ o => div_mul_div_cancel₀ (Sys.over_sys.1 o).2.2.ne')⟩
  have eq {Z E : ∀ n, (Ω n).Sub Unit} (z : ∀ n, On (S n) (Z n)) (e : ∀ n, On (S n)ᶜ (E n)) :
    (fun n => sys (Z n) (A n) * sys (E n) (B n)) = fun n => sys ((Z ⊓ E) n) ((A ⊔ B) n) := funext fun n => sys_mul (z n) (oa n) (e n) (ob n)
  have r : 𝓕.Rational fun n => sys ((N ⊓ V) n) ((A ⊔ B) n) := eq on ov ▸ rn.mul rv
  have mul {Z E} (z : ∀ n, On (S n) (Z n)) (e : ∀ n, On (S n)ᶜ (E n)) (i : 𝓕.IsSubsystem N A Z 1) (j : 𝓕.IsSubsystem V B E 1) :
      𝓕.IsSubsystem (N ⊓ V) (A ⊔ B) (Z ⊓ E) 1 ∧ clsMod 𝓕 (A ⊔ B) (Z ⊓ E) = clsMod 𝓕 A Z + clsMod 𝓕 B E :=
    ⟨mul_one (1 : ℝ) ▸ i.mul j (.of_forall fun n => ⟨_, ⟨on n, oa n, z n⟩, ov n, ob n, e n⟩), by
      rw [clsMod, ← eq z e, NS.cls_fun_mul (i.rational rn one_pos) (j.rational rv one_pos)]⟩
  have nv := mul on ov sn sv; have xg := mul ox og sx sg; have xk := mul ox od sx sk; have yg := mul oy og sy sg; have cg := mul oc og sc sg
  have nk := mul on od sn sk; have ng := mul on og sn sg; have yk := mul oy od sy sk; have cv := mul oc ov sc sv; have xv := mul ox ov sx sv
  simp only [Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, sub_subsystemClassMk, whole_subsystemClassMk, eq on ov, eq ox og, eq ox od, eq oy og, eq oc og] at count
  obtain ⟨c₀, c₁, c₂, c₃, c₄, -⟩ := count
  replace coprime := clsMod_le_sup (N := N ⊓ V) (A := A ⊔ B) (G := Y' ⊓ G) (D := X ⊓ D) k scalar x x0.le (y.mul ig) coprime
    (.of_forall fun n => (subsystemClassMk_mul (oy n) (on n) (oa n) (og n) (ov n) (ob n)).symm) (.of_forall fun n => (subsystemClassMk_mul (ox n) (on n) (oa n) (od n) (ov n) (ob n)).symm)
  replace same : clsMod 𝓕 (A ⊔ B) (C' ⊓ V ⊔ Y' ⊓ D) ≤ clsMod 𝓕 A Y' + clsMod 𝓕 B D := by
    rw [localShare, divisor_add_comm, (c.add k.1).divisor_eq, divisor_subsystemClassMk k] at same
    simp only [Pi.add_apply, fun n => subsystemClassMk_add (oc n) (oy n) (oa n) (od n) (ov n) (ob n), sub_subsystemClassMk, whole_subsystemClassMk] at same
    change _ - (clsMod 𝓕 (A ⊔ B) (Y' ⊓ V) - clsMod 𝓕 (A ⊔ B) (C' ⊓ V ⊔ Y' ⊓ D)) ≤ 0 at same
    class_combination same + (mul oy ov sy sv).2.le
  rw [divisor_subsystemClassMk x, sub_eq_zero] at x0
  rw [divisor_subsystemClassMk c, divisor_subsystemClassMk k, sub_eq_iff_comm] at ck
  simp only [sub_subsystemClassMk, whole_subsystemClassMk, divisor_subsystemClassMk k] at g0 ew mass
  change clsMod 𝓕 B G = 0 at g0
  change clsMod 𝓕 A X = _ at ew
  obtain ⟨R⟩ := c₀.relations
  obtain ⟨ideal, le⟩ := R.nagata ⟨c₁, xg.1⟩ ⟨c₂, xk.1⟩ ⟨c₃, yg.1⟩ ⟨c₄, cg.1⟩ (sc'.le.mono fun _ => inf_le_inf_right _) (by
      have s := cv.1.within.sup yk.1.within
      class_combination clsMod_mono r (xk.1.sup cg.1) (nk.1.within.sup s) (by
          filter_upwards [sx.le, sg.le] with n x g using sup_le_sup (inf_le_inf_right _ x) (le_sup_of_le_left (inf_le_inf_left _ g))) +
        clsMod_submodular r yk.1 nk.1.within s (sy.le.mono fun _ => inf_le_inf_right _) (.of_forall fun _ => le_sup_right) + same + nk.2.le + yk.2.ge + xk.2.ge + x0.le)
    ((clsMod_mono r (xg.1.sup yg.1) ng.1.within (by filter_upwards [sx.le, sy.le] with n x y using sup_le (inf_le_inf_right _ x) (inf_le_inf_right _ y))).trans
      (by rw [ng.2, xg.2, x0])) (by class_combination coprime + yg.2.le + xk.2.le + cg.2.ge + nv.2.ge + x0.ge + ck.le)
    (by rw [nv.2, cg.2, xk.2, yg.2, g0, add_zero, add_zero, x0, ew, ← ck]; exact mass.trans_eq (congrArg (NS.vol · + _) (by simp only [clsMod]; abel)))
  have e {E : ∀ n, (Ω n).Sub Unit} (o : ∀ n, On (S n)ᶜ (E n)) : ∀ᶠ n in 𝓕.𝒰, subsystemClassMk ((X ⊓ E) n) ((X ⊓ V) n) ((A' ⊔ B) n) = full (W n) * subsystemClassMk (E n) (V n) (B n) :=
    own.mono fun n h => by rw [← h.1, full_sys]; exact (subsystemClassMk_mul (ox n) (ox n) (oa' n) (o n) (ov n) (ob n)).symm
  have back {Z σ} (z : 𝓕.IsSubsystem (N ⊓ V) (A ⊔ B) Z σ) (l : ∀ᶠ n in 𝓕.𝒰, Z n ≤ (X ⊓ V) n) :
      𝓕.IsSubsystem (X ⊓ V) (A' ⊔ B) Z σ ∧ (σ = 1 → clsMod 𝓕 (A' ⊔ B) Z = clsMod 𝓕 (A ⊔ B) Z) := by
    have q := xv.1.rational r one_pos
    have s : 𝓕.IsSubsystem (X ⊓ V) (A ⊔ B) Z σ := ⟨z.const, l, div_one σ ▸ (z.share.div xv.1.share one_ne_zero).congr'
      (Eventually.mono r.over fun n o => div_div_div_cancel_right₀ (Sys.over_sys.1 o).2.2.ne' ..)⟩
    have m : Moves 𝓕 (fun n => subsystemClassMk (Z n) ((X ⊓ V) n) ((A ⊔ B) n)) fun n => subsystemClassMk (Z n) ((X ⊓ V) n) ((A' ⊔ B) n) :=
      .symm ⟨θ, θ0, t, own.mono fun n h => ⟨_, _, _, _, rfl, rfl, by
        simp only [Pi.inf_apply, Pi.sup_apply]
        rw [dist_kernel_inf_sup (ox n) (oa' n) (oa n) (ov n) (ob n), excess_inf_sup_of_on_compl₂ (ox n) (oa' n) (ov n) (ob n), ← mul_assoc]
        exact mul_le_mul_of_nonneg_right h.2 (exc_nonneg ..)⟩⟩
    have o : ∀ᶠ n in 𝓕.𝒰, (subsystemClassMk (Z n) ((X ⊓ V) n) ((A' ⊔ B) n)).Over (𝓕.const n) (𝓕.field n) := by
      filter_upwards [s.within, w.over, rv.over, e ov] with n z w v e
      exact over_subsystemClassMk.2 ⟨z.1, z.2, Sys.over_sys.1 (by rw [← whole_subsystemClassMk, e]; simpa using w.mul v)⟩
    refine ⟨⟨z.const, l, by simpa only [share_subsys] using m.tendsto_share (isPart_subsystemClassMk q s.within).isOver o (by simpa only [share_subsys] using s.share)⟩, ?_⟩
    rintro rfl
    have i := (isIdeal_iff q).2 s
    obtain ⟨j, -, h⟩ := m.isIdeal i o
    simpa only [sub_subsystemClassMk] using (h.rational i.sub j.sub.over).2
  have eq : ∀ᶠ n in 𝓕.𝒰, (X ⊓ G ⊓ (X ⊓ D ⊔ R.J)) n = (X ⊓ G ⊓ (X ⊓ D ⊔ R.J ⊓ (X ⊓ V))) n := by
    filter_upwards [sg.le, sk.le] with n g k
    simp only [Pi.inf_apply, Pi.sup_apply]
    rw [← sup_inf_assoc_of_le _ (inf_le_inf_left _ k), ← inf_assoc _ _ (X n ⊓ V n), inf_of_le_left (inf_le_left.trans (inf_le_inf_left _ g))]
  obtain ⟨σ, s⟩ := (R.null.within.inf xv.1.within).exists_share (A ⊔ B)
  obtain rfl := s.nonneg.antisymm (s.share_le R.null (.of_forall fun _ => inf_le_left))
  obtain ⟨i, f⟩ := back ideal (sg.le.mono fun _ g => inf_le_left.trans (inf_le_inf_left _ g))
  refine ⟨_, _, _, _, _, e og, e od, (back s (.of_forall fun _ => inf_le_right)).1, i.mono ((eq.and i.const).mono fun _ h => h.1 ▸ h.2)
    (eq.mono fun _ => le_of_eq) ((eq.and i.le).mono fun _ h => h.1 ▸ h.2), ?_⟩
  rw [divisor_subsystemClassMk k, ← show clsMod 𝓕 (A' ⊔ B) (X ⊓ G ⊓ (X ⊓ D ⊔ R.J)) = clsMod 𝓕 (A' ⊔ B) (X ⊓ G ⊓ (X ⊓ D ⊔ R.J ⊓ (X ⊓ V))) from
    congrArg NS.mk (cls_congr (eq.mono fun n e => by rw [e])), f rfl]
  class_combination le + xg.2.ge + cg.2.ge + yg.2.le + ew.ge + g0.ge + ck.le

end RankTwoForms.Hybrid.Count

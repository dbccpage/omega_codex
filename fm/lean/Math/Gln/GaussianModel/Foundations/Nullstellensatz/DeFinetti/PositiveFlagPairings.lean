import Gln.GaussianModel.Foundations.Nullstellensatz.Spins.FlagProduct
import Gln.GaussianModel.Foundations.Nullstellensatz.Shadow.Defs

noncomputable section
namespace GaussianFoundations.Nullstellensatz.DeFinettiTheory
open GaussianFoundations.Flag MeasureTheory Set Filter Real

variable {α β : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [Lattice β] [BoundedOrder β] [RankLattice β] {y z w : Flag α} {a b c d : ℝ}

theorem lawSupportedIn_const_smul (h : y.LawSupportedIn (Icc a b)) (c0 : 0 ≤ c) : (c • y).LawSupportedIn (Icc (c * a) (c * b)) :=
  y.smul_eq c0 ▸ h.comp _ measurableSet_Icc fun _ m => ⟨mul_le_mul_of_nonneg_left m.1 c0, mul_le_mul_of_nonneg_left m.2 c0⟩

theorem lawSupportedIn_of_le_of_le (h : y.LawSupportedIn (Icc a b)) (k : w.LawSupportedIn (Icc c d)) (l : y ≤ z) (l' : z ≤ w) : z.LawSupportedIn (Icc a d) := by
  rw [lawSupportedIn_Icc_iff] at *
  exact ⟨top_unique (h.1 ▸ l a), fun t m => bot_unique (k.2 t m ▸ l' t)⟩

theorem smul_mono (c : ℝ) (l : y ≤ z) : c • y ≤ c • z := Flag.comp_mono _ l

def Pos (y : Flag α) : Prop := ∃ a > 0, ∃ b, y.LawSupportedIn (Icc a b)

def lg (y : Flag α) : Flag α := Classical.epsilon fun l : Flag α => ∀ t, l t = y (exp t)

def cross (z w : Flag α) : ℝ := ∫ p, p.1 * log p.2 ∂joint z w

theorem cross_self (z : Flag α) : cross z z = -entropy z := by
  rw [cross, joint_self, integral_map (by fun_prop) (Measurable.aestronglyMeasurable (by fun_prop))]; simp [entropy, negMulLog, integral_neg]

namespace Pos
variable (h : Pos w)
include h

theorem map (f : Map α β) : Pos (w.map f) := let ⟨a, p, b, s⟩ := h; ⟨a, p, b, s.map f⟩
theorem smul (c0 : 0 < c) : Pos (c • w) := let ⟨_, p, _, s⟩ := h; ⟨_, mul_pos c0 p, _, lawSupportedIn_const_smul s c0.le⟩
theorem isWeight : IsWeight w := let ⟨_, p, b, s⟩ := h; ⟨b, s.mono (Icc_subset_Icc_left p.le)⟩
theorem ae : ∀ᵐ x ∂w.law, 0 < x := let ⟨_, p, _, s⟩ := h; Eventually.mono s fun _ m => p.trans_le m.1

theorem logFlag_spec : (∀ t, lg w t = w (exp t)) ∧ ∃ φ s, lg w = w.comp φ s ∧ ∀ᵐ x ∂w.law, φ x = log x := by
  obtain ⟨a, p, b, h⟩ := h
  have pos x : 0 < max x a := lt_max_of_lt_right p
  have s : Score fun x => log (max x a) := .of_continuous (fun x y l => log_le_log (pos x) (by gcongr))
    (Continuous.log (by fun_prop) fun x => (pos x).ne') 1 (a + |log a|) fun x => by
      have := log_le_self (pos x).le; have := log_le_log p (le_max_right x a); grind
  have e t : w.comp _ s t = w (exp t) := by
    by_cases l : exp t ≤ a
    · rw [w.comp_apply_top s fun x => by simp [le_log_iff_exp_le (pos x), l]]
      exact (top_unique ((lawSupportedIn_Icc_iff.1 h).1 ▸ w.antitone l)).symm
    · exact w.comp_apply s fun x => by simp [le_log_iff_exp_le (pos x), l]
  have k : ∀ t, lg w t = w (exp t) := Classical.epsilon_spec (p := fun l : Flag α => ∀ t, l t = w (exp t)) ⟨_, e⟩
  exact ⟨k, _, s, Flag.ext fun t => (k t).trans (e t).symm, Eventually.mono h fun x m => by rw [max_eq_left m.1]⟩

theorem logFlag_apply (t) : lg w t = w (exp t) := h.logFlag_spec.1 t

theorem logFlag_map (f : Map α β) : lg (w.map f) = (lg w).map f := by ext t; simp [h.logFlag_apply, (h.map f).logFlag_apply]

theorem cross_eq (z : Flag α) : cross z w = pair z (lg w) := by
  obtain ⟨φ, s, e, k⟩ := h.logFlag_spec.2
  rw [e, Flag.pair_comm, pair_comp, Flag.integral_swap]
  exact integral_congr_ae ((ae_snd z w k).mono fun p e => by simp [e, mul_comm])

theorem integrable (k : Pos z) {f : ℝ × ℝ → ℝ} (c : ContinuousOn f (Ioi 0 ×ˢ Ioi 0)) : Integrable f (joint z w) := by
  obtain ⟨a, p, b, h⟩ := h; obtain ⟨a', p', b', k⟩ := k
  have := (c.mono (t := Icc a' b' ×ˢ Icc a b) fun x m => ⟨p'.trans_le m.1.1, p.trans_le m.2.1⟩).integrableOn_compact (μ := joint z w)
    (isCompact_Icc.prod isCompact_Icc)
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (s := Icc a' b' ×ˢ Icc a b) ((ae_fst z w k).and (ae_snd z w h))] at this

theorem integrable_cross (k : Pos z) : Integrable (fun p => p.1 * log p.2) (joint z w) :=
  h.integrable k (continuousOn_fst.mul (continuousOn_snd.log fun _ m => m.2.ne'))

theorem cross_smul (k : Pos z) (c0 : 0 < c) : cross (c • z) (c • w) = c * (cross z w + log c * z.mean) := by
  rw [cross, smul_eq _ c0.le, smul_eq _ c0.le, integral_joint_comp _ _ _ _ _, cross, ← mean_fst z w, ← integral_const_mul,
    ← integral_add (h.integrable_cross k) ((integrable_fst z w).const_mul _), ← integral_const_mul]
  exact integral_congr_ae ((ae_snd z w h.ae).mono fun p e => by simp only [log_mul c0.ne' e.ne']; ring)

theorem gibbs (k : Pos z) : entropy z + cross z w ≤ w.mean - z.mean ∧ (w.mean - z.mean ≤ entropy z + cross z w → z = w) := by
  have i₁ : Integrable (fun p => negMulLog p.1) (joint z w) := h.integrable k (by fun_prop)
  have i₂ := h.integrable_cross k
  rw [entropy, ← integral_fst z w _, cross, ← integral_add i₁ i₂, ← mean_snd z w, ← mean_fst z w, ← integral_sub (integrable_snd z w) (integrable_fst z w)]
  have lt : ∀ᵐ p ∂joint z w, p.1 ≠ p.2 → negMulLog p.1 + p.1 * log p.2 < p.2 - p.1 := by
    filter_upwards [ae_fst z w k.ae, ae_snd z w h.ae] with p x y n
    have := log_lt_sub_one_of_pos (div_pos y x) (div_ne_one_of_ne n.symm)
    rw [log_div y.ne' x.ne', div_sub_one x.ne', lt_div_iff₀ x] at this
    rw [negMulLog]; linarith
  have le : ∀ᵐ p ∂joint z w, negMulLog p.1 + p.1 * log p.2 ≤ p.2 - p.1 := lt.mono fun p l => by
    by_cases e : p.1 = p.2
    exacts [by simp [e, negMulLog], (l e).le]
  have i₃ := (integrable_snd z w).sub (integrable_fst z w)
  have m := integral_mono_ae (i₁.add i₂) i₃ le
  refine ⟨m, fun l => eq_of_ae ?_⟩
  filter_upwards [(integral_eq_iff_of_ae_le (i₁.add i₂) i₃ le).1 (m.antisymm l), lt] with p e l
  exact by_contra fun n => (l n).ne e

theorem pair_mono (l : y ≤ z) : pair w y ≤ pair w z := (integrates_pair w y).le (integrates_pair w z) fun t => by
  simpa using Shadow.le_meanOn_sub (y := w) (s := 0) (l t) (by simp [h.isWeight.eq_top le_rfl])

variable [CompleteSpace α]

protected theorem times (k : Pos y) : Pos (times w y) :=
  let ⟨_, p, _, s⟩ := h; let ⟨_, p', _, s'⟩ := k; ⟨_, mul_pos p p', _, lawSupportedIn_times s s' p.le p'.le⟩

theorem lg_times_eq_add (k : Pos y) : lg (times w y) = lg w + lg y := by
  have m {y : Flag α} (h : Pos y) : (lg y).mean = ∫ x, log x ∂y.law := by
    obtain ⟨φ, s, e, k⟩ := h.logFlag_spec.2
    rw [e, mean_comp]; exact integral_congr_ae k
  refine (add_eq (fun a b => ?_) ?_).symm
  · rw [h.logFlag_apply, k.logFlag_apply, (h.times k).logFlag_apply]
    exact inf_le_times h.isWeight k.isWeight (exp_nonneg _) (exp_nonneg _) (exp_add ..).le
  rw [m h, m k, m (h.times k), integral_times h.isWeight k.isWeight _, ← integral_fst w y _, ← integral_snd w y _,
    ← integral_add (k.integrable h (continuousOn_fst.log fun _ m => m.1.ne')) (k.integrable h (continuousOn_snd.log fun _ m => m.2.ne'))]
  exact (integral_congr_ae (((ae_fst w y h.ae).and (ae_snd w y k.ae)).mono fun p m => log_mul m.1.ne' m.2.ne')).le

theorem cross_add_le (k : Pos y) (z : Flag α) : cross z w + cross z y ≤ cross z (times w y) := by
  rw [h.cross_eq, k.cross_eq, (h.times k).cross_eq, h.lg_times_eq_add k]; exact le_pair_add_right ..

end Pos
end GaussianFoundations.Nullstellensatz.DeFinettiTheory

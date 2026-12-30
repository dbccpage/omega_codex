import Gln.GaussianModel.Foundations.Motives.Ramps.Means
import Gln.GaussianModel.Foundations.Slopes.HarderNarasimhanSteps

noncomputable section
namespace GaussianFoundations.Motives.Averages
open GaussianFoundations.Flag MeasureTheory Set Filter Topology RampLaws
variable {L : Lin} [World L] {s c t : ℝ} {g g' : L.Sub Unit → ℝ} {X : L.Sub Unit} {Y : L.SubspaceFlag}

structure IsGain (s : ℝ) (g : L.Sub Unit → ℝ) : Prop where
  pos : 0 < s
  bot : g ⊥ = 0
  supermodular {X Z : L.Sub Unit} : Bdl X → Bdl Z → g X - ht X / s + (g Z - ht Z / s) ≤ g (X ⊔ Z) - ht (X ⊔ Z) / s + (g (X ⊓ Z) - ht (X ⊓ Z) / s)
  bound : ∃ (C : ℕ) (E : ℕ → ℝ), Summable E ∧ ∀ (k : ℕ) (X Z), X ≤ Z → |g Z - g X| ≤ (k + C) * (rk Z - rk X) + E k

def IsSteps (s : ℝ) (g : L.Sub Unit → ℝ) (Y : L.SubspaceFlag) : Prop :=
  ∀ t, Bdl (Y t) ∧ ∀ X, Bdl X → g X - ht X / s - t * rk X ≤ g (Y t) - ht (Y t) / s - t * rk (Y t)

private theorem whole : HarderNarasimhanLattice.Pair (fun X : L.Sub Unit => Bdl X) ⊥ ⊤ := ⟨by simp, by simp, le_top⟩

namespace IsGain
variable (h : IsGain s g)
include h

theorem continuous : Continuous g := Metric.continuous_iff'.2 fun X ε p => by
  obtain ⟨C, E, e, b⟩ := h.bound
  obtain ⟨k, l⟩ := (e.tendsto_atTop_zero.eventually_lt_const (half_pos p)).exists
  have c : Continuous fun Z => (k + C : ℝ) * (rk (Z ⊔ X) - rk Z) + E k + ((k + C) * (rk (Z ⊔ X) - rk X) + E k) := by fun_prop
  exact ((c.tendsto X).eventually_lt_const (by simp; linarith)).mono fun Z =>
    ((dist_triangle_left _ _ (g (Z ⊔ X))).trans (add_le_add (b k _ _ le_sup_left) (b k _ _ le_sup_right))).trans_lt (c := ε)

def hn : HarderNarasimhanLattice (fun X : L.Sub Unit => Bdl X) rk fun X => g X - ht X / s := .ofRank (fun x z => ⟨Bdl.sup x z, Bdl.inf x z, h.supermodular x z⟩) <| by
  obtain ⟨C, E, -, b⟩ := h.bound
  refine ⟨C * rk (⊤ : L.Sub Unit) + E 0, fun X x => (sub_le_self _ (div_nonneg (ht_nonneg x) h.pos.le)).trans ?_⟩
  grw [← rk_le_top X]; simpa [h.bot] using le_of_abs_le (b 0 ⊥ X bot_le)

instance : h.hn.IsComplete := HarderNarasimhanLattice.isComplete_of_closed _ fun c => IsSeqClosed.isClosed fun Z X z t => by
  simp only [mem_ofPred_eq, le_sub_comm (a := c), div_le_iff₀ h.pos] at z ⊢
  exact bdl_and_height_le_of_tendsto t ((((h.continuous.tendsto X).comp t).sub_const c).mul_const s) (.of_forall z)

theorem tame : Tame (h.hn.step ⊥ ⊤) := by
  obtain ⟨C, E, e, b⟩ := h.bound
  have n (k : ℕ) := add_nonneg (h.hn.h0_nonneg whole (-k)) (h.hn.h1_nonneg whole k)
  refine .of_sub (h.hn.step_anti whole) n ((summable_nat_add_iff C).1 ((e.add e).of_nonneg_of_le (fun _ => n _) fun k =>
    add_le_add (h.hn.h0_le whole fun X x _ _ => ?_) (h.hn.h1_le whole fun X x _ _ => ?_))) fun k => ?_
  · push_cast; rw [ht_bot, zero_div]; linarith [le_of_abs_le (b k ⊥ X bot_le), div_nonneg (ht_nonneg x) h.pos.le]
  · push_cast; rw [ht_top, zero_div]; linarith [neg_le_of_abs_le (b k X ⊤ le_top), div_nonneg (ht_nonneg x) h.pos.le]
  · have a := h.hn.le_h0 whole (h.hn.step_mem whole (k + 1)) bot_le le_top (-k)
    have b := h.hn.le_h1 whole (h.hn.step_mem whole (-(k + 1))) bot_le le_top k
    have c := h.hn.h0_step whole (k + 1)
    have d := h.hn.h1_step whole (-(k + 1))
    simp only [neg_neg, rk_bot, tails, Nat.cast_succ] at a c d ⊢; linarith

def flag : L.SubspaceFlag := ofSteps _ h.tame fun t => (h.hn.tendsto_step whole t).mono_left (nhdsWithin_mono _ Iio_subset_Iic_self)

theorem bundle_flag (t) : Bdl (h.flag t) := h.hn.step_mem whole t

theorem le_step (t) (x : Bdl X) : g X - ht X / s - t * rk X ≤ g (h.flag t) - ht (h.flag t) / s - t * rk (h.flag t) := by
  simpa only [h.bot, ht_bot, zero_div, rk_bot, sub_zero, neg_mul, ← sub_eq_add_neg, flag, coe_ofSteps] using
    (h.hn.le_h0 whole x bot_le le_top (-t)).trans_eq (h.hn.h0_step whole t)

theorem greatest (x : Bdl X) (l : g (h.flag t) - ht (h.flag t) / s - t * rk (h.flag t) ≤ g X - ht X / s - t * rk X) : X ≤ h.flag t :=
  h.hn.le_step_of_max whole x bot_le le_top (by simp only [flag, coe_ofSteps] at l; linarith [h.hn.h0_step whole t])

theorem isSteps : IsSteps s g h.flag := fun t => ⟨h.bundle_flag t, fun _ => h.le_step t⟩

theorem eq_flag (k : IsSteps s g Y) : Y = h.flag := by
  have l (t) : Y t ≤ h.flag t := h.greatest (k t).1 ((k t).2 _ (h.bundle_flag t))
  refine Flag.ext fun t => eq_of_le_of_rk_le (l t) (ge_of_tendsto (tendsto_rk (Y.tendsto_lt t)) (eventually_nhdsWithin_of_forall fun r (i : r < t) => ?_))
  nlinarith [(k r).2 _ (h.bundle_flag t), h.le_step t (k r).1]

theorem law_flag : h.flag.law = h.hn.law ⊥ ⊤ := law_eq _ fun t => by simp [h.hn.law_Ici whole, flag]

theorem mean_flag : h.flag.mean = g ⊤ := by simp [Flag.mean, law_flag, h.hn.integral_law whole (h.hn.saturated ⊥ ⊤), h.bot, ht_top]

theorem meanOn_step (t) : g (h.flag t) = h.flag.meanOn (h.flag t) + ht (h.flag t) / s := by
  have e := (h.hn.h0_step whole t).symm.trans (h.hn.h0_eq_integral whole (h.hn.saturated ⊥ ⊤) _)
  rw [meanOn_apply_eq_mul_rk_add_excess, excess, ← Flag.const_zero, integral_joint_const _ _ _, law_flag]
  simp only [h.bot, ht_bot, zero_div, rk_bot, sub_zero, ← sub_eq_add_neg, flag, coe_ofSteps] at e ⊢; linarith

theorem le_meanOn (x : Bdl X) : g X ≤ h.flag.meanOn X + ht X / s := by
  let f t := g (X ⊓ h.flag t) - ht (X ⊓ h.flag t) / s - h.flag.meanOn (X ⊓ h.flag t)
  have step {t r} (l : t ≤ r) : f t - f r ≤ (r - t) * (rk (X ⊓ h.flag t) - rk (X ⊓ h.flag r)) := by
    have i := Bdl.inf x (h.bundle_flag t)
    have a := h.supermodular i (h.bundle_flag r)
    have b := congrArg (r * ·) (rk_sup_add_inf (X ⊓ h.flag t) (h.flag r))
    simp only [inf_assoc, inf_of_le_right (h.flag.step_le l)] at a b
    have j (y : L.SubspaceFlag) := (integrates_meanOn y (X ⊓ h.flag t)).sub (integrates_meanOn y (X ⊓ h.flag r))
    have c := (j (const t)).le (j h.flag) fun u => by
      rw [const_apply]; by_cases k : u ≤ t
      · simp [k, inf_le_of_right_le (h.flag.step_le k), inf_le_of_right_le (h.flag.step_le (k.trans l))]
      · simp only [k, ite_false, bot_inf_eq]; linarith [rk_mono (inf_le_inf_left (h.flag u) (inf_le_inf_left X (h.flag.step_le l)))]
    simp only [meanOn_const, f] at c ⊢; linarith [h.le_step r (Bdl.sup i (h.bundle_flag r))]
  have mono {t r} (l : t ≤ r) : f t ≤ f r := by
    simpa using HarderNarasimhanLattice.le_of_increments (f := fun t => f (-t)) (m := fun t => rk (X ⊓ h.flag (-t))) (neg_le_neg l) fun a b _ l _ =>
      (step (neg_le_neg l)).trans_eq (by ring)
  have c := h.continuous
  have neg (t) : f t ≤ 0 := by
    have := ((show Continuous fun Z => g (X ⊓ Z) - h.flag.meanOn (X ⊓ Z) by fun_prop).tendsto' ⊥ 0 (by simp [h.bot])).comp h.flag.tendsto_atTop
    exact ge_of_tendsto this ((eventually_ge_atTop t).mono fun r l => (mono l).trans
      (sub_le_sub_right (sub_le_self _ (div_nonneg (ht_nonneg (Bdl.inf x (h.bundle_flag r))) h.pos.le)) _))
  refine ge_of_tendsto (((show Continuous fun Z => h.flag.meanOn (X ⊓ Z) + ht X / s by fun_prop).tendsto' ⊤ _ (by simp)).comp h.flag.tendsto_atBot)
    ((eventually_le_atBot 0).mono fun t l => ?_)
  have := neg t
  simp only [f, Function.comp] at this ⊢
  nlinarith [h.supermodular x (h.bundle_flag t), h.le_step t (Bdl.sup x (h.bundle_flag t)), rk_mono (le_sup_right : h.flag t ≤ X ⊔ _)]

theorem shift_le (k : IsGain s g') (l : ∀ X Z, X ≤ Z → g Z - g X + c * (rk Z - rk X) ≤ g' Z - g' X) : h.flag.shift c ≤ k.flag := Flag.le_def.2 fun t => by
  rw [shift_apply]
  refine le_sup_left.trans (k.greatest (Bdl.sup (h.bundle_flag _) (k.bundle_flag t)) ?_)
  linarith [k.supermodular (h.bundle_flag (t - c)) (k.bundle_flag t), l _ _ (inf_le_left : h.flag (t - c) ⊓ k.flag t ≤ _),
    h.le_step (t - c) (Bdl.inf (h.bundle_flag (t - c)) (k.bundle_flag t)), congrArg (t * ·) (rk_sup_add_inf (h.flag (t - c)) (k.flag t))]

end IsGain
end GaussianFoundations.Motives.Averages

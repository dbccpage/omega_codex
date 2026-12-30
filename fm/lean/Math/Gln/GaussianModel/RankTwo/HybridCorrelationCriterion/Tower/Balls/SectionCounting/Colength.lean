import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Balls.SectionCounting.DegreeZeroFrame
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.NumericalClasses.DiskantInequality

noncomputable section
namespace RankTwoForms.Hybrid
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Varieties
variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] {ι : Type} [Fintype ι] (𝓕 : Varieties Ω ι) (N A Z : ∀ n, (Ω n).Sub Unit) (κ : I → ℝ)

def Within : Prop := ∀ᶠ n in 𝓕.𝒰, 𝓕.const n (Z n) ∧ Z n ≤ N n

abbrev clsMod : NS 𝓕 := NS.cls 𝓕 fun n => sys (Z n) (A n)

structure CountedIn : Prop extends Counted 𝓕 (fun n => sys (Z n) (A n)) κ where
  ideal : 𝓕.IsSubsystem N A Z 1

structure Relations where
  J : ∀ n, (Ω n).Sub Unit
  counted : Counted 𝓕 (fun n => sys (N n) (A n)) κ
  null : 𝓕.IsSubsystem N A J 0
  eventuallyExcessRatioLe {c} : (clsMod 𝓕 A N).vol < c → ∀ᶠ n in 𝓕.𝒰, exc (N n) (J n) / (κ n * exc (N n) (A n)) ≤ c

variable {𝓕 N A Z κ} {C G K X Y : ∀ n, (Ω n).Sub Unit} {σ : ℝ}

theorem _root_.Maass.Varieties.IsSubsystem.within (h : 𝓕.IsSubsystem N A Z σ) : Within 𝓕 N Z := h.const.and h.le

theorem Within.sup (x : Within 𝓕 N X) (y : Within 𝓕 N Y) : Within 𝓕 N (X ⊔ Y) := by
  filter_upwards [x, y] with n x y using ⟨Class.sup _ x.1 y.1, sup_le x.2 y.2⟩

theorem Within.inf (x : Within 𝓕 N X) (y : Within 𝓕 N Y) : Within 𝓕 N (X ⊓ Y) := by
  filter_upwards [x, y] with n x y using ⟨Class.inf _ x.1 y.1, inf_le_left.trans x.2⟩

theorem Within.bot : Within 𝓕 N ⊥ := .of_forall fun _ => ⟨Class.bot _, bot_le⟩

theorem Within.exists_share (x : Within 𝓕 N X) (A) : ∃ σ, 𝓕.IsSubsystem N A X σ :=
  exists_isSubsystem (Eventually.mono x fun _ x => x.1) (Eventually.mono x fun _ x => x.2) A

theorem Within.ideal (x : Within 𝓕 N X) (c : 𝓕.IsSubsystem N A C 1) (l : ∀ᶠ n in 𝓕.𝒰, C n ≤ X n) : 𝓕.IsSubsystem N A X 1 :=
  c.mono (Eventually.mono x fun _ x => x.1) l (Eventually.mono x fun _ x => x.2)

variable [∀ n, Complete (Ω n)] [Nonempty ι]

section
variable (r : 𝓕.Rational fun n => sys (N n) (A n))
include r

omit [Nonempty ι] in
theorem incl_of_ideals (c : 𝓕.IsSubsystem N A C 1) (x : Within 𝓕 N X) (l : ∀ᶠ n in 𝓕.𝒰, C n ≤ X n) : 𝓕.Incl (fun n => sys (C n) (A n)) fun n => sys (X n) (A n) := by
  have i := x.ideal c l
  refine IsSubsystem.incl ⟨c.const, l, div_one (1 : ℝ) ▸ (c.share.div i.share one_ne_zero).congr' ?_⟩ (i.rational r one_pos).over
  filter_upwards [r.over] with n o using div_div_div_cancel_right₀ (Sys.over_sys.1 o).2.2.ne' ..

theorem clsMod_mono (c : 𝓕.IsSubsystem N A C 1) (x : Within 𝓕 N X) (l : ∀ᶠ n in 𝓕.𝒰, C n ≤ X n) : clsMod 𝓕 A C ≤ clsMod 𝓕 A X :=
  NS.mk_mono ((incl_of_ideals r c x l).cls_le (c.rational r one_pos).over ((x.ideal c l).rational r one_pos))

theorem clsMod_submodular (c : 𝓕.IsSubsystem N A C 1) (x : Within 𝓕 N X) (y : Within 𝓕 N Y) (cx : ∀ᶠ n in 𝓕.𝒰, C n ≤ X n) (cy : ∀ᶠ n in 𝓕.𝒰, C n ≤ Y n) :
    clsMod 𝓕 A (X ⊔ Y) + clsMod 𝓕 A C ≤ clsMod 𝓕 A X + clsMod 𝓕 A Y := by
  simpa using! NS.mk_mono (r.cls_sup_le (x.ideal c cx) (y.ideal c cy) c (by simpa using cx.and cy))

theorem clsMod_sup_null (c : 𝓕.IsSubsystem N A C 1) (z : 𝓕.IsSubsystem N A Z 0) : clsMod 𝓕 A (C ⊔ Z) ≤ clsMod 𝓕 A C := by
  simpa using! NS.mk_mono (r.cls_sup_le (R' := ⊥) c z ⟨by simp, by simp, by simp [excess_eq_zero₂.2 bot_le]⟩ (by simp))

end

theorem Counted.relations (h : Counted 𝓕 (fun n => sys (N n) (A n)) κ) : Nonempty (Relations 𝓕 N A κ) := by
  have o := h.rational.over
  obtain ⟨k, top, e⟩ := (slow_tendsto.and (slow_of_eventually (.of_forall fun m : ℕ => (tendsto_hullIn o h.unit m.cast_nonneg).eventually_le_const
    (lt_add_of_le_of_pos (h.hullInLeVol m) (Nat.one_div_pos_of_nat (n := m)))))).exists
  let J n := minimiser (𝓕.const n) (k n * κ n) (N n) (A n)
  have m : ∀ᶠ n in 𝓕.𝒰, IsMinimiser (𝓕.const n) (k n * κ n) (N n) (A n) (J n) :=
    Eventually.mono o fun n o => isMinimiser (Sys.over_sys.1 o).1 (by have := h.unit n; positivity) _
  have t := (Stable.tendsto_inv top).const_add (clsMod 𝓕 A N).vol
  refine ⟨J, h, ⟨m.mono fun _ m => m.mem, m.mono fun _ m => m.le, squeeze_zero' (.of_forall fun _ => div_nonneg (exc_nonneg ..) (exc_nonneg ..)) ?_
    (t.div_atTop (tendsto_natCast_atTop_atTop.comp top))⟩, fun l => ?_⟩
  · filter_upwards [m, e, top.eventually_gt_atTop 0] with n m e p
    have := h.unit n; have := exc_nonneg (N n) (A n)
    grw [Function.comp_apply, ← e, Sys.hull_sys, ← m.mul_share_le]
    exact le_of_eq (by field_simp)
  · filter_upwards [m, e, t.eventually_le_const (by simpa using l)] with n m e l
    have := h.unit n; have := exc_nonneg (N n) (A n)
    grw [← l, ← e, Sys.hull_sys, ← m.corank_le_unnormalisedHull, div_div, mul_comm]

namespace Relations
variable (R : Relations 𝓕 N A κ)
set_option linter.unusedSectionVars false

def co (Z : ∀ n, (Ω n).Sub Unit) : ℝ := 𝓕.lim fun n => exc (N n) (Z n ⊔ R.J n) / (κ n * exc (N n) (A n))

theorem unit_nonneg (R : Relations 𝓕 N A κ) (n) : 0 ≤ κ n * exc (N n) (A n) := mul_nonneg (R.counted.unit n).le (exc_nonneg ..)

theorem eventually_mem (Z : ∀ n, (Ω n).Sub Unit) {c} (l : (clsMod 𝓕 A N).vol < c) : ∀ᶠ n in 𝓕.𝒰, exc (N n) (Z n ⊔ R.J n) / (κ n * exc (N n) (A n)) ∈ Set.Icc 0 c :=
  (R.eventuallyExcessRatioLe l).mono fun n h => ⟨div_nonneg (exc_nonneg ..) (R.unit_nonneg n), (div_le_div_of_nonneg_right (excess_mono₃ le_rfl le_sup_right) (R.unit_nonneg n)).trans h⟩

theorem tendsto (Z : ∀ n, (Ω n).Sub Unit) : Tendsto (fun n => exc (N n) (Z n ⊔ R.J n) / (κ n * exc (N n) (A n))) 𝓕.𝒰 (𝓝 (R.co Z)) :=
  𝓕.tendsto_lim (R.eventually_mem Z (lt_add_one _))

theorem co_nonneg (Z) : 0 ≤ R.co Z := (𝓕.lim_mem (R.eventually_mem Z (lt_add_one _))).1

theorem co_le (Z) : R.co Z ≤ (clsMod 𝓕 A N).vol := le_of_forall_gt_imp_ge_of_dense fun _ l => (𝓕.lim_mem (R.eventually_mem Z l)).2

theorem co_le_co (l : ∀ᶠ n in 𝓕.𝒰, X n ≤ Y n) : R.co Y ≤ R.co X := le_of_tendsto_of_tendsto (R.tendsto Y) (R.tendsto X) <| l.mono fun n l =>
  div_le_div_of_nonneg_right (excess_mono₃ le_rfl (sup_le_sup_right l _)) (R.unit_nonneg n)

theorem co_anti : Antitone R.co := fun _ _ l => R.co_le_co (.of_forall l)

theorem co_modular (x : Within 𝓕 N X) (y : Within 𝓕 N Y) : R.co (X ⊔ Y) + R.co (X ⊓ (Y ⊔ R.J)) = R.co X + R.co Y := by
  refine tendsto_nhds_unique_of_eventuallyEq ((R.tendsto _).add (R.tendsto _)) ((R.tendsto _).add (R.tendsto _)) ?_
  filter_upwards [x.sup R.null.within, y.sup R.null.within] with n ⟨_, x⟩ ⟨_, y⟩
  simp only [Pi.sup_apply, Pi.inf_apply] at x y ⊢
  rw [← add_div, ← add_div, sup_sup_distrib_right, sup_comm (X n ⊓ _), ← sup_inf_assoc_of_le _ le_sup_right, sup_comm (R.J n), excess_of_ge₂ x, excess_of_ge₂ y,
    excess_of_ge₂ (sup_le x y), excess_of_ge₂ (inf_le_left.trans x)]
  congr 1
  linarith [rk_sup_add_inf (X n ⊔ R.J n) (Y n ⊔ R.J n)]

theorem vol_le (c : CountedIn 𝓕 N A C κ) (z : 𝓕.IsSubsystem N A (C ⊓ (Z ⊔ R.J)) σ) :
    (clsMod 𝓕 A C).vol + R.co C ≤ σ * 𝓕.hull (fun n => sys ((C ⊓ (Z ⊔ R.J)) n) (A n)) (clsMod 𝓕 A C).vol + R.co (C ⊓ (Z ⊔ R.J)) := by
  rw [← le_sub_iff_add_le, add_sub_assoc, ← sub_le_iff_le_add']
  have t := ((R.tendsto (C ⊓ (Z ⊔ R.J))).sub (R.tendsto C)).div c.ideal.share one_ne_zero
  have o := Eventually.mono R.counted.rational.over fun _ o => (Sys.over_sys.1 o).2.2
  refine le_of_forall_gt_imp_ge_of_dense fun γ l => sub_le_iff_le_add'.2 (c.retains ?_ (div_one σ ▸ (z.share.div c.ideal.share one_ne_zero).congr' ?_))
  swap
  · filter_upwards [o] with n o using by simpa using div_div_div_cancel_right₀ o.ne' ..
  filter_upwards [t.eventually_le_const (u := γ) (by simpa using l), z.const, c.ideal.le, R.null.le, o, c.rational.over] with n t k l j o p
  refine ⟨Sys.isSub_sys k inf_le_left _, ?_⟩
  replace p := (Sys.over_sys.1 p).2.2
  simp only [Pi.div_apply, Pi.inf_apply, Pi.sup_apply, Sys.size_sys, Sys.rank_sys] at t ⊢
  rw [← sub_div, ← div_div, div_div_div_cancel_right₀ o.ne', div_div, div_le_iff₀ (mul_pos (c.unit n) p), excess_of_ge₂ (sup_le l j),
    excess_of_ge₂ (sup_le (inf_le_left.trans l) j)] at t
  have := rk_sup_add_inf (C n ⊓ (Z n ⊔ R.J n)) (R.J n)
  rw [inf_assoc, inf_of_le_right (le_sup_right (a := Z n))] at this
  linarith [rk_sup_add_inf (C n) (R.J n)]

theorem le_co (c : CountedIn 𝓕 N A C κ) (z : Within 𝓕 N Z) (l : ∀ᶠ n in 𝓕.𝒰, C n ≤ Z n) (h : clsMod 𝓕 A Z ≤ clsMod 𝓕 A C) : (clsMod 𝓕 A N).vol - (clsMod 𝓕 A C).vol ≤ R.co Z := by
  have r := R.counted.rational
  have w := z.sup R.null.within
  have l' : ∀ᶠ n in 𝓕.𝒰, C n ≤ (Z ⊔ R.J) n := l.mono fun _ => le_sup_of_le_left
  have i := w.ideal c.ideal l'
  have x := i.rational r one_pos
  have e : ∀ᶠ n in 𝓕.𝒰, (N ⊓ (Z ⊔ R.J)) n = (Z ⊔ R.J) n := Eventually.mono w fun _ w => inf_of_le_right w.2
  have lo := R.vol_le (Z := Z) ⟨R.counted, r.over.isSubsystem⟩ (i.mono (Eventually.mono (r.over.isSubsystem.within.inf w) fun _ h => h.1)
    (e.mono fun _ e => e.ge) (.of_forall fun _ => inf_le_left))
  rw [show R.co (N ⊓ _) = R.co Z from 𝓕.lim_congr (e.mono fun n e => by rw [e]; simp), 
    show 𝓕.hull (fun n => sys ((N ⊓ (Z ⊔ R.J)) n) (A n)) _ = 𝓕.hull (fun n => sys ((Z ⊔ R.J) n) (A n)) (clsMod 𝓕 A N).vol from
      iInf_congr fun _ => 𝓕.lim_congr (e.mono fun n e => by simp only [e])] at lo
  have eq := (clsMod_mono r c.ideal w l').antisymm' ((clsMod_sup_null r (z.ideal c.ideal l) R.null).trans h)
  linarith [R.co_nonneg N, congrArg NS.vol eq, (c.of_covers x.over ((incl_of_ideals r c.ideal w l').covers c.rational.over x.over) eq).hull_le R.counted.pos.le]

theorem co_eq (c : CountedIn 𝓕 N A C κ) : R.co C = (clsMod 𝓕 A N).vol - (clsMod 𝓕 A C).vol := by
  refine (R.le_co c c.ideal.within (by simp) le_rfl).antisymm' ?_
  obtain ⟨σ, s⟩ := (c.ideal.within.inf (.sup .bot R.null.within)).exists_share A
  obtain rfl := s.nonneg.antisymm (s.share_le R.null (by simp))
  linarith [R.vol_le c s, R.co_le (C ⊓ (⊥ ⊔ R.J))]

theorem full (c : CountedIn 𝓕 N A C κ) (z : Within 𝓕 N Z) (h : R.co Z ≤ R.co (C ⊔ Z)) :
    𝓕.IsSubsystem N A (C ⊓ (Z ⊔ R.J)) 1 ∧ clsMod 𝓕 A (C ⊓ (Z ⊔ R.J)) = clsMod 𝓕 A C := by
  obtain ⟨σ, s⟩ := (c.ideal.within.inf (z.sup R.null.within)).exists_share A
  have le : (clsMod 𝓕 A C).vol ≤ σ * 𝓕.hull (fun n => sys ((C ⊓ (Z ⊔ R.J)) n) (A n)) (clsMod 𝓕 A C).vol := by
    linarith [R.vol_le c s, R.co_modular c.ideal.within z]
  have p : 0 < (clsMod 𝓕 A C).vol := c.pos
  have r := s.rational R.counted.rational (s.nonneg.lt_of_ne (by rintro rfl; linarith))
  obtain rfl : σ = 1 := s.le_one.antisymm (by nlinarith [price_hull_le_parameter₂ r.over p.le, s.nonneg])
  refine ⟨s, NS.eq_of_le_of_vol (NS.nef_cls _) (NS.nef_cls _) p (clsMod_mono R.counted.rational s c.ideal.within (by simp)) ?_⟩
  have := (pow_le_pow_left₀ p.le (le.trans_eq (one_mul _)) _).trans (hull_pow_le r p.le)
  rw [← mul_pow_sub_one Fintype.card_ne_zero, volume_eq_vol (.cls _), ← NS.vol_mk] at this
  exact le_of_mul_le_mul_right this (by positivity)

theorem le_co_inf (c : CountedIn 𝓕 N A C κ) (x : Within 𝓕 N X) (y : Within 𝓕 N Y) (cx : ∀ᶠ n in 𝓕.𝒰, C n ≤ X n) (cy : ∀ᶠ n in 𝓕.𝒰, C n ≤ Y n)
    (h : clsMod 𝓕 A X + clsMod 𝓕 A Y ≤ clsMod 𝓕 A (X ⊔ Y) + clsMod 𝓕 A C) : (clsMod 𝓕 A N).vol - (clsMod 𝓕 A C).vol ≤ R.co (X ⊓ (Y ⊔ R.J)) := by
  have r := R.counted.rational
  have w := y.sup R.null.within
  have l : ∀ᶠ n in 𝓕.𝒰, C n ≤ (X ⊓ (Y ⊔ R.J)) n := (cx.and cy).mono fun _ h => le_inf h.1 (le_sup_of_le_left h.2)
  refine R.le_co c (x.inf w) l ?_
  class_combination h + clsMod_sup_null r (y.ideal c.ideal cy) R.null + clsMod_submodular r ((x.inf w).ideal c.ideal l) x w (by simp) (by simp) +
    clsMod_mono r ((x.ideal c.ideal cx).sup (y.ideal c.ideal cy)) (x.sup w) (.of_forall fun _ => sup_le_sup_left le_sup_left _)

theorem nagata (g : CountedIn 𝓕 N A G κ) (k : CountedIn 𝓕 N A K κ) (y : CountedIn 𝓕 N A Y κ) (c : CountedIn 𝓕 N A C κ) (cy : ∀ᶠ n in 𝓕.𝒰, C n ≤ Y n)
    (kc : clsMod 𝓕 A (K ⊔ C) ≤ clsMod 𝓕 A K) (gy : clsMod 𝓕 A (G ⊔ Y) ≤ clsMod 𝓕 A G)
    (coprime : clsMod 𝓕 A Y + clsMod 𝓕 A K ≤ clsMod 𝓕 A (Y ⊔ K) + clsMod 𝓕 A C)
    (mass : (clsMod 𝓕 A N).vol + (clsMod 𝓕 A C).vol ≤ (clsMod 𝓕 A K).vol + (clsMod 𝓕 A Y).vol) :
    𝓕.IsSubsystem N A (G ⊓ (K ⊔ R.J)) 1 ∧ clsMod 𝓕 A G + clsMod 𝓕 A C ≤ clsMod 𝓕 A (G ⊓ (K ⊔ R.J)) + clsMod 𝓕 A Y := by
  have r := R.counted.rational
  have wg := g.ideal.within; have wk := k.ideal.within; have wy := y.ideal.within; have wc := c.ideal.within; have wj := R.null.within
  have wz := wg.inf (wk.sup wj)
  have e := clsMod_mono r (y.ideal.sup k.ideal) (wy.sup (wk.sup wc)) (.of_forall fun _ => sup_le_sup_left le_sup_left _)
  have h₁ := R.le_co k (wk.sup wc) (by simp) kc
  have h₂ := R.le_co g (wg.sup wy) (by simp) gy
  have h₃ := R.le_co_inf c wy (wk.sup wc) cy (by simp) (by class_combination coprime + kc + e)
  have h₄ := R.co_modular wy (wk.sup wc)
  have h₅ := R.co_modular wg wk
  have := R.co_eq g; have := R.co_eq k; have := R.co_eq y; have := R.co_nonneg (G ⊔ K)
  have := R.co_anti (le_sup_left : K ≤ K ⊔ C)
  have zg : G ⊓ (K ⊔ R.J) ≤ G := inf_le_left
  have zk : G ⊓ (K ⊔ R.J) ≤ K ⊔ C ⊔ R.J := inf_le_right.trans (sup_le_sup_right le_sup_left _)
  generalize G ⊓ (K ⊔ R.J) = Z at *
  obtain ⟨i, low⟩ := R.full c wz (by
    linarith [R.co_modular (wg.sup wy) (wk.sup wc), R.co_anti (le_sup_left : G ≤ G ⊔ Y), R.co_anti (show Y ⊔ (K ⊔ C) ≤ G ⊔ Y ⊔ (K ⊔ C) by order),
      R.co_le_co (X := C ⊔ Z) (Y := C ⊓ Y ⊔ Z) (cy.mono fun _ l => by simp [l]), R.co_anti (show C ⊓ Y ⊔ Z ≤ (G ⊔ Y) ⊓ (K ⊔ C ⊔ R.J) by order)])
  obtain ⟨i', high⟩ := R.full g (wy.sup wz) (by
    linarith [R.co_modular wy wz, R.co_anti (show G ⊔ (Y ⊔ Z) ≤ G ⊔ Y by order), R.co_anti (show Y ⊓ (Z ⊔ R.J) ≤ Y ⊓ (K ⊔ C ⊔ R.J) by order)])
  obtain ⟨σ, s⟩ := wz.exists_share A
  obtain rfl : σ = 1 := s.le_one.antisymm <| le_of_tendsto_of_tendsto' i.share (add_zero σ ▸ s.share.add R.null.share) fun n => by
    rw [← add_div]; exact div_le_div_of_nonneg_right ((excess_mono₃ inf_le_right le_rfl).trans (excess_sup_le₂ ..)) (exc_nonneg ..)
  refine ⟨s, ?_⟩
  class_combination clsMod_sup_null r s R.null + low.ge + high.ge + clsMod_submodular r i wy (wz.sup wj) (cy.mono fun _ => inf_le_left.trans) (by simp) +
    clsMod_mono r i' (wy.sup (wz.sup wj)) (by simp [sup_assoc])

end Relations
end RankTwoForms.Hybrid

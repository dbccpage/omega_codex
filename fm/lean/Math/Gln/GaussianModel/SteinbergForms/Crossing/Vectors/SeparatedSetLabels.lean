import Gln.GaussianModel.SteinbergForms.Crossing.Vectors.IdealGenerator
import Gln.GaussianModel.SteinbergForms.Crossing.Diagonal.Defs
import Gln.GaussianModel.SteinbergForms.Canonical.CoveringMap.AlgebraicReading
import Gln.GaussianModel.SteinbergForms.Canonical.GaussPointTypes.ApproximateSolutions

noncomputable section
namespace SteinbergForms.Crossing.Diagonal
open GaussianFoundations Maass RankTwoForms ValuedField Filling Topology Lin.Sub
open Filter (Tendsto atTop)
open Canonical.Labels (exprs)
open Filling.Divisor (std volume)
open SteinbergRankThree (Bop)

variable {K : Lin} [Tensor K] [ValuedField K] {ε δ θ : ℝ}
set_option linter.unusedSectionVars false

abbrev lack (θ : ℝ) (X : K.Mod Unit) : ℝ := len (ball 0) (X ⊔ ball θ)

theorem lack_eq (p : 0 ≤ θ) (X : K.Mod Unit) : lack θ X = θ - len (X ⊓ ball 0) (ball θ) := by
  have := len_eq_of_le_right (ball 0) (le_sup_right : ball θ ≤ X ⊔ ball θ)
  rw [len_ball_ball p, inf_comm, sup_comm, sup_inf_assoc_of_le _ (ball_le_ball p), len_sup', sup_comm] at this
  simp at this; linarith

@[fun_prop] theorem bdd_lack {Q : Type} (X : Q → K.Mod Unit) : Bdd fun y => lack θ (X y) :=
  ⟨len (ball 0) (ball θ : K.Mod Unit), fun _ => (abs_of_nonneg (len_nonneg ..)).trans_le (len_mono_right _ le_sup_right)⟩

section
variable {Q : Type} {w : Weight Q} [w.IsMean] {X Z : Q → K.Mod Unit}

theorem Soft.of_lack (p : 0 < ε) (l : ε ≤ θ) (h : w (lack θ <| X ·) ≤ ε * ε) : Soft ε w (fun _ => ball 0) X :=
  ⟨fun y => ε⁻¹ * lack θ (X y), by fun_prop, by rwa [w.const_mul, inv_mul_le_iff₀ p], fun y => .of_out .rfl p l (by simp [out, p.ne'])⟩

theorem Near.len_inside {X Z : K.Mod Unit} {d} (h : Near (ε, d) X Z) (p : 0 ≤ θ) : len (X ⊓ ball 0) (ball θ) ≤ len (Z ⊓ ball 0) (ball θ) + (ε + θ * d) := by
  have a := (h.inf (ball 0)).out_le p
  have b := len_le_mul_card (Y := ball 0 ⊓ X) h.pos.1 le_rfl
  have w (X : K.Mod Unit) (t) : ball 0 ⊓ X ≲ ball t := inf_le_left.trans_within (by within)
  have c := len_mono_right (ball 0 ⊓ X) (sup_le_sup_left (show twist θ (ball 0 ⊓ X) ≤ ball θ by grw [inf_le_left]; simp) (ball 0 ⊓ Z)) ⟨θ, le_sup_right⟩
  have e := len_sup_eq (ball 0 ⊓ X) (ball 0 ⊓ Z) (ball θ) ((w ..).sup (w ..))
  have f := len_mono_left (le_sup_left : _ ≤ ball 0 ⊓ X ⊔ ball 0 ⊓ Z) (ball θ) ((w ..).sup (w ..))
  rw [inf_comm X, inf_comm Z]; simp only [out, sup_comm (ball θ), Nat.card_unique, Nat.cast_one] at a b e; linarith

theorem Near.lack_le {X Z : K.Mod Unit} {d} (h : Near (ε, d) X Z) (p : 0 ≤ θ) : lack θ Z ≤ lack θ X + (ε + θ * d) := by
  rw [lack_eq p, lack_eq p]; linarith [h.len_inside p]
end

theorem near_pair (p q : SideOperator K) (R : K.Sub (Unit ⊕ Unit)) (X : K.Mod Unit) : letI d := relationFunctionDefect R + 2 * dist (p.pair q).range R
    1 - rk p.range ≤ d ∧ Near (0, d) (q.act X) ((sub R).relImage (p.act X)) ∧ Near (0, d) ((sub R).relImage (p.act X)) (q.act X) := by
  have rel (x z) : (sub (p.pair q).range).Rel x z ↔ ∃ u, sub.onMap p u = x ∧ sub.onMap q u = z := by simp [Lin.Sub.Rel, Sum.elim_eq_iff]
  have a := excess_le_dist₂ (p.pair q).range R; have b := (excess_le_dist₂ R (p.pair q).range).trans_eq (dist_comm ..)
  have c := abs_le.1 ((abs_rk_sub_le ..).trans (dist_map_le .fst (p.pair q).range R))
  have d := abs_le.1 ((abs_rk_sub_le ..).trans (dist_comap_le .inr (p.pair q).range R))
  rw [show (p.pair q).range.map .fst = p.range by ext; simp] at c
  have := relationFunctionDefect_eq R; have := rk_le_one (R.map .fst); have := rk_nonneg (R.comap .inr); simp only [Fintype.card_unique, Nat.cast_one] at *
  refine ⟨by linarith, ((near_rel (p.pair q).range R _).left fun _ m => ?_).weaken,
    ((near_rel R (p.pair q).range _).trans ((near_sub (E := (p.pair q).range.comap .inr) le_rfl).left fun z m => ?_)).weaken⟩
  · obtain ⟨u, k, rfl⟩ := Lin.Map.mem_image.1 m
    exact mem_relImage.2 ⟨_, Lin.Map.mem_image.2 ⟨u, k, rfl⟩, (rel ..).2 ⟨u, rfl, rfl⟩⟩
  obtain ⟨_, k, r⟩ := mem_relImage.1 m
  obtain ⟨u, x, rfl⟩ := Lin.Map.mem_image.1 k
  exact mem_sup.2 ⟨_, Lin.Map.mem_image.2 ⟨u, x, rfl⟩, z - sub.onMap q u, by
    rw [Hom.map_comap, ← relImage_bot]; exact mem_relImage.2 ⟨0, zero_mem _, by simpa only [sub_self] using r.sub ((rel ..).2 ⟨u, rfl, rfl⟩)⟩, by simp⟩

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {Y : Fibre n K} {P : Type} {G : DimGroup} [MulAction G P] {V : Variety K G P} {pt : Y.Pt → P} {a : Y.Pt → Bop K} {w : Fin 2 → ℝ}

theorem height_zero (w) : Y.gauss.height (std n w) = 0 := by
  have (k : Fin 2) : Finsupp.single (Wall.coord k (0 : Fin n)) (w k) = w k • .single (.coord k 0) 1 := by simp
  simp only [std, LinearMap.sum_apply, LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.proj_apply, this, map_sum, map_smul, Y.gauss_height]; simp

theorem exists_wider (D : Filling.Divisor n) {r} (h : 1 < r) : ∃ w, (std n w).Ample ∧ volume (D + std n w) / volume (std n w) ≤ r :=
  let ⟨t, p, l⟩ := ((Filter.eventually_gt_atTop 0).and ((Divisor.Ample.tendsto_volume (E := std n 1) (by simp [Divisor.Ample]) D).eventually_le_const h)).exists
  ⟨t • 1, by simp [Divisor.Ample, p], by rwa [map_smul]⟩

theorem mean_lack (p : 0 ≤ θ) (a : Y.Pt → Bop K) : Y.gauss.mean (lack θ <| a · |>.lattice) = θ - Y.gauss.length 0 θ a := by
  simp only [lack_eq p]; exact (Y.gauss.mean.map_sub (f := fun _ => θ) (g := (lenIn 0 θ <| a ·))).trans (by simp; rfl)

theorem exists_denominator {D} (m : a ∈ Y.forms D) (pos : 0 ≤ D) (p : 0 < ε) (l : 1 - ε ≤ Y.gauss.rank a) :
    ∃ w, ∃ c ∈ Y.forms (std n w - D), Y.gauss.Integral (std n w) (a * c) ∧ 1 - 3 * ε ≤ Y.gauss.length 0 1 (a * c) := by
  obtain ⟨w, ample, ratio⟩ := exists_wider D (lt_add_of_pos_right 1 p)
  obtain ⟨c, k, int, big⟩ := Fibre.exists_saturated (E := std n (Divisor.deg D + w) - D) m (by simpa [Divisor.Ample] using ample) p
  refine ⟨_, c, k, by simpa only [add_sub_cancel] using int, ?_⟩
  specialize big 1 zero_le_one
  rw [Frames.List.depth, show volume (D + _) = volume (D + std n w) by simp [volume], show volume (_ - D) = volume (std n w) by simp [volume], add_sub_cancel, height_zero,
    neg_zero, sub_zero] at big
  have lo := Y.gauss.mean.nonneg (f := (lenIn 0 1 <| (a * c) ·)) fun _ => len_nonneg ..
  have hi := (Y.gauss.mean.nonneg fun _ => len_nonneg ..).trans_eq (mean_lack zero_le_one (a * c))
  change 0 ≤ Y.gauss.length 0 1 (a * c) at lo
  grw [(div_le_iff₀' ample.volume_pos).1 ratio, one_mul, mul_assoc] at big
  nlinarith [le_of_mul_le_mul_left big ample.volume_pos]

theorem exists_clearing (m : a ∈ Y.forms (std n w)) (p : 0 < ε) (h : Soft ε Y.gauss.mean (a · |>.lattice) fun _ => ball 0) :
    ∃ v b, Y.gauss.Integral (std n v) b ∧ Y.gauss.Integral (std n (w + v)) (a * b) ∧ Y.gauss.mean (lack 1 <| b · |>.lattice) ≤ 3 * ε := by
  obtain ⟨T, one, int⟩ := ((Filter.eventually_ge_atTop 1).and (Y.gauss.eventually_integral m)).exists
  have pos : 0 < T := by positivity
  obtain ⟨v, ample, ratio⟩ := exists_wider (std n w) (lt_add_of_pos_right 1 (div_pos p pos))
  obtain ⟨b, i, -, kills, big⟩ := Y.gauss.exists_kernel_mod Set.countable_empty int (fun _ => by rw [Set.compl_empty]; exact on_univ _) ample pos.le
  refine ⟨v, b, i, Y.gauss.integral_iff.2 (.vanishes_of_power_mul (s := T) (by simpa [mul_assoc] using kills) (by simpa using Y.mul_mem m i.mem)), ?_⟩
  obtain ⟨d, _, small, h⟩ := h
  have le := Y.gauss.mean.mono_ae (f := fun y => lack 1 (b y).lattice + lenIn 0 T ((pw T * a : Y.Pt → Bop K) y)) (g := fun y => lack T (b y).lattice + (ε + d y)) (by
    filter_upwards [kills.ae, (Y.gauss.integral_iff.1 int).ae, (Y.gauss.integral_iff.1 i).ae] with y kills int i
    simp only [← map_add, height_zero, sub_zero] at kills int i
    set f := (pw T * a : Y.Pt → Bop K) y
    have near : Near (ε, d y) (ball 0) ((Bop.val f).submodulePreimage (ball T)) := (((h y).twist T).approxInclusion_preact (Bop.val f)).mono
      (Lin.Map.image_le_iff.1 (show f.lattice ≤ _ by simp [f, Bop.lattice_mul, pw])) (by simp)
    have k : (b y).lattice ⊔ ball T ≤ (Bop.val f).submodulePreimage (ball T) := sup_le (Lin.Map.image_le_iff.1 ((Bop.lattice_mul ..).ge.trans kills))
      (Lin.Map.image_le_iff.1 (by simpa [Bop.lattice, ← act_twist] using! (twist T).mono int))
    have e : lenIn 0 T f = len (ball 0) ((Bop.val f).submodulePreimage (ball T)) := by
      rw [lenIn, inf_of_le_left int, Canonical.Types.len_preact _ ⟨T, by simpa using le_sup_right.trans k⟩]; rfl
    generalize (Bop.val f).submodulePreimage (ball T) = N at near k e
    have x := near.lack_le zero_le_one
    have z := len_modular_right (sup_le i (ball_le_ball zero_le_one)) N ⟨T, by simpa using ⟨le_sup_of_le_right (ball_le_ball one), le_sup_right.trans k⟩⟩
    have s := len_mono_right (ball 0) (le_inf (sup_le_sup_left (ball_le_ball one) _) k)
    rw [sup_right_comm, sup_eq_right.2 (le_sup_left.trans k)] at z
    simp only [lack, show len (ball 0 : K.Mod Unit) (ball 0 ⊔ ball 1) = 0 from len_of_le le_sup_left] at x ⊢; linarith)
  rw [Weight.map_add, Weight.map_add, Weight.map_add, mean_lack pos.le, Weight.const, show Y.gauss.mean.mass = 1 by simp, one_mul] at le
  simp only [Frames.List.depth, height_zero, neg_zero, sub_zero] at big
  have lo : 0 ≤ Y.gauss.length 0 T (pw T * a) := Y.gauss.mean.nonneg fun _ => len_nonneg ..
  have hi := (Y.gauss.mean.nonneg fun _ => len_nonneg ..).trans_eq (mean_lack pos.le (pw T * a))
  change _ + Y.gauss.length 0 T (pw T * a) ≤ _ at le
  grw [ratio] at big
  nlinarith [div_mul_cancel₀ ε pos.ne', div_pos p pos]

variable (F : Cover.Framed Y V pt)
include F

theorem exists_ratio {I : Y.Pt → K.Mod Unit} (h : (exprs V pt).Lat I) (int : ∀ y, I y ≤ ball 0) (pos : 0 < ε) (one : ε ≤ 1) :
    ∃ w p q, Y.Integral (std n w) p ∧ Y.Integral (std n w) q ∧ IsRatio Y V pt ε p q ∧ Soft (2 * ε) Y.gauss.mean (fun _ => ball 0) (p · |>.lattice) ∧
      Soft ε Y.gauss.mean (q · |>.lattice) I ∧ Soft (4 * ε) Y.gauss.mean I (q · |>.lattice) := by
  obtain ⟨δ, z, small⟩ := exists_pos_mul_lt (mul_pos pos pos) 40
  have := mul_le_of_le_one_left pos.le one
  obtain ⟨R, mem, fn, up, down⟩ := exists_generator F h int z
  obtain ⟨approx, -, k, T, ψ, C, fits, eq⟩ := exprs_spec F mem
  obtain ⟨D, nn, p, q, mp, mq, close⟩ : ∃ D ≥ 0, ∃ p q, p ∈ Y.forms D ∧ q ∈ Y.forms D ∧ (Y.gauss.mean fun y => dist ((Bop.val (p y)).pair (Bop.val (q y))).range (R y)) ≤ 4 * δ := by
    obtain ⟨x, l⟩ := approx.exists_col z
    obtain ⟨D, nn, m⟩ := Y.exists_divisor (x · |>.2)
    refine ⟨D, nn, _, _, m (.inl ()), m (.inr ()), le_of_eq_of_le (Y.gauss.mean.congr fun y => ?_) (l.trans ?_)⟩
    · congr 2; ext _ (_ | _) <;> simp [HodgeMetricFramesVote.ev, Bop.toMap_apply]
    linarith [Y.gauss.mean.mono (f := fun y => |rk (R y) - 1|) (g := (relationFunctionDefect <| R ·)) fun y => by simpa using abs_rk_sub_card_le_relationDefect (R y)]
  have err : (Y.gauss.mean fun y => relationFunctionDefect (R y) + 2 * dist ((Bop.val (p y)).pair (Bop.val (q y))).range (R y)) ≤ 9 * δ := by rw [Weight.map_add, Weight.const_mul]; linarith
  have near (c : Y.Pt → Bop K) (y) := near_pair (Bop.val (p y)) (Bop.val (q y)) (R y) (c y).lattice
  simp only [← Bop.lattice_mul] at near
  have below {w c} (i : Y.gauss.Integral (std n w) (p * c)) : Soft (9 * δ + (0 + δ)) Y.gauss.mean ((q * c) · |>.lattice) I :=
    (Soft.of (near c · |>.2.1) err).trans (((Soft.of_ae (by simpa [height_zero] using (Y.gauss.integral_iff.1 i).ae)).imp fun y _ h => h.relImage (sub (R y))).trans up)
  obtain ⟨w, c, m, i, unit⟩ := exists_denominator mp nn (by positivity : 0 < 9 * δ) (by
    have := (Y.gauss.mean.mono (near 1 · |>.1)).trans err
    rw [Weight.map_sub, Weight.const, show Y.gauss.mean.mass = 1 by simp, one_mul] at this; exact sub_le_comm.1 this)
  obtain ⟨v, b, j, clear, few⟩ := exists_clearing (by simpa using Y.mul_mem mq m) (by positivity : 0 < 9 * δ + (0 + δ)) ((below i).imp fun y _ h => h.right (int y))
  have a := Soft.of_lack pos one ((mean_lack zero_le_one (p * c)).trans_le (by linarith))
  have full : Soft (ε + ε) Y.gauss.mean (fun _ => ball 0) ((p * (c * b)) · |>.lattice) := a.trans ((Soft.of_lack pos one (few.trans (by linarith))).imp fun y _ h => by
    rw [← mul_assoc]; exact (h.act (Bop.val ((p * c) y))).right (Bop.lattice_mul ..).ge)
  replace i : Y.gauss.Integral (std n (w + v)) (p * (c * b)) := by simpa [mul_assoc] using i.mul j
  refine ⟨_, _, q * (c * b), Fibre.integral_iff.1 i, Fibre.integral_iff.1 (mul_assoc q c b ▸ clear), ⟨k, T, ψ, C, fits, ((Y.gauss.mean.mono fun y => ?_).trans err).trans (by linarith)⟩,
    two_mul ε ▸ full, (below i).weaken (by linarith),
    ((down.trans (full.imp fun y _ h => h.relImage (sub (R y)))).trans (Soft.of (near (c * b) · |>.2.2) err)).weaken (by linarith)⟩
  rw [← congrFun eq y, relImage_bot, relationFunctionDefect]
  have l : ((Bop.val ((p * (c * b)) y)).pair (Bop.val ((q * (c * b)) y))).range ≤ ((Bop.val (p y)).pair (Bop.val (q y))).range := fun _ m => by
    obtain ⟨x, -, rfl⟩ := Lin.Map.mem_image.1 m; exact Lin.Map.mem_image.2 ⟨Bop.val ((c * b) y) x, trivial, by simp⟩
  linarith [(excess_mono₃ l le_rfl).trans (excess_le_dist₂ _ (R y)), exc_nonneg ⊤ ((R y).map .fst), dist_nonneg (x := ((Bop.val (p y)).pair (Bop.val (q y))).range) (y := R y)]

theorem hasLabel {S : Set Y.Pt} (h : (exprs V pt).Separates Y.gauss.mean S) (pos : 0 < θ) : HasLabel Y V pt S θ := fun ε z => by
  classical
  obtain ⟨δ, z, one, small⟩ := ((eventually_le_nhds one_pos).and ((Continuous.tendsto' (f := fun δ : ℝ => 8 * δ + 7 * (θ * δ)) (by fun_prop) 0 _ (by simp)).eventually_le_const z)).exists_gt
  obtain ⟨I, lat, int, sep⟩ := h θ pos δ z
  obtain ⟨w, p, q, i, j, ⟨k, T, ψ, R, f, l⟩, ⟨a, _, a', x⟩, ⟨b, _, b', y⟩, c, _, c', u⟩ := exists_ratio F lat int z one
  refine ⟨w, p, q, i, j, ⟨k, T, ψ, R, f, l.trans (by nlinarith)⟩, (Y.gauss.mean.mono (g := fun y => (if y ∈ S then Canonical.PairedFactors.dep θ (ball 0) (I y) else
    Canonical.PairedFactors.dep θ (I y) ⊥) + (7 * δ + θ * (a y + b y + c y))) fun t => ?_).trans ?_⟩
  · have A := (x t).lack_le pos.le; have B := (y t).len_inside pos.le; have C := (u t).lack_le pos.le
    have := mul_nonneg pos.le (y t).pos.2; have := mul_nonneg pos.le (u t).pos.2
    simp only [lack, show len (ball 0 : K.Mod Unit) (ball 0 ⊔ ball θ) = 0 from len_of_le le_sup_left, Canonical.PairedFactors.dep, lenIn, inf_idem, sup_comm (ball θ), bot_sup_eq] at *
    split_ifs <;> linarith
  rw [Weight.map_add, Weight.map_add, Weight.const_mul (c := θ), Weight.map_add, Weight.map_add, Weight.const, show Y.gauss.mean.mass = 1 by simp, one_mul]
  grw [a', b', c', sep]; linarith

end SteinbergForms.Crossing.Diagonal

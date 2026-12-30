import Gln.GaussianModel.Foundations.CodesAndCurves.Rigidity.AnyConstant
import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.Statement

namespace LanglandsGroupTheory.Steps
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Rigid Lin.Sub Filter Topology
open SteinbergRankThree.Constants (KeepsHeights)

variable {L L' : Lin} [World L] [World L'] {F : SubField L} {j : PartialFieldEmb F L'} {ι : Type} [Finite ι] {Y' Y : L.Sub Unit} {a v : ℝ}

structure KeepsBounds (j : PartialFieldEmb F L') : Prop where
  steps : F.toClass.HasSteps
  least {s b : ℝ} : 0 < s → s < b → ∃ I : L.Sub Unit, F I ∧ High ⊥ I (-b) ∧ s * rk I < ht I
  heights : KeepsHeights j
  bound {B : L.Sub Unit} {w : ℝ} : F B → 0 ≤ w → High ⊥ B (-w) → High ⊥ (j B) (-w)

namespace KeepsBounds
variable (K : KeepsBounds j)
include K

theorem isBundle_map₂ {Y : L.Sub ι} (y : F Y) (b : Bdl Y) : Bdl (j Y) := (K.heights y b).1
theorem ht_eq {Y : L.Sub ι} (y : F Y) (b : Bdl Y) : ht (j Y) = ht Y := (K.heights y b).2
theorem isSubquotient_map {Y' Y : L.Sub ι} (y' : F Y') (y : F Y) (h : IsSubbundlePair Y' Y) : IsSubbundlePair (j Y') (j Y) := ⟨K.isBundle_map₂ y' h.1, K.isBundle_map₂ y h.2, j.mono y' y h.3⟩

theorem high_of_high (y' : F Y') (y : F Y) (u' : High ⊥ Y' v) (u : High Y' Y a) : High (j Y') (j Y) a := by
  have q := K.isSubquotient_map y' y u.1
  refine .of_lt fun t l => ⟨q, ?_⟩
  obtain ⟨s, p, c, d⟩ := ((eventually_gt_atTop 0).and ((eventually_ge_atTop t).and (eventually_ge_atTop (t - v)))).exists
  obtain ⟨B, m, high, low⟩ := K.least p (show s < s + (a - t) by linarith)
  obtain ⟨g, i⟩ := exists_indep (Y'.prod Y) B
  obtain ⟨i', i⟩ := i.of_prod
  replace low : s * rk (perm g B) < ht (perm g B) := by rwa [Emb.rk_eq, ht_perm g high.bundle_of_high]
  replace high : High ⊥ (perm g B) (-(s + (a - t))) := by simpa using high.perm g
  replace m := F.perm_mem g m
  generalize perm g B = I at *
  have indep {Y : L.Sub Unit} (y : F Y) : Indep Y I → Indep (j Y) (j I) := fun ⟨S, o, o'⟩ => ⟨S, j.on y o, j.on m o'⟩
  have P := adds_twist u.1 high.bundle_of_high i' i
  have Q := adds_twist q (K.isBundle_map₂ m high.bundle_of_high) (indep y' i') (indep y i)
  have R := K.bound (w := s - t) (F.toClass.sup y' (F.inf y m)) (sub_nonneg.2 c)
    ((u'.mono (by linarith)).trans ⟨P.isSubbundlePair_tensor, (P.ge u.2 high.2).mono (by linarith)⟩)
  rw [j.map_sup y' (F.inf y m), j.map_inf y m] at R
  refine (Q.cancel (b := -s) q (isSubbundlePair_bot (K.isBundle_map₂ m high.bundle_of_high)) ((R.2.quot bot_le).mono (by linarith))).resolve_right fun h => low.not_ge ?_
  simpa [K.ht_eq m high.bundle_of_high, j.rk_eq m, rk_bot] using High.ht_le ⟨isSubbundlePair_bot (K.isBundle_map₂ m high.bundle_of_high), h⟩

theorem high (y' : F Y') (y : F Y) (u : High Y' Y a) : High (j Y') (j Y) a := by
  refine .of_lt fun b l => ?_
  have o := isSubbundlePair_bot u.1.1
  have q m : IsSubbundlePair (step ⊥ Y' m) Y := ⟨bundle_step o m, u.bundle_of_high, (step_le o m).trans u.1.3⟩
  have x' := K.steps o F.toClass.bot y'
  have x m := K.steps (q m) (x' m) y b
  have T : Tendsto (fun v => step (step ⊥ Y' (a - 2 * v)) Y b) atTop (𝓝 Y) := by
    have T {c : ℝ} (p : 0 < c) := (tendsto_h1 o).comp (tendsto_atTop_add_const_right _ (-a) (tendsto_id.const_mul_atTop p))
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (by simp) ((eventually_ge_atTop 0).mono fun v p => ?_)
      (by simpa only [mul_zero, add_zero, zero_div] using ((T two_pos).add ((T one_pos).const_mul 2)).div_const (a - b)))
    have s := subquotient_step_right o (a - 2 * v)
    have e := h1_step o (a - 2 * v)
    rw [neg_sub, sub_eq_add_neg _ a] at e
    rw [dist_of_le (step_le (q _) b), le_div_iff₀ (sub_pos.2 l)]; dsimp only [Function.comp, id]
    linarith [mul_quot_step_le (q (a - 2 * v)) b (-a), h1_subadd s u.1 (-a), u.2.h1_eq (w := -a) u.1 (by simp), h0_sub_h1 (step ⊥ Y' (a - 2 * v)) Y' (-a),
      (slopesLe_step o _).h0_eq (w := -a) s (by linarith), mul_quot_step_le o (a - 2 * v) (1 * v + -a)]
  replace T := ((j.toPartialRankEmbedding.tendsto_iff (.of_forall fun _ => x _) y).2 T).sup_nhds (tendsto_const_nhds (x := j Y'))
  rw [sup_eq_left.2 (j.mono y' y u.1.3)] at T
  exact .of_tendsto T tendsto_const_nhds (.of_forall fun v =>
    (K.high_of_high (x' _) (x _) (.step o _) (.step (q _) b)).sup_right (K.isBundle_map₂ y' u.1.1) (j.mono (x' _) y' (step_le o _)))

theorem h0_eq (y' : F Y') (y : F Y) (h : IsSubbundlePair Y' Y) (w : ℝ) : h0 (j Y') (j Y) w = h0 Y' Y w := by
  have q := K.isSubquotient_map y' y h
  have le a : rk (step Y' Y a) ≤ rk (step (j Y') (j Y) a) := by
    have s := K.steps h y' y a
    have k := K.high y' s (.step h a)
    exact j.rk_eq s ▸ rk_mono (k.2.le_step q k.1 (le_step q a) (j.mono s y (step_le h a)))
  have int {L : Lin} [World L] {Y' Y : L.Sub Unit} (h : IsSubbundlePair Y' Y) v w : IntervalIntegrable (fun u => rk (step Y' Y (-u)) - rk Y') MeasureTheory.volume v w :=
    Monotone.intervalIntegrable fun _ _ l => sub_le_sub_right (rk_mono (step_anti h (neg_le_neg l))) _
  have mono : Monotone fun w => h0 (j Y') (j Y) w - h0 Y' Y w := fun v w l => by
    have := intervalIntegral.integral_mono l (int h v w) (int q v w) fun u => sub_le_sub (le _) (j.rk_eq y').le
    rw [← h0_sub_h0 h, ← h0_sub_h0 q] at this
    dsimp only; linarith
  have e w : h0 (j Y') (j Y) w - h0 Y' Y w = h1 (j Y') (j Y) w - h1 Y' Y w := by
    linear_combination h0_sub_h1 (j Y') (j Y) w - h0_sub_h1 Y' Y w + K.ht_eq y' h.1 - K.ht_eq y h.2 + w * (j.rk_eq y - j.rk_eq y')
  have lo := mono.le_of_tendsto ((tendsto_h0 q).sub (tendsto_h0 h)) w
  have hi := mono.ge_of_tendsto (((tendsto_h1 q).sub (tendsto_h1 h)).congr fun w => (e w).symm) w
  linarith

theorem scales (packings : (F ⊓ constants L).HasPackings) : Scales j.toPartialRankEmbedding 1 := by
  refine ⟨zero_le_one, F.copious, j.map_perm, K.isBundle_map₂, fun y b => by rw [one_mul]; exact K.ht_eq y b, fun {ι _ Y' Y} y' y h t => ?_⟩
  rw [one_mul, one_mul]
  cases isEmpty_or_nonempty ι
  · have e (Y : L.Sub ι) : Y = ⊥ := le_bot_iff.1 fun x _ => Subsingleton.elim x 0
    rw [e Y, e Y']; simp
  obtain ⟨Φ, p, ⟨a, (n : Neutral Φ)⟩, i⟩ := exists_packing (P := (F ⊓ constants L).toClass)
    ⟨SubField.copious _, fun ι _ _ => (packings ι).imp fun _ h => by tauto⟩ ι (Y'.prod Y)
  obtain ⟨i', i⟩ := i.of_prod
  have indep {Y : L.Sub ι} (y : F Y) : Indep Y Φ → Indep (j Y) (j Φ) := fun ⟨S, o, o'⟩ => ⟨S, j.on y o, j.on a o'⟩
  have k' := indep y' i'; have k := indep y i
  have e := K.h0_eq (F.toClass.pack a y') (F.toClass.pack a y) ⟨Bdl.pack n.1 h.1, Bdl.pack n.1 h.2, pack_mono h.3⟩ t
  rwa [map_pack j.toPartialRankEmbedding a y, map_pack j.toPartialRankEmbedding a y', (isPacking_map j.toPartialRankEmbedding a p).h0_pack ⟨K.isBundle_map₂ a n.1, (K.ht_eq a n.1).trans n.2⟩ (K.isSubquotient_map y' y h),
    p.h0_pack n h, div_left_inj' (Nat.cast_ne_zero.2 Nat.card_pos.ne')] at e

theorem step_eq (packings : (F ⊓ constants L).HasPackings) {Y' Y : L.Sub ι} (y' : F Y') (y : F Y) (h : IsSubbundlePair Y' Y) (a : ℝ) :
    step (j Y') (j Y) a = j (step Y' Y a) := by
  simpa using (K.scales packings).step_eq y' y h K.steps one_pos a

end KeepsBounds
end LanglandsGroupTheory.Steps

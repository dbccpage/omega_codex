import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.Ideals.ExponentRecursion

noncomputable section
namespace SteinbergRankThree.Gauss.Fibre.Arc
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField

variable {F : Lin} [Tensor F] {k : SubField F} {B : Fibre k} (w : B.Arc) {N A : F.Sub Unit} {Y : B.κ.Sub Unit} {r r' c : ℝ} {T : Set Site}
  (l : Layout (1 : Sys F) T) (n : k N) (a : A ≤ N) (y : Y ≤ B.c N) (pos : 0 < exc N A) (oN : On T N) (oA : On T A) (oY : On T Y)
include n a y

theorem tendsto_gain {θ : ℝ} (p : 0 ≤ θ) :
    Tendsto (fun v : B.Arc => Sorted.gain (v.x N) (v.x A) (v.j Y) θ) w.near (𝓝 (θ * excMod θ (w.j Y) (w.x A) / exc N A)) := by
  have e (v : B.Arc) := Sorted.gain_eq (v.const n ▸ v.j.mono y : v.j Y ≤ v.x N) (v.x.mono a) p
  simp only [e, Sorted.excess_x_eq_of_le _ a]
  obtain rfl | p := p.eq_or_lt
  · simp only [zero_mul, tendsto_const_nhds]
  exact .div_const (.const_mul _ <| tendsto_iInf' A <| tendsto_iInf' Y <| tendsto_iInf' θ <| tendsto_iInf' p tendsto_comap) _

include pos oN oA oY

theorem tendsto_cdf_words_zero (le : r ≤ exc N A) (h : .ofReal c < w.ord r A Y) :
    Tendsto (fun p : ℝ × B.Arc => p.2.cdf (l.source ⌊p.1 * exc N A⌋₊ N) (l.kernel ⌊p.1 * exc N A⌋₊ A)
      (l.words ⌊p.1 * exc N A⌋₊ B N Y ⌈p.1 * r⌉₊) (p.1 * c)) (atTop ×ˢ w.near) (𝓝 0) := by
  simp only [ord, lt_iSup_iff, ENNReal.ofReal_lt_ofReal_iff'] at h
  obtain ⟨θ, p, h, -⟩ := h
  obtain ⟨δ, δ0, d⟩ := exists_between (sub_pos.2 h)
  refine squeeze_zero' (.of_forall fun _ => expProb_nonneg ..) ?_
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_fst.atTop_mul_const (r := 2 * δ ^ 2 / (exc N A * θ ^ 2)) (by positivity)))
  filter_upwards [(eventually_gt_atTop 0).prod_inl _, ((w.tendsto_gain n a y p.le).eventually_lt_const (u := (θ * r - c - δ) / exc N A)
    (div_lt_div_of_pos_right (by linarith) pos)).prod_inr _] with ⟨s, v⟩ (s0 : 0 < s) g
  have f := Nat.floor_le (mul_pos s0 pos).le
  refine (Sorted.cdf_words_le v l n a y pos oN oA oY p (mul_pos s0 pos) f (mul_pos s0 δ0).le ?_).trans_eq (congrArg _ ?_)
  · linarith [mul_le_mul_of_nonneg_right f (Sorted.gain_nonneg (N := v.x N) (A := v.x A) (Y := v.j Y) (θ := θ)),
      mul_lt_mul_of_pos_left ((lt_div_iff₀ pos).1 g) s0, mul_le_mul_of_nonneg_left (Nat.le_ceil (s * r)) p.le]
  · field_simp; ring

theorem tendsto_cdf_words_one (lt : r < r') (le : r' ≤ exc N A) (h : w.ord r' A Y < .ofReal c) :
    Tendsto (fun p : ℝ × B.Arc => p.2.cdf (l.source ⌊p.1 * exc N A⌋₊ N) (l.kernel ⌊p.1 * exc N A⌋₊ A)
      (l.words ⌊p.1 * exc N A⌋₊ B N Y ⌈p.1 * r⌉₊) (p.1 * c)) (atTop ×ˢ w.near) (𝓝 1) := by
  obtain ⟨c₀, z, h, h'⟩ := ENNReal.lt_iff_exists_real_btwn.1 h
  obtain ⟨c₁, b, b'⟩ := exists_between (ENNReal.ofReal_lt_ofReal_iff'.1 h').1
  refine tendsto_order.2 ⟨fun x e => ?_, fun x e => .of_forall fun _ => (expProb_le_one ..).trans_lt e⟩
  refine (Greedy.eventually_lt (r := r) (c := c) (r' := r' / exc N A) (fun v => Sorted.greedy v l n a y pos oN oA oY) pos (div_nonneg (z.trans b.le) pos.le)
    (by rwa [mul_div_cancel₀ _ pos.ne']) (by rwa [mul_div_cancel₀ _ pos.ne']) (fun θ p => ?_) (sub_pos.2 e)).mono fun _ h => (sub_lt_sub_iff_left 1).1 h
  refine (w.tendsto_gain n a y p).eventually_const_le ?_
  rw [← mul_div_assoc, ← sub_div, div_lt_div_iff_of_pos_right pos]
  obtain rfl | p := p.eq_or_lt
  · linarith
  · linarith [(ENNReal.ofReal_le_ofReal_iff z).1 (iSup₂_le_iff.1 h.le θ p)]

end SteinbergRankThree.Gauss.Fibre.Arc

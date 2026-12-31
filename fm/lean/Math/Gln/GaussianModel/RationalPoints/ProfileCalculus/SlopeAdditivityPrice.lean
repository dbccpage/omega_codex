import Gln.GaussianModel.RationalPoints.ProfileCalculus.Defs

noncomputable section
namespace GaussianFoundations
open Lin.Sub Rules Filter Topology
variable {L : Lin} [World L] {Z : Flow} {ι : Type} [Finite ι] {A X : L.Sub ι} {Q Y Y' : L.Sub Unit} {b w : ℝ}

namespace Rules.SlopeBoundRulesPrice
variable {κ : Type} [Finite κ] {Φ : L.Sub (ι ⊕ Unit)} {B : L.Sub ι}

theorem mono (l : A ≤ B) : hp b A w ≤ hp b B w := by simpa [excess_eq_zero₂.2 l] using hp_le_hp_add_mul_exc b A B w

theorem anti {b' : ℝ} (l : |b| ≤ |b'|) : hp b' A w ≤ hp b A w := hp_le fun X x => le_trans (by gcongr; simp) (le_hp x b A w)

theorem of_isEmpty [IsEmpty ι] (A : L.Sub ι) : A = ⊥ := le_bot_iff.1 fun _ _ => mem_bot.2 (Subsingleton.elim ..)

theorem smoothing_eq_top (l : |b| ≤ w) : smoothing b A w = ⊤ := by
  refine top_unique (le_smoothing (Class.top _) (hp_le fun X x => ?_))
  simp only [excess_eq_rank_sub_rank_inf₂, top_inf_eq, ht_top]
  nlinarith [ht_nonneg x, rk_mono (le_top (a := X)), rk_mono (inf_le_right (a := X) (b := A)), abs_nonneg b]

theorem super (A B : L.Sub ι) : hp b A w + hp b B w ≤ hp b (A ⊔ B) w + hp b (A ⊓ B) w := by
  have x := subbundle_smoothing b A w; have y := subbundle_smoothing b B w
  grw [hp_eq b A, hp_eq b B, ← le_hp (Bdl.sup x y), ← le_hp (Bdl.inf x y)]
  generalize smoothing b A w = X, smoothing b B w = Y at *
  have h := rk_sup_add_inf (X ⊓ A) (Y ⊓ B)
  have l : rk (X ⊓ A ⊔ Y ⊓ B) ≤ rk ((X ⊔ Y) ⊓ (A ⊔ B)) := rk_mono (by order)
  rw [inf_inf_inf_comm] at h; simp only [excess_eq_rank_sub_rank_inf₂]
  linear_combination ht_sup_add_inf x y + (|b| - w) * rk_sup_add_inf X Y - |b| * h + |b| * l

theorem le_inside {C : ℝ} (n : Neutral B) (le : A ≤ B) (l : w ≤ |b|) (h : ∀ X, Bdl X → X ≤ B → -ht X - |b| * exc X A + w * rk X ≤ C) : hp b A w ≤ C := by
  refine hp_le fun X x => le_trans ?_ (h _ (Bdl.inf x n.1) inf_le_right)
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, inf_assoc, inf_eq_right.2 le]
  nlinarith [ht_inf_neutral x n, rk_mono (inf_le_left (a := X) (b := B))]

theorem of_unpack {Ψ : L.Sub (ι ⊕ κ)} (p : Packs Ψ Q) (n : Neutral Ψ) (l : w ≤ |b|) (A : L.Sub κ) : hp b (unpack Ψ A) w = hp b A w := by
  refine le_antisymm (le_inside (Class.unpack _ n (Class.top _)) (unpack_mono le_top) l fun X x le => ?_) (hp_le fun X x => ?_)
  · have y := Bdl.pack n.1 x
    rw [← inf_eq_left.2 le, p.unpack_top, ← p.unpack_pack, p.ht_unpack n y, p.exc_unpack_unpack, p.rk_unpack]; exact le_hp y ..
  · rw [← p.ht_unpack n x, ← p.exc_unpack_unpack, ← p.rk_unpack]; exact le_hp (Bdl.unpack n.1 x) ..

theorem indep_smoothing {B : L.Sub κ} (i : Indep A B) (b w : ℝ) : Indep (smoothing b A w) B := i.imp fun _ h => ⟨on_smoothing h.1 .., h.2⟩

theorem le_inf_pow (n : Neutral Q) (i : Indep A Q) : rk Q * hp b A w ≤ hp b (A ⊓ Q.pow ι) w := by
  have x := subbundle_smoothing b A w; have j := indep_smoothing i b w
  refine le_trans (le_of_eq ?_) (le_hp (Bdl.inf x (Bdl.pow n.1)) ..)
  rw [hp_eq, ht_inf_pow x n.1, excess_inf_pow₃ j i, rk_inf_pow j, n.2]; ring

theorem exists_packing {P : Class L} (a : P.Ample) [Nonempty ι] (B : L.Sub κ) : ∃ Φ : L.Sub (ι ⊕ Unit), IsPacking Φ ∧ P Φ ∧ Indep B Φ := by
  obtain ⟨S, c, o⟩ := exists_on B
  exact (a.exists_packing ι c).imp fun _ h => ⟨h.1, h.2.1, On.indep_compl o h.2.2⟩

end Rules.SlopeBoundRulesPrice

namespace Rules.SmoothingHypothesisPrice
variable (p : SmoothingHypothesisPrice L) {Φ : L.Sub (ι ⊕ Unit)}
include p

theorem hp_inf_le (n : Neutral Q) (i : Indep Y Q) (l : w ≤ |b|) : hp b (Y ⊓ Q) w ≤ rk Q * hp b Y w := by
  refine SlopeBoundRulesPrice.le_inside n inf_le_right l fun X x le => ?_
  have h := p (isSubbundlePair_bot n.1) (by simp) i.symm bot_le le b 0 w
  simp only [zero_add, h0_of_nonpos Q le_rfl, rk_bot, sub_zero, bot_sup_eq] at h
  grw [← excess_mono₃ le_rfl (inf_le_left (a := Y) (b := Q))]; linarith [le_h0_bot x le_rfl w]

theorem hp_inf_base (k : IsPacking Φ) (m : Neutral Φ) (n : Neutral Q) (i : Indep A Q) (j : Indep Φ Q) (l : w ≤ |b|) :
    hp b (A ⊓ Q.pow ι ⊓ (packBase Φ).pow ι) w ≤ rk Q * hp b (A ⊓ (packBase Φ).pow ι) w := by
  simp only [← k.packs.unpack_pack, SlopeBoundRulesPrice.of_unpack k.packs m l, k.packs.pack_inf_pow j, pow_unit]
  exact p.hp_inf_le n (.of_apart (Class.pack _ j.apart i.apart)) l

theorem hp_inf_pow (n : Neutral Q) (i : Indep A Q) (l : w ≤ |b|) : hp b (A ⊓ Q.pow ι) w = rk Q * hp b A w := by
  refine le_antisymm ?_ (SlopeBoundRulesPrice.le_inf_pow n i)
  cases isEmpty_or_nonempty ι
  · simp [hp_eq, SlopeBoundRulesPrice.of_isEmpty (smoothing ..), SlopeBoundRulesPrice.of_isEmpty A]
  have h (m : ℕ) : ∃ R : L.Sub Unit, Neutral R ∧ Indep A R ∧ rk R = 1 - (1 - (Nat.card ι : ℝ)⁻¹) ^ m ∧
      rk R * hp b (A ⊓ Q.pow ι) w ≤ rk Q * hp b (A ⊓ R.pow ι) w := by
    induction m with
    | zero => exact ⟨⊥, Class.bot _, by simp, by simp, by simpa using mul_nonneg (rk_nonneg Q) ((h0_bot_nonneg ⊥ w).trans (h0_le_hp b _ w))⟩
    | succ m h =>
      obtain ⟨R, r, j, e, h⟩ := h
      obtain ⟨S, c, oA, oQ, oR⟩ := Site.exists_large ((eventually_on A).and ((eventually_on Q).and (eventually_on R)))
      obtain ⟨Φ, k, n₁, n₂, o⟩ := exists_fresh_packing L ι c
      have nΦ : Neutral Φ := ⟨n₁, n₂⟩
      have nP : Neutral (packBase Φ) := Class.packBase _ nΦ
      have oP : On Sᶜ (packBase Φ) := Class.packBase _ o
      have h₁ := (SlopeBoundRulesPrice.le_inf_pow nP (On.indep_compl ((On S).inf oA ((On S).pow oQ)) oP)).trans (p.hp_inf_base k nΦ n i (On.indep_compl oQ o).symm l)
      have h₂ := p.hp_inf_base k nΦ r j (On.indep_compl oR o).symm l
      have h₃ := SlopeBoundRulesPrice.super (b := b) (w := w) (A ⊓ R.pow ι) (A ⊓ (packBase Φ).pow ι)
      rw [← inf_pow_sup j (On.indep_compl oA oP), ← inf_inf_distrib_left, ← inf_assoc] at h₃
      refine ⟨_, Class.sup _ r nP, j.sup_right (On.indep_compl oA oP), ?_, ?_⟩ <;> rw [(On.indep_compl oR oP).rk_sup]
      · rw [e, k.rk_base]; ring
      · linear_combination h + mul_le_mul_of_nonneg_left (add_le_add h₂ h₃) (rk_nonneg Q) + mul_le_mul_of_nonneg_left h₁ (sub_nonneg.2 (rk_le_one R))
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.2 (Nat.card ι).cast_inv_le_one) (sub_lt_self (1 : ℝ) (by simpa using Nat.card_pos))
  refine le_of_tendsto' (by simpa only [sub_zero, one_mul] using (t.const_sub 1).mul_const (hp b (A ⊓ Q.pow ι) w)) fun m => ?_
  obtain ⟨R, -, -, e, h⟩ := h m
  exact e ▸ h.trans (mul_le_mul_of_nonneg_left (SlopeBoundRulesPrice.mono inf_le_left) (rk_nonneg Q))

theorem h0_inf_pow (n : Neutral Q) (i : Indep A Q) (w : ℝ) : h0 ⊥ (A ⊓ Q.pow ι) w = rk Q * h0 ⊥ A w := by
  refine le_antisymm (le_of_forall_pos_le_add fun ε pos => ?_) ?_
  · obtain ⟨b, h⟩ := exists_hp_le A w pos
    have l := le_abs_self (max w |b|)
    grw [h0_le_hp (max w |b|) (A ⊓ _), p.hp_inf_pow n i (le_of_max_le_left l)]
    nlinarith [rk_nonneg Q, rk_le_one Q, (SlopeBoundRulesPrice.anti (le_of_max_le_right l)).trans h]
  · have x := subbundle_peak A w; have j : Indep (peak A w) Q := i.imp fun _ h => ⟨on_peak h.1 w, h.2⟩
    refine le_trans (le_of_eq ?_) (le_h0_bot (Bdl.inf x (Bdl.pow n.1)) (inf_le_inf_right _ (peak_le A w)) w)
    rw [h0_eq_peak, ht_inf_pow x n.1, rk_inf_pow j, n.2]; ring

theorem hp_pack (k : IsPacking Φ) (n : Neutral Φ) (i : Indep A Φ) (b w : ℝ) : hp b (pack Φ A) w = hp b A w / Nat.card ι := by
  obtain l | l := le_total w |b|
  · rw [← SlopeBoundRulesPrice.of_unpack k.packs n l, k.packs.unpack_pack, p.hp_inf_pow (Class.packBase _ n) i.base l, k.rk_base, inv_mul_eq_div]
  · simp only [hp_eq, SlopeBoundRulesPrice.smoothing_eq_top l, ht_top]
    rw [← k.packs.pack_top, k.excess_pack_eq_div_card (by simp) i, k.rk_pack (by simp)]; ring

theorem smoothing_pack (k : IsPacking Φ) (n : Neutral Φ) (i : Indep A Φ) (b w : ℝ) : smoothing b (pack Φ A) w = pack Φ (smoothing b A w) := by
  have x := subbundle_smoothing b A; have j := SlopeBoundRulesPrice.indep_smoothing i b w
  refine (eq_of_le_of_rk_le (le_smoothing (Bdl.pack n.1 (x w)) (le_of_eq ?_)) ?_).symm
  · rw [p.hp_pack k n i, hp_eq, k.ht_pack n (x w), k.excess_pack_eq_div_card j i, k.rk_pack j]; ring
  rw [k.rk_pack j]
  refine ge_of_tendsto (((continuous_rk.tendsto _).comp ((tendsto_smoothing_right b A w).mono_left
    (nhdsWithin_mono w Set.Ioi_subset_Ici_self))).div_const _) (eventually_nhdsWithin_of_forall fun v (l : w < v) => le_of_mul_le_mul_left ?_ (sub_pos.2 l))
  have h := le_hp (subbundle_smoothing b (pack Φ A) w) b (pack Φ A) v; have e := hp_eq b (pack Φ A) w
  rw [p.hp_pack k n i] at h e; dsimp
  linear_combination h + e + (Nat.card ι : ℝ)⁻¹ * (le_hp (x v) b A w + hp_eq b A v)

theorem pow (h : IsSubbundlePair Y' Y) (i' : Indep Y' A) (i : Indep Y A) (l' : Y'.pow ι ≤ X) (l : X ≤ Y.pow ι) (b v w : ℝ) :
    h0 (Y'.pow ι) X (v + w) ≤ Nat.card ι * h0 Y' Y v + (rk Y - rk Y') * hp b A w + |b| * exc X (Y'.pow ι ⊔ A) := by
  refine h0_le' (Bdl.pow h.1) l' fun B x lo hi => ?_
  grw [← hi]
  cases isEmpty_or_nonempty ι
  · simp [hp_eq, SlopeBoundRulesPrice.of_isEmpty (smoothing ..), SlopeBoundRulesPrice.of_isEmpty A, SlopeBoundRulesPrice.of_isEmpty B, SlopeBoundRulesPrice.of_isEmpty (Y'.pow ι)]
  obtain ⟨S, c, oA, oB, oY', oY⟩ := Site.exists_large ((eventually_on A).and ((eventually_on B).and ((eventually_on Y').and (eventually_on Y))))
  obtain ⟨Φ, k, n₁, n₂, o⟩ := exists_fresh_packing L ι c
  have n : Neutral Φ := ⟨n₁, n₂⟩
  have j {κ : Type} [Finite κ] {X : L.Sub κ} (h : On S X) := On.indep_compl h o
  have e {Y} (h : On S Y) := (k.packs.pack_pow (j h).symm).trans (pow_unit Y)
  have a {Y : L.Sub Unit} (h : On S Y) (i : Indep Y A) : Indep Y (pack Φ A) := .symm (.of_apart (Class.pack _ (j h).symm.apart i.symm.apart))
  have lo := (e oY').ge.trans (pack_mono lo); have oP : On S (Y'.pow ι) := Class.pow _ oY'
  have le := (le_h0' (Bdl.pack n₁ x) lo le_rfl _).trans (p h (a oY' i') (a oY i) lo ((pack_mono (hi.trans l)).trans (e oY).le) b v w)
  have s := k.packs.pack_sup (j oP).base (j oA).base
  rw [e oY'] at s
  rw [← s, k.excess_pack_eq_div_card (j oB) (j (Class.sup _ oP oA)), p.hp_pack k n (j oA), k.ht_pack n x (j oB), k.rk_pack (j oB)] at le
  have pos : (0 : ℝ) < Nat.card ι := mod_cast Nat.card_pos
  rw [ht_pow h.1, rk_pow]; field_simp at le; linarith

end Rules.SmoothingHypothesisPrice

namespace Curve
variable [Sheaves L] [Places L] (c : Curve L Z)

include c in
theorem prices : SmoothingHypothesisPrice L := c.square.prices

theorem alg_smoothing' (a : c.Alg A) (b w : ℝ) : c.Alg (smoothing b A w) := by
  cases isEmpty_or_nonempty ι
  · exact SlopeBoundRulesPrice.of_isEmpty (smoothing b A w) ▸ Class.bot _
  obtain ⟨Φ, k, n, i⟩ := SlopeBoundRulesPrice.exists_packing (ι := ι) c.C.ample A
  refine Constants.ample_algebraic.1.of_inf_pow (SlopeBoundRulesPrice.indep_smoothing i.base b w) k.base_ne_bot ?_
  rw [← k.packs.unpack_pack, ← SmoothingHypothesisPrice.smoothing_pack c.prices k (c.C.neutral n) i]
  exact Class.unpack _ (c.alg_of_const n) (c.alg_smoothing (Class.pack _ (c.alg_of_const n) a) b w)

theorem alg_peak (a : c.Alg A) (w : ℝ) : c.Alg (peak A w) :=
  (c.closed_alg ι).mem_of_tendsto (tendsto_smoothing A w) (.of_forall fun _ => c.alg_smoothing' a _ _)

private theorem scales {f : Z → ℝ} (h : ∀ u z, Z.exp z * f u ≤ f (u * z)) (u : Z) : f u = Z.exp u * f 1 :=
  le_antisymm ((inv_mul_le_iff₀ (Z.exp_pos u)).1 (by simpa using h u u⁻¹)) (by simpa using h 1 u)

theorem h0_tr (a : c.Alg A) (u : Z) (w : ℝ) : h0 ⊥ (c.tr u A) (Z.exp u * w) = Z.exp u * h0 ⊥ A w := by
  refine (scales (f := fun u => h0 ⊥ (c.tr u A) (Z.exp u * w)) (fun u z => ?_) u).trans (by simp)
  have a := c.alg_tr u a; have x := c.alg_peak a (Z.exp u * w); have h := c.bundle_translate_and_height x (subbundle_peak ..) z
  rw [← c.tr_tr]
  refine le_trans (le_of_eq ?_) (le_h0_bot h.1 ((c.tr z).mono x a (peak_le ..)) _)
  rw [h.2, c.rk_tr, h0_eq_peak, Z.exp_mul]; ring

theorem hp_tr (a : c.Alg A) (u : Z) (b w : ℝ) : hp (Z.exp u * b) (c.tr u A) (Z.exp u * w) = Z.exp u * hp b A w := by
  refine (scales (f := fun u => hp (Z.exp u * b) (c.tr u A) (Z.exp u * w)) (fun u z => ?_) u).trans (by simp)
  have a := c.alg_tr u a; have x := c.alg_smoothing' a (Z.exp u * b) (Z.exp u * w); have h := c.bundle_translate_and_height x (subbundle_smoothing ..) z
  refine le_trans (le_of_eq ?_) (le_hp h.1 ..)
  rw [← c.tr_tr, h.2, c.rk_tr, (c.tr z).exc_apply_apply x a, hp_eq, Z.exp_mul]; simp only [abs_mul, abs_of_pos (Z.exp_pos _)]; ring

theorem h0_translate_of_subquotient (x : c.Alg X) (a : c.Alg A) (h : IsSubbundlePair X A) (u : Z) (w : ℝ) :
    h0 (c.tr u X) (c.tr u A) (Z.exp u * w) = Z.exp u * h0 X A w := by
  have q u : IsSubbundlePair (c.tr u X) (c.tr u A) := ⟨(c.bundle_translate_and_height x h.1 u).1, (c.bundle_translate_and_height a h.2 u).1, (c.tr u).mono x a h.3⟩
  refine (scales (f := fun u => h0 (c.tr u X) (c.tr u A) (Z.exp u * w)) (fun u z => ?_) u).trans (by simp)
  have a := c.alg_tr u a; have x := c.alg_tr u x
  have s := c.reg_le_alg (Constants.regular_step (q u) (c.reg_of_alg x) (c.reg_of_alg a) (-(Z.exp u * w)))
  have h := c.bundle_translate_and_height s (bundle_step (q u) _) z; have e := h0_step (q u) (-(Z.exp u * w))
  simp only [← c.tr_tr]; rw [neg_neg] at e
  refine le_trans (le_of_eq ?_) (le_h0' h.1 ((c.tr z).mono x s (le_step (q u) _)) ((c.tr z).mono s a (step_le (q u) _)) _)
  rw [h.2, (c.bundle_translate_and_height x (q u).1 z).2, c.rk_tr z, c.rk_tr z, e, Z.exp_mul]; ring

end Curve
end GaussianFoundations

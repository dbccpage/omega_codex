import Gln.GaussianModel.Foundations.CurveSquare.Smoothing.SupermodularMaxima
import Gln.GaussianModel.Foundations.Slopes.SubquotientSlopes
import Gln.GaussianModel.Foundations.Sites.Independence

noncomputable section
namespace GaussianFoundations.Rules
open Lin.Sub Filter Topology
variable {L : Lin} [World L] {ι : Type} [Finite ι] {A A' X Y Y' : L.Sub ι} {b c v w ε : ℝ}

theorem le_h0' (hX : Bdl X) (l : Y ≤ X) (l' : X ≤ A) (w : ℝ) : ht Y - ht X + w * (rk X - rk Y) ≤ h0 Y A w := by
  refine le_csSup ⟨ht Y + |w| * rk (⊤ : L.Sub ι) - w * rk Y, Set.forall_mem_image.2 fun X h => ?_⟩ ⟨X, ⟨hX, l, l'⟩, by simp; ring⟩
  simp only [deg_zero]; linarith [Super.mul_rk_le w X, ht_nonneg h.1]

theorem h0_le' (hY : Bdl Y) (l : Y ≤ A) (h : ∀ X, Bdl X → Y ≤ X → X ≤ A → ht Y - ht X + w * (rk X - rk Y) ≤ c) : h0 Y A w ≤ c :=
  csSup_le ⟨_, Y, ⟨hY, le_rfl, l⟩, rfl⟩ <| Set.forall_mem_image.2 fun X k => by simp only [deg_zero]; linarith [h X k.1 k.2.1 k.2.2]

theorem le_h0_bot (hX : Bdl X) (l : X ≤ A) (w : ℝ) : -ht X + w * rk X ≤ h0 ⊥ A w := by simpa using le_h0' hX bot_le l w

theorem h0_bot_le_of (h : ∀ X, Bdl X → X ≤ A → -ht X + w * rk X ≤ c) : h0 ⊥ A w ≤ c := h0_le' (by simp) bot_le (by simpa using h)

@[simp] theorem h0_bot_nonneg (A : L.Sub ι) (w : ℝ) : 0 ≤ h0 ⊥ A w := by simpa using le_h0_bot Bdl.bot (bot_le (a := A)) w

theorem h0_mono' (hY : Bdl Y) (l : Y ≤ A) (l' : A ≤ A') (h : v ≤ w) : h0 Y A v ≤ h0 Y A' w :=
  h0_le' hY l fun X hX k k' => le_trans (by have := sub_nonneg.2 (rk_mono k); gcongr) (le_h0' hX k (k'.trans l') w)

@[gcongr] theorem h0_bot_mono (l : A ≤ A') (h : v ≤ w) : h0 ⊥ A v ≤ h0 ⊥ A' w := h0_mono' (by simp) bot_le l h

theorem h0_le_add' (A : L.Sub ι) (l : v ≤ w) : h0 ⊥ A w ≤ h0 ⊥ A v + (w - v) * rk A :=
  h0_bot_le_of fun X hX k => by nlinarith [le_h0_bot hX k v, rk_mono k]

theorem h0_of_nonpos (A : L.Sub ι) (l : w ≤ 0) : h0 ⊥ A w = 0 :=
  (h0_bot_le_of fun X hX _ => by nlinarith [ht_nonneg hX, rk_nonneg X]).antisymm (by simp)

theorem h0_bot_le' (A : L.Sub ι) (l : 0 ≤ w) : h0 ⊥ A w ≤ w * rk A := by simpa [h0_of_nonpos] using h0_le_add' A l

theorem h0_subadd' (h : IsSubbundlePair Y' Y) (l : Y' ≤ A) (w : ℝ) : h0 Y' A w ≤ h0 Y' (A ⊓ Y) w + h0 Y (A ⊔ Y) w :=
  h0_le' h.1 l fun X hX k k' => by
    linarith [le_h0' (Bdl.inf hX h.2) (le_inf k h.3) (inf_le_inf_right Y k') w, le_h0' (Bdl.sup hX h.2) le_sup_right (sup_le_sup_right k' Y) w,
      ht_sup_add_inf hX h.2, congrArg (w * ·) (rk_sup_add_inf X Y)]

theorem h0_perm' (g) (A : L.Sub ι) (w : ℝ) : h0 ⊥ (perm g A) w = h0 ⊥ A w := by
  have k g (A : L.Sub ι) : h0 ⊥ A w ≤ h0 ⊥ (perm g A) w := h0_bot_le_of fun X hX l => by
    simpa [ht_perm g hX] using le_h0_bot ((subbundle_perm_iff g).2 hX) ((perm g).le_iff.2 l) w
  exact le_antisymm (by simpa using k g⁻¹ (perm g A)) (k g A)

def inside (A : L.Sub ι) : Super (L.Sub ι) where
  P X := Bdl X ∧ X ≤ A
  d X := -ht X
  nonempty := ⟨⊥, by simp⟩
  sup h k := ⟨Bdl.sup h.1 k.1, sup_le h.2 k.2⟩
  inf h k := ⟨Bdl.inf h.1 k.1, inf_le_of_left_le h.2⟩
  super h k := by linarith [ht_sup_add_inf h.1 k.1]
  bounded := ⟨0, fun _ h => neg_nonpos.2 (ht_nonneg h.1)⟩
  closed c := by
    convert (Degrees.closed (L := L) (ι := ι) (-c)).inter (isClosed_Iic (a := A)) using 1
    ext; simp [le_neg (a := c), and_right_comm]

@[simp] theorem inside_H (A : L.Sub ι) : (inside A).H = h0 ⊥ A :=
  funext fun w => le_antisymm (Super.H_le _ fun _ h => le_h0_bot h.1 h.2 w) (h0_bot_le_of fun _ h l => (inside A).le_H ⟨h, l⟩ w)

@[fun_prop] theorem continuous_h0' (A : L.Sub ι) : Continuous (h0 ⊥ A) := inside_H A ▸ Super.continuous_H _

def peak (A : L.Sub ι) : ℝ → L.Sub ι := (inside A).best

theorem subbundle_peak (A : L.Sub ι) (w : ℝ) : Bdl (peak A w) := ((inside A).best_mem w).1
theorem peak_le (A : L.Sub ι) (w : ℝ) : peak A w ≤ A := ((inside A).best_mem w).2
theorem peak_mono (A : L.Sub ι) : Monotone (peak A) := (inside A).best_mono
theorem h0_eq_peak (A : L.Sub ι) (w : ℝ) : h0 ⊥ A w = -ht (peak A w) + w * rk (peak A w) := inside_H A ▸ (inside A).H_eq w

theorem le_peak (hX : Bdl X) (l : X ≤ A) (h : h0 ⊥ A w ≤ -ht X + w * rk X) : X ≤ peak A w :=
  (inside A).le_best ⟨hX, l⟩ (by rw [Super.gap, inside_H]; exact sub_nonpos.2 h)

theorem h0_peak (A : L.Sub ι) (l : v ≤ w) : h0 ⊥ (peak A w) v = h0 ⊥ A v :=
  (h0_bot_mono (peak_le ..) le_rfl).antisymm ((h0_eq_peak ..).trans_le (le_h0_bot (subbundle_peak ..) (peak_mono A l) v))

theorem subbundle_of_h0_bound (h : ∀ᶠ w in atTop, w * rk A - c ≤ h0 ⊥ A w) : Bdl A ∧ ht A ≤ c :=
  bdl_and_height_le_of_approximation fun ε hε => by
    obtain ⟨w, h, p, l⟩ := (h.and ((eventually_gt_atTop 0).and (eventually_ge_atTop (c / ε)))).exists
    rw [h0_eq_peak] at h; rw [div_le_iff₀ hε] at l
    refine ⟨peak A w, subbundle_peak .., ?_, by nlinarith [rk_mono (peak_le A w)]⟩
    rw [dist_of_le (peak_le ..)]; nlinarith [ht_nonneg (subbundle_peak A w)]

theorem tendsto_sub_h0 (h : Bdl A) : Tendsto (fun w => w * rk A - h0 ⊥ A w) atTop (𝓝 (ht A)) := by
  convert (tendsto_h1 (isSubbundlePair_bot h)).const_sub (ht A) using 2 with w
  · have := h0_sub_h1 ⊥ A w; simp only [ht_bot, rk_bot] at this; linarith
  · simp

theorem ht_of_h0 {κ : Type} [Finite κ] {B : L.Sub κ} (h : Bdl A) (r : rk B = c * rk A) (e : ∀ w, h0 ⊥ B w = c * h0 ⊥ A w) :
    Bdl B ∧ ht B = c * ht A := by
  have t : Tendsto (fun w => w * rk B - h0 ⊥ B w) atTop (𝓝 (c * ht A)) := ((tendsto_sub_h0 h).const_mul c).congr fun w => by rw [r, e]; ring
  have k := (subbundle_of_h0_bound (A := B) ((t.eventually_le_const (lt_add_one _)).mono fun _ => sub_le_comm.1)).1
  exact ⟨k, tendsto_nhds_unique (tendsto_sub_h0 k) t⟩

def hp (b : ℝ) (A : L.Sub ι) : ℝ → ℝ := ((inside ⊤).price A b).H

def smoothing (b : ℝ) (A : L.Sub ι) : ℝ → L.Sub ι := ((inside ⊤).price A b).best

theorem le_hp (h : Bdl X) (b : ℝ) (A : L.Sub ι) (w : ℝ) : -ht X - |b| * exc X A + w * rk X ≤ hp b A w :=
  ((inside ⊤).price A b).le_H ⟨h, le_top⟩ w

theorem hp_le (h : ∀ X, Bdl X → -ht X - |b| * exc X A + w * rk X ≤ c) : hp b A w ≤ c := Super.H_le _ fun X k => h X k.1
theorem subbundle_smoothing (b : ℝ) (A : L.Sub ι) (w : ℝ) : Bdl (smoothing b A w) := (((inside ⊤).price A b).best_mem w).1

theorem hp_eq (b : ℝ) (A : L.Sub ι) (w : ℝ) :
    hp b A w = -ht (smoothing b A w) - |b| * exc (smoothing b A w) A + w * rk (smoothing b A w) := Super.H_eq ..

theorem le_smoothing (hX : Bdl X) (h : hp b A w ≤ -ht X - |b| * exc X A + w * rk X) : X ≤ smoothing b A w :=
  ((inside ⊤).price A b).le_best ⟨hX, le_top⟩ (sub_nonpos.2 h)

theorem smoothing_mono (b : ℝ) (A : L.Sub ι) : Monotone (smoothing b A) := Super.best_mono _
theorem tendsto_smoothing_right (b : ℝ) (A : L.Sub ι) (w : ℝ) : Tendsto (smoothing b A) (𝓝[≥] w) (𝓝 (smoothing b A w)) := Super.tendsto_best ..

theorem hp_le_hp_add_mul_exc (b : ℝ) (A A' : L.Sub ι) (w : ℝ) : hp b A w ≤ hp b A' w + |b| * exc A A' :=
  hp_le fun X h => by nlinarith [le_hp h b A' w, excess_triangle₄ X A A', abs_nonneg b]

theorem h0_le_hp (b : ℝ) (A : L.Sub ι) (w : ℝ) : h0 ⊥ A w ≤ hp b A w :=
  h0_bot_le_of fun X h l => by simpa [excess_eq_zero₂.2 l] using le_hp h b A w

theorem smoothing_anti (A : L.Sub ι) (w : ℝ) (l : |b| ≤ |c|) : smoothing c A w ≤ smoothing b A w := by
  have hX := subbundle_smoothing c A w; have hY := subbundle_smoothing b A w; have e := hp_eq b A w; have e' := hp_eq c A w
  refine le_sup_left.trans (le_smoothing (Bdl.sup hX hY) ?_)
  generalize smoothing c A w = X, smoothing b A w = Y at *
  linarith [le_hp (Bdl.inf hX hY) c A w, ht_sup_add_inf hX hY, congrArg (w * ·) (rk_sup_add_inf X Y),
    mul_le_mul_of_nonneg_left (Super.excess_submodular₃ X Y A) (abs_nonneg b),
    mul_le_mul_of_nonneg_left (excess_mono₃ (inf_le_left : X ⊓ Y ≤ X) (le_refl A)) (sub_nonneg.2 l)]

private theorem limit (A : L.Sub ι) (w : ℝ) : ∃ X, Tendsto (fun n : ℕ => smoothing n A w) atTop (𝓝 X) ∧ X ≤ A ∧
    ∀ c, (∀ n : ℕ, c ≤ hp n A w) → Bdl X ∧ ht X ≤ w * rk X - c := by
  obtain ⟨X, t⟩ := Super.exists_tendsto (f := fun n : ℕ => smoothing n A w) (.inr fun m n l => smoothing_anti A w (by simpa))
  refine ⟨X, t, excess_eq_zero₂.1 (le_antisymm ?_ (by simp)), fun c h => bdl_and_height_le_of_tendsto t ((((continuous_rk.tendsto _).comp t).const_mul w).sub_const c)
    (.of_forall fun n => ⟨subbundle_smoothing .., ?_⟩)⟩
  · refine le_of_tendsto_of_tendsto (((continuous_excess₃ continuous_id (continuous_const (y := A))).tendsto X).comp t)
      (tendsto_const_div_atTop_nhds_zero_nat (|w| * rk (⊤ : L.Sub ι))) ((eventually_gt_atTop 0).mono fun n p => ?_)
    have := h0_le_hp n A w
    rw [hp_eq, Nat.abs_cast] at this
    dsimp only [Function.comp, id]; rw [le_div_iff₀ (by simpa)]
    linarith [h0_bot_nonneg A w, ht_nonneg (subbundle_smoothing n A w), Super.mul_rk_le w (smoothing n A w)]
  · dsimp only [Function.comp]; linarith [h n, hp_eq n A w, mul_nonneg (abs_nonneg (n : ℝ)) (exc_nonneg (smoothing n A w) A)]

theorem exists_hp_le (A : L.Sub ι) (w : ℝ) (hε : 0 < ε) : ∃ b, hp b A w ≤ h0 ⊥ A w + ε := by
  by_contra! h
  obtain ⟨X, -, l, k⟩ := limit A w
  replace k := k _ fun n => (h n).le
  linarith [le_h0_bot k.1 l w, k.2]

theorem peak_le_smoothing (b : ℝ) (A : L.Sub ι) (w : ℝ) : peak A w ≤ smoothing b A w := by
  have hX := subbundle_peak A w; have hY := subbundle_smoothing b A w; have e := hp_eq b A w; have e' := h0_eq_peak A w; have l := peak_le A w
  refine le_sup_left.trans (le_smoothing (Bdl.sup hX hY) ?_)
  generalize peak A w = X, smoothing b A w = Y at *
  linarith [le_h0_bot (Bdl.inf hX hY) (inf_le_of_left_le l) w, ht_sup_add_inf hX hY, congrArg (w * ·) (rk_sup_add_inf X Y),
    mul_le_mul_of_nonneg_left (excess_eq_zero₂.2 l ▸ excess_sup_le₂ X Y A) (abs_nonneg b)]

theorem tendsto_smoothing (A : L.Sub ι) (w : ℝ) : Tendsto (fun n : ℕ => smoothing n A w) atTop (𝓝 (peak A w)) := by
  obtain ⟨X, t, l, k⟩ := limit A w
  replace k := k _ fun n => h0_le_hp n A w
  rwa [(le_peak k.1 l (w := w) (by linarith [k.2])).antisymm (ge_of_tendsto' t fun n => peak_le_smoothing ..)] at t

theorem hp_perm (g) (b : ℝ) (A : L.Sub ι) (w : ℝ) : hp b (perm g A) w = hp b A w := by
  have k g (A : L.Sub ι) : hp b A w ≤ hp b (perm g A) w := hp_le fun X hX => by simpa [ht_perm g hX] using le_hp ((subbundle_perm_iff g).2 hX) b (perm g A) w
  exact le_antisymm (by simpa using k g⁻¹ (perm g A)) (k g A)

theorem perm_smoothing (g) (b : ℝ) (A : L.Sub ι) (w : ℝ) : perm g (smoothing b A w) = smoothing b (perm g A) w := by
  have k g (A : L.Sub ι) : perm g (smoothing b A w) ≤ smoothing b (perm g A) w :=
    le_smoothing ((subbundle_perm_iff g).2 (subbundle_smoothing ..)) (by rw [hp_perm, hp_eq]; simp [ht_perm g (subbundle_smoothing ..)])
  exact (k g A).antisymm (by simpa using (perm g).le_iff.2 (k g⁻¹ (perm g A)))

theorem on_smoothing {S} (h : On S A) (b w : ℝ) : On S (smoothing b A w) :=
  Exists.imp (fun _ k => ⟨k.1, k.2.1, fun g hg => by rw [perm_smoothing, k.2.2 g hg]⟩) h

theorem on_peak {S} (h : On S A) (w : ℝ) : On S (peak A w) := On.of_tendsto (tendsto_smoothing A w) (.of_forall fun _ => on_smoothing h ..)

def SmoothingHypothesisPrice (L : Lin) [World L] : Prop := ∀ {Y' Y A X : L.Sub Unit}, IsSubbundlePair Y' Y → Indep Y' A → Indep Y A → Y' ≤ X → X ≤ Y → ∀ b v w,
  h0 Y' X (v + w) ≤ h0 Y' Y v + (rk Y - rk Y') * hp b A w + |b| * exc X (Y' ⊔ A)

theorem SmoothingHypothesisPrice.near (p : SmoothingHypothesisPrice L) (A : L.Sub Unit) (w : ℝ) (hε : 0 < ε) : ∃ b > 0, ∀ {Y' Y X : L.Sub Unit}, IsSubbundlePair Y' Y → Indep Y' A →
    Indep Y A → Y' ≤ X → X ≤ Y → ∀ v, h0 Y' X (v + w) ≤ h0 Y' Y v + (rk Y - rk Y') * (h0 ⊥ A w + ε) + b * exc X (Y' ⊔ A) := by
  obtain ⟨b, hb⟩ := exists_hp_le A w hε
  refine ⟨|b| + 1, by positivity, fun {Y' Y X} h i' i l' l v => ?_⟩
  nlinarith [p h i' i l' l b v w, rk_mono h.3, exc_nonneg X (Y' ⊔ A)]

theorem SmoothingHypothesisPrice.h0_le (p : SmoothingHypothesisPrice L) {Y' Y A X : L.Sub Unit} (h : IsSubbundlePair Y' Y) (i' : Indep Y' A) (i : Indep Y A) (l' : Y' ≤ X) (l : X ≤ Y)
    (k : X ≤ Y' ⊔ A) (v w : ℝ) : h0 Y' X (v + w) ≤ h0 Y' Y v + (rk Y - rk Y') * h0 ⊥ A w :=
  le_of_forall_pos_le_add fun ε hε => by
    obtain ⟨b, -, hb⟩ := p.near A w hε
    have := hb h i' i l' l v
    rw [excess_eq_zero₂.2 k] at this; nlinarith [rk_le_one Y, rk_nonneg Y']

end GaussianFoundations.Rules

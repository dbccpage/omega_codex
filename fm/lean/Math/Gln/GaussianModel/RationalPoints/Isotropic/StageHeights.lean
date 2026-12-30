import Gln.GaussianModel.RationalPoints.Isotropic.Chart

noncomputable section
namespace GaussianFoundations.Points.Isotropic
open Lin.Sub Finset
variable {L : Lin} [World L] {J ι κ : Type} [Finite ι] [Finite κ] {P : Class L} {S : Set Site} {X Y : J → L.Sub ι}

namespace Pieces
variable (W : Pieces L J)

structure Has (P : Class L) (X : J → L.Sub ι) : Prop where
  bot_le : W.bot ≤ X
  le_top : X ≤ W.top
  mem (j) : P (X j)

variable {W}
theorem StageInClass.has_bot (h : W.StageInClass P) : W.Has P (W.bot : J → L.Sub ι) := ⟨le_rfl, fun j => (W.isSubbundlePair_bot_top₂ j).3, fun j => P.pow (h j).1⟩
theorem StageInClass.has_top (h : W.StageInClass P) : W.Has P (W.top : J → L.Sub ι) := ⟨fun j => (W.isSubbundlePair_bot_top₂ j).3, le_rfl, fun j => P.pow (h j).2⟩
theorem StageInClass.mono {Q} (h : W.StageInClass P) (l : P ≤ Q) : W.StageInClass Q := fun j => ⟨l (h j).1, l (h j).2⟩

theorem StageInClass.has_induced (h : W.StageInClass P) (x : ∀ j, P (X j)) : W.Has P (X ⊓ W.top ⊔ W.bot) :=
  ⟨le_sup_right, sup_le inf_le_right h.has_bot.le_top, fun j => P.sup (P.inf (x j) (h.has_top.mem j)) (h.has_bot.mem j)⟩

namespace Has
variable (x : W.Has P X) (y : W.Has P Y)
include x

theorem mono {Q} (l : P ≤ Q) : W.Has Q X := ⟨x.1, x.2, fun j => l (x.3 j)⟩

theorem map (h : W.StageInClass P) (f : Mat ι κ) : W.Has P fun j => (X j).map f ⊔ W.bot j :=
  ⟨fun _ => le_sup_right, fun j => sup_le (map_le_iff.2 ((x.2 j).trans (pow_le_comap _ f))) (W.isSubbundlePair_bot_top₂ j).3, fun j => P.sup (P.map (x.3 j)) (h.has_bot.3 j)⟩

theorem comap (h : W.StageInClass P) (f : Mat κ ι) : W.Has P fun j => (X j).comap f ⊓ W.top j :=
  ⟨fun j => le_inf ((pow_le_comap _ f).trans (comap_mono f (x.1 j))) (W.isSubbundlePair_bot_top₂ j).3, fun _ => inf_le_right, fun j => P.inf (P.comap (x.3 j)) (h.has_top.3 j)⟩

include y
theorem inf : W.Has P (X ⊓ Y) := ⟨le_inf x.1 y.1, inf_le_left.trans x.2, fun j => P.inf (x.3 j) (y.3 j)⟩
theorem sup : W.Has P (X ⊔ Y) := ⟨x.1.trans le_sup_left, sup_le x.2 y.2, fun j => P.sup (x.3 j) (y.3 j)⟩

end Has

variable [Fintype J] (W X Y)

protected def ht : ℝ := ∑ j, W.weight j * (ht (X j) - ht (W.bot j : L.Sub ι) - W.shift j * (rk (X j) - rk (W.bot j : L.Sub ι)))

protected def dist : ℝ := ∑ j, W.weight j * dist (X j) (Y j)

theorem dist_eq : W.dist X Y = W.exc X Y + W.exc Y X := by simp [Pieces.dist, Pieces.exc, dist_eq_excess_add_excess, mul_add, sum_add_distrib]
theorem dist_nonneg : 0 ≤ W.dist X Y := W.sum_nonneg (by simp)
@[simp] theorem dist_self : W.dist X X = 0 := by simp [Pieces.dist]
@[simp] theorem ht_bot : W.ht (W.bot : J → L.Sub ι) = 0 := by simp [Pieces.ht]

theorem dist_triangle (Z) : W.dist X Z ≤ W.dist X Y + W.dist Y Z := by
  simpa only [Pieces.dist, mul_add, sum_add_distrib] using W.sum_le fun j => _root_.dist_triangle (X j) (Y j) (Z j)

variable {X Y}

theorem exc_eq_zero_of_le₃ (l : X ≤ Y) : W.exc X Y = 0 := by simp [Pieces.exc, excess_eq_zero₂.2 (l _)]

theorem h0_sub_h1 (l : X ≤ Y) (w : ℝ) : W.h0 X Y w - W.h1 X Y w = W.ht X - W.ht Y + w * W.exc Y X := by
  simp only [Pieces.h0, Pieces.h1, Pieces.ht, Pieces.exc, mul_sum, ← sum_sub_distrib, ← sum_add_distrib, excess_of_ge₂ (l _)]
  exact sum_congr rfl fun j _ => by linear_combination W.weight j * GaussianFoundations.h0_sub_h1 (X j) (Y j) (W.shift j + w)

variable {W}

theorem Has.isSubbundlePair_apply_of_has (x : W.Has (P ⊓ Bdl) X) (y : W.Has (P ⊓ Bdl) Y) (l : X ≤ Y) (j) : IsSubbundlePair (X j) (Y j) := ⟨(x.3 j).2, (y.3 j).2, l j⟩
theorem StageInClass.in_inf_bundle (h : W.StageInClass P) : W.StageInClass (P ⊓ Bdl) := fun j => ⟨⟨(h j).1, (W.subq j).1⟩, (h j).2, (W.subq j).2⟩

theorem Has.h0_top_le (x : W.Has (P ⊓ Bdl) X) : 0 ≤ W.h0 X W.top 0 ∧ W.h0 X W.top 0 ≤ W.ht X + Nat.card ι * W.defect := by
  have s j : IsSubbundlePair (X j) (W.top j) := ⟨(x.3 j).2, (W.isSubbundlePair_bot_top₂ j).2, x.2 j⟩
  have a : W.h1 X W.top 0 ≤ W.h1 (W.bot : J → L.Sub ι) W.top 0 := W.sum_le fun j => h1_quot_le ⟨(W.isSubbundlePair_bot_top₂ j).1, (s j).1, x.1 j⟩ (s j) _
  have b : W.h0 (W.bot : J → L.Sub ι) W.top 0 ≤ Nat.card ι * W.defect := by
    grw [defect, ← show 0 ≤ W.h1 W.lo W.hi 0 from W.sum_nonneg fun j => h1_nonneg (W.subq j) _]
    simp [Pieces.h0, bot, top, (alike_pow ι (W.subq _)).h0_eq, mul_sum, mul_left_comm]
  exact ⟨W.sum_nonneg fun j => h0_nonneg (s j) _, by linarith [W.h0_sub_h1 x.2 0, W.h0_sub_h1 (x.1.trans x.2) 0, W.ht_bot (ι := ι)]⟩

theorem Has.exists_step (x : W.Has (On S ⊓ Bdl) X) (y : W.Has (On S ⊓ Bdl) Y) (l : X ≤ Y) (w : ℝ) :
    ∃ Z, W.Has (On S ⊓ Bdl) Z ∧ X ≤ Z ∧ Z ≤ Y ∧ W.h0 X Y w = W.ht X - W.ht Z + w * W.exc Z X := by
  have s := x.isSubbundlePair_apply_of_has y l
  let Z j := step (X j) (Y j) (-(W.shift j + w))
  have a : X ≤ Z := fun j => le_step (s j) _; have b : Z ≤ Y := fun j => step_le (s j) _
  refine ⟨Z, ⟨x.1.trans a, b.trans y.2, fun j => ⟨on_step (s j) (x.3 j).1 (y.3 j).1 _, bundle_step (s j) _⟩⟩, a, b, ?_⟩
  simp only [Pieces.h0, Pieces.ht, Pieces.exc, mul_sum, ← sum_sub_distrib, ← sum_add_distrib, excess_of_ge₂ (a _)]
  exact sum_congr rfl fun j _ => by rw [← neg_neg (_ + w), h0_step (s j)]; ring

theorem Has.tails (x : W.Has (On S ⊓ Bdl) X) (o : W.StageInClass (On S)) {b δ η : ℝ} (p : 0 ≤ b) (q : 0 ≤ η) (r : W.ht X + Nat.card ι * W.defect ≤ b * δ)
    (h : ∀ Z, W.Has (On S ⊓ Bdl) Z → W.dist Z X ≤ δ → W.ht X ≤ W.ht Z + η) :
    W.ht X ≤ b * W.exc X W.bot - W.h0 W.bot X b - W.h0 X W.top (-b) + 2 * η := by
  have key Z (z : W.Has (On S ⊓ Bdl) Z) : W.ht X ≤ W.ht Z + b * W.dist Z X + η := by
    obtain l | l := le_total (W.dist Z X) δ
    · nlinarith [h Z z l, W.dist_nonneg Z X]
    · nlinarith [z.h0_top_le.1, z.h0_top_le.2]
  obtain ⟨U, u, -, lu, eu⟩ := o.in_inf_bundle.has_bot.exists_step x x.1 b
  obtain ⟨V, v, lv, -, ev⟩ := x.exists_step o.in_inf_bundle.has_top x.2 (-b)
  have a := key U u; have a' := key V v
  rw [dist_eq, W.exc_eq_zero_of_le₃ lu] at a; rw [dist_eq, W.exc_eq_zero_of_le₃ lv] at a'
  rw [eu, ev, ← W.excess_add₂ u.1 lu, ht_bot]; linarith

end Pieces

theorem Chart.Fits.exists_cut [Fintype J] {τ : Chart L J} {K W ε} (h : τ.Fits K W ε) (ι : Type) [Finite ι] :
    ∃ D : L.Sub ι, ∀ {X}, W.Has (On τ.auxᶜ ⊓ Bdl) X → Bdl (τ.pull X ⊓ D) ∧ dist (τ.pull X ⊓ D) (τ.pull X) ≤ Nat.card ι * ε ∧
      ht (τ.pull X ⊓ D) ≤ W.ht X + Nat.card ι * (W.defect + ε * (1 + W.size)) ∧
      ∀ {Y} w, W.Has (On τ.auxᶜ ⊓ Bdl) Y → X ≤ Y → h0 (τ.pull X ⊓ D) (τ.pull Y ⊓ D) w ≤ W.h0 X Y w + ε * W.exc Y X := by
  obtain ⟨D, ⟨-, d⟩, t, r, u, k⟩ := h.exists_dom ι
  refine ⟨D, fun {X} x => ?_⟩
  obtain ⟨s, e⟩ := (k (fun j => (x.3 j).1) h.off_top x.1 x.2).2 0 d le_rfl fun j => ⟨(x.3 j).2, (W.isSubbundlePair_bot_top₂ j).2, x.2 j⟩
  rw [inf_eq_right.2 u] at s e
  refine ⟨s.1, ?_, ?_, fun w y l => ((k (fun j => (x.3 j).1) (fun j => (y.3 j).1) x.1 l).2 w d le_rfl (x.isSubbundlePair_apply_of_has y l)).2⟩
  · rw [dist_of_le inf_le_left, ← excess_eq_rank_sub_rank_inf₂]; exact (excess_mono₃ le_top le_rfl).trans r
  · nlinarith [le_h0 s d s.3 le_rfl 0, congr(ε * $((W.excess_add₂ x.1 x.2).trans W.excess_top_bot)), mul_nonneg h.nonneg (W.excess_nonneg₆ X W.bot), x.h0_top_le.2]

end GaussianFoundations.Points.Isotropic

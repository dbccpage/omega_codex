import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Heights

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat
open Lin.Sub
variable {L : Lin} [World L] {ι : Type} [Finite ι] {A B T X Y : L.Sub ι} {t : ℝ}

theorem h1_le_of_near (x : IsSubbundlePair B X) (x' : IsSubbundlePair X T) (y : IsSubbundlePair B Y) (l : Y ≤ T) (p : 0 ≤ t) (b : ℝ) :
    h1 B X b ≤ h1 B Y b + (h0 X T (-t + b) + h1 B X (t + b)) + t * dist X Y := h1_le x fun A a m n => by
  have i := Bdl.inf y.2 x.2
  have e : Y ⊓ X ⊓ A = Y ⊓ A := by rw [inf_assoc, inf_eq_right.2 n]
  have h₁ := le_h1 y (Bdl.inf y.2 a) (le_inf y.3 m) inf_le_left b
  have h₂ := le_h0 x' (Bdl.sup y.2 x.2) le_sup_right (sup_le l x'.3) (-t + b)
  have h₃ := le_h1 x (Bdl.sup i a) (m.trans le_sup_right) (sup_le inf_le_right n) (t + b)
  rw [dist_comm, dist_eq_rk]
  have d := e ▸ ht_sup_add_inf i a; have r := e ▸ rk_sup_add_inf (Y ⊓ X) A
  linear_combination h₁ + h₂ + h₃ + ht_sup_add_inf y.2 x.2 + d - b * r - b * rk_sup_add_inf Y X + t * rk_mono (le_sup_left : Y ⊓ X ≤ Y ⊓ X ⊔ A)

theorem h0_le_of_near (x : IsSubbundlePair B X) (x' : IsSubbundlePair X T) (y : IsSubbundlePair Y T) (l : B ≤ Y) (p : 0 ≤ t) (b : ℝ) :
    h0 X T b ≤ h0 Y T b + (h0 X T (-t + b) + h1 B X (t + b)) + t * dist X Y := h0_le x' fun A a m n => by
  have i := Bdl.sup y.1 x.2
  have e : Y ⊔ X ⊔ A = Y ⊔ A := by rw [sup_assoc, sup_eq_right.2 m]
  have h₁ := le_h0 y (Bdl.sup y.1 a) le_sup_left (sup_le y.3 n) b
  have h₂ := le_h1 x (Bdl.inf y.1 x.2) (le_inf l x.3) inf_le_right (t + b)
  have h₃ := le_h0 x' (Bdl.inf i a) (le_inf le_sup_right m) (inf_le_right.trans n) (-t + b)
  rw [dist_comm, dist_eq_rk]
  have d := e ▸ ht_sup_add_inf i a; have r := e ▸ rk_sup_add_inf (Y ⊔ X) A
  linear_combination h₁ + h₂ + h₃ + ht_sup_add_inf y.1 x.2 + d - b * r - b * rk_sup_add_inf Y X + t * rk_mono (inf_le_left : (Y ⊔ X) ⊓ A ≤ Y ⊔ X)

theorem excess_inf_sup_inf_eq (H X Y : L.Sub ι) : exc H (H ⊓ X ⊔ H ⊓ Y) = rk H - rk (H ⊓ X) - rk (H ⊓ Y) + rk (H ⊓ (X ⊓ Y)) := by
  rw [excess_of_ge₂ (by simp), inf_inf_distrib_left]; linarith [rk_sup_add_inf (H ⊓ X) (H ⊓ Y)]

theorem excess_inf_sup_inf_le (H T X Y : L.Sub ι) : exc (H ⊓ T) (H ⊓ T ⊓ X ⊔ H ⊓ T ⊓ Y) ≤
    rk H - rk (H ⊓ X) - rk (H ⊓ Y) + rk (H ⊓ (X ⊓ Y)) + exc (H ⊓ X) (T ⊓ X) + exc (H ⊓ Y) (T ⊓ Y) := by
  rw [excess_inf_sup_inf_eq, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, ← inf_inf_distrib_right, ← inf_inf_distrib_right]
  linarith [rk_mono (inf_le_left : H ⊓ T ≤ H), rk_mono (inf_le_inf_right (X ⊓ Y) (inf_le_left : H ⊓ T ≤ H))]

variable [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] {U : Type} [AddCommGroup U] [Module ℝ U] [ShiftRightModule c.spectrum U]

structure Piece.Inside (P : Piece c U) (x : U) (P₀ : Piece c U) (x₀ : U) (Q : L.Sub Unit) (ν : ℝ) (e : PartialRankEmbedding P.vars.Mov L) : Prop where
  lo : e P.lo = P₀.ev x₀ P₀.lo ⊓ Q
  hi : e P.hi = P₀.ev x₀ P₀.hi ⊓ Q
  subq {ι : Type} [Finite ι] {X Y : L.Sub ι} : P.Fin X → P.Fin Y → X ≤ Y → IsSubbundlePair (e X) (e Y)
  h0_eq {ι : Type} [Finite ι] {X Y : L.Sub ι} : P.Fin X → P.Fin Y → X ≤ Y → ∀ t, P.h0 x X Y t = h0 (e X) (e Y) (P₀.shift x₀ + ν + t)
  h1_eq {ι : Type} [Finite ι] {X Y : L.Sub ι} : P.Fin X → P.Fin Y → X ≤ Y → ∀ t, P.h1 x X Y t = h1 (e X) (e Y) (P₀.shift x₀ + ν + t)

namespace Piece.Inside
variable [c.spectrum.Growth] {P P₀ P₁ P₂ : Piece c U} {x x₀ x₁ x₂ : U} {Q Q₁ Q₂ : L.Sub Unit} {ν ν₁ ν₂ : ℝ} {e : PartialRankEmbedding P.vars.Mov L}
  {e₁ : PartialRankEmbedding P₁.vars.Mov L} {e₂ : PartialRankEmbedding P₂.vars.Mov L} {C S S₁ S₂ X₁ X₂ : L.Sub ι}

section
variable (h : P.Inside x P₀ x₀ Q ν e)
include h

theorem bot : e (P.bot : L.Sub ι) = P₀.ev x₀ P₀.bot ⊓ Q.pow ι := by rw [e.map_pow P.fin_lo.moving_of_has, h.lo, pow_inf, PHom.map_pow _ P₀.fin_lo.moving_of_has]
theorem top : e (P.top : L.Sub ι) = P₀.ev x₀ P₀.top ⊓ Q.pow ι := by rw [e.map_pow P.fin_hi.moving_of_has, h.hi, pow_inf, PHom.map_pow _ P₀.fin_hi.moving_of_has]

theorem le_top (f : P.Has X) : e X ≤ P₀.ev x₀ P₀.top := (e.mono f.moving_of_has P.has_top.moving_of_has f.le_top).trans (h.top.trans_le inf_le_left)

theorem saturate (a : Bdl A) (l : e P.bot ≤ A) (l' : A ≤ e P.top) : rk (A ⊔ P₀.ev x₀ P₀.bot) - rk (P₀.bot : L.Sub ι) = rk A - rk (P.bot : L.Sub ι) ∧
    ht (A ⊔ P₀.ev x₀ P₀.bot) - ht (P₀.ev x₀ (P₀.bot : L.Sub ι)) ≤ ht A - ht (e (P.bot : L.Sub ι)) := by
  have i : A ⊓ P₀.ev x₀ P₀.bot = e P.bot := by rw [h.bot] at l ⊢; rw [h.top] at l'; order
  have r := GaussianFoundations.rk_sup_add_inf A (P₀.ev x₀ P₀.bot); have d := GaussianFoundations.ht_sup_add_inf a (P₀.fin_bot.bundle_stage_eval x₀)
  rw [i] at r d; rw [e.rk_eq P.has_bot.moving_of_has, P₀.has_bot.rk_ev] at r
  constructor <;> linarith

end

variable (h₁ : P₁.Inside x₁ P₀ x₀ Q₁ ν₁ e₁) (h₂ : P₂.Inside x₂ P₀ x₀ Q₂ ν₂ e₂) (f₁ : P₁.Fin X₁) (f₂ : P₂.Fin X₂) (s₁ : P₁.vars.Mov S₁) (s₂ : P₂.vars.Mov S₂)
include h₁ h₂ f₁ f₂ s₁ s₂

theorem h1_le (f : P₀.Fin X) (s : P₀.vars.Mov S) (c₀ : P₀.ev x₀ S = C ⊔ P₀.ev x₀ P₀.bot) (c₁ : e₁ S₁ = C ⊓ Q₁.pow ι ⊔ e₁ P₁.bot)
    (c₂ : e₂ S₂ = C ⊓ Q₂.pow ι ⊔ e₂ P₂.bot) (t b : ℝ) : P₀.h1 x₀ P₀.bot X b ≤ P₁.h1 x₁ P₁.bot X₁ (b - ν₁) + P₂.h1 x₂ P₂.bot X₂ (b - ν₂) + P₀.price x₀ X t +
      (|t| + |b|) * (dist X S + dist X₁ S₁ + dist X₂ S₂ + exc C (C ⊓ Q₁.pow ι ⊔ C ⊓ Q₂.pow ι)) := by
  have q₁ := h₁.subq P₁.fin_bot f₁ f₁.bot_le; have q₂ := h₂.subq P₂.fin_bot f₂ f₂.bot_le
  have q : IsSubbundlePair (e₁ P₁.bot ⊔ e₂ P₂.bot) (e₁ X₁ ⊔ e₂ X₂) := ⟨Bdl.sup q₁.1 q₂.1, Bdl.sup q₁.2 q₂.2, sup_le_sup q₁.3 q₂.3⟩
  have lo := P₀.fin_bot.isSubbundlePair_ev_of_le f f.bot_le x₀; have hi := f.isSubbundlePair_ev_of_le P₀.fin_top f.le_top x₀
  have le : e₁ P₁.bot ⊔ e₂ P₂.bot ≤ P₀.ev x₀ (P₀.bot : L.Sub ι) := by simp only [h₁.bot, h₂.bot, sup_le_iff, inf_le_left, and_self]
  have sum := (h1_sup_le q lo.1 (P₀.shift x₀ + b)).trans (h1_sup_sup q₁ q₂ _)
  rw [sup_eq_right.2 le] at sum
  have d : dist (P₀.ev x₀ X) (e₁ X₁ ⊔ e₂ X₂ ⊔ P₀.ev x₀ P₀.bot) ≤ dist X S + dist X₁ S₁ + dist X₂ S₂ + exc C (C ⊓ Q₁.pow ι ⊔ C ⊓ Q₂.pow ι) := by
    have a := dist_sup_sup (C ⊓ Q₁.pow ι ⊔ C ⊓ Q₂.pow ι) (P₀.ev x₀ P₀.bot) C (P₀.ev x₀ P₀.bot)
    have k := dist_sup_sup (e₁ X₁ ⊔ e₂ X₂) (P₀.ev x₀ P₀.bot) (e₁ S₁ ⊔ e₂ S₂) (P₀.ev x₀ P₀.bot)
    have k' := dist_sup_sup (e₁ X₁) (e₂ X₂) (e₁ S₁) (e₂ S₂)
    rw [show e₁ S₁ ⊔ e₂ S₂ ⊔ P₀.ev x₀ P₀.bot = C ⊓ Q₁.pow ι ⊔ C ⊓ Q₂.pow ι ⊔ P₀.ev x₀ P₀.bot by
      rw [c₁, c₂, sup_sup_sup_comm, sup_assoc, sup_eq_right.2 le], dist_self] at k
    rw [e₁.dist_eq f₁.moving_of_has s₁, e₂.dist_eq f₂.moving_of_has s₂] at k'
    rw [← c₀, dist_self, dist_of_le (b := C) (by simp)] at a
    rw [excess_of_ge₂ (by simp), ← (P₀.ev x₀).dist_eq f.moving_of_has s]
    linarith [dist_triangle_right (P₀.ev x₀ X) (e₁ X₁ ⊔ e₂ X₂ ⊔ P₀.ev x₀ P₀.bot) (P₀.ev x₀ S),
      dist_triangle (e₁ X₁ ⊔ e₂ X₂ ⊔ P₀.ev x₀ P₀.bot) (C ⊓ Q₁.pow ι ⊔ C ⊓ Q₂.pow ι ⊔ P₀.ev x₀ P₀.bot) (P₀.ev x₀ S)]
  rw [h₁.h1_eq P₁.fin_bot f₁ f₁.bot_le, h₂.h1_eq P₂.fin_bot f₂ f₂.bot_le, add_add_sub_cancel, add_add_sub_cancel, price, P₀.h0_eq, P₀.h1_eq, P₀.h1_eq]
  refine (h1_le_of_near lo hi ⟨lo.1, Bdl.sup q.2 lo.1, le_sup_right⟩ (sup_le (sup_le (h₁.le_top f₁.1) (h₂.le_top f₂.1)) (lo.3.trans hi.3))
    (t := |t| + |b|) (by positivity) _).trans (add_le_add_three sum (add_le_add (GaussianFoundations.h0_mono hi ?_) (GaussianFoundations.h1_anti lo ?_)) (by gcongr)) <;>
    linarith [le_abs_self t, le_abs_self b, neg_abs_le b]

theorem h0_le (h : P.Inside x P₀ x₀ (Q₁ ⊓ Q₂) (ν₁ + ν₂) e) (f : P.Fin X) (s : P.vars.Mov S) (c₀ : e S = A ⊓ (Q₁ ⊓ Q₂).pow ι ⊔ C ⊓ (Q₁ ⊓ Q₂).pow ι)
    (c₁ : e₁ S₁ = A ⊓ Q₁.pow ι ⊔ C ⊓ Q₁.pow ι) (c₂ : e₂ S₂ = A ⊓ Q₂.pow ι ⊔ C ⊓ Q₂.pow ι) (t b : ℝ) :
    P.h0 x X P.top b ≤ P₁.h0 x₁ X₁ P₁.top (b + ν₂) + P₂.h0 x₂ X₂ P₂.top (b + ν₁) + P.price x X t + (|t| + |b|) * (dist X S + dist X₁ S₁ + dist X₂ S₂ +
      (rk S₁ + rk S₂ - rk S - rk (A ⊔ C) + exc A (A ⊓ Q₁.pow ι ⊔ A ⊓ Q₂.pow ι)) + exc C (C ⊓ Q₁.pow ι ⊔ C ⊓ Q₂.pow ι)) := by
  have q₁ := h₁.subq f₁ P₁.fin_top f₁.le_top; have q₂ := h₂.subq f₂ P₂.fin_top f₂.le_top
  have lo := h.subq P.fin_bot f f.bot_le; have hi := h.subq f P.fin_top f.le_top
  have top : e₁ P₁.top ⊓ e₂ P₂.top = e (P.top : L.Sub ι) := by rw [h₁.top, h₂.top, h.top, pow_inf, ← inf_inf_distrib_left]
  have bot : e₁ P₁.bot ⊓ e₂ P₂.bot = e (P.bot : L.Sub ι) := by rw [h₁.bot, h₂.bot, h.bot, pow_inf, ← inf_inf_distrib_left]
  have sum := h0_inf_inf q₁ q₂ (P₀.shift x₀ + (ν₁ + ν₂) + b)
  rw [top] at sum
  have d : dist (e X) (e₁ X₁ ⊓ e₂ X₂) ≤ dist X S + dist X₁ S₁ + dist X₂ S₂ +
      (rk S₁ + rk S₂ - rk S - rk (A ⊔ C) + exc A (A ⊓ Q₁.pow ι ⊔ A ⊓ Q₂.pow ι)) + exc C (C ⊓ Q₁.pow ι ⊔ C ⊓ Q₂.pow ι) := by
    have a := dist_of_le (show e S ≤ e₁ S₁ ⊓ e₂ S₂ by rw [c₀, c₁, c₂, pow_inf]; refine le_inf ?_ ?_ <;> gcongr <;> simp)
    have k := dist_inf_inf (e₁ X₁) (e₂ X₂) (e₁ S₁) (e₂ S₂)
    have r := GaussianFoundations.rk_sup_add_inf (e₁ S₁) (e₂ S₂)
    have u := excess_sup_sup A C (A ⊓ Q₁.pow ι ⊔ A ⊓ Q₂.pow ι) (C ⊓ Q₁.pow ι ⊔ C ⊓ Q₂.pow ι)
    rw [sup_sup_sup_comm, ← c₁, ← c₂] at u
    rw [e₁.dist_eq f₁.moving_of_has s₁, e₂.dist_eq f₂.moving_of_has s₂] at k
    linarith [e.dist_eq f.moving_of_has s, e.rk_eq s, e₁.rk_eq s₁, e₂.rk_eq s₂, rk_le_rk_add_excess (A ⊔ C) (e₁ S₁ ⊔ e₂ S₂),
      dist_triangle_right (e X) (e₁ X₁ ⊓ e₂ X₂) (e S), dist_triangle_right (e₁ X₁ ⊓ e₂ X₂) (e S) (e₁ S₁ ⊓ e₂ S₂)]
  rw [h₁.h0_eq f₁ P₁.fin_top f₁.le_top, h₂.h0_eq f₂ P₂.fin_top f₂.le_top, price, h.h0_eq f P.fin_top f.le_top, h.h0_eq f P.fin_top f.le_top,
    h.h1_eq P.fin_bot f f.bot_le]
  refine (h0_le_of_near lo hi ⟨Bdl.inf q₁.1 q₂.1, hi.2, (inf_le_inf q₁.3 q₂.3).trans top.le⟩
    (bot.ge.trans (inf_le_inf (e₁.mono P₁.has_bot.moving_of_has f₁.moving_of_has f₁.bot_le) (e₂.mono P₂.has_bot.moving_of_has f₂.moving_of_has f₂.bot_le))) (t := |t| + |b|) (by positivity) _).trans
    (add_le_add_three (sum.trans_eq (by congr 2 <;> ring)) (add_le_add (GaussianFoundations.h0_mono hi ?_) (GaussianFoundations.h1_anti lo ?_)) (by gcongr)) <;>
    linarith [le_abs_self t, le_abs_self b, neg_abs_le b]

end Piece.Inside
end GaussianFoundations.Points.Construction.Flat

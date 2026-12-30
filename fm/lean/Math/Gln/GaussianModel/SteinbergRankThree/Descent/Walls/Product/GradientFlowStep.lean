import Gln.GaussianModel.Foundations.Motives.FlagGeometry.FiniteFlagDensity
import Gln.GaussianModel.Foundations.Motives.FlagGeometry.TensorFactors
import Gln.GaussianModel.Foundations.Nullstellensatz.Shadow.Defs
import Gln.GaussianModel.Foundations.Slopes.TensorSlopes02

noncomputable section
namespace SteinbergRankThree.Descent.Product
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Nullstellensatz GaussianFoundations.Nullstellensatz.Shadow Filter Topology

variable {L : Lin} [World L] {R : Set Site} {x p v w a : GaussianFoundations.Flag (L.Sub Unit)} {X Z B : L.Sub Unit} {τ δ s t C : ℝ}

def total (x : GaussianFoundations.Flag (L.Sub Unit)) : ℝ := x.height.toReal

theorem total_nonneg (x : GaussianFoundations.Flag (L.Sub Unit)) : 0 ≤ total x := ENNReal.toReal_nonneg

def tilted (τ : ℝ) (x : GaussianFoundations.Flag (L.Sub Unit)) (X : L.Sub Unit) : ℝ := x.meanOn X - τ * ht X

theorem tilted_add_le (h : 0 ≤ τ) (x) (b : Bdl X) (z : Bdl Z) : tilted τ x X + tilted τ x Z ≤ tilted τ x (X ⊔ Z) + tilted τ x (X ⊓ Z) := by
  unfold tilted; linear_combination meanOn_add_le x X Z + τ * ht_sup_add_inf b z

structure Best (τ : ℝ) (x : GaussianFoundations.Flag (L.Sub Unit)) (t : ℝ) (X : L.Sub Unit) : Prop where
  pos : 0 < τ
  bdl : Bdl X
  le {Z : L.Sub Unit} : Bdl Z → tilted τ x Z - t * rk Z ≤ tilted τ x X - t * rk X

theorem exists_best (h : 0 < τ) (o : x.In (On R ·)) (t) : ∃ X, Best τ x t X ∧ On R X := by
  let S : HarderNarasimhanLattice (fun X : L.Sub Unit => Bdl X) rk (tilted τ x) := .ofRank (fun a b => ⟨Bdl.sup a b, Bdl.inf a b, tilted_add_le h.le x a b⟩)
    ⟨‖x‖ * √(rk (⊤ : L.Sub Unit)), fun X b => (sub_le_self _ (mul_nonneg h.le (ht_nonneg b))).trans
      ((le_of_abs_le (x.abs_meanOn_le X)).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (rk_le_top X)) x.norm_nonneg))⟩
  have : S.IsComplete := S.isComplete_of_closed fun c => by
    refine isSeqClosed_iff_isClosed.1 fun Z X z t => ?_
    have k (X) : c ≤ tilted τ x X ↔ ht X ≤ (x.meanOn X - c) / τ := by rw [le_div_iff₀' h, tilted, le_sub_comm]
    simp only [Set.mem_ofPred, k] at z ⊢
    exact bdl_and_height_le_of_tendsto t (((x.continuous_meanOn.tendsto X).comp t).sub_const c |>.div_const τ) (.of_forall z)
  have q : IsSubbundlePair (⊥ : L.Sub Unit) ⊤ := isSubbundlePair_bot Bdl.top
  obtain ⟨T, l, c, o⟩ := exists_countable o
  have b := S.step_mem q t
  refine ⟨S.step ⊥ ⊤ t, ⟨h, b, fun z => by linarith [S.le_h0 q z bot_le le_top (-t), S.h0_step q t]⟩, T, l, c, fun g f => ?_⟩
  refine eq_of_le_of_rk_le (S.le_step_of_max q ((subbundle_perm_iff g).2 b) bot_le le_top ((S.h0_step q t).trans_le ?_)) (by simp)
  simp [tilted, meanOn_perm o f, ht_perm g b]

namespace Best
variable (h : Best τ x t X)
include h

theorem inf (z : Bdl Z) : tilted τ x Z - tilted τ x (Z ⊓ X) ≤ t * (rk Z - rk (Z ⊓ X)) := by
  linear_combination h.le (Bdl.sup z h.bdl) + tilted_add_le h.pos.le x z h.bdl + t * rk_sup_add_inf Z X

theorem sup (z : Bdl Z) : t * (rk (Z ⊔ X) - rk Z) ≤ tilted τ x (Z ⊔ X) - tilted τ x Z := by
  linear_combination h.le (Bdl.inf z h.bdl) + tilted_add_le h.pos.le x z h.bdl + t * rk_sup_add_inf Z X

theorem anti (k : Best τ x s Z) (l : s < t) : X ≤ Z :=
  inf_eq_left.1 (eq_of_le_of_rk_le inf_le_left (by nlinarith [k.inf h.bdl, h.le (Bdl.inf h.bdl k.bdl)]))

variable (b : Bdl B) (lip : ∀ Z, Bdl Z → τ * (ht B - ht Z) ≤ C * dist Z B)
include b lip

theorem le_of (k : ∀ u > s, x u ≤ B) (l : s + C < t) : X ≤ B := by
  have a := lip _ (Bdl.sup h.bdl b)
  have c := h.le (Bdl.inf h.bdl b)
  rw [dist_comm, GaussianFoundations.dist_of_le le_sup_right] at a
  refine inf_eq_left.1 (eq_of_le_of_rk_le inf_le_left (le_of_mul_le_mul_left ?_ (sub_pos.2 l)))
  unfold tilted at c
  linear_combination a + c + mul_le_mul_of_nonneg_left (ht_sup_add_inf h.bdl b) h.pos.le + C * rk_sup_add_inf X B +
    meanOn_sub_le_mul (y := x) (inf_le_left : X ⊓ B ≤ X) fun u g => le_inf inf_le_right (inf_le_of_left_le (k u g))

theorem ge_of (k : B ≤ x s) (l : t + C < s) : B ≤ X := by
  have c := h.inf b
  have a := lip _ (Bdl.inf h.bdl b)
  rw [GaussianFoundations.dist_of_le inf_le_right, inf_comm] at a
  refine inf_eq_left.1 (eq_of_le_of_rk_le inf_le_left (le_of_mul_le_mul_left ?_ (sub_pos.2 l)))
  unfold tilted at c
  linear_combination a + c + le_meanOn_sub (inf_le_left : B ⊓ X ≤ B) k

end Best

structure Next (R : Set Site) (τ δ : ℝ) (x p : GaussianFoundations.Flag (L.Sub Unit)) : Prop where
  pos : 0 < δ
  simple : p.Simple
  on : p.In (On R ·)
  grid (t : ℝ) : p t = p (⌈t / δ⌉ * δ)
  best (n : ℤ) : Best τ x (n * δ) (p (n * δ))

theorem exists_next (h : 0 < τ) (d : 0 < δ) (o : x.In (On R ·)) (f : x.IsFinite) : ∃ p, Next R τ δ x p := by
  choose X b o using fun n : ℤ => exists_best h o (n * δ)
  obtain ⟨s, top⟩ := f.exists_top
  obtain ⟨t, bot⟩ := f.exists_bot
  obtain ⟨m, l⟩ := exists_int_lt (s / δ)
  obtain ⟨n, g⟩ := exists_int_gt (t / δ)
  have z (Z : L.Sub Unit) (z : Bdl Z) := mul_nonneg h.le (ht_nonneg z)
  obtain ⟨p, f, e⟩ := exists_stairs (X := X) (antitone_int_of_succ_le fun n => (b _).anti (b n) (by gcongr; omega))
    (top_unique ((b m).ge_of (C := 0) Bdl.top (by simpa using z) top.ge (by simpa [lt_div_iff₀ d] using l)))
    (bot_unique ((b n).le_of (C := 0) (s := t) Bdl.bot (by simpa using z) (fun u g => bot ▸ x.step_le g.le) (by simpa [div_lt_iff₀ d] using g))) d
  exact ⟨p, d, f.simple fun t => e t ▸ (b _).bdl, fun t => e t ▸ o _, by simp [e, d.ne'], by simpa [e, d.ne'] using b⟩

theorem exists_lipschitz (f : x.IsFinite) : ∃ C, ∀ X Z, x.meanOn X - x.meanOn Z ≤ C * dist X Z := by
  obtain ⟨s, top⟩ := f.exists_top
  obtain ⟨t, bot⟩ := f.exists_bot
  refine ⟨max t (-s), fun X Z => ?_⟩
  have a := meanOn_sub_le_mul (y := x) (s := max t (-s)) (inf_le_left : X ⊓ Z ≤ X) fun u g =>
    inf_le_of_left_le ((x.step_le (le_of_max_le_left g.le)).trans (bot.trans_le bot_le))
  have b := le_meanOn_sub (y := x) (s := -max t (-s)) (inf_le_right : X ⊓ Z ≤ Z) (le_top.trans (top.ge.trans (x.step_le (neg_le.1 (le_max_right ..)))))
  rw [dist_eq_rk]; linear_combination a + b - max t (-s) * rk_sup_add_inf X Z

namespace Next
variable (h : Next R τ δ x p)
include h

theorem gap (n : ℤ) (l : n * δ < t) : p t ≤ p ((n + 1) * δ) :=
  (h.grid t).trans_le (p.step_le (mul_le_mul_of_nonneg_right (mod_cast Int.lt_ceil.2 ((lt_div_iff₀ h.pos).2 l)) h.pos.le))

theorem succ_le (n : ℝ) : p ((n + 1) * δ) ≤ p (n * δ) := p.step_le (by linarith [h.pos])

theorem best_succ (n : ℤ) : Best τ x ((n + 1) * δ) (p ((n + 1) * δ)) := by simpa using h.best (n + 1)

theorem step_le (z : Bdl Z) (t) : tilted τ x Z - p.meanOn Z - (tilted τ x (p t) - p.meanOn (p t)) ≤ δ * dist Z (p t) := by
  have d := h.pos
  let f X := tilted τ x X - p.meanOn X
  have a : Monotone fun n : ℤ => f (Z ⊓ p (n * δ)) - δ * rk (Z ⊓ p (n * δ)) := monotone_int_of_le_succ fun n => by
    have a := (h.best_succ n).inf (Bdl.inf z (h.best n).bdl)
    rw [inf_assoc, inf_eq_right.2 (h.succ_le n)] at a
    simp only [f]; push_cast
    linarith [le_meanOn_sub (y := p) (s := n * δ) (inf_le_inf_left Z (h.succ_le n)) inf_le_right]
  have b {U} (u : Bdl U) : Antitone fun n : ℤ => f (U ⊔ p (n * δ)) := antitone_int_of_succ_le fun n => by
    have a := (h.best n).sup (Bdl.sup u (h.best_succ n).bdl)
    rw [sup_assoc, sup_eq_right.2 (h.succ_le n)] at a
    simp only [f]; push_cast
    linarith [meanOn_sub_le_mul (y := p) (s := n * δ) (sup_le_sup_left (h.succ_le n) U) fun u g => inf_le_of_left_le (le_sup_of_le_right (h.gap n g))]
  obtain ⟨r, top⟩ := h.simple.isFinite.exists_top
  obtain ⟨s, bot⟩ := h.simple.isFinite.exists_bot
  have a := @a ⌈min r t / δ⌉ ⌈t / δ⌉ (by gcongr; simp)
  have b := @b _ (Bdl.inf z (h.simple.bdl t)) ⌈t / δ⌉ ⌈max s t / δ⌉ (by gcongr; simp)
  simp only [← h.grid, top_unique (top ▸ p.step_le (min_le_left r t)), bot_unique (bot ▸ p.step_le (le_max_left s t)), inf_top_eq, sup_bot_eq,
    sup_of_le_right (inf_le_right : Z ⊓ p t ≤ p t), f] at a b
  linear_combination a + b + δ * ((excess_eq_rank_sub_rank_inf₂ ..).ge.trans (excess_le_dist₂ Z (p t)))

theorem le (k : w.Simple) (f : v.Simple) (m : ∀ t, ∃ s, v t = p s) :
    τ * (total v - total w) + pair x w - pair x v - pair p w + pair p v ≤ δ * d2 w v := by
  have i {w : GaussianFoundations.Flag (L.Sub Unit)} (k : w.Simple) := ((integrates_pair x w).sub (integrates_pair p w)).sub ((integrates_ht k.height_ne_top).mul τ)
  have a := ((i k).sub (i f)).le ((integrates_dist w v).mul δ) fun t => by
    obtain ⟨s, e⟩ := m t
    have := h.step_le (k.bdl t) s
    rw [← e, tilted, tilted] at this; linarith
  have d := h.pos
  have l : dist w v ≤ d2 w v := by simpa using dist_le_d2 w v
  unfold total; linear_combination a + δ * l

theorem eventually (f : x.IsFinite) : ∀ᶠ M : ℕ in atTop, ∀ a, Next R τ δ ((2 * M : ℝ) • p) a → ∀ n : ℤ, a ((2 * M * n - M : ℤ) * δ) = p (n * δ) := by
  obtain ⟨C, c⟩ := exists_lipschitz f
  obtain ⟨D, d⟩ := exists_lipschitz h.simple.isFinite
  have lip (t Z) (z : Bdl Z) : τ * (ht (p t) - ht Z) ≤ (C + D + δ) * dist Z (p t) := by
    have := h.step_le z t
    unfold tilted at this; linarith [dist_comm (p t) Z ▸ c (p t) Z, d Z (p t)]
  filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const h.pos).eventually_gt_atTop (C + D + δ), eventually_gt_atTop 0] with M l m a k n
  have m : (0 : ℝ) < 2 * M := by positivity
  refine le_antisymm ((k.best _).le_of (s := 2 * M * ((n - 1) * δ)) (h.simple.bdl _) (lip _) (fun u g => ?_) (by push_cast; linarith))
    ((k.best _).ge_of (s := 2 * M * (n * δ)) (h.simple.bdl _) (lip _) ?_ (by push_cast; linarith)) <;> rw [Flag.smul_apply _ m]
  · simpa using h.gap (n - 1) (t := u / (2 * M)) (by simpa [lt_div_iff₀' m])
  · rw [mul_div_cancel_left₀ _ m.ne']

end Next
end SteinbergRankThree.Descent.Product

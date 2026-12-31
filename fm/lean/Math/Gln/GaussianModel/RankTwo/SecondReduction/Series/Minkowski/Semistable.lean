import Gln.GaussianModel.Foundations.LargeExtensions.Splitting.Twist
import Gln.GaussianModel.Foundations.Limit.TiltedDegreeBounds

noncomputable section
namespace RankTwoForms.Integers.Minkowski
open GaussianFoundations GaussianFoundations.Limit GaussianFoundations.Splitting Lin.Sub

variable {L : Lin} [World L] {ι κ : Type} [Finite ι] [Finite κ] {X X' R R' : L.Sub ι} {Y : L.Sub κ} {T T' : L.Sub Unit} {x y : ℝ}

structure Semistable (x : ℝ) (X : L.Sub ι) : Prop where
  bdl : Bdl X
  ht_le : ht X ≤ x * rk X
  slopes : SlopesLe 0 ⊥ X (-x)

theorem semistable_neutral (n : Neutral X) : Semistable 0 X := ⟨n.1, by simp [n.2], by simpa using slopesLe_bot X⟩

namespace Semistable
variable (h : Semistable x X)
include h

theorem subquotient_bot : IsSubbundlePair ⊥ X := ⟨Bdl.bot, h.bdl, bot_le⟩
theorem le_ht (b : Bdl X') (l : X' ≤ X) : x * rk X' ≤ ht X' := by simpa [rk_bot] using h.slopes X' b bot_le l
theorem ht_eq : ht X = x * rk X := h.ht_le.antisymm (h.le_ht h.bdl le_rfl)

theorem alike {c : ℝ} (k : Alike ⊥ X ⊥ Y c) (b : Bdl Y) (r : rk Y = c * rk X) : Semistable x Y :=
  ⟨b, by have := k.ht_eq; simp only [ht_bot, h.ht_eq] at this; rw [r]; linarith, k.le h.slopes⟩

protected theorem perm (g) : Semistable x (perm g X) := h.alike (c := 1) (by simpa using alike_perm g h.subquotient_bot) (by simpa using h.bdl) (by simp)

protected theorem prod (k : Semistable x Y) : Semistable x (X.prod Y) := by
  refine ⟨Bdl.prod h.bdl k.bdl, by simp [ht_prod h.bdl k.bdl, h.ht_eq, k.ht_eq, mul_add], (slopesLe_iff ⟨Bdl.bot, Bdl.prod h.bdl k.bdl, bot_le⟩).2 ?_⟩
  simpa [h.slopes.h0_eq h.subquotient_bot, k.slopes.h0_eq k.subquotient_bot] using (h0_prod h.subquotient_bot k.subquotient_bot x).le

omit h

protected theorem inf (h : Semistable x T) (k : Semistable y T') (i : Indep T T') : Semistable (x + y) (T ⊓ T') :=
  ⟨Bdl.inf h.bdl k.bdl, by rw [i.ht_inf h.bdl k.bdl, i.rk_inf, h.ht_eq, k.ht_eq]; linarith, neg_add x y ▸ (adds_sub_sub h.bdl k.bdl i).le h.slopes k.slopes⟩

theorem bound (h : Semistable y T) (c4 : C4 L) {A D w a m} (k : Bound D w a R' R m) (p : 0 ≤ a) (r' : On A R') (r : On A R) (o : On Aᶜ T) (b : Bdl X)
    (l : X ≤ T.pow ι) : deg D X + (y + w) * rk X ≤ rk T * m + a * (exc X (R ⊓ T.pow ι) + exc (R' ⊓ T.pow ι) X) := by
  lift a to NNReal using p
  let t : Tilt (L.Sub ι) := .cons a R (.cons a R' .nil)
  have u : (t.hn D).h0 ⊥ ⊤ (-y + (y + w - a)) ≤ m + a * rk R' := HarderNarasimhanLattice.h0_le _ ⟨Bdl.bot, Bdl.top, bot_le⟩ fun Z z _ _ => by
    have := k Z z; rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, inf_comm R'] at this; simp [t, Tilt.deg, rk_bot]; linarith
  have s := (c4 D 0 (t := t) (t' := .nil) ⟨r, r', ⟨⟩⟩ ⟨⟩ (On _).bot (On _).top (On _).bot o ⟨Bdl.bot, Bdl.top, bot_le⟩ h.subquotient_bot).symm
  have n : (Tilt.nil.hn 0).h0 ⊥ T y = 0 := by simpa [h0, HarderNarasimhanLattice.h0, Tilt.deg] using h.slopes.h0_eq h.subquotient_bot (w := y) (by simp)
  have v := (HarderNarasimhanLattice.le_h0 _ s.pair (Bdl.left (κ := Unit) b) (by simp) (le_inf (by simp) fun _ m => mem_right.2 fun i => mem_pow.1 (l (mem_left.1 m ())) i) _).trans
    (s.h0_le_add (-y) (y + w - a))
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, show X ⊓ (R ⊓ T.pow ι) = X ⊓ R by order, show R' ⊓ T.pow ι ⊓ X = X ⊓ R' by order, rk_inf_pow (On.indep_compl r' o)]
  generalize (t.hn D).h0 ⊥ ⊤ _ = c at u v
  simp [t, n, Tilt.deg, Tilt.tens, ← left_inf, deg, ht_left b, vol_left, vol_bot, rk_bot] at v ⊢
  linarith [mul_le_mul_of_nonneg_left u (rk_nonneg T)]

end Semistable
end RankTwoForms.Integers.Minkowski

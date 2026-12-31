import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.ChainInFibre
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Variance
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.SmoothedSubsheaves

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat
open Lin.Sub MeasureTheory Finset
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.spectrum.Growth] {U I ι κ : Type} [AddCommGroup U]
  [Module ℝ U] [ShiftRightModule c.spectrum U] [Finite ι] [Finite κ] [FiniteDimensional ℝ U] {V : Type} [AddCommGroup V] [Module ℝ V]
  [ShiftRightModule c.spectrum V] [FiniteDimensional ℝ V]

namespace Piece
variable (P : Piece c U) (X : L.Sub ι) (b : Bool)

def lower : L.Sub ι := bif b then X else P.bot
def upper : L.Sub ι := bif b then P.top else X
def share : ℝ := rk (P.upper X b) - rk (P.lower X b)

def dev : Form U := (P.share X b)⁻¹ • (P.htForm (P.lower X b) - P.htForm (P.upper X b))

theorem fills_halves : Fills (P.lower X) (P.upper X) P.bot P.top :=
  ⟨2, finTwoEquiv, fun i => if i = 0 then P.bot else if i = 1 then X else P.top, rfl, rfl, fun i => by fin_cases i <;> exact ⟨rfl, rfl⟩⟩

variable {P X}

namespace Fin
variable (h : P.Fin X)
include h

protected theorem lower (b) : P.Fin (P.lower X b) := b.rec P.fin_bot h
protected theorem upper (b) : P.Fin (P.upper X b) := b.rec h P.fin_top
theorem lower_le (b) : P.lower X b ≤ P.upper X b := b.rec h.bot_le h.le_top
theorem halves (b x) : P.vars.IsFiniteDegreeSubquotient (P.probe x) (P.lower X b) (P.upper X b) := (h.lower b).isSubbundlePair_of_fin (h.upper b) (h.lower_le b) x
theorem share_nonneg (b) : 0 ≤ P.share X b := sub_nonneg.2 (GaussianFoundations.rk_mono (h.lower_le b))

theorem share_mul_deviation_eq_height_sub (b x) : P.share X b * P.dev X b x = P.ht x (P.lower X b) - P.ht x (P.upper X b) := by
  by_cases z : P.share X b = 0
  · simp [z, eq_of_le_of_rk_le (h.lower_le b) (sub_eq_zero.1 z).le]
  · simp [dev, z, (h.lower b).htForm_apply, (h.upper b).htForm_apply]

theorem deg_halves (b x) : P.vars.deg (P.probe x) (P.upper X b) - P.vars.deg (P.probe x) (P.lower X b) = P.share X b * (P.form + P.dev X b) x := by
  rw [Form.add_apply, mul_add, h.share_mul_deviation_eq_height_sub]; simp only [Piece.ht, Piece.rk, share]; ring

theorem deviation_sq_le {x} (m : MemLp (fun σ => σ) 2 (P.law x P.lo P.hi)) (b : Bool) :
    P.share X b * max ((bif b then -1 else 1) * P.dev X b x) 0 ^ 2 ≤ Nat.card ι * P.sq x P.lo P.hi (P.form x) := by
  rcases le_total ((bif b then -1 else 1) * P.dev X b x) 0 with n | n
  · rw [max_eq_right n, zero_pow two_ne_zero, mul_zero]; positivity [P.sq_nonneg x P.lo P.hi (P.form x)]
  rw [max_eq_left n]
  set d := (bif b then -1 else 1) * P.dev X b x with hd
  have k : P.share X b * (d / 2) ≤ P.h0 x (P.bot : L.Sub ι) P.top (-(d / 2)) + P.h1 x (P.bot : L.Sub ι) P.top (d / 2) := by
    have e := h.share_mul_deviation_eq_height_sub b x
    have := P.fin_bot.le_h0 P.fin_top h h.bot_le h.le_top x (-(d / 2))
    have := P.fin_bot.le_h1 P.fin_top h h.bot_le h.le_top x (d / 2)
    have := P.fin_bot.h0_nonneg (P.fin_top (ι := ι)) P.bot_le_top x (-(d / 2))
    have := P.fin_bot.h1_nonneg (P.fin_top (ι := ι)) P.bot_le_top x (d / 2)
    have := congrArg (P.share X b * ·) hd
    clear_value d
    cases b <;> simp only [share, lower, upper, Bool.cond_true, Bool.cond_false, Piece.rk] at * <;> linarith
  rw [P.fin_lo.h0_pow P.fin_hi P.lo_le_hi, P.fin_lo.h1_pow P.fin_hi P.lo_le_hi] at k
  linear_combination 2 * d * k + 4 * (Nat.card ι : ℝ) * P.fin_lo.mul_tails_le P.fin_hi P.lo_le_hi m (t := d / 2) (by positivity)

theorem sum_chernForm_refinement_le (z : ∀ x, P.ht x P.hi = 0) (x v) :
    ∑ b, P.share X b * (P.form + P.dev X b).ch x v ≤ Nat.card ι * (P.size * P.form.ch x v) + ∑ b, P.share X b * (P.dev X b x * P.dev X b v) := by
  have e : ∑ b, P.share X b • P.dev X b = 0 := Form.ext fun y => by simp [h.share_mul_deviation_eq_height_sub, lower, upper, P.fin_hi.ht_pow, z]
  have s : ∑ b, P.share X b = Nat.card ι * P.size := by simp [share, lower, upper, size]; ring
  have a := congrArg (· x) e
  have a' := congrArg (· v) e
  have k := congrArg (fun g : Form U => inner ℝ (P.form.kappa x v) (g.kappa x v)) e
  simp only [Fintype.sum_bool, Form.chernForm_apply, Form.add_apply, Form.smul_apply, Form.zero_apply, map_add, map_smul, map_zero, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.zero_apply, inner_add_right, inner_smul_right, inner_zero_right, norm_add_sq_real] at s a a' k ⊢
  linear_combination P.form v * a + P.form x * a' - 2 * k + (P.form x * P.form v - ‖P.form.kappa x v‖ ^ 2) * s +
    ‖(P.dev X true).kappa x v‖ ^ 2 * h.share_nonneg true + ‖(P.dev X false).kappa x v‖ ^ 2 * h.share_nonneg false

end Fin
end Piece

abbrev Member.own (m : Member c U Unit) (t : m.T) : Piece c U := m.piece t (m.chern t)

theorem Member.height_own_hi_eq_zero (m : Member c U Unit) (t x) : (m.own t).ht x (m.own t).hi = 0 := by
  simp [Piece.ht, Piece.rk, Piece.bot]; linarith [m.deg_eq t x]

variable (c U ι) in
theorem Ensemble.split (sw : c.C.HasSwaps) {P : Mixture V} {q : Form V} (pos : P.Positive (forms V)) (d : q.PosDef) : ∃ K ≥ 0,
    ∀ (u : ShiftEquivariantMap V U) (E : Ensemble c U Unit) (X : ∀ m, (E m).T → L.Sub ι) (e : ∀ m, (E m).T → ℝ) {ε : ℝ}, (∀ m, (E m).IsWeaklyRegularMember) →
      (∀ m, ∃ q : Form U, ∀ x v, -(q x * q v) ≤ (E m).χ x v) → (∀ m t, ((E m).own t).Fin (X m t)) →
      (∀ m t, 0 ≤ e m t) → (∀ m t, ∃ k, ∀ b, shiftedSlopeSecondMoment (E m).vars ((E m).probe.comp u) P (((E m).own t).lower (X m t) b) (((E m).own t).upper (X m t) b) k ≤ .ofReal (e m t)) →
      ∑ m, E.weight m * ∑ t, e m t ≤ ε → (∀ x, E.var (u x) ≤ ε * q x ^ 2) → (∀ x v, E.disc (u x) (u v) ≤ ε * q x * q v) → ∀ x,
        (∀ m t b, MemLp (fun σ => σ) 2 (((E m).own t).law (u x) (((E m).own t).lower (X m t) b) (((E m).own t).upper (X m t) b))) ∧
        ∑ m, E.weight m * ∑ t, ∑ b, ((E m).own t).sq (u x) (((E m).own t).lower (X m t) b) (((E m).own t).upper (X m t) b) ((E m).chern t (u x)) ≤ K * ε * q x ^ 2 := by
  obtain ⟨K, hK, restrict⟩ := Cut.restriction d pos
  obtain ⟨C, hC, mean⟩ := exists_mean_sq_le pos d
  set r := (Nat.card ι : ℝ)
  have hr : 0 ≤ r := Nat.cast_nonneg _
  refine ⟨2 * (K * (C + 1) + C) * (2 * r + 2), by positivity, fun u E X e ε fair low fin nonneg small total var disc x => ?_⟩
  have hε : 0 ≤ ε := (sum_nonneg fun m _ => mul_nonneg (E.nonneg m) (sum_nonneg fun t _ => nonneg m t)).trans total
  let s m t := ((E m).own t).share (X m t)
  let h m t b := Form.comap u (((E m).own t).dev (X m t) b)
  let g m t b := Form.comap u ((E m).chern t + ((E m).own t).dev (X m t) b)
  let S (f : ∀ m, (E m).T → Bool → ℝ) := ∑ m, E.weight m * ∑ t, ∑ b, f m t b
  have mono {f f' : ∀ m, (E m).T → Bool → ℝ} (l : ∀ m t b, f m t b ≤ f' m t b) : S f ≤ S f' := by simp only [S]; gcongr; exacts [E.nonneg _, l ..]
  have twice (a : ℝ) (f : ∀ m, (E m).T → ℝ) : S (fun m t _ => a * f m t) = 2 * a * ∑ m, E.weight m * ∑ t, f m t := by
    simp only [S, Fintype.sum_bool, mul_sum]; congr! 2; ring
  have flat (f : ∀ m, (E m).T → Bool → ℝ) : ∑ j : Σ m, (E m).T × Bool, E.weight j.1 * s j.1 j.2.1 j.2.2 * f j.1 j.2.1 j.2.2 = S fun m t b => s m t b * f m t b := by
    simp only [S, Fintype.sum_sigma, Fintype.sum_prod_type, mul_sum, mul_assoc]
  have hw (j : Σ m, (E m).T × Bool) : 0 ≤ E.weight j.1 * s j.1 j.2.1 j.2.2 := mul_nonneg (E.nonneg _) ((fin ..).share_nonneg _)
  have deg m t b y : (E m).vars.deg ((E m).probe.comp u y) (((E m).own t).upper (X m t) b) - (E m).vars.deg ((E m).probe.comp u y) (((E m).own t).lower (X m t) b) =
    s m t b * g m t b y := (fin m t).deg_halves b (u y)
  have parts m t : (∀ b, shiftedSlopeSecondMoment (E m).vars ((E m).probe.comp u) P (((E m).own t).lower (X m t) b) (((E m).own t).upper (X m t) b) (P.eval (g m t b)) ≤ .ofReal (e m t)) ∧
      ∑ b, s m t b * P.eval (h m t b) ^ 2 ≤ 2 * e m t := by
    obtain ⟨k, l⟩ := small m t
    have l b := (chainInstability_eq_add_sq (p := (E m).probe.comp u) (fun y => (fin m t).halves b (u y)) (deg m t b) P k).ge.trans (l b)
    refine ⟨fun b => le_self_add.trans (l b), ?_⟩
    have sum b : P.eval (g m t b) = P.eval (fun y => (E m).chern t (u y)) + P.eval (h m t b) := P.eval_fun_add ..
    have l b : s m t b * (P.eval (g m t b) - k) ^ 2 ≤ e m t := (ENNReal.ofReal_le_ofReal_iff (nonneg m t)).1 (le_add_self.trans (l b))
    have z y : s m t true * h m t true y + s m t false * h m t false y = 0 := by
      simp only [s, h, Form.comap_apply, (fin m t).share_mul_deviation_eq_height_sub, Piece.lower, Piece.upper, Bool.cond_true, Bool.cond_false, Piece.ht_bot, (Piece.fin_hi _).ht_pow, Member.height_own_hi_eq_zero]; ring
    have z := congrArg P.eval (funext z)
    simp only [Mixture.eval_fun_add, Mixture.eval_const_mul, Mixture.eval_fun_zero, sum] at z l
    rw [Fintype.sum_bool]
    linear_combination l true + l false - 2 * (P.eval (fun y => (E m).chern t (u y)) - k) * z +
      (P.eval (fun y => (E m).chern t (u y)) - k) ^ 2 * (add_nonneg ((fin m t).share_nonneg _) ((fin m t).share_nonneg _) : 0 ≤ s m t true + s m t false)
  have dev y : S (fun m t b => s m t b * h m t b y ^ 2) ≤ C * ((2 * r + 2) * ε) * q y ^ 2 := by
    have sign (b : Bool) : (bif b then -1 else 1 : ℝ) ^ 2 = 1 := by cases b <;> simp
    have ev (a : ℝ) (f : Form V) : P.eval (a • f : Form V) = a * P.eval f := P.eval_const_mul ..
    refine le_of_eq_of_le ?_ (mean _ (fun j => (bif j.2.2 then -1 else 1 : ℝ) • h j.1 j.2.1 j.2.2) hw (by positivity) ?_ (fun y => ?_) y)
    · simp only [Form.smul_apply, mul_pow, sign, one_mul]; exact (flat _).symm
    · simp only [ev, mul_pow, sign, one_mul]
      refine (flat fun m t b => P.eval (h m t b) ^ 2).trans_le ((sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (sum_le_sum fun t _ => (parts m t).2) (E.nonneg m)).trans ?_)
      simp only [← mul_sum, mul_left_comm _ (2 : ℝ)]; linarith [mul_nonneg hr hε]
    · refine (flat fun m t b => max ((bif b then -1 else 1) * h m t b y) 0 ^ 2).trans_le
        ((mono (f' := fun m t _ => r * (E m).var (u y) t) fun m t => (fin m t).deviation_sq_le ((E m).memLp t _)).trans ((twice ..).trans_le ?_))
      grw [← Ensemble.var, var]; linarith [mul_nonneg hε (sq_nonneg (q y))]
  have cross y v : S (fun m t b => s m t b * (h m t b y * h m t b v)) ≤ C * ((2 * r + 2) * ε) * q y * q v := by
    have a := (flat fun m t b => h m t b y ^ 2).trans_le (dev y)
    have b := (flat fun m t b => h m t b v ^ 2).trans_le (dev v)
    have n y j (_ : j ∈ univ) := mul_nonneg (hw j) (sq_nonneg (h j.1 j.2.1 j.2.2 y))
    rw [← flat]
    refine le_of_sq_le_sq ((sum_sq_le_sum_mul_sum_of_sq_le_mul _ (n y) (n v) fun _ _ => by apply le_of_eq; ring).trans ?_) (by positivity [d.nonneg y, d.nonneg v])
    exact (mul_le_mul a b (sum_nonneg (n v)) (by positivity)).trans_eq (by ring)
  let Var m t b y := ((E m).own t).sq (u y) (((E m).own t).lower (X m t) b) (((E m).own t).upper (X m t) b) (g m t b y)
  have all m : (∀ t b y, MemLp (fun σ => σ) 2 (((E m).own t).law (u y) (((E m).own t).lower (X m t) b) (((E m).own t).upper (X m t) b))) ∧
      ∃ I : Mixture V → ℝ, I P ≤ ∑ t, ∑ _ : Bool, 1 * e m t ∧
        Cut.Controls (fun y => ∑ t, ∑ b, Var m t b y) I fun y v => ∑ t, ∑ b, s m t b * (g m t b).ch y v - r * (E m).χ (u y) (u v) := by
    obtain ⟨χ, roch, eq⟩ := fair m ι
    obtain ⟨o, -⟩ := (fair m).exists_order ι sw
    obtain ⟨f, low⟩ := low m
    have eq y v : χ ((E m).probe.comp u y) ((E m).probe.comp u v) = r * (E m).χ (u y) (u v) := eq ..
    have k := controls (p := (E m).probe.comp u) (q := √r • Form.comap u f) (fun y => o.subq (u y)) sw roch (fun y v => by
      simp only [eq, Form.smul_apply, Form.comap_apply]; linear_combination r * low (u y) (u v) - f (u y) * f (u v) * Real.mul_self_sqrt hr) pos
      (((E m).pow ι).fills.prod fun t => ((E m).own t).fills_halves (X m t)) (fun j y => (fin m j.1).halves j.2 (u y)) (fun j => deg m j.1 j.2)
      (fun j => nonneg m j.1) fun j => (parts m j.1).1 j.2
    simp only [Fintype.sum_prod_type, eq] at k
    simp only [one_mul]
    exact ⟨fun t b => k.1 (t, b), k.2⟩
  choose mem I le control using all
  have main := restrict (w := E.weight) (ε := (C + 1) * ((2 * r + 2) * ε)) E.nonneg control (by positivity)
    ((sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (le m) (E.nonneg m)).trans ((twice 1 e).trans_le (by
      linarith [mul_nonneg hr hε, mul_nonneg hC hε, mul_nonneg hC (mul_nonneg hr hε)]))) (fun y v => by
      have l m t : ∑ b, s m t b * (g m t b).ch y v ≤ r * ((E m).size t * ((E m).chern t).ch (u y) (u v)) + ∑ b, s m t b * (h m t b y * h m t b v) :=
        le_of_eq_of_le (by simp only [g, Form.chernForm_apply, Form.kappa_comap]; rfl) ((fin m t).sum_chernForm_refinement_le ((E m).height_own_hi_eq_zero t) (u y) (u v))
      refine (sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (sub_le_sub_right (sum_le_sum fun t _ => l m t) _) (E.nonneg m)).trans
        (le_of_eq_of_le (b := r * E.disc (u y) (u v) + S fun m t b => s m t b * (h m t b y * h m t b v)) ?_ ?_)
      · rw [Ensemble.disc, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun m _ => by rw [sum_add_distrib, ← mul_sum, Member.disc]; ring
      · linear_combination r * disc y v + cross y v + (r + 2) * mul_nonneg hε (mul_nonneg (d.nonneg y) (d.nonneg v))) x
  refine ⟨fun m t b => mem m t b x, (mono (f' := fun m t b => 2 * Var m t b x + 2 * (s m t b * h m t b x ^ 2)) fun m t b =>
    (((fin m t).lower b).sq_le ((fin m t).upper b) ((fin m t).lower_le b) (mem m t b x) _ (g m t b x)).trans_eq ?_).trans ?_⟩
  · simp only [Var, g, h, s, Piece.share, Form.comap_apply, Form.add_apply]; ring
  · have dev := dev x
    simp only [S, sum_add_distrib, mul_add, ← mul_sum, mul_left_comm (E.weight _) (2 : ℝ)] at dev ⊢; linarith

end GaussianFoundations.Points.Construction.Flat

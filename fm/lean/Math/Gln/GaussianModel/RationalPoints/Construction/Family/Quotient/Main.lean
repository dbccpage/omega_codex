import Gln.GaussianModel.RationalPoints.Construction.Family.Quotient.Subsheaves
import Gln.GaussianModel.RationalPoints.Construction.Family.Quotient.GridSums

noncomputable section
namespace GaussianFoundations.Points.Construction
open Filter Topology Lin.Sub Fam Finset
variable {k : Type} [Field k] [Ground k] [Uncountable k] {ι β J : Type} [Finite ι] [Finite β] [Finite J] {L : Lin} [Module k L.M] [Linear k L]
  [Ranked L] [Complete L] {t : J → ℤ} {w : β → M k → k} {a : ℕ} {Y Y' : (Fam (J → M k) L).Sub ι} {g g' I I' θ ε r : ℝ}

def Fam.Fast (t : J → ℤ) (Y : (Fam (J → M k) L).Sub ι) : Prop := Tendsto (fun a : ℕ => a * (count t Y a - a * rk Y - Fam.deg t Y)) atTop (𝓝 0)

private theorem deg_le (y : Fam.Fin t Y) (a : ℕ) : 0 ≤ count t Y a - a * rk Y - Fam.deg t Y :=
  sub_nonneg.2 ((antitone_count t Y).le_of_tendsto (tendsto_count y) a)

namespace FibreDeg
variable [CharZero k] {B B' : FibreDeg k L}

theorem Good.fast (y : B.Good Y) {K : ℝ} (h : ∀ S, B.All S → S ≤ Y → Fam.deg t S ≤ Fam.deg t Y + K * (rk Y - rk S)) : Fast t Y := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0, tendsto_natCast_atTop_atTop.eventually_ge_atTop K] with a pos l
  have := y.h0_le (t := t) (e := a) (r := Fam.deg t Y + a * rk Y) ⟨Class.bot _, bot_le, fun _ => Class.bot _⟩ bot_le (by omega) fun S s _ o => by
    simp only [Fam.deg_bot, rk_bot, Int.cast_natCast]; nlinarith [h S s o, rk_mono o]
  rw [h0_bot pos] at this
  rw [(deg_le (y.all.3 t) a).antisymm' (by linarith), mul_zero]

variable (B) in
structure Piece (t : J → ℤ) (Y Y' : (Fam (J → M k) L).Sub ι) (g I : ℝ) : Prop where
  lo : B.Good Y
  hi : B.Good Y'
  le : Y ≤ Y'
  spread : Spread B.All (Fam.deg t) Y Y' g I

namespace Piece
variable (p : B.Piece t Y Y' g I)
include p

private theorem h0_low {e : ℤ} (h : ∀ S, B.All S → Y ≤ S → S ≤ Y' → Fam.deg t S - Fam.deg t Y + (e + 1) * (rk S - rk Y) ≤ r) : Fam.h0 t Y Y' e ≤ r := by
  by_cases z : e = 0
  · exact (h0_le_succ (p.lo.all.3 t) p.le).trans (p.hi.h0_le p.lo.all p.le (by omega) (mod_cast h))
  · exact p.hi.h0_le p.lo.all p.le z fun S a b c => by linarith [h S a b c, rk_mono b]

private theorem h0_high {e : ℤ} (h : ∀ S, B.All S → Y ≤ S → S ≤ Y' → Fam.deg t S - Fam.deg t Y + e * (rk S - rk Y) + (rk Y' - rk S) ≤ r) :
    Fam.h0 t Y Y' e ≤ r := by
  by_cases z : e = 0
  · exact (h0_le_pred (p.lo.all.3 t) p.le).trans <| le_sub_iff_add_le.1 <|
      p.hi.h0_le p.lo.all p.le (by omega) fun S a b c => by push_cast; linarith [h S a b c]
  · exact p.hi.h0_le p.lo.all p.le z fun S a b c => by linarith [h S a b c, rk_mono c]

theorem h0_le (e : ℤ) : Fam.h0 t Y Y' e ≤ (max (e + g) 0 + 1) * (rk Y' - rk Y) + 2 * √(I * (rk Y' - rk Y)) := p.h0_low fun S a b c => by
  nlinarith [p.spread.le_sqrt a b c, rk_mono b, rk_mono c, le_max_left (e + g) 0, le_max_right (e + g) 0]

theorem rk_le (h : IsBasis w a) (S : Finset (M k)) :
    rk (Γ t w Y' ⊓ cut t w S Y) - rk (Γ t w Y) ≤ (max (a - S.card + g) 0 + 1) * (rk Y' - rk Y) + 2 * √(I * (rk Y' - rk Y)) :=
  (sub_le_iff_le_add'.2 (rk_cut_le h (p.lo.all.3 t) S Y')).trans (by simpa using p.h0_le (a - #S))

theorem tails : ∃ f : ℕ → ℝ, 0 ≤ f ∧ (∀ m, ∑ i ∈ range m, f i ≤ 4 * (I + (rk Y' - rk Y))) ∧
    ∀ (e : ℤ) (i : ℕ), i ≤ |e + g| → Fam.h0 t Y Y' e ≤ (rk Y' - rk Y) * max (e + g) 0 + f i := by
  obtain ⟨f, s, up⟩ := p.spread.above one_pos
  obtain ⟨f', s', down⟩ := p.spread.below one_pos
  have r := sub_nonneg.2 (rk_mono p.le)
  have n := p.spread.nonneg
  let F (i) := if i < 2 then I + 2 * (rk Y' - rk Y) else f (i - 2) + f' (i - 2)
  have z (i) : 0 ≤ f i ∧ 0 ≤ f' i := ⟨by simpa using up i Y p.lo.all le_rfl p.le, by simpa using down i Y' p.hi.all p.le le_rfl⟩
  have pos (i) : 0 ≤ F i := by have := z (i - 2); grind
  refine ⟨F, pos, fun m => (sum_le_sum_of_subset_of_nonneg (range_mono (m.le_add_right 2)) fun i _ _ => pos i).trans ?_, fun e i l => ?_⟩
  · have : ∑ i ∈ range m, F (i + 1 + 1) = ∑ i ∈ range m, f i + ∑ i ∈ range m, f' i := sum_add_distrib (f := f) (g := f') ▸ sum_congr rfl (by grind)
    rw [sum_range_succ', sum_range_succ', this]; norm_num [F]; linarith [s m, s' m]
  obtain small | large := lt_or_ge i 2
  · have : √(I * (rk Y' - rk Y)) ≤ (I + (rk Y' - rk Y)) / 2 := Real.sqrt_le_iff.2 ⟨by positivity, by linarith [sq_nonneg (I - (rk Y' - rk Y))]⟩
    simp only [F, small, ↓reduceIte]; linarith [p.h0_le e]
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' large
  rw [show F (i + 2) = f i + f' i by grind]; push_cast at l
  obtain o | o := le_total (e + g) 0
  · rw [abs_of_nonpos o] at l; rw [max_eq_right o]
    exact p.h0_low fun S a b c => by nlinarith [up i S a b c, rk_mono b, (z i).2]
  · rw [abs_of_nonneg o] at l; rw [max_eq_left o]
    exact p.h0_high fun S a b c => by nlinarith [down i S a b c, rk_mono c, (z i).1, p.spread.mean]

theorem fast (h : Fast t Y) : Fast t Y' := by
  obtain ⟨f, pos, sum, le⟩ := p.tails
  refine tendsto_order.2 ⟨fun _ n => .of_forall fun a => n.trans_le (mul_nonneg a.cast_nonneg (deg_le (p.hi.all.3 t) a)), fun ε e => ?_⟩
  obtain ⟨s, small⟩ := (summable_of_sum_range_le pos sum).vanishing (Iio_mem_nhds (by positivity : 0 < ε / 4))
  obtain ⟨m, sub⟩ := s.exists_nat_subset_range
  obtain ⟨c, big⟩ := exists_nat_ge (-g)
  filter_upwards [h.eventually (gt_mem_nhds (by positivity : 0 < ε / 4)), eventually_gt_atTop (2 * (m + c))] with a h l
  obtain ⟨n, ha⟩ : ∃ n, a = m + c + n := Nat.exists_eq_add_of_le (by omega)
  have ha' : (a : ℝ) = m + c + n := mod_cast ha
  have o : 0 ≤ a + g := by linarith [m.cast_nonneg (α := ℝ), n.cast_nonneg (α := ℝ)]
  have r : count t Y' a ≤ count t Y a + Fam.h0 t Y Y' a := by simpa [cut, Curve.cut, count] using rk_cut_le (isBasis_std (k := k) a) (p.lo.all.3 t) ∅ Y'
  have := (card_nsmul_le_sum (Ico m (m + n)) f (Fam.h0 t Y Y' a - (rk Y' - rk Y) * (a + g)) fun i c => by
    have : (i : ℝ) < m + n := mod_cast (mem_Ico.1 c).2
    have := le a i (le_abs.2 (.inl (by push_cast; linarith)))
    rw [Int.cast_natCast, max_eq_left o] at this; linarith).trans_lt (small _ (disjoint_right.2 fun i c => by have := sub c; simp_all))
  simp only [Nat.card_Ico, add_tsub_cancel_left, nsmul_eq_mul] at this
  have b : (n : ℝ) ≤ a ∧ (a : ℝ) ≤ 2 * n := mod_cast (by omega)
  linarith [mul_le_mul_of_nonneg_right b.1 (deg_le (p.lo.all.3 t) a), mul_le_mul_of_nonneg_right b.2 (deg_le (p.hi.all.3 t) a),
    mul_le_mul_of_nonneg_left r n.cast_nonneg, congrArg ((n : ℝ) * ·) p.spread.mean]

variable (l : B.C ≤ B'.C)
include l

omit [CharZero k] in
private theorem step [DecidableEq (M k)] (h : IsBasis w a) (S u) : ∃ T, B.All T ∧ Y ≤ T ∧ T ≤ Y' ∧
    rk (Γ t w Y' ⊓ cut t w S Y) - rk (Γ t w Y' ⊓ cut t w (insert u S) Y) = rk T - rk Y ∧
    B'.deg (Γ t w Y' ⊓ cut t w S Y) - B'.deg (Γ t w Y' ⊓ cut t w (insert u S) Y) ≤ B'.deg T - B'.deg Y := by
  have n := p.hi.cut p.lo.all h t S
  have y := p.lo.all.shift t u
  have i : B.All ((Γ t w Y' ⊓ cut t w S Y).scalarMap₂ (evalAt ι w u) ⊔ shift t u Y) := ⟨Class.sup _ (Class.kmap _ n.1) y.1,
    sup_le (scalarMap_le_iff_le_scalarComap.2 (n.2.trans (pow_le_scalarComap ..))) y.2, fun v => Class.sup _ (Class.kmap _ (n.3 v)) (y.3 v)⟩
  refine ⟨_, i.shift t (-u), (shift t u).le_iff.1 ?_, (shift t u).le_iff.1 ?_, by rw [Curve.rk_cut_insert, Emb.rk_eq, Emb.rk_eq], ?_⟩
  · rw [shift_shift, neg_add_cancel, shift_zero]; exact le_sup_right
  · rw [shift_shift, neg_add_cancel, shift_zero]
    exact sup_le (scalarMap_le_iff_le_scalarComap.2 (inf_le_left.trans ((le_Γ_iff t Y' h.inSystem).1 le_rfl u))) (Lax.mono _ p.le)
  · rw [deg_pull _ _ (Class.fam_mono l i.1), Curve.inf_cut_insert, ← deg_pull (move_surjective t u) (by fun_prop) (Class.fam_mono l p.lo.all.1)]
    linarith [deg_add_le_kfibre (evalAt ι w u) (Class.fam_mono l n.1) (Class.fam_mono l y.1)]

variable (s : Spread B.All B'.deg Y Y' g' I') (pos : 0 < θ)
include s pos

theorem upper (f : Fast t Y) (e : 0 < ε) : ∀ᶠ a : ℕ in atTop, ∀ {β : Type} [Finite β] {w : β → M k → k} (S : Finset (M k)), IsBasis w a →
    0 ≤ a - S.card + g → SlopeInstability.tilt B'.deg g' (Γ t w Y') - SlopeInstability.tilt B'.deg g' (Γ t w Y' ⊓ cut t w S Y) ≤ 4 * θ * (I + (rk Y' - rk Y)) + I' / θ + ε := by
  classical
  obtain ⟨E, -, sumE, tail⟩ := p.tails
  obtain ⟨F, sumF, le⟩ := s.below pos
  filter_upwards [(f.const_mul (2 * θ)).eventually (ge_mem_nhds (by simpa : _ < ε)), eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop g] with a small n big β _ w S h o
  have η := deg_le (p.lo.all.3 t) a
  have := sum_by_parts pos.le S (x := fun A => -SlopeInstability.tilt B'.deg g' (Γ t w Y' ⊓ cut t w (S \ A) Y)) (f := F)
    (R := fun A => rk (Γ t w Y' ⊓ cut t w (S \ A) Y) - count t Y' a + (#S - #A) * (rk Y' - rk Y))
    (E := fun i => E i + (count t Y a - a * rk Y - Fam.deg t Y)) (fun A _ u m new => ?_) fun A sub => ?_
  · simp only [sdiff_empty, Finset.sdiff_self, show cut t w ∅ Y = ⊤ from rfl, inf_top_eq, rk_Γ t Y' h n, sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at this
    linarith [sumF #S, mul_le_mul_of_nonneg_left (sumE #S) pos.le, mul_le_mul_of_nonneg_left (by linarith : (#S : ℝ) ≤ 2 * a) (mul_nonneg pos.le η)]
  · obtain ⟨T, c, lo, hi, r, d⟩ := p.step l h (S \ insert u A) u
    rw [show insert u (S \ insert u A) = S \ A by grind] at r d
    simp only [SlopeInstability.tilt, card_insert_of_notMem new, Nat.cast_succ]
    linear_combination d + le A.card T c lo hi + s.mean + (θ * (#A + 1) - g') * r
  · have c : ((a - #(S \ A) : ℤ) : ℝ) + g = a - #S + g + #A := by rw [← card_sdiff_add_card_eq_card sub]; push_cast; ring
    have := tail (a - #(S \ A)) #A (le_abs.2 (.inl (by linarith)))
    rw [c, max_eq_left (by positivity)] at this
    linarith [rk_cut_le h (p.lo.all.3 t) (S \ A) Y', rk_Γ t Y h n, deg_le (p.hi.all.3 t) a, p.spread.mean]

theorem lower (h : IsBasis w a) (S : Finset (M k)) (neg : a - S.card + g ≤ 0) :
    SlopeInstability.tilt B'.deg g' (Γ t w Y' ⊓ cut t w S Y) - SlopeInstability.tilt B'.deg g' (Γ t w Y) ≤ 4 * θ * (I + (rk Y' - rk Y)) + I' / θ := by
  classical
  obtain ⟨E, -, sumE, tail⟩ := p.tails
  obtain ⟨F, sumF, le⟩ := s.above pos
  have key (A) : SlopeInstability.tilt B'.deg g' (Γ t w Y' ⊓ cut t w S Y) - (4 * θ * (I + (rk Y' - rk Y)) + I' / θ) ≤
      SlopeInstability.tilt B'.deg g' (Γ t w Y' ⊓ cut t w (S ∪ A) Y) := by
    have := sum_by_parts pos.le (A \ S) (x := fun A => SlopeInstability.tilt B'.deg g' (Γ t w Y' ⊓ cut t w (S ∪ A) Y)) (f := F) (E := E)
      (R := fun A => rk (Γ t w Y' ⊓ cut t w (S ∪ A) Y) - rk (Γ t w Y)) (fun A _ u _ _ => ?_) fun A sub => ?_
    · simp only [union_empty, union_sdiff_self_eq_union] at this
      linarith [sumF #(A \ S), mul_le_mul_of_nonneg_left (sumE #(A \ S)) pos.le,
        mul_le_mul_of_nonneg_left (rk_mono (Γ_le_inf_cut (t := t) h.inSystem p.le (S ∪ A))) (by positivity : 0 ≤ θ * #(A \ S))]
    · obtain ⟨T, c, lo, hi, r, d⟩ := p.step l h (S ∪ A) u
      simp only [SlopeInstability.tilt, union_insert]; linear_combination d + le A.card T c lo hi - (θ * (#A + 1) + g') * r
    · have c : ((a - #(S ∪ A) : ℤ) : ℝ) + g = a - #S + g - #A := by rw [card_union_of_disjoint (disjoint_sdiff.mono_right sub)]; push_cast; ring
      have := tail (a - #(S ∪ A)) #A (le_abs.2 (.inr (by linarith)))
      rw [c, max_eq_right (by linarith [(#A).cast_nonneg (α := ℝ)])] at this; linarith [rk_cut_le h (p.lo.all.3 t) (S ∪ A) Y']
  have lim := (tendsto_const_nhds (x := Γ t w Y')).inf_nhds <| tendsto_cut t Y h.inSystem (S := fun n => S ∪ (range n).map (Infinite.natEmbedding _))
    (fun _ _ _ => union_subset_union_right (by simpa)) (tendsto_atTop_mono (fun n => le_trans (by simp) (card_le_card subset_union_right)) tendsto_id)
  rw [inf_eq_right.2 (Γ_le_Γ p.le)] at lim
  refine le_of_forall_pos_le_add fun ε e => ?_
  have := ((B'.isClosed_deg (SlopeInstability.tilt B'.deg g' (Γ t w Y' ⊓ cut t w S Y) - (4 * θ * (I + (rk Y' - rk Y)) + I' / θ) + g' * rk (Γ t w Y) - ε)).mem_of_tendsto lim <|
    ((((continuous_rk.tendsto _).comp lim).const_mul g').eventually (le_mem_nhds (sub_lt_self _ e))).mono fun n o =>
      ⟨Class.fam_mono l (p.hi.cut p.lo.all h t _).1, by
        have := key ((range n).map (Infinite.natEmbedding _)); simp only [SlopeInstability.tilt, Function.comp] at this o ⊢; linarith⟩).2
  simp only [SlopeInstability.tilt] at this ⊢; linarith

end Piece
end FibreDeg
end GaussianFoundations.Points.Construction

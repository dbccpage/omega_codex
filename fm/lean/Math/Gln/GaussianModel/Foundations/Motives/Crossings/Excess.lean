import Gln.GaussianModel.Foundations.Graphs.Excess
import Gln.GaussianModel.Foundations.MovingDivisors.Main
import Gln.GaussianModel.Foundations.MovingDivisors.Vanishing
import Gln.GaussianModel.Foundations.Places.QuotientProducts
import Gln.GaussianModel.Foundations.CurveSquare.Curve.RegularSections

noncomputable section
namespace GaussianFoundations.Crossings
open Lin.Sub Sheaf Places Graphs Filter Topology MeasureTheory Set
open scoped ENNReal
variable {L : Lin} [World L] {ι κ : Type} [Finite ι] [Finite κ]

@[elab_as_elim] theorem isClosed_induction_of_bdl {p : L.Sub ι → Prop} (X) (closed : IsClosed {X | p X}) (bdl : ∀ X, Bdl X → p X) : p X :=
  closure_minimal bdl closed (Degrees.dense X)

variable [Sheaves L] [Places L] {X X' Y Y' : L.Sub ι} {v : L.Place} {a b r r' : ℝ} {J : L.Place → ℝ}

theorem excAt_eq_sub (x : Bdl X) (y : Bdl Y) (v a) :
    excessAtDepth X Y v a = exc X Y - (tail (sheaf X ⊔ sheaf Y) v a - sheafCorank (sheaf X ⊔ sheaf Y)) := by
  rw [excAt_eq x y, sheafCorank, Hom.map_sup, sat_sheaf x, sat_sheaf y, exc]; ring

@[gcongr] theorem excAt_mono (l : X ≤ X') (l' : Y' ≤ Y) : excessAtDepth X Y v a ≤ excessAtDepth X' Y' v a := by
  simpa [excess_eq_zero₂.2 l, excess_eq_zero₂.2 l'] using excessAtDepth_le X Y X' Y' v a

@[gcongr] theorem excTo_mono (l : X ≤ X') (l' : Y' ≤ Y) : excessUpToDepth X Y v a ≤ excessUpToDepth X' Y' v a :=
  setIntegral_mono (integrableOn_excessAtDepth ..) (integrableOn_excessAtDepth ..) fun _ => excAt_mono l l'

theorem excTo_of_const (p : 0 ≤ a) (h : ∀ b ∈ Ioo 0 a, excessAtDepth X Y v b = r) : excessUpToDepth X Y v a = a * r := by
  rw [excessUpToDepth, integral_Ioc_eq_integral_Ioo, setIntegral_congr_fun measurableSet_Ioo h]; simp [p]

theorem excTo_sub (X Y : L.Sub ι) (v) (p : 0 ≤ b) (l : b ≤ a) : excessUpToDepth X Y v a - excessUpToDepth X Y v b = ∫ x in b..a, excessAtDepth X Y v x := by
  rw [excessUpToDepth, excessUpToDepth, ← intervalIntegral.integral_of_le p, ← intervalIntegral.integral_of_le (p.trans l),
    intervalIntegral.integral_interval_sub_left (monotone_excAt ..).intervalIntegrable (monotone_excAt ..).intervalIntegrable]

theorem excTo_eq_zero : excessUpToDepth X Y v a = 0 ↔ ∀ b ∈ Ico 0 a, excessAtDepth X Y v b = 0 := by
  refine ⟨fun h b m => le_antisymm ?_ (excAt_nonneg ..), fun h => ?_⟩
  · have := intervalIntegral.integral_mono_on (μ := volume) m.2.le intervalIntegrable_const (monotone_excAt X Y v).intervalIntegrable
      fun x k => monotone_excAt X Y v k.1
    rw [← excTo_sub X Y v m.1 m.2.le, h, intervalIntegral.integral_const, smul_eq_mul] at this
    exact nonpos_of_mul_nonpos_right (this.trans (by simp)) (sub_pos.2 m.2)
  · obtain l | l := le_total a 0
    exacts [excessUpToDepth_of_nonpos _ _ _ l, (excTo_of_const l fun b m => h b ⟨m.1.le, m.2⟩).trans (mul_zero _)]

theorem excTo_of_le (l : X ≤ Y) : excessUpToDepth X Y v a = 0 :=
  excTo_eq_zero.2 fun _ _ => ((excessAt_le_excess ..).trans (excess_eq_zero₂.2 l).le).antisymm (excAt_nonneg ..)

theorem excTo_triangle (X Y Y' : L.Sub ι) (v a) : excessUpToDepth X Y' v a ≤ excessUpToDepth X Y v a + excessUpToDepth Y Y' v a := by
  obtain l | p := le_total a 0; simp [excessUpToDepth_of_nonpos _ _ _ l]
  refine isClosed_induction_of_bdl X (isClosed_le (by fun_prop) (by fun_prop)) fun X x => ?_
  refine isClosed_induction_of_bdl Y (isClosed_le (by fun_prop) (by fun_prop)) fun Y y => ?_
  refine isClosed_induction_of_bdl Y' (isClosed_le (by fun_prop) (by fun_prop)) fun Y' y' => ?_
  rw [excTo_eq x y v p, excTo_eq x y' v p, excTo_eq y y' v p]
  linarith [lenTo_sup_sub_le (le_sup_right (a := sheaf X) (b := sheaf Y)) (sheaf Y') v a, lenTo_sheaf y v p,
    lenTo_mono (sup_le_sup_right (le_sup_left (a := sheaf X) (b := sheaf Y)) (sheaf Y')) v (le_refl a)]

def Clean (X Y : L.Sub ι) (v : L.Place) : Prop := exc X Y ≤ excessAtDepth X Y v 0

namespace Clean

theorem excessAtDepth_eq_of_clean (h : Clean X Y v) (a) : excessAtDepth X Y v a = exc X Y := (excessAt_le_excess ..).antisymm <| h.trans <|
  (le_total a 0).elim (fun l => (excessAtDepth_of_nonpos _ _ _ l).ge) (monotone_excAt _ _ _ ·)

theorem excessUpToDepth_eq_of_clean (h : Clean X Y v) (p : 0 ≤ a) : excessUpToDepth X Y v a = a * exc X Y := excTo_of_const p fun _ _ => h.excessAtDepth_eq_of_clean _

theorem symm (h : Clean X Y v) : Clean Y X v := by unfold Clean at *; rw [excessAtDepth_swap, excess_swap₂]; linarith

theorem of_le (l : X ≤ Y) : Clean X Y v := by simp [Clean, excess_eq_zero₂.2 l]

theorem excTo_inf (h : Clean Y Y' v) (X a) : Graphs.excessUpToDepth X (Y ⊓ Y') v a ≤ Graphs.excessUpToDepth X Y v a + Graphs.excessUpToDepth X Y' v a := by
  obtain l | p := le_total a 0; simp [excessUpToDepth_of_nonpos _ _ _ l]
  suffices Graphs.excessUpToDepth X (Y ⊓ Y') v a + Graphs.excessUpToDepth Y Y' v a ≤ Graphs.excessUpToDepth X Y v a + Graphs.excessUpToDepth X Y' v a + a * exc Y Y' by linarith [h.excessUpToDepth_eq_of_clean p]
  refine isClosed_induction_of_bdl X (isClosed_le (by fun_prop) (by fun_prop)) fun X x => ?_
  refine isClosed_induction_of_bdl Y (isClosed_le (by fun_prop) (by fun_prop)) fun Y y => ?_
  refine isClosed_induction_of_bdl Y' (isClosed_le (by fun_prop) (by fun_prop)) fun Y' y' => ?_
  rw [excTo_eq x y v p, excTo_eq x y' v p, excTo_eq y y' v p, excTo_eq x (Bdl.inf y y') v p, excess_eq_rank_sub_rank_inf₂, sheaf_inf y y']
  linarith [lenTo_sup_add_inf (sheaf X ⊔ sheaf Y) (sheaf X ⊔ sheaf Y') v a,
    lenTo_mono (sup_inf_le (a := sheaf X) (b := sheaf Y) (c := sheaf Y')) v (le_refl a),
    lenTo_mono (sup_le_sup (le_sup_right (a := sheaf X) (b := sheaf Y)) (le_sup_right (a := sheaf X) (b := sheaf Y'))) v (le_refl a)]

theorem excTo_sup (h : Clean X X' v) (Y a) : Graphs.excessUpToDepth (X ⊔ X') Y v a ≤ Graphs.excessUpToDepth X Y v a + Graphs.excessUpToDepth X' Y v a := by
  obtain l | p := le_total a 0; simp [excessUpToDepth_of_nonpos _ _ _ l]
  suffices Graphs.excessUpToDepth (X ⊔ X') Y v a + Graphs.excessUpToDepth X X' v a ≤ Graphs.excessUpToDepth X Y v a + Graphs.excessUpToDepth X' Y v a + a * exc X X' by linarith [h.excessUpToDepth_eq_of_clean p]
  refine isClosed_induction_of_bdl X (isClosed_le (by fun_prop) (by fun_prop)) fun X x => ?_
  refine isClosed_induction_of_bdl Y (isClosed_le (by fun_prop) (by fun_prop)) fun Y y => ?_
  refine isClosed_induction_of_bdl X' (isClosed_le (by fun_prop) (by fun_prop)) fun X' x' => ?_
  have b := Bdl.sup x x'
  have := lenTo_sup_sub_le (le_sup_right (a := sheaf X) (b := sheaf Y)) (sheaf X') v a
  rw [sup_right_comm, sup_comm (sheaf Y)] at this
  rw [excTo_eq x y v p, excTo_eq x x' v p, excTo_eq x' y v p, excTo_eq b y v p, exc]
  linarith [lenTo_sup_sub_le (sup_le (sheaf_mono b le_sup_left) (sheaf_mono b le_sup_right)) (sheaf Y) v a, lenTo_sheaf y v p, lenTo_sheaf b v p]

theorem excTo_cut {T} (h : Clean Y T v) (X a) : Graphs.excessUpToDepth (X ⊓ T) (Y ⊓ T) v a ≤ Graphs.excessUpToDepth X Y v a := by
  grw [h.excTo_inf, excTo_of_le (inf_le_right (b := T)), add_zero, inf_le_left]

theorem excTo_cut_eq {T} (h : Clean (X ⊓ Y) T v) (e : X ⊓ Y ⊔ T = ⊤) (a) : Graphs.excessUpToDepth (X ⊓ T) (Y ⊓ T) v a = Graphs.excessUpToDepth X Y v a := by
  have h₁ : Clean Y T v := .trans (by rw [exc, exc, e]; gcongr; simp) (h.trans (excAt_mono inf_le_right le_rfl))
  have h₂ : Clean (X ⊓ Y) (X ⊓ T) v := .trans (by rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; gcongr 2; order) (h.trans (excAt_mono le_rfl inf_le_right))
  have := h₂.excTo_sup Y a
  rw [excTo_of_le (inf_le_right (b := Y)), zero_add] at this
  refine (h₁.excTo_cut X a).antisymm (.trans (excTo_mono ?_ le_rfl) (this.trans (excTo_mono le_rfl inf_le_left)))
  rw [inf_comm X T, ← sup_inf_assoc_of_le _ inf_le_left, e, top_inf_eq]

end Clean

theorem excMod_of_clean (p : 0 ≤ᵐ[volume] J) (h : ∀ᵐ v, 0 < J v → Clean X Y v) : excMod J X Y = exc X Y * ∫ v, J v := by
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [p, h] with v (p : 0 ≤ J v) h
  obtain z | z := p.eq_or_lt
  · simp [← z]
  · rw [(h z).excessUpToDepth_eq_of_clean p, mul_comm]

theorem excAt_of_excTo {X' Y' : L.Sub κ} (h : ∀ a, r * excessUpToDepth X Y v a = r' * excessUpToDepth X' Y' v a) (a) : r * excessAtDepth X Y v a = r' * excessAtDepth X' Y' v a := by
  wlog p : 0 ≤ a
  · rw [excessAtDepth_of_nonpos X _ _ (le_of_not_ge p), excessAtDepth_of_nonpos X' _ _ (le_of_not_ge p)]; exact this h 0 le_rfl
  exact (uniqueDiffWithinAt_Ici a).eq_deriv _ ((hasDerivWithinAt_excessUpToDepth X Y v p).const_mul r)
    (by simpa only [h] using (hasDerivWithinAt_excessUpToDepth X' Y' v p).const_mul r')

theorem continuous_lenTo_left (F : L.Sheaf ι) (p : 0 ≤ a) : Continuous (lenTo F · a) := by
  have n (e : ℝ≥0∞) : min e (.ofReal a) < ∞ := (min_le_right ..).trans_lt ENNReal.ofReal_lt_top
  have c : Continuous fun e : ℝ≥0∞ => (min e (.ofReal a)).toReal := ENNReal.continuousOn_toReal.comp_continuous (by fun_prop) fun e => (n e).ne
  refine ((continuous_const (y := Nat.card ι * a)).sub (continuous_law F c)).congr fun v => ?_
  have := (lenTo_le_rk F v p).trans (mul_le_mul_of_nonneg_right (rk_le_card _) p)
  rw [Pi.sub_apply, integral_toReal (by fun_prop) (.of_forall n), lintegral_min_law F v p, ENNReal.toReal_ofReal (sub_nonneg.2 this), sub_sub_cancel]

theorem continuous_excTo_place (X Y : L.Sub ι) (a) : Continuous (excessUpToDepth X Y · a) := by
  obtain l | p := le_total a 0; simp [excessUpToDepth_of_nonpos _ _ _ l, continuous_const]
  refine continuous_of_uniform_approx_of_continuous fun u m => ?_
  obtain ⟨ε, hε, h⟩ := Metric.mem_uniformity_dist.1 m
  obtain ⟨δ, q, l⟩ := exists_pos_mul_lt hε (2 * a)
  obtain ⟨X', x, d⟩ := Degrees.dense.exists_dist_lt X q
  obtain ⟨Y', y, d'⟩ := Degrees.dense.exists_dist_lt Y q
  refine ⟨(excessUpToDepth X' Y' · a), ?_, fun v => h ?_⟩
  · simp only [excTo_eq x y _ p]; exact (continuous_lenTo_left _ p).sub continuous_const
  · have h₁ := excessUpToDepth_le X Y X' Y' v p; have h₂ := excessUpToDepth_le X' Y' X Y v p
    grw [excess_le_dist₂, excess_le_dist₂] at h₁ h₂
    grw [dist_comm Y', d.le, d'.le] at h₁; grw [dist_comm X', d.le, d'.le] at h₂
    exact abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩

theorem excAt_move (g) (X Y : L.Sub ι) (v a) : excessAtDepth (perm g X) (perm g Y) v a = excessAtDepth X Y v a := by
  refine isClosed_induction_of_bdl X (isClosed_eq (by fun_prop) (by fun_prop)) fun X x => ?_
  refine isClosed_induction_of_bdl Y (isClosed_eq (by fun_prop) (by fun_prop)) fun Y y => ?_
  rw [excAt_eq x y, excAt_eq (by simpa) (by simpa), ← move_sheaf, ← move_sheaf, ← Hom.map_sup, tail_move, Emb.rk_eq]

theorem excAt_pack {Φ : L.Sub (ι ⊕ Unit)} (h : IsPacking Φ) (n : Neutral Φ) (x : Bdl X) (y : Bdl Y) (i : Indep X Φ) (j : Indep Y Φ) (v a) :
    excessAtDepth (pack Φ X) (pack Φ Y) v a = excessAtDepth X Y v a / Nat.card ι := by
  have b {X : L.Sub ι} (x : Bdl X) := Bdl.pack n.1 x
  have e {X : L.Sub ι} (x : Bdl X) (k : Indep X Φ) : sheaf (pack Φ X) = pack (sheaf Φ) (sheaf X) := by
    simpa [x, n.1] using (sheaf_sat_eq_iff (F := pack (sheaf Φ) (sheaf X))).2 (by simp [h.height_pack n (apart_sheaf k), x, n.1, h.ht_pack n x k])
  have ap := (apart_sheaf i).sup_left (apart_sheaf j)
  have : sheaf (pack Φ X) ⊔ sheaf (pack Φ Y) = pack (sheaf Φ) (sheaf X ⊔ sheaf Y) := Sheaf.eq_of_le
    (by rw [e x i, e y j]; exact sup_le (pack_mono le_sup_left) (pack_mono le_sup_right))
    (by simp [x, y, b, n.1, h.packs.pack_sup i.base j.base]) (by
      rw [h.height_pack n ap, height_sheaf_sup x y, height_sheaf_sup (b x) (b y), ← h.packs.pack_inf,
        h.ht_pack n x i, h.ht_pack n y j, h.ht_pack n (Bdl.inf x y) (i.inf_left j), sub_div, add_div])
  rw [excAt_eq x y, excAt_eq (b x) (b y), this, h.tail_pack n ap, h.rk_pack j, Nat.card_unique, Nat.cast_one]
  have : Nonempty ι := h.nonempty
  have : (0 : ℝ) < Nat.card ι := mod_cast Nat.card_pos
  field_simp

theorem excAt_of_excMod {Z : Flow} (c : Curve L Z) {X' Y' : L.Sub ι} (x : (c.Reg ⊓ Bdl) X) (y : (c.Reg ⊓ Bdl) Y) (x' : (c.Reg ⊓ Bdl) X')
    (y' : (c.Reg ⊓ Bdl) Y') (p : 0 < r) (p' : 0 < r') (e : r * exc X Y = r' * exc X' Y')
    (h : ∀ J, c.Regular J → r * excMod J X Y = r' * excMod J X' Y') (v a) : r * excessAtDepth X Y v a = r' * excessAtDepth X' Y' v a := by
  have quant {X Y : L.Sub ι} {r t : ℝ} (x : (c.Reg ⊓ Bdl) X) (y : (c.Reg ⊓ Bdl) Y) (p : 0 < r) (l : t < r * exc X Y) :
      ∃ J, c.Regular J ∧ ∀ᵐ v, ∀ a ≥ 0, a < J v ↔ r * excessAtDepth X Y v a < t := by
    have l := lt_add_of_pos_right (sheafCorank (sheaf X ⊔ sheaf Y)) (sub_pos.2 ((div_lt_iff₀' p).2 l))
    refine ⟨_, c.C.regularLaws.quantile (Class.sup _ (images_sheaf x.1) (images_sheaf y.1)) l, ?_⟩
    filter_upwards [ae_lt_quantile_iff (sheaf X ⊔ sheaf Y)] with v h a q
    rw [h _ l a q, ← lt_div_iff₀' p, excAt_eq_sub x.2 y.2]; constructor <;> intro <;> linarith
  have key {X Y X' Y' : L.Sub ι} {r r' : ℝ} (x : (c.Reg ⊓ Bdl) X) (y : (c.Reg ⊓ Bdl) Y) (x' : (c.Reg ⊓ Bdl) X') (y' : (c.Reg ⊓ Bdl) Y')
      (p : 0 < r) (p' : 0 < r') (e : r * exc X Y = r' * exc X' Y') (h : ∀ J, c.Regular J → r * excMod J X Y = r' * excMod J X' Y') :
      ∀ᵐ v, ∀ a ≥ 0, r' * excessAtDepth X' Y' v a ≤ r * excessAtDepth X Y v a := by
    suffices ∀ t : ℚ, ∀ᵐ v, t < r * exc X Y → ∀ a ≥ 0, r * excessAtDepth X Y v a < t → r' * excessAtDepth X' Y' v a < t by
      filter_upwards [ae_all_iff.2 this] with v h a q
      by_contra! l
      obtain ⟨t, l, l'⟩ := exists_rat_btwn l
      exact l'.not_gt (h t (l'.trans_le (by grw [e, excessAt_le_excess])) a q l)
    refine fun t => eventually_imp_distrib_left.2 fun l => ?_
    obtain ⟨J, j, k⟩ := quant x y p l; obtain ⟨J', j', k'⟩ := quant x' y' p' (l.trans_eq e)
    have m := c.C.regularLaws.inf j j'
    have i {J} (j : c.Regular J) := ((integrable_excessUpToDepth X' Y' j.integrable).const_mul r').sub ((integrable_excessUpToDepth X Y j.integrable).const_mul r)
    have z {J} (j : c.Regular J) : ∫ v, (r' * excessUpToDepth X' Y' v (J v) - r * excessUpToDepth X Y v (J v)) = 0 := by
      rw [integral_sub ((integrable_excessUpToDepth _ _ j.integrable).const_mul _) ((integrable_excessUpToDepth _ _ j.integrable).const_mul _),
        integral_const_mul, integral_const_mul]; exact sub_eq_zero.2 (h J j).symm
    have lt : ∀ᵐ v, J' v < J v → r' * excessUpToDepth X' Y' v (J' v) - r * excessUpToDepth X Y v (J' v) < r' * excessUpToDepth X' Y' v (J v) - r * excessUpToDepth X Y v (J v) := by
      filter_upwards [k, k', j'.nonneg] with v k k' (n : 0 ≤ J' v) l
      have i (X Y : L.Sub ι) r := ((monotone_excAt X Y v).intervalIntegrable (μ := volume) (a := J' v) (b := J v)).const_mul r
      have := intervalIntegral.intervalIntegral_pos_of_pos_on ((i X' Y' r').sub (i X Y r)) (fun a m => sub_pos.2 <|
        ((k a (n.trans m.1.le)).1 m.2).trans_le (not_lt.1 (mt (k' a (n.trans m.1.le)).2 m.1.not_gt))) l
      rw [intervalIntegral.integral_sub (i ..) (i ..), intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        ← excTo_sub _ _ _ n l.le, ← excTo_sub _ _ _ n l.le] at this
      linarith
    have eq := (integral_eq_iff_of_ae_le (i m) (i j) (lt.mono fun v h => by
      obtain l | l := le_or_gt (J v) (J' v)
      · simp [l]
      · simpa only [Pi.sub_apply, Pi.inf_apply, min_eq_right l.le] using (h l).le)).1 ((z m).trans (z j).symm)
    filter_upwards [k, k', lt, eq] with v k k' lt eq a q l
    refine (k' a q).1 (((k a q).2 l).trans_le (not_lt.1 fun l => (lt l).ne ?_))
    simpa only [Pi.sub_apply, Pi.inf_apply, min_eq_right l.le] using eq
  refine excAt_of_excTo (fun a => congrFun ((((continuous_excTo_place X Y a).const_mul r).ae_eq_iff_eq volume
    ((continuous_excTo_place X' Y' a).const_mul r')).1 ?_) v) a
  filter_upwards [key x y x' y' p p' e h, key x' y' x y p' p e.symm fun J j => (h J j).symm] with v h h'
  simp only [excessUpToDepth, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioc fun a m => (h' a m.1.le).antisymm (h a m.1.le)

end GaussianFoundations.Crossings

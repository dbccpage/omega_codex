import Gln.GaussianModel.QuaternionForms.ValuedField.Law.Measure
import Gln.GaussianModel.QuaternionForms.Rings.IndependentCopies

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory Valued.LengthLaw
open scoped ENNReal

variable {E E' R : Type} [VField E] [VField E'] [NRing R] {a b e f : E} {a' : E'} {s s' r ε : ℝ} {n : ℕ} {ι : Type*}

theorem rks_idem_mul (h : e ⫫ a) (i : e * e = e) (k : 0 ≤ v e) (s : ℝ) : rks s (e * a) = ‖e‖ * rks s a := by
  obtain ⟨b, p, q⟩ := exists_splits_apart s h.symm
  have m {x : E} (h : x ⫫ e) y : e * x * (e * y) = e * (x * y) := by rw [h.comm.mul_mul_mul_comm, i]
  have r : e * a - e * a * (e * b) * (e * a) = e * (a - a * b * a) := by rw [m h.symm, m (by apart), mul_sub]
  have : Splits s (e * a) (e * b) := ⟨by rw [m q, m (by apart), p.quasi], m h.symm b ▸ v_mul_nonneg k p.left, m q a ▸ v_mul_nonneg k p.right,
    p.inv.trans (v_le_mul_left k _), r ▸ p.rest.trans (v_le_mul_left k _), r ▸ ((rks_int_mul_le k ..).trans p.null.le).antisymm (rks_nonneg ..)⟩
  rw [← this.rank, q.symm.rank_mul, p.rank]

theorem rks_const_mul (h : e ⫫ a) (m : e ∈ consts E) (s : ℝ) : rks s (e * a) = ‖e‖ * rks s a := by
  obtain ⟨d, ⟨k, q⟩, p⟩ := h.exists_fresh (CField.regular_const m) fun g e d ⟨k, q⟩ =>
    ⟨CField.smul_const g k, by simpa [e] using congrArg (g • ·) q⟩
  rw [← rank_quasi_mul q, ← rks_idem_mul (by apart) (by rw [mul_assoc, ← mul_assoc e, q]) (v_const_nonneg (mul_mem k m))]
  exact le_antisymm (by simpa only [← mul_assoc, q] using rks_int_mul_le (v_const_nonneg m) s (d * e * a))
    (mul_assoc d e a ▸ rks_int_mul_le (v_const_nonneg k) ..)

namespace Valued.LengthLaw

theorem exists_step (h : a ⫫ b) (k : s ≤ v a) (r u : ℝ) : ∃ c, c ⫫ b ∧ (∀ x, rks x c = rks (max x r) a - rks r a) ∧
    rks r a * rks (u - r) b + rks u (c * b) ≤ rks u (a * b) ∧ rks u (a * b) ≤ rks r a * rks (u - s) b + rks u (c * b) := by
  obtain ⟨c, p, q⟩ := exists_splits_apart r h
  have w := p.quasi
  have m : b ⫫ c * a := by apart
  have e := rks_add_of_blocks (a := a * c * a * b) (b := (a - a * c * a) * b) p.left p.right
    (by linear_combination (norm := noncomm_ring) a * w * a * b) (by linear_combination (norm := noncomm_ring) -a * w * a * b)
    (by rw [m.comm.right_comm]; linear_combination (norm := noncomm_ring) a * w * a * b)
    (by rw [m.comm.right_comm]; linear_combination (norm := noncomm_ring) -a * w * a * b) u
  rw [← add_mul, add_sub_cancel] at e
  refine ⟨a - a * c * a, by apart, p.rks_rest, ?_⟩
  simp only [e, add_le_add_iff_right, ← p.rank_right, ← rks_idem_mul m.symm p.idem_right p.right]
  exact ⟨by simpa [← mul_assoc, w] using rks_mul_le_of_left p.inv (u - r) (a * c * a * b),
    by simpa only [← mul_assoc] using rks_mul_le_of_left k u (c * a * b)⟩

theorem law_Ioc (a : E) (l : s ≤ r) : (law a).real (Ioc (s : EReal) r) = rks r a - rks s a := by
  rw [← Iic_sdiff_Iic, measureReal_sdiff (by simpa) measurableSet_Iic]
  simp [Measure.real, law_Iic]

def above (a b : E) (s u : ℝ) : ℝ := ((law a).prod (law b)).real {e | s < e.1 ∧ e.1 + e.2 ≤ u}

theorem le_of_add_le {x y : EReal} {u : ℝ} (h : s < x) (k : x + y ≤ u) : y ≤ (u - s : ℝ) :=
  not_lt.1 fun l => (EReal.add_lt_add h l).not_ge (by rwa [← EReal.coe_add, add_sub_cancel])

theorem measurableSet_add_le (u : ℝ) : MeasurableSet {e : EReal × EReal | e.1 + e.2 ≤ u} := measurableSet_le (by fun_prop) (by fun_prop)

theorem above_step (a b : E) (l : s ≤ r) (u : ℝ) : (rks r a - rks s a) * rks (u - r) b + above a b r u ≤ above a b s u ∧
    above a b s u ≤ (rks r a - rks s a) * rks (u - s) b + above a b r u := by
  have e (x : ℝ) : (rks r a - rks s a) * rks x b = ((law a).prod (law b)).real (Ioc (s : EReal) r ×ˢ Iic (x : EReal)) := by
    rw [measureReal_prod_prod, law_Ioc a l]; simp [Measure.real, law_Iic]
  simp only [e, above]
  constructor
  · rw [← measureReal_union' (Set.disjoint_left.2 fun e h k => h.1.2.not_gt k.1) (measurableSet_Ioc.prod measurableSet_Iic)]
    refine measureReal_mono (union_subset (fun e h => ⟨h.1.1, (add_le_add h.1.2 h.2).trans ?_⟩) fun e h => ⟨lt_of_le_of_lt (mod_cast l) h.1, h.2⟩)
    rw [← EReal.coe_add, add_sub_cancel]
  · refine le_trans (measureReal_mono fun e h => ?_) (measureReal_union_le ..)
    exact (le_or_gt e.1 r).imp (fun k => ⟨⟨h.1, k⟩, le_of_add_le h.1 h.2⟩) fun k => ⟨k, h.2⟩

theorem above_near (a b : E) (p : 0 < ε) (u : ℝ) (n : ℕ) : ∀ s (c : E), c ⫫ b → (∀ x, rks x c = rks (max x s) a - rks s a) →
    rks u (c * b) ≤ above a b s (u + ε) + rks (u - s - n * ε) b ∧ above a b s u ≤ rks (u + ε) (c * b) + rks (u - s - n * ε) b := by
  induction n with
  | zero =>
    refine fun s c h k => ⟨le_add_of_nonneg_of_le measureReal_nonneg ?_, le_add_of_nonneg_of_le (rks_nonneg ..) ?_⟩
    · simpa using rks_mul_le_of_left (le_v_of_rks (s := s) (a := c) (by simp [k])) u b
    · refine (measureReal_mono (s₂ := univ ×ˢ Iic ((u - s : ℝ) : EReal)) fun e h => ⟨trivial, le_of_add_le h.1 h.2⟩).trans ?_
      simp [Measure.real, law_Iic, -EReal.coe_sub]
  | succ n i =>
    intro s c h k
    have l : s ≤ s + ε := by linarith
    have step := exists_step h (le_v_of_rks (s := s) (by simp [k])) (s + ε)
    simp only [k, max_eq_left l, max_assoc, sub_sub_sub_cancel_right] at step
    rw [show u - s - (n + 1 : ℕ) * ε = u - (s + ε) - n * ε by push_cast; ring]
    constructor
    · obtain ⟨d, x, y, -, z⟩ := step u
      have := (above_step a b l (u + ε)).1
      rw [add_sub_add_right_eq_sub] at this
      linarith [(i _ d x y).1]
    · obtain ⟨d, x, y, z, -⟩ := step (u + ε)
      rw [add_sub_add_right_eq_sub] at z
      linarith [(i _ d x y).2, (above_step a b l u).2]

theorem rks_mul_near (h : a ⫫ b) (l : s < r) : rks s (a * b) ≤ ((law a).prod (law b)).real {e | e.1 + e.2 ≤ r} ∧
    ((law a).prod (law b)).real {e | e.1 + e.2 ≤ s} ≤ rks r (a * b) := by
  rw [le_iff_forall_pos_le_add, le_iff_forall_pos_le_add (b := rks _ _), ← forall₂_and]
  intro δ p
  obtain ⟨t, x⟩ := ((tendsto_rks_atBot a).eventually_lt_const (div_pos p three_pos)).exists
  obtain ⟨w, y⟩ := ((tendsto_rks_atBot b).eventually_lt_const (div_pos p three_pos)).exists
  obtain ⟨n, z⟩ := exists_lt_nsmul (sub_pos.2 l) (s - t - w)
  obtain ⟨c, q, k⟩ := exists_splits_apart t h
  obtain ⟨A, B⟩ := above_near a b (sub_pos.2 l) s n t (a - a * c * a) (by apart) q.rks_rest
  rw [add_sub_cancel] at A B
  have C : rks (s - t - n * (r - s)) b ≤ rks w b := rks_mono b (by rw [nsmul_eq_mul] at z; linarith)
  have D u : |rks u (a * b) - rks u ((a - a * c * a) * b)| ≤ rks t a := by
    grw [abs_rks_sub_le, ← sub_mul, sub_sub_cancel, ← q.rank_first, rks_le_rank, rank_mul_le_left]
  have F : above a b t r ≤ ((law a).prod (law b)).real {e | e.1 + e.2 ≤ r} := measureReal_mono fun e h => h.2
  have G : ((law a).prod (law b)).real {e | e.1 + e.2 ≤ s} ≤ ((law a).prod (law b)).real (Iic (t : EReal) ×ˢ univ) + above a b t s :=
    le_trans (measureReal_mono fun e h => (le_or_gt e.1 t).imp (⟨·, trivial⟩) (⟨·, h⟩)) (measureReal_union_le ..)
  have H : ((law a).prod (law b)).real (Iic (t : EReal) ×ˢ univ) = rks t a := by simp [Measure.real, law_Iic]
  constructor <;> linarith [abs_le.1 (D s), abs_le.1 (D r)]

end Valued.LengthLaw

theorem rks_mul_eq_law (h : a ⫫ b) (s : ℝ) : .ofReal (rks s (a * b)) = (law a).prod (law b) {e | e.1 + e.2 ≤ s} := by
  refine le_antisymm ?_ ((ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (rks_nonneg ..)).2 (le_rks_of_lt fun r l => (rks_mul_near h l).2))
  have := tendsto_measure_biInter_gt (μ := (law a).prod (law b)) (a := s) (fun r _ => (measurableSet_add_le r).nullMeasurableSet)
    (fun x y _ l e h => le_trans h (EReal.coe_le_coe l)) ⟨s + 1, lt_add_one s, measure_ne_top _ _⟩
  refine (ge_of_tendsto this (eventually_nhdsWithin_of_forall fun r l => ENNReal.ofReal_le_of_le_toReal (rks_mul_near h l).1)).trans
    (measure_mono fun e k => EReal.le_of_forall_lt_iff_le.1 fun r l => mem_iInter₂.1 k r (mod_cast l))

theorem law_mul (h : a ⫫ b) : law (a * b) = ((law a).prod (law b)).map fun e => e.1 + e.2 := by
  have m : Measurable fun e : EReal × EReal => e.1 + e.2 := by fun_prop
  have e (s : ℝ) : ((law a).prod (law b)).map (fun e => e.1 + e.2) (Iic (s : EReal)) = .ofReal (rks s (a * b)) :=
    (Measure.map_apply m measurableSet_Iic).trans (rks_mul_eq_law h s).symm
  have z {μ : Measure EReal} (e : ∀ s : ℝ, μ (Iic (s : EReal)) = .ofReal (rks s (a * b))) : μ (Iic ⊥) = 0 := by
    simpa using ge_of_tendsto' (ENNReal.tendsto_ofReal (tendsto_rks_atBot (a * b))) fun s => e s ▸ measure_mono (s := {⊥}) (by simp)
  refine Measure.ext_of_Iic _ _ fun s => ?_
  induction s with
  | bot => rw [z e, z (law_Iic _)]
  | coe s => rw [e, law_Iic]
  | top => simp [Measure.map_apply m]

theorem mul_le_rks_mul (h : a ⫫ b) (s r : ℝ) : rks s a * rks r b ≤ rks (s + r) (a * b) := by
  rw [← ENNReal.ofReal_le_ofReal_iff (rks_nonneg ..), rks_mul_eq_law h, ENNReal.ofReal_mul (rks_nonneg ..), ← law_Iic, ← law_Iic, ← Measure.prod_prod]
  exact measure_mono fun e h => add_le_add (α := EReal) h.1 h.2

theorem rks_mul_le_of_apart (h : a ⫫ b) (s r : ℝ) : rks (s + r) (a * b) ≤ 1 - (1 - rks s a) * (1 - rks r b) := by
  rw [le_sub_comm, ← ENNReal.ofReal_le_ofReal_iff (by simp), ENNReal.ofReal_mul (by simp)]
  simp only [← law_Ioi, ← Measure.prod_prod, law_mul h]
  exact le_trans (measure_mono fun e h => EReal.add_lt_add h.1 h.2) (Measure.le_map_apply (by fun_prop) _)

theorem rks_mul_le_mul (h : a ⫫ b) (p : s ≤ v a) (q : r ≤ v b) (u : ℝ) : rks u (a * b) ≤ rks (u - r) a * rks (u - s) b := by
  rw [← ENNReal.ofReal_le_ofReal_iff (by simp [mul_nonneg]), rks_mul_eq_law h, ENNReal.ofReal_mul (rks_nonneg ..), ← law_Iic, ← law_Iic,
    ← Measure.prod_prod]
  refine measure_mono_ae ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (le_v_iff_law.1 p), Measure.quasiMeasurePreserving_snd.ae (le_v_iff_law.1 q)] with e x y k
  have l {x : EReal} {s : ℝ} (l : x + s ≤ e.1 + e.2) : x ≤ (u - s : ℝ) := (EReal.le_sub_iff_add_le (b := s) (c := u) (by simp) (by simp)).2 (l.trans k)
  exact ⟨l (by gcongr), l (by rw [add_comm]; gcongr)⟩

theorem rks_zero_mul (h : a ⫫ b) (p : 0 ≤ v a) (q : 0 ≤ v b) : rks 0 (a * b) = rks 0 a * rks 0 b :=
  le_antisymm (by simpa using rks_mul_le_mul (s := 0) (r := 0) h p q 0) (by simpa using mul_le_rks_mul h 0 0)

theorem v_mul_of_apart (h : a ⫫ b) (p : a ≠ 0) (q : b ≠ 0) : v (a * b) = v a + v b := by
  refine (EReal.le_add_of_forall_gt (.inr (by simpa)) (.inl (by simpa)) fun x k y l => ?_).antisymm (v_add_v_le a b)
  obtain ⟨s, k, k'⟩ := EReal.exists_between_coe_real k
  obtain ⟨r, l, l'⟩ := EReal.exists_between_coe_real l
  have pos {s : ℝ} {a : E} (l : v a < s) : 0 < rks s a := (rks_nonneg ..).lt_of_ne' fun z => l.not_ge (le_v_of_rks z)
  exact le_trans (not_lt.1 fun z => ((mul_pos (pos k) (pos l)).trans_le (mul_le_rks_mul h s r)).ne' (rks_eq_zero z)) (add_le_add k'.le l'.le)

theorem rks_mix (i : e * e = e) (k : 0 ≤ v e) (p : e ⫫ a) (q : e ⫫ b) (s : ℝ) :
    rks s (e * a + (1 - e) * b) = ‖e‖ * rks s a + (1 - ‖e‖) * rks s b := by
  have j : (1 - e) * (1 - e) = 1 - e := IsIdempotentElem.one_sub i
  rw [rks_add_of_blocks k k (by rw [← mul_assoc, i]) (by simp [← mul_assoc, mul_sub, i]) (by rw [p.symm.comm.right_comm, i])
    (by rw [q.symm.comm.right_comm]; simp [sub_mul, i]), rks_idem_mul p i k, rks_idem_mul (by apart) j (le_v_sub v_one.ge k), rank_one_sub i]

theorem lenTo_mix (i : e * e = e) (k : 0 ≤ v e) (p : e ⫫ a) (q : e ⫫ b) (s : ℝ) :
    lenTo s (e * a + (1 - e) * b) = ‖e‖ * lenTo s a + (1 - ‖e‖) * lenTo s b := by
  rcases le_total s 0 with l | l
  · simp [lenTo_of_nonpos l]
  simp only [lenTo_eq l, area, rks_mix i k p q, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add ((integrable_rks a 0 s).const_mul _) ((integrable_rks b 0 s).const_mul _)]
  ring

theorem len_mix (i : e * e = e) (k : 0 ≤ v e) (p : e ⫫ a) (q : e ⫫ b) :
    len (e * a + (1 - e) * b) = .ofReal ‖e‖ * len a + .ofReal (1 - ‖e‖) * len b := by
  refine tendsto_nhds_unique (tendsto_lenTo _) (((ENNReal.Tendsto.const_mul (tendsto_lenTo a) (.inr ENNReal.ofReal_ne_top)).add
    (ENNReal.Tendsto.const_mul (tendsto_lenTo b) (.inr ENNReal.ofReal_ne_top))).congr fun s => ?_)
  have l := sub_nonneg.2 (rank_le_one e)
  rw [lenTo_mix i k p q, ENNReal.ofReal_add (by simp [mul_nonneg]) (mul_nonneg l (by simp)), ENNReal.ofReal_mul l, ENNReal.ofReal_mul (by simp)]

theorem within_mix (i : e * e = e) (k : 0 ≤ v e) (p : e ⫫ a) (q : e ⫫ b) (ha : Within s s' a) (hb : Within s s' b) :
    Within s s' (e * a + (1 - e) * b) :=
  within_iff_rks.2 ⟨le_v_add (ha.le.trans (v_le_mul_left k _)) (hb.le.trans (v_le_mul_left (le_v_sub v_one.ge k) _)),
    by simp [rks_mix i k p q, ha.rks_eq_one, hb.rks_eq_one]⟩

variable (E) in
theorem exists_within_mean (l : s < r) (l' : r < s') : ∃ a : E, Within s s' a ∧ mean a = r := by
  obtain ⟨a, h⟩ := exists_within E l
  obtain ⟨b, k⟩ := exists_within E l'
  obtain ⟨t, u, p, q, w, z⟩ := Icc_subset_segment (𝕜 := ℝ) ⟨h.mean_mem.2, k.mean_mem.1⟩
  obtain ⟨c, i, rfl⟩ := exists_idempotent (Const E) p (by linarith)
  obtain ⟨g, x⟩ := exists_apart_copy (c : E) (a, b)
  obtain ⟨x, y⟩ := apart_prod.1 x
  have j : g • (c : E) * g • (c : E) = g • (c : E) := by rw [← smul_mul', ← Const.coe_mul, i]
  have o : 0 ≤ v (g • (c : E)) := by simp [v_const_nonneg]
  replace h := h.mono le_rfl l'.le
  replace k := k.mono l.le le_rfl
  have m := within_mix j o x y h k
  refine ⟨_, m, ?_⟩
  simp only [← z, m.mean_eq, h.mean_eq, k.mean_eq, rks_mix j o x y, intervalIntegral.integral_const_mul, eq_sub_of_add_eq' w, smul_eq_mul,
    intervalIntegral.integral_add ((integrable_rks a s s').const_mul _) ((integrable_rks b s s').const_mul _), rank_smul, Const.rank_coe]
  ring

end QuaternionForms

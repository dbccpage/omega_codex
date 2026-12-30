import Gln.GaussianModel.QuaternionForms.ValuedField.Row.GenericMaps
import Gln.GaussianModel.QuaternionForms.ValuedField.Law.Results

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory

variable {E E' k K R : Type} [VField E] [VField E'] [NRing k] [OpField K] [NRing R] {β ι : Type*} [MulAction 𝔖 β] {z : β} {s s' r : ℝ} {n : ℕ}
  {a b c d d' : E}

namespace IsRow

theorem symm (h : IsRow a b d) : IsRow b a d := let ⟨x, y, p, q, e⟩ := h.span; ⟨h.right, h.left, y, x, q, p, e.trans (add_comm ..)⟩
theorem of_divides (h : a ∣ᵥ b) : IsRow a b a := ⟨.refl a, h, 1, 0, by simp⟩

theorem divides (h : IsRow a b d) (p : c ∣ᵥ a) (q : c ∣ᵥ b) : c ∣ᵥ d := let ⟨_, _, x, y, e⟩ := h.span; e ▸ (p.mul_right x).add (q.mul_right y)

theorem smul (h : IsRow a b d) (g : 𝔖) : IsRow (g • a) (g • b) (g • d) :=
  let ⟨x, y, p, q, e⟩ := h.span; ⟨h.left.smul g, h.right.smul g, g • x, g • y, by simp [p, q, e]⟩

theorem map (h : IsRow a b d) (φ : E →ᵥ E') : IsRow (φ a) (φ b) (φ d) :=
  let ⟨x, y, p, q, e⟩ := h.span; ⟨h.left.map φ, h.right.map φ, φ x, φ y, by simp [p, q, e]⟩

theorem point {a b d : 𝒪 E} (h : IsRow (a : E) b d) (x : 𝒪 E →ᵣ 𝒪 E') : IsRow (x a : E') (x b) (x d) := by
  obtain ⟨y, w, p, q, e⟩ := h.span
  exact ⟨𝒪.coe_divides.2 (map_dvd x (𝒪.coe_divides.1 h.left)), 𝒪.coe_divides.2 (map_dvd x (𝒪.coe_divides.1 h.right)),
    x (.mk y p), x (.mk w q), by simp [show d = a * .mk y p + b * .mk w q from 𝒪.ext e]⟩

theorem mul_left (h : IsRow a b d) (c : E) : IsRow (c * a) (c * b) (c * d) :=
  let ⟨x, y, p, q, e⟩ := h.span; ⟨h.left.mul_left c, h.right.mul_left c, x, y, p, q, by simp [e, mul_add, mul_assoc]⟩

theorem v_eq (h : IsRow a b d) : v d = min (v a) (v b) := by
  refine (le_min h.left.v_le h.right.v_le).antisymm ?_
  obtain ⟨x, y, p, q, rfl⟩ := h.span
  exact le_v_add (min_le_of_left_le (v_le_mul_right p a)) (min_le_of_right_le (v_le_mul_right q b))

theorem rks_unique (h : IsRow a b d) (k : IsRow a b d') (s : ℝ) : rks s d = rks s d' :=
  ((h.divides k.left k.right).rks_le s).antisymm ((k.divides h.left h.right).rks_le s)

theorem rks_le_add (h : IsRow a b d) (s : ℝ) : rks s d ≤ rks s a + rks s b :=
  let ⟨_, _, p, q, e⟩ := h.span; e ▸ (rks_add_le ..).trans (add_le_add (rks_mul_int_le p ..) (rks_mul_int_le q ..))

theorem rks_eq_left (h : IsRow a b d) (k : rks s b = 0) : rks s d = rks s a := le_antisymm (by simpa [k] using h.rks_le_add s) (h.left.rks_le s)

theorem rks_eq (h : IsRow a b d) (p : a ⫫ b) (s : ℝ) : 1 - rks s d = (1 - rks s a) * (1 - rks s b) := by
  obtain ⟨a', S, q⟩ := exists_splits_apart s p
  obtain ⟨b', T, o⟩ := exists_splits_apart s (p.prod q).symm
  obtain ⟨o, o'⟩ := apart_prod.1 o
  have ap : 1 - a * a' ⫫ 1 - b * b' := by apart
  have i := (IsIdempotentElem.one_sub S.idem_left).mul_of_commute ap.commute (IsIdempotentElem.one_sub T.idem_left)
  have ia : 0 ≤ v (1 - a * a') := le_v_sub (by simp) S.left
  have ib : 0 ≤ v (1 - b * b') := le_v_sub (by simp) T.left
  suffices rks s d = ‖1 - (1 - a * a') * (1 - b * b')‖ by
    rw [this, rank_one_sub i, ap.rank_mul, rank_one_sub S.idem_left, rank_one_sub T.idem_left, S.rank_left, T.rank_left]; ring
  apply le_antisymm
  · obtain ⟨x, y, p, q, rfl⟩ := h.span
    have z {l m r : E} (p : 0 ≤ v l) (q : 0 ≤ v r) (e : rks s m = 0) : rks s (l * m * r) = 0 :=
      le_antisymm (e ▸ (rks_mul_int_le q ..).trans (rks_int_mul_le p ..)) (rks_nonneg ..)
    refine le_trans (le_of_eq ?_) ((rks_le_rank s _).trans (rank_mul_le_left _ (a * x + b * y)))
    symm
    rw [← rks_add_of_rks_eq_zero (z ib p S.null), ← rks_add_of_rks_eq_zero (z ia q T.null)]
    congr 1; linear_combination (norm := noncomm_ring) -ap.commute.eq * a * x
  · obtain ⟨x, p, e⟩ := h.left; obtain ⟨y, q, f⟩ := h.right
    rw [← rks_idem i.one_sub le_rfl]
    convert rks_mul_le_of_right (le_v_add ((S.inv.trans (v_le_mul_left p _)).trans (v_le_mul_right ib _)) (T.inv.trans (v_le_mul_left q _))) 0 d using 2
    · linear_combination (norm := noncomm_ring) e * a' * (1 - b * b') + f * b'
    · simp

theorem add_le_lenTo (h : IsRow a b d) (p : 0 ≤ s) : lenTo s a + lenTo s b ≤ lenTo s d + s := by
  have i (a : E) : IntervalIntegrable (rks · a) volume 0 s := (monotone_rks a).intervalIntegrable
  have e (a : E) : lenTo s a = s - ∫ r in 0..s, rks r a := by
    rw [lenTo, ← intervalIntegral.integral_of_le p, intervalIntegral.integral_sub (by simp) (i a)]; simp
  have := intervalIntegral.integral_mono p (i d) ((i a).add (i b)) h.rks_le_add
  rw [intervalIntegral.integral_add (i a) (i b)] at this
  simp only [e]; linarith

theorem poleAt_le (h : IsRow a b d) (s : ℝ) : poleAt s d ≤ poleAt s a + poleAt s b :=
  let ⟨_, _, p, q, e⟩ := h.span
  e ▸ (poleAt_add_le ..).trans (add_le_add (poleAt_le_of_rks fun _ _ => rks_mul_int_le p ..) (poleAt_le_of_rks fun _ _ => rks_mul_int_le q ..))

theorem within (h : IsRow a b d) (p : r ≤ v a) (w : Within s s' b) : Within (min r s) s' d :=
  within_iff_rks.2 ⟨h.v_eq ▸ le_min (le_v_of_le p (min_le_left ..)) (le_v_of_le w.le (min_le_right ..)),
    (rks_le_one ..).antisymm (w.rks_eq_one le_rfl ▸ h.right.rks_le s')⟩

theorem lenTo_le_len (h : IsRow a b d) (p : s ≤ v b) : .ofReal (lenTo s a) ≤ len d :=
  (ENNReal.ofReal_le_ofReal (lenTo_le_of_rks fun _ _ l => (h.rks_eq_left (rks_eq_zero_of_le p l)).le)).trans (QuaternionForms.lenTo_le_len s d)

theorem len_le_lenTo (h : IsRow a b d) (w : Within s s' b) : len d ≤ .ofReal (lenTo s' a) := by
  rw [len_eq_lenTo ((rks_le_one ..).antisymm (w.rks_eq_one le_rfl ▸ h.right.rks_le s'))]
  exact ENNReal.ofReal_le_ofReal (h.left.lenTo_le s')

theorem of_one (h : IsRow 1 a d) : IsUnit d ∧ 0 ≤ v (Ring.inverse d) ∧ 0 ≤ v (Ring.inverse d * a) ∧ len (Ring.inverse d) = pole a := by
  obtain ⟨x, -, e⟩ := h.left
  have u := IsUnit.of_mul_eq_one x e.symm
  refine ⟨u, by simpa using (divides_iff_inverse u).1 h.left, (divides_iff_inverse u).1 h.right, ?_⟩
  rw [len_eq_pole (Ring.inverse_mul_cancel d u)]
  exact le_antisymm (by simpa [← pole_eq_poleAt] using h.poleAt_le 0) (poleAt_le_of_rks fun r _ => h.right.rks_le r)

theorem le_lenTo_isPow {a' b' : E} (h : IsRow a' b' d) (p : IsPow a n a') (q : IsPow b n b') (ha : 0 ≤ v a) (hb : 0 ≤ v b) (l : 0 ≤ r) (s : ℝ) :
    min (n * min (lenTo r a) (lenTo r b)) s - 2 * r * √n ≤ lenTo s d := by
  set t := min (n * min (lenTo r a) (lenTo r b)) s
  obtain o | o := le_total t 0
  · linarith [lenTo_nonneg s d, show 0 ≤ r * √n by positivity]
  have x := p.le_lenTo ha l t; have y := q.le_lenTo hb l t
  rw [min_eq_right (min_le_of_left_le (by gcongr; simp))] at x y
  linarith [h.add_le_lenTo o, lenTo_mono d (show t ≤ s from min_le_right ..)]

end IsRow

theorem exists_fraction_left (a : E) : ∃ d, IsUnit d ∧ 0 ≤ v d ∧ 0 ≤ v (d * a) ∧ len d = pole a ∧ IsRow d (d * a) 1 := by
  obtain ⟨d, h⟩ := exists_isRow 1 a
  obtain ⟨u, p, q, e⟩ := h.of_one
  exact ⟨_, u.ringInverse, p, q, e, by simpa [Ring.inverse_mul_cancel d u] using h.mul_left (Ring.inverse d)⟩

theorem exists_fraction_right (a : E) : ∃ d, IsUnit d ∧ 0 ≤ v d ∧ 0 ≤ v (a * d) ∧ len d = pole a := by
  obtain ⟨γ, h⟩ := (CField.serves E).exists_generic (A := {1, a}) (by simp)
  obtain ⟨x, y, p, q, e, f⟩ := h.ofConst.column_int
  refine ⟨x, .of_mul_eq_one _ e.symm, p, by rwa [f, mul_assoc, mul_eq_one_symm e.symm, mul_one], (len_eq_pole e.symm).trans (le_antisymm ?_ ?_)⟩
  · grw [pole_add_le, pole_mul_le, 𝒪.pole_coe]; simp
  · nth_rw 1 [f]; exact poleAt_le_of_rks fun _ _ => rks_int_mul_le q ..

theorem exists_within_of_divides (n : a ≠ 0) (h : ∀ g : 𝔖, a ∣ᵥ g • a) : ∃ s, Within s s a := by
  obtain ⟨g, p⟩ := exists_apart_copy a a
  have e (s : ℝ) (l : v a < s) : rks s a = 1 :=
    mul_left_cancel₀ (mt le_v_of_rks l.not_ge) (by have := (IsRow.of_divides (h g)).rks_eq p.symm s; rw [rks_smul] at this; linarith)
  induction q : v a using EReal.rec with
  | bot => simpa [e, q] using tendsto_rks_atBot a
  | top => exact (n (v_eq_top.1 q)).elim
  | coe s =>
    exact ⟨s, within_iff_rks.2 ⟨q.ge, tendsto_nhds_unique ((tendsto_rks_right s a).mono_left (nhdsWithin_mono s Ioi_subset_Ici_self))
      (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun r l => (e r (by simpa [q] using l)).symm))⟩⟩

end QuaternionForms

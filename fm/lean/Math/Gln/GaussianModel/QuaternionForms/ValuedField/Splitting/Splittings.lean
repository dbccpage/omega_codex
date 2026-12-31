import Gln.GaussianModel.QuaternionForms.ValuedField.Splitting.Divisibility

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology

variable {E E' K : Type} [VField E] [VField E'] [OpField K] {a b c d e f : E} {s s' r r' ε : ℝ} {t : EReal} {n : ℕ}
  {β ι : Type*} [MulAction 𝔖 β] {z : β}

open Valued.Basic

namespace Valued.Basic

theorem corner {R : Type*} [Semigroup R] {e a : R} (i : e * e = e) (h : e * a * e = a) : e * a = a ∧ a * e = a :=
  ⟨by rw [← h]; simp only [← mul_assoc, i], by rw [← h]; simp only [mul_assoc, i]⟩

theorem mul_eq_zero_of_complementary_corner {R : Type*} [Ring R] {e a : R} (i : e * e = e) (h : (1 - e) * a * (1 - e) = a) : e * a = 0 ∧ a * e = 0 := by
  simpa [sub_mul, mul_sub] using corner (IsIdempotentElem.one_sub i) h

theorem assoc {R : Type*} [Semigroup R] {a b c : R} (h : a * b = c) (x : R) : x * a * b = x * c := by rw [mul_assoc, h]

theorem assoc₃ {R : Type*} [Semigroup R] {a b c d : R} (h : a * b * c = d) (x : R) : x * a * b * c = x * d := by simp only [← h, mul_assoc]

end Valued.Basic

theorem within_one_sub (h : 0 < v a) : Within 0 0 (1 - a) := by
  have key (s : ℝ) (p : 0 < s) : Within 0 s (1 - a) := by
    obtain ⟨g, g', vg, wg, vg', wg', e, m, i, x, y, b, q, cx, cy, xb, vb, vy, -⟩ := VField.isValuation.split (1 - a) s
    obtain ⟨-, xe⟩ := corner i cx
    obtain ⟨-, ye⟩ := mul_eq_zero_of_complementary_corner i cy
    have k : 0 < v (g * g' * (1 - e)) := by
      rw [show g * g' * (1 - e) = y + g * a * (g' * (1 - e)) by linear_combination (norm := noncomm_ring) q * (1 - e) - xe - ye]
      exact lt_v_add ((EReal.coe_pos.2 p).trans_le vy) (h.trans_le (le_v_mid vg le_rfl (v_mul_nonneg vg' (int_one_sub (v_const_nonneg m)))))
    replace k : 0 < v (1 - e) := by simpa [mul_assoc] using k.trans_le (v_le_mul_left (v_mul_nonneg wg' wg) _)
    obtain rfl : 1 = e := sub_eq_zero.1 (by_contra fun n => k.ne' (v_const (sub_mem (one_mem _) m) n))
    rw [mul_one] at ye
    rw [ye, add_zero] at q
    refine within_of_mul_eq_one (b := g' * b * g) ?_ (int_one_sub h.le) (le_v_mid vg' vb vg)
    rw [← mul_assoc, mul_eq_one_comm]; simp only [← mul_assoc, q, xb]
  refine ⟨(key 1 one_pos).unit, int_one_sub h.le, le_v_of_forall_lt fun r l => ?_⟩
  simpa using (key (-r) (by linarith)).inv

theorem rks_idem (i : e * e = e) (l : 0 ≤ s) : rks s e = ‖e‖ := by
  refine (rks_le_rank s e).antisymm (le_trans (le_rks fun b h => ?_) (rks_mono e l))
  have := norm_add_le (1 - e) (e - b)
  rw [sub_add_sub_cancel, isUnit_iff_rank.1 (within_one_sub h).unit, rank_one_sub i] at this
  linarith

namespace Valued.Basic

theorem rank_le_rks (i : e * e = e) (q : a * b = e) (h : (-s : ℝ) ≤ v b) : ‖e‖ ≤ rks s a := by
  simpa [q, rks_idem i] using rks_mul_le_of_right h 0 a

theorem rank_le_rks' (i : e * e = e) (q : b * a = e) (h : (-s : ℝ) ≤ v b) : ‖e‖ ≤ rks s a := by
  simpa [q, rks_idem i] using rks_mul_le_of_left h 0 a

theorem splits_conj {g g' k k' : E} (h : Splits s a b) (i : k * g = 1) (j : g' * k' = 1) (vg : 0 ≤ v g) (vg' : 0 ≤ v g') (vk : 0 ≤ v k)
    (vk' : 0 ≤ v k') : Splits s (g * a * g') (k' * b * k) := by
  have q : g * a * g' - g * a * g' * (k' * b * k) * (g * a * g') = g * (a - a * b * a) * g' := by
    simp [← mul_assoc, assoc i, assoc j, mul_sub, sub_mul]
  refine ⟨by simp [← mul_assoc, assoc i, assoc j, assoc₃ h.quasi], ?_, ?_, le_v_mid vk' h.inv vk, q ▸ le_v_mid vg h.rest vg', ?_⟩
  · simpa [← mul_assoc, assoc j] using le_v_mid vg h.left vk
  · simpa [← mul_assoc, assoc i] using le_v_mid vk' h.right vg'
  · rw [q]; exact le_antisymm ((rks_mul_int_le vg' ..).trans ((rks_int_mul_le vg ..).trans h.null.le)) (rks_nonneg ..)

theorem exists_splits_const (s : ℝ) (a : E) : ∃ b g e, Splits s a b ∧ Within 0 0 g ∧ e ∈ consts E ∧ e * e = e ∧ a * b * g = g * e := by
  obtain ⟨g, g', vg, wg, vg', wg', e, m, i, x, y, b, q, cx, cy, xb, vb, vy, cl⟩ := VField.isValuation.split a s
  obtain ⟨ex, xe⟩ := corner i cx
  obtain ⟨ey, ye⟩ := mul_eq_zero_of_complementary_corner i cy
  have ve := v_const_nonneg m
  have bx : e * b * x = e := by
    have := mul_eq_one_symm (a := x + (1 - e)) (b := e * b * e + (1 - e)) (by simp [mul_add, add_mul, mul_sub, sub_mul, ← mul_assoc, i, xe, xb])
    linear_combination (norm := simp [mul_add, add_mul, mul_sub, sub_mul, i, assoc i, ex, assoc ex]) this
    abel
  have l : (x + y) * (e * b * e) = e := by simp [add_mul, ← mul_assoc, xe, ye, xb, i]
  have r : e * b * e * (x + y) = e := by simp [mul_add, assoc ex, assoc ey, bx]
  have w : x + y - (x + y) * (e * b * e) * (x + y) = y := by rw [l]; simp [mul_add, ex, ey]
  have h : Splits s (x + y) (e * b * e) := ⟨by simp only [r, ← mul_assoc, i], by rwa [l], by rwa [r], le_v_mid ve vb ve, by rwa [w], by
    rw [w]; exact closure_minimal (t := {y | rks s y = 0}) (fun _ => rks_eq_zero) (isClosed_eq (continuous_rks s) continuous_const) cl⟩
  obtain rfl : a = ↑g⁻¹ * (x + y) * ↑g'⁻¹ := by simp [← q, mul_assoc]
  exact ⟨_, _, e, splits_conj h g.mul_inv g'.inv_mul wg wg' vg vg', within_of_mul_eq_one g.inv_mul wg (by simpa), m, i,
    by simpa [mul_assoc] using l⟩

end Valued.Basic

theorem rks_of_regular (h : 0 ≤ v b) (q : a * b * a = a) (l : 0 ≤ s) : rks s a = ‖a‖ := by
  refine (rks_le_rank s a).antisymm ?_
  rw [← rank_mul_quasi q, ← rks_idem (by rw [← mul_assoc, q]) l]; exact rks_mul_int_le h s a

theorem rks_const (m : a ∈ consts E) (l : 0 ≤ s) : rks s a = ‖a‖ := let ⟨_, k, q⟩ := CField.regular_const m; rks_of_regular (v_const_nonneg k) q l

theorem NHom.rks_field (φ : K →ᵣ 𝒪 E) (a : K) (l : 0 ≤ s) : rks s (φ a : E) = ‖a‖ := by
  obtain ⟨b, q⟩ := OpField.regular a
  rw [rks_of_regular (φ b).v_nonneg (by simpa using congrArg (fun x => (φ x : E)) q) l, φ.rank_coe_map]

theorem rks_one : rks s (1 : E) = if 0 ≤ s then 1 else 0 := by
  split_ifs with h
  · simp [rks_idem (mul_one (1 : E)) h]
  · exact rks_eq_zero (by simpa using h)

theorem exists_splits (s : ℝ) (a : E) : ∃ b, Splits s a b := let ⟨b, _, _, h, _⟩ := exists_splits_const s a; ⟨b, h⟩
theorem Splits.idem_left (h : Splits s a b) : a * b * (a * b) = a * b := by rw [← mul_assoc, assoc₃ h.quasi]
theorem Splits.idem_right (h : Splits s a b) : b * a * (b * a) = b * a := by rw [← mul_assoc, h.quasi]

theorem Splits.rank_first (h : Splits s a b) : ‖a * b * a‖ = rks s a := by
  refine le_antisymm ((rank_mul_le_left ..).trans (rank_le_rks h.idem_left rfl h.inv)) ?_
  simpa [← rks_add_of_rks_eq_zero h.null (a * b * a)] using rks_le_rank s (a * b * a)

theorem Splits.rank_left (h : Splits s a b) : ‖a * b‖ = rks s a := (rank_le_rks h.idem_left rfl h.inv).antisymm (h.rank_first ▸ rank_mul_le_left ..)

theorem Splits.rank (h : Splits s a b) : ‖b‖ = rks s a := (rank_quasi_mul h.quasi).symm.trans h.rank_left

theorem Splits.rank_right (h : Splits s a b) : ‖b * a‖ = rks s a := (rank_mul_quasi h.quasi).trans h.rank
theorem Splits.rank_rest (h : Splits s a b) : ‖a - a * b * a‖ = ‖a‖ - rks s a := by rw [← one_sub_mul, rank_one_sub_mul h.idem_left rfl, h.rank_left]

theorem Splits.smul (h : Splits s a b) (g : 𝔖) : Splits s (g • a) (g • b) := by
  obtain ⟨_, _, _, _, _, _⟩ := h
  constructor <;> simp only [← smul_mul', ← smul_sub, v_smul, rks_smul, *]

theorem Splits.map (h : Splits s a b) (φ : E →ᵥ E') : Splits s (φ a) (φ b) := by
  have k : rks s (φ (a - a * b * a)) = 0 := le_antisymm (h.null ▸ le_rks fun x l =>
    (rks_le (b := φ x) (by simpa) _).trans (by rw [← map_sub, φ.rank_map])) (rks_nonneg ..)
  obtain ⟨_, _, _, _, _, _⟩ := h
  constructor <;> simp only [← map_mul, ← map_sub, φ.v_map, *]

theorem exists_splits_apart (s : ℝ) (h : a ⫫ z) : ∃ b, Splits s a b ∧ b ⫫ z := by
  obtain ⟨b, p⟩ := exists_splits s a
  obtain ⟨g, i, k⟩ := h.exists_copy b
  exact ⟨_, i ▸ p.smul g, k⟩

@[simp] theorem ValuedFieldHom.rks_map (φ : E →ᵥ E') : rks s (φ a) = rks s a := by
  obtain ⟨b, h⟩ := exists_splits s a
  rw [← h.rank, ← (h.map φ).rank, φ.rank_map]

theorem exists_le_v_rank (s : ℝ) (a : E) : ∃ b, s ≤ v b ∧ rks s b = 0 ∧ ‖a - b‖ = rks s a :=
  let ⟨_, h⟩ := exists_splits s a; ⟨_, h.rest, h.null, by rw [sub_sub_cancel, h.rank_first]⟩

theorem le_v_of_rks (h : rks s a = 0) : s ≤ v a := by
  obtain ⟨b, l, -, k⟩ := exists_le_v_rank s a
  rwa [norm_sub_eq_zero_iff.1 (k.trans h)]

theorem Valued.Basic.le_v_iff : t ≤ v a ↔ ∀ r : ℝ, r < t → rks r a = 0 :=
  ⟨fun h _ l => rks_eq_zero (l.trans_le h), fun h => EReal.ge_of_forall_gt_iff_ge.1 fun r l => le_v_of_rks (h r l)⟩

theorem le_v_iff_rks : s ≤ v a ↔ ∀ r < s, rks r a = 0 := by simp [le_v_iff]

theorem isClosed_le_v (t : EReal) : IsClosed {a : E | t ≤ v a} := by
  simp only [le_v_iff, ofPred_forall]
  exact isClosed_iInter fun r => isClosed_iInter fun _ => isClosed_eq (continuous_rks r) continuous_const

theorem tendsto_rks_atTop (a : E) : Tendsto (rks · a) atTop (𝓝 ‖a‖) := by
  obtain ⟨b, q⟩ := OpField.regular a
  have := ((tendsto_rks_atBot b).comp tendsto_neg_atTop_atBot).const_sub ‖a‖
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (sub_zero ‖a‖ ▸ this :) tendsto_const_nhds (fun s => ?_) fun s => rks_le_rank s a
  simpa [rks_idem (e := a * b) (by rw [← mul_assoc, q]), rank_mul_quasi q] using rks_mul_le s (-s) a b

theorem eq_zero_of_rks (h : ∀ s, rks s a = 0) : a = 0 := by simpa [h, eq_comm (a := (0 : ℝ))] using tendsto_rks_atTop a
@[simp] theorem v_eq_top : v a = ⊤ ↔ a = 0 := ⟨fun h => eq_zero_of_rks fun _ => rks_eq_zero (by simp [h]), fun h => by simp [h]⟩
theorem eq_zero_of_forall_le_v (h : ∀ s : ℝ, s ≤ v a) : a = 0 := eq_zero_of_rks fun s => rks_eq_zero_of_le (h _) (lt_add_one s)

theorem rks_sylvester (s r : ℝ) (a b : E) : rks s a + rks r b ≤ 1 + rks (s + r) (a * b) := by
  obtain ⟨x, h⟩ := exists_splits s a
  have p := rks_add_le r (x * (a * b)) ((1 - x * a) * b)
  have q := rks_mul_le_of_left h.inv r (a * b)
  have k := (rks_le_rank r _).trans (rank_mul_le_left (1 - x * a) b)
  rw [show x * (a * b) + (1 - x * a) * b = b by noncomm_ring] at p
  rw [rank_one_sub h.idem_right, h.rank_right] at k
  rw [sub_neg_eq_add, add_comm] at q
  linarith

theorem rks_add_rks_inverse_le (i : a * b = 1) (l : s + r < 0) : rks s a + rks r b ≤ 1 := by simpa [i, rks_one, l.not_ge] using rks_sylvester s r a b

theorem le_rks_add_rks_inverse (i : a * b = 1) (l : 0 ≤ s + r) : 1 ≤ rks s a + rks r b := by simpa [i, rks_one, l] using rks_mul_le s r a b

theorem rks_eq_one_iff : rks s a = 1 ↔ IsUnit a ∧ (-s : ℝ) ≤ v (Ring.inverse a) := by
  refine ⟨fun k => ?_, fun ⟨u, h⟩ => (rks_le_one s a).antisymm (by simpa using rank_le_rks (mul_one 1) (Ring.mul_inverse_cancel a u) h)⟩
  obtain ⟨b, h⟩ := exists_splits s a
  have i : a * b = 1 := (isUnit_iff_rank.2 (h.rank.trans k)).mul_left_cancel (by rw [← mul_assoc, h.quasi, mul_one])
  exact ⟨.of_mul_eq_one b i, inverse_eq i ▸ h.inv⟩

theorem within_iff_rks : Within s s' a ↔ s ≤ v a ∧ rks s' a = 1 :=
  ⟨fun h => ⟨h.le, rks_eq_one_iff.2 ⟨h.unit, h.inv⟩⟩, fun ⟨h, k⟩ => ⟨(rks_eq_one_iff.1 k).1, h, (rks_eq_one_iff.1 k).2⟩⟩

@[simp] theorem ValuedFieldHom.within_map (φ : E →ᵥ E') : Within s s' (φ a) ↔ Within s s' a := by simp [within_iff_rks]
theorem Within.rks_eq_one (h : Within s s' a) (l : s' ≤ r) : rks r a = 1 := (within_iff_rks.1 (h.mono le_rfl l)).2

theorem Within.add (h : Within s s' a) (k : s' < v b) : Within s s' (a + b) := within_iff_rks.2
  ⟨le_v_add h.le (le_v_of_le k.le h.le_bound), (rks_add_of_rks_eq_zero (rks_eq_zero k) a).trans (h.rks_eq_one le_rfl)⟩

theorem Within.rks_eq_zero (h : Within s s' a) (l : r < s) : rks r a = 0 := rks_eq_zero_of_le h.le l

theorem Within.le_rks_mul_left (h : Within s s' a) (r : ℝ) (b : E) : rks (r - s') b ≤ rks r (a * b) := by
  simpa [Ring.inverse_mul_cancel_left _ _ h.unit] using rks_mul_le_of_left h.inv (r - s') (a * b)

theorem Within.le_rks_mul_right (h : Within s s' a) (r : ℝ) (b : E) : rks (r - s') b ≤ rks r (b * a) := by
  simpa [Ring.mul_inverse_cancel_right _ _ h.unit] using rks_mul_le_of_right h.inv (r - s') (b * a)

theorem Within.rks_mul_left (h : Within s s a) (r : ℝ) (b : E) : rks r (a * b) = rks (r - s) b :=
  (rks_mul_le_of_left h.le r b).antisymm (h.le_rks_mul_left r b)

theorem Within.rks_mul_right (h : Within s s a) (r : ℝ) (b : E) : rks r (b * a) = rks (r - s) b :=
  (rks_mul_le_of_right h.le r b).antisymm (h.le_rks_mul_right r b)

theorem rks_add_of_blocks (he : 0 ≤ v e) (hf : 0 ≤ v f) (ea : e * a = a) (eb : e * b = 0) (af : a * f = a) (bf : b * f = 0) (s : ℝ) :
    rks s (a + b) = rks s a + rks s b := by
  obtain ⟨x, h⟩ := exists_splits s a
  obtain ⟨y, k⟩ := exists_splits s b
  have ea' : (1 - e) * a = 0 := by simp [sub_mul, ea]
  have eb' : (1 - e) * b = b := by simp [sub_mul, eb]
  have i : a * x * e * (a * x * e) = a * x * e := by simp only [← mul_assoc, assoc ea, assoc₃ h.quasi]
  have j : b * y * (1 - e) * (b * y * (1 - e)) = b * y * (1 - e) := by simp only [← mul_assoc, assoc eb', assoc₃ k.quasi]
  have o : a * x * e * (b * y * (1 - e)) = 0 := by simp [← mul_assoc, assoc eb]
  have o' : b * y * (1 - e) * (a * x * e) = 0 := by simp [← mul_assoc, assoc ea']
  have := rank_le_rks (e := a * x * e + b * y * (1 - e)) (a := a + b) (by simp [mul_add, add_mul, i, j, o, o'])
    (by linear_combination (norm := noncomm_ring) (af + bf) * (x * e - y * (1 - e)))
    (le_v_add (le_v_mid hf h.inv he) (le_v_mid (int_one_sub hf) k.inv (int_one_sub he)))
  refine (rks_add_le s a b).antisymm (le_trans ?_ this)
  rw [rank_add i j o o', ← h.rank_first, ← k.rank_first, ← assoc ea, ← assoc eb']
  exact add_le_add (rank_mul_le_left ..) (rank_mul_le_left ..)

theorem Valued.Basic.rks_first_add_rest (h : Splits s a b) (r : ℝ) : rks r (a * b * a) + rks r (a - a * b * a) = rks r a := by
  rw [← rks_add_of_blocks h.left h.right, add_sub_cancel] <;> simp [mul_sub, sub_mul, ← mul_assoc, assoc₃ h.quasi]

theorem Splits.rks_first (h : Splits s a b) (r : ℝ) : rks r (a * b * a) = rks (min r s) a := by
  have k (r) (l : r ≤ s) : rks r (a * b * a) = rks r a := by
    linarith [rks_first_add_rest h r, rks_mono (a - a * b * a) l, h.null, rks_nonneg r (a - a * b * a)]
  obtain l | l := le_total r s
  · rw [min_eq_left l, k r l]
  · rw [min_eq_right l]; exact (h.rank_first ▸ rks_le_rank r _).antisymm (k s le_rfl ▸ rks_mono _ l)

theorem Splits.rks_rest (h : Splits s a b) (r : ℝ) : rks r (a - a * b * a) = rks (max r s) a - rks s a := by
  rw [eq_sub_of_add_eq' (rks_first_add_rest h r), h.rks_first]
  obtain l | l := le_total r s <;> simp [l]

end QuaternionForms

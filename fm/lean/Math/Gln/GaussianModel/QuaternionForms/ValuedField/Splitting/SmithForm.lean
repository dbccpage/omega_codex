import Gln.GaussianModel.QuaternionForms.ValuedField.Residue.Idempotent

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology

variable {E E' K : Type} [VField E] [VField E'] [OpField K] {a b c d e f : E} {s s' r r' ε : ℝ} {t : EReal} {n : ℕ}
  {β ι : Type*} [MulAction 𝔖 β] {z : β}

open Valued.Basic Valued.Residue

theorem rks_sum_of_blocks {S : Finset ι} {e f a : ι → E} (o : OrthogonalIdempotents e) (o' : OrthogonalIdempotents f)
    (h : ∀ i ∈ S, 0 ≤ v (e i) ∧ 0 ≤ v (f i) ∧ e i * a i = a i ∧ a i * f i = a i) (s : ℝ) : rks s (∑ i ∈ S, a i) = ∑ i ∈ S, rks s (a i) := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons i S m k =>
    obtain ⟨⟨ve, vf, p, q⟩, h⟩ := (Finset.forall_mem_cons ..).1 h
    rw [Finset.sum_cons, Finset.sum_cons, rks_add_of_blocks ve vf p _ q, k h]
    · rw [Finset.sum_mul]
      exact Finset.sum_eq_zero fun j l => by rw [← (h j l).2.2.2, mul_assoc, o'.ortho (ne_of_mem_of_not_mem l m), mul_zero]
    · rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun j l => by rw [← (h j l).2.2.1, ← mul_assoc, o.ortho (ne_of_mem_of_not_mem l m).symm, zero_mul]

namespace Valued.Basic

theorem exists_block (i : e * e = e) (j : f * f = f) (ve : 0 ≤ v e) (vf : 0 ≤ v f) (q : ‖f‖ = ‖e‖) (va : t ≤ v a) (l : ‖e‖ ≤ rks s' a) :
    ∃ x, t ≤ v x ∧ e * x = x ∧ x * f = x ∧ rks s' x = ‖e‖ := by
  obtain ⟨b, h⟩ := exists_splits s' a
  obtain ⟨x, y, vx, vy, p⟩ := exists_factor_int (a := a * b) i ve (by rwa [rks_idem h.idem_left le_rfl, h.rank_left])
  have : ‖e‖ ≤ rks s' (e * x * a) := rank_le_rks i (by linear_combination (norm := noncomm_ring) e * p + i) (h.inv.trans (v_le_mul_right vy _))
  obtain ⟨c, k⟩ := exists_splits s' (e * x * a)
  obtain ⟨u, w, vu, vw, p⟩ := exists_factor_int (a := c * (e * x * a)) j vf (by rwa [rks_idem k.idem_right le_rfl, k.rank_right, q])
  refine ⟨_, le_v_mid (v_mul_nonneg ve vx) va (v_mul_nonneg vw vf), by simp only [← mul_assoc, i], by simp only [mul_assoc, j], le_antisymm ?_ ?_⟩
  · simp only [mul_assoc]; exact (rks_le_rank ..).trans (rank_mul_le_left ..)
  · exact q ▸ rank_le_rks' j (by linear_combination (norm := noncomm_ring) p * f + j) (k.inv.trans (v_le_mul_left vu _))

theorem exists_within_of_rks (h : s ≤ v a) (p : 0 < rks s' a) : ∃ b : E, Within s s' b := by
  obtain ⟨n, l⟩ := exists_nat_one_div_lt p
  have one : ((n + 1 : ℕ) : ℝ) * (1 / (n + 1)) = 1 := by push_cast; field_simp
  obtain ⟨e, o, k, -⟩ := exists_orthogonal (Const E) (n + 1) (by positivity) one.le
  replace o : OrthogonalIdempotents fun i => (e i : E) := o.map (Const.incl E).toRingHom
  have ve i := v_const_nonneg (e i).mem
  choose x vx ex xe q using fun i => exists_block (o.idem i) (o.idem i) (ve i) (ve i) rfl h ((k i).trans_le l.le)
  refine ⟨∑ i, x i, within_iff_rks.2 ⟨le_v_sum fun i _ => vx i, ?_⟩⟩
  rw [rks_sum_of_blocks o o fun i _ => ⟨ve i, ve i, ex i, xe i⟩]
  simpa [q, k] using one

end Valued.Basic

variable (E) in
theorem exists_within (l : s < s') : ∃ a : E, Within s s' a := by
  let G : AddSubgroup ℝ := {
    carrier := {x | ∀ ε > 0, ∃ a : E, Within (x - ε) (x + ε) a}
    zero_mem' := fun ε p => ⟨1, within_one.mono (by linarith) (by linarith)⟩
    add_mem' := fun h k ε p =>
      let ⟨_, h⟩ := h _ (half_pos p); let ⟨_, k⟩ := k _ (half_pos p); ⟨_, (h.mul k).mono (by linarith) (by linarith)⟩
    neg_mem' := fun h ε p => let ⟨_, h⟩ := h ε p; ⟨_, h.inverse.mono (by linarith) (by linarith)⟩ }
  suffices d : Dense (G : Set ℝ) by
    obtain ⟨x, m, p, q⟩ := d.exists_between l
    exact (m (min (x - s) (s' - x)) (by simp [p, q])).imp fun _ h => h.mono (by grind) (by grind)
  refine G.dense_of_not_isolated_zero fun ε p => ?_
  obtain ⟨a, h, k⟩ := (VField.isValuation (E := E)).small (half_pos p)
  have w := (within_of_mul_eq_one (s := 0) a.mul_inv h.le k.le).v_le
  obtain ⟨x, q⟩ : ∃ x : ℝ, v (a : E) = x := ⟨_, (EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) w) h.ne_bot).symm⟩
  rw [q] at h w
  refine ⟨x, fun δ d => exists_within_of_rks (le_v_of_le q.ge (by linarith)) ((rks_nonneg ..).lt_of_ne' fun e => ?_), mod_cast h,
    (EReal.coe_le_coe_iff.1 w).trans_lt (half_lt_self p)⟩
  linarith [EReal.coe_le_coe_iff.1 ((le_v_of_rks e).trans q.le)]

variable (E) in
theorem exists_within_apart [Nominal β] (l : s < s') (z : β) : ∃ a : E, Within s s' a ∧ a ⫫ z :=
  let ⟨a, h⟩ := exists_within E l; let ⟨g, k⟩ := exists_apart_copy a z; ⟨_, h.smul g, k⟩

theorem exists_within_rank (a : E) (l : s < s') : ∃ b, Within s s' b ∧ ‖a - b‖ ≤ rks s a + (1 - rks s' a) := by
  obtain ⟨b, h⟩ := exists_splits s a
  obtain ⟨c, k, p, -⟩ := exists_splits_rest h s'
  replace p : (a - a * b * a) * c = a * c := by simp [sub_mul, assoc₃ p]
  have q := h.rks_rest s'
  have vd := h.rest
  generalize a - a * b * a = d at k p q vd
  obtain ⟨u, w⟩ := exists_within E l
  obtain ⟨x, vx, ex, xf, rx⟩ := exists_block (IsIdempotentElem.one_sub k.idem_left) (IsIdempotentElem.one_sub k.idem_right) (int_one_sub k.left)
    (int_one_sub k.right) (by rw [rank_one_sub k.idem_left, rank_one_sub k.idem_right, k.rank_left, k.rank_right]) w.le
    ((GaussianFoundations.Laurent.rank_le_one _).trans (w.rks_eq_one le_rfl).ge)
  simp only [one_sub_mul, mul_one_sub, sub_eq_self] at ex xf
  refine ⟨d * c * d + x, within_iff_rks.2 ⟨le_v_add (vd.trans (v_le_mul_left k.left d)) vx, ?_⟩, ?_⟩
  · rw [rks_add_of_blocks k.left k.right _ ex _ xf, rx, rank_one_sub k.idem_left, k.rank_left, k.rks_first] <;> simp [← mul_assoc, assoc₃ k.quasi]
  · have := rank_sylvester (a - (d * c * d + x)) c
    rw [show (a - (d * c * d + x)) * c = 0 by linear_combination (norm := noncomm_ring) (x - d) * k.quasi - p - xf * c, k.rank, q,
      max_eq_left l.le, norm_zero] at this
    linarith

namespace Valued.Basic

theorem exists_chain (a : E) {P : ℝ → E → Prop} (ex : ∀ s, ∃ b, P s b) (quasi : ∀ s b, P s b → b * a * b = b)
    (step : ∀ s r b, P s b → s ≤ r → ∃ c, P r c ∧ b * a * c = b ∧ c * a * b = b) (S : Finset ℝ) :
    ∃ b : ℝ → E, (∀ s, P s (b s)) ∧ ∀ s ∈ S, ∀ r ∈ S, b s * a * b r = b (min s r) := by
  induction S using Finset.induction_on_max with
  | empty => choose b h using ex; exact ⟨b, h, by simp⟩
  | insert r S l i =>
    obtain ⟨b, h, k⟩ := i
    obtain rfl | n := S.eq_empty_or_nonempty
    · exact ⟨b, h, by simpa using quasi r _ (h r)⟩
    obtain ⟨m, mem, top⟩ := S.exists_max_image (fun s => s) n
    obtain ⟨c, p, bc, cb⟩ := step m r _ (h m) (l m mem).le
    have q s (w : s ∈ S) : b s * a * c = b s ∧ c * a * b s = b s := by
      have x := k s w m mem; have y := k m mem s w
      rw [min_eq_left (top s w)] at x; rw [min_eq_right (top s w)] at y
      exact ⟨by rw [← x, assoc₃ bc], by rw [← y]; simp only [← mul_assoc, cb]⟩
    refine ⟨fun s => if s = r then c else b s, fun s => by grind, ?_⟩
    have ne s w := (l s w).ne; have le s w := (l s w).le
    have ne' s w s' w' : min s s' ≠ r := (min_le_max.trans_lt (max_lt (l s w) (l s' w'))).ne
    simp +contextual only [Finset.forall_mem_insert, min_self, quasi r c p, ne, ne', le, q, k, min_eq_left, min_eq_right, ↓reduceIte,
      implies_true, and_self]

theorem exists_conj_chain_in (S : Finset ℝ) {p q : ℝ → E} (h : ∀ s, 0 ≤ v (p s) ∧ 0 ≤ v (q s) ∧ ‖q s‖ = ‖p s‖)
    (k : ∀ s ∈ S, ∀ r ∈ S, p s * p r = p (min s r) ∧ q s * q r = q (min s r)) (i : e * e = e) (j : f * f = f) (ve : 0 ≤ v e) (vf : 0 ≤ v f)
    (l : ‖f‖ = ‖e‖) (w : ∀ s ∈ S, e * p s = p s ∧ p s * e = p s ∧ f * q s = q s ∧ q s * f = q s) :
    ∃ x, 0 ≤ v x ∧ e * x = x ∧ x * f = x ∧ rks 0 x = ‖e‖ ∧ ∀ s ∈ S, p s * x = x * q s := by
  induction S using Finset.induction_on_max generalizing e f with
  | empty => simpa using exists_block (s' := 0) i j ve vf l v_one.ge (by simp [rks_one, GaussianFoundations.Laurent.rank_le_one])
  | insert m S top ih =>
    simp only [Finset.forall_mem_insert, min_self] at k w ⊢
    obtain ⟨⟨ep, pe, fq, qf⟩, -⟩ := w
    obtain ⟨⟨⟨pp, qq⟩, k'⟩, k⟩ := k
    obtain ⟨vp, vq, pq⟩ := h m
    have w s (n : s ∈ S) : p m * p s = p s ∧ p s * p m = p s ∧ q m * q s = q s ∧ q s * q m = q s := by simp [k' s n, (k s n).1, (top s n).le]
    obtain ⟨x, vx, px, xq, rx, c⟩ := ih (fun s n => (k s n).2) pp qq vp vq pq w
    have re : ‖e - p m‖ = ‖e‖ - ‖p m‖ := by simpa [sub_mul, pe] using rank_one_sub_mul pp ep
    have rf : ‖f - q m‖ = ‖f‖ - ‖q m‖ := by simpa [sub_mul, qf] using rank_one_sub_mul qq fq
    obtain ⟨y, vy, ey, yf, ry⟩ := exists_block (s' := 0) (by simp [mul_sub, sub_mul, i, pp, ep, pe]) (by simp [mul_sub, sub_mul, j, qq, fq, qf])
      (le_v_sub ve vp) (le_v_sub vf vq) (by linarith) v_one.ge (by simp [rks_one, GaussianFoundations.Laurent.rank_le_one])
    have py : p m * y = 0 := by rw [← ey, ← mul_assoc]; simp [mul_sub, pp, pe]
    have yq : y * q m = 0 := by rw [← yf, mul_assoc]; simp [sub_mul, qq, fq]
    rw [sub_mul, py, sub_zero] at ey; rw [mul_sub, yq, sub_zero] at yf
    refine ⟨x + y, le_v_add vx vy, by rw [mul_add, ey, ← px, ← mul_assoc, ep], by rw [add_mul, yf, ← xq, mul_assoc, qf],
      by rw [rks_add_of_blocks vp vq px py xq yq]; linarith, by simp [mul_add, add_mul, px, py, xq, yq], fun s n => ?_⟩
    linear_combination (norm := noncomm_ring) c s n + p s * py - (w s n).2.1 * y - yq * q s + y * (w s n).2.2.1

theorem exists_conj_chain (S : Finset ℝ) {p q : ℝ → E} (h : ∀ s, 0 ≤ v (p s) ∧ 0 ≤ v (q s) ∧ ‖q s‖ = ‖p s‖)
    (k : ∀ s ∈ S, ∀ r ∈ S, p s * p r = p (min s r) ∧ q s * q r = q (min s r)) : ∃ x, Within 0 0 x ∧ ∀ s ∈ S, p s * x = x * q s := by
  simpa [within_iff_rks, and_assoc] using exists_conj_chain_in S h k (mul_one 1) (mul_one 1) v_one.ge v_one.ge rfl (by simp)

end Valued.Basic

theorem exists_smith (S : Finset ℝ) (a : E) : ∃ (g g' : E) (e : ℝ → E), Within 0 0 g ∧ Within 0 0 g' ∧ (∀ s, e s ∈ consts E) ∧
    (∀ s ∈ S, ∀ r ∈ S, e s * e r = e (min s r)) ∧ ∀ s ∈ S, ∃ b, Splits s (g * a * g') b ∧ g * a * g' * b = e s ∧ b * (g * a * g') = e s := by
  obtain ⟨b, h, k⟩ := exists_chain a (exists_splits · a) (fun _ _ h => h.quasi)
    (fun _ _ _ h l => (exists_splits_above h l).imp fun _ k => ⟨k.1, k.2.1, k.2.2.1⟩) S
  obtain ⟨e, p, q⟩ := exists_chain (1 : E) (P := fun s e => e ∈ consts E ∧ e * e = e ∧ ‖e‖ = rks s a)
    (fun s => by simpa using exists_part_const (mul_one (1 : E)) (one_mem _) (rks_nonneg s a) (by simp)) (by simp +contextual)
    (fun s r e ⟨m, i, q⟩ l => by
      obtain ⟨f, n, j, ef, fe, w⟩ := exists_part_const (IsIdempotentElem.one_sub i) (sub_mem (one_mem _) m) (sub_nonneg.2 (rks_mono a l))
        (by simp [rank_one_sub i, q])
      simp only [one_sub_mul, mul_one_sub, sub_eq_self] at ef fe
      exact ⟨e + f, by simp [add_mem m n, rank_add i j ef fe, mul_add, add_mul, i, j, ef, fe, w, q]⟩) S
  simp only [mul_one] at q
  obtain ⟨g, w, c⟩ := exists_conj_chain S (fun s => ⟨v_const_nonneg (p s).1, (h s).left, (h s).rank_left.trans (p s).2.2.symm⟩)
    fun s m r n => ⟨q s m r n, by rw [← mul_assoc, assoc₃ (k s m r n)]⟩
  obtain ⟨g', w', c'⟩ := exists_conj_chain S (fun s => ⟨(h s).right, v_const_nonneg (p s).1, (p s).2.2.trans (h s).rank_right.symm⟩)
    fun s m r n => ⟨by rw [← mul_assoc, k s m r n], q s m r n⟩
  obtain ⟨x, gx, xg, vx⟩ := exists_int_inv w
  obtain ⟨y, gy, yg, vy⟩ := exists_int_inv w'
  refine ⟨g, g', e, w, w', fun s => (p s).1, q, fun s m => ⟨_, splits_conj (h s) xg gy w.le w'.le vx vy, ?_, ?_⟩⟩
  · linear_combination (norm := noncomm_ring) g * a * gy * (b s * x) - c s m * x + e s * gx
  · linear_combination (norm := noncomm_ring) y * b s * xg * (a * g') + y * c' s m + yg * e s

end QuaternionForms

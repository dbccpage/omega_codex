import Gln.GaussianModel.QuaternionForms.Specialisation.Scale.Valuation
import Gln.GaussianModel.QuaternionForms.Specialisation.Place.EntireBases

noncomputable section
namespace QuaternionForms.Special
open GaussianFoundations.Laurent Set Function Filter Topology Place

variable {L E : Type} [CField L] [OpField E] {z : Special L E}

theorem Place.exists_maximal {A : Set E} (c : IsClosed A) (n : A.Nonempty) : ∃ p ∈ A, ∀ q, p + q ∈ A → ‖p + q‖ = ‖p‖ + ‖q‖ → q = 0 := by
  have := n.to_subtype
  obtain ⟨p, h⟩ := exists_maximal_of_nonempty_chains_bounded (r := fun p q : A => dist p.1 q + ‖p.1‖ ≤ ‖q.1‖) (fun C h n => by
    have d {p q} (a : p ∈ C) (b : q ∈ C) : dist p.1 q ≤ dist ‖p.1‖ ‖q.1‖ := by
      obtain rfl | e := eq_or_ne p q
      · simp
      have := h a b e; grind [dist_comm, Real.dist_eq]
    have b : BddAbove ((‖·.1‖) '' C) := ⟨1, forall_mem_image.2 fun p _ => rank_le_one p.1⟩
    obtain ⟨r, -, t, m⟩ := exists_seq_tendsto_sSup (n.image _) b
    choose x m e using m
    obtain rfl := funext e
    obtain ⟨q, k⟩ := cauchySeq_tendsto_of_complete (u := fun n => (x n).1) <| cauchySeq_iff_tendsto_dist_atTop_0.2 <|
      squeeze_zero (fun _ => dist_nonneg) (fun _ => d (m _) (m _)) (cauchySeq_iff_tendsto_dist_atTop_0.1 t.cauchySeq)
    refine ⟨⟨q, c.mem_of_tendsto k (by simp)⟩, fun p o => ?_⟩
    have := le_of_tendsto_of_tendsto' (tendsto_const_nhds.dist k) (tendsto_const_nhds.dist k.norm) fun n => d o (m n)
    have := (le_csSup b ⟨p, o, rfl⟩).trans_eq (tendsto_nhds_unique t k.norm)
    grind [Real.dist_eq]) fun {p q r} _ _ => by linarith [dist_triangle p.1 q r]
  refine ⟨p, p.2, fun q m e => norm_le_zero_iff.1 ?_⟩
  linarith [h ⟨_, m⟩ (by simp [e, add_comm ‖q‖]), dist_nonneg (x := p + q) (y := p)]

theorem Place.exists_left_inverse {c q : L} (m : q ∈ z.finite) (i : q * q = q)
    (h : ∀ p ∈ z.finite, p * p = p → q * p = p → p * q = p → c * p ∈ z.finite → p = 0) : ∃ n ∈ z.finite, n * c * q = q := by
  obtain ⟨γ, ρ, e, f⟩ := exists_resolvent z.resolves (c * q)
  obtain ⟨b, n, k, -, r⟩ := z.exists_quasi (mul_mem m ρ.mem)
  rw [← mul_assoc] at k
  have o := h (q * ρ * b * q) (by member) (by simpa only [← mul_assoc, assoc i] using congrArg (q * ρ * · * q) k) (by simp [← mul_assoc, i]) (assoc i _)
    (by simp only [← mul_assoc, e]; member)
  obtain rfl : b = 0 := by simpa [← mul_assoc, k] using congrArg (b * · * ρ * b) o
  obtain ⟨u, _, -, d⟩ := (Vanishes.mul_right ⟨mul_mem m ρ.mem, by simpa using r.symm⟩ γ.mem).neg.exists_inverse
  push_cast at f
  exact ⟨u * q * ρ, by member, by linear_combination (norm := noncomm_ring) d * q + u * q * f * q + u * (1 - q * ρ * c) * i⟩

namespace Scale

variable (S : z.Scale)

theorem exists_split (a : L) (s : ℝ) :
    ∃ b, b * a * b = b ∧ a * b ∈ z.finite ∧ b * a ∈ z.finite ∧ (-s : ℝ) ≤ S.val b ∧ a - a * b * a ∈ closure {c | s < S.val c} := by
  obtain ⟨p, ⟨m, i, h⟩, max⟩ := exists_maximal (A := {p | p ∈ z.finite ∧ p * p = p ∧ a * p ∈ closure {c | s < S.val c}})
    (z.isClosed_finite.inter ((isClosed_eq (by fun_prop) continuous_id).inter (isClosed_closure.preimage (continuous_const_mul a))))
    ⟨0, zero_mem _, by simp, subset_closure (by simp)⟩
  obtain ⟨P, e, ⟨y, f⟩, -⟩ := exists_image z.resolves (a * (1 - p))
  have key (r : ℝ) (l : r < -s) : r ≤ S.val ((1 - p) * y) ∧ ∃ n, n * (a * (1 - p)) = 1 - p := by
    obtain ⟨t, t', τ, l, l', H, -⟩ := S.exists_apart l a
    obtain ⟨n, o, k⟩ := exists_left_inverse (z := z) (c := τ * a) (q := 1 - p) (by member) (IsIdempotentElem.one_sub i) fun q n j A B C => by
      simp only [sub_mul, mul_sub, one_mul, mul_one, sub_eq_self] at A B
      have : s < S.val (a * q) := (EReal.coe_lt_coe (lt_neg.1 l')).trans_le <| by
        simpa only [mul_assoc, Ring.inverse_mul_cancel_left _ _ (S.isUnit H)] using (S.le_val (S.inverse H)).trans (S.le_val_right C _)
      exact max q ⟨add_mem m n, by simp [mul_add, add_mul, i, j, A, B],
        by rw [mul_add]; exact map_mem_closure (f := (· + a * q)) (by fun_prop) h fun c k => (lt_min k this).trans_le (S.val_add ..)⟩ (rank_add i j A B)
    refine ⟨?_, n * τ, by simpa only [mul_assoc] using k⟩
    rw [show (1 - p) * y = n * τ * P by rw [f]; nth_rw 1 [← k]; simp only [mul_assoc]]
    grw [← S.le_val_right P.mem, ← S.le_val_left o, ← S.le_val H]; exact EReal.coe_le_coe l.le
  obtain ⟨-, n, k⟩ := key _ (sub_one_lt _)
  have l : (-s : ℝ) ≤ S.val ((1 - p) * y) := le_of_reals fun r l => (key r (mod_cast l)).1
  have A : a * ((1 - p) * y) = P := by rw [f, mul_assoc]
  have B : n * P = (1 - p) * y := by rw [f, ← mul_assoc, k]
  generalize (1 - p) * y = b at l A B
  have : z.Vanishes (b * (a * p)) := z.isClosed_vanishes.closure_subset <| map_mem_closure (continuous_const_mul b) h fun c k => by
    obtain ⟨r, u, w⟩ := EReal.exists_between_coe_real k
    exact S.vanishes_of_pos ((EReal.coe_pos.2 (by norm_cast at u; linarith)).trans_le (S.le_val_mul l w.le le_rfl))
  refine ⟨b, by rw [assoc A, ← B, assoc (idem_image e ⟨y, f⟩)], A ▸ P.mem, ?_, l, ?_⟩
  · convert add_mem (sub_mem (one_mem _) m) this.1
    linear_combination (norm := noncomm_ring) k + n * e - B * (a * (1 - p))
  · rw [A, show a - P * a = (1 - P) * (a * p) by linear_combination (norm := noncomm_ring) -e]
    exact map_mem_closure (continuous_const_mul _) h fun c k => lt_of_lt_of_le k (S.le_val_left (1 - P).mem c)

theorem isValuation (h : ∀ a, a ∈ S.tight) : IsValuation S.val where
  zero := S.val_zero
  const := S.val_const
  add := S.val_add
  mul := S.val_mul
  dense a := S.coe_tight.le (h a)
  small p := by
    obtain ⟨t, t', _, l, l', H, -⟩ := S.exists_apart p ()
    obtain ⟨τ, rfl⟩ := S.isUnit H
    exact ⟨τ, (EReal.coe_pos.2 l).trans_le (S.le_val H), (EReal.coe_lt_coe (neg_lt_neg l')).trans_le (Ring.inverse_unit τ ▸ S.le_val (S.inverse H))⟩
  split a s := by
    obtain ⟨b, q, m, n, l, c⟩ := S.exists_split a s
    obtain ⟨e, i, r⟩ := exists_const_idem (Const L) b
    obtain ⟨g, m₁, m₂, A⟩ := exists_conj z.entire_le m (by rw [← mul_assoc, assoc' q]) i (r.trans (rank_quasi_mul q).symm)
    obtain ⟨k, n₁, n₂, B⟩ := exists_conj z.entire_le n (by rw [← mul_assoc, q]) i (r.trans (rank_mul_quasi q).symm)
    have d : g * (a - a * b * a) * ↑k⁻¹ ∈ closure {c | s < S.val c} := map_mem_closure (f := ((g : L) * · * ↑k⁻¹)) (by fun_prop) c fun c h =>
      lt_of_lt_of_le (α := EReal) h ((S.le_val_left m₁ c).trans (S.le_val_right n₂ _))
    refine ⟨g, k⁻¹, S.val_nonneg m₁, S.val_nonneg m₂, S.val_nonneg n₂, S.val_nonneg n₁, e, e.mem, mod_cast i, g * (a * b * a) * ↑k⁻¹, _, k * b * ↑g⁻¹,
      by noncomm_ring, ?_, ?_, by simp [← A, ← mul_assoc, assoc' q], l.trans ((S.le_val_left n₁ _).trans (S.le_val_right m₂ _)),
      closure_minimal (ofPred_subset_ofPred.2 fun _ => le_of_lt) (S.isClosed_le_val s) d, d⟩ <;>
    · nth_rw 1 [← A]; simp [← B, ← mul_assoc, assoc' q, mul_sub, sub_mul]

theorem isValuation_iff : IsValuation S.val ↔ ∀ a, a ∈ S.tight := ⟨fun h a => S.coe_tight.ge (h.dense a), S.isValuation⟩

end QuaternionForms.Special.Scale

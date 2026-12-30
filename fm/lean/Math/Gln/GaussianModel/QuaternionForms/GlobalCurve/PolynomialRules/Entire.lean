import Gln.GaussianModel.QuaternionForms.GlobalCurve.PolynomialRules.Defs

noncomputable section
namespace QuaternionForms.Global
open GaussianFoundations.Laurent Set Function Filter Topology
open GaussianFoundations (Flow)
variable {L : Type} [CField L] {Z : Flow} {α : Translations L Z} {γ : Type*} [MulAction 𝔖 γ] {z : γ}

theorem Polys.exists_projection (a : L) : ∃ (p : Entire L) (e : Const L), p * a = a ∧ a ∣ p ∧ (p * e : L) = p ∧ (e * p : L) = e ∧ ‖e‖ = ‖a‖ := by
  obtain ⟨p, m, l, ⟨x, d⟩, e, c, r, s⟩ := exists_entire_idem a
  refine ⟨.mk p m, .mk e c, l, ⟨x, d⟩, r, s, le_antisymm (a := ‖e‖) ?_ ?_⟩
  · simpa [mul_assoc, ← d, s] using rank_mul_le_mid e a x
  · simpa [r, l] using rank_mul_le_mid p e a

theorem small_entire (a : Entire L) : Small (entire L).ofConst ‖(a : L)‖ a :=
  let ⟨p, e, l, _, r, _, k⟩ := Polys.exists_projection (a : L); ⟨e, p, a, k.le, by ext; simp [r, l]⟩

theorem Polys.small_iff {a : Entire L} {ε} : Small (entire L).ofConst ε a ↔ ‖(a : L)‖ ≤ ε :=
  ⟨by rintro ⟨q, u, w, l, rfl⟩; exact (rank_mul_le_mid (u : L) q w).trans l, (small_entire a).mono⟩

namespace Kernels
variable (T : Kernels α)

theorem exists_factor {a : Entire L} (h : (a : L) ∈ T.tame) : ∃ (q : Const L) (u w : Entire L),
    (u : L) ∈ T.tame ∧ (w : L) ∈ T.tame ∧ ‖q‖ ≤ ‖(a : L)‖ ∧ a = u * (entire L).ofConst q * w := by
  obtain ⟨p, e, l, d, r, s, k⟩ := Polys.exists_projection (a : L)
  refine ⟨e, p, a, ?_, h, k.le, by ext; simp [r, l]⟩
  obtain ⟨δ, g⟩ := (CField.serves L).exists_generic (toFinite {(a : L), (e : L)}).countable
  have i : (e * e : L) = e := by nth_rw 1 [← s, mul_assoc, r, s]
  obtain ⟨x, t⟩ := (mul_dvd_of_rank (a := (a : L)) (b := δ * e) (by simpa [k, mul_assoc] using g.rank_mul.ge)).trans d
  have u : IsUnit (a * (δ * e) + (1 - e) : L) := .of_mul_eq_one (e * x + (1 - p)) <| by
    trans a * (δ * (e * e)) * x + (a * δ - 1) * (e - e * p) + (e - e * e) * x + (1 - p)
    · noncomm_ring
    · simp [i, s, ← t]
  have m : (a * (δ * e) : L) ∈ T.tame := MulMemClass.mul_mem h (T.tame.coe_const_mem (δ * e))
  convert MulMemClass.mul_mem m (T.inverse_tame (add_mem m (T.tame.coe_const_mem (1 - e))))
  exact (Ring.eq_mul_inverse_iff_mul_eq _ _ _ u).2 (by simp [mul_add, mul_sub, ← mul_assoc, l, r])

theorem exists_tame {a : Entire L} {ε : ℝ} (p : 0 < ε) (h : a ⫫ z) : ∃ b : Entire L, (b : L) ∈ T.tame ∧ ‖(a : L) - b‖ < ε ∧ b ⫫ z := by
  simp only [← and_assoc]
  refine h.exists_fresh ?_ fun g e b k => by rw [← e]; simpa [← smul_sub] using k
  obtain ⟨s, m, t⟩ := mem_closure_iff_seq_limit.1 (T.dense_tame a)
  obtain ⟨n, l⟩ := (Metric.tendsto_nhds.1 t (ε / 2) (by simpa)).exists
  obtain ⟨γ, g⟩ := (CField.serves L).exists_generic (toFinite {(a : L), s n}).countable
  obtain ⟨ρ, e, i⟩ := (g.mono (B := {(a : L)}) (by simp)).resolvent
  obtain ⟨τ, e', i'⟩ := (g.mono (B := {s n}) (by simp)).resolvent
  have tame {x y : L} (h : x ∈ T.tame) (i : x * y = 1) : y ∈ T.tame := by
    convert T.inverse_tame h; simpa [i] using (Ring.inverse_mul_cancel_left x y (.of_mul_eq_one _ i)).symm
  have near : ‖ρ - τ‖ < ε / 2 := by
    refine lt_of_le_of_lt (le_of_eq_of_le (congrArg _ ?_) (rank_mul_le_mid τ (s n - a) ρ)) (by rwa [← dist_eq_norm])
    rw [← sub_sub_sub_cancel_right (s n) a γ, mul_sub τ, sub_mul, mul_eq_one_symm i', mul_assoc, i]; simp
  obtain ⟨q, u, w, r, f⟩ := small_entire (.mk (ρ - τ) (sub_mem e e'))
  replace f : ρ - τ = u * q * w := congrArg CSubring.Ty.val f
  obtain ⟨δ, x, hx, row⟩ := (eventually_entire_row τ (u * q)).exists
  obtain ⟨c, col⟩ := Special.Place.exists_column ![τ, q * δ] .univ
  simp only [Finset.mem_univ, forall_const, Fin.forall_fin_two, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at col
  obtain ⟨⟨y, hy, c₀⟩, y', hy', c₁⟩ := col
  have inv : (1 - x * δ + x * w) * (a - γ) * (y + u * y') * (c 0 * τ + c 1 * (q * δ)) = 1 := by
    rw [mul_assoc, add_mul y, mul_assoc (u : L), ← c₀, ← c₁, mul_eq_one_comm, ← mul_assoc, ← mul_assoc, mul_add, mul_one_sub, ← mul_assoc, ← mul_assoc,
      ← row, ← f]
    simpa using mul_eq_one_symm i
  have ent : (1 - x * δ + x * w) * (a - γ) * (y + u * y') ∈ entire L := by
    apply_rules [MulMemClass.mul_mem, add_mem, sub_mem, one_mem, CSubring.Ty.mem, CSubring.coe_const_mem]
  generalize (1 - x * δ + x * w) * (a - γ) * (y + u * y') = b at inv ent
  refine ⟨.mk (b * c 0 + γ) (add_mem (MulMemClass.mul_mem ent (by simp)) (by simp)), add_mem (MulMemClass.mul_mem (tame ?_ (mul_eq_one_symm inv)) (by simp)) (by simp), ?_⟩
  · exact add_mem (MulMemClass.mul_mem (by simp) (tame (sub_mem (m n) (by simp)) i')) (T.tame.coe_const_mem (c 1 * (q * δ)))
  have : a - (b * c 0 + γ) = b * c 1 * q * (δ * (a - γ)) - b * c 0 * (ρ - τ) * (a - γ) := by
    trans b * (c 0 * τ + c 1 * (q * δ)) * (a - γ) - b * c 0 * (ρ * (a - γ))
    · rw [inv, mul_eq_one_symm i]; noncomm_ring
    · noncomm_ring
  rw [CSubring.Ty.coe_mk, this]
  exact (norm_sub_le_of_le (rank_mul_le_mid ..) (rank_mul_le_mid ..)).trans_lt (by simp at r ⊢; linarith)

end Kernels
end QuaternionForms.Global

import Gln.GaussianModel.QuaternionForms.ValuedField.Main

noncomputable section
namespace QuaternionForms.Stepanov
open GaussianFoundations.Laurent Set

variable {E ι : Type} [VField E]

theorem exists_left_inverse {A n p : E} {s s' L k : ℝ} (e : A * p = A) (ps : 0 ≤ s) (l : s < s') (h : s < v A) (r : ‖n‖ ≤ 1 - k)
    (b : lenTo s' (A + n) ≤ L) : ∃ x, (-s' : ℝ) ≤ v x ∧ ‖p - p * x * A‖ ≤ ‖p‖ - k + (L - s * k) / (s' - s) := by
  obtain ⟨x, S⟩ := exists_splits s' A
  have a : rks s (A + n) ≤ 1 - k := by linarith [rks_add_le s A n, rks_eq_zero h, rks_le_rank s n]
  have a : 1 - rks s' (A + n) ≤ (L - s * k) / (s' - s) := by
    rw [le_div_iff₀' (sub_pos.2 l)]; nlinarith [le_lenTo_sub ps l.le (A + n), mul_le_lenTo s (A + n)]
  have f := rank_frobenius (x * A) p (1 - x * A)
  rw [mul_assoc x, e, mul_one_sub, mul_one_sub, S.idem_right, sub_self, norm_zero, S.rank_right, ← mul_assoc] at f
  exact ⟨x, S.inv, by linarith [rks_add_le s' A n, rks_le_rank s' n]⟩

theorem exists_v_le {κ : Type} [Fintype ι] [Fintype κ] {a c : ι → E} {a' c' : κ → E} {p p' Y : E} {s s' : ℝ} (h : ∀ i, (-s : ℝ) ≤ v (c i))
    (h' : ∀ j, (-s' : ℝ) ≤ v (c' j)) (k : (a', p') ⫫ a) (r : ‖p - ∑ i, c i * a i‖ + ‖p' - ∑ j, c' j * a' j‖ < rks 0 (p * p' * Y)) :
    ∃ i j, v (a i * a' j * Y) ≤ (s + s' : ℝ) := by
  obtain ⟨g, e, k⟩ := k.exists_copy c'
  have e₁ (j) : g • a' j = a' j := congr($e.1 j)
  have e₂ : g • p' = p' := congr($e.2)
  rw [← rank_smul g (p' - _)] at r
  simp only [smul_sub, Finset.smul_sum, smul_mul', e₁, e₂] at r
  contrapose! r
  have z : rks 0 ((∑ i, c i * a i) * (∑ j, g • c' j * a' j) * Y) ≤ 0 := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product', Finset.sum_mul]
    refine (rks_sum_le ..).trans (Finset.sum_nonpos fun (i, j) _ => ?_)
    have : Commute (a i) (g • c' j) := ((k.apply j).symm.apply i).commute
    rw [this.mul_mul_mul_comm, mul_assoc]
    refine (rks_mul_le_of_left (le_v_mul (h i) (by rw [v_smul]; exact h' j)) ..).trans (rks_eq_zero (lt_of_le_of_lt ?_ (r i j))).le
    exact EReal.coe_le_coe (by linarith)
  have := (le_abs_self _).trans ((abs_rks_sub_le 0 (p * p' * Y) ((∑ i, c i * a i) * (∑ j, g • c' j * a' j) * Y)).trans (rks_le_rank ..))
  grw [← sub_mul, rank_mul_le_left, rank_mul_sub_le, z] at this
  linarith

theorem exists_column (S : Finset ι) (a : ι → E) : ∃ x : ι → Const E, ∀ j ∈ S, ∃ c, 0 ≤ v c ∧ a j = c * ∑ i ∈ S, x i * a i := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert j S n ih =>
    obtain ⟨x, h⟩ := ih
    obtain ⟨γ, -, -, c, d, hc, hd, e, f⟩ := exists_column_apart (a := ∑ i ∈ S, x i * a i) (b := a j) (z := (1 : E)) one_apart.symm one_apart.symm
    refine ⟨Function.update x j γ, ?_⟩
    rw [Finset.sum_insert n, Function.update_self, Finset.sum_congr rfl (g := fun i => x i * a i) (by grind), add_comm, Finset.forall_mem_insert]
    exact ⟨⟨d, hd, f⟩, fun i m => let ⟨b, hb, k⟩ := h i m; ⟨b * c, v_mul_nonneg hb hc, by rwa [mul_assoc, ← e]⟩⟩

theorem le_v_jets {a a' j j' D : 𝒪 E} {s : EReal} (h : s ≤ v (a * (1 - j) : E)) (h' : s ≤ v (a' * (1 - j') : E)) (c : Commute j a')
    (z : j * j' * D = 0) : s ≤ v (a * a' * D : E) := by
  have : a * a' * D = a * (1 - j) * (a' * D) + a * j * (a' * (1 - j') * D) + a * (j * a') * j' * D := by noncomm_ring
  rw [c.eq, show a * (a' * j) * j' * D = a * a' * (j * j' * D) by noncomm_ring, z, mul_zero, add_zero] at this
  rw [← 𝒪.coe_mul, ← 𝒪.coe_mul, this]
  exact le_v_add (h.trans (v_le_mul_right (a' * D).2 _)) ((h'.trans (v_le_mul_right D.2 _)).trans (v_le_mul_left (a * j).2 _))

theorem exists_kernel (Φ : E) {h s : ℝ} (p : 0 ≤ h) (l : h ≤ s) :
    ∃ Y : 𝒪 E, h ≤ v (Φ * Y) ∧ lenTo s Φ ≤ h * (1 - rks 0 Φ) + s * rks 0 (Y : E) := by
  obtain ⟨b, S⟩ := exists_splits h Φ
  refine ⟨1 - .mk _ S.right, by simpa [mul_sub, mul_assoc] using S.rest, ?_⟩
  rw [𝒪.coe_sub, 𝒪.coe_one, 𝒪.coe_mk, rks_idem (IsIdempotentElem.one_sub S.idem_right) le_rfl, rank_one_sub S.idem_right, S.rank_right]
  nlinarith [lenTo_sub_le p l Φ, lenTo_le_mul p Φ, rks_le_one h Φ]

end QuaternionForms.Stepanov

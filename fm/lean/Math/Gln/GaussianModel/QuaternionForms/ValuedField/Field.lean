import Gln.GaussianModel.QuaternionForms.Foundations.ValuedField

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology

variable {k E : Type} [OpField k] [OpField E] {a b : E}

instance (priority := 90) OpField.dedekind : IsDedekindFiniteMonoid E where
  mul_eq_one_symm {a b} h :=
    (isUnit_iff_rank.2 ((rank_le_one a).antisymm (by simpa [h] using rank_mul_le_left a b))).mul_left_cancel (by simp [← mul_assoc, h])

theorem mul_dvd_of_rank (h : ‖a‖ ≤ ‖a * b‖) : a * b ∣ a := by
  obtain ⟨y, e⟩ := OpField.regular (a * b)
  have r := rank_one_sub_mul (e := a * b * y) (x := a) (y := b * y) (by rw [← mul_assoc, e]) (mul_assoc ..).symm
  rw [rank_mul_quasi e, h.antisymm (rank_mul_le_left ..), sub_self, norm_eq_zero] at r
  exact ⟨y * a, by linear_combination (norm := noncomm_ring) r⟩

theorem exists_mul_of_rank (h : ‖a‖ ≤ ‖b * a‖) : ∃ c, a = c * (b * a) := by
  obtain ⟨y, e⟩ := OpField.regular (b * a)
  have r := rank_frobenius b a (1 - y * (b * a))
  rw [show b * a * (1 - y * (b * a)) = 0 by linear_combination (norm := noncomm_ring) -e, norm_zero] at r
  have z : a * (1 - y * (b * a)) = 0 := norm_le_zero_iff.1 (by linarith)
  exact ⟨a * y, by linear_combination (norm := noncomm_ring) z⟩

theorem rank_ringHom (φ : k →+* E) (a : k) : ‖φ a‖ = ‖a‖ := by
  have mono {x y : k} (l : ‖x‖ ≤ ‖y‖) : ‖φ x‖ ≤ ‖φ y‖ := by
    obtain ⟨a, b, rfl⟩ := exists_factor l
    simpa using rank_mul_le_mid ..
  have sum {F : Type} [OpField F] {n} {e : Fin n → F} (o : OrthogonalIdempotents e) (s : Finset (Fin n)) : ‖∑ i ∈ s, e i‖ = ∑ i ∈ s, ‖e i‖ := by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons i s m h =>
      rw [Finset.sum_cons, Finset.sum_cons, ← h]
      exact rank_add (o.idem i) o.isIdempotentElem_sum (o.mul_sum_of_notMem m)
        (by rw [Finset.sum_mul]; exact Finset.sum_eq_zero fun j l => o.ortho (ne_of_mem_of_not_mem l m))
  have step (n m : ℕ) (p : 0 < n) (l : m ≤ n) : ∃ x : k, ‖x‖ = m / n ∧ ‖φ x‖ = m / n := by
    have : Nonempty (Fin n) := ⟨⟨0, p⟩⟩
    obtain ⟨e, u, s, r⟩ := exists_matrix_units k (Fin n)
    have o : OrthogonalIdempotents fun i => e i i := ⟨fun i => by simp [IsIdempotentElem, u], fun i j d => by simp [u, d]⟩
    have r' i : ‖φ (e i i)‖ = (n : ℝ)⁻¹ := by
      have t := sum (o.map φ) .univ
      have c j : ‖φ (e j j)‖ = ‖φ (e i i)‖ := (mono (by simp [r])).antisymm (mono (by simp [r]))
      simp only [comp_apply, ← map_sum, s] at t
      exact eq_inv_of_mul_eq_one_right (by simpa [Finset.sum_congr rfl fun j _ => c j] using t.symm)
    obtain ⟨t, -, c⟩ := Finset.exists_subset_card_eq (s := (.univ : Finset (Fin n))) (n := m) (by simpa using l)
    exact ⟨∑ i ∈ t, e i i, by simp [sum o, r, c, div_eq_mul_inv], by simpa [r', c, div_eq_mul_inv] using sum (o.map φ) t⟩
  have between {r s : ℝ} (p : 0 ≤ r) (h : r < s) (l : s ≤ 1) : ∃ x : k, ‖φ x‖ = ‖x‖ ∧ r < ‖x‖ ∧ ‖x‖ < s := by
    obtain ⟨q, a, b⟩ := exists_rat_btwn h
    lift q to ℚ≥0 using by exact_mod_cast p.trans a.le
    have e : ((q : ℚ) : ℝ) = q.num / q.den := by rw [Rat.cast_nnratCast, NNRat.cast_def]
    rw [e] at a b
    obtain ⟨x, c, d⟩ := step q.den q.num q.den_pos (by exact_mod_cast (div_le_one (by exact_mod_cast q.den_pos)).1 (b.le.trans l))
    exact ⟨x, by rw [c, d], c ▸ a, c ▸ b⟩
  refine le_antisymm (not_lt.1 fun h => ?_) (not_lt.1 fun h => ?_) <;> obtain ⟨x, e, l, r⟩ := between (norm_nonneg _) h (rank_le_one _)
  · linarith [mono l.le]
  · linarith [mono r.le]

@[simp] theorem NHom.rank_map (φ : k →ᵣ E) (a : k) : ‖φ a‖ = ‖a‖ := rank_ringHom φ.toRingHom a
def NHom.toOpHom (φ : k →ᵣ E) : k →ₒ E := ⟨φ.toRingHom, φ.map_smul', φ.rank_map⟩
@[simp] theorem NHom.coe_toOpHom (φ : k →ᵣ E) : ⇑φ.toOpHom = φ := rfl
@[simp] theorem NHom.rank_coe_map {E : Type} [VField E] (φ : k →ᵣ 𝒪 E) (a : k) : ‖(φ a : E)‖ = ‖a‖ := ((𝒪.incl E).comp φ).rank_map a

end QuaternionForms

import Gln.Reciprocity.FontaineMazur.Traces.Size.Order
import Gln.Reciprocity.FontaineMazur.Traces.Size.SparsePoles

noncomputable section

open MvPolynomial Finset Real

namespace FontaineMazurTheory.Traces.Size.Order

variable {K : Type} [CommRing K] (O : Order K) {x : K} {D H : ℕ}

abbrev Index (D : ℕ) : Type := O.ι × exponents O.σ D

instance : Nonempty (O.Index D) := ⟨Classical.arbitrary _, 0, by simp⟩

def monomials (D : ℕ) (j : O.Index D) : K := O.θ (monomial j.2 1) * O.e j.1

theorem card_index : Fintype.card (O.Index D) = Fintype.card O.ι * (D + 1) ^ Fintype.card O.σ := by
  rw [Fintype.card_prod, Fintype.card_coe, card_exponents]

theorem succ_pow_le_two_pow (D d : ℕ) : (D + 1) ^ d ≤ 2 ^ (d * D) := by
  rw [pow_mul']
  exact Nat.pow_le_pow_left Nat.lt_two_pow_self d

theorem bounded_monomial (j : O.Index D) : Bounded (monomial j.2.1 (1 : ℤ)) D 0 :=
  .monomial (mem_exponents.1 j.2.2) le_rfl

theorem holds_monomials (j : O.Index D) : O.Holds (O.monomials D j) D 0 :=
  (O.holds_e (D := 0) (H := 0) j.1).θ_mul (O.bounded_monomial j)

theorem sum_smul_monomials (c : O.Index D → ℤ) : ∑ j, c j • O.monomials D j =
    O.val fun i => ∑ n : exponents O.σ D, monomial n (c (i, n)) := by
  simp only [Fintype.sum_prod_type, val_apply, map_sum, sum_mul, monomials, ← smul_mul_assoc,
    ← map_zsmul, smul_eq_mul, mul_one]

theorem linearIndependent_monomials (D : ℕ) : LinearIndependent ℤ (O.monomials D) := by
  classical
  refine Fintype.linearIndependent_iff.2 fun c hc ⟨i, n⟩ => ?_
  rw [sum_smul_monomials, map_eq_zero_iff _ O.val_injective] at hc
  simpa [coeff_sum] using congrArg (coeff n) (congrFun hc i)

variable {O} in
theorem Holds.mem_boundedSpan (h : O.Holds x D H) : x ∈ boundedSpan (O.monomials D) (2 ^ H) := by
  obtain ⟨v, rfl, hv⟩ := h
  refine ⟨fun j => (v j.1).coeff j.2, ?_, fun j => mod_cast (hv j.1).abs_coeff_le j.2⟩
  rw [sum_smul_monomials]
  congr 1
  funext i
  rw [sum_coe_sort (exponents O.σ D) fun n => monomial n ((v i).coeff n)]
  exact (v i).as_sum.trans (sum_subset (hv i).support_subset fun n _ hn => by simpa using hn)

theorem holds_of_mem (h : x ∈ boundedSpan (O.monomials D) (2 ^ H)) :
    O.Holds x D (H + Fintype.card O.σ * D) := by
  obtain ⟨c, rfl, hc⟩ := h
  refine ⟨_, (O.sum_smul_monomials c).symm, fun i => .sum (fun n _ => .monomial (mem_exponents.1 n.2) ?_)
    (by simpa using succ_pow_le_two_pow ..)⟩
  zify
  exact_mod_cast hc (i, n)

theorem linearIndependent_const_mul [IsDomain K] {κ : Type*} {μ : κ → K} (h : LinearIndependent ℤ μ)
    {y : K} (ne : y ≠ 0) : LinearIndependent ℤ fun j => y * μ j :=
  h.map' (LinearMap.mulLeft ℤ y) (LinearMap.ker_eq_bot.2 (mul_right_injective₀ ne))

variable {ℓ : ℕ} [Fact ℓ.Prime] (O : Order ℤ_[ℓ])

theorem isSmall {y : ℤ_[ℓ]} (ne : y ≠ 0) {s : Set ℚ_[ℓ]} {Λ : ℝ}
    (h : ∀ b ∈ s, ∃ a : ℤ_[ℓ], b = a ∧ O.Holds (y * a) D H)
    (le : (Fintype.card O.ι * (D + 1) ^ Fintype.card O.σ + H : ℕ) ≤ Λ) : IsSmall Λ s := by
  have ne : (y : ℚ_[ℓ]) ≠ 0 := by simpa using ne
  rw [← card_index, Nat.cast_add] at le
  let e := (Fintype.equivFin (O.Index D)).symm
  let f := (PadicInt.Coe.ringHom (p := ℓ)).toAddMonoidHom.toIntLinearMap
  refine ⟨_, fun j => (y : ℚ_[ℓ])⁻¹ * f (O.monomials D (e j)), le_trans (by simp) le,
    linearIndependent_const_mul (((O.linearIndependent_monomials D).comp e e.injective).map' f
      (LinearMap.ker_eq_bot.2 Subtype.val_injective)) (inv_ne_zero ne), fun b hb => ?_⟩
  obtain ⟨a, rfl, ha⟩ := h b hb
  obtain ⟨c, eq, hc⟩ := ha.mem_boundedSpan
  refine ⟨fun j => c (e j), ?_, fun j => (hc _).trans ?_⟩
  · simp only [← mul_smul_comm, ← mul_sum, ← map_smul, ← map_sum]
    rw [e.sum_comp fun j => c j • O.monomials D j, ← eq]
    exact (inv_mul_cancel_left₀ ne _).symm
  · grw [exp_one_gt_two, exp_one_pow, exp_le_exp, ← le]
    exact le_add_of_nonneg_left (by positivity)

theorem exists_nearlyKeeps : ∃ c : ℕ, ∀ {N D₀ D H : ℕ} {a}, O.HasSize a D₀ → 0 < N →
    c * N * D₀ ≤ D → c * N * (D + 1) ≤ H → NearlyKeeps (O.monomials D) (2 ^ H) (N : ℝ)⁻¹ a := by
  set d := Fintype.card O.σ with hd
  set s := Fintype.card O.ι with hs
  refine ⟨2 * (15 + s + d), fun {N D₀ D H a} ⟨y, ne, hy, ha⟩ pos hD hH n ξ S hS => ?_⟩
  have le : D₀ ≤ D := (Nat.le_mul_of_pos_left _ (by positivity)).trans hD
  obtain ⟨D', eq⟩ := Nat.exists_eq_add_of_le le
  refine (hS.carry_smul_le (L := 2 ^ D₀)
    (linearIndependent_const_mul (O.linearIndependent_monomials D') (O.θ_ne_zero ne))
    (by rw [card_index, card_index]; gcongr; omega) (one_le_pow₀ one_le_two)
    (fun j => (((O.holds_monomials j).θ_mul hy).mono eq.ge le_rfl).mem_boundedSpan)
    fun j => Holds.mem_boundedSpan ?_).trans ?_
  · convert (ha j.1).θ_mul (O.bounded_monomial j) using 1
    · rw [monomials]; ring
    all_goals omega
  have rank : (Fintype.card (O.Index D) - Fintype.card (O.Index D') : ℝ) ≤
      Fintype.card (O.Index D) * (2 * N : ℝ)⁻¹ := by
    have ratio : d * (D₀ / (D + 1) : ℝ) ≤ (2 * N : ℝ)⁻¹ := by
      field_simp
      norm_cast
      linarith [Nat.zero_le ((15 + s) * N * D₀)]
    have eq' : (D' + 1 : ℝ) = (D + 1) * (1 + -(D₀ / (D + 1))) := by field_simp; simp [eq]; ring
    have : (D₀ / (D + 1) : ℝ) ≤ 1 := div_le_one_of_le₀ (by norm_cast; omega) (by positivity)
    simp only [card_index]
    push_cast
    grw [eq', mul_pow, ← one_add_mul_le_pow (a := -(D₀ / (D + 1) : ℝ)) (by linarith), ← ratio]
    linarith
  have size : 7 + log (Fintype.card (O.Index D) * 2 ^ D₀) ≤ log (2 ^ H) * (2 * N : ℝ)⁻¹ := by
    have card : (Fintype.card (O.Index D) : ℝ) ≤ 2 ^ s * 2 ^ (d * D) := by
      rw [card_index]
      exact_mod_cast Nat.mul_le_mul Nat.lt_two_pow_self.le (succ_pow_le_two_pow D d)
    have : (14 + (s + d * D + D₀) : ℝ) ≤ H * (2 * N : ℝ)⁻¹ := by
      field_simp
      norm_cast
      grw [le]
      linarith [Nat.zero_le (N * (14 * D + s * D + d + 1))]
    grw [card, ← pow_add, ← pow_add, log_pow, log_pow, mul_right_comm, ← this]
    push_cast
    linarith [log_two_gt_d9]
  have := log_nonneg hS.one_le
  grw [rank, size, ← hS.le_logCardTops]
  field_simp
  nlinarith [show (0 : ℝ) ≤ ξ.m by positivity]

end FontaineMazurTheory.Traces.Size.Order

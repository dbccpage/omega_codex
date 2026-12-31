import Gln.Reciprocity.FontaineMazur.Traces.Size.Poles
import Gln.Reciprocity.FontaineMazur.Traces.Size.Monomials
import Gln.Reciprocity.FontaineMazur.Primes.Density

noncomputable section

open Finset Real Filter

namespace FontaineMazurTheory.Traces.Size

theorem IsModerate.of_eventually_le {f g : ℕ → ℕ} (hg : IsModerate g)
    (le : ∀ᶠ n in atTop, f n ≤ g n) : IsModerate f := by
  obtain ⟨n₀, le⟩ := eventually_atTop.1 le
  refine (hg.add (.const ((range n₀).sup f))).imp fun C hC n => le_trans ?_ (hC n)
  rcases lt_or_ge n n₀ with h | h
  · exact le_add_left (le_sup (mem_range.2 h))
  · exact le_add_right (le n h)

theorem IsModerate.eventually_le_pow {f : ℕ → ℕ} (hf : IsModerate f) :
    ∀ᶠ C : ℕ in atTop, ∀ (n : ℕ) (y : ℝ), 2 ≤ y → n ≤ 4 * y → f n ≤ y ^ C := by
  obtain ⟨c, hc⟩ := hf
  filter_upwards [eventually_ge_atTop (4 * c)] with C hC n y two le
  have : (n + 2 : ℝ) ≤ y ^ 4 := by nlinarith [pow_le_pow_left₀ two_pos.le two 3]
  calc (f n : ℝ) ≤ (n + 2) ^ c := mod_cast hc n
    _ ≤ _ := by grw [this, ← pow_mul]; exact pow_le_pow_right₀ (by linarith) hC

section

variable {α : Type*} [DecidableEq α] [Nonempty α] {f : ℕ → Finset α} {s S : Finset ℕ} {M W Λ n : ℕ}

theorem exists_representatives (bad : Finset α) (card : ∀ p ∈ s, #(f p) ≤ M)
    (lt : #bad + n * M < #(s.biUnion f)) :
    ∃ t ⊆ s, ∃ ϖ : ℕ → α, #t = n ∧ Set.InjOn ϖ t ∧ ∀ p ∈ t, ϖ p ∈ f p ∧ ϖ p ∉ bad := by
  induction n with
  | zero => exact ⟨∅, by simp⟩
  | succ n ih =>
    have lt : #bad + n * M < #(s.biUnion f) := by linarith
    obtain ⟨t, sub, ϖ, rfl, injective, mem⟩ := ih lt
    obtain ⟨a, ha, new⟩ := exists_mem_notMem_of_card_lt_card (s := bad ∪ t.biUnion f) <|
      lt_of_le_of_lt (by grw [card_union_le, card_biUnion_le_card_mul t f M fun p hp => card p (sub hp)]) lt
    obtain ⟨p, hp, ha⟩ := mem_biUnion.1 ha
    simp only [mem_union, mem_biUnion, not_or, not_exists, not_and] at new
    refine ⟨insert p t, insert_subset hp sub, fun q => if q ∈ t then ϖ q else a,
      card_insert_of_notMem fun h => new.2 p h ha, ?_, by grind⟩
    simp only [Set.InjOn, mem_coe] at injective ⊢
    grind

theorem exists_rare (bad : Finset α) (sub : s ⊆ S) (card : ∀ p ∈ S, #(f p) ≤ M) (hW : weight S ≤ W)
    (pos : 0 < Λ) (lt : #bad + M * W * Λ + n * M < #(s.biUnion f)) :
    ∃ t ⊆ s, ∃ ϖ : ℕ → α, #t = n ∧ Set.InjOn ϖ t ∧
      ∀ p ∈ t, ϖ p ∈ f p ∧ ϖ p ∉ bad ∧ weight {q ∈ S | ϖ p ∈ f q} ≤ (Λ : ℝ)⁻¹ := by
  set F := {a ∈ s.biUnion f | (Λ : ℝ)⁻¹ < weight {q ∈ S | a ∈ f q}}
  have few : #F ≤ M * W * Λ := by
    rify
    rw [← mul_inv_le_iff₀ (by positivity), ← nsmul_eq_mul]
    calc _ ≤ ∑ a ∈ F, weight {q ∈ S | a ∈ f q} :=
          card_nsmul_le_sum _ _ _ fun a ha => (mem_filter.1 ha).2.le
      _ = ∑ q ∈ S, ∑ _a ∈ F ∩ f q, log q / q := sum_comm' (by simp; tauto)
      _ ≤ ∑ q ∈ S, M * (log q / q) := sum_le_sum fun q hq => by
          grw [sum_const, nsmul_eq_mul, inter_subset_right, card q hq]
      _ ≤ _ := by grw [← mul_sum, ← hW, weight]
  obtain ⟨t, ht, ϖ, eq, injective, mem⟩ := exists_representatives (n := n) (bad ∪ F)
    (fun p hp => card p (sub hp)) (lt_of_le_of_lt (by grw [card_union_le, few]) lt)
  exact ⟨t, ht, ϖ, eq, injective, fun p hp => ⟨(mem p hp).1, fun h => (mem p hp).2 (mem_union_left _ h),
    not_lt.1 fun h => (mem p hp).2 (mem_union_right _
      (mem_filter.2 ⟨mem_biUnion.2 ⟨p, ht hp, (mem p hp).1⟩, h⟩))⟩⟩

end

namespace Order

variable {ℓ : ℕ} [Fact ℓ.Prime] (O : Order ℤ_[ℓ])

open Classical in
theorem exists_card_filter_le : ∃ c : ℕ, 0 < c ∧ ∀ τ, 0 < τ → ∃ bad : Finset O.Poly,
    #bad ≤ 2 * 2 ^ τ ∧ ∀ {D H} {t : Finset ℕ} {ϖ : ℕ → O.Poly} {a : ℕ → ℤ_[ℓ]}, Set.InjOn ϖ t →
      (∀ p ∈ t, ϖ p ∈ O.poles (a p) ∧ ϖ p ∉ bad) → ∀ ψ ∈ boundedSpan (O.monomials D) (2 ^ H), ψ ≠ 0 →
      τ * #{p ∈ t | a p * ψ ∈ O.regular (ϖ p)} ≤ c * (H + τ * (D + 1)) := by
  obtain ⟨c, hc⟩ := O.exists_card_cancelled_le
  refine ⟨(c + 1) * (Fintype.card O.σ + 2), by positivity, fun τ pos =>
    ⟨(Ico (-(2 ^ τ : ℕ) : ℤ) (2 ^ τ : ℕ)).image MvPolynomial.C, card_image_le.trans ?_,
      fun {D H t ϖ a} injective mem ψ hψ ne => ?_⟩⟩
  · rw [Int.card_Ico]
    omega
  rw [← card_image_of_injOn (injective.mono (coe_subset.2 (filter_subset _ t)))]
  refine (hc (O.holds_of_mem hψ) ne (fun n hn => ?_) (forall_mem_image.2 fun p hp =>
    ⟨a p, (mem p (mem_filter.1 hp).1).1, (mem_filter.1 hp).2⟩)).trans ?_
  · obtain ⟨p, hp, eq⟩ := mem_image.1 hn
    by_contra lt
    exact (mem p (mem_filter.1 hp).1).2 (mem_image.2 ⟨n, mem_Ico.2 (by omega), eq.symm⟩)
  · rw [mul_assoc]
    refine Nat.mul_le_mul c.le_succ ?_
    linarith [Nat.mul_le_mul_left (Fintype.card O.σ + 1) (Nat.le_mul_of_pos_left (D + 1) pos),
      Nat.zero_le (Fintype.card O.σ * (H + 1) + H + D)]

theorem exists_isSmall : ∃ C, ∀ {D} {A : Set ℤ_[ℓ]} {t : Finset O.Poly} {Λ : ℝ} {s : Set ℚ_[ℓ]},
    #t ≤ D → (∀ a ∈ A, O.HasSize a D ∧ O.poles a ⊆ t) → ((D + 2) ^ C : ℕ) ≤ Λ →
    ((∀ b ∈ s, ∃ a ∈ A, b = a) ∨ ∀ b ∈ s, ∃ a ∈ A, ∃ x, O.Holds x D 0 ∧ b = ↑(a * x)) →
    IsSmall Λ s := by
  obtain ⟨c, hc⟩ := O.exists_denominator
  obtain ⟨C, hC⟩ : IsModerate fun D => Fintype.card O.ι * (D + (D + 2) ^ c + 1) ^ Fintype.card O.σ +
    (0 + (D + 2) ^ c + Fintype.card O.ι) := by moderate
  refine ⟨C, fun {D A t Λ s} card h le cases => ?_⟩
  obtain ⟨y, ne, hy⟩ := hc card h
  have le := (Nat.cast_le.2 (hC D)).trans le
  have holds {a x} (ha : a ∈ A) (hx : O.Holds x D 0) :=
    hx.mul_of_basis (a := y * a) fun i => (mul_assoc y a _).symm ▸ hy a ha i
  rcases cases with h | h
  · obtain ⟨i⟩ := O.nonempty
    refine O.isSmall (mul_ne_zero ne (right_ne_zero_of_mul (O.θ_mul_e_ne_zero one_ne_zero i)))
      (fun b hb => ?_) le
    obtain ⟨a, ha, eq⟩ := h b hb
    exact ⟨a, eq, by rw [mul_right_comm]; exact holds ha (O.holds_e i)⟩
  · refine O.isSmall ne (fun b hb => ?_) le
    obtain ⟨a, ha, x, hx, eq⟩ := h b hb
    exact ⟨_, eq, by rw [← mul_assoc]; exact holds ha hx⟩

end Order

end FontaineMazurTheory.Traces.Size

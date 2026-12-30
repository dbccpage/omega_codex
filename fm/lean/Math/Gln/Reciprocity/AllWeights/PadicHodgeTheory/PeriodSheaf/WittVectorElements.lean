import Gln.Functoriality.SmallRank.PadicHodgeTheory.PerfectRings.AdicCompletion

set_option maxHeartbeats 200000

noncomputable section

open PadicHodge PerfectRingCohomology

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.Graded

variable {p : ℕ} [Fact p.Prime]

theorem mem_pow (c : PerfectTestObject p) (k : ℕ) (x : WittVector p c.T) :
    x ∈ RingHom.ker c.θ ^ k ↔ WittVector.map c.s (xi p) ^ k ∣ x := by
  rw [c.ker, Ideal.span_singleton_pow, Ideal.mem_span_singleton]

theorem pow_cong {R : Type} [CommRing R] {x P s c v a b : R} (h : s - c * (x * v) = P * a + x ^ 2 * b) (j : ℕ) :
    ∃ A B, c ^ j * (x * v) ^ j - s ^ j = x ^ (j + 1) * A + P * B := by
  obtain ⟨B, hB⟩ := sub_dvd_pow_sub_pow s (x * (c * v + x * b)) j
  obtain ⟨A, hA⟩ := sub_dvd_pow_sub_pow (c * v + x * b) (c * v) j
  refine ⟨-b * A, -a * B, ?_⟩
  rw [mul_pow] at hA hB
  rw [mul_pow]
  generalize (c * v + x * b) ^ j = T at hA hB
  linear_combination -hB - x ^ j * hA - B * h

theorem binom {R : Type} [CommRing R] (e : R) (m : ℕ) : ∃ d, e ^ m = 1 + m * (e - 1) + (e - 1) ^ 2 * d := by
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨d, hd⟩ := ih
    exact ⟨d * e + m, by rw [pow_succ, hd]; push_cast; ring⟩

theorem exists_v : ∃ v w z : Ainf p, mu p = xi p * v ∧ (p : Ainf p) = v * w + xi p * z := by
  obtain ⟨u, hu⟩ := (associated_xt_xi (fl1 (p := p)).ep.1 (fl1 (p := p)).ep.2).symm
  have h : mu1 p ∣ xt (ep p) - p := by
    have e : xt (ep p) - p = ∑ i ∈ Finset.range p, (tm (ep p) ^ i - 1) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_one, xt]
    rw [e]
    exact Finset.dvd_sum fun i _ => sub_one_dvd_pow_sub_one _ _
  obtain ⟨w, hw⟩ := h
  refine ⟨mu1 p * u, -w * ↑u⁻¹, u, by rw [mu_eq, ← hu]; ring, ?_⟩
  linear_combination -hw - hu + mu1 p * w * u.mul_inv

theorem σ_mu (g : Γ p) (n : ℕ) : ∃ a b : Ainf p,
    σA g (mu p) - algebraMap ℤ_[p] (Ainf p) (cyclotomicCharacter (Qp p) p g.toRingEquiv).val * mu p = (p : Ainf p) ^ n * a + xi p ^ 2 * b := by
  obtain ⟨a, b, h⟩ := Ideal.mem_span_pair.1 ((ai (p := p)).pow n 2 (teichmuller_sub_mem_ainfIdeal_pow_of_pFlat_pow_dvd (k := n + 1) ((fl1 (p := p)).epsilonGaloisAction g (p ^ (n + 1)))))
  obtain ⟨v, -, -, hv, -⟩ := exists_v (p := p)
  have h1 : (p : ℤ_[p]) ^ n ∣ (cyclotomicCharacter (Qp p) p g.toRingEquiv).val - (PadicInt.toZModPow (p ^ (n + 1)) (cyclotomicCharacter (Qp p) p g.toRingEquiv).val).val := by
    refine (pow_dvd_pow _ (n.le_succ.trans (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le)).trans ?_
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
  generalize (PadicInt.toZModPow (p ^ (n + 1)) (cyclotomicCharacter (Qp p) p g.toRingEquiv).val).val = m at h h1
  obtain ⟨r, hr⟩ := map_dvd (algebraMap ℤ_[p] (Ainf p)) h1
  rw [map_sub, map_pow, map_natCast, map_natCast] at hr
  obtain ⟨d, hd⟩ := binom (tm (ep p ^ p)) m
  have e : σA g (mu p) = tm (σF g (ep p ^ p)) - 1 := by rw [mu, map_sub, galois_teichmuller_ainf, map_one]
  have e' : tm (ep p ^ p) - 1 = mu p := rfl
  rw [tiltTeichmuller_pow _ m, hd, e'] at h
  refine ⟨a - r * mu p, b + v ^ 2 * d, ?_⟩
  linear_combination e - h - mu p * hr + d * (mu p + xi p * v) * hv

theorem exists_v_pow (c : PerfectTestObject p) (j : ℕ) : ∃ v w z : WittVector p c.T,
    WittVector.map c.s (mu p) ^ j = WittVector.map c.s (xi p) ^ j * v ∧
      (p : WittVector p c.T) ^ j = v * w + WittVector.map c.s (xi p) * z := by
  obtain ⟨v, w, z, hv, hp⟩ := exists_v (p := p)
  obtain ⟨y, hy⟩ := sub_dvd_pow_sub_pow (p : Ainf p) (v * w) j
  have e : (p : Ainf p) ^ j = v ^ j * w ^ j + xi p * (z * y) := by linear_combination hy + y * hp
  have e' := congrArg (WittVector.map c.s) e
  rw [map_pow, map_natCast, map_add, map_mul, map_mul] at e'
  exact ⟨_, _, _, by rw [hv, map_mul, mul_pow, map_pow], e'⟩

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.Graded

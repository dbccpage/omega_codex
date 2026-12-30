import Gln.Reciprocity.FontaineMazur.Local.Tower
import Gln.Reciprocity.FontaineMazur.Local.Fibres.PlaceSums

noncomputable section

open Real MeasureTheory Set FontaineMazurTheory.Primes

namespace FontaineMazurTheory.Local.Lattice.Scheme

variable {K : Type} [Group K] [TowerGroup K] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {Λ : DepthSpace}
  {G : Ground Λ} (T : Tower K Ω G) (N : Level Ω)

open Classical in
theorem chebotarev : ∃ c > (0 : ℝ), ∃ u₀ : ℝ, ∀ u ≥ u₀, ∀ γ,
    |(∫ v, (if log (T.prime v) ∈ Icc u (u + 1) ∧ N.res (T.gal (T.sheet v)) = γ then 1 else 0) / (T.prime v : ℝ)) -
      (Fintype.card Gal(N.Fixed/ℚ) : ℝ)⁻¹| ≤ c * exp (-u / 20) := by
  obtain ⟨c, pos, bound⟩ := abs_sum_law_mul_sub_le N.Fixed
  refine ⟨c, pos, ((ramified N.Fixed).sup id : ℕ), fun u hu γ => ?_⟩
  have mem p : p ∈ between (exp u) (exp (u + 1)) ↔ p.Prime ∧ log p ∈ Icc u (u + 1) := by
    rw [between, Finset.mem_filter, and_comm]
    refine and_congr_right fun hp => ?_
    have : (0 : ℝ) < p := Nat.cast_pos.2 hp.pos
    rw [Finset.mem_Icc, Nat.ceil_le, Nat.le_floor_iff (exp_pos _).le, mem_Icc, le_log_iff_exp_le this, log_le_iff_le_exp this]
  let B p := {v | T.prime v = p ∧ N.res (T.gal (T.sheet v)) = γ}
  have meas p : MeasurableSet (B p) := (T.measurable_prime (measurableSet_singleton p)).inter
    (T.measurable_sheet (isClosed_singleton.preimage (N.continuous_res.comp T.continuous_gal)).measurableSet)
  have int {p : ℕ} (hp : p.Prime) : Integrable ((B p).indicator (1 : T.Place → ℝ)) :=
    (integrable_indicator_iff (meas p)).2 (integrableOn_const
      (ne_top_of_le_ne_top (T.volume_prime hp ▸ ENNReal.ofReal_ne_top) (measure_mono fun _ h => h.1)))
  have eq v : (if log (T.prime v) ∈ Icc u (u + 1) ∧ N.res (T.gal (T.sheet v)) = γ then 1 else 0) / (T.prime v : ℝ) =
      ∑ p ∈ between (exp u) (exp (u + 1)), (B p).indicator 1 v / (p : ℝ) := by
    simp only [indicator_apply, B, mem_setOf_eq, ite_and, ite_div, zero_div, Finset.sum_ite_eq, mem, Pi.one_apply]
    obtain h | h := T.prime_or v <;> simp [h]
  simp only [eq]
  rw [integral_finset_sum _ fun p hp => (int ((mem p).1 hp).1).div_const _]
  have := bound (fun g => if g = γ then 1 else 0) 1 (exp u) (exp (u + 1)) (fun g => by split_ifs <;> simp) (exp_pos _) (by simp)
  rw [← exp_sub, log_exp, ← exp_mul, show u * -(1 / 20) = -u / 20 by ring, mul_one] at this
  refine le_of_eq_of_le (congrArg _ (congrArg₂ _ (Finset.sum_congr rfl fun p hp => ?_) ?_)) this
  · obtain ⟨hp, le, -⟩ := (mem p).1 hp
    have good : p ∉ ramified N.Fixed := fun h => by
      have : (p : ℝ) ≤ ((ramified N.Fixed).sup id : ℕ) := Nat.cast_le.2 (Finset.le_sup (f := id) h)
      linarith [log_le_sub_one_of_pos (Nat.cast_pos.2 hp.pos)]
    have e : T.chart ((B p).indicator 1) = _ := T.depth_eq N.Fixed hp good γ
    rw [integral_div, ← T.chart.size_eq (int hp), e, PlaceDepths.size_eq _ hp good]
    simp; ring
  · simp [Finset.expect_eq_sum_div_card]

end FontaineMazurTheory.Local.Lattice.Scheme

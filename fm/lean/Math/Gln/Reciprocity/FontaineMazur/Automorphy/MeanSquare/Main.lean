import Gln.Reciprocity.FontaineMazur.Automorphy.MeanSquare.Integrals
import Gln.Reciprocity.FontaineMazur.Automorphy.ShalikaSeries.RestrictedWhittakerNorm

open NumberField Filter Real

namespace FontaineMazurTheory.Automorphy

open MeanSquare

private theorem frequently_near {Q : ℝ → Prop} (h : ∃ᶠ X in atTop, Q X) (α : ℝ) {β : ℝ} (hβ : 0 < β) :
    ∃ᶠ e : ℕ in atTop, ∃ X, Q X ∧ α + e * β ≤ X ∧ X ≤ α + e * β + β :=
  (tendsto_nat_floor_atTop.comp ((tendsto_atTop_add_const_right _ (-α) tendsto_id).atTop_div_const hβ)).frequently <|
    (h.and_eventually (eventually_ge_atTop α)).mono fun X h => by
      have h₁ := (le_div_iff₀ hβ).1 (Nat.floor_le (div_nonneg (le_add_neg_iff_le.2 h.2) hβ.le))
      have h₂ := (div_lt_iff₀ hβ).1 (Nat.lt_floor_add_one ((X + -α) / β))
      exact ⟨X, h.1, by dsimp; linarith, by dsimp; linarith⟩

private theorem absurd_bounds {A Λ C ω : ℝ} (hA : 5 ≤ A) (hΛ : 3 ≤ Λ) (hC : 24 * C ≤ Λ) (hω : 1 ≤ exp Λ * ω)
    (h : exp ((A - 1) * Λ) * ω ≤ 8 * (C * (3 * Λ)) + 2 * (exp Λ * (exp ((A - 3) * Λ) * ω))) : False := by
  have e := add_one_le_exp Λ
  have big : exp Λ * exp Λ * 1 ≤ exp ((A - 3) * Λ) * (exp Λ * ω) := by rw [← exp_add]; gcongr; nlinarith
  rw [show (A - 1) * Λ = (A - 3) * Λ + Λ + Λ by ring, exp_add, exp_add] at h
  have : 24 * C * Λ < exp Λ * exp Λ := by nlinarith
  linarith [mul_le_mul_of_nonneg_right (show 3 ≤ exp Λ by linarith) (le_trans (by positivity) big)]

theorem exists_not_smallOperators {K : Type} [Field K] [NumberField K] {d : ℕ} {a : Place K → Fin d → ℂ} {θ : ℝ}
    (ha : ∀ v i, ‖a v i‖ ≤ 1) (mean : HasDirichletMean (fun v => ‖∑ i, a v i‖ ^ 2) 1) (hθ : 0 < θ) (series : ∀ j > 0, SmallSeries a j θ) :
    ∃ P, ∀ p : ℕ → ℕ, (∀ N, 0 < p N) → (∃ c, ∀ N ≥ 2, p N ≤ N ^ c) →
      ¬∀ l ∈ Finset.Icc 1 P, SmallOperators (fun N => off (N * p N) a) l := by
  obtain ⟨P, hP⟩ := exists_nat_ge (max θ⁻¹ 1)
  rw [max_le_iff, inv_le_iff_one_le_mul₀ hθ] at hP
  refine ⟨6 * P + 1, fun p hp ⟨cp, hcp⟩ small => ?_⟩
  obtain ⟨c₁, ⟨n, hn, point⟩, hc₁⟩ := ((eventually_pointwise ha hp small).and
    (eventually_ge_atTop (18 + 8 * Module.finrank ℚ K * (1 + cp)))).exists
  have c2 : (2 : ℝ) ≤ c₁ := mod_cast (by omega)
  obtain ⟨A, hA⟩ : ∃ A : ℕ, (A : ℝ) = 6 * P * c₁ := ⟨6 * P * c₁, by simp⟩
  have A5 : (5 : ℝ) ≤ A := by nlinarith [hP.2]
  have δ0 : 0 < (A : ℝ)⁻¹ := by positivity
  obtain ⟨cd, hcd⟩ := exists_abs_degree_ball_le K n
  obtain ⟨cs, hcs⟩ := exists_le_lintegral_seed K n
  obtain ⟨_, finite⟩ := exists_lintegral_seed_le K n
  obtain ⟨C, C0, slab⟩ := exists_quotientMeasure_degree_Icc_le K n hn
  obtain ⟨A₀, tail⟩ := exists_energy_tail_le n ha δ0
  obtain ⟨k, ⟨m, m0, point⟩, hk⟩ := (point.and (eventually_gt_atTop (cd + cs))).exists
  have k1 : (1 : ℝ) ≤ k := mod_cast (by omega)
  obtain ⟨R, R0, point⟩ := eventually_divisible.1 point
  obtain ⟨N₀, two, discr, seeds⟩ := series n hn 0 m (2 * (A + 2) * k)
  have L0 : 0 < log N₀ := log_pos (mod_cast two)
  obtain ⟨e, ⟨X, ⟨s, hs, large⟩, X₁, X₂⟩, ⟨w, seed, stable⟩, e0, ⟨hcs, finite, hN⟩, big⟩ :=
    ((frequently_near (frequently_le_sum mean (fun _ => by positivity) δ0) (A * k * log R) (β := A * k * log N₀) (by positivity)).and_eventually
      (seeds.and ((eventually_gt_atTop 0).and (((tendsto_pow_atTop_atTop_of_one_lt (r := N₀) two).eventually
        (hcs.and (finite.and (eventually_ge_atTop (n + 2))))).and ((tendsto_natCast_atTop_atTop.atTop_mul_const L0).eventually_gt_atTop
          (log R ⊔ 3 ⊔ 24 * C ⊔ A₀ ⊔ (A * k * log N₀ + 1) ⊔ Module.finrank ℚ K * log N₀)))))).exists
  simp only [max_lt_iff, and_assoc] at big
  obtain ⟨bR, b3, bC, bA, bX, bN⟩ := big
  have logN : log (R * N₀ ^ e : ℕ) = log R + e * log N₀ := by push_cast; rw [log_mul (by positivity) (by positivity), log_pow]
  have dvd : N₀ ^ e ∣ R * N₀ ^ e := dvd_mul_left ..
  have pos : 0 < R * N₀ ^ e := by positivity
  replace point := point _ pos (dvd_mul_right ..) _ w seed hN dvd
  generalize R * N₀ ^ e = N at *
  have leN := Nat.le_of_dvd pos dvd
  have pow : ((N ^ k : ℕ) : ℝ) = exp (k * log N) := by rw [exp_nat_mul, exp_log (by positivity), Nat.cast_pow]
  have good : IsGoodSeed (N₀ ^ e) m (k * log N) w := ⟨seed, m0, by omega, discr.pow e0.ne',
    fun g hg => (hcd N (by omega) g (ball_mono dvd pos hg)).trans (by gcongr; omega)⟩
  have Λ₁ : e * log N₀ ≤ k * log N := le_trans (by linarith [log_natCast_nonneg R]) (le_mul_of_one_le_left (by positivity) k1)
  have Λ₂ : k * log N ≤ k * (2 * (e * log N₀)) := by gcongr _ * ?_; linarith
  rw [show A * k * log R + e * (A * k * log N₀) = A * (k * log N) by rw [logN]; ring] at X₁ X₂
  generalize k * log N = Λ at *
  have Λ0 : 0 ≤ Λ := by linarith
  have AΛ := mul_le_mul_of_nonneg_right A5 Λ0
  have cΛ := mul_le_mul_of_nonneg_right c2 Λ0
  have lower := good.le_energy (a := a) hn (s := s) (x := (A - 1) * Λ) (y := (A + 2) * Λ) fun v hv => ⟨fun div => by
    have := (Finset.single_le_sum (fun v _ => (Poles.log_q_pos v).le) ((Poles.mem_above (by omega)).2 (Hecke.divides_of_pow div))).trans
      (Poles.sum_log_above K (by omega))
    linarith [(hs v hv).1], by linarith [(hs v hv).1], by linarith [(hs v hv).2]⟩
  have upper := energy_le (s := .Icc 1 (N ^ k)) (A := fun D => low (N₀ ^ e) (D * N ^ k * p (D * N ^ k)) (c₁ * Λ)) measurableSet_Icc
    (good.compact ha ((A - 1) * Λ) ((A + 2) * Λ)) (fun _ => measurableSet_low) (fun _ _ _ => upper_mul_mem_low _) fun h y ⟨lo, hi⟩ => by
      by_cases! st : ¬SlopesLE (5 * (c₁ * Λ)) h
      · exact point h y (by rw [hA] at hi; push_cast; linarith) st
      rw [Poles.off_pow e0]
      refine .inl ((stable _ h (by linarith) (by grw [hi, Λ₂]; push_cast; linarith) (st.mono ?_)).trans (by simp))
      have : 5 * (P * (c₁ * Λ)) ≤ degree h := by
        rw [hA] at lo; linarith [mul_le_mul_of_nonneg_right hP.2 (show 0 ≤ c₁ * Λ by positivity)]
      grw [← this]; linarith [mul_le_mul_of_nonneg_right hP.1 (show 0 ≤ c₁ * Λ by positivity)]
  have tails (D) (hD : D ∈ Finset.Icc 1 (N ^ k)) := (tail good (D * N ^ k * p (D * N ^ k))
    (Nat.mul_pos (Nat.mul_pos (Finset.mem_Icc.1 hD).1 (by positivity)) (hp _)) (c₁ * Λ) ((A - 1) * Λ) ((A + 2) * Λ)).trans <|
    show _ ≤ ENNReal.ofReal (exp ((A - 3) * Λ)) * energy w by
      obtain ⟨D1, D2⟩ := Finset.mem_Icc.1 hD
      have := hp (D * N ^ k)
      have size : log (D * N ^ k * p (D * N ^ k) : ℕ) ≤ (1 + cp : ℕ) * (Λ + Λ) := by
        rw [log_le_iff_le_exp (by positivity), exp_nat_mul, exp_add, ← pow]
        norm_cast
        grw [hcp _ (le_mul_of_one_le_of_le D1 (le_trans (by omega) (Nat.le_self_pow (by omega) N))), D2, pow_add, pow_one]
      have : (A : ℝ)⁻¹ * ((A + 2) * Λ + Λ) ≤ 2 * Λ := (inv_mul_le_iff₀ (by positivity)).2 (by linarith)
      gcongr ENNReal.ofReal (exp ?_) * _
      grw [size, ← hc₁]; push_cast; linarith
  obtain ⟨ω, ω0, hω⟩ : ∃ ω ≥ 0, energy w = .ofReal ω :=
    ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal (ne_top_of_le_ne_top (by simp) (finite m w seed))).symm⟩
  refine absurd_bounds (Λ := Λ) (C := C) (ω := ω) A5 (by linarith) (by linarith) ?_ ?_
  · rw [← ENNReal.one_le_ofReal, ENNReal.ofReal_mul' ω0, ← hω, ← pow, ENNReal.ofReal_natCast]
    exact (hcs m m0 w seed).trans (mul_le_mul' (mod_cast (Nat.pow_le_pow_left leN cs).trans (Nat.pow_le_pow_right pos (by omega))) le_rfl)
  have first : (A - 1) * Λ ≤ (1 - (A : ℝ)⁻¹) * X := by
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left X₁ (sub_nonneg.2 (inv_le_one_of_one_le₀ (by linarith))))
    field_simp
  grw [first, large]
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_mul' ω0, ← hω]
  grw [lower, upper, slab, Finset.sum_le_sum tails]
  rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, ← ENNReal.ofReal_natCast, pow, hω,
    show (A + 2) * Λ - (A - 1) * Λ = 3 * Λ by ring]
  simp (disch := positivity) only [ENNReal.ofReal_add, ENNReal.ofReal_mul, ENNReal.ofReal_ofNat, le_rfl]

end FontaineMazurTheory.Automorphy

import Gln.Reciprocity.FontaineMazur.DeRham.Integrality.Poles.QuotientsOfIntegers

noncomputable section

open Real Filter NumberField PadicInt FontaineMazurTheory.Traces FontaineMazurTheory.Traces.Growth
open scoped Pointwise

namespace FontaineMazurTheory.DeRham.Integral.Poles

variable {E : Type} [Field E] [NumberField E] {ℓ n : ℕ} [hℓ : Fact ℓ.Prime] (ι : 𝓞 E →+* ℤ_[ℓ])

theorem exists_smallDigitSets : ∃ C ≥ (0 : ℝ), ∀ᶠ L in atTop, ∃ T : DigitSets ι C L,
    ∀ D ∈ Set.Icc 0 L, (T.S D).diff ⊆ ball ι T.n (2 * L - D + C) := by
  obtain ⟨c, c_nonneg, full⟩ := exists_mem_ball ι
  have a_pos := step_pos E ℓ
  have k_pos := degree_pos E
  have : 0 ≤ degree E * (c + 4 + 2 * step E ℓ) := by positivity
  refine ⟨degree E * (c + 4 + 2 * step E ℓ) + (2 * c + 4 + 4 * step E ℓ), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (10 * (c + 1 + step E ℓ))] with L large
  obtain ⟨n, lt_n, n_le⟩ := exists_mul_step E ℓ (y := 10 * L) (by linarith)
  have ex : ∀ D ∈ Set.Icc 0 L, ∃ S : Digits ℓ n, 2 * L - D < S.k * step E ℓ ∧
      S.k * step E ℓ ≤ 2 * L - D + step E ℓ ∧ S.diff ⊆ ball ι n (S.k * step E ℓ + c + 1) := by
    rintro D ⟨ge, le⟩
    obtain ⟨j, lt_j, j_le⟩ := exists_mul_step E ℓ (y := 2 * L - D) (by linarith)
    obtain ⟨S, rfl, sub⟩ := exists_digits ι (n := n)
      ((Nat.cast_le (α := ℝ)).1 (le_of_mul_le_mul_right (by linarith) a_pos)) (full j)
    exact ⟨S, lt_j, j_le, sub⟩
  have : Nonempty (Digits ℓ n) := (ex 0 ⟨le_rfl, by linarith⟩).nonempty
  choose! S lt_k k_le sub using ex
  refine ⟨⟨n, S, lt_n.le, by linarith, lt_k, k_le, fun D hD D' hD' x Y nonneg hx => ?_, ?_⟩,
    fun D hD => (sub D hD).trans (ball_mono ι (by linarith [k_le D hD]))⟩
  · refine (carry_le_of_subset_ball ι (Y := Y + (c + 1 + step E ℓ)) (by positivity)
      ((sub D hD).trans (ball_mono ι (by linarith))) ?_).trans (by linarith)
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨y, hy, rfl⟩ := sub D' hD' hu
    exact ⟨x * y, (hx.mul hy).mono (by linarith [lt_k D hD, k_le D' hD']), by simp⟩
  rintro D hD D' hD' u ⟨u_nonneg, u_le⟩ b spread
  obtain ⟨w, rfl⟩ : ∃ w, u = degree E * w := ⟨_, (mul_div_cancel₀ u k_pos.ne').symm⟩
  have w_nonneg := nonneg_of_mul_nonneg_right u_nonneg k_pos
  have w_le := le_mul_of_one_le_left w_nonneg (one_le_degree E)
  let Z := {z ∈ (S D').diff | toZModPow n b * z ∈ (S D).diff}
  choose x hx eq using fun z : Z => sub D' hD' z.2.1
  choose x' hx' eq' using fun z : Z => sub D hD z.2.2
  have := lt_k D' hD'
  have := k_le D' hD'
  have := k_le D hD
  obtain ⟨j, lt_j, j_le⟩ := exists_mul_step E ℓ (y := (S D').k * step E ℓ - w - 2 * step E ℓ)
    (by linarith [hD'.2])
  obtain ⟨i, lt_i, i_le⟩ := exists_mul_step E ℓ (y := c + 3 + w + 2 * step E ℓ) (by positivity)
  have card : ℓ ^ j < Nat.card Z := by
    have : Nonempty Z := ⟨0, (S D').zero_mem_diff, by simpa using (S D).zero_mem_diff⟩
    replace spread : (S D').k * log ℓ - log (Nat.card Z) ≤ degree E * w := spread
    rw [← Nat.cast_lt (α := ℝ), Nat.cast_pow, ← exp_mul_step E,
      ← lt_log_iff_exp_lt (mod_cast Nat.card_pos)]
    rw [log_eq_mul_step E ℓ] at spread
    linarith [mul_le_mul_of_nonneg_left j_le k_pos.le, mul_pos k_pos a_pos]
  obtain ⟨z, z', ne, dvd, hz, hz'⟩ := exists_fraction ι (b := b) (n := n)
    (fun z z' same => Subtype.ext (by rw [← eq z, ← eq z', same])) hx hx'
    (fun z => toZModPow_eq_iff.1 (by simp [eq, eq'])) card (full i) (by linarith [hD'.2]) (by linarith)
    (by linarith [hD.1, hD'.1])
  exact ⟨z, z', ne, (norm_le_of_dvd E dvd).trans (by gcongr exp (-(_ * ?_))), hz.mono (by linarith),
    hz'.mono (by linarith [mul_le_mul_of_nonneg_left lt_j.le k_pos.le])⟩

def scaled (S : Digits ℓ n) (u : ℤ_[ℓ]ˣ) : Digits ℓ n where
  k := S.k
  le := S.le
  set := (toZModPow n u.val * ·) '' S.set
  zero_mem := ⟨0, S.zero_mem, mul_zero _⟩
  existsUnique z := by
    have unit := u.isUnit.map (toZModPow n)
    obtain ⟨z, rfl⟩ := unit.dvd (a := z)
    obtain ⟨s, ⟨mem, dvd⟩, unique⟩ := S.existsUnique z
    refine ⟨_, ⟨⟨s, mem, rfl⟩, by simpa only [← mul_sub] using dvd.mul_left _⟩, ?_⟩
    rintro _ ⟨⟨s', mem', rfl⟩, dvd'⟩
    rw [unique s' ⟨mem', by simpa only [← mul_sub, unit.dvd_mul_left] using dvd'⟩]

theorem exists_of_mem_diff {S : Digits ℓ n} {u : ℤ_[ℓ]ˣ} {z} (h : z ∈ (scaled S u).diff) :
    ∃ y ∈ S.diff, z = toZModPow n u.val * y := by
  obtain ⟨_, ⟨s, hs, rfl⟩, _, ⟨t, ht, rfl⟩, rfl⟩ := h
  exact ⟨_, S.sub_mem_diff hs ht, (mul_sub ..).symm⟩

theorem spread_le_scaled (S S' : Digits ℓ n) (u : ℤ_[ℓ]ˣ) (b : ℤ_[ℓ]) :
    S.spread (toZModPow n (b * u)) S' ≤ (scaled S 1).spread (toZModPow n b) (scaled S' u) := by
  refine sub_le_sub_left ?_ _
  conv_rhs => rw [← Set.ncard_image_of_injective _ (u.isUnit.map (toZModPow n)).mul_right_injective]
  refine Digits.log_ncard_mono ?_
  rintro z ⟨h, h'⟩
  obtain ⟨y, hy, rfl⟩ := exists_of_mem_diff h
  obtain ⟨y', hy', eq⟩ := exists_of_mem_diff h'
  exact ⟨y, ⟨hy, by simpa [mul_assoc, eq] using hy'⟩, rfl⟩

variable {ι}

theorem carry_scaled_le {C L D D' Y : ℝ} (T : DigitSets ι C L) (hC : 0 ≤ C)
    (small : ∀ D ∈ Set.Icc 0 L, (T.S D).diff ⊆ ball ι T.n (2 * L - D + C)) (hD : D ∈ Set.Icc 0 L)
    (hD' : D' ∈ Set.Icc 0 L) (hY : 0 ≤ Y) (u v : ℤ_[ℓ]ˣ) {b : ℤ_[ℓ]}
    (hb : IsUnitQuotient ι (b * v) Y (D' - D + Y)) :
    (scaled (T.S D) u).carry (toZModPow T.n b • (scaled (T.S D') (u * v)).diff) ≤
      degree E * (Y + (C + 5 + step E ℓ)) := by
  obtain ⟨z, y, unit, eq, hz, hy⟩ := hb
  have lt := T.lt_k D hD
  refine le_trans ?_ ((carry_le_of_subset_ball ι (Y := Y + C + 2) (by positivity)
    ((small D hD).trans (ball_mono ι (by linarith))) subset_rfl).trans (by linarith))
  rw [Digits.carry, ← Set.ncard_image_of_injective _
    ((unit.mul u⁻¹.isUnit).map (toZModPow T.n)).mul_right_injective]
  refine Digits.log_ncard_mono ?_
  rintro _ ⟨c, ⟨top, mem⟩, rfl⟩
  refine ⟨Ideal.mul_mem_left _ _ top, 0, ⟨0, Digits.zero_mem_diff _, 0, Digits.zero_mem_diff _, add_zero _⟩,
    _, ?_, zero_add _⟩
  obtain ⟨_, ⟨c₁, h₁, c₂, h₂, rfl⟩, _, ⟨c₃, h₃, rfl⟩, rfl⟩ := mem
  obtain ⟨_, m₁, rfl⟩ := exists_of_mem_diff h₁
  obtain ⟨_, m₂, rfl⟩ := exists_of_mem_diff h₂
  obtain ⟨_, m₃, rfl⟩ := exists_of_mem_diff h₃
  obtain ⟨x₁, l₁, rfl⟩ := small D hD m₁
  obtain ⟨x₂, l₂, rfl⟩ := small D hD m₂
  obtain ⟨x₃, l₃, rfl⟩ := small D' hD' m₃
  refine ⟨_, ((hz.mul (l₁.add l₂)).add ((hy.mul l₃).mono (by linarith))).mono (by linarith), ?_⟩
  simp only [smul_eq_mul, ← map_mul, ← map_add]
  congr 1
  simp only [map_mul, map_add, ← eq, Units.val_mul]
  linear_combination -(ι z * (ι x₁ + ι x₂ + b * v * ι x₃)) * u.inv_mul

end FontaineMazurTheory.DeRham.Integral.Poles

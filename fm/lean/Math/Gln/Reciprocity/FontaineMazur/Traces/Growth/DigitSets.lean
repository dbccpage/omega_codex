import Gln.Reciprocity.FontaineMazur.Traces.Growth.House
import Gln.Reciprocity.FontaineMazur.Traces.Digits
import Gln.ForMathlib.NumberField.House.SmallResidue

noncomputable section

open Real Filter NumberField PadicInt
open scoped Pointwise

namespace FontaineMazurTheory.Traces.Growth

variable {E : Type} [Field E] [NumberField E] {ℓ n j : ℕ} [hℓ : Fact ℓ.Prime] (ι : 𝓞 E →+* ℤ_[ℓ])
  {h h' c : ℝ} {b b' : ℤ_[ℓ]}

variable (E ℓ) in
def step : ℝ := log ℓ / degree E

variable (E ℓ) in
theorem step_pos : 0 < step E ℓ := div_pos (log_pos (mod_cast hℓ.1.one_lt)) (degree_pos E)

variable (E ℓ) in
theorem log_eq_mul_step : log ℓ = degree E * step E ℓ := (mul_div_cancel₀ _ (degree_pos E).ne').symm

variable (E ℓ) in
theorem exp_mul_step (j : ℕ) : exp (degree E * (j * step E ℓ)) = ℓ ^ j := by
  rw [mul_left_comm, ← log_eq_mul_step, exp_nat_mul, exp_log (mod_cast hℓ.1.pos)]

variable (E ℓ) in
theorem exists_mul_step {y : ℝ} (nonneg : 0 ≤ y) :
    ∃ j : ℕ, y < j * step E ℓ ∧ j * step E ℓ ≤ y + step E ℓ := by
  have pos := step_pos E ℓ
  refine ⟨⌊y / step E ℓ⌋₊ + 1, (div_lt_iff₀ pos).1 (Nat.lt_succ_floor _), ?_⟩
  push_cast
  linarith [(le_div_iff₀ pos).1 (Nat.floor_le (div_nonneg nonneg pos.le))]

theorem toZModPow_eq_iff : toZModPow j b = toZModPow j b' ↔ (ℓ : ℤ_[ℓ]) ^ j ∣ b - b' := by
  rw [← RingHom.sub_mem_ker_iff, ker_toZModPow, Ideal.mem_span_singleton]

variable (E) in
theorem norm_le_of_dvd (h : (ℓ : ℤ_[ℓ]) ^ j ∣ b) : ‖b‖ ≤ exp (-(degree E * (j * step E ℓ))) := by
  rw [exp_neg, exp_mul_step]
  simpa using (norm_le_pow_iff_mem_span_pow b j).2 (Ideal.mem_span_singleton.2 h)

theorem HouseLE.eq_of_dvd {x y : 𝓞 E} (hx : HouseLE x h) (hy : HouseLE y h)
    (dvd : (ℓ : ℤ_[ℓ]) ^ j ∣ ι x - ι y) (lt : h + 1 < j * step E ℓ) : x = y :=
  sub_eq_zero.1 ((hx.sub hy).eq_zero (ι := ι) (norm_le_of_dvd E (by rwa [map_sub])) lt)

def ball (n : ℕ) (h : ℝ) : Set (ZMod (ℓ ^ n)) := {u | ∃ x, HouseLE x h ∧ toZModPow n (ι x) = u}

theorem ball_mono (le : h ≤ h') : ball ι n h ⊆ ball ι n h' :=
  fun _ ⟨x, hx, eq⟩ => ⟨x, hx.mono le, eq⟩

theorem add_subset_ball {s t} (hs : s ⊆ ball ι n h) (ht : t ⊆ ball ι n h) : s + t ⊆ ball ι n (h + 1) := by
  rintro _ ⟨u, hu, v, hv, rfl⟩
  obtain ⟨x, hx, rfl⟩ := hs hu
  obtain ⟨y, hy, rfl⟩ := ht hv
  exact ⟨x + y, hx.add hy, by simp⟩

theorem exists_mem_ball : ∃ c ≥ (0 : ℝ), ∀ j u, u ∈ ball ι j (j * step E ℓ + c) := by
  refine ⟨(2 * ∑ k, house (RingOfIntegers.basis E k : E)) ^ 2, by positivity, fun j u => ?_⟩
  have := step_pos E ℓ
  obtain ⟨y, eq, le⟩ := FiltrationCone.exists_map_eq_house_le (RingOfIntegers.basis E)
    ((toZModPow j).comp ι) (t := exp (j * step E ℓ)) (one_le_exp (by positivity)) (by
      rw [← Module.finrank_eq_card_chooseBasisIndex, RingOfIntegers.rank, ← exp_nat_mul, ← degree,
        exp_mul_step]
      simp) u.val
  refine ⟨y, houseLE_iff.2 (le.trans ?_), by rwa [map_natCast, ZMod.natCast_zmod_val] at eq⟩
  rw [exp_add, mul_comm]
  gcongr
  exact (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)

theorem exists_digits (le : j ≤ n) (full : ∀ u, u ∈ ball ι j h) :
    ∃ S : Digits ℓ n, S.k = j ∧ S.diff ⊆ ball ι n (h + 1) := by
  obtain ⟨S, eq, sub⟩ := Digits.exists_subset le (T := ball ι n h) ⟨0, houseLE_zero, by simp⟩ fun u => by
    obtain ⟨m, rfl⟩ := ZMod.natCast_zmod_surjective u
    obtain ⟨x, hx, eq⟩ := full (toZModPow j m)
    exact ⟨_, ⟨x, hx, rfl⟩, by simpa using map_dvd (toZModPow n) (toZModPow_eq_iff.1 eq.symm)⟩
  refine ⟨S, eq, ?_⟩
  rintro _ ⟨u, hu, v, hv, rfl⟩
  obtain ⟨x, hx, rfl⟩ := sub hu
  obtain ⟨y, hy, rfl⟩ := sub hv
  exact ⟨x - y, hx.sub hy, by simp⟩

theorem carry_le_of_subset_ball {S : Digits ℓ n} {K} {Y : ℝ} (nonneg : 0 ≤ Y)
    (hS : S.diff ⊆ ball ι n (S.k * step E ℓ + Y)) (hK : K ⊆ ball ι n (S.k * step E ℓ + Y)) :
    S.carry K ≤ degree E * (Y + 3 + step E ℓ) := by
  obtain ⟨t, lt, le⟩ := exists_mul_step E ℓ (y := Y + 3) (by linarith)
  have sub := add_subset_ball ι (add_subset_ball ι hS hS) (hK.trans (ball_mono ι (by linarith)))
  choose x hx eq using fun z : S.carries K => sub z.2.2
  have dvd (z : S.carries K) : ∃ y, ι (x z) = (ℓ : ℤ_[ℓ]) ^ S.k * y := by
    obtain ⟨m, hm⟩ := S.mem_primePowerIdeal_iff_pow_dvd.1 z.2.1
    obtain ⟨m, rfl⟩ := ZMod.natCast_zmod_surjective m
    have : toZModPow n (ι (x z)) = toZModPow n ((ℓ : ℤ_[ℓ]) ^ S.k * (m : ℤ_[ℓ])) := by
      simp [eq, hm]
    exact (dvd_sub_left (dvd_mul_right ..)).1 ((pow_dvd_pow _ S.le).trans (toZModPow_eq_iff.1 this))
  choose y hy using dvd
  have card := Nat.card_le_card_of_injective (fun z => toZModPow t (y z)) fun z z' same => by
    refine Subtype.ext ?_
    rw [← eq z, ← eq z', (hx z).eq_of_dvd ι (j := S.k + t) (hx z') ?_ (by push_cast; linarith)]
    rw [hy, hy, ← mul_sub, pow_add]
    exact mul_dvd_mul_left _ (toZModPow_eq_iff.1 same)
  have := degree_pos E
  have := step_pos E ℓ
  rw [Nat.card_zmod, Nat.card_coe_set_eq] at card
  obtain zero | pos := (S.carries K).ncard.eq_zero_or_pos
  · rw [Digits.carry, zero, Nat.cast_zero, log_zero]
    positivity
  · grw [← le, Digits.carry, log_le_iff_le_exp (mod_cast pos), exp_mul_step]
    exact_mod_cast card

theorem exists_fraction {α : Type} [Finite α] {x x' : α → 𝓞 E} (inj : Function.Injective x) {i : ℕ}
    (hx : ∀ a, HouseLE (x a) h) (hx' : ∀ a, HouseLE (x' a) h')
    (congr : ∀ a, (ℓ : ℤ_[ℓ]) ^ n ∣ b * ι (x a) - ι (x' a)) (card : ℓ ^ j < Nat.card α)
    (full : ∀ u, u ∈ ball ι i c) (hc : c ≤ h) (hij : h + 2 < (j + i) * step E ℓ)
    (hn : h + h' + 3 < n * step E ℓ) :
    ∃ z z' : 𝓞 E, z ≠ 0 ∧ (ℓ : ℤ_[ℓ]) ^ n ∣ b * ι z - ι z' ∧ HouseLE z (c + 1) ∧
      HouseLE z' (c + 1 + h' - h + degree E * (h + 1 - j * step E ℓ)) := by
  have := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card] at card
  have diff (a a') : (ℓ : ℤ_[ℓ]) ^ n ∣ b * ι (x a - x a') - ι (x' a - x' a') := by
    convert dvd_sub (congr a) (congr a') using 1
    simp only [map_sub]
    ring
  obtain ⟨a₁, a₂, ne, same⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun a => toZModPow j (ι (x a))) (by simpa)
  rw [toZModPow_eq_iff, ← map_sub] at same
  choose y hy y_eq using full
  obtain ⟨⟨a₃, u⟩, ⟨a₄, v⟩, ne', same'⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun a : α × ZMod (ℓ ^ i) => toZModPow (j + i) (ι (x a.1 + y a.2)))
    (by simpa [pow_add, hℓ.1.pos])
  have eq : x a₃ - x a₄ = y v - y u := by
    linear_combination ((hx a₃).add ((hy u).mono hc)).eq_of_dvd ι ((hx a₄).add ((hy v).mono hc))
      (toZModPow_eq_iff.1 same') (by push_cast; linarith)
  have small : HouseLE (x a₃ - x a₄) (c + 1) := eq ▸ (hy v).sub (hy u)
  refine ⟨_, _, fun zero => ne' ?_, diff a₃ a₄, small, ?_⟩
  · rw [inj (sub_eq_zero.1 zero), ← y_eq u, ← sub_eq_zero.1 (eq.symm.trans zero), y_eq]
  have cross := cross_eq (norm_le_of_dvd E (diff a₃ a₄)) (norm_le_of_dvd E (diff a₁ a₂))
    (((hx' _).sub (hx' _)).mul ((hx _).sub (hx _)))
    ((small.mul ((hx' _).sub (hx' _))).mono (by linarith)) (by linarith)
  refine HouseLE.mono (((hx a₁).sub (hx a₂)).norm_le_of_mul (sub_ne_zero.2 (inj.ne ne))
    (norm_le_of_dvd E same) (small.mul ((hx' a₁).sub (hx' a₂))) (by rw [← cross]; rfl)) (by linarith)

structure DigitSets (C L : ℝ) where
  n : ℕ
  S : ℝ → Digits ℓ n
  le_n : 10 * L ≤ n * step E ℓ
  n_le : n * step E ℓ ≤ 11 * L
  lt_k : ∀ D ∈ Set.Icc 0 L, 2 * L - D < (S D).k * step E ℓ
  k_le : ∀ D ∈ Set.Icc 0 L, (S D).k * step E ℓ ≤ 2 * L - D + step E ℓ
  carry_le : ∀ D ∈ Set.Icc 0 L, ∀ D' ∈ Set.Icc 0 L, ∀ {x Y}, 0 ≤ Y → HouseLE x (D' - D + Y) →
    (S D).carry (toZModPow n (ι x) • (S D').diff) ≤ degree E * Y + C
  nearFraction : ∀ D ∈ Set.Icc 0 L, ∀ D' ∈ Set.Icc 0 L, ∀ u ∈ Set.Icc 0 (L / 2), ∀ b,
    (S D).spread (toZModPow n b) (S D') ≤ u → NearFraction ι b L (u + C) (D' - D + 2 * u + C)

theorem exists_digitSets : ∃ C ≥ (0 : ℝ), ∀ᶠ L in atTop, Nonempty (DigitSets ι C L) := by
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
  refine ⟨n, S, lt_n.le, by linarith, lt_k, k_le, fun D hD D' hD' x Y nonneg hx => ?_, ?_⟩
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

variable {ι} in
theorem DigitSets.k_anti {C L D D' : ℝ} (T : DigitSets ι C L) (hD : D ∈ Set.Icc 0 L)
    (hD' : D' ∈ Set.Icc 0 L) (le : D ≤ D') : (T.S D').k ≤ (T.S D).k := by
  rw [← Nat.lt_add_one_iff, ← Nat.cast_lt (α := ℝ), ← mul_lt_mul_iff_left₀ (step_pos E ℓ)]
  push_cast
  linarith [T.lt_k D hD, T.k_le D' hD']

end FontaineMazurTheory.Traces.Growth

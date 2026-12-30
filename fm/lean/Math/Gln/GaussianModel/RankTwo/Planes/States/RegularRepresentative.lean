import Gln.GaussianModel.RankTwo.Planes.Lines.Descent
import Gln.GaussianModel.RankTwo.Planes.Lines.Basic

namespace RankTwoForms.Planes.States
open GaussianFoundations Maass Lattices Letters Sheets Filter
open scoped MatrixGroups Nat
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} (Y : Coordinate W) {r : Leg} {h ε : ℝ}

theorem eventually_lines (v) (e : 0 < ε) : ∀ᶠ r : Leg in atTop.comap Leg.toReal, ((1 : Leg) : ℝ) ≤ r ∧
    ∀ δ, ∀ᶠ ζ : ℕ in atTop, Y.ex ⟨v * ofInt δ * upper (ζ : Adele), r, 1, 0⟩ ≤ ε := by
  filter_upwards [Y.far v (half_pos e), tendsto_comap.eventually_ge_atTop ((1 : Leg) : ℝ)] with r far o
  refine ⟨o, fun δ => ?_⟩
  obtain ⟨T, far⟩ := eventually_atTop.1 far
  obtain ⟨ζ, l, n⟩ : ∃ ζ ≥ T, -(δ 1 0 * ζ) + δ 0 0 ≠ 0 := by
    by_contra! z
    have a := z T le_rfl; have b := z (T + 1) (by simp); have := δ.det_eq; have := δ.det_ne_zero
    push_cast at b; grind
  filter_upwards [Y.eventually_ex_le (v * ofInt δ) (γ := δ⁻¹ * .upper ζ) (by simpa) o (half_pos e)] with z k
  have := far ζ l 1
  simp only [map_mul, map_inv, mul_assoc, mul_inv_cancel_left, mul_one, ofInt_upper, map_natCast] at this k ⊢; linarith

theorem exists_far (B₀ v) (o : (1 : ℝ) ≤ r) (k : 0 < h) (e : 0 < ε) : ∀ᶠ p : RayPrime in cofinite, p.Principal → ∃ (B : G) (s : Leg), level B = level B₀ ∧ ((1 : Leg) : ℝ) ≤ s ∧
    Congruent W (power W p h) (h + h + h) ⟨B₀, r, 1, 0⟩ ⟨B, s, 1, 0⟩ ∧ Y.ex ⟨B, s, 1, 0⟩ ≤ ε ∧ Y.ex ⟨v * B, s, 1, 0⟩ ≤ ε := by
  have t : Tendsto (fun p : RayPrime => p.leg ^ 6 * r) cofinite (atTop.comap Leg.toReal) := tendsto_comap_iff.2 <|
    (((tendsto_pow_atTop (n := 6) (by simp)).comp tendsto_prime).atTop_mul_const r.pos).congr fun p => by
      simp only [Function.comp, Leg.coe_mul, Leg.coe_pow, p.coe_leg]
  filter_upwards [eventually_shape (O := {A | move (A * B₀⁻¹) < min h 1}) (isOpen_Iio.preimage (continuous_move.comp (continuous_mul_const B₀⁻¹))) ⟨B₀, by simpa⟩,
    t.eventually (eventually_lines Y 1 e), t.eventually (eventually_lines Y v e)] with p m ⟨one, a⟩ ⟨_, b⟩ z
  obtain ⟨γ, j, _, m⟩ := m z
  replace m := lt_min_iff.1 (show _ < min h 1 from m)
  have c := (Near.of_move (P := ⟨B₀, r, 1, 0⟩) _).mono m.1.le
  rw [Problem.translate_mk, inv_mul_cancel_right] at c
  replace c := ((Congruent.near c).trans (Lines.exact_stretch W k _ p 6 j o).congruent).of_le (power_mono (le_mul_of_one_le_right k.le o))
  generalize p.leg ^ 6 * r = s at *
  obtain ⟨x, a, b⟩ := ((tendsto_id.const_mul_atTop' (mul_pos (pow_pos p.2.pos (1 + (⌊(s : ℝ) / (1 : Leg)⌋₊ !).factorization p)) natLevel_pos)).eventually
    ((a (γ * .slide j)).and (b (γ * .slide j)))).exists
  rw [one_mul] at a; rw [mul_assoc] at b
  refine ⟨_, s, ?_, one, (c.congr .refl (.lower one j)).trans ?_, a, b⟩
  · rw [map_mul, level_upper (by simp), ← mul_inv_eq_one]; simpa using level_eq_one m.2
  have this (z : ℕ) (d : p.1 ^ (1 + (⌊(s : ℝ) / (1 : Leg)⌋₊ !).factorization p) ∣ z) := (Exact.rational (W := W) (B := ofInt (γ * .slide j)) (γ := 1) (γ' := .upper z) {p} 1 one k.le (by
    simpa [-Leg.coe_one] using Ideal.mem_of_dvd _ (Nat.cast_pow (α := FldInt) .. ▸ Nat.cast_dvd_cast d) (Ideal.pow_mem_pow (p.absNorm_ideal ▸ p.asIdeal.absNorm_mem) _))).congruent
  simpa [map_ofNat] using this _ ((dvd_mul_right _ natLevel).mul_right x)

end RankTwoForms.Planes.States

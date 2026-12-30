import Gln.GaussianModel.RankTwo.Points.RandomPoints.Laws
import Gln.GaussianModel.RankTwo.Points.Line.MemberDirections
import Gln.GaussianModel.RankTwo.Planes.FarLineRegularity
import Gln.GaussianModel.RankTwo.Points.RandomPoints.SmallNumbers.Main

noncomputable section
namespace RankTwoForms.Points
open GaussianFoundations Maass Lattices Planes Filter Topology MeasureTheory Real Line
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {r : Leg}

theorem limitEx_le_basis (Y : Rules W) (o : ((1 : Leg) : ℝ) ≤ r) (B γ) : limitEx Y ⟨B, r, 1, 0⟩ ≤ Y.ex ⟨B * ofInt γ, r, 1, 0⟩ := by
  have k {γ : IntMat} (n : γ 1 1 ≠ 0) : limitEx Y ⟨B, r, 1, 0⟩ ≤ Y.ex ⟨B * ofInt γ, r, 1, 0⟩ :=
    (limitEx_le Y ⟨B, r, 1, intEmb (γ 0 1) / intEmb (γ 1 1)⟩).trans (Y.ex_eq (.rational o n)).ge
  rcases ne_or_eq (γ 1 1) 0 with n | e; exact k n
  refine (limitEx_le ..).trans' (ge_of_tendsto (tendsto_limitEx Y _ 0 o) ((eventually_ne_atTop 0).mono fun ζ n => ?_))
  refine (k (γ := γ * .upper ζ) (by have := γ.det_eq; have := γ.det_ne_zero; simp [Matrix.mul_apply, e, n]; grind)).trans_eq ?_
  simpa [mul_assoc] using Y.ex_eq (.upper_nat (B := B * ofInt γ) (α := 0) o ζ)

theorem continuous_limitEx (Y : Rules W) (r) : Continuous fun B => limitEx Y ⟨B, r, 1, 0⟩ := by
  have k (B g : G) : limitEx Y ⟨B, r, 1, 0⟩ ≤ limitEx Y ⟨g, r, 1, 0⟩ + Y.C * move (g * B⁻¹) := le_ciInf_add fun z => (limitEx_le Y ⟨B, r, 1, z⟩).trans <|
    sub_le_iff_le_add'.1 (by simpa only [Problem.translate_mk, inv_mul_cancel_right] using le_of_abs_le (Y.ex_near (.of_move (P := ⟨B, r, 1, z⟩) (g * B⁻¹))))
  exact continuous_iff_continuousAt.2 fun B => tendsto_of_tendsto_of_tendsto_of_le_of_le (Continuous.tendsto' (continuous_const.sub (by fun_prop)) _ _ (by simp))
    (Continuous.tendsto' (by fun_prop) _ _ (by simp)) (fun g => sub_le_iff_le_add.2 (k B g)) fun g => k g B

variable [Sheaves L] [Places L]

open Classical in
variable (W) in
include W in
theorem frequently_mass_dyadicLaw : ∃ c > 0, ∃ᶠ P in atTop, c⁻¹ < dyadicLaw P fun p => if p.Principal then 1 else 0 := by
  obtain ⟨_, c, big⟩ := exists_le_principal W
  obtain ⟨c, -, pos, lt⟩ := ENNReal.lt_iff_exists_real_btwn.1 c
  have := classDeg_pos; have := ENNReal.ofReal_pos.1 pos
  have e : IsError fun p (_ : L.Place) => if p.Principal then 1 else 0 := ⟨fun _ _ => by positivity, ⟨1, fun _ => by dsimp only; split <;> simp⟩, fun _ => measurable_const⟩
  refine ⟨12 * classDeg / c, by positivity, fun h => ?_⟩
  obtain ⟨t, big, k⟩ := (big.and (e.integral_le (W := W) (f := fun _ p _ => if p.Principal then 1 else 0) (c := (12 * classDeg / c)⁻¹)
    (h.mono fun P h => by simpa only [dyadicMean_eq, integral_const, probReal_univ, one_smul, not_lt] using h))).exists
  exact (lt.trans big).not_ge ((primeLaw_lt_le (fun _ => e.nonneg _ ‹PrimePlace L›.2) (e.integrable _) one_half_pos (k.trans_eq (by field_simp; norm_num))).trans'
    (measure_mono fun x (m : x.1.Principal) => by norm_num [m]))

variable (Y : Coordinate W)

theorem integral_limitEx_le : ∃ C > 0, ∀ N > (0 : ℕ), ∀ r : Leg, (N : ℝ) ^ ((datum.d + 3) * 2) ≤ r → ∫ Λ, limitEx Y.toRules ⟨basis Λ, r, 1, 0⟩ ≤ C / N := by
  obtain ⟨C, c, h⟩ := dyadic_localEx (nonempty_smallNumbers W).some (scattered Y)
  have pos := Y.C_pos
  obtain ⟨K, _, often⟩ := frequently_mass_dyadicLaw W
  refine ⟨K * (C + 12 * Y.C), by positivity, fun N n r l => ?_⟩
  have o : (1 : ℝ) ≤ r := (one_le_pow₀ (mod_cast n)).trans l
  have o' := one_pos.trans_le o
  have θ : (0 : ℝ) < 2 / N * r := by positivity
  specialize h (.ofLegs 1 r) N (2 / N * r) n <| by
    have : log 2 + log r ≤ 2 * √r := by linarith [log_le_sub_one_of_pos two_pos, log_le_sub_one_of_pos (sqrt_pos.2 o'), log_sqrt o'.le]
    suffices N ^ (datum.d + 2) * (log 2 + log r) ≤ 2 / N * r by simpa [Member.skew, abs_of_nonneg (log_nonneg o), -log_exp]
    grw [this]; field_simp; grw [mul_right_comm, ← pow_succ, le_sqrt_of_sq_le ((pow_mul ..).ge.trans l), mul_self_sqrt o'.le]
  let φ (Λ) := limitEx Y.toRules ⟨basis Λ, r, 1, 0⟩ / Y.C
  have m : Measurable φ := ((continuous_limitEx _ r).measurable.comp measurable_basis).div_const _
  have b Λ : |φ Λ| ≤ 1 := (abs_of_nonneg (div_nonneg (limitEx_nonneg ..) pos.le)).trans_le (div_le_one_of_le₀ ((limitEx_le ..).trans (Y.ex_le _)) pos.le)
  obtain ⟨P, mass, h, near⟩ := (often.and_eventually (h.and (eventually_dyadic (randomBasis_cross.near 1 one_pos (1 / N) (by positivity))))).exists
  classical
  have := dyadicLaw_le_add (P := P) (f := fun p => (if p.Principal then 1 else 0) * ∫ Λ, limitEx Y.toRules ⟨basis Λ, r, 1, 0⟩) (c := 3 * Y.C / N)
    (g := fun p => lineLaw p fun B => localEx Y.toRules p (2 / N * r) ((Member.ofLegs 1 r).problem ⟨B, p.leg, 1, 0⟩)) (by positivity) fun p mem => by
      split_ifs with main; swap
      · rw [zero_mul]; exact add_nonneg (Weight.nonneg _ fun _ => localEx_nonneg _) (by positivity)
      have near := le_of_abs_le <| near p mem (fun B => φ (B * dil p.leg : G)) ⟨by fun_prop, fun _ => b _, fun B γ k => congrArg φ <| by
        simpa [hop_eq_dilation_of_class_eq_zero main.cls_eq] using (mul_dil_eq_iff p B γ 1).2 (QuotientGroup.eq.2 (by simpa using k))⟩
      have cross : (crossLaw p fun B => φ (B * dil p.leg : G)) = ∫ Λ, φ Λ := by
        simp only [crossLaw, Weight.map_apply, ← hop_eq_dilation_of_class_eq_zero main.cls_eq, mk_crossBasis]
        simpa using Weight.ofMeasure_apply (Bdd.integrable ⟨1, b⟩ m.aestronglyMeasurable)
      have := (lineLaw p).mono (f := fun B => Y.C * φ (B * dil p.leg : G))
        (g := fun B => localEx Y.toRules p (2 / N * r) ((Member.ofLegs 1 r).problem ⟨B, p.leg, 1, 0⟩) + Y.C * (2 / N)) (fun B => by
          have con := Congruent.second W (B * dil (p.leg / r)) p (s := p.leg) (w := r) (h := 2 / N) (by positivity) (p.leg / r).cls
          rw [Problem.ofPoint_mul_dil, show Problem.ofPoint _ p.leg (p.leg * r) (p.leg / r).cls = ⟨B * dil p.leg, p.leg * 1, p.leg * r, 0⟩ by
            simpa [show p.leg.cls = 0 from main.cls_eq] using Problem.ofPoint_mul_dil' (B := B) (s := p.leg) (w := r) (a := 1) (b := p.leg)] at con
          grw [mul_div_cancel₀ _ pos.ne', limitEx_le_basis _ (Leg.coe_one.trans_le o) _ (coord (B * dil p.leg) * .fricke), map_mul, ← mul_assoc, basis_mul_coord, ofInt_fricke,
            Y.ex_eq .mirror, ← Y.ex_scale _ _ _ p.leg, ex_le_localEx (p := p) (θ := 2 / N * r), localEx_le_add _ θ con]
          simp [Member.problem]) (.mul (.const _) ⟨1, fun _ => b _⟩)
      rw [cross, integral_div, sub_le_iff_le_add, div_le_iff₀' pos] at near
      simp only [Weight.map_add, Weight.const_mul, Weight.const, Weight.IsMean.mass_eq] at this
      linear_combination near + this
  have _ : 0 ≤ ∫ Λ, limitEx Y.toRules ⟨basis Λ, r, 1, 0⟩ := integral_nonneg fun _ => limitEx_nonneg ..
  grw [h, Weight.mul_const, ← mass.le] at this
  linear_combination (norm := (field_simp; ring_nf; rfl)) K * this

theorem limitEx_rate : ∃ C, ∃ c > (0 : ℝ), ∀ r : Leg, (1 : ℝ) ≤ r → ∫ Λ, limitEx Y.toRules ⟨basis Λ, r, 1, 0⟩ ≤ C * (r : ℝ) ^ (-c) := by
  obtain ⟨C, c, h⟩ := integral_limitEx_le Y
  refine ⟨2 * C, ((datum.d + 3) * 2 : ℕ)⁻¹, by positivity, fun r o => ?_⟩
  have o' := zero_le_one.trans o
  have one := one_le_rpow o (z := (((datum.d + 3) * 2 : ℕ) : ℝ)⁻¹) (by positivity)
  grw [h _ (Nat.floor_pos.2 one) r (by grw [Nat.floor_le (by positivity), rpow_inv_natCast_pow o' (by simp)]), ← Nat.div_two_lt_floor one, rpow_neg o']
  apply le_of_eq; field_simp

alias limitEx_rate_leg := limitEx_rate

end RankTwoForms.Points

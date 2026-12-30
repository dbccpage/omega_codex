import Gln.GaussianModel.RankTwo.Leaf.Columns.Laplacian

namespace RankTwoForms.Leaf.Column
open Lattices Filter Topology MeasureTheory Finset Congruence Rows

variable {p : RayPrime} {ε : ℝ}

theorem eventually_dil (r : Leg) (e : 0 < ε) : ∀ᶠ R in atTop, ∀ (φ : Lattices.Lat → ℝ) C, Measurable φ → (∀ Λ, |φ Λ| ≤ C) →
    |∫ g, φ (g * hop r : G) ∂marked R - ∫ Λ, φ Λ| ≤ ε * C := by
  obtain ⟨A, -, κ, k, h⟩ := random_sheet r.cls
  filter_upwards [((tendsto_rpow_atTop k).const_div_atTop (A * (Ideal.absNorm (1 : Ideal FldInt) * Real.exp ‖r‖))).eventually_le_const e, eventually_ge_atTop 1] with R l o φ C m b
  obtain rfl | z := ((abs_nonneg _).trans (b (1 : G))).eq_or_lt
  · simp [fun Λ => abs_nonpos_iff.1 (b Λ)]
  have := (((h 1 one_ne_zero 0 R o 1 le_rfl (by simp; linarith) r).mono l).of_le (Γm_le 1)).near (m.div_const C) fun Λ => by
    rw [abs_div, abs_of_pos z, div_le_one z]; exact b Λ
  rwa [integral_map (by fun_prop) (Measurable.aestronglyMeasurable (by fun_prop)), integral_div, integral_div, ← sub_div, abs_div, abs_of_pos z,
    div_le_iff₀ z] at this

theorem eventually_mixed (e : 0 < ε) : ∀ᶠ p : RayPrime in cofinite, ∀ (𝒰 : Ultrafilter ℝ) (φ : Lattices.Lat → ℝ), (𝒰 : Filter ℝ) ≤ atTop → Measurable φ →
    (∀ Λ, |φ Λ| ≤ 1) → (mean 𝒰 fun g => |avg (p ^ 2) (fun g => φ (neighbour p g)) g - ∫ Λ, φ Λ|) ≤ ε := by
  have d : 0 < ε / 6 := by positivity
  filter_upwards [eventually_hecke d, RayPrime.tendsto_val.eventually (tendsto_inv_atTop_nhds_zero_nat.eventually_le_const d)] with p h i 𝒰 φ u m b
  have n := p.2.pos
  have e (g : G) : ∑ b ∈ range (p.1 ^ 2), φ (g * slide (b * p.inv ^ 2) * hop p.leg : G) = p * ∑ b ∈ range p, φ (g * slide (b * p.inv ^ 2) * hop p.leg : G) := by
    obtain ⟨a, e⟩ := p.mul_inv_int.2 (p.natCast_mem.2 dvd_rfl)
    have (k b : ℕ) : ((g * slide ((b + p.1 * k : ℕ) * p.inv ^ 2) * hop p.leg : G) : Lattices.Lat) = (g * slide (b * p.inv ^ 2) * hop p.leg : G) := by
      convert mk_slide_heckeMatrix_pow p (g * slide (b * p.inv ^ 2)) (k * a) 1 using 3 <;> simp only [pow_one]
      rw [mul_assoc, ← slide_add]; congr 2; simp [e]; ring
    simp only [sq p.1, sum_range, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, finProdFinEquiv_apply_val, this]; simp
  have t := (((Tame.neighbour p m ⟨1, b⟩).avg (p ^ 2)).sub (.const (∫ Λ, φ Λ))).abs
  refine le_of_tendsto (tendsto_mean u _ t.1 t.2) (u ?_)
  filter_upwards [eventually_dil (p.leg ^ 2) d] with R l
  refine ((((Small.const R (η := (1 + 1) * (ε / 6)) (by positivity)).add (h R _ (by fun_prop) l φ 1 m b)).mono (by linarith)).of_le (by simp)
    (fun g => (abs_sub_le ..).trans (add_le_add ?_ le_rfl)) t.1).le
  rw [show _ - _ = (hecke p φ (g * hop (p.leg ^ 2) : G) / (p + 1) - φ (g * hop (p.leg ^ 3) : G)) * (p : ℝ)⁻¹ by
    simp only [neighbour, hecke_lower_pow p φ g 1, avg, Spin.pow_card, Spin.pow_step, e, pow_one]; push_cast; field_simp; ring]
  grw [abs_mul, abs_sub, abs_hecke_le b, b, abs_inv, Nat.abs_cast, i]

end RankTwoForms.Leaf.Column

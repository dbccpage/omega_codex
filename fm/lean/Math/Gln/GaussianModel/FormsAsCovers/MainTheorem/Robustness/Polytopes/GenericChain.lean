import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Polytopes.ThetaPolytopes
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.ThetaDivisibility

namespace FormsAsCovers.Summit.Robustness.Polytopes
open Grand Grand.𝔸 FormsAsCovers.Blur.Hodge FormsAsCovers.Blur.Equation Filter Topology MeasureTheory
open FormsAsCovers.Blur.True (thetas special special_le absDet_special)
open scoped Pointwise

variable {n : ℕ} [HasField n] {c : Chain n} {φ ψ : Test (Fin n) ℝ} {g : GL (Fin n) 𝔸}

theorem G_sub (h : IsGeneric c) (a : φ ∈ thetas n) (b : ψ ∈ thetas n) : c.G φ - c.G ψ = divisor c φ - divisor c ψ := by simp [h.G_eq, a.2, b.2]

theorem smul_mem_thetas (e : absDet g = 1) (m : φ ∈ thetas n) : g • φ ∈ thetas n := ⟨m.1.act _, by simpa using m.2.1, by rw [Test.integral_act, e, one_smul, m.2.2]⟩

variable (n) in
theorem eventually_bell_le : ∀ᶠ g : GL (Fin n) 𝔸 in 𝓝 1, absDet g = 1 → ∀ c : Chain n, IsProper c → divisor c (g • bell n) ≤ 2 * gaussianMass (whole c) (2 ^ 1) := by
  have dual : Continuous (dualGL (ι := Fin n)) := Units.continuous_iff.2 ⟨Units.continuous_coe_inv.matrix_transpose, Units.continuous_val.matrix_transpose⟩
  filter_upwards [eventually_act_le, (dual.tendsto' 1 1 (by simp)).eventually eventually_act_le] with g u v e c h
  replace u := u _ h.integrates_whole h.rational_whole 1 one_pos
  replace v := v _ h.integrates_whole h.rational_whole 1 one_pos
  rw [widen_one, mul_one] at u v
  refine le_trans ?_ ((add_le_add u v).trans (two_mul _).ge)
  rw [divisor, h.integral_whole, Test.mirror_act, mirror_bell, e, one_smul]
  exact add_le_add (le_add_of_nonneg_right (integral_nonneg (isTheta_bell.act _).nonneg))
    (integral_mono_measure mirror_le_whole (ae_of_all _ (isTheta_bell.act _).nonneg) (h.integrates_whole _))

namespace Thetas
variable (Θ : Thetas n)

theorem mem (i) : Θ.γ i ∈ thetas n := let ⟨_, m, e⟩ := Θ.mixed; e i ▸ mixed_mem one_ne_zero m

theorem term_le (h : IsProper c) {i j} (l : j ≤ i) : divisor c (term n 1 j) ≤ 2 * divisor c (Θ.γ i) := by
  obtain ⟨φ₀, m, e⟩ := Θ.mixed
  let D : Test (Fin n) ℝ →ₗ[ℝ] ℝ := ⟨⟨divisor c, h.divisor_add⟩, h.divisor_smul⟩
  have pos (j) : 0 ≤ D (term n 1 j) := (isTheta_term ..).divisor_nonneg c
  have w : 1 ≤ (weight n 1 i)⁻¹ := (one_le_inv₀ (weight_pos one_ne_zero)).2 (sum_le_hasSum _ (fun _ _ => (isTheta_term ..).nonneg _) (hasSum_term_zero one_ne_zero))
  have s := (Finset.single_le_sum (fun j _ => pos j) (Finset.mem_range_succ_iff.2 l)).trans (le_mul_of_one_le_left (Finset.sum_nonneg fun j _ => pos j) w)
  rw [e]
  change D _ ≤ 2 * D (((2⁻¹ : ℚ) : ℝ) • φ₀ + ((2⁻¹ : ℚ) : ℝ) • gamma n 1 i)
  simp only [gamma, map_add, map_smul, map_sum, smul_eq_mul]; push_cast
  linarith [show 0 ≤ D φ₀ from m.1.divisor_nonneg c]

theorem exists_le_mul_divisor (j : ℕ) : ∃ C > 0, ∀ c : Chain n, IsProper c → ∀ i ≥ j, gaussianMass (whole c) (2 ^ j) ≤ C * divisor c (Θ.γ i) := by
  have := factor_pos (n := n) one_ne_zero
  refine ⟨2 / (factor n 1 * ((2 ^ j : ℝ) ^ 1)⁻¹ * ((2 ^ j : ℝ) ^ n)⁻¹), by positivity, fun c h i l => ?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀' (by positivity), mul_assoc]
  refine le_trans ?_ (Θ.term_le h l)
  rw [h.divisor_term, integral_term h.integrates_whole]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (gaussianMass_nonneg _ (by positivity))) (by positivity)

variable [NeZero n]

theorem exists_small : ∃ S ∈ 𝓝 1, ∀ w > 0, ∀ᶠ j in atTop, ∀ g ∈ S, g ∈ special n → ∀ i, g = 1 ∨ 1 ≤ i → ∀ c : Chain n, IsGeneric c →
    ∃ φ ∈ Θ.Φ j, divisor c (g • φ) ≤ w * divisor c (Θ.γ i) := by
  obtain ⟨⟨A, a, x⟩, B, b, y⟩ := And.intro (Θ.exists_le_mul_divisor 0) (Θ.exists_le_mul_divisor 1)
  refine ⟨_, eventually_bell_le n, fun w z => ?_⟩
  obtain ⟨j, small⟩ := Θ.divisor_small (w / (A + 2 * B)) (by positivity)
  refine (eventually_ge_atTop j).mono fun k l g near m i o c h => ?_
  obtain ⟨φ, mem, le⟩ := small _ (h.smul (inv_mem (special_le m)))
  rw [← divisor_act _ g, ← divisor_act _ g (bell n), smul_inv_smul] at le
  have pos := (Θ.mem i).1.divisor_nonneg c
  have : divisor c (g • bell n) ≤ (A + 2 * B) * divisor c (Θ.γ i) := by
    obtain rfl | o := o
    · have := x c h.proper i i.zero_le
      rw [pow_zero, gaussianMass, widen_one, h.proper.integral_whole] at this
      rw [one_smul, divisor, mirror_bell]; nlinarith
    · nlinarith [near (absDet_special g m) c h.proper, y c h.proper i o]
  exact ⟨φ, Θ.mono l mem, by grw [le, this]; exact le_of_eq (by field_simp)⟩

variable {P : Type} (c : P → Chain n)

theorem div_le {p} (h : IsGeneric (c p)) (j i) : Θ.div c j i p ≤ divisor (c p) (Θ.γ i) := by
  obtain ⟨φ, m, e⟩ := exists_vertex (c := c) (Θ.finite j) (Θ.nonempty j) (Θ.γ i) p
  linarith [G_sub h (Θ.mem i) (Θ.subset j m), (Θ.subset j m).1.divisor_nonneg (c p)]

theorem le_div : ∀ᶠ j in atTop, ∀ i p, IsGeneric (c p) → divisor (c p) (Θ.γ i) ≤ 2 * Θ.div c j i p := by
  obtain ⟨S, near, small⟩ := Θ.exists_small
  refine (small _ one_half_pos).mono fun j k i p h => ?_
  obtain ⟨φ, m, l⟩ := k 1 (mem_of_mem_nhds near) (one_mem _) i (.inl rfl) _ h
  rw [one_smul] at l
  linarith [G_sub h (Θ.mem i) (Θ.subset j m), le_hull (c := c) (Θ.finite j) m (Θ.γ i) p]

theorem exists_le_translate : ∃ S ∈ 𝓝 1, ∀ a > 0, ∀ᶠ j in atTop, ∀ g ∈ S, g ∈ special n → ∀ i, g = 1 ∨ 1 ≤ i → ∀ m p, IsGeneric (c p) →
    Θ.Q c m p ≤ hull c (Θ.γ 0) (g • Θ.Φ j) p + a * Θ.div c j i p := by
  refine Θ.exists_small.imp fun S => .imp_right fun small a z => ?_
  filter_upwards [small _ (half_pos z), Θ.le_div c] with j k half g near s i o m p h
  obtain ⟨φ, mem, l⟩ := k g near s i o _ h
  linarith [G_sub h (Θ.mem 0) (smul_mem_thetas (absDet_special g s) (Θ.subset j mem)), Θ.div_le c h m 0, mul_le_mul_of_nonneg_left (half i p h) z.le,
    le_hull (c := c) (Θ.finite j).smul_set (Set.smul_mem_smul_set (a := g) mem) (Θ.γ 0) p]

end Thetas
end FormsAsCovers.Summit.Robustness.Polytopes

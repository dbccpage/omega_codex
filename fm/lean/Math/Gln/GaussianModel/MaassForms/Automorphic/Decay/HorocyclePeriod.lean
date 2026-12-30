import Gln.GaussianModel.MaassForms.Automorphic.Decay.Growth

noncomputable section
namespace Maass.Automorphic.Decay
open Adelic Filter Topology Set Function
open scoped MatrixGroups Pointwise
attribute [-simp] Padic.eq_padicNorm
variable {ℓ : ℕ} [Fact ℓ.Prime] {K : Set (G ℓ)} {φ : G ℓ → ℝ} {v : H ℓ} {g : G ℓ} {γ δ : RationalGLUnitDet ℓ}

def horo (φ : G ℓ → ℝ) (v : H ℓ) (g : G ℓ) (γ : RationalGLUnitDet ℓ) (x : ℝ) : ℝ := value φ v (g * real (upper x) * rat γ : G ℓ)

theorem continuous_horo (h : Smooth φ) : Continuous (horo φ v g γ) := by
  obtain ⟨k, c, e⟩ := exists_kernel h.continuous h.compact
  unfold horo; simp only [e]
  exact (c.comp (QuotientGroup.continuous_mk.comp (by fun_prop))).inner continuous_const

theorem horo_mul (m : rat δ ∈ Γe ℓ) : horo φ v g (γ * δ) = horo φ v g γ := by
  ext x; simp only [horo, map_mul, ← mul_assoc, QuotientGroup.mk_mul_of_mem _ m]

theorem rat_mem_edge (a : ∀ i j, ‖(γ.1 i j : ℚ_[ℓ])‖ ≤ 1) (b : ‖(γ.1 1 0 : ℚ_[ℓ])‖ < 1) : rat γ ∈ Γe ℓ := by
  refine ⟨γ, ⟨⟨a _ _, by simpa using a 0 1, by simpa using a 1 0, a _ _⟩, a _ _, ?_, ?_, a _ _⟩, rfl⟩
  · rw [zpow_one, norm_mul]; exact mul_le_one₀ Padic.norm_p_lt_one.le (norm_nonneg _) (a _ _)
  · rw [norm_div, Padic.norm_p_zpow]
    exact div_le_one_of_le₀ ((Padic.norm_le_pow_iff_norm_lt_pow_add_one _ _).2 (by simpa using b)) (by positivity)

theorem horo_small (γ : RationalGLUnitDet ℓ) :
    ∀ᶠ z : ℚ_[ℓ] in 𝓝 0, ∀ q : ℚ, q = z → ∀ φ v g, horo φ v g (slToRationalGL (upper q) * γ) = horo φ v g γ := by
  have k i j : ∀ᶠ z : ℚ_[ℓ] in 𝓝 0, ‖z * (γ⁻¹.1 i 0 * γ.1 1 j : ℚ)‖ < 1 :=
    ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simp)
  filter_upwards [eventually_all.2 fun i => eventually_all.2 (k i)]
  rintro _ k q rfl φ v g
  have e i j : (γ⁻¹ * slToRationalGL (upper q) * γ).1 i j = (γ⁻¹ * γ).1 i j + q * (γ⁻¹.1 i 0 * γ.1 1 j) := by
    generalize γ⁻¹ = δ; simp [Matrix.mul_apply]; ring
  simp only [inv_mul_cancel] at e
  convert horo_mul (γ := γ) (rat_mem_edge (γ := γ⁻¹ * slToRationalGL (upper q) * γ) (fun i j => ?_) ?_) using 2
  · group
  · rw [e, Rat.cast_add, Rat.cast_mul]
    exact (Padic.nonarchimedean _ _).trans (max_le (by by_cases i = j <;> simp [*]) (k i j).le)
  · rw [e]; simpa using k 1 0

theorem uniform_level (h : Smooth φ) (k : IsCompact K) : ∀ᶠ u in 𝓝 1, ∀ a ∈ K, ∀ g, φ (a * fin u * g) = φ (a * g) := by
  refine k.induction_on (by simp) (fun s t l e => e.mono fun u e a m => e a (l m))
    (fun s t d e => (d.and e).mono fun u e a m => m.elim (e.1 a) (e.2 a)) fun a _ => ?_
  obtain ⟨M, d, e⟩ := (h.translate a 1).exists_level
  have z : M ≠ 0 := by rintro rfl; simp at d
  refine ⟨_, nhdsWithin_le_nhds (smul_mem_nhds_self.2 ((isOpen_real_mul_V z isOpen_univ).mem_nhds
    ⟨_, mem_image_of_mem _ (mem_univ 1), 1, one_mem _, by simp⟩)), ?_⟩
  filter_upwards [hasBasis_principal.mem_of_mem d]
  rintro u m _ ⟨_, ⟨_, ⟨r, -, rfl⟩, _, ⟨w, n, rfl⟩, rfl⟩, rfl⟩ g
  have q {u} (m : u ∈ principal ℓ M) g : φ (a * (fin u * g)) = φ (a * g) := by simpa using (e _ ⟨u, m, rfl⟩ g).2
  simp only [smul_eq_mul, mul_assoc, (commute_real_fin _ _).left_comm, q m, q n]

theorem horo_shift (h : Smooth φ) (k : IsCompact K) : ∀ᶠ z : Af ℓ in 𝓝 0, ∀ q : ℚ, algebraMap ℚ _ q = z → ∀ a ∈ K, ∀ r v γ x,
    horo φ v (a * real r) (slToRationalGL (upper q) * γ) x = horo φ v (a * real r) γ (x + q) := by
  filter_upwards [(continuous_upper.tendsto' _ _ upper_zero).eventually (uniform_level h k)] with z k q e a m r v γ x
  have l (g : G ℓ) : value φ v (a * fin (upper z) * g : G ℓ) = value φ v (a * g : G ℓ) := by
    rw [value_mul, value_mul]; simp only [k a m]
  simp only [mul_assoc] at l
  simp only [horo, map_mul, rat_slToRationalGL, map_upper, e, upper_add, mul_assoc, (commute_real_fin _ _).left_comm, l, eq_ratCast]

theorem horo_periodic (h : Smooth φ) (k : IsCompact K) (γ) : ∃ T : ℕ, 0 < T ∧ ∀ a ∈ K, ∀ r v, Periodic (horo φ v (a * real r) γ) T := by
  obtain ⟨M, d, s⟩ := exists_box_subset (horo_shift h k)
  have z : M ≠ 0 := by rintro rfl; simp at d
  have t := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Padic.norm_p_lt_one (p := ℓ))).const_mul (M : ℚ_[ℓ])
  rw [mul_zero] at t
  obtain ⟨n, e⟩ := (t.eventually (horo_small γ)).exists
  refine ⟨M * ℓ ^ n, by have := NeZero.pos ℓ; positivity, fun a m r v x => ?_⟩
  rw [← Rat.cast_natCast, ← s (box_anti (dvd_mul_right M (ℓ ^ n)) self_mem_box) _ rfl a m, e _ (by simp)]

theorem horo_triangular (h : δ.1 1 0 = 0) : ∃ a ≠ 0, ∀ x, horo φ v g (δ * γ) x = horo φ v (g * rat δ) γ (a * x) := by
  have z : δ.1 0 0 ≠ 0 ∧ δ.1 1 1 ≠ 0 := by simpa [Matrix.det_fin_two, h] using δ.1.det_ne_zero
  refine ⟨δ.1 1 1 / δ.1 0 0, by simp [z], fun x => ?_⟩
  have e : real (upper x) * rat δ = rat δ * real (upper (δ.1 1 1 / δ.1 0 0 * x)) := by
    simp only [real, rat, ofSL, MonoidHom.comp_apply, ← map_mul]
    refine congrArg _ (Subtype.ext (Units.ext ?_))
    ext i j : 1
    have : (δ.1 0 0 : ℝ) ≠ 0 := mod_cast z.1
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, h]
    field_simp; ring
  simp only [horo, map_mul, ← mul_assoc]; rw [mul_assoc g, e, ← mul_assoc]

end Maass.Automorphic.Decay

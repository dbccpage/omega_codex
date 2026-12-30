import Gln.GaussianModel.MaassForms.Adelic.Arithmetic

noncomputable section
namespace Maass.Adelic
open Filter Topology Set
open scoped MatrixGroups UpperHalfPlane Pointwise
variable {ℓ : ℕ} [Fact ℓ.Prime]

def dilation (Y : ℝ) : SL(2, ℝ) := ⟨!![Real.exp (-(Real.log Y / 2)), 0; 0, Real.exp (Real.log Y / 2)], by simp [← Real.exp_add]⟩

def alt (g : G ℓ) : ℝ := sSup {Y | ∃ u ∈ U ℓ 1, ∃ r, ∃ γ ∈ Γv ℓ 0, g = u * real r * γ ∧ Y = max (r⁻¹ • UpperHalfPlane.I).im 1}

namespace AdelicHaarMeasure

theorem exists_dilation {Y : ℝ} (h : 0 < Y) : ∃ t : ℝ, t ≠ 0 ∧ Y = t ^ 2 ∧ (dilation Y).1 = !![t⁻¹, 0; 0, t] :=
  ⟨Real.exp (Real.log Y / 2), by simp, by rw [sq, ← Real.exp_add, add_halves, Real.exp_log h], by simp [dilation, Real.exp_neg]⟩

theorem dilation_smul {Y : ℝ} (h : 0 < Y) (z : ℍ) : (↑(dilation Y • z) : ℂ) = z / Y := by
  obtain ⟨t, n, rfl, e⟩ := exists_dilation h
  simp [UpperHalfPlane.coe_specialLinearGroup_apply, e]; ring

theorem dilation_mul {X Y : ℝ} (a : X ≠ 0) (b : Y ≠ 0) : dilation (X * Y) = dilation X * dilation Y := Subtype.ext <| by
  rw [Matrix.SpecialLinearGroup.coe_mul]; simp [dilation, Real.log_mul a b, add_div, Real.exp_add, mul_comm]

theorem continuousOn_dilation : ContinuousOn dilation {0}ᶜ :=
  IsInducing.subtypeVal.continuousOn_iff.2 <|
    Continuous.comp_continuousOn (g := fun t => !![Real.exp (-(t / 2)), 0; 0, Real.exp (t / 2)]) (by fun_prop) Real.continuousOn_log

theorem map_smul_eq (γ : SL(2, ℤ)) (z : ℍ) : γ.map (Int.castRingHom ℝ) • z = γ • z := rfl

def peak (z : ℍ) : ℝ := ((ModularGroup.exists_max_im z).choose • z).im

theorem le_peak (γ : SL(2, ℤ)) (z : ℍ) : (γ • z).im ≤ peak z := (ModularGroup.exists_max_im z).choose_spec γ
theorem peak_smul (γ : SL(2, ℤ)) (z : ℍ) : peak (γ • z) = peak z := by
  have (γ : SL(2, ℤ)) (z : ℍ) : peak (γ • z) ≤ peak z := by rw [peak, ← mul_smul]; apply le_peak
  exact (this γ z).antisymm (by simpa only [inv_smul_smul] using this γ⁻¹ (γ • z))

theorem continuous_peak : Continuous peak := by
  have : LipschitzWith 1 fun z => Real.log (peak z) := .of_le_add fun z w => by
    obtain ⟨γ, e⟩ : ∃ γ : SL(2, ℤ), peak z = (γ • z).im := ⟨_, rfl⟩
    have a := (le_abs_self _).trans (UpperHalfPlane.dist_log_im_le (γ • z) (γ • w))
    have b : dist (γ • z) (γ • w) = dist z w := dist_smul (γ.map (Int.castRingHom ℝ)) z w
    rw [e]; linarith [Real.log_le_log (γ • w).im_pos (le_peak γ w)]
  exact this.continuous.rexp.congr fun z => Real.exp_log (UpperHalfPlane.im_pos _)

theorem peak_eq {z : ℍ} (h : 1 ≤ z.im) : peak z = z.im := by
  refine le_antisymm ?_ (by simpa only [one_smul] using le_peak 1 z)
  obtain ⟨γ, e⟩ : ∃ γ : SL(2, ℤ), peak z = (γ • z).im := ⟨_, rfl⟩
  obtain c | c := eq_or_ne (γ 1 0) 0
  · obtain ⟨n, k⟩ := ModularGroup.exists_eq_T_zpow_of_c_eq_zero c
    rw [e, k, ModularGroup.im_T_zpow_smul]
  · have : (1 : ℝ) ≤ (γ 1 0 : ℝ) ^ 2 := mod_cast (one_le_sq_iff_one_le_abs _).2 (Int.one_le_abs c)
    rw [e, ModularGroup.im_smul_eq_div_normSq]
    refine div_le_self z.im_pos.le (le_trans ?_ (UpperHalfPlane.c_mul_im_sq_le_normSq_denom _ z))
    rw [mul_pow]; exact one_le_mul_of_one_le_of_one_le this (one_le_pow₀ h)

theorem int_mem_Γv (γ : SL(2, ℤ)) : rat (intSLToRationalGL γ) ∈ Γv ℓ 0 :=
  ⟨_, by change _ ∧ _; simp [-Padic.eq_padicNorm, Padic.norm_int_le_one], rfl⟩
theorem int_mem_U (γ : SL(2, ℤ)) : fin (γ.map (Int.castRingHom _)) ∈ U ℓ 1 :=
  have := (Fact.out : ℓ.Prime).not_dvd_one
  (fin_int_mem_level this this).2 (by simp)

theorem exists_eq (g : G ℓ) : ∃ u ∈ U ℓ 1, ∃ r, ∃ γ ∈ Γv ℓ 0, g = u * real r * γ :=
  let ⟨u, a, r, γ, b, e⟩ := exists_level_real one_ne_zero g; ⟨u, V_le_U a, r, γ, Γe_le false b, e⟩

theorem alt_eq {u γ} (a : u ∈ U ℓ 1) (r) (b : γ ∈ Γv ℓ 0) : alt (u * real r * γ) = max (peak (r⁻¹ • .I)) 1 := by
  refine IsGreatest.csSup_eq ⟨?_, ?_⟩
  · obtain ⟨δ, e⟩ : ∃ δ : SL(2, ℤ), peak (r⁻¹ • .I) = (δ • r⁻¹ • UpperHalfPlane.I).im := ⟨_, rfl⟩
    refine ⟨_, mul_mem a (inv_mem (int_mem_U δ)), r * (δ.map (Int.castRingHom ℝ))⁻¹, _, mul_mem (int_mem_Γv δ) b, ?_, ?_⟩
    · rw [mul_assoc u _⁻¹, ← (commute_real_fin _ _).inv_right.eq, rat_int, (commute_real_fin _ _).eq, map_mul, map_inv]; group
    · rw [e, mul_inv_rev, inv_inv, mul_smul, map_smul_eq]
  · rintro _ ⟨u', a', r', γ', b', e, rfl⟩
    obtain ⟨v, m, k⟩ := mem_level.1 (mul_mem (inv_mem a') a)
    have : real (r'⁻¹ * r) * fin v = γ' * γ⁻¹ := by
      rw [map_mul, mul_assoc, (commute_real_fin _ _).eq, k, eq_inv_mul_of_mul_eq e.symm, map_inv]; group
    obtain ⟨δ, d, -⟩ := (real_mul_fin_mem_Γv m).1 (this ▸ mul_mem b' (inv_mem b))
    rw [eq_mul_inv_of_mul_eq d, mul_smul]
    exact max_le_max_right 1 (le_peak δ _)

theorem alt_shift {u v γ} (c : v ∈ U ℓ 1) (a : u ∈ U ℓ 1) (k r) (b : γ ∈ Γv ℓ 0) :
    alt (real k * v * (u * real r * γ)) = max (peak ((k * r)⁻¹ • .I)) 1 := by
  rw [← alt_eq (mul_mem c a) _ b, map_mul, ← mul_assoc (v * u), ← (commute_real_level (mul_mem c a) k).eq]; simp only [mul_assoc]

end AdelicHaarMeasure
open AdelicHaarMeasure

theorem one_le_alt (g : G ℓ) : 1 ≤ alt g := by
  obtain ⟨u, a, r, γ, b, rfl⟩ := AdelicHaarMeasure.exists_eq g
  rw [alt_eq a r b]; apply le_max_right

theorem AdelicHaarMeasure.alt_gt (g : G ℓ) : 0 < alt g := one_pos.trans_le (one_le_alt g)

theorem continuous_alt : Continuous (alt (ℓ := ℓ)) := by
  refine continuous_def.2 fun s o => isOpen_iff_forall_mem_open.2 fun g m => ?_
  obtain ⟨u, a, r, γ, b, e⟩ := AdelicHaarMeasure.exists_eq g
  have c : Continuous fun k : SL(2, ℝ) => max (peak ((k * r)⁻¹ • .I)) 1 := (continuous_peak.comp (by fun_prop)).max continuous_const
  refine ⟨_, ?_, isOpenMap_mul_right g _ (isOpen_real_mul_U one_ne_zero (o.preimage c)), 1, ⟨1, ⟨1, ?_, map_one _⟩, 1, one_mem _, mul_one _⟩, one_mul _⟩
  · rintro _ ⟨_, ⟨_, ⟨k, h, rfl⟩, v, c, rfl⟩, rfl⟩
    simpa only [mem_preimage, e, alt_shift c a k r b] using h
  · simpa only [mem_preimage, e, alt_eq a r b, one_mul] using m

theorem alt_mul (g) {γ} (h : γ ∈ Γv ℓ 0) : alt (g * γ) = alt g := by
  obtain ⟨u, a, r, δ, b, rfl⟩ := AdelicHaarMeasure.exists_eq g
  rw [mul_assoc, alt_eq a r b, alt_eq a r (mul_mem b h)]

theorem alt_out (g : G ℓ) : alt (g : G ℓ ⧸ Γe ℓ).out = alt g := by
  obtain ⟨γ, e⟩ := QuotientGroup.mk_out_eq_mul (Γe ℓ) g
  rw [e, alt_mul g (Γe_le false γ.2)]

theorem alt_real {u} (h : u ∈ U ℓ 1) {r : SL(2, ℝ)} (l : 1 ≤ (r⁻¹ • UpperHalfPlane.I).im) : alt (u * real r) = (r⁻¹ • UpperHalfPlane.I).im := by
  rw [← mul_one (u * _), alt_eq h r (one_mem _), peak_eq l, max_eq_left l]

theorem exists_siegel : ∃ K : Set SL(2, ℝ), IsCompact K ∧ ∀ g, ∃ u ∈ U ℓ 1, ∃ k ∈ K, ∃ γ ∈ Γv ℓ 0, g = u * real (k * dilation (alt g)) * γ := by
  have c : IsCompact (((↑) : ℍ → ℂ) ⁻¹' (Icc 0 1 ×ℂ Icc (1 / 2) 1)) := UpperHalfPlane.isEmbedding_coe.isInducing.isCompact_preimage'
    (isCompact_Icc.reProdIm isCompact_Icc) fun z h => ⟨⟨z, one_half_pos.trans_le h.2.1⟩, rfl⟩
  refine ⟨_, (UpperHalfPlane.isProperMap_smul_I.isCompact_preimage c).inv, fun g => ?_⟩
  obtain ⟨u, a, r, γ, b, e⟩ := AdelicHaarMeasure.exists_eq g
  have y := e ▸ alt_eq a r b
  set z : ℍ := r⁻¹ • .I
  obtain ⟨δ, i, x⟩ : ∃ δ : SL(2, ℤ), (δ • z).im = peak z ∧ (δ • z).re ∈ Icc 0 1 := by
    obtain ⟨δ, e⟩ : ∃ δ : SL(2, ℤ), peak z = (δ • z).im := ⟨_, rfl⟩
    use ModularGroup.T ^ (-⌊(δ • z).re⌋) * δ
    rw [mul_smul, ModularGroup.im_T_zpow_smul, ModularGroup.re_T_zpow_smul, Int.cast_neg]
    exact ⟨e.symm, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  refine ⟨_, mul_mem a (inv_mem (int_mem_U δ)), r * (δ.map (Int.castRingHom ℝ))⁻¹ * (dilation (alt g))⁻¹, ?_, _, mul_mem (int_mem_Γv δ) b, ?_⟩
  · obtain ⟨ε, l⟩ := ModularGroup.exists_one_half_le_im_smul z
    have l := l.trans (le_peak ε z)
    have p := alt_gt g
    rw [Set.mem_inv, mem_preimage, mem_preimage, mul_inv_rev, mul_inv_rev, inv_inv, inv_inv, mul_smul, mul_smul, dilation_smul p]
    change (↑(δ • z) / (alt g : ℂ)) ∈ _
    simp only [Complex.mem_reProdIm, Complex.div_ofReal_re, Complex.div_ofReal_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, i, mem_Icc, le_div_iff₀ p, div_le_iff₀ p]
    grind
  · rw [inv_mul_cancel_right, e, mul_assoc u _⁻¹, ← (commute_real_fin _ _).inv_right.eq, rat_int, (commute_real_fin _ _).eq, map_mul, map_inv]; group

theorem AdelicHaarMeasure.exists_reduced : ∃ K : Set (G ℓ), IsCompact K ∧ ∀ g, ∃ k ∈ K, ∃ γ ∈ Γv ℓ 0, g = k * real (dilation (alt g)) * γ := by
  obtain ⟨K, c, h⟩ := exists_siegel (ℓ := ℓ)
  refine ⟨(U ℓ 1 : Set (G ℓ)) * real '' K, isCompact_level.mul (c.image continuous_real), fun g => ?_⟩
  obtain ⟨u, a, k, m, γ, b, e⟩ := h g
  exact ⟨_, mul_mem_mul a (mem_image_of_mem _ m), γ, b, by simpa only [map_mul, mul_assoc] using e⟩

theorem AdelicHaarMeasure.exists_layer (c : ℝ) : ∃ K : Set (G ℓ), IsCompact K ∧ ∀ Y > 0, ∀ g, Y ≤ alt g → alt g ≤ c * Y →
    ∃ γ ∈ Γv ℓ 0, g * γ * (real (dilation Y))⁻¹ ∈ K := by
  obtain ⟨K, k, h⟩ := exists_reduced (ℓ := ℓ)
  refine ⟨K * real '' (dilation '' Icc 1 c), k.mul ((isCompact_Icc.image_of_continuousOn (continuousOn_dilation.mono (by simp))).image continuous_real),
    fun Y p g a b => ?_⟩
  obtain ⟨k, m, γ, n, e⟩ := h g
  refine ⟨_, inv_mem n, k, m, _, ⟨_, ⟨alt g / Y, ⟨(one_le_div p).2 a, (div_le_iff₀ p).2 b⟩, rfl⟩, rfl⟩, ?_⟩
  dsimp only
  rw [eq_mul_inv_iff_mul_eq, mul_assoc, ← map_mul, ← dilation_mul (div_pos (alt_gt g) p).ne' p.ne', div_mul_cancel₀ _ p.ne', eq_mul_inv_iff_mul_eq, ← e]

theorem exists_compact_alt (t : ℝ) : ∃ K, IsCompact K ∧ ∀ g, alt g ≤ t → ∃ γ ∈ Γe ℓ, g * γ ∈ K := by
  obtain ⟨K, k, h⟩ := exists_layer (ℓ := ℓ) t
  refine ⟨K * range fun i => real (dilation 1) * rat (slToRationalGL (adjacentEdgeMatrix ℓ false i)), k.mul (finite_range _).isCompact, fun g l => ?_⟩
  obtain ⟨γ, a, b⟩ := h 1 one_pos g (one_le_alt g) (by simpa)
  obtain ⟨i, c, -⟩ := existsUnique_adjacentEdgeMatrix (odd := false) (inv_mem a)
  exact ⟨_, inv_mem c, _, b, _, ⟨i, rfl⟩, by simp [mul_assoc]⟩

end Maass.Adelic

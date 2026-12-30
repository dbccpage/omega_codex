import Gln.GaussianModel.RankTwo.Automorphic.LevelOneMaassForms.PlaneLattices.SelbergOperators

noncomputable section
namespace Automorphic.Plain.Eigen
open UpperHalfPlane MeasureTheory Maass.Automorphic.Lift Finset
open scoped MatrixGroups
variable {f : ℍ → ℝ} {k : ℝ → ℝ} {p : ℕ} {R : ℝ}

theorem card_conj (p : 0 ≤ R) : ∃ C ≥ 0, ∀ g, ‖mark g‖ ≤ 8 / size g → ∀ t : Finset Γ, (∀ γ ∈ t, size (g * γ * g⁻¹) ≤ R) → t.card ≤ C * size g ^ 2 := by
  refine ⟨(16 * R + 1) * (128 * R + 1) * ((2 * R + 1) * (16 * R + 1)), by positivity, fun g r t h => ?_⟩
  have s := size_pos g
  let u := ![8 / size g, size g]
  let w := ![size g, 8 / size g]
  have m (i) : |g i 1| ≤ 8 / size g := (norm_le_pi_norm (mark g) i).trans r
  have a : ∀ i k, |g⁻¹ i k| ≤ u i := by simp [Fin.forall_fin_two, Matrix.adjugate_fin_two, u, m, abs_le_size]
  have b : ∀ j l, |g l j| ≤ w j := by simp [Fin.forall_fin_two, w, m, abs_le_size]
  have u0 (i) := (abs_nonneg _).trans (a i 0)
  have w0 (i) := (abs_nonneg _).trans (b i 0)
  have e (x : G) (i j) : |(g⁻¹ * x * g) i j| ≤ u i * size x * w j := by
    simp only [mul_entry]
    grw [abs_add_le, abs_mul, abs_mul, abs_add_le, abs_add_le]
    simp only [abs_mul]
    grw [a i 0, a i 1, b j 0, b j 1, size_eq]
    apply le_of_eq; ring
    all_goals have := u0 i; positivity
  have c := card_le_card_of_injOn (s := t) (t := Fintype.piFinset fun i => Fintype.piFinset fun j => Icc (-⌊u i * R * w j⌋₊ : ℤ) ⌊u i * R * w j⌋₊)
    (fun γ i j => ⌊γ.1 i j⌋) (by
      rintro ⟨_, γ, rfl⟩ m
      simp only [mem_coe, Fintype.mem_piFinset, mem_Icc, ← abs_le, ofInt_apply, Int.floor_intCast]
      intro i j
      have := u0 i; have := w0 j
      rw [Int.natCast_floor_eq_floor (by positivity), Int.le_floor]
      grw [← h _ m, ← e]; simp only [mul_assoc, inv_mul_cancel, inv_mul_cancel_left]; simp) (by
      rintro ⟨_, γ, rfl⟩ - ⟨_, δ, rfl⟩ - e
      ext i j; simpa using congr($e i j))
  have n (n : ℕ) : (Icc (-n : ℤ) n).card = 2 * n + 1 := by simp; omega
  simp only [Fintype.card_piFinset, n] at c
  calc (t.card : ℝ) ≤ ∏ i, ∏ j, (2 * ⌊u i * R * w j⌋₊ + 1 : ℝ) := mod_cast c
    _ ≤ ∏ i, ∏ j, (2 * (u i * R * w j) + 1) := by gcongr with i _ j; exact Nat.floor_le (mul_nonneg (mul_nonneg (u0 i) p) (w0 j))
    _ = (16 * R + 1) * (128 * R / size g ^ 2 + 1) * ((2 * R + 1 / size g ^ 2) * (16 * R + 1)) * size g ^ 2 := by simp [u, w]; field_simp; ring
    _ ≤ _ := by gcongr <;> exact div_le_self (by positivity) (by nlinarith [two_le_size g])

theorem local_mean (R) : ∃ C ≥ 0, ∀ {f}, Modular f → ∀ g, ‖mark g‖ ≤ 8 / size g →
    ∫ b in {b | size b ≤ R}, ‖lift f (b • (g : Lat))‖ ≤ C * size g ^ 2 * ∫ Λ, ‖lift f Λ‖ := by
  obtain ⟨C, p, c⟩ := card_conj (mul_self_nonneg R)
  refine ⟨(covol Γ).toReal * C, by positivity, fun {f} m g r => ?_⟩
  have k := isCompact_size_le R
  have i : IntegrableOn (fun b : G => ‖lift f (b • (g : Lat))‖) _ := ContinuousOn.integrableOn_compact k (by have := m.lifted; fun_prop)
  obtain ⟨i, e⟩ := integral_fold Γ ((i.integrable_indicator k.measurableSet).comp_mul_right g⁻¹)
  rw [← integral_indicator k.measurableSet, ← integral_mul_right_eq_self _ g⁻¹, ← e, smul_eq_mul, mul_assoc _ C, mul_assoc, ← integral_const_mul (C * _)]
  refine mul_le_mul_of_nonneg_left (integral_mono i ((memLp_one_iff_integrable.1 (m.memLp 1)).norm.const_mul _) fun Λ => ?_) (by positivity)
  obtain ⟨h, rfl, l⟩ | n := em (∃ h : G, h = Λ ∧ size (h * g⁻¹) ≤ R)
  · rw [fold_mk]
    refine tsum_le_of_sum_le' (by positivity) fun t => ?_
    dsimp only
    grw [← c g r {γ ∈ t | size (h * γ * g⁻¹) ≤ R} fun γ a => ?_]
    · simp [Set.indicator_apply, ← sum_filter]
    · rw [show g * γ * g⁻¹ = (h * g⁻¹)⁻¹ * (h * γ * g⁻¹) by group]
      exact (size_mul_le ..).trans (mul_le_mul (by rwa [size_inv]) (mem_filter.1 a).2 (size_pos _).le ((size_pos _).le.trans l))
  · exact le_trans (b := 0) (tsum_nonpos fun γ => (Set.indicator_of_notMem (s := {b | size b ≤ R}) (fun l => n ⟨Λ.out * γ.1, by simp, l⟩) _).le) (by positivity)

structure IsOdd (f : ℍ → ℝ) : Prop extends Modular f where
  odd (z) : f (J • z) = -f z

theorem odd_smear (h : IsOdd f) (t : Test k) : IsOdd (smear k f) := ⟨h.smear t, fun z => by rw [smear_smul]; simp [h.odd, smear, integral_neg]⟩

open Maass.Automorphic.Series in
theorem odd_hecke (h : IsOdd f) (P : p.Prime) : IsOdd (heckeSum p f) := ⟨h.hecke P, fun z => by
  have e (x) {y} (p : 0 < y) : f (pt x y) = -f (pt (-x) y) := by rw [← h.odd]; congr 1; ext; simp [coe_J_smul, coe_pt p, add_comm]
  have := P.pos
  rw [heckeSum, ← sum_neg h.invariant P, e _ (by positivity), funext fun b : ℕ => e (((J • z).re - b) / p) (y := (J • z).im / p) (by positivity),
    ← coe_re, ← coe_im, coe_J_smul]
  simp [heckeSum, ← neg_div, add_comm]⟩

theorem IsOdd.integral (h : IsOdd f) (z) : ∫ x in (0 : ℝ)..1, f (x +ᵥ z) = 0 := by
  have e (x : ℝ) : f ((-2 * z.re - x) +ᵥ z) = -f (x +ᵥ z) := by rw [← h.odd]; congr 1; ext; apply Complex.ext <;> simp [coe_J_smul]; ring
  have p : Function.Periodic (fun x : ℝ => f (x +ᵥ z)) 1 := fun x => by simp only [add_comm x, add_vadd, h.invariant.shift]
  have := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1) (fun x => f (x +ᵥ z)) (-2 * z.re)
  have q := p.intervalIntegral_add_eq (-2 * z.re - 1) 0
  simp only [e, intervalIntegral.integral_neg, sub_zero, sub_add_cancel, zero_add] at this q
  linarith

theorem smear_le (t : Test k) : ∃ C ≥ 0, ∀ {f}, IsOdd f → ∀ z, ‖smear k f z‖ ≤ C * ∫ Λ, ‖lift f Λ‖ := by
  obtain ⟨R, C, p, l⟩ := smear_sub_le t
  obtain ⟨D, q, m⟩ := local_mean R
  refine ⟨128 * C * D, by positivity, fun {f} h z => ?_⟩
  have o := odd_smear h t
  obtain ⟨b, rfl⟩ := exists_point z
  obtain ⟨g, e, a, r⟩ := exists_reduced b
  rw [← lift_mk o.invariant, ← e]
  have s := size_pos g
  have y (i) : |g i 1| ≤ 8 / size g := (norm_le_pi_norm (mark g) i).trans r
  have c (θ : ℝ) : (g * lower θ * g⁻¹).1 - 1 = !![θ * g 0 1 * g 1 1, -θ * g 0 1 * g 0 1; θ * g 1 1 * g 1 1, -θ * g 0 1 * g 1 1] := by
    have := det_eq g
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.adjugate_fin_two] <;> linarith
  have v : move (g * lower (-2 * angle g) * g⁻¹) ≤ 256 / size g ^ 2 := by
    rw [move, c]; simp [nrm]
    grw [a, y 0, y 1, y 0, y 1]; apply le_of_eq; ring
  have j : (g * lower (-2 * angle g))⁻¹ • I = J • g⁻¹ • I := by
    have : angle g * (g 0 1 ^ 2 + g 1 1 ^ 2) = _ := div_mul_cancel₀ _ (sq_pos_of_ne (mark_ne_zero g)).ne'
    ext
    rw [coe_J_smul, coe_point, coe_point, show (g * lower (-2 * angle g)) 0 0 ^ 2 + (g * lower (-2 * angle g)) 1 0 ^ 2 = g 0 0 ^ 2 + g 1 0 ^ 2 by
      simp [Matrix.mul_apply]; linear_combination 4 * angle g * this]
    apply Complex.ext <;> simp [Matrix.mul_apply]
    linear_combination 2 * this / (g 0 0 ^ 2 + g 1 0 ^ 2)
  have := l h.1 _ g (v.trans (by grw [← two_le_size g]; norm_num))
  grw [m h.1 g r, v, MulAction.Quotient.smul_mk, smul_eq_mul, inv_mul_cancel_right, lift_mk o.invariant, j, o.odd, ← lift_mk o.invariant,
    ← neg_add', abs_neg, ← two_mul, abs_mul, abs_two] at this
  · field_simp at this; rw [Real.norm_eq_abs]; linarith
  · exact mul_nonneg p (move_nonneg _)

theorem exists_odd : ∃ f, IsOdd f ∧ f ≠ 0 := by
  let U := ModularGroup.fdo ∩ {z | 0 < z.re}
  let S : Set ℍ := ⋂ γ : SL(2, ℤ), (ofInt γ • ·) ⁻¹' Uᶜ
  have c : IsClosed S := isClosed_iInter fun _ => (ModularGroup.isOpen_fdo.inter (isOpen_lt continuous_const continuous_re)).isClosed_compl.preimage (continuous_const_smul _)
  have i (γ : SL(2, ℤ)) (z) : Metric.infDist (γ • z) S = Metric.infDist z S := by
    have m (γ) {z} (h : z ∈ S) : ofInt γ • z ∈ S := Set.mem_iInter.2 fun δ => by simpa only [Set.mem_preimage, map_mul, mul_smul] using Set.mem_iInter.1 h (δ * γ)
    rw [← Metric.infDist_image (isometry_smul ℍ (ofInt γ)) (x := z)]
    exact congrArg _ (subset_antisymm (fun z h => ⟨_, m γ⁻¹ h, by simp⟩) (Set.image_subset_iff.2 fun _ => m γ))
  have j (γ : SL(2, ℤ)) (z : ℍ) : ∃ δ : SL(2, ℤ), J • γ • z = δ • J • z := by
    obtain ⟨δ, e⟩ : ∃ δ : SL(2, ℤ), δ.1 = !![γ 0 0, -γ 0 1; -γ 1 0, γ 1 1] := ⟨⟨_, by simpa using det_eq γ⟩, rfl⟩
    use δ; ext
    rw [coe_J_smul, coe_specialLinearGroup_apply, coe_specialLinearGroup_apply, coe_J_smul]
    simp [e]; ring
  let z : ℍ := ⟨⟨1 / 4, 2⟩, two_pos⟩
  have a : J • z ∈ S := Set.mem_iInter.2 fun γ ⟨a, (b : 0 < (γ • J • z).re)⟩ => by
    rw [← ModularGroup.eq_smul_self_of_mem_fdo_mem_fdo (g := γ) ⟨?_, ?_⟩ a] at b <;> norm_num [← coe_re, coe_J_smul, z, abs_lt] at *
  have b := (c.notMem_iff_infDist_pos (x := z) ⟨_, a⟩).1 fun h => Set.mem_iInter.1 h 1 (by norm_num [U, ModularGroup.fdo, z, abs_lt])
  refine ⟨fun z => (Metric.infDist z S - Metric.infDist (J • z) S).arctan, ⟨⟨fun γ _ z => (j γ z).elim fun _ e => by simp only [e, i], by fun_prop, _,
    fun _ => (abs_lt.2 (Real.arctan_mem_Ioo _)).le⟩, fun z => by rw [J_J, ← Real.arctan_neg, neg_sub]⟩, Function.ne_iff.2 ⟨z, ?_⟩⟩
  simpa [Metric.infDist_zero_of_mem a] using b.ne'

end Automorphic.Plain.Eigen

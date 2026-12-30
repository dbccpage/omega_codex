import Gln.Reciprocity.FontaineMazur.Heights.ProfileHeights

open Finset Filter Topology NumberField Discrete CatZeroCone EuclideanCone ModP FiltrationCone
open scoped NNReal RealInnerProductSpace Matrix
noncomputable section
namespace FontaineMazurTheory.Heights

variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F} {ι κ Γ Δ : Type} [Fintype ι]
  [Fintype κ] [Finite Γ] [Nonempty Γ] [Finite Δ] [Nonempty Δ]

theorem price_exists_coefficients_le_log {L : ℝ} (hL : 2 ≤ L) : ∃ α β, IsFibreHeightConstantsPrice α β ∧ α ≤ Real.log 2 + 1 / L ^ 3 ∧ α + β ≤ 13 * Real.log L := by
  have L3 : 1 ≤ L ^ 3 := one_le_pow₀ (by linarith)
  have eq : 1 - 2 * Real.exp (-(Real.log 2 + Real.log (1 + 1 / L ^ 3))) = 1 / (L ^ 3 + 1) := by
    rw [Real.exp_neg, Real.exp_add, Real.exp_log two_pos, Real.exp_log (by positivity)]
    field_simp
    ring
  refine ⟨Real.log 2 + Real.log (1 + 1 / L ^ 3), Real.log (8 * (L ^ 3 + 1) ^ 2),
    ⟨add_nonneg (by positivity) (Real.log_nonneg (le_add_of_nonneg_right (by positivity))),
      Real.log_nonneg (by nlinarith), sub_pos.1 (by rw [eq]; positivity), ?_⟩, ?_, ?_⟩
  · rw [eq, Real.exp_log (by positivity)]
    field_simp
  · linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / L ^ 3 by positivity)]
  calc _ ≤ Real.log L + Real.log L + Real.log (L ^ 3 * (L * L ^ 3) ^ 2) := by
        gcongr
        · linarith [div_le_one_of_le₀ L3 (by positivity)]
        · exact le_trans (by norm_num) (pow_le_pow_left₀ zero_le_two hL 3)
        · nlinarith
    _ = _ := by rw [show L ^ 3 * (L * L ^ 3) ^ 2 = L ^ 11 by ring, Real.log_pow]; ring

theorem eventually_stepError_le {c c₁ c₂ C r k b L E lo : ℝ} (_ : 0 ≤ c₁) (_ : 0 < r) (_ : 0 ≤ k) (_ : 0 ≤ b) (hL : 0 < L)
    (_ : 0 < E) (_ : 0 ≤ lo) : ∀ᶠ N : ℝ in atTop, ∀ K m : ℝ, 1 ≤ K → K ≤ k * N → 0 ≤ m → m ≤ L ^ 2 * N →
    stepError c r K m (1 / L ^ 3) b (E * N) lo (C * N * C) (c₁ * K * (L * √N)) ((c₂ * (L * √N)) ^ 2 * K) ≤
      K * N ^ 2 * (r * k / 3 / L + 44 * r * b * k ^ 2 + (3 * r * k * b * c₂ * L) ^ 2 / E + 4 * k * r⁻¹ * (E * lo) + 1 / L) := by
  have lim := ((tendsto_id (α := ℝ) (x := atTop)).const_div_atTop (r * b * L ^ 2 + 12 * c * E)).add
    (Real.tendsto_sqrt_atTop.const_div_atTop (c₁ * L * (38 * r * b * k + 26 * E + C * C)))
  filter_upwards [lim.eventually_le_const (show (0 + 0 : ℝ) < 1 / L by simpa using hL), eventually_gt_atTop 0]
    with N small pos K m K1 hK m0 hm
  obtain ⟨ν, hν, rfl⟩ : ∃ ν > 0, ν ^ 2 = N := ⟨_, Real.sqrt_pos.2 pos, Real.sq_sqrt pos.le⟩
  rw [Real.sqrt_sq hν.le] at small ⊢
  let g (K K' m : ℝ) := r * K' * m / (6 * L ^ 3) + r * b * (m + 22 * K * K' + 38 * c₁ * K * L * ν) +
    (3 * r * b * c₂ * L) ^ 2 * K ^ 2 / E + E * ν ^ 2 * (2 * K' * lo / r + 26 * c₁ * L * ν) +
    c₁ * L * ν ^ 3 * C * C + 12 * c * E * ν ^ 2
  have hK' : K + 1 ≤ 2 * (k * ν ^ 2) := by linarith
  grw [← small]
  calc _ = K * g K (K + 1) m := by simp only [g, stepError]; field_simp
    _ ≤ K * g (k * ν ^ 2) (2 * (k * ν ^ 2)) (L ^ 2 * ν ^ 2) := by simp only [g]; gcongr
    _ = _ := by simp only [g, id]; field_simp; ring

variable (X) in
theorem cost_penalisedHeight_step_manyDigits {I : 𝓞 F} (sq : (I : F) ^ 2 = -1) {C : ℝ} (hC : 1 ≤ C) : ∃ c : ℝ, ∀ᶠ L : ℕ in atTop,
    ∀ r ∈ Set.Icc C⁻¹ (C / 2), ∀ k ∈ Set.Ioc 0 C, ∀ᶠ N : ℕ in atTop, ∀ K, K = ⌊k * N⌋₊ →
    ∀ (ι : Type) [Fintype ι] (a : ι → ℝ → ℕ) (q : ℝ), (∀ i, IsCount (C * N) (Real.exp (-L)) C (a i)) →
    (∀ m, L ^ 2 * N ≤ 4 * m → m ≤ L ^ 2 * N → excess X (Real.exp (L / 3) * N) a (fun _ => m) ≤ q) →
    let n (l : Fin (K + 1)) : ℕ := L ^ 2 * N / 2 + side K l
    let z := (∑ l, (n l : ℝ)) * Real.log 2 / (K + 1)
    let d := K * Real.log 2 / 12
    let error := c * N ^ 2 * (k ^ 2 * Real.log L + 1 / L)
    cost (Real.exp (L / 4) * N)
        (boxPoint X (fun p : ι × Fin (K + 1) => forward r K (Real.exp (-L)) (a p.1) p.2) (n ·.2)) ≤
      (K + 1) * (q + ∑ i, ((z - deg (a i ·) - d) * wt (a i ·) + r * d * (z - deg (a i ·)) + error)) ∧
    cost (Real.exp (L / 4) * N)
        (boxPoint X (fun p : ι × Fin (K + 1) => backward r K (a p.1) p.2) (n ·.2)) ≤
      (K + 1) * (q + ∑ i, ((z - deg (a i ·) + d) * wt (a i ·) + r * d * deg (a i ·) + error)) := by
  obtain ⟨c, step⟩ := cost_penalisedHeight_step_le_explicit X sq
  refine ⟨600 * C ^ 2, ?_⟩
  have large (A : ℝ) (n : ℕ) : ∀ᶠ L : ℕ in atTop, A * L ^ n ≤ Real.exp (L / 4) :=
    tendsto_natCast_atTop_atTop.eventually <|
      ((isLittleO_pow_exp_pos_mul_atTop n (b := 4⁻¹) (by norm_num)).const_mul_left A).eventuallyLE.mono fun L h =>
        show A * L ^ n ≤ Real.exp (L / 4) from (Real.le_norm_self _).trans (h.trans (by simp [inv_mul_eq_div]))
  filter_upwards [large (39 * C ^ 2) 1, large ((39 * C ^ 2 * (8 * c + 60)) ^ 2) 5,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (300 * C + 4 * (c * C))] with L E1 E5 hL r ⟨r1, r2⟩ k ⟨k0, kC⟩
  have r0 : 0 < r := r1.trans_lt' (by positivity)
  have rC : r ≤ C := by linarith
  have cC : 0 ≤ c * C := by positivity
  have L2 : (2 : ℝ) ≤ L := by linarith
  obtain ⟨α, β, h, hα, hb⟩ := price_exists_coefficients_le_log L2
  have b0 := add_nonneg h.left h.right
  have bL : α + β ≤ 13 * L := hb.trans (by grw [Real.log_le_self L.cast_nonneg])
  have constant : r * k / 3 / L + 44 * r * (α + β) * k ^ 2 + (3 * r * k * (α + β) * (8 * c + 60) * L) ^ 2 / Real.exp (L / 4) +
      4 * k * r⁻¹ * (Real.exp (L / 4) * Real.exp (-L)) + 1 / L ≤ 600 * C ^ 2 * (k ^ 2 * Real.log L + 1 / L) := by
    have C2 : 1 ≤ C ^ 2 := one_le_pow₀ hC
    have tail : Real.exp (L / 4) * Real.exp (-L) ≤ 1 / L := calc
      _ ≤ 1 / Real.exp (L / 4) := by rw [one_div, ← Real.exp_neg, ← Real.exp_add]; gcongr 1; linarith
      _ ≤ _ := by gcongr; nlinarith
    calc _ ≤ C * C / 3 / L + 44 * C ^ 2 * (13 * Real.log L) * k ^ 2 +
          (3 * C * C * (13 * L) * (8 * c + 60) * L) ^ 2 / ((39 * C ^ 2 * (8 * c + 60)) ^ 2 * L ^ 5) +
          4 * C * C * (1 / L) + 1 / L := by
          gcongr
          exacts [by nlinarith, inv_le_of_inv_le₀ (by positivity) r1]
      _ = 572 * C ^ 2 * (k ^ 2 * Real.log L) + (13 / 3 * C ^ 2 + 2) * (1 / L) := by field_simp; ring
      _ ≤ _ := by rw [mul_add]; gcongr ?_ * _ + ?_ * _ <;> linarith
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_stepError_le (c := c) (C := C) (L := L)
    (c₁ := (8 * c + 48) * (8 * c + 60)) (c₂ := 8 * c + 60) (by positivity) r0 k0.le b0 (by linarith)
    (Real.exp_pos (L / 4)) (Real.exp_pos (-L)).le),
    (tendsto_natCast_atTop_atTop.const_mul_atTop k0).eventually_ge_atTop 1, eventually_gt_atTop 0]
    with N err kN N0 K eq ι _ a q ha hq
  have hK : 0 < K := eq ▸ Nat.floor_pos.2 kN
  have Kk : K ≤ k * N := eq ▸ Nat.floor_le (by positivity)
  have KC : K ≤ C * N := Kk.trans (by gcongr)
  have room : 4 * ((⌊C * N⌋₊ + K) * (3 * L) + c * K + K) ≤ L ^ 2 * N := by
    rify
    grw [Nat.floor_le (by positivity), KC]
    have : 24 * C * L + 4 * (c * C) + 4 * C ≤ L ^ 2 := by nlinarith
    linear_combination (N : ℝ) * this
  have hm : ((L ^ 2 * N / 2 : ℕ) : ℝ) ≤ L ^ 2 * N := mod_cast Nat.div_le_self ..
  lift r to ℝ≥0 using r0.le
  refine step (m := L ^ 2 * N / 2) (s := L * √N) hK (by rw [add_mul]; omega) r0 (Real.exp_pos _) (by linarith) h (by positivity) hα
    (by positivity) ?_ ?_ (fun γ inside => fits_of_isSupportedIn (w := 3 * L) (Real.exp_pos _) inside ?_ (by omega)) ?_ ι a q ha
    fun m h1 h2 => le_trans (sub_le_sub_right (cost_penalisedHeight_mono (by positivity) ?_) _) (hq m (by omega) (by omega))
  · grw [← E1, rC, KC, bL]
    exact le_of_eq (by ring)
  · grw [hm]
    simp
  · calc C ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
      _ ≤ _ := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos two_pos, ← Real.exp_add, Nat.cast_mul, Nat.cast_ofNat]
        gcongr
        nlinarith [Real.log_two_gt_d9]
  · refine (err K _ (Nat.one_le_cast.2 hK) Kk (Nat.cast_nonneg _) hm).trans ?_
    grw [constant, ← show (K : ℝ) ≤ 2 * (K + 1) by linarith [K.cast_nonneg (α := ℝ)]]
    exact le_of_eq (by ring)
  · rw [show (L / 3 : ℝ) = L / 12 + L / 4 by ring, Real.exp_add]
    have : 24 ≤ Real.exp (L / 12) := by linarith [Real.add_one_le_exp (L / 12)]
    linear_combination Real.exp (L / 4) * (N : ℝ) * this

end FontaineMazurTheory.Heights

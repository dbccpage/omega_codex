import Gln.Reciprocity.FontaineMazur.Automorphy.MeanSquare.UnstableLattices
import Gln.Reciprocity.FontaineMazur.Automorphy.MeanSquare.MajorMinorArcs
import Gln.Reciprocity.FontaineMazur.Automorphy.Hecke.EulerFactors
import Gln.Reciprocity.FontaineMazur.Automorphy.ShalikaSeries.Basic
import Gln.Reciprocity.FontaineMazur.Automorphy.ReductionTheory.Counting

noncomputable section

open NumberField Filter Real Matrix
open FontaineMazurTheory.Automorphy.Hecke hiding degree_mul degree_dual degree_one degree_levi
open AutomorphicRepresentationsGL (dK)

namespace FontaineMazurTheory.Automorphy.MeanSquare

variable {K : Type} [Field K] [NumberField K] {n d N N' m : ℕ} {X X' : ℝ} {w W : G K n → ℂ} {e : Place K →₀ ℕ} {g r : G K n}
  {b : Place K → Fin d → ℂ} {v : Place K}

theorem detOrder_mul (v : Place K) (g h : G K n) : detOrder v (g * h) = detOrder v g + detOrder v h := by
  simp only [detOrder_eq, map_mul, order_mul]

theorem detOrder_upper (v : Place K) (x) : detOrder v (upper x : G K n) = 0 := by simp [detOrder]

theorem detOrder_of_mem (h : component v g ∈ RamanujanSelberg.KO v n) : detOrder v g = 0 := (detOrder_eq g).trans (mem_maximalCompact_iff_order_eq_zero.1 h).2

theorem archNorm_of_infinite (h : infinite r = 1) : archNorm r.val ≤ 1 := by
  simpa [displacement_eq_zero.2 h] using archNorm_le_displacement r

theorem exists_dual_mem_ball (h : r ∈ shell n e) : ∃ D : ℕ, D = exp (logNorm e) ∧ dual r ∈ ball K n D := by
  have q0 (v : Place K) : 0 ≤ RamanujanSelberg.q v := Nat.cast_nonneg _
  obtain ⟨D, hD, le⟩ : ∃ D : ℕ, D = exp (logNorm e) ∧ ∀ v, ‖(D : v.adicCompletion K)‖ * RamanujanSelberg.q v ^ e v ≤ 1 := by
    refine ideal_induction e ⟨1, by simp⟩ fun v m e _ _ ⟨D, hD, le⟩ => ⟨Ideal.absNorm v.asIdeal ^ m * D,
      by rw [exp_logNorm_step, ← hD]; push_cast; rfl, fun w => ?_⟩
    have := q0 w
    rw [Nat.cast_mul, norm_mul, Finsupp.add_apply, pow_add, mul_mul_mul_comm]
    refine mul_le_one₀ ?_ (by positivity) (le w)
    rcases eq_or_ne v w with rfl | ne
    · grw [Finsupp.single_eq_same, Nat.cast_pow, norm_pow, Hecke.norm_natCast_le (Ideal.absNorm_mem v.asIdeal), inv_pow, inv_mul_le_one]
    · rw [Finsupp.single_eq_of_ne' ne, pow_zero, mul_one]; exact IsUltrametricDist.norm_natCast_le_one ..
  have one : (1 : ℝ) ≤ D := hD ▸ one_le_exp (logNorm_nonneg e)
  refine ⟨D, hD, ⟨fun v i j => ?_, (archNorm_of_infinite (by simp [h.1])).trans one⟩,
    (integral_of_mem_shell h).transpose.nsmul D, (archNorm_of_infinite (by simp [h.1])).trans one⟩
  rw [Matrix.smul_apply, map_nsmul, nsmul_eq_mul, norm_mul]
  exact (mul_le_mul_of_nonneg_left (norm_inv_le_of_mem_layer (h.2 v).1 j i) (norm_nonneg _)).trans (le v)

def InCell (N : ℕ) (e : Place K →₀ ℕ) (g : G K n) : Prop := ∃ r ∈ shell n e, ∃ x, upper x * (g * dual r) ∈ ball K n N

theorem exists_inCell (seed : IsSeed N m w) (h : act (truncated n b X) w g ≠ 0) :
    ∃ e, logNorm e ≤ X ∧ (∀ v, b v = 0 → e v = 0) ∧ InCell N e g := by
  simp only [truncated, weighted, Pi.one_apply, one_smul, map_sum, LinearMap.sum_apply, Finset.sum_apply] at h
  obtain ⟨e, he, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨M, mass⟩ := exists_hasMass_graded n b e
  obtain ⟨_, ⟨r, hr, rfl⟩, ne⟩ := (mass.push dual fun _ => Set.mem_image_of_mem dual).exists_ne_zero h
  exact ⟨e, mem_below.1 he, fun v hv => by_contra fun k => h (by simp [graded_eq_zero hv k]), r, hr, seed.support _ ne⟩

namespace InCell

variable (h : InCell N e g)
include h

theorem mono (d : N ∣ N') (pos : 0 < N') : InCell N' e g :=
  let ⟨r, hr, x, h⟩ := h
  ⟨r, hr, x, ball_mono d pos h⟩

theorem detOrder_eq (hv : ¬Divides v N) : detOrder v g = e v := by
  obtain ⟨r, hr, x, h⟩ := h
  have := detOrder_of_mem (mem_unitsOff_of_ball h v hv)
  rw [detOrder_mul, detOrder_mul, detOrder_upper, Hecke.detOrder_eq (dual r), component_dual, order_dual, (hr.2 v).1.2] at this
  omega

theorem abs_degree_le (le : ∀ g ∈ ball K n N, |degree g| ≤ X) : |degree g - logNorm e| ≤ X := by
  obtain ⟨r, hr, x, h⟩ := h
  simpa [degree_of_mem_shell hr, sub_eq_add_neg] using le _ h

theorem slopesGE (hN : n ≤ N) : SlopesGE (-(3 * dK K * log N)) g :=
  let ⟨_, hr, _, h⟩ := h
  (slopes_of_upper_mul_mem_ball h hN).2.of_mul_dual_integral (integral_of_mem_shell hr) (displacement_eq_zero.2 hr.1)

theorem row : VectorLE N N (lastRow g) := by
  obtain ⟨r, hr, x, h⟩ := h
  have := h.1.mul (M := 1) (y := ((dual r)⁻¹).val)
    ⟨(integral_of_mem_shell hr).transpose.nsmul 1, mod_cast archNorm_of_infinite (r := (dual r)⁻¹) (by simp [hr.1])⟩
  rw [← Units.val_mul, mul_assoc, mul_inv_cancel_right, mul_one] at this
  rw [← lastRow_unipotent_mul (upper_mem x)]
  exact fun i => ⟨fun v => this.1 v _ i, (le_archNorm ..).trans this.2⟩

theorem mem_ball (pos : 0 < N) : ∃ x, ∃ D > (0 : ℕ), D = exp (log N + logNorm e) ∧ upper x * g ∈ ball K n D := by
  obtain ⟨r, hr, x, h⟩ := h
  obtain ⟨D, hD, mem⟩ := exists_dual_mem_ball hr
  exact ⟨x, N * D, mul_pos pos (Nat.cast_pos.1 (hD ▸ exp_pos _)), by rw [exp_add, exp_log (by positivity), ← hD, Nat.cast_mul],
    by simpa [mul_assoc] using mul_mem_ball h (inv_mem_ball mem)⟩

end InCell

structure IsWide (N m : ℕ) (X : ℝ) (W : G K n → ℂ) : Prop where
  whittaker : IsWhittaker W
  osc : HasOscillation N m (exp X) W
  support : ∀ g, W g ≠ 0 → ∃ e, logNorm e ≤ X ∧ InCell N e g

theorem IsWide.mono (h : IsWide N m X W) (d : N ∣ N') (pos : 0 < N') (le : X ≤ X') : IsWide N' m X' W :=
  ⟨h.1, (h.2.of_dvd d pos).mono (exp_le_exp.2 le), fun g hg => (h.3 g hg).imp fun _ k => ⟨k.1.trans le, k.2.mono d pos⟩⟩

theorem IsWide.row (h : IsWide N m X W) (g) (hg : W g ≠ 0) : VectorLE N N (lastRow g) := (h.3 g hg).choose_spec.2.row

theorem IsWide.compact (h : IsWide N m X W) (hm : 0 < m) (pos : 0 < N) : IsCompactWhittaker W := by
  refine ⟨h.1, .of_continuous (h.2.continuous hm pos), _, isCompact_ball ⌊exp (log N + X)⌋₊.factorial_pos, fun g hg => ?_⟩
  obtain ⟨e, le, cell⟩ := h.3 g hg
  obtain ⟨x, D, D0, hD, mem⟩ := cell.mem_ball pos
  exact ⟨x, ball_mono (Nat.dvd_factorial D0 (Nat.le_floor (by grw [hD, le]))) (Nat.factorial_pos _) mem⟩

variable (K n d)

theorem exists_isWide : ∃ C : ℕ, ∀ N m (w : G K n → ℂ) (b : Place K → Fin d → ℂ), IsSeed N m w → 0 < m → Omits N b →
    (∀ v i, ‖b v i‖ ≤ 1) → ∀ X ≥ 1, IsWide N m (C * X) (act (truncated n b X) w) := by
  obtain ⟨C, C0, mass⟩ := exists_hasMass_truncated K n d
  obtain ⟨C', hC⟩ := exists_nat_ge (C + 1)
  exact ⟨C', fun N m w b seed hm om le X hX => ⟨isWhittaker_act _ seed.1,
    (oscillation_heckeAct (truncated_mem om _) (mass N b om le X hX) (isSpherical_of_oscillation seed.2 hm) seed.2).mono
      (by rw [mul_one]; gcongr; linarith), fun g hg => (exists_inCell seed hg).imp fun e h => ⟨h.1.trans (by nlinarith), h.2.2⟩⟩⟩

theorem exists_hasBoundedTermCount (c : ℕ) : ∃ C : ℕ, ∀ N ≥ 2, ∀ m (W : G K n → ℂ), IsWide N m (c * log N) W → ∀ h, HasBoundedTermCount (exp (C * log N)) W h := by
  obtain ⟨C, count⟩ := count_unipotent_cosets K n
  refine ⟨(c + 2) * C, fun N hN m W wide h => ?_⟩
  obtain ⟨s, card, mem⟩ := count (N ^ (c + 2)) (hN.trans (Nat.le_self_pow (by simp) N)) h
  refine ⟨s, by rw [exp_nat_mul, exp_log (by positivity), pow_mul]; exact mod_cast card, fun z hz γ hγ => by_contra fun ne => hγ ?_⟩
  obtain ⟨e, le, cell⟩ := wide.3 _ ne
  obtain ⟨x, D, D0, hD, ball⟩ := cell.mem_ball (by omega)
  have : (D : ℝ) ≤ N ^ (c + 1) := by grw [hD, le, exp_add, exp_nat_mul, exp_log (by positivity), pow_succ']
  simpa using mem γ.out x (D * 2) (by omega) (Nat.mul_le_mul (m₁ := 2) (n₂ := N ^ (c + 1)) (mod_cast this) hN)
    (by simpa only [mul_assoc, mul_inv_cancel, mul_one] using mul_mem_ball ball (inv_mem_ball hz))

theorem eventually_oscillation_series (c : ℕ) : ∀ᶠ C : ℕ in atTop, ∀ m, ∀ᶠ N : ℕ in atTop, ∀ (W : G K n → ℂ) u, IsWide N m (c * log N) W →
    VectorLE N N u → HasOscillation (N ^ 5) m (exp (C * log N)) (series W u) := by
  obtain ⟨C, few⟩ := exists_hasBoundedTermCount K n c
  filter_upwards [eventually_ge_atTop (C + c)] with C' hC m
  filter_upwards [eventually_oscillation_mul_wave K n m, eventually_ge_atTop (4 * m + 2)] with N osc hN W u wide hu
  refine (HasOscillation.tsum_of_locally (C := exp (C * log N)) (le_trans (by omega) (Nat.le_self_pow (by simp) N)) (exp_nonneg _)
    (fun γ : _ ⧸ unipotent n K => (osc _ W u wide.2 wide.row hu).left (rat K γ.out⁻¹)) fun g => ?_).mono
    (by rw [← exp_add, ← add_mul]; gcongr; exact mod_cast hC)
  obtain ⟨s, card, zero⟩ := few N (by omega) m W wide g
  exact ⟨s, card, fun z lev le γ hγ => mul_eq_zero_of_left (zero z (lev.mem_ball le le_rfl) γ hγ) _⟩

theorem eventually_minor (c : ℕ) : ∀ᶠ m in atTop, ∀ᶠ N : ℕ in atTop, ∀ (W : G K n → ℂ) h y, IsWide N m (c * log N) W →
    IsMinor N ((N : ℝ) ^ 4)⁻¹ h y → ‖series W ((h⁻¹).val *ᵥ y) h‖ ≤ 1 := by
  obtain ⟨C, few⟩ := exists_hasBoundedTermCount K n c
  filter_upwards [eventually_ge_atTop (C + c)] with m hm
  filter_upwards [eventually_norm_lastRowCharacter_sub_one_le K n, eventually_ge_atTop (4 * m + 2)] with N slow hN W h y wide minor
  have two : (2 : ℝ) ≤ N := mod_cast (by omega)
  refine (minor.norm_series_le (η := (N : ℝ)⁻¹ / 2) wide.1 wide.2 (few N (by omega) m W wide h) (by omega)
    (by field_simp; nlinarith) ⟨by positivity, by field_simp; linarith⟩
    fun g u hg hu => (slow g u _ (by positivity) (wide.row g hg) hu).trans (by field_simp; linarith)).trans ?_
  rw [exp_nat_mul, exp_nat_mul, exp_log (by positivity), mul_div_cancel₀ _ two_ne_zero, mul_left_comm, ← pow_add, inv_pow]
  exact inv_mul_le_one_of_le₀ (pow_le_pow_right₀ (by linarith) hm) (by positivity)

theorem eventually_wave_eq_mul_dual : ∀ᶠ N : ℕ in atTop, ∀ (g r : G K n) u, VectorLE N N (lastRow (g * dual r)) → VectorLE N N u →
    r ∈ away K n N → IsIntegral r.val → lastRowCharacter u g = lastRowCharacter u (g * dual r) := by
  filter_upwards [eventually_norm_lastRowCharacter_sub_one_le K n] with N slow g r u row hu away int
  have mem := inv_mem (dual_mem_away away)
  have one := slow _ ((((dual r)⁻¹).val - 1) *ᵥ u) 0 le_rfl row fun i => by
    rw [mulVec, dotProduct_comm]
    refine (hu.dotProduct (k := N) (s := 0) fun j => ⟨fun v => ?_, (le_archNorm ..).trans (displacement_eq_zero.2 mem.1).le⟩).imp_right
      (·.trans (by simp))
    by_cases hv : Divides v N
    · have : at_ v (((dual r)⁻¹).val i j) = at_ v ((1 : Matrix _ _ _) i j) :=
        congrArg (·.val i j) ((mem.2.1 v hv).trans (map_one (component v)).symm)
      simp only [Matrix.sub_apply, map_sub, this, sub_self, norm_zero, norm_nonneg]
    · rw [Nat.cast_mul, norm_mul, norm_natCast_eq_one hv, mul_one, sub_eq_add_neg]
      exact int.transpose.add IsIntegral.one.neg v i j
  rw [mul_zero, norm_le_zero_iff, sub_eq_zero] at one
  rw [← one_mul (lastRowCharacter u (g * dual r)), ← one, ← lastRowCharacter_add, sub_mulVec, one_mulVec, sub_add_cancel, ← lastRowCharacter_mul, mul_inv_cancel_right]

end FontaineMazurTheory.Automorphy.MeanSquare

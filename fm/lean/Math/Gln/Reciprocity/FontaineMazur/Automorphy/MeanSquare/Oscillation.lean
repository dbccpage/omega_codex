import Gln.Reciprocity.FontaineMazur.Automorphy.Basic.Degree
import Gln.Reciprocity.FontaineMazur.Automorphy.ShalikaSeries.Unipotent
import Gln.Reciprocity.FontaineMazur.Automorphy.ShalikaSeries.Torus

noncomputable section

open NumberField Matrix Filter

namespace FontaineMazurTheory.Automorphy.MeanSquare

variable {K : Type} [Field K] [NumberField K] {n N k m : ℕ} {ρ M : ℝ} {W W' : G K n → ℂ} {u : Fin n → Adele K} {z : G K n}

def lastRowCharacter (u : Fin n → Adele K) (g : G K n) : ℂ := psi K (lastRow g ⬝ᵥ u)

@[simp] theorem norm_lastRowCharacter (u : Fin n → Adele K) (g : G K n) : ‖lastRowCharacter u g‖ = 1 := norm_psi _

theorem lastRowCharacter_mul (u : Fin n → Adele K) (g z : G K n) : lastRowCharacter u (g * z) = lastRowCharacter (z.val *ᵥ u) g := by
  simp only [lastRowCharacter, lastRow_mul, dotProduct_mulVec]

theorem lastRowCharacter_add (u u' : Fin n → Adele K) (g : G K n) : lastRowCharacter (u + u') g = lastRowCharacter u g * lastRowCharacter u' g := by
  simp only [lastRowCharacter, dotProduct_add, AddChar.map_add_eq_mul]

private theorem wave_mulVec_eq_mul (u : Fin n → Adele K) (g z : G K n) :
    lastRowCharacter (z.val *ᵥ u) g = lastRowCharacter u g * lastRowCharacter ((z.val - 1) *ᵥ u) g := by
  rw [← lastRowCharacter_add, sub_mulVec, one_mulVec, add_sub_cancel]

def Slow (k : ℕ) (ρ : ℝ) (W : G K n → ℂ) (u : Fin n → Adele K) : Prop := 0 ≤ ρ ∧
  ∀ g, W g ≠ 0 → ∀ x, (∀ v, finNorm v x ≤ ‖(k : v.adicCompletion K)‖) → ‖lastRowCharacter (x *ᵥ u) g - 1‖ ≤ ρ * archNorm x

private theorem Slow.diff (S : Slow k ρ W u) (hz : z ∈ near K n N) (hN : 2 ≤ N) :
    Slow k (4 * ρ) (fun g => W (g * z) - W g) (z.val *ᵥ u) := by
  have b := near_subset_ball hN le_rfl hz
  have := S.1
  refine ⟨by positivity, fun g hg x hx => ?_⟩
  obtain ⟨y, hy, int, le⟩ : ∃ y : G K n, W (g * y) ≠ 0 ∧ IsIntegral (y⁻¹).val ∧ y ∈ ball K n 2 := by
    by_cases h : W g = 0
    · exact ⟨z, by simpa [h] using hg, hz.1.inv, b⟩
    · exact ⟨1, by simpa, .one, one_mem_ball two_pos⟩
  have h := S.2 _ hy ((y⁻¹).val * (x * z.val)) fun v =>
    (finNorm_mul_le (int.le v) (finNorm_mul_le (hx v) (hz.1.integral.le v))).trans (by simp)
  rw [lastRowCharacter_mul, mulVec_mulVec, Units.mul_inv_cancel_left] at h
  grw [mulVec_mulVec, h, archNorm_mul_le_of_le le.2.2 (archNorm_mul_le_of_le le_rfl b.1.2)]
  push_cast; linarith

private theorem Slow.step (S : Slow k ρ W u) (hz : HasLevel k z) :
    Slow 1 (ρ * displacement z) (fun g => W g * lastRowCharacter u g) ((z.val - 1) *ᵥ u) := by
  have := S.1
  refine ⟨mul_nonneg S.1 (displacement_nonneg z), fun g hg x hx => ?_⟩
  grw [mulVec_mulVec, S.2 g (left_ne_zero_of_mul hg) _ fun v => (finNorm_mul_le (hx v) (hz.finNorm_le v)).trans (by simp),
    archNorm_mul_le, displacement]
  linarith

private theorem exists_oscillation_mul_wave_sub_one (m : ℕ) : ∃ C ≥ 1, ∀ {N M ρ} {W : G K n → ℂ} {u}, 2 ≤ N → HasOscillation N m M W → Slow 1 ρ W u →
    4 ^ m * ρ ≤ 1 → HasOscillation N m (C * (ρ * M)) fun g => W g * (lastRowCharacter u g - 1) := by
  have bound {N m M ρ} {W : G K n → ℂ} {u C} (h : HasOscillation N m M W) (S : Slow 1 ρ W u) (hC : 1 ≤ C) (g) :
      ‖W g * (lastRowCharacter u g - 1)‖ ≤ C * (ρ * M) := by
    refine le_trans ?_ (le_mul_of_one_le_left (mul_nonneg S.1 h.nonneg) hC)
    by_cases hg : W g = 0
    · simpa [hg] using mul_nonneg S.1 h.nonneg
    have := (S.2 g hg 1 fun v => by simpa using IsIntegral.one.le v).trans (mul_le_of_le_one_right S.1 archNorm_one_le)
    rw [one_mulVec] at this
    exact (norm_mul_le_of_le (h.norm_le g) this).trans_eq (mul_comm ..)
  induction m with
  | zero => exact ⟨1, le_rfl, fun _ h S _ => bound h S le_rfl⟩
  | succ m ih =>
    obtain ⟨C, hC, ih⟩ := ih
    refine ⟨C * (5 + C), by nlinarith, fun {N M ρ W u} hN h S le => ⟨bound h S (by nlinarith), fun z hz => ?_⟩⟩
    have ρ0 := S.1; have M0 := h.nonneg; have d0 := displacement_nonneg z
    rw [pow_succ] at le
    have le' : 4 ^ m * ρ ≤ 1 := by linarith
    have ρ1 : ρ ≤ 1 := (le_mul_of_one_le_left ρ0 (one_le_pow₀ (by norm_num))).trans le'
    have dN : displacement z ≤ N * displacement z := le_mul_of_one_le_left d0 (mod_cast (by omega))
    have h' : HasOscillation N m (M + C * (1 * M)) fun g => W g * lastRowCharacter u g :=
      ((h.of_le m.le_succ).add (ih hN (h.of_le m.le_succ) S le')).congr (fun g => by ring) (by gcongr)
    refine ((ih hN (h.2 z hz) (S.diff hz hN) (by linarith)).add ((ih hN h' (S.step (hz.1.of_dvd (one_dvd N)))
      (mul_assoc _ ρ _ ▸ mul_le_one₀ le' d0 (dN.trans hz.2))).mono
      (M' := C * (ρ * (N * displacement z) * (M + C * (1 * M)))) (by gcongr))).congr (fun g => ?_) (by linarith)
    simp only [lastRowCharacter_mul, wave_mulVec_eq_mul]; ring

variable (K n) in
theorem exists_oscillation_mul_wave (m : ℕ) : ∃ C ≥ 1, ∀ {N M ρ} {W : G K n → ℂ} {u}, 2 ≤ N → HasOscillation N m M W → Slow N ρ W u →
    4 ^ m * ρ ≤ N → HasOscillation N m (C * M) fun g => W g * lastRowCharacter u g := by
  induction m with
  | zero => exact ⟨1, le_rfl, fun _ h _ _ g => by simpa using h g⟩
  | succ m ih =>
    obtain ⟨C, hC, ih⟩ := ih
    obtain ⟨D, hD, small⟩ := exists_oscillation_mul_wave_sub_one (K := K) (n := n) m
    refine ⟨C * (1 + D), by nlinarith, fun {N M ρ W u} hN h S le => ⟨fun g =>
      le_trans (by simpa using h.1 g) (le_mul_of_one_le_left h.nonneg (by nlinarith)), fun z hz => ?_⟩⟩
    have ρ0 := S.1; have M0 := h.nonneg; have d0 := displacement_nonneg z
    rw [pow_succ] at le
    have le' : 4 ^ m * ρ ≤ N := by linarith [N.cast_nonneg (α := ℝ)]
    have ρ1 : ρ ≤ N := (le_mul_of_one_le_left ρ0 (one_le_pow₀ (by norm_num))).trans le'
    refine ((ih hN (h.2 z hz) (S.diff hz hN) (by linarith)).add ((small hN (ih hN (h.of_le m.le_succ) S le') (S.step hz.1)
      (by grw [← mul_assoc, le', hz.2])).mono (M' := D * (N * displacement z * (C * M))) (by gcongr))).congr
      (fun g => ?_) (by linarith)
    simp only [lastRowCharacter_mul, wave_mulVec_eq_mul]; ring

def VectorLE (N : ℕ) (r : ℝ) (u : Fin n → Adele K) : Prop := ∀ i, (∀ v, ‖at_ v (N • u i)‖ ≤ 1) ∧ ‖(u i).1‖ ≤ r

def IsTiny (N : ℕ) (r : ℝ) (u : Fin n → Adele K) : Prop :=
  ∀ i, (∀ v, ‖at_ v (u i)‖ ≤ ‖(N : v.adicCompletion K)‖) ∧ ‖(u i).1‖ ≤ r

theorem VectorLE.mono {r s : ℝ} (h : VectorLE N r u) (d : N ∣ k) (le : r ≤ s) : VectorLE k s u := fun i => by
  obtain ⟨k, rfl⟩ := d
  refine ⟨fun v => ?_, (h i).2.trans le⟩
  rw [mul_nsmul, map_nsmul]
  exact (IsUltrametricDist.norm_nsmul_le ..).trans ((h i).1 v)

theorem VectorLE.dotProduct {r s : ℝ} {y : Fin n → Adele K} (hu : VectorLE N r u) (hy : IsTiny (N * k) s y) :
    (∀ v, ‖at_ v (u ⬝ᵥ y)‖ ≤ ‖(k : v.adicCompletion K)‖) ∧ ‖(u ⬝ᵥ y).1‖ ≤ n * (r * s) := by
  refine ⟨fun v => ?_, ?_⟩
  · rw [_root_.dotProduct, map_sum]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => ?_
    have := (hu i).1 v
    rw [map_nsmul, nsmul_eq_mul, norm_mul, mul_comm] at this
    grw [map_mul, norm_mul, (hy i).1 v, Nat.cast_mul, norm_mul, ← mul_assoc, this, one_mul]
  · rw [_root_.dotProduct, Prod.fst_sum]
    exact (norm_sum_le_of_le _ fun i _ => norm_mul_le_of_le (hu i).2 (hy i).2).trans (by simp)

variable (K) in
private def traceMap : LocalHarmonicAnalysis.FlathNumberField.ArchimedeanCompletionProduct K →L[ℝ] ℝ :=
  (AddMonoidHom.mk' LocalHarmonicAnalysis.StrongMultiplicityOne₂.trI LocalHarmonicAnalysis.StrongMultiplicityOne₂.archimedeanTrace_add).toRealLinearMap (show Continuous LocalHarmonicAnalysis.StrongMultiplicityOne₂.trI by unfold LocalHarmonicAnalysis.StrongMultiplicityOne₂.trI; fun_prop)

private theorem psi_eq {x : Adele K} (h : ∀ v, ‖at_ v x‖ ≤ 1) :
    psi K x = Complex.exp (Complex.I * (2 * Real.pi * traceMap K x.1 : ℝ)) := by
  have : LocalHarmonicAnalysis.StrongMultiplicityOne₂.finiteAdeleAddChar x.2 = 1 := (LocalHarmonicAnalysis.StrongMultiplicityOne₂.finiteAdeleCharacter_eq_of_norm_sub_le (q := 0) fun v => by simpa [at_] using h v).trans
    ((LocalHarmonicAnalysis.StrongMultiplicityOne₂.finiteAdeleCharacter_eq_of_norm_sub_le (a := 0) (q := 0) (by simp)).symm.trans (by simp))
  rw [psi, LocalHarmonicAnalysis.StrongMultiplicityOne₂.χK_ap, this, Circle.coe_one, mul_one, Circle.coe_exp, mul_comm]; rfl

variable (K) in
theorem exists_norm_psi_sub_one_le : ∃ C ≥ 0, ∀ x : Adele K, (∀ v, ‖at_ v x‖ ≤ 1) → ‖psi K x - 1‖ ≤ C * ‖x.1‖ := by
  refine ⟨‖2 * Real.pi‖ * ‖traceMap K‖, by positivity, fun x hx => ?_⟩
  grw [psi_eq hx, Real.norm_exp_I_mul_ofReal_sub_one_le, norm_mul, (traceMap K).le_opNorm, mul_assoc]

variable (K) in
theorem exists_psi_eq_neg_one : ∃ x, psi K x = -1 := by
  obtain ⟨q, hq⟩ := Algebra.trace_surjective ℚ K (1 / 2)
  refine ⟨((LocalHarmonicAnalysis.FlathNumberField.φK K q).1, 0), ?_⟩
  rw [psi_eq fun v => by simp [at_], show traceMap K _ = _ from LocalHarmonicAnalysis.StrongMultiplicityOne₂.archimedeanTrace_rational q, hq, ← Complex.exp_pi_mul_I]
  congr 1; push_cast; ring

variable (K n) in
theorem eventually_norm_lastRowCharacter_sub_one_le : ∀ᶠ N : ℕ in atTop, ∀ (g : G K n) u r, 0 ≤ r → VectorLE N N (lastRow g) →
    IsTiny N r u → ‖lastRowCharacter u g - 1‖ ≤ N ^ 2 * r := by
  obtain ⟨C, C0, hC⟩ := exists_norm_psi_sub_one_le K
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (C * n)] with N hN g u r r0 hg hu
  obtain ⟨h1, h2⟩ := hg.dotProduct (k := 1) ((mul_one N).symm ▸ hu)
  grw [lastRowCharacter, hC _ (by simpa using h1), h2, ← mul_assoc, hN]; linarith

variable (K n) in
theorem eventually_oscillation_mul_wave (m : ℕ) : ∀ᶠ N : ℕ in atTop, ∀ M (W : G K n → ℂ) u, HasOscillation N m M W →
    (∀ g, W g ≠ 0 → VectorLE N N (lastRow g)) → VectorLE N N u → HasOscillation (N ^ 5) m M fun g => W g * lastRowCharacter u g := by
  obtain ⟨C, -, hC⟩ := exists_oscillation_mul_wave K n m
  filter_upwards [eventually_norm_lastRowCharacter_sub_one_le K n, eventually_ge_atTop 2, eventually_ge_atTop (4 ^ m * n),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop C] with N hN two big le M W u osc rows hu
  have S : Slow (N ^ 4) (n * N ^ 3) W u := ⟨by positivity, fun g hg x hx => by
    have := archNorm_nonneg x
    refine (hN g _ (n * (N * archNorm x)) (by positivity) (rows g hg) fun i => ?_).trans (by linarith)
    rw [mulVec, dotProduct_comm]
    refine hu.dotProduct fun j => ⟨fun v => ((le_finNorm ..).trans (hx v)).trans ?_, le_archNorm ..⟩
    simp only [← sq, Nat.cast_pow, norm_pow]
    exact pow_le_pow_of_le_one (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one ..) (by norm_num)⟩
  exact (hC (two.trans (Nat.le_self_pow (by simp) N)) (osc.of_dvd (dvd_pow_self N (by simp)) (by positivity)) S
    (by norm_cast; grw [← mul_assoc, big]; linarith)).absorb (k := N) (fun g => by simpa using osc.norm_le g)
    (by positivity) (mul_le_mul_of_nonneg_right le osc.nonneg)

end FontaineMazurTheory.Automorphy.MeanSquare

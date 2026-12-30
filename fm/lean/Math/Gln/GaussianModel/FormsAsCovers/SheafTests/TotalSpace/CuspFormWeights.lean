import Gln.GaussianModel.FormsAsCovers.Boundary.GoodPrimes.RapidDecay
import Gln.GaussianModel.FormsAsCovers.SheafTests.CuspForms.RapidWeights

namespace FormsAsCovers.Tests.Box
open Grand Grand.𝔸 Grand.Limit FormsAsCovers.Tube NumberField Global FormsAsCovers.Tests.Cusp
open FormsAsCovers.Boundary.Good (IsRound IsRapid)
open RamanujanBound.Cusp (GA global compArch)
open RamanujanBound.Change (detPos)
open Grand.Cusp (unitsOff mem_unitsOff height height_pos)
open scoped Matrix.Norms.Operator Classical

variable {n N : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [NeZero N]

variable (n N) in
theorem exists_round : ∃ B > 0, ∀ g, ∃ x ∈ frames n, span N x = lattice N g ∧
    IsRound x.1 (Real.exp (-detPos g / (frank n * Module.finrank ℚ (Fld n)))) (B * height g⁻¹) := by
  have : NeZero (frank n) := ⟨(HasField.fieldRank_pos n).ne'⟩
  obtain ⟨B, red⟩ := Grand.Cusp.exists_reduced_mem (Grand.Cusp.isOpen_unitsOff (n := frank n) (E := Fld n) (S := ∅))
    (fun g m h e => mem_unitsOff.2 fun v o => e v ▸ mem_unitsOff.1 m v o) fun g => let ⟨γ, m⟩ := exists_basis g⁻¹; ⟨γ⁻¹, by
      simpa only [mul_inv_rev, inv_inv, map_inv, SetLike.mem_coe] using inv_mem m⟩
  obtain ⟨l, -, e⟩ := exists_real n
  obtain ⟨C, pos, le⟩ := (l ∘ₗ (Matrix.ofLinearEquiv ℝ).toLinearMap).toContinuousLinearMap.bound
  refine ⟨C * max B 1, by positivity, fun g => ?_⟩
  have := height_pos g⁻¹
  have entry (A : Matrix (Fin n) (Fin n) ℝ) (i j) : |A i j| ≤ ‖A‖ := by
    simpa [Pi.norm_single] using (norm_le_pi_norm _ i).trans (Matrix.linfty_opNorm_mulVec A (Pi.single j 1))
  have key {t h} (b : ∀ i j, ‖GaussianFoundations.Ideles.arch (h.1 i j)‖ ≤ B * height g⁻¹) :
      ‖(realGL (rep n (Grand.Cusp.scale t * h))).1‖ ≤ C * max B 1 * height g⁻¹ * t.exp := by
    rw [e, mul_assoc, mul_assoc]
    refine (le (Matrix.of.symm (compArch (Grand.Cusp.scale t * h)).1)).trans (mul_le_mul_of_nonneg_left ?_ pos.le)
    simp only [pi_norm_le_iff_of_nonempty]
    intro i j
    rw [Matrix.of_symm_apply, show (compArch (Grand.Cusp.scale t * h)).1 i j = t.exp • GaussianFoundations.Ideles.arch (h.1 i j) by
      rw [RamanujanBound.Cusp.compArch_apply]; simp [Grand.Cusp.scale, Algebra.smul_def, RamanujanBound.Cusp.arch_dilate], norm_smul_of_nonneg t.exp_pos.le, mul_comm, ← mul_assoc]
    grw [b, ← le_max_left]
  obtain ⟨γ, h, m, o, b⟩ := red g⁻¹
  rw [Grand.Cusp.detPos_inv, neg_neg] at o
  rw [neg_div]
  generalize detPos g / _ = t at o ⊢
  obtain ⟨x, k⟩ := exists_frame (g := Grand.Cusp.scale t * h) (mul_mem (mem_unitsOff.2 (by simp [Grand.Cusp.scale_eq_torus])) m)
  refine ⟨x⁻¹, inv_mem (mem_frames.2 ⟨_, k⟩), ?_, fun i j => ⟨(entry ..).trans ?_, (entry ..).trans ?_⟩⟩
  · rw [← inv_inv g, o, mul_assoc, mul_inv_rev, ← map_inv global, lattice_global, lattice_frame (x := x⁻¹) (by simp only [map_inv, k])]
  · rw [← realGL_adelic, map_inv, ← k, ← map_inv, (Grand.Cusp.commute_scale t h).eq, mul_inv_rev, ← Grand.Cusp.scale_neg]
    exact key fun i j => (b i j).2
  · rw [Prod.fst_inv, inv_inv, ← realGL_adelic, ← k, Real.exp_neg, div_inv_eq_mul]
    exact key fun i j => (b i j).1

theorem isRapid {φ : GA (frank n) (Fld n) → ℂ} (t : IsTame N φ) {ψ : ℝ → ℂ} (l : Continuous ψ) (c : HasCompactSupport ψ) {ℓ : ℝ} (pos : 0 < ℓ) :
    ∃ b > 1, IsRapid b fun j => weight N φ fun s => ψ (s + j * ℓ) := by
  obtain ⟨B, _, round⟩ := exists_round n N
  have p : (0 : ℝ) < frank n * Module.finrank ℚ (Fld n) := mod_cast Nat.mul_pos (HasField.fieldRank_pos n) Module.finrank_pos
  generalize (frank n : ℝ) * Module.finrank ℚ (Fld n) = d at p round
  obtain ⟨⟨A, _, a⟩, r, b⟩ := And.intro (c.isCompact_range l).isBounded.exists_pos_norm_le c.isBounded.exists_norm_le
  refine ⟨Real.exp (ℓ / d), Real.one_lt_exp_iff.2 (by positivity), 1, le_rfl, fun k => ?_⟩
  obtain ⟨C, le⟩ := t.decays k
  refine ⟨max ((B * Real.exp (r / d)) ^ k * A * C) 1, by positivity, fun j z ne => ?_⟩
  obtain ⟨g, rfl⟩ : ∃ g, lattice N g = z := by_contra fun o => ne (by simp [weight, value_zero o])
  simp only [weight, t.value, spot_lattice] at ne ⊢
  have near := abs_le.1 (b (detPos g + j * ℓ) (subset_tsupport _ fun z => ne (by simp [z])))
  obtain ⟨x, m, e, round⟩ := round g
  have := height_pos g⁻¹
  refine ⟨x, m, e, B * height g⁻¹ * Real.exp (r / d), by positivity, fun u v => ?_, ?_⟩
  · rw [← Real.rpow_intCast, ← Real.exp_mul, mul_assoc (B * _), mul_div_assoc, ← Real.exp_add, ← Real.exp_sub]
    refine ⟨(round u v).1.trans ?_, (round u v).2.trans ?_⟩
    · gcongr; field_simp; linarith
    · rw [neg_div, Real.exp_neg, div_inv_eq_mul]; gcongr _ * Real.exp ?_; field_simp; linarith
  rw [one_pow, mul_one]
  refine le_trans ?_ ((le_max_left ..).trans (le_self_pow₀ (le_max_right ..) two_ne_zero))
  grw [Complex.abs_re_le_norm, norm_mul, a _ ⟨_, rfl⟩, ← le g⁻¹]
  exact le_of_eq (by ring)

end FormsAsCovers.Tests.Box

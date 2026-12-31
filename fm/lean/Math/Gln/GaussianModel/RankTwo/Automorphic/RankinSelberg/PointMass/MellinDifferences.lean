import Gln.GaussianModel.RankTwo.Automorphic.RankinSelberg.EulerProducts
import Gln.GaussianModel.RankTwo.Automorphic.RankinSelberg.Tate.MellinTransform

noncomputable section
namespace Automorphic.Rankin
open NumberField Filter Topology ComplexConjugate GaussianFoundations.Ideles RankTwoForms.Statement
open MeasureTheory hiding integral
open Complex (I)
open mixedEmbedding (mixedSpace)
open scoped SchwartzMap Classical
variable {F : Type} [Field F] [NumberField F]

theorem inv_mul_withArch (b : Idele F) (u : mixedSpace F) : b⁻¹.1 * withArch u 0 = withArch (arch b⁻¹.1 * u) 0 := by
  apply Adele.ext <;> simp only [map_mul, arch_withArch, ev_withArch, map_zero, mul_zero, implies_true]

theorem lower_row_mem {x : Adele F} {u : mixedSpace F} (m : x ∈ cube F 1) (l : ‖u‖ ≤ 1) : ∀ i, (lowerGL (x * withArch u 0)).1 1 i ∈ cube F 1 := by
  suffices x * withArch u 0 ∈ cube F 1 ∧ 1 ∈ cube F 1 by simpa
  exact ⟨⟨by grw [map_mul, arch_withArch, norm_mul_le, m.1, l, mul_one], fun v => by simp⟩, norm_le_iff_normAtPlace.2 (by simp), one_mem _⟩

theorem le_geometric_mean {x P M u t : ℝ} (n : 0 ≤ x) (o : 0 ≤ u) (p : x ≤ |P| * u ^ 2) (q : x ≤ M * Real.exp (4 * t)) (r : x ≤ M * Real.exp (8 * t)) :
    x * Real.exp (-(4 - 1) * t) ≤ √(|P| * M) * u * Real.exp (-1 * |t|) := by
  have : 0 ≤ M := nonneg_of_mul_nonneg_left (n.trans q) (Real.exp_pos _)
  replace q : x ≤ M * Real.exp (6 * t - 2 * |t|) := by
    obtain h | h := abs_choice t <;> rw [h]
    exacts [q.trans_eq (by ring_nf), r.trans_eq (by ring_nf)]
  refine le_of_sq_le_sq ?_ (by positivity)
  calc _ ≤ |P| * u ^ 2 * (M * Real.exp (6 * t - 2 * |t|)) * Real.exp (-(4 - 1) * t) ^ 2 := by rw [mul_pow, sq]; gcongr ?_ * ?_ * _
    _ = |P| * M * u ^ 2 * (Real.exp (6 * t - 2 * |t|) * Real.exp (-(4 - 1) * t) ^ 2) := by ring
    _ = _ := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      simp only [sq, ← Real.exp_add]; ring_nf

theorem sum_constTerm_le {H : GA F → ℂ} (c : Continuous H) {T : Finset ℕ} {a : ℕ → ℂ} {g : ℕ → GA F} {δ : ℝ}
    (l : ∀ h, ‖∑ j ∈ T, a j * H (h * g j)‖ ≤ δ) (h) : ‖∑ j ∈ T, a j * constTerm H (h * g j)‖ ≤ δ := by
  simp only [constTerm, ← integral_const_mul, ← mul_assoc]
  rw [← integral_finsetSum _ fun j _ => Tate.integrableOn_domain
    ((c.comp' ((Matrix.GeneralLinearGroup.continuous_upperRightHom.mul_const h).mul_const (g j))).const_mul (a j))]
  exact (norm_integral_le_of_norm_le_const (.of_forall fun x => l _)).trans (by rw [probReal_univ, mul_one])

variable (F) in
theorem exists_differences (C : ℕ → ℝ) (N : ℕ) : ∃ D ≥ 0, ∀ {H : GA F → ℂ} {b} (χ) {s : ℂ} {u : mixedSpace F}, Decays H C → Smooth H b C → b⁻¹.1 ∈ cube F 1 →
    s.re = 4 → (2 * N : ℕ) * ‖u‖ ≤ 1 → ‖(fwdDiff u)^[2 * N] (fun u => zeta H χ s (lowerGL (b⁻¹.1 * withArch u 0))) 0‖ ≤ D * ‖u‖ ^ N := by
  let a (j : ℕ) : ℂ := ((-1) ^ (2 * N - j) * (2 * N).choose j : ℤ)
  let M := ∑ j ∈ Finset.range (2 * N + 1), ‖a j‖ * max (C 4) (C 8)
  refine ⟨√(|C (2 * N)| * M) * ∫ c : Class F, Real.exp (-1 * |pos c|), by positivity, fun {H b} χ s u d o m e l => ?_⟩
  obtain ⟨g, w, sum⟩ : ∃ g : ℕ → GA F, (∀ j ≤ 2 * N, (g j).det = 1 ∧ ∀ i, (g j).1 1 i ∈ cube F 1) ∧ ∀ z : GA F → ℂ,
      (fwdDiff u)^[2 * N] (fun u => z (lowerGL (b⁻¹.1 * withArch u 0))) 0 = ∑ j ∈ Finset.range (2 * N + 1), a j * z (g j) :=
    ⟨fun j => lowerGL (b⁻¹.1 * withArch (j • u) 0), fun j r => ⟨det_lowerGL _, lower_row_mem m (by grw [norm_nsmul_le, r, l])⟩,
      fun z => by simp only [fwdDiff_iter_eq_sum_shift, zsmul_eq_mul, zero_add, a]⟩
  rw [sum (zeta H χ s), mul_right_comm, ← integral_const_mul]
  simp only [zeta, ← integral_const_mul]
  rw [← integral_finsetSum _ fun j _ => (d.integrable χ (by linarith) (g j)).const_mul (a j)]
  refine norm_integral_le_of_norm_le ((integrable_exp_neg_mul_abs_pos F one_pos).const_mul _) (.of_forall fun c => ?_)
  simp only [← mul_assoc, ← Finset.sum_mul]
  rw [norm_mul, norm_power, Complex.sub_re, e, Complex.one_re]
  have q (A) (h : C A ≤ max (C 4) (C 8)) :
      ‖∑ j ∈ Finset.range (2 * N + 1), a j * constTerm H (diagonalGL c.out 1 * g j)‖ ≤ M * Real.exp (A * pos c) := by
    rw [Finset.sum_mul]
    refine norm_sum_le_of_le _ fun j r => ?_
    have := w j (Finset.mem_range_succ_iff.1 r)
    grw [norm_mul, d.constTerm_le A this.1 this.2 c, mul_assoc, ← h]
  refine le_geometric_mean (norm_nonneg _) (by positivity) (sum_constTerm_le d.continuous (fun h => ?_) _) (q 4 (le_max_left ..)) (q 8 (le_max_right ..))
  grw [← sum fun g => H (h * g), o.le (2 * N) h u, ← le_abs_self, pow_mul']

end Automorphic.Rankin

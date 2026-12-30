import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Smoothing.Defs
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Smoothing.FixedTerm
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Existence.Smoothing.Defs
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Existence.Smoothing.FixedTerm

namespace RankTwoForms.Hybrid
open GaussianFoundations GaussianFoundations.Galois Maass Filter Surf Smoothing

theorem exists_smooth₃ {F : Ground} (O : Origin₃ F) {D : F.S.Prim} {ε : ℝ} (n : Nef (1 / 2, D)) (n' : Nef (1 / 2, -D)) (e : 0 < ε) :
    ∀ᶠ E in atTop, ∃ C > 0, ∀ᶠ k : ℕ in atTop, ∀ Z ⊆ .Icc C k, ∀ s ≥ (k : ℝ) ^ C, ∃ lam, Nef lam ∧ ‖lam - (1, D)‖ ≤ ε ∧ Nonempty (Smooth₃ O E C Z s lam) := by
  obtain ⟨δ, small, d0, d1⟩ := ((((Continuous.tendsto' (f := fun δ => δ * (‖((1, D) : F.S.SystemClass₂)‖ + (δ + δ)) + (δ + δ))
    (by fun_prop) 0 0 (by simp)).eventually_le_const e).filter_mono nhdsWithin_le_nhds).and (Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by simp))).exists
  filter_upwards [exists_seed₃ O n n' d0] with E ⟨a, a0, h⟩
  have c0 : 0 < seedConst * a := by unfold seedConst; positivity
  generalize seedConst * a = c at h c0
  have large (c : ℝ) : ∀ᶠ k : ℕ in atTop, c ≤ k := tendsto_natCast_atTop_atTop.eventually_ge_atTop c
  obtain ⟨C, c₁, c₂, c₃⟩ := ((eventually_ge_atTop (a + 2)).and ((large (15360 * c)).and (large (2048 * c * (c + 2) / δ)))).exists
  refine ⟨C, by omega, ?_⟩
  filter_upwards [h, large 1, large (512 * c / δ)] with k h k1 big Z range s high
  obtain ⟨t, ⟨t0, low⟩, μ, nef, near, ⟨S⟩⟩ := h Z (range.trans (by gcongr; omega))
  have s0 : 0 < s := high.trans_lt' (by positivity)
  obtain ⟨R, hR⟩ : ∃ R, R = δ * s / (32 * c * t) := ⟨_, rfl⟩
  have wide : 8 * k ≤ R := by
    grw [hR, low, high, ← c₁, le_div_iff₀ (by positivity)]
    linear_combination (k : ℝ) ^ (a + 1) * (div_le_iff₀ d0).1 big
  have R0 : 0 < R := by linarith
  have mem (z) (m : z ∈ Z) : 0 < z ∧ z ≤ k := by have := Finset.mem_Icc.1 (range m); omega
  have deg := (norm_le_pi_norm _ 0).trans ((norm_fst_le _).trans near)
  obtain ⟨u, X, σ, pos, top, ⟨σ0, σ1⟩, norm, terms, var⟩ := S.exists_root (R := R) c0 t0 (by linarith)
    (fun z m => ⟨by simpa using (mem z m).1, by grw [(mem z m).2, Real.sqrt_le_self_iff.2 (.inr k1)]; linarith⟩) (by simp [abs_le] at deg; linarith)
  replace σ1 : σ ≤ δ * s := σ1.trans_eq (by rw [hR]; field_simp)
  obtain ⟨m, lo, hi⟩ : ∃ m : ℕ, s ≤ m * σ ∧ m * σ ≤ s + δ * s := ⟨⌈s / σ⌉₊, (div_le_iff₀ σ0).1 (Nat.le_ceil _), by
    grw [(Nat.ceil_lt_add_one (by positivity)).le, add_one_mul, div_mul_cancel₀ _ σ0.ne', σ1]⟩
  have two : m * σ ≤ 2 * s := by nlinarith
  refine ⟨(m * σ / s) • μ, nef.smul (by positivity), ?_, u, pos, top, X ^ m, (norm.pow m).mono ?_, ?_, fun {z} p h => ?_⟩
  · rw [show (m * σ / s) • μ - (1, D) = (m * σ / s - 1) • μ + (μ - (1, D)) by module]
    grw [norm_add_le, norm_smul_of_nonneg (sub_nonneg.2 ((one_le_div s0).2 lo)), show m * σ / s - 1 ≤ δ by grw [hi]; field_simp; simp,
      norm_le_norm_add_norm_sub' μ (1, D), near, small]
  · grw [norm.upperLe.deg_le, norm.upperLe.deg_le, ← c₂, Real.sqrt_le_self_iff.2 (mod_cast m.eq_zero_or_pos)]
    linear_combination 7680 * c * two
  · rw [Varieties.cls_pow norm.rational]
    convert terms.smul m using 2
    match_scalars; field_simp
  have := (mem z h).1
  grw [O.variation_pow_le _ _ norm.rational.over, var z h, ← c₃, show (Z.card + 1 : ℝ) ≤ 2 * Z.card by have := Finset.card_pos.2 ⟨z, h⟩; norm_cast; omega, hR]
  field_simp
  linear_combination 1024 * (Z.card : ℝ) * two

end RankTwoForms.Hybrid

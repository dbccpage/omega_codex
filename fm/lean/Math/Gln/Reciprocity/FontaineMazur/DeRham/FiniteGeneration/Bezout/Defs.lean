import Gln.Reciprocity.FontaineMazur.DeRham.FiniteGeneration.RiemannRochWindows

noncomputable section

open Real Set Filter Topology MetricLattice RealFiltration FontaineMazurTheory.Traces
open scoped BigOperators NNReal

namespace FontaineMazurTheory.DeRham.Bezout

open Cover Generation

variable {Λ : DepthSpace} {E W B : Bundle Λ} {P : PrimeDepths Λ} {F : Type} [Field F] [NumberField F] [IsGalois ℚ F]
  (V : PlaceDepths P (Primes.ramified F) (Primes.law F)) (t : Tensor E W B) (S : (Pt Gal(F/ℚ) → ℝ) → E.Sub)

structure IsSetting (C : ℝ) : Prop where
  curve : IsWeakCurve V.toPlaces 1 S
  ramified_le : ∀ p ∈ Primes.ramified F, (p : ℝ) ≤ C
  apart : ∀ p : ℕ, p.Prime → C < p → IsLoss t S 1 (P p) 0 0

structure IsNearSmallHeight (r C : ℝ) (x : Gal(F/ℚ) → RealFiltration W.Sub) : Prop where
  mean : ∀ κ, (x κ).mean = 0
  norm : ∀ κ, ‖x κ‖ ≤ 1 / 2
  near : ∀ {a : ℝ≥0} {ρ : ℝ} (u : ℝ), 0 < a → a ≤ 1 → 0 < ρ → ρ ≤ 1 / 2 → ∃ y : Gal(F/ℚ) → RealFiltration W.Sub,
    (∀ κ, y κ ∈ Icc (const (-a)) (const 0)) ∧ (∀ κ, dist (y κ) (a • (x κ).translate (-(1 / 2))) ≤ a * r) ∧
    (sections t S (Ico u (u + ρ)) y).DegGE (-(exp (u + ρ) * (ρ * -𝔼 κ, (y κ).mean + C * a ^ 2)))

structure IsSmall (r a C : ℝ) (N : ℕ) : Prop where
  pos : 0 < r
  le : r ≤ 1 / 4
  order_pos : 0 < a
  order_le : a ≤ r
  mul_order : N * a = 1
  const_nonneg : 0 ≤ C
  const_le : C * a ≤ r ^ 2

structure IsLargeFrequencyRatio (r a C : ℝ) (N : ℕ) (D : ℝ) : Prop where
  one_le : 1 ≤ D
  const_lt : C < exp (D - 1 / 4)
  marks : weight (window (1 / 4 - r) (exp (D + (r - 1 / 4)))) ∈ Icc (1 / 4 - 2 * r) (1 / 4)
  levels : weight (window (1 - r) (exp (D + (r + 1)))) ∈ Icc (1 - 2 * r) 1
  height : N * (exp (1 / 4) * (1 + C) + (1 + Weil.Q (Weil.block (-2) (-1)))) ≤ exp D * (r ^ 2 * a)

theorem IsSmall.eventually_isLargeFrequencyRatio {r a C : ℝ} {N : ℕ} (h : IsSmall r a C N) :
    ∀ᶠ D in atTop, IsLargeFrequencyRatio r a C N D := by
  obtain ⟨pos, le, order_pos, -⟩ := h
  have lim (c : ℝ) : Tendsto (fun D => exp (D + c)) atTop atTop :=
    tendsto_exp_atTop.comp (tendsto_atTop_add_const_right _ c tendsto_id)
  have near {w : ℝ} (hw : r ≤ w) (c : ℝ) : ∀ᶠ D in atTop, weight (window (w - r) (exp (D + c))) ∈ Icc (w - 2 * r) w :=
    (tendsto_weight_window (sub_nonneg.2 hw)).comp (lim c) (Icc_mem_nhds (by linarith) (by linarith))
  filter_upwards [eventually_ge_atTop 1, (lim (-(1 / 4))).eventually_gt_atTop C, near le (r - 1 / 4),
    near (w := 1) (by linarith) (r + 1),
    (tendsto_exp_atTop.atTop_mul_const (show 0 < r ^ 2 * a by positivity)).eventually_ge_atTop
      (N * (exp (1 / 4) * (1 + C) + (1 + Weil.Q (Weil.block (-2) (-1)))))] with D using .mk

def low (u c : ℝ) : Pt Gal(F/ℚ) → ℝ := base (c • Weil.block (u - 2) (u - 1))

end FontaineMazurTheory.DeRham.Bezout

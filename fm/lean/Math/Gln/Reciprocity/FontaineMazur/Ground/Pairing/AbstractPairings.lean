import Gln.GaussianModel.AbcAndZeta.Foundations.Filtration.LatticePairing

noncomputable section

open Set Filter Topology MeasureTheory MetricLattice CompleteMetricLattice RealFiltration
open scoped NNReal CatZeroCone RealInnerProductSpace

namespace FontaineMazurTheory.Pairing

theorem nonpos_of_halving {F : ℝ → ℝ → ℝ} {m : ℝ → ℝ}
    (halve : ∀ b a, b < a → F b a ≤ F b ((a + b) / 2) + F ((a + b) / 2) a)
    (small : ∀ b a, b < a → F b a ≤ (a - b) * (m b - m a)) {b a : ℝ} (lt : b < a) : F b a ≤ 0 := by
  have key : ∀ (n : ℕ) b a, b < a → F b a ≤ (a - b) * (m b - m a) * (1 / 2) ^ n := by
    intro n
    induction n with
    | zero => simpa using small
    | succ n ih =>
      intro b a lt
      have h₁ := ih b ((a + b) / 2) (by linarith)
      have h₂ := ih ((a + b) / 2) a (by linarith)
      rw [pow_succ]
      linarith [halve b a lt]
  simpa using ge_of_tendsto' ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
    (by norm_num)).const_mul _) fun n => key n b a lt

theorem integral_mem_Icc {m : ℝ → ℝ} (anti : Antitone m) {b a : ℝ} (le : b ≤ a) :
    (∫ t in b..a, m t) ∈ Icc ((a - b) * m a) ((a - b) * m b) :=
  ⟨by simpa using intervalIntegral.integral_mono_on (μ := volume) le intervalIntegrable_const
        anti.intervalIntegrable fun t ht => anti ht.2,
    by simpa using intervalIntegral.integral_mono_on (μ := volume) le anti.intervalIntegrable
        intervalIntegrable_const fun t ht => anti ht.1⟩

theorem integral_le_of_halving {F : ℝ → ℝ → ℝ} {m : ℝ → ℝ} (anti : Antitone m)
    (halve : ∀ b a, b < a → F b ((a + b) / 2) + F ((a + b) / 2) a ≤ F b a)
    (h : ∀ b a, b < a → (a - b) * m a ≤ F b a) {b a : ℝ} (lt : b < a) : ∫ t in b..a, m t ≤ F b a := by
  refine sub_nonpos.1 <| nonpos_of_halving (F := fun b a => (∫ t in b..a, m t) - F b a) (m := m)
    (fun b a lt => ?_) (fun b a lt => ?_) lt
  · have := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (a := b) (b := (a + b) / 2)
      (c := a) anti.intervalIntegrable anti.intervalIntegrable
    linarith [halve b a lt]
  · linarith [h b a lt, (integral_mem_Icc anti lt.le).2]

theorem integral_le_sub {f m : ℝ → ℝ} (anti : Antitone m) (h : ∀ b a, b < a → (a - b) * m a ≤ f a - f b)
    {b a : ℝ} (lt : b < a) : ∫ t in b..a, m t ≤ f a - f b :=
  integral_le_of_halving (F := fun b a => f a - f b) anti (fun _ _ _ => by linarith) h lt

theorem sub_le_integral {f m : ℝ → ℝ} (anti : Antitone m) (h : ∀ b a, b < a → f a - f b ≤ (a - b) * m b)
    {b a : ℝ} (lt : b < a) : f a - f b ≤ ∫ t in b..a, m t := by
  refine sub_nonpos.1 <| nonpos_of_halving (F := fun b a => f a - f b - ∫ t in b..a, m t) (m := m)
    (fun b a lt => ?_) (fun b a lt => ?_) lt
  · have := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (a := b) (b := (a + b) / 2)
      (c := a) anti.intervalIntegrable anti.intervalIntegrable
    linarith
  · linarith [h b a lt, (integral_mem_Icc anti lt.le).1]

theorem abs_integral_sub_le {φ : ℝ → ℝ} (hφ : Integrable φ) {C R n c : ℝ} (hR : 0 ≤ R) (hn : 0 ≤ n)
    (bound : ∀ s, |φ s| ≤ C) (mid : ∀ s, R ≤ s → s ≤ n - R → φ s = c)
    (out : ∀ s, s ≤ -R ∨ n + R ≤ s → φ s = 0) : |(∫ s, φ s) - n * c| ≤ 4 * R * (C + |c|) := by
  have int := Real.integrable_indicator_Ioc_const
  have value {p q : ℝ} (le : p ≤ q) (m : ℝ) : ∫ s, (Ioc p q).indicator (fun _ => m) s = (q - p) * m := by
    simp [le]
  have hC : 0 ≤ C := (abs_nonneg _).trans (bound 0)
  have := norm_integral_le_of_norm_le (f := fun s => φ s - (Ioc 0 n).indicator (fun _ => c) s)
    ((int (-R) R (C + |c|)).add (int (n - R) (n + R) (C + |c|))) (.of_forall fun s => by
      have := bound s; have := mid s; have := out s
      simp only [Pi.add_apply, Set.indicator_apply, mem_Ioc, Real.norm_eq_abs]
      grind)
  rw [integral_sub hφ (int ..), integral_add' (int ..) (int ..), value hn, value (by linarith),
    value (by linarith), sub_zero, Real.norm_eq_abs] at this
  linarith

theorem tendsto_integral_window {φ : ℕ+ → ℝ → ℝ} (hφ : ∀ n, Integrable (φ n)) {C R c : ℝ} (hR : 0 ≤ R)
    (bound : ∀ (n : ℕ+) s, |n * φ n s| ≤ C) (mid : ∀ (n : ℕ+) s, R ≤ s → s ≤ n - R → n * φ n s = c)
    (out : ∀ (n : ℕ+) s, s ≤ -R ∨ n + R ≤ s → φ n s = 0) :
    Tendsto (fun n => ∫ s, φ n s) (hyperfilter ℕ+) (𝓝 c) := by
  refine tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
    ((tendsto_const_div_atTop_nhds_zero_nat (4 * R * (C + |c|))).comp PNat.tendsto_hyperfilter_atTop)
  have pos : (0 : ℝ) < n := by exact_mod_cast n.pos
  have := abs_integral_sub_le ((hφ n).const_mul (n : ℝ)) hR pos.le (bound n) (mid n)
    fun s hs => by simp [out n s hs]
  rw [integral_const_mul, ← mul_sub, abs_mul, abs_of_pos pos] at this
  exact (le_div_iff₀' pos).2 this

section Filtration

variable {L : Type*} [CompleteMetricLattice L] {χ ψ : L → ℝ} {C : ℝ≥0} (x y : RealFiltration L)

theorem integrable_sub_step (hχ : LipschitzWith C χ) : Integrable fun a => χ (x.step a) - χ (y.step a) :=
  ((x.integrable_layerCakeIntegrand hχ).sub (y.integrable_layerCakeIntegrand hχ)).congr
    (.of_forall fun a => by simp [layerCakeIntegrand])

theorem lovasz_sub_lovasz (hχ : LipschitzWith C χ) :
    x.lovasz χ - y.lovasz χ = ∫ a, (χ (x.step a) - χ (y.step a)) := by
  rw [lovasz, lovasz, ← integral_sub (x.integrable_layerCakeIntegrand hχ) (y.integrable_layerCakeIntegrand hχ)]
  simp [layerCakeIntegrand]

theorem integrable_dist_step : Integrable fun a => dist (x.step a) (y.step a) := by
  simpa only [MetricLattice.dist_eq, step_sup, step_inf] using
    integrable_sub_step (x ⊔ y) (x ⊓ y) lipschitzWith_val

theorem integral_dist_step : ∫ a, dist (x.step a) (y.step a) = relVal x y + relVal y x := by
  have := mean_sub_mean_eq_integral (x ⊔ y) (x ⊓ y)
  simp only [step_sup, step_inf, ← MetricLattice.dist_eq] at this
  rw [← this, relVal_eq_val_sup_sub x y, relVal, inf_comm y]
  simp [val_eq_mean]

theorem relVal_add_relVal_le_dist : relVal x y + relVal y x ≤ √(mass L) * dist x y := by
  have := EuclideanCone.inner_sub_inner_le (const 1) (x ⊔ y) (x ⊓ y)
  rw [dist_comm, IsSortingLattice.dist_inf_sup] at this
  rw [relVal_eq_val_sup_sub x y, relVal, inf_comm y]
  simpa [val_eq_mean, RealFiltration.inner_comm (const 1), inner_const_right, norm_const] using this

theorem abs_lovasz_sub_le (hχ : LipschitzWith C χ) :
    |x.lovasz χ - y.lovasz χ| ≤ C * (relVal x y + relVal y x) := by
  rw [lovasz_sub_lovasz x y hχ, ← integral_dist_step, ← integral_const_mul]
  exact norm_integral_le_of_norm_le (f := fun a => χ (x.step a) - χ (y.step a))
    ((integrable_dist_step x y).const_mul _) (.of_forall fun a => hχ.dist_le_mul _ _)

theorem continuous_lovasz (hχ : LipschitzWith C χ) : Continuous (lovasz χ : RealFiltration L → ℝ) :=
  (LipschitzWith.of_dist_le' (K := C * √(mass L)) fun x y => (abs_lovasz_sub_le x y hχ).trans <| by
    grw [relVal_add_relVal_le_dist, mul_assoc]).continuous

theorem lovasz_eq_intervalIntegral (hχ : LipschitzWith C χ) {x : RealFiltration L} {b a : ℝ} (le : b ≤ a)
    (ge : const b ≤ x) (le' : x ≤ const a) :
    x.lovasz χ = b * (χ ⊤ - χ ⊥) + ∫ t in b..a, (χ (x.step t) - χ ⊥) := by
  have e : (const b : RealFiltration L).lovasz χ = b * (χ ⊤ - χ ⊥) := by
    rw [const, lovasz_translate (integrable_layerCakeIntegrand _ hχ), lovasz_zero, zero_add]
  rw [← e, ← sub_eq_iff_eq_add', lovasz_sub_lovasz _ _ hχ, intervalIntegral.integral_of_le le,
    ← integral_indicator measurableSet_Ioc]
  congr with t
  have := const_le_iff.1 ge t; have := le_const_iff.1 le' t
  simp only [Set.indicator_apply, mem_Ioc, step_const]
  grind

theorem truncate_eq_self {x : RealFiltration L} {R : ℝ≥0} (h : x.IsBounded R) : x.truncate R = x := by
  rw [truncate, inf_eq_left.2 (show x ≤ const R from h.2), sup_eq_left.2 (show const (-R) ≤ x from h.1)]

theorem const_mono {a b : ℝ} (h : a ≤ b) : (const a : RealFiltration L) ≤ const b :=
  translate_le_translate le_rfl h

theorem isBounded_const (c : ℝ) : (const c : RealFiltration L).IsBounded |c| :=
  ⟨const_mono (neg_abs_le c), const_mono (le_abs_self c)⟩

theorem isBounded_zero : (0 : RealFiltration L).IsBounded 0 := isInterleaved_self _ le_rfl

theorem isBounded_indicator (S : L) : (RealFiltration.indicator S).IsBounded 1 :=
  ⟨const_le_iff.2 fun a h => by grind [step_indicator], le_const_iff.2 fun a h => by grind [step_indicator]⟩

variable {x y} {R R' : ℝ}

theorem isBounded_translate (h : x.IsBounded R) (c : ℝ) : (x.translate c).IsBounded (R + |c|) :=
  ⟨const_le_iff.2 fun a ha => h.top _ (by linarith [neg_abs_le c]),
    le_const_iff.2 fun a ha => h.bot _ (by linarith [le_abs_self c])⟩

theorem isBounded_inf (hx : x.IsBounded R) (hy : y.IsBounded R') : (x ⊓ y).IsBounded (max R R') :=
  ⟨le_inf (hx.mono (le_max_left ..)).1 (hy.mono (le_max_right ..)).1,
    inf_le_left.trans (hx.mono (le_max_left ..)).2⟩

theorem isBounded_sup (hx : x.IsBounded R) (hy : y.IsBounded R') : (x ⊔ y).IsBounded (max R R') :=
  ⟨(hx.mono (le_max_left ..)).1.trans le_sup_left,
    sup_le (hx.mono (le_max_left ..)).2 (hy.mono (le_max_right ..)).2⟩

end Filtration

section Busemann

open EuclideanCone

variable {X : Type*} [CatZeroCone X] {ν : ℝ} (P : BusemannPairing X ν) (x y u : X)

theorem pair_self : P.pair x x = ν * ‖x‖ ^ 2 := by
  have := P.inner_le x x
  rw [inner_self] at this
  linarith [le_of_abs_le (P.abs_pair_le x x)]

theorem pair_swap (t : ℝ≥0) : t * P.pair x y - ν * (t ^ 2 * ‖x‖ ^ 2 / 2) ≤ P.pair y (t • x) := by
  have := P.four_points 0 y (t • x) y
  rw [P.zero_left, P.zero_left, pair_self, P.smul_left, dist_comm, ← norm_def, EuclideanCone.norm_smul] at this
  linarith

theorem le_pair_coneAdd {x u : X} {ε : ℝ} (le : P.pair u x ≤ ν * ⟪u, x⟫ + ε) (y : X) :
    P.pair y x + ν * ⟪y, u⟫ - ‖y‖ * √(ν * (2 * ε)) ≤ P.pair y (x ∔ u) := by
  have hν := P.weight_nonneg
  have hε : 0 ≤ 2 * ε := by linarith [P.inner_le u x]
  have := Real.le_mul_of_forall_two_mul_le_sq_add_sq (a := ‖y‖ * √ν) (b := √(2 * ε))
    (c := P.pair y x + ν * ⟪y, u⟫ - P.pair y (x ∔ u))
    (mul_nonneg (EuclideanCone.norm_nonneg y) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _) fun t => by
      have h₁ := P.two_directions u (t • y) (x ∔ u) x
      have h₂ := P.defect_le_dist_sq (x ∔ u) x
      have h₃ := P.inner_le u (u ∔ x)
      rw [inner_self_coneAdd, coneAdd_comm] at h₃
      rw [dist_comm, dist_self_coneAdd] at h₂
      rw [P.smul_left, P.smul_left, dist_sq_eq, EuclideanCone.norm_smul, EuclideanCone.inner_smul_right,
        EuclideanCone.inner_comm u] at h₁
      rw [mul_pow, mul_pow, Real.sq_sqrt hν, Real.sq_sqrt hε]
      linarith
  rw [Real.sqrt_mul hν]
  linarith

end Busemann

end FontaineMazurTheory.Pairing

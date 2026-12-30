import Gln.Reciprocity.FontaineMazur.Gaussian.Residue
import Gln.Reciprocity.FontaineMazur.WeilPairing.QuadraticForm

noncomputable section

open Filter Topology NumberField Discrete CatZeroCone EuclideanCone ModP DigitProfile FiltrationCone
  LatticeBox HeightUpperBound FontaineMazurTheory.Weil
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Gaussian

variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F} {D : ℝ → ℝ} {V : Vec}
  {z n a b r : ℝ} {K k : ℕ}

def level (n : ℝ) (K k : ℕ) : ℝ := (k + 1 / 2) * (n / K)

theorem level_mem (hn : 0 ≤ n) (mem : k ∈ Finset.range K) : level n K k ∈ Set.Icc 0 n := by
  have le : (k : ℝ) + 1 ≤ K := mod_cast Finset.mem_range.1 mem
  rw [level]
  refine ⟨by positivity, ?_⟩
  rw [← mul_div_assoc, div_le_iff₀ (lt_of_lt_of_le (by positivity) le)]
  nlinarith

theorem level_reflect (mem : k ∈ Finset.range K) : level n K (K - 1 - k) = n - level n K k := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_lt (Finset.mem_range.1 mem)
  simp [level]
  field_simp
  ring

theorem abs_sum_levels_sub_le {δ j : ℝ} (hδ : 0 ≤ δ) (pos : 0 < j) (K : ℕ) :
    |δ * (∑ k ∈ Finset.range K, if j ≤ (k + 1 / 2) * δ then 1 else 0) - max (K * δ - j) 0| ≤ δ := by
  suffices ∀ S, S = δ * (∑ k ∈ Finset.range K, if j ≤ (k + 1 / 2) * δ then 1 else 0) →
      K * δ - δ / 2 < j ∧ S = 0 ∨ j ≤ K * δ - δ / 2 ∧ |S - (K * δ - j)| ≤ δ / 2 by
    have := this _ rfl
    grind
  induction K with
  | zero => exact fun S h => .inl ⟨by simp; linarith, by simpa using h⟩
  | succ K ih =>
    replace ih := ih _ rfl
    rw [Finset.sum_range_succ, mul_add]
    generalize δ * (∑ k ∈ Finset.range K, if j ≤ (k + 1 / 2) * δ then 1 else 0) = S at ih ⊢
    simp only [Nat.cast_succ, add_mul, mul_ite, mul_one, mul_zero]
    generalize K * δ = t at ih ⊢
    grind

structure Levels (z : ℝ) (D : ℝ → ℝ) (n a b : ℝ) : Prop where
  fits : Fits z (D + n • block a b)
  isStep : IsStep D
  nonneg : 0 ≤ D
  zero_le : 0 ≤ n
  off : ∀ u, a < u ∧ u ≤ b → D u = 0

theorem Fits.levels (h : Fits z (n • block a b)) (hn : 0 ≤ n) : Levels z 0 n a b :=
  ⟨by rwa [zero_add], .zero, le_rfl, hn, fun _ _ => rfl⟩

theorem zeta_count_zero_add_stairs : zeta X V (n • count 0 + stairs n a b) = zeta X V (stairs n a b) := by
  unfold zeta
  congr 1 with i
  have pos := i.N_pos
  have (j : ℕ) : ¬(j + 1 : ℝ) / i.N ≤ 0 := not_le.2 (by positivity)
  simp [atDigits, count, this]

namespace Levels

variable (h : Levels z D n a b)
include h

theorem fits_level (hr : r ∈ Set.Icc 0 n) : Fits z (D + r • block a b) :=
  h.fits.mono (h.isStep.add ((IsStep.block a b).smul r))
    (add_nonneg h.nonneg (smul_nonneg hr.1 (block_nonneg a b)))
    (add_le_add le_rfl (smul_le_smul_of_nonneg_right hr.2 (block_nonneg a b)))

theorem under_level (hr : r ∈ Set.Icc 0 n) : Under (D + n • block a b) (count (D + r • block a b)) :=
  (under_count (h.fits_level hr).isStep).mono h.fits.isStep
    (add_le_add le_rfl (smul_le_smul_of_nonneg_right hr.2 (block_nonneg a b)))

theorem under : Under (D + n • block a b) (n • count D + stairs n a b) :=
  .add (by simpa using (h.under_level ⟨le_rfl, h.zero_le⟩).smul h.zero_le)
    ((under_stairs n a b).mono h.fits.isStep (le_add_of_nonneg_left h.nonneg))

theorem tendsto (hV : HasSize z V) : Tendsto (fun K : ℕ => (n / K).toNNReal •
    zeta X V (∑ k ∈ Finset.range K, count (D + level n K k • block a b))) atTop
      (𝓝 (zeta X V (n • count D + stairs n a b))) := by
  have hδ (K : ℕ) : 0 ≤ n / K := div_nonneg h.zero_le K.cast_nonneg
  have sum (K) := Under.sum (S := Finset.range K) h.fits.isStep fun k mem =>
    h.under_level (level_mem h.zero_le mem)
  simp only [← (sum _).zeta_smul, Real.coe_toNNReal _ (hδ _)]
  refine hV.tendsto_zeta h.fits h.under (tendsto_const_div_atTop_nhds_zero_nat n)
    ((eventually_ne_atTop 0).mono fun K ne => ⟨(sum K).smul (hδ K), fun j pos u => ?_⟩)
  simp only [Pi.smul_apply, Pi.add_apply, Finset.sum_apply, count, stairs, block_apply, smul_eq_mul]
  by_cases mem : a < u ∧ u ≤ b
  · have := abs_sum_levels_sub_le (hδ K) pos K
    rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 ne)] at this
    simpa [mem, h.off u mem, pos.not_ge, level] using this
  · simp [mem, ne, hδ]

end Levels

theorem HasSize.heightAtMost_sum (hV : HasSize z V) (hD : Fits z D) {ι : Type*} {S : Finset ι}
    {a : ι → ℝ → ℝ → ℝ} {h : ι → ℝ} (ha : ∀ k ∈ S, Under D (a k))
    (le : ∀ k ∈ S, HeightAtMost (zeta X V (a k)) (h k)) :
    HeightAtMost (zeta X V (∑ k ∈ S, a k)) (∑ k ∈ S, h k) := by
  induction S using Finset.cons_induction with
  | empty => simpa using HeightAtMost.zero
  | cons k S new ih =>
    rw [Finset.forall_mem_cons] at ha le
    rw [Finset.sum_cons, Finset.sum_cons, hV.zeta_add hD ha.1 (.sum hD.isStep ha.2)]
    exact le.1.coneAdd (ih ha.2 le.2)

theorem SharpHeights.heightAtMost_levels (sharp : SharpHeights X) (hV : HasSize 1 V)
    (h : Levels 1 D n a b) {α β γ : ℝ} (hγ : 0 ≤ γ)
    (le : ∀ r ∈ Set.Icc 0 n, (1 - deg (D + r • block a b)) * wt (D + r • block a b) +
      Q (D + r • block a b) ≤ α + β * r + γ * r ^ 2) :
    HeightAtMost (zeta X V (n • count D + stairs n a b)) (α * n + β * n ^ 2 / 2 + γ * n ^ 3 / 3) := by
  refine .of_near ⟨_, h.under.rep X V, fun _ => inferInstance⟩ fun ε pos => ?_
  obtain ⟨K, near, ne⟩ := ((Metric.tendsto_nhds.1 (h.tendsto (X := X) hV) ε pos).and
    (eventually_ne_atTop 0)).exists
  have mem (k) := level_mem (K := K) (k := k) h.zero_le
  have hδ : 0 ≤ n / K := div_nonneg h.zero_le K.cast_nonneg
  have sum {δ : ℝ} (hδ : 0 ≤ δ) (K : ℕ) :
      δ * ∑ k ∈ Finset.range K, (α + β * ((k + 1 / 2) * δ) + γ * ((k + 1 / 2) * δ) ^ 2) ≤
        α * (K * δ) + β * (K * δ) ^ 2 / 2 + γ * (K * δ) ^ 3 / 3 := by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ]
      linear_combination ih + 1 / 12 * mul_nonneg hγ (pow_nonneg hδ 3)
  refine ⟨_, near, ((hV.heightAtMost_sum h.fits (fun k hk => h.under_level (mem k hk)) fun k hk =>
    (sharp.heightAtMost_count hV (h.fits_level (mem k hk))).mono (le _ (mem k hk))).smul _).mono ?_⟩
  rw [Real.coe_toNNReal _ hδ]
  refine (sum hδ K).trans ?_
  rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 ne)]
  linarith

theorem SharpHeights.heightAtMost_stairs (sharp : SharpHeights X) (hV : HasSize 1 V) (hn : 0 ≤ n)
    (fits : Fits 1 (n • block a b)) :
    HeightAtMost (zeta X V (stairs n a b)) (n ^ 2 / 2 * wt (block a b) + n ^ 3 / 3 * Q (block a b)) := by
  rw [← zeta_count_zero_add_stairs]
  refine (sharp.heightAtMost_levels hV (fits.levels hn) (α := 0) (β := wt (block a b))
    (Q_nonneg (block a b)) fun r _ => ?_).mono (le_of_eq (by ring))
  rw [zero_add, deg_smul, wt_smul, Q_smul]
  linear_combination r ^ 2 * mul_nonneg (deg_nonneg (block_nonneg a b)) (wt_nonneg (block_nonneg a b))

end FontaineMazurTheory.Gaussian

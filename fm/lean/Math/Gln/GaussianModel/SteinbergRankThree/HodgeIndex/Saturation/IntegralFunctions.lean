import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Saturation.Petridis
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Volume.BogomolovHulls
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Volume.Powers.UniqueMultiplicity

noncomputable section

namespace SteinbergRankThree.Hodge.Family
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Variety Ω} {𝓕 : Family V} {B L M Z : ℕ → Sys Ω} {t : ℝ}

theorem vol_le_of_cancel (b : 𝓕.Rational B) (l : 𝓕.Rational L) (z : 𝓕.Rational Z) (m : 𝓕.Rational M)
    (h : ∀ M, 𝓕.Rational M → 𝓕.vol (B * M * Z) ≤ 𝓕.vol (L * M * Z)) : 𝓕.vol (B * M) ≤ 𝓕.vol (L * M) := by
  have key (j : ℕ) : ∀ M, 𝓕.Rational M → 𝓕.vol (B ^ j * M * Z) ≤ 𝓕.vol (L ^ j * M * Z) := by
    induction j with
    | zero => simp
    | succ j ih =>
      intro M m
      rw [pow_succ' B, pow_succ L, mul_assoc B, mul_assoc _ L]
      exact (h _ ((b.pow j).mul m)).trans (mul_left_comm (B ^ j) L M ▸ ih _ (l.mul m))
  refine le_of_tendsto_of_tendsto' (tendsto_vol (b.mul m) z) (tendsto_vol (l.mul m) z) fun j => ?_
  rw [mul_pow, mul_pow]
  exact div_le_div_of_nonneg_right (key j _ (m.pow j)) (by positivity)

variable (h : ∀ θ > 0, ∀ᶠ n in 𝓕.𝒰, Saturation.Integral V.const t θ (Z n) (L n) (B n)) (t0 : 0 < t)
include h t0

omit [Complete Ω] in
theorem hullAt_le_of_integral {η Λ : ℝ} (cov : 𝓕.Covers B L) (b : 𝓕.Over B) (l : 𝓕.Over L) (z : 𝓕.Over Z) (m : 𝓕.Over M) (w : 0 < η) (p : 0 ≤ Λ) (j : ℕ) :
    𝓕.hullAt ((B * M * Z) ^ j) η (t ^ j * Λ) ≤ 𝓕.hullAt ((L * M * Z) ^ j) η (t ^ j * Λ) + j * t ^ j * 𝓕.hullAt ((B * M) ^ j) η Λ := by
  have p' : 0 ≤ t ^ j * Λ := by positivity
  have lim (a b : ℝ) : Tendsto (fun ε => a + ε + j * t ^ j * (b + ε + 2 * j * Λ * ε)) (𝓝[>] 0) (𝓝 (a + j * t ^ j * b)) :=
    (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto (lim ..) (eventually_nhdsWithin_of_forall fun ε (e : 0 < ε) => hullAt_le_of_eventually (((b.mul m).mul z).pow j).sourced w p' ?_)
  filter_upwards [h ε e, cov ε e, b, l, m, eventually_term_lt (((l.mul m).mul z).pow j).sourced w p' (lt_add_of_pos_right _ e),
    eventually_term_lt ((b.mul m).pow j).sourced w p (lt_add_of_pos_right _ e)] with n h cov b l m x y
  filter_upwards [x, y, 𝓕.pad_over w n] with q x y ⟨o, pos⟩
  replace pos := mul_pos pos (𝓕.sq_unit_pos n)
  have := h.pow cov e.le t0.le l.top b.top (o.mul (m.pow j)).top (mul_nonneg pos.le p) j j
  grw [← x, ← y]
  simp only [term, Pi.pow_apply, Pi.mul_apply, mul_pow]
  generalize q.2 * 𝓕.unit n ^ 2 = κ at pos this ⊢
  simp only [mul_assoc, mul_left_comm q.1, mul_left_comm κ (t ^ j)] at this ⊢
  grw [this]
  generalize t ^ j * (κ * Λ) = Λ'
  field_simp; linarith

theorem vol_le_of_integral (t1 : t < 1) (cov : 𝓕.Covers B L) (b : 𝓕.Rational B) (l : 𝓕.Rational L) (z : 𝓕.Rational Z) : 𝓕.vol B ≤ 𝓕.vol L := by
  rw [← mul_one B, ← mul_one L]
  refine vol_le_of_cancel b l z .one fun M m => not_lt.1 fun lt => ?_
  have b' := (b.mul m).mul z
  have l' := (l.mul m).mul z
  have v0 := vol_nonneg b'
  obtain ⟨c, c₁, c₂⟩ := exists_between lt
  obtain ⟨d, d₁, d₂⟩ := exists_between c₂
  obtain ⟨η, few, w⟩ := ((Power.eventually_hullAt_pow_le l' v0 (Power.vol_eq_low l' ▸ c₁)).and (Ioc_mem_nhdsGT one_pos)).exists
  have many := Power.eventually_le_hullAt_pow b'.over w.1 v0 (lt_min (Power.vol_eq_low b' ▸ d₂) d₂)
  generalize 𝓕.vol (B * M * Z) = Λ at v0 few many
  obtain ⟨C, bound⟩ := (b.mul m).hullAt_le
  obtain ⟨s, s0, rfl⟩ : ∃ s > 0, s ^ 2 = t := ⟨_, Real.sqrt_pos.2 t0, Real.sq_sqrt t0.le⟩
  have small := ((tendsto_self_mul_const_pow_of_lt_one s0.le (by nlinarith only [t1])).const_mul (C * √Λ)).eventually_lt_const (u := d - c) (by simpa)
  obtain ⟨j, p, few, many, bound, small⟩ := ((eventually_gt_atTop 0).and (few.and (many.and (bound.and small)))).exists
  have q : 0 ≤ Λ * (j / s ^ j) ^ 2 := by positivity
  have key := hullAt_le_of_integral h t0 cov b.over l.over z.over m.over (mul_pos w.1 (Nat.cast_pos.2 p)) q j
  grw [bound η w _ q, show (s ^ 2) ^ j * (Λ * (j / s ^ j) ^ 2) = Λ * j ^ 2 by field_simp; ring, Real.sqrt_mul v0, Real.sqrt_sq (by positivity),
    show j * (s ^ 2) ^ j * (C * j * (√Λ * (j / s ^ j))) = C * √Λ * (j * s ^ j) * j ^ 2 by field_simp; ring] at key
  have pos : (0 : ℝ) < j ^ 2 := by positivity
  linarith [(div_le_iff₀ pos).1 few, (le_div_iff₀ pos).1 many, mul_lt_mul_of_pos_right small pos]

end SteinbergRankThree.Hodge.Family

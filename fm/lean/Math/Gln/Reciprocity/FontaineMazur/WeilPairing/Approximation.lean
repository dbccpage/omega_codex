import Gln.Reciprocity.FontaineMazur.WeilPairing.QuadraticForm
import Gln.Reciprocity.FontaineMazur.WeilPairing.StepFunctions
import Gln.Reciprocity.FontaineMazur.WeilPairing.SmoothFunctions.Plateau

open MeasureTheory Real Set Filter Topology

namespace FontaineMazurTheory.Weil

variable {D : ℝ → ℝ} {ι : Type*} {l : Filter ι}

theorem Converges.exists_diagonal [l.NeBot] {F : ι → ℝ → ℝ} (hF : Converges F l D) (P : (ℝ → ℝ) → Prop)
    (h : ∀ i, ∃ G : ℕ → ℝ → ℝ, (∀ n, P (G n)) ∧ Converges G atTop (F i)) :
    ∃ G : ℕ → ℝ → ℝ, (∀ n, P (G n)) ∧ Converges G atTop D := by
  have near (ε : ℝ) (hε : 0 < ε) : ∃ E, P E ∧ Regular E ∧ weilNorm (E - D) ≤ ε := by
    obtain ⟨i, hi⟩ := (hF.3.eventually_le_const (half_pos hε)).exists
    obtain ⟨G, hP, hG⟩ := h i
    obtain ⟨n, reg, hn⟩ := (hG.1.and (hG.3.eventually_le_const (half_pos hε))).exists
    exact ⟨G n, hP n, reg, by linarith [weilNorm_sub_le reg hG.2 hF.2]⟩
  choose G hP reg le using fun n : ℕ => near (1 / (n + 1)) (by positivity)
  exact ⟨G, hP, .of_forall reg, hF.2,
    squeeze_zero (fun _ => weilNorm_nonneg _) le tendsto_one_div_add_atTop_nhds_zero_nat⟩

theorem converges_plateau_block [l.IsCountablyGenerated] {w x y : ι → ℝ} {a b : ℝ} (pos : ∀ i, 0 < w i)
    (le : ∀ i, x i ≤ y i) (hw : Tendsto w l (𝓝 0)) (hx : Tendsto x l (𝓝 a)) (hy : Tendsto y l (𝓝 b)) :
    Converges (fun i => plateau (w i) (x i) (y i)) l (block a b) := by
  have hx' := add_zero a ▸ hx.add hw
  have hy' := add_zero b ▸ hy.add hw
  refine .of_ae (C := 2 * exp (3 / 2 * (|a| + |b| + 1)) * 2) ?_ (.block a b) ?_
  · filter_upwards [hx.eventually_const_le (sub_one_lt a), hy'.eventually_le_const (lt_add_one b)] with i ha hb
    refine .of_variationLE (variationLE_plateau (pos i) ..) (by positivity) fun u hu => ?_
    rcases le_total u 0 with h | h
    · exact plateau_of_le (pos i) (le i) (by grind)
    · exact plateau_of_ge (pos i) (le i) (by grind)
  filter_upwards [volume.ae_ne a, volume.ae_ne b] with u ha hb
  refine tendsto_nhds_of_eventually_eq ?_
  rcases ha.lt_or_gt with ha | ha
  · filter_upwards [hx.eventually_const_le ha] with i hi
    simp [plateau_of_le (pos i) (le i) hi, block_apply, ha.not_gt]
  rcases hb.lt_or_gt with hb | hb
  · filter_upwards [hx'.eventually_le_const ha, hy.eventually_const_le hb] with i h h'
    simp [plateau_eq_one (pos i) h h', block_apply, ha, hb.le]
  · filter_upwards [hy'.eventually_le_const hb] with i hi
    simp [plateau_of_ge (pos i) (le i) hi, block_apply, hb.not_ge]

private theorem step_aux (hD : Regular D) (h0 : 0 ≤ D) (hs : HasCompactSupport D) {s : ℝ} (sign : s = 1 ∨ s = -1) :
    ∃ F : ℕ → ℝ → ℝ, (∀ n, IsStep (F n) ∧ 0 ≤ F n ∧ ∀ u, s * D u ≤ s * F n u) ∧ Converges F atTop D := by
  obtain ⟨A, var⟩ := hD.exists_variationLE hs
  obtain ⟨R, hR, out⟩ := exists_eq_zero_of_hasCompactSupport hs
  obtain ⟨M, hM⟩ := hD.exists_abs_le
  obtain ⟨V, hV, dom⟩ := id var
  have mV : Monotone V := fun u v h => sub_nonneg.1 ((abs_nonneg _).trans (dom u v h))
  obtain ⟨h, -, hh, lim⟩ := exists_seq_strictAnti_tendsto' (zero_lt_one' ℝ)
  obtain ⟨r, hr⟩ : ∃ r : ℕ → ℝ → ℝ, ∀ n u, r n u = ⌈u / h n⌉ * h n := ⟨_, fun _ _ => rfl⟩
  have mr (n) : Monotone (r n) := fun u v _ => by have := (hh n).1; rw [hr, hr]; gcongr
  have r₁ (n u) : u ≤ r n u := hr n u ▸ (div_le_iff₀ (hh n).1).1 (Int.le_ceil _)
  have r₂ (n u) : r n u - h n ≤ u := by
    rw [hr, ← sub_one_mul, ← le_div_iff₀ (hh n).1]; linarith [Int.ceil_lt_add_one (u / h n)]
  let G (n : ℕ) (v : ℝ) := block (-R) (R + 1) v * max 0 (D v + s * (V v - V (v - h n)))
  have zero (n u) (hu : R + 1 < |u|) : G n (r n u) = 0 := by
    refine mul_eq_zero_of_left ((block_apply ..).trans (if_neg fun k => hu.not_ge (abs_le.2 ⟨?_, ?_⟩))) _ <;>
      linarith [r₁ n u, r₂ n u, (hh n).2, k.1, k.2]
  have near (n u) : s * D u ≤ s * G n (r n u) ∧ |G n (r n u) - D u| ≤ 2 * (V (r n u) - V (r n u - h n)) := by
    have h1 := dom _ _ (r₁ n u); have h2 := mV (r₂ n u); have h3 : 0 ≤ D u := h0 u
    simp only [G, block_apply]
    split_ifs with k
    · clear * - h1 h2 h3 sign
      rcases sign with rfl | rfl <;> grind
    · rw [out u (not_lt.1 fun hu => k ⟨by linarith [r₁ n u, neg_abs_le u], by
        linarith [r₂ n u, (hh n).2, le_abs_self u]⟩)]
      simpa using h2.trans (mV (r₁ n u))
  obtain ⟨B, hB⟩ : ∃ B, ∀ n, VariationLE B (G n) := by
    have vV := VariationLE.of_monotone mV hV
    have bound (n v) : |max 0 (D v + s * (V v - V (v - h n)))| ≤ M + A := by
      have h1 := hM v; have h2 := hV v; have h3 := hV (v - h n)
      clear * - h1 h2 h3 sign
      rcases sign with rfl | rfl <;> grind
    exact ⟨_, fun n => (VariationLE.block ..).mul ((VariationLE.const 0).max (var.add ((vV.sub
      (vV.comp_monotone fun _ _ k => sub_le_sub_right k (h n))).const_mul s))) (a := 1)
      (fun v => by rw [block_apply]; split_ifs <;> simp) (bound n)⟩
  refine ⟨fun n u => G n (r n u), fun n => ⟨.of_grid (hh n).1 (hasCompactSupport_of_eq_zero (zero n))
    fun u v e => by simp only [hr, e], fun u => mul_nonneg (block_nonneg _ _ _) (le_max_left ..), fun u => (near n u).1⟩,
    .of_ae (.of_forall fun n => .of_variationLE ((hB n).comp_monotone (mr n)) (by positivity) (zero n)) hD ?_⟩
  filter_upwards [show ∀ᵐ u, ContinuousAt V u from mV.countable_not_continuousAt.measure_zero _] with u hu
  have t₁ : Tendsto (r · u) atTop (𝓝 u) := tendsto_sub_nhds_zero_iff.1
    (squeeze_zero (fun n => sub_nonneg.2 (r₁ n u)) (fun n => by linarith [r₂ n u]) lim)
  have t₂ : Tendsto (fun n => r n u - h n) atTop (𝓝 u) := by simpa using t₁.sub lim
  refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm (fun n => (near n u).2) ?_)
  simpa using ((hu.tendsto.comp t₁).sub (hu.tendsto.comp t₂)).const_mul 2

private theorem test_aux (hD : IsStep D) (h0 : 0 ≤ D) {s : ℝ} (sign : s = 1 ∨ s = -1) :
    ∃ F : ℕ → ℝ → ℝ, (∀ n, IsTest (F n) ∧ 0 ≤ F n ∧ ∀ u, s * D u ≤ s * F n u) ∧ Converges F atTop D := by
  let P (D : ℝ → ℝ) :=
    ∃ F : ℕ → ℝ → ℝ, (∀ n, IsTest (F n) ∧ 0 ≤ F n ∧ ∀ u, s * D u ≤ s * F n u) ∧ Converges F atTop D
  refine hD.induction_cells (P := P) ⟨_, fun _ => ⟨.zero, le_rfl, fun _ => le_rfl⟩, .const .zero⟩ ?_
  rintro E a b - hab - ⟨F, hF, cF⟩
  obtain ⟨G, hG, cG⟩ : P (block a b) := by
    obtain ⟨w, -, hw, lim⟩ := exists_seq_strictAnti_tendsto' (sub_pos.2 hab)
    have pos (n) := (hw n).1
    rcases sign with rfl | rfl
    · have le (n) : a - w n ≤ b := by linarith [pos n]
      exact ⟨_, fun n => ⟨isTest_plateau (pos n) .., plateau_nonneg (pos n) (le n),
        fun u => by simpa using block_le_plateau (pos n) (le n) u⟩,
        converges_plateau_block pos le lim (by simpa using lim.const_sub a) tendsto_const_nhds⟩
    · have le (n) : a ≤ b - w n := by linarith [(hw n).2]
      exact ⟨_, fun n => ⟨isTest_plateau (pos n) .., plateau_nonneg (pos n) (le n),
        fun u => by simpa using plateau_le_block (pos n) (le n) u⟩,
        converges_plateau_block pos le lim tendsto_const_nhds (by simpa using lim.const_sub b)⟩
  refine ⟨fun n => F n + D b • G n, fun n => ⟨(hF n).1.add ((hG n).1.smul _),
    add_nonneg (hF n).2.1 (smul_nonneg (h0 b) (hG n).2.1), fun u => ?_⟩, cF.add (cG.smul tendsto_const_nhds)⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith [(hF n).2.2 u, mul_le_mul_of_nonneg_left ((hG n).2.2 u) (h0 b)]

theorem Regular.exists_step_below (hD : Regular D) (h0 : 0 ≤ D) :
    ∃ F : ℕ → ℝ → ℝ, (∀ n, IsStep (F n) ∧ 0 ≤ F n ∧ F n ≤ D) ∧ Converges F atTop D := by
  refine hD.converges_indicator_Ioc.exists_diagonal (fun F => IsStep F ∧ 0 ≤ F ∧ F ≤ D) fun R => ?_
  obtain ⟨F, hF, c⟩ := step_aux (hD.indicator (s := Ioc (-R) R) ordConnected_Ioc)
    (indicator_nonneg fun u _ => h0 u)
    (hasCompactSupport_of_eq_zero (R := R) fun u hu => indicator_of_notMem (by grind) _) (.inr rfl)
  exact ⟨F, fun n => ⟨(hF n).1, (hF n).2.1, fun u => by
    linarith [(hF n).2.2 u, indicator_le_self' (s := Ioc (-R) R) (fun u _ => h0 u) u]⟩, c⟩

theorem Regular.exists_test_below (hD : Regular D) (h0 : 0 ≤ D) :
    ∃ F : ℕ → ℝ → ℝ, (∀ n, IsTest (F n) ∧ 0 ≤ F n ∧ F n ≤ D) ∧ Converges F atTop D := by
  obtain ⟨E, hE, cE⟩ := hD.exists_step_below h0
  refine cE.exists_diagonal (fun F => IsTest F ∧ 0 ≤ F ∧ F ≤ D) fun i => ?_
  obtain ⟨F, hF, c⟩ := test_aux (hE i).1 (hE i).2.1 (.inr rfl)
  exact ⟨F, fun n => ⟨(hF n).1, (hF n).2.1, fun u => by linarith [(hF n).2.2 u, (hE i).2.2 u]⟩, c⟩

theorem Regular.exists_step_above (hD : Regular D) (h0 : 0 ≤ D) (hs : HasCompactSupport D) :
    ∃ F : ℕ → ℝ → ℝ, (∀ n, IsStep (F n) ∧ D ≤ F n) ∧ Converges F atTop D := by
  obtain ⟨F, hF, c⟩ := step_aux hD h0 hs (.inl rfl)
  exact ⟨F, fun n => ⟨(hF n).1, fun u => by linarith [(hF n).2.2 u]⟩, c⟩

theorem Regular.exists_test_above (hD : Regular D) (h0 : 0 ≤ D) (hs : HasCompactSupport D) :
    ∃ F : ℕ → ℝ → ℝ, (∀ n, IsTest (F n) ∧ D ≤ F n) ∧ Converges F atTop D := by
  obtain ⟨E, hE, cE⟩ := hD.exists_step_above h0 hs
  refine cE.exists_diagonal (fun F => IsTest F ∧ D ≤ F) fun i => ?_
  obtain ⟨F, hF, c⟩ := test_aux (hE i).1 (h0.trans (hE i).2) (.inl rfl)
  exact ⟨F, fun n => ⟨(hF n).1, fun u => by linarith [(hF n).2.2 u, (hE i).2 u]⟩, c⟩

end FontaineMazurTheory.Weil

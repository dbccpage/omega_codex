import Gln.Reciprocity.FontaineMazur.Automorphy.Eisenstein.MeasurablePairing
import Gln.Reciprocity.FontaineMazur.Automorphy.Eisenstein.TrivialBound
import Gln.Reciprocity.FontaineMazur.Automorphy.WhittakerFunctions.PolynomialSizeVector
import Gln.Reciprocity.FontaineMazur.Automorphy.WhittakerFunctions.Truncation
import Gln.Reciprocity.FontaineMazur.Automorphy.CuspForms.RankinSelbergBounds

noncomputable section

open Filter Topology MeasureTheory FontaineMazurTheory.Automorphy.Hecke
open Real (log exp)
open AutomorphicRepresentationsGL (dK)
open scoped ContDiff

namespace FontaineMazurTheory.Automorphy

variable {K : Type} [Field K] [NumberField K] {n k l k' P m : ℕ} {a : Place K → Fin n → ℂ} {θ : ℝ}

namespace Eisenstein

structure IsGood (P m : ℕ) (β : Place K → Fin n → ℂ) (φ : G K n → ℂ) : Prop where
  form : IsForm P β φ
  osc : HasOscillation P (m + 1) P φ
  one : whittaker φ 1 = 1
  moderate : IsModerate P β
  ne_zero : ∀ v, ¬Divides v P → ∀ i, β v i ≠ 0

theorem IsGood.isVector {β : Place K → Fin n → ℂ} {φ} (h : IsGood P m β φ) : IsVector (P ^ 4) β φ :=
  have d := dvd_pow_self P four_ne_zero
  ⟨h.form.of_dvd d, ⟨_, h.osc.norm_le⟩, fun _ a b => h.osc.level m.succ_pos (a.of_dvd d) (displacement_eq_zero.2 b),
    fun v hv => h.ne_zero v (mt (divides_of_dvd · d) hv)⟩

variable (K n) in
private theorem close_bounds : ∀ᶠ P : ℕ in divisible, ∀ g : G K n, Close (P ^ 4) g →
    |degree g| ≤ (P : ℝ)⁻¹ ∧ ∀ {m β φ}, IsGood P m β φ → ‖whittaker φ g - 1‖ ≤ 1 / 20 := by
  filter_upwards [divisible_le_atTop (eventually_abs_degree_near_le K n one_pos), eventually_ge_nat 20] with P deg hP g hg
  have hP' : (20 : ℝ) ≤ P := mod_cast hP
  have mem := Close.mem_near (M := P ^ 3) (N := P) hg hP
  have mem' := near_anti (dvd_pow_self P three_ne_zero) (by positivity) mem
  have small : P * displacement g * P ≤ 1 / 20 := by
    have : P * (P * displacement g * P) ≤ 1 := by have := mem.2; push_cast at this; linarith
    nlinarith
  refine ⟨(deg g mem').trans (by rw [← one_div, le_div_iff₀ (by positivity)]; linarith), fun h => ?_⟩
  simpa [h.one] using ((h.osc.whittaker h.form.continuous).norm_sub_le (Nat.succ_pos _) mem' 1).trans small

private theorem near_one_mul {z w : ℂ} {x y : ℝ} (hz : ‖z - 1‖ ≤ x) (hw : ‖w - 1‖ ≤ y) : ‖z * w - 1‖ ≤ x + y + x * y :=
  (congrArg norm (by ring)).trans_le (norm_add_le_of_le (norm_add_le_of_le hz hw) (norm_mul_le_of_le hz hw))

variable (K k l) in
private theorem positive : ∃ C : ℕ, ∀ᶠ P : ℕ in divisible, ∀ {m β τ} {φ₁ : G K k → ℂ} {φ₂ : G K l → ℂ}, IsGood P m β φ₁ →
    IsGood P m τ φ₂ → ∀ y ∈ near K (k + l) ((P ^ 4) ^ 3), (∀ v, component v y = 1) → ∀ A, IsWeight A →
    (∀ s, ‖s‖ ≤ (P : ℝ)⁻¹ → ‖A s - 1‖ ≤ 1 / 20) → 1 ≤ P ^ C *
      (∫ u in piece k l (P ^ 4) 0, integrand (P ^ 4) (product (whittaker φ₁) (whittaker φ₂) A) y u ∂radicalMeasure K k l).re := by
  obtain ⟨C, vol⟩ := exists_le_measure K k l
  have nhd : ∀ᶠ z : ℂ in 𝓝 1, ‖z - 1‖ ≤ 1 / 20 := (tendsto_norm_sub_self 1).eventually_le_const (by norm_num)
  obtain ⟨r, hr, mod⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
    (((show Continuous (modulus k l) by unfold modulus; fun_prop).tendsto' 0 1 (by simp [modulus])).eventually nhd)
  have char := eventually_close K (k + l) (((continuous_psi.comp continuous_superSum_val).tendsto' 1 1
    (by simp only [Function.comp_apply, superSum_one, AddChar.map_zero_eq_one])).eventually nhd)
  refine ⟨4 * 3 * C + 1, ?_⟩
  filter_upwards [(tendsto_pow_divisible four_ne_zero).eventually ((eventually_isLarge K l).and
    (char.and ((tendsto_pow_divisible three_ne_zero).eventually vol))), close_bounds K k, close_bounds K l, eventually_ge r⁻¹,
    eventually_ge 2] with P ⟨hN, char, vol⟩ c₁ c₂ large two m β τ φ₁ φ₂ h₁ h₂ y hy one A hA flat
  have m₁ := h₁.isVector.isModel
  have m₂ := h₂.isVector.isModel
  rw [pow_succ, pow_mul, pow_mul, ← Nat.cast_pow, ← Nat.cast_pow, mul_assoc]
  refine vol.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  generalize P ^ 4 = N at *
  have le := hN.le
  have hy' := near_anti (dvd_pow_self N three_ne_zero) (by positivity) hy
  have int := (integrable_integrand hN hy' one m₁ m₂ hA).indicator (measurableSet_piece (N := N) (e := 0))
  have compact := isCompact_preimage_shear (isCompact_near (K := K) (n := k + l) (Nat.one_lt_pow three_ne_zero (a := N) (by omega)))
  have h := integral_mono ((integrableOn_const (C := (1 / 2 : ℝ)) compact.measure_ne_top).integrable_indicator compact.measurableSet)
    int.re fun u => by
      by_cases h : u ∈ piece k l N 0 ∧ ∃ m, Lies N (shear u * y) m
      · obtain ⟨hu, m, h⟩ := h
        obtain ⟨a, b, c⟩ := h.close (by omega) hy' (mem_piece_zero.1 hu)
        have deg : ‖degrees m‖ ≤ (P : ℝ)⁻¹ := max_le (c₁ _ b).1 (c₂ _ c).1
        have : ‖product (whittaker φ₁) (whittaker φ₂) A m * psi K (corner u) - 1‖ ≤ 1 / 2 :=
          (near_one_mul (near_one_mul (near_one_mul (mod (mem_closedBall_zero_iff.2 (deg.trans (inv_le_of_inv_le₀ hr large))))
            (flat _ deg)) (near_one_mul ((c₁ _ b).2 h₁) ((c₂ _ c).2 h₂))) (char _ a)).trans (by norm_num)
        replace this := (abs_le.1 ((Complex.abs_re_le_norm _).trans this)).1
        rw [Complex.sub_re, Complex.one_re] at this
        simp only [Set.indicator_of_mem hu, integrand, sec_eq (ofLevel_product m₁.level m₂.level A) h, RCLike.re_to_complex]
        exact Set.indicator_apply_le' (fun _ => by linarith) fun _ => by linarith
      · rw [pow_three'] at hy ⊢
        dsimp only
        rw [Set.indicator_of_notMem fun (hu : u ∈ shear ⁻¹' near K (k + l) (N * N * N)) =>
          h ⟨mem_piece_zero.2 (mem_unitsOff_of_hasLevel hu.1), exists_lies (by omega) (mul_mem_near hu hy (by positivity) (by omega))⟩,
          Set.indicator_apply_eq_zero.2 fun hu => by rw [integrand, sec_eq_zero fun k => h ⟨hu, k⟩, zero_mul], map_zero]
  rw [integral_re int, integral_indicator measurableSet_piece, integral_indicator_const _ compact.measurableSet, smul_eq_mul,
    RCLike.re_to_complex] at h
  exact le_trans (by linarith) (mul_le_mul two h (by positivity) (by positivity))

variable (k l θ) in
structure InRegion (low high : ℝ) (s : ℝ × ℝ) : Prop where
  fst_le : |s.1| ≤ high
  snd_le : |s.2| ≤ high
  le_sum : low ≤ s.1 + s.2
  slope₁ : s.1 / k ≤ 3 / 8 * θ * (s.1 + s.2)
  slope₂ : s.2 / l ≤ 3 / 8 * θ * (s.1 + s.2)

variable (K) in
private theorem decay (hk : 0 < k) : ∃ c : ℕ, ∀ m, ∀ᶠ P : ℕ in divisible, ∀ {β} {φ : G K k → ℂ}, IsGood P m β φ →
    ∀ g μ, degree g / k + c * log P ≤ μ → ¬SlopesLE μ g → ‖φ g‖ ≤ P / P ^ (m + 1) := by
  obtain ⟨c, -, h⟩ := exists_truncation K hk
  refine ⟨c, fun m => (h _ m.succ_pos).mono fun P h β φ good g μ le far => ?_⟩
  obtain ⟨φ', -, -, near, supp⟩ := h φ P good.form.automorphic good.form.cuspidal good.osc
  simpa [not_not.1 fun ne => far ((supp g ne).1.mono le)] using near g

variable (K) in
private theorem size (hk : 0 < k) (hl : 0 < l) (hθ : 0 < θ) : ∃ c₀ : ℕ, ∀ c c' : ℕ, ∃ C : ℕ, ∀ m, ∀ᶠ P : ℕ in divisible,
    ∀ {β τ} {φ₁ : G K k → ℂ} {φ₂ : G K l → ℂ}, IsGood P m β φ₁ → IsGood P m τ φ₂ → ∀ (A : ℝ × ℝ → ℂ) M, (∀ s, ‖A s‖ ≤ M) →
    (∀ s, A s ≠ 0 → InRegion k l θ (c₀ * log P) (c * log P) s) → ∀ g, Tame (c' * log P) g →
    ‖eis (P ^ 4) (product φ₁ φ₂ A) g‖ ≤ P ^ C * M ∧
      (¬SlopesLE (θ / 2 * degree g) g → ‖eis (P ^ 4) (product φ₁ φ₂ A) g‖ ≤ P ^ C * M / P ^ (m + 1)) := by
  obtain ⟨c₁, d₁⟩ := decay K hk
  obtain ⟨c₂, d₂⟩ := decay K hl
  obtain ⟨c₀, hc₀⟩ := exists_nat_ge (8 * (c₁ + c₂ + 3 * dK K) / θ)
  refine ⟨c₀, fun c c' => ?_⟩
  obtain ⟨C, few⟩ := exists_summable_and_norm_eisenstein_le K k l (c + c')
  refine ⟨C + (k + l) * c + 2, fun m => ?_⟩
  filter_upwards [few, d₁ m, d₂ m, eventually_ge_nat (k + l + 2)] with P few d₁ d₂ hP β τ φ₁ φ₂ h₁ h₂ A M le reg g hg
  have two : 2 ≤ P ^ 4 := Nat.one_lt_pow four_ne_zero (by omega)
  have hM := (norm_nonneg _).trans (le 0)
  have L (c : ℕ) : 0 ≤ c * log P := by positivity
  have bound {B : ℝ} (hB : 0 ≤ B) (h : ∀ γ m, Lies (P ^ 4) (rat K γ * g) m → A (degrees m) ≠ 0 → ‖φ₁ m.1 * φ₂ m.2‖ ≤ B) :
      ‖eis (P ^ 4) (product φ₁ φ₂ A) g‖ ≤ P ^ C * (P ^ ((k + l) * c) * M * B) := by
    refine (few _ two _ (fun m ne => (le_of_abs_le (reg _ (weight_ne_zero ne)).snd_le).trans (by gcongr; omega)) g
      (hg.mono (by gcongr; omega))).2 _ fun γ => norm_sec_le (by positivity) fun m lies => ?_
    by_cases ne : A (degrees m) = 0
    · rw [product, ne, mul_zero, zero_mul, norm_zero]; positivity
    refine norm_mul_le_of_le (norm_mul_le_of_le ?_ (le _)) (h γ m lies ne)
    rw [modulus, Complex.norm_of_nonneg (Real.exp_nonneg _)]
    refine exp_le_pow (by omega) ?_
    grw [(abs_le.1 (reg _ ne).fst_le).2, ← (abs_le.1 (reg _ ne).snd_le).1]
    have := L ((k + l) * c); push_cast at this ⊢; linarith
  refine ⟨(bound (B := P * P) (by positivity) fun _ _ _ _ => norm_mul_le_of_le (h₁.osc.norm_le _) (h₂.osc.norm_le _)).trans_eq (by ring),
    fun far => (bound (B := P * (P / P ^ (m + 1))) (by positivity) fun γ x lies ne => ?_).trans_eq (by ring)⟩
  obtain ⟨-, -, low, s₁, s₂⟩ := reg _ ne
  simp only [degrees, ← lies.degree_eq, degree_mul, degree_rat, zero_add] at low s₁ s₂
  have room : 8 * (c₁ + c₂ + 3 * dK K) * log P ≤ θ * degree g := by grw [(div_le_iff₀ hθ).1 hc₀, ← low]; linarith
  by_cases stable : SlopesLE (θ / 2 * degree g - 3 * dK K * log P) x.1
  · exact norm_mul_le_of_le (h₁.osc.norm_le _) (d₂ h₂ _ (θ / 2 * degree g - 3 * dK K * log P) (by linarith [L c₁]) fun h =>
      far ((slopesLE_rat_mul γ).1 ((lies.slopesLE two hP stable h).mono (by linarith))))
  · exact (norm_mul_le_of_le (d₁ h₁ _ _ (by linarith [L c₂]) stable) (h₂.osc.norm_le _)).trans_eq (mul_comm ..)

private theorem key (h : SmallPairing a (k + l) θ) (ha : IsUnitary a) (hk : 0 < k) (hl : 0 < l) (hθ : 0 < θ) :
    ∃ c₀ : ℕ, ∀ c B : ℕ, ∃ m, ∀ᶠ P : ℕ in divisible, ∀ {β τ} {φ₁ : G K k → ℂ} {φ₂ : G K l → ℂ}, IsGood P m β φ₁ → IsGood P m τ φ₂ →
    ∀ (A : ℝ × ℝ → ℂ) M, Continuous A → (∀ s, A s ≠ 0 → InRegion k l θ (c₀ * log P) (c * log P) s) → (∀ s, ‖A s‖ ≤ M) →
    (∀ s, ‖s‖ ≤ (P : ℝ)⁻¹ → ‖total P a β τ ((2 * c + 1) * log P) A s - 1‖ ≤ 1 / 20) → 1 ≤ ((P : ℝ) ^ B)⁻¹ * M := by
  obtain ⟨c₁, rough⟩ := rough_pairing h ha hθ
  obtain ⟨c₂, size⟩ := size K hk hl hθ
  obtain ⟨C₃, positive⟩ := positive K k l
  refine ⟨4 * c₁ + c₂, fun c B => ?_⟩
  obtain ⟨C₁, rough⟩ := rough c
  obtain ⟨C₂, size⟩ := size c (4 * C₁)
  refine ⟨C₃ + C₂ + B + 4 * C₁, ?_⟩
  filter_upwards [(tendsto_pow_divisible four_ne_zero).eventually ((rough (C₃ + C₂ + B + 1)).and
    ((eventually_isLarge K l).and (eventually_abs_degree_le K (k + l)))), size (C₃ + C₂ + B + 4 * C₁), positive, eventually_ge_nat 2,
    eventually_le_log 1] with P ⟨rough, hN, deg⟩ size positive two hL β τ φ₁ φ₂ h₁ h₂ A M cont reg le flat
  have hA : IsWeight A := ⟨cont, .intro (isCompact_closedBall 0 (c * log P)) fun s => not_imp_comm.1 fun ne =>
    mem_closedBall_zero_iff.2 (max_le (reg s ne).fst_le (reg s ne).snd_le)⟩
  have hM : 0 < M := not_le.1 fun h => by
    have := flat 0 (by simp)
    norm_num [total, spread, fun s => norm_le_zero_iff.1 ((le s).trans h)] at this
  have L (c : ℕ) : 0 ≤ c * log P := by positivity
  have hF := isDatum_product h₁.isVector h₂.isVector hA
  obtain ⟨y, hy, one, small⟩ := rough _ (P ^ C₂ * M) (by positivity) (P ^ C₂ * M / P ^ (C₃ + C₂ + B + 4 * C₁ + 1)) (by positivity)
    (hF.measurable (by positivity)) hF.isAutomorphic (ofLevel_eis _) (fun g ne => by
      obtain ⟨m, ne, e⟩ := exists_of_eis_ne_zero ne
      obtain ⟨a, b, low, -, -⟩ := reg _ (weight_ne_zero ne)
      push_cast [degrees, Real.log_pow] at a b low ⊢
      constructor <;> linarith [le_of_abs_le a, le_of_abs_le b, L c, L c₂])
    fun g hg => size h₁ h₂ A M le (fun s ne => { reg s ne with le_sum := le_trans (by gcongr; omega) (reg s ne).le_sum }) g
      (hg.mono (by push_cast [Real.log_pow]; linarith))
  have hy' := near_anti (dvd_pow_self _ three_ne_zero) (by positivity) hy
  rw [whittaker_raise_eis (X := (2 * c + 1) * log P) h₁.isVector h₂.isVector ha hN hy' one hA (by positivity)
    (fun s ne => by linarith [le_of_abs_le (reg s ne).fst_le, le_of_abs_le (reg s ne).snd_le, (abs_le.1 (deg y hy')).1])
    (fun s ne => by linarith [le_of_abs_le (reg s ne).snd_le, L c]),
    show total (P ^ 4) a β τ = total P a β τ by unfold total inverse; simp only [Poles.off_pow four_pos]] at small
  refine (positive h₁ h₂ y hy one (total P a β τ _ A) (((hA.spread ..).spread ..).spread ..) flat).trans ?_
  have two' : (2 : ℝ) ≤ P := mod_cast two
  calc _ ≤ (P : ℝ) ^ C₃ * (P ^ C₂ * M / P ^ (C₃ + C₂ + B + 1) + (P ^ 4 : ℕ) ^ C₁ * (P ^ C₂ * M / P ^ (C₃ + C₂ + B + 4 * C₁ + 1))) := by
        grw [small]; gcongr; exact Nat.le_self_pow four_ne_zero P
    _ = 2 / P * (((P : ℝ) ^ B)⁻¹ * M) := by push_cast; field_simp; ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) (div_le_one_of_le₀ two' (by positivity))

private theorem comparable (h : SmallPairing a (k + l) θ) (ha : IsUnitary a) (hk : 0 < k) (hl : 0 < l) (large : 4 ≤ θ * l) :
    ∃ η > (0 : ℝ), ∃ c₀ > (0 : ℕ), ∀ α, Weil.IsTest α → ∀ c B : ℕ, ∃ m, ∀ᶠ P : ℕ in divisible, ∀ {β τ} {φ₁ : G K k → ℂ} {φ₂ : G K l → ℂ},
    IsGood P m β φ₁ → IsGood P m τ φ₂ → ∀ x t, c₀ * log P ≤ x → x ≤ c * log P → |t - x| ≤ η * x →
    ‖doubleSum α (tensor (off P a) β) (tensor (off P a) τ) (tensor (off P τ) β⁻¹) x t‖ ≤ ((P : ℝ) ^ B)⁻¹ := by
  have hθ : 0 < θ := pos_of_mul_pos_left (four_pos.trans_le large) l.cast_nonneg
  obtain ⟨η, hη, η₁, η₂⟩ : ∃ η > (0 : ℝ), η ≤ 1 / 4 ∧ η ≤ θ / 4 := ⟨min _ _, by positivity, min_le_left (1 / 4) (θ / 4), min_le_right ..⟩
  obtain ⟨c₀, key⟩ := key h ha hk hl hθ
  obtain ⟨C, triv⟩ := exists_norm_total_le k l ha
  refine ⟨η, hη, 2 * c₀ + 1, by omega, fun α hα c B => ?_⟩
  obtain ⟨m, key⟩ := key (2 * c) (B + 1)
  obtain ⟨R, R0, hR⟩ := hα.2.exists_pos_le_norm
  replace hR {u} (ne : α u ≠ 0) : -R ≤ u ∧ u ≤ R := abs_le.1 (not_le.1 (mt (hR u) ne)).le
  let A (s : ℝ × ℝ) : ℂ := α (-(s.1 + s.2)) * α (-s.2)
  have smooth : ContDiff ℝ ∞ A :=
    have := Complex.ofRealCLM.contDiff.comp hα.1
    (this.comp (contDiff_fst.add contDiff_snd).neg).mul (this.comp contDiff_snd.neg)
  have supp (s) (ne : A s ≠ 0) : ‖s‖ ≤ 2 * R := by
    obtain ⟨_, _⟩ := hR (Complex.ofReal_ne_zero.1 (left_ne_zero_of_mul ne))
    obtain ⟨_, _⟩ := hR (Complex.ofReal_ne_zero.1 (right_ne_zero_of_mul ne))
    exact max_le (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
  obtain ⟨j, hj⟩ : ∃ j, j = C * (4 * c + 2) + (B + 1) := ⟨_, rfl⟩
  have compact : HasCompactSupport A :=
    .intro (isCompact_closedBall 0 (2 * R)) fun s => not_imp_comm.1 fun ne => mem_closedBall_zero_iff.2 (supp s ne)
  obtain ⟨M, hM⟩ : ∃ M, ∀ i ≤ j, ∀ s, ‖iteratedFDeriv ℝ i A s‖ ≤ M := by
    choose M hM using fun i : ℕ =>
      ((contDiff_infty.1 smooth i).continuous_iteratedFDeriv le_rfl).bounded_above_of_compact_support (compact.iteratedFDeriv i)
    exact ⟨partialSups M j, fun i hi s => (hM i s).trans (le_partialSups_of_le M hi)⟩
  refine ⟨m, ?_⟩
  filter_upwards [key, eventually_ge_nat 1, eventually_le_log 1, eventually_le_log (100 * (2 * R + j) / η), eventually_ge (20 ^ j * M * 2)]
    with P key P0 hL wide big β τ φ₁ φ₂ h₁ h₂ x t low high band
  push_cast at key low
  have L : 0 ≤ c₀ * log P := by positivity
  replace wide := (div_le_iff₀' hη).1 (wide.trans (by linarith : log P ≤ x))
  replace η₁ := mul_le_mul_of_nonneg_right η₁ (by linarith : 0 ≤ x)
  replace η₂ := mul_le_mul_of_nonneg_right η₂ (by linarith : 0 ≤ x)
  obtain ⟨t₁, t₂⟩ := abs_le.1 band
  have j0 := j.cast_nonneg (α := ℝ)
  rw [doubleSum_eq (X := (2 * (2 * c) + 1) * log P) (fun u ne => (hR ne).1) (by linarith) (by linarith),
    show (fun s : ℝ × ℝ => (α (x - (s.1 + s.2)) * α (t - s.2) : ℂ)) = fun s => A (s - (x - t, t)) by
      ext s; simp only [A, Prod.fst_sub, Prod.snd_sub]; ring_nf]
  refine (norm_total_le (ε := ((P : ℝ) ^ (B + 1))⁻¹) (δ := (P : ℝ)⁻¹) (Q := P ^ (C * (4 * c + 2))) (R := 2 * R + j) (p := (x - t, t))
    (A := fun s => A (s - (x - t, t))) (M := M) (by positivity) (by positivity) (by positivity) P.cast_inv_le_one (fun A M le => ?_)
    (fun A M cont supp => key h₁ h₂ A M cont fun s ne => ?_) j (smooth.comp (contDiff_id.sub contDiff_const))
    (fun s ne => by linarith [supp _ ne]) fun i hi s => by rw [iteratedFDeriv_comp_sub]; exact hM i hi _).trans ?_
  · refine (triv P β τ h₁.moderate h₂.moderate _ (by positivity) A M le).trans
      (mul_le_mul_of_nonneg_right (exp_le_pow P0 ?_) ((norm_nonneg _).trans (le 0)))
    push_cast; linarith [mul_le_mul_of_nonneg_left hL C.cast_nonneg]
  · have := norm_prod_le_iff.1 (supp s ne)
    simp only [Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, abs_le] at this
    obtain ⟨⟨_, _⟩, _, _⟩ := this
    have sum : 99 / 100 * x ≤ s.1 + s.2 := by linarith
    have sum' := mul_le_mul_of_nonneg_left sum hθ.le
    refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩, by linarith, ?_, ?_⟩ <;>
      rw [div_le_iff₀ (by positivity)]
    · exact le_trans (by linarith) (le_mul_of_one_le_right (by linarith) (mod_cast hk))
    · linarith [mul_le_mul_of_nonneg_right large (by linarith : 0 ≤ s.1 + s.2)]
  · calc _ = 20 ^ j * M * 2 / P * ((P : ℝ) ^ B)⁻¹ := by rw [inv_pow, hj]; field_simp; ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) (div_le_one_of_le₀ big (by positivity))

variable (K) in
private theorem good (hk : 0 < k) : ∃ c : ℕ, ∀ m m', m + 1 + c ≤ m' → ∀ᶠ N : ℕ in divisible, ∀ β : Place K → Fin k → ℂ,
    HasComplexity N m' β → ∃ N' > (0 : ℕ), log N' ≤ c * log N ∧ (∀ v : Place K, Divides v N' ↔ Divides v N) ∧
      ∃ φ, ∀ P > 0, N' ∣ P → IsGood P m β φ := by
  obtain ⟨c, h⟩ := exists_good_vector K hk
  refine ⟨c, fun m m' le => (h m' (by omega)).mono fun N h β hβ => ?_⟩
  obtain ⟨N', pos, d, le, same, φ, form, osc, one⟩ := h β hβ
  refine ⟨N', pos, (Real.log_le_log (by positivity) (mod_cast le)).trans (Real.log_pow N c).le, same, φ, fun P P0 d' => ?_⟩
  have off {v : Place K} (hv : ¬Divides v P) : ¬Divides v N := mt (divides_of_dvd · (d.trans d')) hv
  exact ⟨form.of_dvd (d.trans d'), ((osc.of_le (by omega)).of_dvd d' P0).mono (mod_cast Nat.le_of_dvd P0 d'), one,
    fun v hv i => ⟨hβ.norm_sq_lt (off hv) i, hβ.norm_inv_sq_lt (off hv) i⟩,
    fun v hv i => Finset.prod_ne_zero_iff.1 (norm_ne_zero_iff.1 ((hβ.norm_prod (off hv)).trans_ne one_ne_zero)) i (Finset.mem_univ i)⟩

end Eisenstein

open Eisenstein in
theorem SmallPairing.smallDoubleSums (h : SmallPairing a (k + k') θ) (ha : IsUnitary a) (hk : 0 < k)
    (hθ : 4 ≤ θ * k') : SmallDoubleSums a k k' := by
  have hk' : 0 < k' := Nat.pos_of_ne_zero fun e => by norm_num [e] at hθ
  obtain ⟨η, hη, c₀, pos, h⟩ := comparable h ha hk hk' hθ
  obtain ⟨c₁, g₁⟩ := good K hk
  obtain ⟨c₂, g₂⟩ := good K hk'
  refine ⟨η, hη, (c₁ + c₂ + 1) * (2 * c₀), fun α hα B => ?_⟩
  obtain ⟨m, h⟩ := h α hα (4 * c₀) (B * (4 * c₀))
  refine ⟨m + 1 + c₁ + c₂, ?_⟩
  filter_upwards [eventually_multiples h, g₁ m (m + 1 + c₁ + c₂) (by omega), g₂ m (m + 1 + c₁ + c₂) (by omega), eventually_ge_nat 1,
    eventually_le_log 1] with N h g₁ g₂ N0 hL β τ hβ hτ x hx t band
  obtain ⟨N₁, p₁, l₁, s₁, φ₁, g₁⟩ := g₁ β hβ
  obtain ⟨N₂, p₂, l₂, s₂, φ₂, g₂⟩ := g₂ τ hτ
  have unit : 0 < 2 * c₀ * log N := by positivity
  obtain ⟨e, he, e₁, e₂⟩ : ∃ e : ℕ, c₁ + c₂ + 1 ≤ e ∧ e * (2 * c₀ * log N) ≤ x ∧ x < (e + 1) * (2 * c₀ * log N) :=
    ⟨⌊x / (2 * c₀ * log N)⌋₊, Nat.le_floor ((le_div_iff₀ unit).2 (by push_cast at hx ⊢; linarith)),
      (le_div_iff₀ unit).1 (Nat.floor_le (div_nonneg (le_trans (by positivity) hx) unit.le)), (div_lt_iff₀ unit).1 (Nat.lt_floor_add_one _)⟩
  obtain ⟨P, hP⟩ : ∃ P, P = N ^ e * (N₁ * N₂) := ⟨_, rfl⟩
  have P0 : 0 < P := hP ▸ by positivity
  have logP : log P = e * log N + (log N₁ + log N₂) := by
    push_cast [hP]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have he' : (c₁ + c₂ + 1) * log N ≤ e * log N := by gcongr; exact mod_cast he
  have n₁ := Real.log_natCast_nonneg N₁
  have n₂ := Real.log_natCast_nonneg N₂
  have high : x ≤ (4 * c₀ : ℕ) * log P := by
    push_cast; linarith [mul_le_mul_of_nonneg_left (by linarith : (e + 1) * log N ≤ 2 * log P) c₀.cast_nonneg]
  have same {r} (b : Place K → Fin r → ℂ) : off P b = off N b := by
    ext1 v
    have iff : Divides v P ↔ Divides v N := by simp [hP, Poles.divides_mul, Poles.divides_pow (show 0 < e by omega), s₁, s₂]
    rw [off, off, propext iff]
  rw [← same, ← same]
  refine (h P P0 (hP ▸ (dvd_pow_self N (by omega)).mul_right _) (g₁ P P0 (hP ▸ (dvd_mul_right ..).mul_left _))
    (g₂ P P0 (hP ▸ (dvd_mul_left ..).mul_left _)) x t ?_ high band).trans ?_
  · linarith [mul_le_mul_of_nonneg_left (by linarith : log P ≤ 2 * e * log N) c₀.cast_nonneg]
  · rw [neg_mul, Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos _) (exp_le_pow P0 (by grw [high, Nat.cast_mul B, mul_assoc]))

end FontaineMazurTheory.Automorphy

import Gln.GaussianModel.Foundations.SlidingFunctions.Levels.Marks
import Gln.GaussianModel.Foundations.SlidingFunctions.Levels.Errors
import Gln.GaussianModel.Foundations.SlidingFunctions.Averages.Basic
import Gln.GaussianModel.Foundations.SlidingFunctions.Systems.Levels
import Gln.GaussianModel.Foundations.SlidingFunctions.Values.Defs

noncomputable section
namespace GaussianFoundations.SlidingFunctions.BlindLevelPairingComparison
open GaussianFoundations.Flag GaussianFoundations.Motives Set Filter Topology Matrix MeasureTheory Real
open Integers (PrimePlace placesOver window)
variable {L : Lin} [World L] [Sheaves L] [Places L] {ℓ J : ℕ} [hℓ : Fact ℓ.Prime] {D : PrimeDivisors L Nat.Primes} {Z : Flow}

structure Wide (T : Tower D Z) (R : Digits L ℓ) (M : Coefs ℓ) where
  n : ℕ
  m : ℕ
  j : ℕ
  φ : ℝ → ℝ

structure Large (M : Coefs ℓ) (J : ℕ) : Prop where
  large : 16 ≤ log J
  slack : M.slack ≤ log J
  rank : M.s ≤ log J
  types : M.t + 1 ≤ log J
  gauss : gauss4 ≤ log J
  pow : log J ^ 60 ≤ J

variable {T : Tower D Z} {R : Digits L ℓ} {M : Coefs ℓ}

variable (M) in
theorem eventually_large : ∀ᶠ J in atTop, Large M J := by
  filter_upwards [eventually_log_ge 16, eventually_log_ge M.slack, eventually_log_ge M.s, eventually_log_ge (M.t + 1), eventually_log_ge gauss4,
    eventually_log_pow_le 1 60] with J a b c d e f using ⟨a, b, c, d, e, by simpa using f⟩

theorem Large.pow_le (h : Large M J) (k : ℕ) (l : k ≤ 60 := by omega) : log J ^ k ≤ J := (pow_le_pow_right₀ (by linarith [h.large]) l).trans h.pow

theorem Large.one_le (h : Large M J) : (1 : ℝ) ≤ J := by simpa only [pow_zero] using h.pow_le 0

variable (T) in
theorem galois_real (x) : T.galois (Z.real x) = 1 := by
  simpa using TotallyDisconnectedSpace.eq_of_continuous (fun x => T.galois (Z.real x)) (by fun_prop) x 0

variable (T) in
theorem exists_colour (σ) : ∃ u, Z.pos u = 0 ∧ T.galois u = σ :=
  let ⟨z, e⟩ := T.surjective σ; ⟨Z.phase z, by simp, by simp [Z.phase_apply, galois_real, e]⟩

namespace Wide
variable (W : Wide T R M) {t : ℝ} {z u : Z}

def flag (σ : GalQ) : L.SubspaceFlag := R.flag (wideRead M W.n W.m σ)

def mark (ζ : Z) : L.SubspaceFlag := W.φ (Z.pos ζ) • W.flag (T.galois ζ)

abbrev avg (t : ℝ) (z : Z) : L.SubspaceFlag := T.avg W.mark t z

abbrev low : L.SubspaceFlag := BlindLevelPairingComparison.low R 1 M.s W.j W.n

def gal : GalQ →* Aut L := R.gate.comp (M.gate 1 W.n)

theorem gal_eq (σ) : W.gal σ = R.gate (linear 1 W.n (M.act.toMonoidHom.toHomUnits σ)) := rfl

@[simp] theorem gal_low (σ) : W.gal σ • W.low = W.low := linear_low ..

structure Fits (J : ℕ) : Prop extends Large M J where
  level : W.n ≤ log J ^ 9
  gap : W.m + log J ^ 3 ≤ W.j
  le : W.j ≤ W.n
  mem (x) : W.φ x ∈ Icc 0 (log J)
  lipschitz (x y) : |W.φ x - W.φ y| ≤ log J * |x - y|
  support {x} : W.φ x ≠ 0 → |x| ≤ log J

namespace Fits
variable {W} (h : W.Fits J)
include h

theorem ample : W.m + M.slack ≤ W.j := by
  have := le_self_pow₀ (a := log J) (n := 3) (by linarith [h.large]) (by simp)
  rify; linarith [h.gap, h.slack]

theorem reads (σ) : Reads (wideRead M W.n W.m σ) (W.m * (M.t + 1)) := reads_wide M (h.ample.trans h.le) σ

theorem entropy : (W.m * (M.t + 1) : ℕ) ≤ log J ^ 10 := by
  have := h.ample.trans h.le
  push_cast; grw [show W.m ≤ W.n by omega, h.level, h.types, ← pow_succ]

theorem norm_flag (σ) : ‖W.flag σ‖ ≤ log J ^ 5 := by
  rw [flag, R.norm_flag (h.reads σ), sqrt_le_left (by positivity), ← pow_mul]; exact h.entropy

theorem gal_flag (g σ) : W.gal g • W.flag σ = W.flag (σ * g⁻¹) := gate_smul_flag_wideRead M (h.ample.trans h.le) g

theorem flag_mul {g} (m : g ∈ M.level W.n) (σ) : W.flag (σ * g) = W.flag σ := by
  simpa [gal, M.gate_eq_one m] using (h.gal_flag g⁻¹ σ).symm

theorem isMarking : IsMarking J (log J) W.mark where
  measurable := by
    have c : Continuous W.φ := (LipschitzWith.of_dist_le' h.lipschitz).continuous
    refine SqMeasurable.smul (Continuous.stronglyMeasurable (IsLocallyConstant.continuous ((IsLocallyConstant.iff_eventually_eq _).2 fun z => ?_)))
      (by fun_prop)
    filter_upwards [((M.isOpen_level W.n).preimage (f := fun x => (T.galois z)⁻¹ * T.galois x) (by fun_prop)).mem_nhds (x := z) (by simp)] with x m
    simpa using h.flag_mul m (T.galois z)
  neutral ζ := (R.neutral_flag (h.reads _)).smul (isLat_class _) _
  mean_eq ζ := by simp [mark, mean_smul _ (h.mem _).1, flag, R.mean_flag (h.reads _)]
  moment ζ := by
    obtain ⟨γ, S, e, k⟩ := R.exists_flag (h.reads (T.galois ζ))
    obtain ⟨a, b⟩ := h.mem (Z.pos ζ)
    have := gauss4_nonneg
    rw [MomentLE, mark, flag, k, ← aut_smul, law_aut, ← R.q_smul _ a, R.law_q, Boxes.lintegral_gauss4, ← R.norm_q_sq, coe_toNNReal _ (sq_nonneg _),
      R.q_smul _ a, Flag.norm_smul _ a, R.norm_ones, mul_pow, sq_sqrt (by positivity), e]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ (h.pow_le 25))
    grw [h.entropy, b, h.gauss]; apply le_of_eq; ring
  support k := h.support fun e => k (by simp [mark, e])

theorem marked : Marked W.mark := h.isMarking.marked

theorem d2_mark_le (l : |Z.pos u| ≤ 1) (m : T.galois u ∈ M.level W.n) (ζ) :
    d2 (W.mark (ζ * u)) (W.mark ζ) ≤ (Z.pos ⁻¹' Icc (-(log J + 1)) (log J + 1)).indicator (fun _ => log J ^ 6 * |Z.pos u|) ζ := by
  rw [mark, mark, map_mul, h.flag_mul m, d2_smul_smul _ (h.mem _).1 (h.mem _).1, Z.pos_mul]
  by_cases k : ζ ∈ Z.pos ⁻¹' Icc (-(log J + 1)) (log J + 1)
  · grw [indicator_of_mem k, h.norm_flag, h.lipschitz, add_sub_cancel_left]; apply le_of_eq; ring
  · have a := @h.support (Z.pos ζ); have b := @h.support (Z.pos ζ + Z.pos u)
    rw [indicator_of_notMem k, show W.φ (Z.pos ζ + Z.pos u) - W.φ (Z.pos ζ) = 0 by clear * - a b k l; grind]; simp

theorem pair_mark (ζ) : 0 ≤ pair (W.mark ζ) W.low := by simp [mark, pair_smul_left _ _ (h.mem _).1, flag, pair_wide_low M h.ample h.le]

theorem total_le (z) : T.total (‖W.mark ·‖) z ≤ log J ^ 8 := by
  refine (T.total_le (B := log J * log J ^ 5) (ξ := log J) (fun ζ => ?_) (by positivity) (fun ζ k => h.isMarking.support (by simpa using k)) z).trans ?_
  · grw [abs_of_nonneg (Flag.norm_nonneg _), mark, Flag.norm_smul _ (h.mem _).1, (h.mem _).2, h.norm_flag]; simp
  · grw [show 8 * log J + 4 ≤ log J ^ 2 by nlinarith [h.large]]; apply le_of_eq; ring

variable [Averaging L]

theorem norm_avg (t z) : ‖W.avg t z‖ ≤ J := (T.norm_avg_le h.marked t z).trans ((h.total_le z).trans (h.pow_le 8))

theorem pair_avg (t z) : 0 ≤ pair (W.avg t z) W.low := (T.total_nonneg h.pair_mark z).trans (T.le_pair_avg h.marked t z (R.neutral_q _))

theorem inner (t z) : Inner R M.s W.n (W.avg t z) where
  on := T.on_avg h.marked t z fun _ => (R.on_flag (h.reads _) (dependsOn_wide M)).smul (isLat_class _) _
  mean := by simp [T.mean_avg h.marked, h.isMarking.mean_eq]
  fix e := by
    rw [← T.avg_aut h.marked]; congr; funext ζ
    rw [mark, aut_smul, flag, R.digits_lemma1 (h.reads _)]; unfold wideRead; simp only [coefficient_eq_read, e]

theorem avg_mul (e : Z.pos u = 0) (t z) : W.avg t (u * z) = W.gal (T.galois u) • W.avg t z := by
  rw [← T.avg_aut h.marked]
  simpa [mark, aut_smul, h.gal_flag, Z.pos_mul, e] using (T.avg_translate W.mark u⁻¹ t z).symm

theorem d2_avg {δ : ℝ} (m : δ ∈ Icc 0 1) (t z) : d2 (W.avg t (Z.real δ * z)) (W.avg t z) ≤ J * δ := by
  obtain ⟨p, l⟩ := m
  have k := h.d2_mark_le (u := (Z.real δ)⁻¹) (by simpa [Z.pos_real, abs_of_nonneg p]) (by simp [galois_real])
  simp only [Z.pos_inv, Z.pos_real, abs_neg, abs_of_nonneg p] at k
  have := T.total_le (f := fun ζ => d2 (W.mark (ζ * (Z.real δ)⁻¹)) (W.mark ζ)) (B := log J ^ 6 * δ) (ξ := log J + 1)
    (fun ζ => (abs_of_nonneg (d2_nonneg ..)).trans_le ((k ζ).trans (indicator_le_self' (fun _ _ => by positivity) _))) (by positivity)
    (fun ζ n => by_contra fun e => n (le_antisymm ((k ζ).trans (indicator_of_notMem (by exact mt abs_le.2 e) _).le) (d2_nonneg ..))) z
  simp only [Frobenius.total, mul_assoc _ z⁻¹, ← _root_.mul_inv_rev, d2_comm _ (W.mark (_ * z⁻¹))] at this
  grw [d2_comm, T.d2_avg_move h.marked h.marked, this, h.total_le, show 8 * (log J + 1) + 4 ≤ log J ^ 2 by nlinarith [h.large]]
  simp only [Z.pos_mul, Z.pos_real, sub_sub_sub_cancel_right, sub_add_cancel_right, abs_neg, abs_of_nonneg p]
  linarith [mul_le_mul_of_nonneg_right (h.pow_le 9) p, mul_le_mul_of_nonneg_right (show 3 ≤ log J by linarith [h.large])
    (show 0 ≤ log J ^ 8 * δ by positivity)]

theorem slow {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {K : Subgroup Z} {C b : ℝ} (ω : Ω → PrimePlace L) (θ : Ω → Z)
    (G : L.Place → ℝ → L.SubspaceFlag → L.SubspaceFlag → ℝ) (p : 0 ≤ C) (q : 0 < b) (mass : μ.real univ ≤ 4) (ord : ∀ᵐ x ∂μ, 0 < D.ord (ω x).1 (ω x).2)
    (aut : ∀ u ∈ K, ∀ v a y y', G v a (W.gal (T.galois u) • y) (W.gal (T.galois u) • y') = G v a y y') (zero : ∀ v a, G v a 0 0 = 0)
    (smul : ∀ (v a) (c : ℝ) (y y'), 0 < a → 0 < c → G v a (c • y) (c • y') = c * G v (c * a) y y')
    (lip : ∀ v a y y' w w', |G v a y y' - G v a w w'| ≤ (d2 y w + d2 y' w') * C)
    (int : ∀ z, Integrable (fun x => G (ω x).2 (D.thick b (Z.pos z - t) (ω x)) (W.avg t z) (W.avg t (z * θ x))) μ) :
    Slow K (40 * J * C) fun z => ∫ x, G (ω x).2 (D.thick b (Z.pos z - t) (ω x)) (W.avg t z) (W.avg t (z * θ x)) ∂μ := by
  refine ⟨fun z u m e => by simp [mul_assoc, h.avg_mul e, aut u m, Z.pos_mul, e], fun z δ m => ?_⟩
  have := m.1
  rw [← integral_sub (int _) (int _), ← norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := 10 * J * C * δ) (ord.mono fun x o => ?_)).trans (by grw [mass]; linarith)
  have a : 0 < D.thick b (Z.pos z - t) (ω x) := mul_pos (mul_pos (mul_pos q (Integers.log_prime_pos _)) (exp_pos _)) o
  rw [show D.thick b (Z.pos (Z.real δ * z) - t) (ω x) = exp δ * D.thick b (Z.pos z - t) (ω x) by
    simp only [PrimeDivisors.thick, Z.pos_mul, Z.pos_real, add_sub_assoc, exp_add]; ring, mul_assoc _ z]
  generalize D.thick b _ _ = r, (ω x).2 = v at *
  have A := lip v r (W.avg t (Z.real δ * z)) (W.avg t (Z.real δ * (z * θ x))) (W.avg t z) (W.avg t (z * θ x))
  grw [h.d2_avg m, h.d2_avg m] at A
  have n := h.norm_avg t (Z.real δ * z); have n' := h.norm_avg t (Z.real δ * (z * θ x))
  generalize W.avg t (Z.real δ * z) = y, W.avg t (Z.real δ * (z * θ x)) = y' at *
  have c : |exp δ - 1| ≤ 2 * δ := by simpa [abs_of_nonneg m.1] using abs_exp_sub_one_le (x := δ) (by simpa [abs_of_nonneg m.1] using m.2)
  have e (y : L.SubspaceFlag) : d2 (exp δ • y) y = |exp δ - 1| * ‖y‖ := by simpa using d2_smul_smul y (exp_nonneg δ) zero_le_one
  have B := lip v r (exp δ • y) (exp δ • y') y y'
  grw [smul _ _ _ _ _ a (exp_pos _), e, e, n, n', c] at B
  have E : |(exp δ - 1) * G v (exp δ * r) y y'| ≤ 2 * δ * ((J + J) * C) := by
    have := lip v (exp δ * r) y y' 0 0
    simp only [zero, sub_zero, d2_zero] at this
    grw [abs_mul, c, this, n, n']
  simp only [norm_eq_abs, abs_le] at A B E ⊢
  constructor <;> linarith

end Fits

variable (T R M) in
theorem eventually_fine : ∀ᶠ J in atTop, ∀ W : Wide T R M, W.Fits J → T.Fine J (M.level W.n) W.mark := by
  obtain ⟨C, -, tame⟩ := M.tame_level
  filter_upwards [eventually_log_pow_le C 9, eventually_log_pow_le 2 1] with J big half W h
  have := h.large
  refine ⟨h.isMarking, tame _ (lt_of_lt_of_le (Nat.cast_pos.1 (lt_of_lt_of_le (by positivity) h.gap)) h.le) _ (by grw [h.level, big]),
    (Z.pos ⁻¹' Icc (-(log J + 1)) (log J + 1)).indicator fun _ => log J ^ 6 * exp (-J),
    (integrableOn_const (Z.isCompact_preimage_pos isCompact_Icc).measure_ne_top).integrable_indicator (Z.measurable_pos measurableSet_Icc), ?_,
    fun ζ u (l : _ ≤ _) m => (h.d2_mark_le (l.trans (by simp)) m ζ).trans (indicator_le_indicator (by gcongr))⟩
  rw [integral_indicator_const _ (Z.measurable_pos measurableSet_Icc), Measure.real, Z.volume_preimage_pos measurableSet_Icc, volume_Icc,
    ENNReal.toReal_ofReal (by linarith), smul_eq_mul, ← mul_assoc]
  grw [show log J + 1 - -(log J + 1) ≤ log J ^ 2 by nlinarith, ← pow_add, (h.pow_le _).trans (le_exp_log J), ← exp_add, exp_le_exp]
  have : √J ≤ J / 2 := (sqrt_le_left (by positivity)).2 (by nlinarith)
  linarith

end GaussianFoundations.SlidingFunctions.BlindLevelPairingComparison.Wide

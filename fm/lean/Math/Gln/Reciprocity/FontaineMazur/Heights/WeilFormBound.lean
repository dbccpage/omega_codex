import Gln.Reciprocity.FontaineMazur.Heights.WeilFormBound.ContactSum
import Gln.Reciprocity.FontaineMazur.Heights.Flow
import Gln.Reciprocity.FontaineMazur.Heights.Contact
import Gln.Reciprocity.FontaineMazur.Heights.TameFunctions
import Gln.Reciprocity.FontaineMazur.WeilPairing.NullDivisors.Completion

open Set Filter Topology MeasureTheory Real
noncomputable section
namespace FontaineMazurTheory.Heights

open NumberField
open Weil (Regular IsTest conv polar Q)

variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F} {A B g k : ℝ → ℝ} {q : ℝ}

structure IsLogDivisor (A : ℝ → ℝ) : Prop where
  regular : Regular A
  nonneg : 0 ≤ A
  isDivisor : ∃ C, IsDivisor C (ofLog A)

namespace IsLogDivisor

theorem of_le_exp {C s : ℝ} (hA : Regular A) (h : 0 ≤ A) (le : ∀ u, A u ≤ C * exp u) (zero : ∀ u, s ≤ u → A u = 0) :
    IsLogDivisor A := by
  refine ⟨hA, h, exists_isDivisor_of_le (A := C) (B := exp s) (measurable_ofLog hA.measurable) (ofLog_nonneg h)
    (fun μ pos => by rw [← exp_log pos, ofLog_exp]; exact le _) fun μ ne => ?_⟩
  obtain ⟨u, rfl, hu⟩ := exists_of_ofLog_ne_zero ne
  exact ⟨exp_pos u, exp_le_exp.2 (not_le.1 (mt (zero u) hu)).le⟩

theorem of_compact (hA : Regular A) (h : 0 ≤ A) (compact : HasCompactSupport A) : IsLogDivisor A := by
  obtain ⟨R, -, zero⟩ := compact.exists_pos_le_norm
  obtain ⟨M, hM⟩ := hA.exists_abs_le
  have M₀ := (abs_nonneg _).trans (hM 0)
  refine of_le_exp (C := M * exp R) hA h (fun u => ?_) fun u le => zero u (le.trans (le_abs_self u))
  obtain le | lt := le_or_gt R (-u)
  · rw [zero u (le.trans (neg_le_abs u))]; positivity
  · rw [mul_assoc, ← exp_add]
    exact (le_of_abs_le (hM u)).trans (le_mul_of_one_le_right M₀ (one_le_exp (by linarith)))

theorem zero : IsLogDivisor 0 := of_compact Weil.IsNull.zero.regular le_rfl .zero

theorem common (hA : IsLogDivisor A) (hB : IsLogDivisor B) : ∃ C, IsDivisor C (ofLog A) ∧ IsDivisor C (ofLog B) :=
  ⟨_, hA.isDivisor.choose_spec.weaken (le_max_left ..), hB.isDivisor.choose_spec.weaken (le_max_right ..)⟩

theorem add (hA : IsLogDivisor A) (hB : IsLogDivisor B) : IsLogDivisor (A + B) :=
  ⟨hA.regular.add hB.regular, add_nonneg hA.nonneg hB.nonneg, _,
    ofLog_add A B ▸ hA.isDivisor.choose_spec.add hB.isDivisor.choose_spec⟩

theorem smul (hA : IsLogDivisor A) {t : ℝ} (h : 0 ≤ t) (le : t ≤ 1) : IsLogDivisor (t • A) :=
  ⟨hA.regular.smul t, smul_nonneg h hA.nonneg, _, ofLog_smul t A ▸ hA.isDivisor.choose_spec.smul h le⟩

theorem excessLE_of_forall (hA : IsLogDivisor A) (h : ∀ ε > 0, ExcessLE X (ofLog A) (q + ε)) :
    ExcessLE X (ofLog A) q :=
  have ⟨_, hC⟩ := hA.isDivisor
  excessLE_of_near hC fun ε pos => ⟨_, hC, by simpa [deg] using pos.le, h ε pos⟩

end IsLogDivisor

theorem isNull_ofLog_conv (hk : IsTest k) (h : 0 ≤ k) : IsNull (ofLog (conv k Weil.tent)) := by
  obtain ⟨R, -, zero⟩ := hk.exists_eq_zero
  let σ := ofLog fun v => k v / exp v ^ 2
  have support (r) (ne : σ r ≠ 0) : r ∈ Icc (exp (-R)) (exp R) := by
    obtain ⟨v, rfl, hv⟩ := exists_of_ofLog_ne_zero ne
    simpa using abs_le.1 (not_le.1 (mt (zero v) (div_ne_zero_iff.1 hv).1)).le
  refine ⟨σ, _, _, exp_pos (-R), continuous_of_tsupport fun r mem => ?_,
    ofLog_nonneg fun v => div_nonneg (h v) (by positivity), support, fun μ => ?_⟩
  · have pos := (exp_pos _).trans_le (closure_minimal support isClosed_Icc mem).1
    have := hk.continuous
    exact ContinuousAt.congr (f := fun r => k (log r) / exp (log r) ^ 2) (by fun_prop (disch := positivity))
      ((eventually_gt_nhds pos).mono fun _ h => (if_pos h).symm)
  by_cases pos : 0 < μ
  swap
  · simp [ofLog, gap, pos]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi 0) fun r h => mul_eq_zero_of_left (if_neg h) _,
    integral_Ioi_eq_exp, ← exp_log pos, ofLog_exp]
  refine integral_congr_ae (.of_forall fun v => ?_)
  simp only [σ, gap_eq_ofLog (exp_pos v), ofLog_exp, log_exp, Pi.smul_apply, translate_apply, smul_eq_mul]
  field_simp

theorem isLogDivisor_conv (hk : IsTest k) (h : 0 ≤ k) : IsLogDivisor (conv k Weil.tent) :=
  have b := hk.isBalancedDivisor_conv_tent h
  ⟨b.isNull.regular, b.nonneg, (isNull_ofLog_conv hk h).isDivisor⟩

variable (X) in
theorem exists_excessLE_add_polar (w : ℕ) : ∃ K ≥ 0, ∀ {A B : ℝ → ℝ} {s t M q q' : ℝ}, IsLogDivisor A →
    IsLogDivisor B → (∀ u, s < u → A u = 0) → (∀ u, B u ≠ 0 → u ∈ Ioc t (t + w)) → s + 1 ≤ t → (∀ u, B u ≤ M) →
    ExcessLE X (ofLog A) q → ExcessLE X (ofLog B) q' →
    ExcessLE X (ofLog (A + B)) (q + q' + 2 * polar A B + K * (exp s * Weil.deg A * M)) := by
  obtain ⟨p₀, contact⟩ := excessLE_add X
  refine ⟨2 * w * (1 + log 4 * (p₀ + ⌈exp w⌉₊ + 1 : ℕ)), by positivity,
    fun {A B s t M q q'} hA hB low high st le eA eB => (hA.add hB).excessLE_of_forall fun ε pos => ?_⟩
  obtain ⟨S, hS, bound⟩ := exists_primes_form_le (p₀ + ⌈exp w⌉₊ + 1) (by omega) hA.regular hB.regular hA.nonneg
    hB.nonneg low high st le pos
  obtain ⟨C, dA, dB⟩ := hA.common hB
  rw [ofLog_add]
  refine (contact _ _ C (exp s) (exp t) (exp (t + w)) q q' S dA dB (exp_pos s) (exp_le_exp.2 (by linarith))
    (fun μ ne => ?_) (fun μ ne => ?_) (fun p h => ?_) eA eB).mono ?_
  · obtain ⟨u, rfl, hu⟩ := exists_of_ofLog_ne_zero ne
    exact exp_le_exp.2 (not_lt.1 (mt (low u) hu))
  · obtain ⟨u, rfl, hu⟩ := exists_of_ofLog_ne_zero ne
    simpa using high u hu
  · obtain ⟨prime, big⟩ := hS p h
    refine ⟨prime, by omega, ?_⟩
    rw [exp_add, mul_comm]
    gcongr
    exact Nat.ceil_le.1 (by omega)
  · simp only [deg_ofLog, wt_ofLog]
    linarith [Weil.form_eq hA.regular hB.regular]

variable (X) in
def IsQuadratic (A : ℝ → ℝ) : Prop := ∃ c, ∀ t ∈ Ioc (0 : ℝ) 1, ExcessLE X (ofLog (t • A)) (c * t ^ 2)

theorem IsQuadratic.sup_inf (qA : IsQuadratic X A) (qB : IsQuadratic X B) (hA : IsLogDivisor A)
    (hB : IsLogDivisor B) : IsQuadratic X (A ⊔ B) ∧ IsQuadratic X (A ⊓ B) := by
  simp only [IsQuadratic, ofLog_smul, ofLog_sup, ofLog_inf] at *
  obtain ⟨a, ha⟩ := qA
  obtain ⟨b, hb⟩ := qB
  obtain ⟨C, dA, dB⟩ := hA.common hB
  obtain ⟨c, hc⟩ := excessLE_sup_inf X dA dB
  have h (t ht) := hc t ht _ _ (ha t ht) (hb t ht)
  simp only [← add_mul] at h
  exact ⟨⟨_, fun t ht => (h t ht).1⟩, _, fun t ht => (h t ht).2⟩

variable {I : 𝓞 F} (sq : (I : F) ^ 2 = -1)
include sq

theorem excessLE_add_conv (hA : IsLogDivisor A) (hk : IsTest k) (h : 0 ≤ k) {t : ℝ} (ht : 0 ≤ t) :
    ExcessLE X (ofLog (A + t • conv k Weil.tent)) q ↔ ExcessLE X (ofLog A) q := by
  rw [ofLog_add, ← Weil.conv_smul_left]
  exact excessLE_add_null sq hA.isDivisor.choose_spec (isNull_ofLog_conv (hk.smul t) (smul_nonneg ht h))

theorem isQuadratic_add_conv (hA : IsLogDivisor A) (hk : IsTest k) (h : 0 ≤ k) :
    IsQuadratic X (A + conv k Weil.tent) ↔ IsQuadratic X A :=
  exists_congr fun _ => forall₂_congr fun t ht => by
    rw [smul_add, excessLE_add_conv sq (hA.smul ht.1.le ht.2) hk h ht.1.le]

theorem isQuadratic_conv (hk : IsTest k) (h : 0 ≤ k) : IsQuadratic X (conv k Weil.tent) := by
  rw [← zero_add (conv _ _), isQuadratic_add_conv sq .zero hk h]
  exact ⟨0, fun _ _ => by simpa using excessLE_zero⟩

theorem isQuadratic_of_isTest (hg : IsTest g) (g₀ : 0 ≤ g) : IsQuadratic X g := by
  obtain ⟨R, -, zero⟩ := hg.exists_eq_zero
  obtain ⟨j, hj⟩ := exists_nat_ge (2 * R / log 2)
  rw [div_le_iff₀ (by positivity)] at hj
  obtain ⟨s, ⟨b, k₁, k₂, t₁, t₂, p₁, p₂, -, b₀, low, -, -, eq⟩, hs⟩ :=
    ((hg.eventually_exists_tents j one_pos).and (eventually_le_atBot (-R))).exists
  rw [← isQuadratic_add_conv sq (.of_compact hg.regular g₀ hg.hasCompactSupport) t₂ p₂]
  convert ((isQuadratic_conv (X := X) sq t₁ p₁).sup_inf (isQuadratic_conv sq t₂ p₂) (isLogDivisor_conv t₁ p₁)
    (isLogDivisor_conv t₂ p₂)).1 using 1
  funext u
  have e := congrFun eq u
  simp only [Pi.add_apply, Pi.smul_apply, translate_apply, smul_eq_mul, Pi.sup_apply] at e ⊢
  obtain le | lt := le_or_gt R |u|
  · have : 0 ≤ (2 ^ j)⁻¹ * g (u - j * log 2) + b u := add_nonneg (mul_nonneg (by positivity) (g₀ _)) (b₀ u)
    rw [max_eq_right] <;> linarith [zero u le]
  · obtain ⟨l, r⟩ := abs_lt.1 lt
    rw [zero (u - _) (le_abs.2 (.inr (by linarith))), low u (by linarith)] at e
    rw [max_eq_left] <;> linarith [show 0 ≤ g u from g₀ u]

theorem exists_excessLE_step (hg : IsTest g) (g₀ : 0 ≤ g) {ε : ℝ} (pos : 0 < ε) : ∃ c, ∀ x ∈ Icc (0 : ℝ) 1,
    ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ q, ExcessLE X (ofLog (x • g)) q →
      ExcessLE X (ofLog ((x + τ) • g)) (q + 2 * x * τ * Q g + 2 * ε * τ + c * τ ^ 2) := by
  obtain ⟨t, w, support⟩ : ∃ (t : ℝ) (w : ℕ), ∀ u, g u ≠ 0 → u ∈ Ioc t (t + w) := by
    obtain ⟨R, -, zero⟩ := hg.exists_eq_zero
    refine ⟨-R, ⌈2 * R⌉₊, fun u ne => ?_⟩
    obtain ⟨l, r⟩ := abs_lt.1 (not_le.1 (mt (zero u) ne))
    exact ⟨l, by linarith [Nat.le_ceil (2 * R)]⟩
  have w₀ := Nat.cast_nonneg (α := ℝ) w
  obtain ⟨M, hM⟩ := hg.exists_abs_le
  have M₀ := (abs_nonneg _).trans (hM 0)
  obtain ⟨K, K₀, add⟩ := exists_excessLE_add_polar X w
  obtain ⟨j, far, small⟩ : ∃ j : ℕ, w + 1 ≤ j * log 2 ∧ K * exp (t + w) * Weil.deg g * M / 2 ^ j ≤ ε :=
    (((tendsto_natCast_atTop_atTop.atTop_mul_const (log_pos one_lt_two)).eventually_ge_atTop _).and
      ((tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).eventually_le_const pos)).exists
  obtain ⟨η, η₀, hη⟩ := exists_pos_mul_lt pos (K * M)
  obtain ⟨s, ⟨b, k₁, k₂, t₁, t₂, p₁, p₂, sb, b₀, low, le, light, eq⟩, hs⟩ :=
    ((hg.eventually_exists_tents j η₀).and (eventually_le_atBot (t - 4))).exists
  set h := (2 ^ j : ℝ)⁻¹ • translate (j * log 2) g
  have th : IsTest h := (hg.translate _).smul _
  have h₀ : 0 ≤ h := fun u => mul_nonneg (by positivity) (g₀ _)
  have high (u) (ne : h u ≠ 0) : u ∈ Ioc (t + j * log 2) (t + j * log 2 + w) := by
    obtain ⟨l, r⟩ := support (u - j * log 2) (right_ne_zero_of_mul ne)
    constructor <;> linarith
  replace le (u) : b u ≤ η / exp (2 * s) * exp u := (le u).trans_eq (by rw [exp_sub]; ring)
  have dg : IsLogDivisor g := .of_compact hg.regular g₀ hg.hasCompactSupport
  have dh : IsLogDivisor h := .of_compact th.regular h₀ th.hasCompactSupport
  have db : IsLogDivisor b := .of_le_exp sb.regular b₀ le low
  obtain ⟨ch, qh⟩ := isQuadratic_of_isTest (X := X) sq th h₀
  obtain ⟨cb, qb⟩ : IsQuadratic X b := by
    have both : IsQuadratic X (h + b) := by
      rw [← isQuadratic_add_conv sq (dh.add db) t₁ p₁, ← eq, isQuadratic_add_conv sq dg t₂ p₂]
      exact isQuadratic_of_isTest sq hg g₀
    obtain ⟨k, tk, k₀, above, -, zero⟩ := Weil.exists_tents_ge.choose_spec.2 s
    have c₀ : 0 ≤ η / exp (2 * s) := by positivity
    convert (both.sup_inf (isQuadratic_conv sq (tk.smul _) (smul_nonneg c₀ k₀)) (dh.add db)
      (isLogDivisor_conv (tk.smul _) (smul_nonneg c₀ k₀))).2 using 1
    funext u
    simp only [Weil.conv_smul_left, Pi.inf_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases e : h u = 0
    · rw [e, zero_add, min_eq_left]
      obtain hu | hu := le_total u s
      · grw [le, above u hu]
      · exact (low u hu).trans_le (mul_nonneg c₀ ((isLogDivisor_conv tk k₀).nonneg u))
    · have := (high u e).1
      rw [low u (by linarith), zero u (by linarith), mul_zero, add_zero]
      exact (min_eq_right (h₀ u)).symm
  have sum : Q g = polar g h + polar b g := by
    have n₁ := (t₁.isBalancedDivisor_conv_tent p₁).isNull
    have n₂ := (t₂.isBalancedDivisor_conv_tent p₂).isNull
    have := congrArg (polar g) eq
    rwa [Weil.polar_add_right dg.1 dg.1 n₂.1, Weil.polar_add_right dg.1 (dh.add db).1 n₁.1, n₁.polar_right,
      n₂.polar_right, add_zero, add_zero, Weil.polar_self, Weil.polar_add_right dg.1 dh.1 db.1,
      Weil.polar_comm g b] at this
  refine ⟨cb + ch + 2 * polar b h + K * exp (t + w) * Weil.deg b * M / 2 ^ j, fun x hx τ hτ q start => ?_⟩
  have τ₀ := hτ.1.le
  have xg := dg.smul hx.1 hx.2
  have τb := db.smul τ₀ hτ.2
  have τh := dh.smul τ₀ hτ.2
  have first := add (s := s) (t := t) (M := M) τb xg (fun u lt => by simp [low u lt.le])
    (fun u ne => support u (right_ne_zero_of_mul ne)) (by linarith)
    (fun u => (mul_le_of_le_one_left (g₀ u) hx.2).trans (le_of_abs_le (hM u))) (qb τ hτ) start
  have second := add (s := t + w) (t := t + j * log 2) (M := τ * ((2 ^ j)⁻¹ * M)) (τb.add xg) τh
    (fun u lt => by simp [low u (by linarith), not_not.1 fun ne => (support u ne).2.not_gt lt])
    (fun u ne => high u (right_ne_zero_of_mul ne)) (by linarith)
    (fun u => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_of_abs_le (hM _)) (by positivity)) τ₀)
    first (qh τ hτ)
  rw [add_smul, ← excessLE_add_conv sq (xg.add (dg.smul τ₀ hτ.2)) t₂ p₂ τ₀,
    show x • g + τ • g + τ • conv k₂ Weil.tent = τ • b + x • g + τ • h + τ • conv k₁ Weil.tent by
      linear_combination (norm := module) τ • eq, excessLE_add_conv sq ((τb.add xg).add τh) t₁ p₁ τ₀]
  refine second.mono ?_
  rw [Weil.polar_add_left τb.1 xg.1 τh.1, Weil.deg_add τb.1 xg.1, sum]
  simp only [Weil.polar_smul_left, Weil.polar_smul_right, Weil.deg_smul]
  have x₀ := hx.1
  linear_combination (τ * K * M) * light + τ * hη.le + (τ * x) * small + (τ * ε) * hx.2

theorem excessLE_of_isTest (hg : IsTest g) (g₀ : 0 ≤ g) : ExcessLE X (ofLog g) (Q g) := by
  refine (IsLogDivisor.of_compact hg.regular g₀ hg.hasCompactSupport).excessLE_of_forall fun ε pos => ?_
  obtain ⟨c, step⟩ := exists_excessLE_step (X := X) sq hg g₀ (show 0 < ε / 4 by positivity)
  obtain ⟨n, n₀, small⟩ := ((eventually_gt_atTop 0).and
    ((tendsto_const_div_atTop_nhds_zero_nat c).eventually_le_const (half_pos pos))).exists
  have key (i : ℕ) (le : i ≤ n) : ExcessLE X (ofLog ((i / n : ℝ) • g)) ((i / n) ^ 2 * Q g + i / n * ε) := by
    induction i with
    | zero => simpa using excessLE_zero
    | succ i ih =>
      rw [Nat.cast_succ, add_div]
      refine (step _ ⟨by positivity, div_le_one_of_le₀ (mod_cast by omega) (by positivity)⟩ (1 / n)
        ⟨by positivity, div_le_one_of_le₀ (mod_cast n₀) (by positivity)⟩ _ (ih (by omega))).mono ?_
      linear_combination (1 / n : ℝ) * small + (1 / n : ℝ) ^ 2 * Weil.Q_nonneg g
  simpa [n₀.ne'] using key n le_rfl

variable (X) in
theorem IsLogDivisor.excessLE (hA : IsLogDivisor A) : ExcessLE X (ofLog A) (Q A) := by
  obtain ⟨C, hC⟩ := hA.isDivisor
  obtain ⟨g, hg, lim⟩ := hA.regular.exists_test_below hA.nonneg
  refine excessLE_of_near hC fun ε pos => ?_
  obtain ⟨n, near, le⟩ := ((lim.tendsto_integral_abs.eventually_le_const pos).and
    (lim.tendsto_Q.eventually_le_const (lt_add_of_pos_right _ pos))).exists
  obtain ⟨test, g₀, below⟩ := hg n
  refine ⟨_, hC.of_le (measurable_ofLog test.regular.measurable) (ofLog_nonneg g₀) (ofLog_mono below), ?_,
    (excessLE_of_isTest sq test g₀).mono le⟩
  rw [← ofLog_map₂ (fun x y => |x - y|) (by simp), deg_ofLog]
  simpa only [Weil.deg, abs_sub_comm] using near

end FontaineMazurTheory.Heights

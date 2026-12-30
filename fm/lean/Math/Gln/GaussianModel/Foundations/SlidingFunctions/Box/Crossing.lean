import Gln.GaussianModel.Foundations.SlidingFunctions.Box.Basic
import Gln.GaussianModel.Foundations.SlidingFunctions.Box.Means
import Gln.GaussianModel.Foundations.SlidingFunctions.Levels.Defs
import Gln.GaussianModel.Foundations.Motives.Boxes.ThinAverages

noncomputable section
namespace GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real
open Integers (PrimePlace placesOver window)
variable {L : Lin} [World L] {ℓ N n : ℕ} [Fact ℓ.Prime] {R : Digits L ℓ} [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow}
  (T : Tower D Z) (c : Lead R) {M : Coefs ℓ} (B : Frame M) {ε : ℝ}

namespace Box

theorem eventually_good (M : Coefs ℓ) : ∀ᶠ p : Nat.Primes in cofinite, M.Good p :=
  eventually_primes_iff.2 (M.unramified.mp ((eventually_ne_atTop ℓ).mono fun _ n u p => ⟨p, n, u p⟩))

theorem eventually_log_pow (k : ℕ) {a : ℝ} (p : 0 < a) (C : ℝ) : ∀ᶠ n : ℕ in atTop, C * log n ^ k ≤ n ^ a :=
  (tendsto_natCast_atTop_atTop.eventually ((isLittleO_log_rpow_rpow_atTop k p).const_mul_left C).eventuallyLE).mono fun n h =>
    le_of_abs_le (by rwa [norm_of_nonneg (rpow_nonneg n.cast_nonneg a), rpow_natCast] at h)

theorem high_far : ∀ᶠ n in atTop, ∀ ξ, High n ξ → log n ^ 3 ≤ ξ :=
  (eventually_log_pow 3 (a := 1 / 4) (by simp) 1).mono fun _ h _ => le_trans (by rwa [one_mul] at h)

theorem eventually_high {Q : ℝ → Prop} (h : ∀ᶠ ξ in atTop, Q ξ) : ∀ᶠ n in atTop, ∀ ξ, High n ξ → Q ξ :=
  ((tendsto_rpow_atTop (y := 1 / 4) (by simp)).comp tendsto_natCast_atTop_atTop).eventually_forall_ge_atTop h

theorem far_cube : ∀ᶠ n : ℕ in atTop, log (n ^ 3 : ℕ) ^ 2 ≤ log n ^ 3 :=
  (eventually_log_ge 9).mono fun n h => by simp only [Nat.cast_pow, log_pow, Nat.cast_ofNat]; nlinarith [sq_nonneg (log n)]

theorem cube {Q : ℕ → Prop} (h : ∀ᶠ j in atTop, Q j) : ∀ᶠ n in atTop, Q (n ^ 3) := (tendsto_pow_atTop (by simp)).eventually h

abbrev gap (m : Z → L.SubspaceFlag) (h t : ℝ) (k : ℕ) (z : Z) (ω : PrimePlace L) : ℝ :=
  rampDist ω.2 (D.thick h (Z.pos z - t) ω) (T.avg m t z) (T.avg m t (z * T.θ ω ^ k))

theorem mean_gap_nonneg (m h t k z p) : 0 ≤ ∫ v, gap T m h t k z (p, v) ∂placesOver D p := integral_nonneg fun _ => rampDist_nonneg ..

variable [Averaging L]

theorem gap_le_mean : ∃ C > 0, ∀ N > 0, ∀ n, N + M.slack ≤ n → ∀ h > 0, ∀ t z p k, ∀ x ∈ Ioc 0 1,
    let f (z) := ∫ v, gap T (T.main c B N n 0) h t k z (p, v) ∂placesOver D p
    f z ≤ C * ((∫ z in unitBand Z (Z.pos z), f z) / x + x + exp (-Z.pos z / 4)) := by
  obtain ⟨C, C0, lip⟩ := T.lipschitz_box c B
  have i0 := index_pos M B.a
  refine ⟨(M.level B.a).index + 2 * C, by positivity, fun N N0 n l h h0 t z p k x ⟨x0, x1⟩ => ?_⟩
  intro f
  have m := T.marked_main c B N0 l .zero
  have b : BddReal f := by fun_prop
  let S := {w | Z.pos w ∈ Ico (Z.pos z) (Z.pos z + x) ∧ (T.galois z)⁻¹ * T.galois w ∈ M.level B.a}
  have s : S ⊆ unitBand Z (Z.pos z) := fun w k => ⟨k.1.1, by linarith [k.1.2]⟩
  have : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_of_le _ (Measure.restrict_mono s le_rfl)
  suffices ∀ w ∈ S, f z - 2 * C * (x + exp (-Z.pos z / 4)) ≤ f w by
    have := (mean_mono (μ := volume.restrict S) (ae_restrict_of_forall_mem ((Z.measurable_pos measurableSet_Ico).inter
      (isClopen_coset _ M _ _).2.measurableSet) this) (.const _) b).trans (setIntegral_mono_set b.integrable (.of_forall fun _ => mean_gap_nonneg ..) (.of_forall s))
    rw [setIntegral_const, volume_coset T.surjective _ _ _ measurableSet_Ico, volume_real_Ico_of_le (by linarith), add_sub_cancel_left, smul_eq_mul,
      ← le_div_iff₀' (by positivity), div_div_eq_mul_div, mul_div_right_comm] at this
    have n : 0 ≤ ∫ z in unitBand Z (Z.pos z), f z := integral_nonneg fun _ => mean_gap_nonneg ..
    linarith [show 0 ≤ C * ((∫ z in unitBand Z (Z.pos z), f z) / x) by positivity, show 0 ≤ (M.level B.a).index * (x + exp (-Z.pos z / 4)) by positivity]
  rintro w ⟨⟨a, a'⟩, g⟩
  obtain ⟨r, u, o, rfl⟩ : ∃ r u, Z.pos u = 0 ∧ u * (Z.real r * z) = w :=
    ⟨Z.pos (w * z⁻¹), Z.phase (w * z⁻¹), Z.pos_phase _, by rw [← mul_assoc, ← Z.real_comm, Z.real_mul_phase, inv_mul_cancel_right]⟩
  replace g : T.galois u ∈ M.level B.a := by simpa [map_real] using (M.normal_level _).mem_comm g
  have e : Z.pos (u * (Z.real r * z)) = r + Z.pos z := by simp [Z.pos_mul, o]
  have near (w) (k : Z.pos z ≤ Z.pos w) : d2 (T.box c B N n 0 t w) (T.box c B N n 0 t (Z.real r * w)) ≤ C * (x + exp (-Z.pos z / 4)) := by
    rw [Z.real_comm]; refine (lip N N0 n l t w r (by linarith)).trans ?_; gcongr; linarith
  refine le_trans (by linear; rfl) (mean_mono (f := fun v => gap T (T.main c B N n 0) h t k z (p, v) - 2 * C * (x + exp (-Z.pos z / 4)))
    ((ae_ord_pos D p).mono fun v v0 => ?_))
  have := Integers.log_prime_pos p
  refine le_trans ?_ (rampDist_mono v _ _ (thick_pos (ω := (p, v)) v0 h0 (Z.pos z - t)) (by unfold PrimeDivisors.thick; gcongr))
  simp only [gap, mul_assoc, T.box_zero_mul c B N0 l o g, rampDist_aut]
  grw [rampDist_triangle _ _ _ (T.box c B N n 0 t (Z.real r * z)), rampDist_le_l2Dist, near z le_rfl,
    rampDist_triangle _ _ _ (T.box c B N n 0 t (Z.real r * (z * T.θ (p, v) ^ k))), rampDist_le_l2Dist _ _ _ (T.box c B N n 0 t (z * _)), d2_comm,
    near _ (by simp [Z.pos_mul, T.pos_θ]; positivity)]
  linarith

variable [Values T]

theorem crossing_ramps (K : ℝ) (e : 0 < ε) : ∃ Λ > 0, ∃ η > 0, ∀ h > 0, ∀ᶠ j : ℕ in atTop, ∀ H m, T.Fine j H m → ∀ t, (∀ z, (T.avg m t z).MomentLE K) →
    ∀ ξ ≥ log j ^ 2, (∀ᶠ P in atTop, ∀ z, ξ ≤ Z.pos z → ∫ ω, gap T m (Λ * h) t 1 z ω ∂window D 1 P ≤ η) →
      ∀ p : Nat.Primes, inertia p ≤ H → ∀ k, ∫ z in unitBand Z ξ, ∫ v, gap T m h t k z (p, v) ∂placesOver D p ≤ ε := by
  obtain ⟨b, b0, tail⟩ := ((eventually_gt_atTop (0 : ℝ)).and (((tendsto_pow_atTop two_ne_zero).atTop_mul_const (r := (ε / 4) ^ 2) (by positivity)).eventually_ge_atTop K)).exists
  obtain ⟨d, d0, small⟩ := exists_pos_mul_lt (show 0 < ε / 4 by positivity) (4 * b / ε * 100)
  refine ⟨128 * b / d, by positivity, d / 2, by positivity, fun h h0 => ?_⟩
  filter_upwards [Values.crossing (T := T), eventually_cast_ge (4 * b * h), (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_le_const (show 0 < min d (4 * b * h) by positivity)]
    with j cross j1 j2 H m f t mom ξ far defect p g k
  have := f.1.marked
  rw [le_min_iff] at j2
  replace cross := cross H m f t _ ⟨j2.2, j1⟩ d j2.1 ξ far fun ξ' l => defect.frequently.mono fun P defect => by
    refine mean_le (fun _ => d) (ae_restrict_of_forall_mem (band_measurableSet ..) fun z k => ?_) (by linear; rfl)
    refine mean_le (fun ω => d / 8 + gap T m (128 * b / d * h) t 1 z ω) (window_ae fun p => (ae_liesOver D p).mono fun v o => ?_) ?_
    · have := Integers.log_prime_pos p; have := o.pos
      refine (reduced_le_rampDist₁ o.regular _ _ (thick_pos (ω := (p, v)) (a := 128 * b / d * h) this (by positivity) (Z.pos z - t))
        (thick_pos this (by positivity) _)).trans (add_le_add ?_ (by rw [gap, pow_one]; exact rampDist₁_le ..))
      simp only [PrimeDivisors.thick]; field_simp; norm_num
    · rw [mean_add (.const _) (by fun_prop), integral_const, smul_eq_mul]; grw [mass_le, defect z (l.le.trans k.1)]; linarith
  refine mean_le (fun z => ∫ v, 3 / 4 * ε + 4 * b / ε * flagDist v (D.thick (4 * b * h) (Z.pos z - t) (p, v)) (T.avg m t z)
    (T.avg m t (z * T.θ (p, v) ^ k)) ∂placesOver D p) (.of_forall fun z => mean_mono ((ae_liesOver D p).mono fun v o => ?_)) ?_
  · have tail (z) : √((T.avg m t z).sqTail (b ^ 2)) ≤ ε / 4 :=
      sqrt_le_iff.2 ⟨by positivity, Boxes.sqTail_le ((mom z).trans (by gcongr)) (by positivity) (by positivity)⟩
    have root (x) (p : 0 ≤ x) : √(4 * b * x) ≤ ε / 4 + 4 * b / ε * x := sqrt_le_iff.2 ⟨by positivity, le_trans (by field_simp; rfl) (four_mul_le_sq_add ..)⟩
    refine (rampDist_le_reduced o.regular _ _ (b := D.thick (4 * b * h) (Z.pos z - t) (p, v)) (thick_pos o.pos h0 _) b0 (by simp only [PrimeDivisors.thick, mul_assoc]; rfl)).trans ?_
    grw [tail, tail, ← flagDist, root _ (flagDist_nonneg ..)]; linarith
  · linear; grw [cross p g k]; linarith

theorem crossing_box (e : 0 < ε) : ∃ Λ > 0, ∃ η > 0, ∀ h > 0, ∀ᶠ n in atTop, ∀ N > 0, 10 * N ≤ n → ∀ t,
    (∀ z P, High n (Z.pos z) → High n P → ∫ ω, gap T (T.main c B N n 0) (Λ * h) t 1 z ω ∂window D 1 P ≤ η) →
      ∀ z, High n (Z.pos z) → ∀ p : Nat.Primes, M.Good p → ∀ k, ∫ v, gap T (T.main c B N n 0) h t k z (p, v) ∂placesOver D p ≤ ε := by
  obtain ⟨C, C0, point⟩ := gap_le_mean T c B
  obtain ⟨x, x0, small⟩ := exists_between (show 0 < min 1 (ε / C / 3) by positivity)
  obtain ⟨Λ, Λ0, η, η0, cross⟩ := crossing_ramps T ((8 * B.top) ^ 4 * gauss4) (mul_pos x0 x0)
  refine ⟨Λ, Λ0, η, η0, fun h h0 => ?_⟩
  filter_upwards [cube (cross h h0), T.fine_main c B, M.eventually_slack, high_far, far_cube, eventually_high (eventually_ge_atTop (-4 * log x))]
    with n cross fine l far cube tiny N N0 ten t defect z high p g k
  rw [lt_min_iff] at small
  refine (point N N0 n (l N ten) h h0 t z p k x ⟨x0, small.1.le⟩).trans ?_
  grw [cross _ _ (fine N N0 ten 0 .zero (isPlain_zero n) _ le_rfl) t (T.momentLE_box c B N0 (l N ten) .zero t) _ (cube.trans (far _ high))
    ((eventually_ge_atTop _).mono fun P k w l => defect w P (le_trans high l) k) p (g.inertia_le_level n) k,
    (le_log_iff_exp_le x0).1 (show -Z.pos z / 4 ≤ _ by linarith [tiny _ high]), mul_self_div_self, ← le_div_iff₀' C0]
  linarith

omit [Values T] in
theorem climb [Ladder T c M] (C : ℕ) (e : 0 < ε) : ∀ᶠ j : ℕ in atTop, ∀ N > 0, 10 * N ≤ j → ∀ h ∈ Icc ((j : ℝ) ^ C)⁻¹ (j ^ C), ∀ t,
    (∀ z, High j (Z.pos z) → ∀ p : Nat.Primes, M.Good p → ∫ v, gap T (T.main c B N j 0) h t 1 z (p, v) ∂placesOver D p ≤ ε / 5) →
      ∀ n ≥ j, ∀ z P, High n (Z.pos z) → High n P → ∫ ω, gap T (T.main c B N n 0) h t 1 z ω ∂window D 1 P ≤ ε := by
  obtain ⟨η, tiny, ladder⟩ := Ladder.window (T := T) (c := c) (M := M) B.top C
  filter_upwards [ladder, tiny.eventually_le (show 0 < ε / 5 by positivity), M.eventually_slack,
    eventually_high (Integers.eventually_primesIn (eventually_good M) 1)] with j ladder tiny l good N N0 ten h m t k n o z P a b
  have := T.marked_main c B N0 (l N ten) .zero
  have := T.marked_main c B N0 ((l N ten).trans o) .zero
  have down {ξ} : High n ξ → High j ξ := le_trans (by gcongr)
  have x := window_le (f := gap T (T.main c B N j 0) h t 1 z) (by unfold gap; fun_prop) fun p m => k z (down a) p (good P (down b) p m)
  have y := ladder N N0 ten n o _ _ (B.fits_style T.galois (by omega)) (B.fits_style T.galois (by omega)) h m t z P a b
  grw [mass_le] at x
  simp only [Tower.narrow, T.marks_style, gap, pow_one] at x y ⊢
  replace y := le_of_abs_le (abs_integral_le_integral_abs.trans y)
  rw [mean_sub (by fun_prop) (by fun_prop)] at y; linarith

end Box

namespace Tower
open Box
variable [Averaging L] [Values T]

theorem thin_box (A : ℕ) : ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, ∀ N > 0, 10 * N ≤ n → ∀ t z, log n ^ 3 ≤ Z.pos z → ∀ p : Nat.Primes, M.Good p → ∀ k : ℕ,
    ∫ v, rampDist v (D.thick ((n : ℝ) ^ C)⁻¹ (Z.pos z - t) (p, v)) (T.box c B N n 0 t z) (T.box c B N n 0 t (z * T.θ (p, v) ^ k)) ∂placesOver D p ≤
      ((n : ℝ) ^ A)⁻¹ := by
  obtain ⟨K, K0, point⟩ := gap_le_mean T c B
  obtain ⟨C, thin⟩ := Values.thin (T := T) (A + 1)
  use 3 * C
  filter_upwards [cube thin, T.fine_main c B, M.eventually_slack, far_cube, eventually_cast_ge (3 * K + 1), eventually_log_ge (4 * (A + 1))]
    with n thin fine l cube big log N N0 ten t z far p g k
  have n1 : (1 : ℝ) ≤ n := by linarith
  have := thin _ _ (fine N N0 ten 0 .zero (isPlain_zero n) _ le_rfl) t _ (cube.trans far) p (g.inertia_le_level n) k
  simp only [Nat.cast_pow, ← pow_mul] at this
  refine (point N N0 n (l N ten) _ (by positivity) t z p k ((n : ℝ) ^ (A + 1))⁻¹ ⟨by positivity, by bound⟩).trans ?_
  have e : exp (-Z.pos z / 4) ≤ ((n : ℝ) ^ (A + 1))⁻¹ := by
    have : 1 ≤ Real.log n := by linarith [A.cast_nonneg (α := ℝ)]
    rw [← le_log_iff_exp_le (by positivity), log_inv, log_pow]; push_cast; nlinarith [pow_le_pow_right₀ this (show 2 ≤ 3 by simp)]
  dsimp only [gap]
  grw [this, e, ← pow_le_pow_right₀ n1 (show A + 1 + (A + 1) ≤ 3 * (A + 1) by omega)]
  simp only [pow_add, pow_one]; field_simp; linarith

theorem fixed_box [Ladder T c M] (N0 : 0 < N) (e : 0 < ε) : ∃ h > 0, ∀ᶠ n in atTop, ∀ t z, High n (Z.pos z) → ∀ p : Nat.Primes, M.Good p → ∀ k : ℕ,
    ∫ v, rampDist v (D.thick h (Z.pos z - t) (p, v)) (T.box c B N n 0 t z) (T.box c B N n 0 t (z * T.θ (p, v) ^ k)) ∂placesOver D p ≤ ε := by
  obtain ⟨Λ, Λ0, η, η0, cross⟩ := crossing_box T c B e
  obtain ⟨C, thin⟩ := T.thin_box c B 1
  obtain ⟨j, thin, climb, far, ten, small⟩ := (thin.and <| (climb T c B C η0).and <| high_far.and <| (eventually_ge_atTop (10 * N)).and <|
    (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_le_const (show 0 < η / 5 by positivity)).exists
  have j1 : (1 : ℝ) ≤ j ^ C := one_le_pow₀ (by norm_cast; omega)
  have h0 : 0 < ((j : ℝ) ^ C)⁻¹ / Λ := by positivity
  refine ⟨_, h0, (cross _ h0).mp ((eventually_ge_atTop j).mono fun n o cross t => cross N N0 (ten.trans o) t ?_)⟩
  rw [mul_div_cancel₀ _ Λ0.ne']
  exact climb N N0 ten _ ⟨le_rfl, (inv_le_one_of_one_le₀ j1).trans j1⟩ t (fun z h p g => (thin N N0 ten t z (far _ h) p g 1).trans (by rwa [pow_one])) n o

end GaussianFoundations.SlidingFunctions.Tower

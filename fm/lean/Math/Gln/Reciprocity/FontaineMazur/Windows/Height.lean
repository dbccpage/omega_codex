import Gln.Reciprocity.FontaineMazur.Windows.FullVectors
import Gln.Reciprocity.FontaineMazur.Windows.TamePaths
import Gln.Reciprocity.FontaineMazur.Windows.DigitProfileApproximation
import Gln.Reciprocity.FontaineMazur.Windows.Height.PowerSaving

open Filter Topology NumberField IsDedekindDomain Discrete CatZeroCone EuclideanCone ModP FiltrationCone
open Real (exp log)
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace FontaineMazurTheory.Window

variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F} {ι κ α β : Type} [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

open DigitProfile

variable {a : κ → DigitProfile} {U : SampleSpace → κ → 𝓞 F} {s η lo hi : ℝ}

section Interval
variable (bound : RampSharpHeightBound X s (η ^ 3)) (hs : 0 ≤ s) (η0 : 0 < η) (η1 : η ^ 2 ≤ 1 / 2) {U : SampleSpace → Unit → 𝓞 F}
  (small : ∀ o k, house (U o k : F) ≤ exp s) (pos : 0 < lo) (le : lo ≤ hi) (full : X.HasFullNorm (fun _ => window 1 lo hi) U)
include bound hs η0 η1 small pos le full

theorem RampSharpHeightBound.thin (thin : (1 - η ^ 2) * hi ≤ lo) :
    NearHeightLE (3 * η ^ 3) (X.digitPoint (fun _ => window 1 lo hi) U) (s * (hi - lo + η ^ 3 * hi)) := by
  have pos' := pos.trans_le le
  have both : X.HasFullNorm ((fun _ => window 1 lo hi) + fun _ => firstDigitRamp lo hi) U :=
    full.of_le_smul (exists_le_smul_window fun _ : Unit => (isSupportedIn_window _ _ _).add (isSupportedIn_firstDigitRamp lo hi)).choose_spec
  have own : X.HasFullNorm (fun _ => firstDigitRamp lo hi) U := both.of_le fun _ _ _ => le_add_self
  have norm : logInner (firstDigitRamp lo hi) (firstDigitRamp lo hi) = (hi ^ 2 - lo ^ 2) / 2 :=
    (logInner_eq_intervalIntegral pos le (isSupportedIn_firstDigitRamp _ _) _ fun μ a b => by simp [firstDigitRamp_apply pos.le, a, b]).trans integral_id
  have coe := Real.coe_toNNReal _ (inv_pos.2 pos').le
  refine (((bound lo hi U pos le (by nlinarith) own small).smul hi⁻¹.toNNReal).of_dist_le (r' := 2 * η ^ 3)
    (le_of_sq_le_sq ?_ (by positivity))).mono (by rw [coe]; field_simp; norm_num) ?_
  · have x0 : 0 ≤ 1 - lo / hi := sub_nonneg.2 ((div_le_one pos').2 le)
    have x1 : 1 - lo / hi ≤ η ^ 2 := by linarith [(le_div_iff₀ pos').2 thin]
    have series := (neg_le_abs _).trans (Real.abs_log_sub_add_sum_range_le (x := 1 - lo / hi) (by rw [abs_of_nonneg x0]; linarith) 2)
    rw [abs_of_nonneg x0] at series
    refine le_of_eq_of_le ?_ (series.trans (le_of_le_of_eq (b := (η ^ 2) ^ 3 / (1 / 4)) (by gcongr; linarith) (by ring)))
    rw [dist_comm, dist_sq_eq, EuclideanCone.norm_smul, mul_pow, own.norm_sq_eq, full.norm_sq_eq, EuclideanCone.inner_smul_right, both.inner_digitPoint, coe]
    simp [profileInner, norm, logInner_window_self pos le, logInner_window_firstDigitRamp pos le_rfl le le_rfl, Finset.sum_range_succ, Real.log_div, pos.ne', pos'.ne']
    field_simp
    ring
  · rw [coe, norm, inv_mul_le_iff₀ pos']
    linear_combination s / 2 * sq_nonneg (hi - lo)

theorem RampSharpHeightBound.interval (N : ℕ) (short : (1 - η ^ 2) ^ (N + 1) * hi ≤ lo) :
    NearHeightLE ((N + 1) * (3 * η ^ 3)) (X.digitPoint (fun _ => window 1 lo hi) U) (s * (hi - lo + η * hi)) := by
  induction N using Nat.strong_induction_on generalizing hi with | _ N ih
  have pos' := pos.trans_le le
  obtain thin | thick := le_or_gt ((1 - η ^ 2) * hi) lo
  · exact (bound.thin hs η0 η1 small pos le full thin).mono (le_mul_of_one_le_left (by positivity) (by simp)) (by gcongr; nlinarith)
  obtain _ | N := N
  · exact (thick.not_ge (by simpa using short)).elim
  have mid : (1 - η ^ 2) * hi ≤ hi := by nlinarith [sq_nonneg η]
  have eq : (fun _ : Unit => window 1 lo hi) = (fun _ => window 1 lo _) + fun _ => window 1 _ hi :=
    funext fun _ => (window_add_adjacent thick.le mid).symm
  rw [eq] at full ⊢
  rw [full.digitPoint_add]
  exact ((ih N N.lt_succ_self thick.le (full.of_le fun _ _ _ => le_self_add) (by rwa [← mul_assoc])).coneAdd
    (bound.thin hs η0 η1 small (pos.trans thick) mid (full.of_le fun _ _ _ => le_add_self) le_rfl)).mono (by push_cast; linarith) (by linarith)

end Interval

variable (X) in
theorem exists_rate : ∃ c > (0 : ℝ), ∀ᶠ s : ℝ in atTop, ∀ (lo hi : ℝ) (U : SampleSpace → Unit → 𝓞 F), 0 < lo → lo ≤ hi →
    X.HasFullNorm (fun _ => .window 1 lo hi) U → (∀ o k, house (U o k : F) ≤ exp s) →
    NearHeightLE ((1 + log (hi / lo)) * s ^ (-c)) (X.digitPoint (fun _ => .window 1 lo hi) U)
      (s * (hi - lo + hi * s ^ (-c))) := by
  obtain ⟨c, hc, bound⟩ := exists_rampSharpHeightBound X
  refine ⟨c / 6, by positivity, ?_⟩
  filter_upwards [bound, eventually_gt_atTop 0, (tendsto_rpow_neg_atTop (y := c / 6) (by positivity)).eventually_le_const
    (show (0 : ℝ) < 1 / 3 by norm_num)] with s bound hs e1 lo hi U pos le full small
  have e0 := Real.rpow_pos_of_pos hs (-(c / 6))
  rw [show s ^ (-c) = ((s ^ (-(c / 6))) ^ 2) ^ 3 by rw [← pow_mul, ← Real.rpow_mul_natCast hs.le]; norm_num] at bound
  generalize s ^ (-(c / 6)) = e at *
  have pos' := pos.trans_le le
  have L0 := Real.log_nonneg ((one_le_div pos).2 le)
  have e2 : e ^ 2 ≤ e / 3 := by nlinarith
  have half : (e ^ 2) ^ 2 ≤ 1 / 2 := by grw [e1]; norm_num
  refine (bound.interval hs.le (by positivity) half small pos le full ⌊log (hi / lo) / (e ^ 2) ^ 2⌋₊ ?_).mono ?_ (by rw [mul_comm hi]; gcongr; linarith)
  · grw [pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg _), ← Real.exp_nat_mul, mul_neg, Nat.cast_succ, ← Nat.lt_floor_add_one,
      div_mul_cancel₀ _ (by positivity), Real.exp_neg, Real.exp_log (by positivity), inv_div, div_mul_cancel₀ _ pos'.ne']
  · calc _ ≤ (log (hi / lo) / (e ^ 2) ^ 2 + 1) * (3 * (e ^ 2) ^ 3) := by grw [Nat.floor_le (by positivity)]
      _ = ((e ^ 2) ^ 2 + log (hi / lo)) * (3 * e ^ 2) := by field_simp; ring
      _ ≤ _ := by gcongr (?_ + _) * ?_ <;> linarith

theorem path_single (hU : IsLocal U) (k : κ) (b : DigitProfile) :
    path X (Pi.single k b) U = path X (fun _ : Unit => b) fun o _ => U o k := funext fun u => by
  rw [path, ← X.digitPoint_comp (.punit k) hU (by simp +contextual [Function.Embedding.punit, eq_comm])]
  exact congrArg₂ _ (funext fun _ => by simp [Function.Embedding.punit]) rfl

theorem AlwaysFull.of_isSupportedIn (h : AlwaysFull X (fun _ => window 1 lo hi) U) (inside : ∀ k, (a k).IsSupportedIn 1 lo hi) :
    AlwaysFull X a U := h.of_le_smul (exists_le_smul_window inside).choose_spec

omit [DecidableEq κ] in
theorem AlwaysFull.path_add {b : κ → DigitProfile} (h : AlwaysFull X (a + b) U) : path X (a + b) U = fun u => path X a U u ∔ path X b U u :=
  funext fun u => HasFullNorm.digitPoint_add (a := fun k => dilate u (a k)) (b := fun k => dilate u (b k)) (h.full u)

variable (X) in
theorem eventually_nearHeightLE_of_window (pos : 0 < lo) (inside : ∀ k, (a k).IsSupportedIn 1 lo hi) : ∀ ε > (0 : ℝ), ∀ᶠ s : ℝ in atTop,
    ∀ U, AlwaysFull X (fun _ => window 1 lo hi) U → (∀ o k, house (U o k : F) ≤ exp s) → ∀ u,
    NearHeightLE ε (path X a U u) ((profileInner a (fun _ => firstDigitRamp lo hi) + ε) * s * exp u) := by
  revert a
  refine @profile_induction _ _ _ _ _ pos _ (fun ε hε => ?_) (fun k l h t h1 h2 h3 ε hε => ?_) (fun a b inside _ ha hb ε hε => ?_)
    fun a b inside weak strong hb ε hε => ?_
  · filter_upwards [eventually_ge_atTop 0] with s hs U _ _ u
    have := profileInner_nonneg (0 : κ → _) fun _ => firstDigitRamp lo hi
    rw [show path X 0 U u = 0 from X.digitPoint_zero]
    exact NearHeightLE.mono heightLE_zero hε.le (by positivity)
  · obtain ⟨c, hc, rate⟩ := exists_rate X
    have tiny (A : ℝ) := ((tendsto_rpow_neg_atTop hc).const_mul A).eventually_le_const (show A * 0 < ε by simpa)
    filter_upwards [rate, eventually_ge_atTop 0, tiny (t * (1 + log (h / l))), tiny (t * h)] with s rate hs t1 t2 U full small u
    have own := ((full.comp (e := fun _ : Unit => k) fun _ _ _ => rfl).of_le fun _ => window_mono h1 h3).full u
    rw [show path X (t • Pi.single k (window 1 l h)) U u = t • path X (Pi.single k (window 1 l h)) U u from
      X.digitPoint_smul (a := fun j => dilate u (Pi.single (M := fun _ => DigitProfile) k (window 1 l h) j)) t,
      path_single full.isLocal, path, profileInner_comm, profileInner_smul_right, profileInner_comm, profileInner,
      Fintype.sum_eq_single k (by simp +contextual [logInner]), Pi.single_eq_same, logInner_window_firstDigitRamp pos h1 h2 h3]
    rw [dilate_window] at own ⊢
    refine ((rate _ _ _ (mul_pos (pos.trans_le h1) (Real.exp_pos u)) (by gcongr) own fun _ _ => small ..).smul t).mono ?_ ?_
    · rwa [mul_div_mul_right _ _ (Real.exp_ne_zero u), ← mul_assoc]
    · linear_combination s * exp u * t2
  · filter_upwards [ha _ (half_pos hε), hb _ (half_pos hε)] with s ha hb U full small u
    rw [(full.of_isSupportedIn inside).path_add, profileInner_add_left fun k => (inside k).isCompactlySupported pos]
    exact ((ha U full small u).coneAdd (hb U full small u)).mono (by linarith) (by linarith)
  obtain ⟨n, h1, h2⟩ := (((weak fun _ => firstDigitRamp lo hi).eventually_le_const (lt_add_of_pos_right _ (half_pos hε))).and
    (strong.eventually_le_const (pow_pos (half_pos hε) 2))).exists
  filter_upwards [hb n _ (half_pos hε), eventually_ge_atTop 0] with s hb hs U full small u
  refine ((hb U full small u).of_dist_le (le_of_sq_le_sq (h2.trans_eq' ?_) (half_pos hε).le)).mono (by linarith) (by linear_combination s * exp u * h1)
  have both := full.of_isSupportedIn (inside n)
  have inner {c d} (hc : c ≤ a + b n) (hd : d ≤ a + b n) : ⟪path X c U u, path X d U u⟫ = profileInner c d :=
    ((both.full u).inner_digitPoint_of_le (fun k => dilate_mono u (hc k)) fun k => dilate_mono u (hd k)).trans (profileInner_dilate (both.of_le hc).oneDigit u d)
  have left : a ≤ a + b n := fun _ _ _ => le_self_add
  have right : b n ≤ a + b n := fun _ _ _ => le_add_self
  simp only [dist_sq_eq, ← EuclideanCone.inner_self, inner, left, right]

variable (X) in
theorem eventually_nearHeightLE (ha : ∀ k, OneDigit (a k)) {ε : ℝ} (pos : 0 < ε) : ∀ᶠ s : ℝ in atTop, ∀ U u,
    X.HasFullNorm (fun k => dilate u (a k)) U → (∀ o k, house (U o k : F) ≤ exp s) →
    NearHeightLE ε (path X a U u) ((∑ k, lebesgueWeight (a k) + ε) * s * exp u) := by
  obtain ⟨lo, low, n, inside⟩ := exists_isSupportedIn ha
  obtain ⟨ϱ, bounded⟩ := exists_le_smul_one a
  rw [← show profileInner a (fun _ => firstDigitRamp lo (2 ^ n * lo)) = ∑ k, lebesgueWeight (a k) from Finset.sum_congr rfl fun k _ =>
    logInner_eq_lebesgueWeight fun j μ ne => (firstDigitRamp_apply low.le ..).trans (if_pos (by simpa using inside k ne))]
  filter_upwards [(tendsto_atTop_add_const_right _ 1 tendsto_id).eventually (eventually_nearHeightLE_of_window X low inside _ (half_pos pos)),
    Real.tendsto_exp_atTop.eventually_ge_atTop (2 ^ n : ℕ),
    (tendsto_id.const_mul_atTop (half_pos pos)).eventually_ge_atTop (profileInner a (fun _ => firstDigitRamp lo (2 ^ n * lo)) + ε / 2)]
    with s main wide large U u full small
  simp only [id] at main large
  obtain ⟨E, hE, fresh⟩ := full.isLocal.exists_uniform_independent (κ → ZMod (2 ^ n))
  have factors : (fun o k => ((E o k).val : 𝓞 F)).FactorsThrough E := fun _ _ e => by simp only [e]
  rw [path, ← full.condProj_digitPoint_add_coneAdd_info fresh factors .rfl (dilate_le_smul bounded u)]
  refine (((main _ ((alwaysFull_val Nat.prime_two low (fun _ => isSupportedIn_window _ _ _) hE).add_of_independent (fresh.mono factors .rfl))
    (fun o k => ?_) u).coneAdd_smul (heightLE_info_zero E) ϱ).condProj U).mono (by linarith) (by linear_combination exp u * large)
  have : house ((E o k).val : F) ≤ exp s := by
    grw [← Int.cast_natCast, house_intCast, Nat.abs_cast, Int.cast_natCast, (E o k).val_le, wide]
  refine (house_add_le ((E o k).val : F) (U o k)).trans ?_
  grw [this, small, Real.exp_add, ← Real.add_one_le_exp 1]
  linarith

open scoped House in
theorem AlwaysFull.isTame (h : AlwaysFull X a U) : IsTame (path X a U) := by
  have short {a} (h : AlwaysFull X a U) {lo} (pos : 0 < lo) (inside : ∀ k, (a k).IsSupportedIn 1 lo (3 * lo)) : IsTame (path X a U) := by
    refine ⟨inferInstance, fun ε hε => ?_, fun ε hε => ?_⟩
    · obtain ⟨ϱ, le⟩ := exists_le_smul_window inside
      obtain ⟨t, ht⟩ := ((Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (2 * ϱ : ℝ)).eventually_le_const (show _ < ε by simpa)).exists
      exact ⟨_, fun u => ((h.full u).dist_truncate_le (n := 1) (ϱ := ϱ) (t := t) (mul_pos pos (Real.exp_pos u))
        (fun k => by simpa [dilate_window, mul_assoc] using dilate_mono u (le k)) (Real.le_coe_toNNReal _)).trans ht⟩
    obtain ⟨B, hB⟩ := (h.isLocal.comp (‖·‖)).finite_range.bddAbove
    obtain ⟨s, main, large⟩ := ((eventually_nearHeightLE X h.oneDigit hε).and (Real.tendsto_exp_atTop.eventually_ge_atTop B)).exists
    exact ⟨_, fun u => main U u (h.full u) fun o k => (norm_le_pi_norm (U o) k).trans ((hB ⟨o, rfl⟩).trans large)⟩
  obtain ⟨lo, pos, n, inside⟩ := exists_isSupportedIn h.oneDigit
  induction n generalizing a with
  | zero => exact short h pos fun k => (inside k).mono le_rfl le_rfl (by linarith)
  | succ n ih =>
    have mid : 0 < 2 ^ n * lo := by positivity
    have eq : a = (fun k => (a k).indicator (.Iic (2 ^ n * lo)) measurableSet_Iic) + fun k => (a k).indicator _ (measurableSet_Iic (a := 2 ^ n * lo)).compl :=
      funext fun k => profile_ext fun j μ => (Set.indicator_self_add_compl_apply ..).symm
    rw [eq] at h ⊢
    rw [h.path_add]
    refine (ih (h.of_le fun _ _ _ => le_self_add) fun k j μ ne => ?_).coneAdd (short (h.of_le fun _ _ _ => le_add_self) mid fun k j μ ne => ?_) <;>
      obtain ⟨mem, ne⟩ := Set.indicator_apply_ne_zero.1 ne <;> obtain ⟨h1, h2, h3⟩ := inside k ne
    exacts [⟨h1, h2, mem⟩, ⟨h1, not_le.1 mem, by rw [pow_succ] at h3; linarith⟩]

end FontaineMazurTheory.Window

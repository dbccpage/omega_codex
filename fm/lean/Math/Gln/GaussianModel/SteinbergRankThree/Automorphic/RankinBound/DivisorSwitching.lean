import Gln.GaussianModel.SteinbergRankThree.Automorphic.SecondMoment.DyadicMoments
import Gln.GaussianModel.SteinbergRankThree.Automorphic.LargeSieve.Basic

noncomputable section

namespace SteinbergRankThree.Analysis.Rankin

open NumberField Filter Topology MeasureTheory Finset Real Module ComplexConjugate
open ENNReal (ofReal)
open Automorphic (mem_ideals absNorm_pos ideals_mono)
open Sieve hiding total Normal continuous_poly
open scoped Classical ENNReal

variable {F : Type} [Field F] [NumberField F] (S : Finset (Place F)) {k : (InfinitePlace F → ℝ) → ℂ} {w : ℝ → ℂ} {τ ε K : ℝ} {ρ : Ideal (𝓞 F) → ℝ}

def avoid (X : ℝ) : Finset (Ideal (𝓞 F)) := {𝔮 ∈ ideals F X | ∀ v ∈ S, ¬v.asIdeal ∣ 𝔮}

theorem tendsto_avoid : ∃ c > 0, Tendsto (fun X : ℝ => #(avoid S X) / X) atTop (𝓝 c) := by
  induction S using Finset.induction with
  | empty => exact ⟨_, dedekindZeta_residue_pos F, (Ideal.tendsto_norm_le_div_atTop₀ F).congr fun X => by
      rw [← Nat.card_eq_finsetCard]; congr 2
      exact Nat.card_congr ((Equiv.subtypeSubtypeEquivSubtypeInter _ fun 𝔫 : Ideal (𝓞 F) => 𝔫.absNorm ≤ X).trans (.subtypeEquivRight (by simp [avoid, mem_ideals])))⟩
  | insert v S o ih =>
    obtain ⟨c, p, h⟩ := ih
    have n := Automorphic.two_le_pnorm v
    refine ⟨_, sub_pos.2 (div_lt_self p (by linarith)), (h.sub ((h.comp (tendsto_id.atTop_div_const (two_pos.trans_le n))).div_const (pnorm v))).congr fun X => ?_⟩
    have e := Automorphic.sum_ideals_mul v.ne_bot (g := fun 𝔮 => (if ∀ v ∈ S, ¬v.asIdeal ∣ 𝔮 then 1 else 0) - if ∀ u ∈ insert v S, ¬u.asIdeal ∣ 𝔮 then (1 : ℝ) else 0)
      (by simp +contextual) X
    have s (𝔮) : (∀ u ∈ S, ¬u.asIdeal ∣ v.asIdeal * 𝔮) ↔ ∀ u ∈ S, ¬u.asIdeal ∣ 𝔮 := forall₂_congr fun u m => by simp [u.prime.dvd_mul, ne_of_mem_of_not_mem m o]
    have z (𝔮) : ¬∀ u ∈ insert v S, ¬u.asIdeal ∣ v.asIdeal * 𝔮 := by simp
    simp only [s, z, ↓reduceIte, sub_zero, sum_sub_distrib, sum_boole] at e
    simp only [Function.comp_apply, id, avoid, pnorm] at n ⊢
    rw [← e]; field_simp; ring

theorem exists_testFunction_sum_lower_bound : ∃ w : ℝ → ℂ, IsTest w ∧ (∀ x, ‖w x‖ ≤ 1 ∧ (w x ≠ 0 → x ∈ Set.Icc (-3) 0)) ∧
    ∃ c > 0, ∀ᶠ Q : ℝ in atTop, c * Q ≤ ‖∑ 𝔮 ∈ avoid S Q, w (log (𝔮.absNorm / Q))‖ := by
  let b : ContDiffBump (-1.5 : ℝ) := ⟨0.5, 1.5, by norm_num, by norm_num⟩
  obtain ⟨c, p, h⟩ := tendsto_avoid S
  have t (x) := (h.comp (tendsto_id.const_mul_atTop (exp_pos x))).const_mul (exp x)
  have pos : 0 < exp (-1) * c - exp (-2) * c := sub_pos.2 (by gcongr; simp)
  refine ⟨(b ·), ⟨Complex.ofRealCLM.contDiff.comp b.contDiff, b.hasCompactSupport.comp_left Complex.ofReal_zero⟩,
    fun x => ⟨by simpa [abs_of_nonneg b.nonneg] using b.le_one, fun n => ?_⟩, _, half_pos pos, ?_⟩
  · have : |x - -1.5| < 1.5 := not_le.1 fun l => n (by simpa using b.zero_of_le_dist l)
    constructor <;> linarith [abs_lt.1 this]
  filter_upwards [((t (-1)).sub (t (-2))).eventually_const_le (half_lt_self pos), eventually_gt_atTop 0] with Q le q
  have mono {X Y} (l : X ≤ Y) : avoid S X ⊆ avoid S Y := filter_subset_filter _ (ideals_mono l)
  rw [← Complex.ofReal_sum, Complex.norm_real]
  grw [← le_norm_self, ← sum_le_sum_of_subset_of_nonneg ((sdiff_subset (t := avoid S (exp (-2) * Q))).trans (mono (mul_le_of_le_one_left q.le (exp_le_one_iff.2 neg_one_lt_zero.le))))
    fun _ _ _ => b.nonneg, ← card_nsmul_le_sum _ _ (1 : ℝ), nsmul_eq_mul, cast_card_sdiff (mono (by gcongr; simp)), le]
  · dsimp; field_simp; rfl
  intro 𝔮 m
  simp only [Finset.mem_sdiff, avoid, mem_filter, mem_ideals, ← div_le_iff₀ q] at m
  simp only [← log_le_iff_le_exp (div_pos (absNorm_pos m.1.1.1) q)] at m
  exact (b.one_of_mem_closedBall (show |_| ≤ (0.5 : ℝ) from abs_le.2 ⟨by linarith [not_le.1 fun l => m.2 ⟨⟨m.1.1.1, l⟩, m.1.2⟩], by linarith [m.1.1.2]⟩)).ge

def Small (τ K : ℝ) (ρ : Ideal (𝓞 F) → ℝ) (X : ℝ) (a : Ideal (𝓞 F) → ℂ) : Prop :=
  ∀ 𝔡 ≠ ⊥, ∀ 𝔨 ≠ ⊥, total ⊤ (fun ψ t => ‖part X a 𝔡 𝔨 ψ t‖ ^ 2 / condAt ψ t ^ (1 + τ)) ≤ ofReal (K * (ρ 𝔡 * ρ 𝔨))

structure Large (Q : ℝ) (𝔡 𝔨 : Ideal (𝓞 F)) (ψ : Hecke F) : Prop where
  even : ψ.n = 0
  coprime : ∀ v ∈ S, ¬v.asIdeal ∣ ψ.𝔪
  le : 𝔡.absNorm * 𝔨.absNorm * ψ.𝔪.absNorm ≤ Q
  ge : Q ≤ exp 3 * (𝔡.absNorm * 𝔨.absNorm * ψ.𝔪.absNorm)

def defect (N : ℕ) (Q X : ℝ) (a b : Ideal (𝓞 F) → ℂ) (x : Ideal (𝓞 F) × Ideal (𝓞 F)) : ℝ≥0∞ := total (Large S Q x.1 x.2) fun ψ t =>
  |‖part X a x.1 x.2 ψ t‖ ^ 2 - ‖part X b x.1 x.2 ψ t‖ ^ 2| / (x.1.absNorm * totient (x.2 * ψ.𝔪) * archSize ψ t ^ N)

variable [HasHeckeFamilyEstimates F]

theorem total_shift {f : Hecke F → ℝ → ℂ} (c : ∀ ψ, Continuous (f ψ)) {Y : ℝ} (y : 0 ≤ Y) (p : 0 ≤ τ) (z : 0 ≤ K) (u)
    (h : total ⊤ (fun ψ t => ‖f ψ t‖ ^ 2 / condAt ψ t ^ τ) ≤ ofReal K) :
    Sieve.total Y (fun ψ t => ‖f ψ t‖ * ‖f ψ (t + u)‖) ≤ (Y * (1 + |u|) ^ finrank ℚ F) ^ τ * K := by
  refine (le_norm_self _).trans ((ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ?_)
  grw [ofReal_norm, ENNReal.ofReal_mul (by positivity), ← h, total, ← ENNReal.sum_le_tsum (below F Y), Sieve.total, enorm_sum_le, mul_sum]
  gcongr with ψ m
  obtain ⟨a, b, -⟩ := HasHybrid.mem_below.1 m
  have pos (t) : 0 < condAt ψ t := mul_pos (absNorm_pos ψ.ne_bot) (archSize_pos ψ t)
  let g (t) := ‖f ψ t‖ ^ 2 / condAt ψ t ^ τ
  let D := (Y * (1 + |u|) ^ finrank ℚ F) ^ τ
  have le (t) (l : condAt ψ t ≤ Y * (1 + |u|) ^ finrank ℚ F) : ‖f ψ t‖ ^ 2 ≤ D * g t := by
    have := pos t
    simp only [D, g]; grw [← l]; exact le_of_eq (by field_simp)
  have := c ψ
  simp only [show Normal ψ from ⟨a, b.1, b.2⟩, Pi.top_apply, Prop.top_eq_true, and_self, ↓reduceIte]
  calc _ ≤ ∫⁻ t, ofReal (D / 2 * g t) + ofReal (D / 2 * g (t + u)) := (enorm_integral_le_lintegral_enorm _).trans <|
      (setLIntegral_mono' (Second.isCompact_low ψ Y).measurableSet fun t (l : condAt ψ t ≤ Y) => ?_).trans (setLIntegral_le_lintegral ..)
    _ = _ := by
      rw [lintegral_add_left (by unfold g condAt; fun_prop), lintegral_add_right_eq_self fun t => ofReal (D / 2 * g t)]
      have d : 0 ≤ D / 2 := by positivity
      simp only [ENNReal.ofReal_mul d, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← add_mul, ← ENNReal.ofReal_add d d, add_halves]; rfl
  grw [← ofReal_norm, ← ENNReal.ofReal_add_le, norm_of_nonneg (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  linarith [le t (l.trans (le_mul_of_one_le_right y (one_le_pow₀ (by simp)))), sq_nonneg (‖f ψ t‖ - ‖f ψ (t + u)‖),
    le (t + u) (by grw [← l, condAt, Second.archSize_add, ← mul_assoc]; rfl)]

theorem off_le (a : IsTest k) (b : IsTest w) (p : 0 ≤ τ) (e : 0 < ε) (z : 0 ≤ K) (r : ∀ 𝔫, 0 ≤ ρ 𝔫) (sum : Summable fun 𝔫 => ρ 𝔫 / (𝔫.absNorm : ℝ) ^ (1 + τ)) :
    ∃ C ≥ 0, ∀ Q ≥ 1, ∀ X ≥ 1, ∀ c, Small τ K ρ X c → ‖∑' 𝔮 : Ideal (𝓞 F), if 𝔮 ≠ ⊥ ∧ ∀ v ∈ S, ¬v.asIdeal ∣ 𝔮 then
      w (log (𝔮.absNorm / Q)) * (pair k X c c 𝔮 - pair k X c c ⊥) else 0‖ ≤ C * (X ^ ε * (X / Q) ^ τ) := by
  obtain ⟨N, n⟩ := exists_nat_ge (1 + τ)
  obtain ⟨C, _, h⟩ := HasSwitch.out S (finrank ℚ F * N) a b ε e
  have pos (𝔫) : 0 ≤ ρ 𝔫 / (𝔫.absNorm : ℝ) ^ (1 + τ) := by positivity [r 𝔫]
  obtain ⟨V, sum⟩ := sum
  have := sum.nonneg pos
  refine ⟨C * K * V * V, by positivity, fun Q q X x c s => ?_⟩
  have := h Q q X x c c (fun 𝔡 𝔨 => K * (ρ 𝔡 * ρ 𝔨) * (X / Q / (𝔡.absNorm * 𝔨.absNorm)) ^ τ) (fun 𝔡 d 𝔨 k Y y u => ?_) 1
  · simp only [one_mul] at this
    have le (T) := sum_le_hasSum T (fun 𝔫 _ => pos 𝔫) sum
    grw [this, sum_le_sum (g := fun 𝔡 => K * (X / Q) ^ τ * (ρ 𝔡 / (𝔡.absNorm : ℝ) ^ (1 + τ)) * V), ← sum_mul, ← mul_sum, le]
    · exact le_of_eq (by ring)
    intro 𝔡 _
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (le (ideals F (C * X / Q / 𝔡.absNorm))) (by positivity [r 𝔡]))
    rw [mul_sum]
    refine sum_congr rfl fun 𝔨 _ => ?_
    rw [div_rpow, mul_rpow, rpow_one_add', rpow_one_add'] <;> first | positivity | ring
  replace d := (mem_ideals.1 d).1
  replace k := (mem_ideals.1 k).1
  have := absNorm_pos d; have := absNorm_pos k; have := r 𝔡; have := r 𝔨
  refine (total_shift (f := part X c 𝔡 𝔨) (fun _ => Sieve.continuous_poly ..) (by positivity) (by positivity) (by positivity) u (s 𝔡 d 𝔨 k)).trans ?_
  have one : ((1 + |u|) ^ finrank ℚ F) ^ (1 + τ) ≤ (1 + |u|) ^ (finrank ℚ F * N) := by
    rw [pow_mul, ← rpow_natCast _ N]; gcongr; exact one_le_pow₀ (by simp)
  have two {x : ℝ} (o : 0 ≤ x) : x ^ τ ≤ (1 + x) ^ (finrank ℚ F * N) := by
    grw [← rpow_natCast, rpow_le_rpow (y := 1 + x) o (by simp) p]
    exact rpow_le_rpow_of_exponent_le (by simpa) (by grw [← Nat.le_mul_of_pos_left N finrank_pos]; linarith)
  grw [mul_pow, ← one, ← two (by positivity), mul_rpow (by positivity) (by positivity), rpow_one_add' (x := Y) (by positivity) (by positivity),
    show Y ^ τ = (X / Q / (𝔡.absNorm * 𝔨.absNorm)) ^ τ * (𝔡.absNorm * 𝔨.absNorm * Y * Q / X) ^ τ by rw [← mul_rpow (by positivity) (by positivity)]; congr 1; field_simp]
  exact le_of_eq (by ring)

theorem pair_sub (h : IsTest k) {𝔮 : Ideal (𝓞 F)} (n : 𝔮 ≠ ⊥) (X a b) : pair k X a a 𝔮 - pair k X b b 𝔮 = ∑ x ∈ triples 𝔮, ∑' ψ : {ψ ∈ evens x.2 | ψ.Primitive},
    ∫ t, (density F / (x.1.1.absNorm * totient (x.1.2 * x.2)) : ℝ) * (hat k ψ t * (‖part X a x.1.1 x.1.2 ψ t‖ ^ 2 - ‖part X b x.1.1 x.1.2 ψ t‖ ^ 2 : ℝ)) := by
  simp only [HasExpansion.pair_eq X _ _ h n, ← sum_sub_distrib, integral_const_mul, tsum_mul_left, ← mul_sub, Complex.mul_conj']
  refine sum_congr rfl fun x _ => congrArg _ ?_
  have i (Z c ψ) : Integrable fun t => hat k ψ t * (‖poly Z c ψ t‖ : ℂ) ^ 2 := by
    obtain ⟨C, le⟩ := exists_poly_le Z c
    exact (HasExpansion.integrable_hat ψ h).mul_bdd (c := C ^ 2) (by fun_prop) (.of_forall fun t => by rw [norm_pow, Complex.norm_real, norm_norm]; gcongr; apply le)
  have s (Z c) : Summable fun ψ : {ψ ∈ evens x.2 | ψ.Primitive} => ∫ t, hat k ψ t * (‖poly Z c ψ.1 t‖ : ℂ) ^ 2 := by
    obtain ⟨C, le⟩ := exists_poly_le Z c
    refine (((HasExpansion.summable_hat x.2 h).comp_injective (Set.inclusion_injective (Set.sep_subset ..))).mul_right (C ^ 2)).of_norm_bounded fun ψ => ?_
    refine (norm_integral_le_of_norm_le ((HasExpansion.integrable_hat ψ.1 h).norm.mul_const (C ^ 2)) (.of_forall fun t => ?_)).trans_eq (integral_mul_const ..)
    rw [norm_mul, norm_pow, Complex.norm_real, norm_norm]; gcongr; apply le
  simp only [part, ← (s _ _).tsum_sub (s _ _), ← integral_sub (i ..) (i ..), Complex.ofReal_sub, Complex.ofReal_pow, mul_sub]

theorem sum_pair_sub (h : IsTest k) (b : ∀ x, ‖w x‖ ≤ 1 ∧ (w x ≠ 0 → x ∈ Set.Icc (-3) 0)) (N) : ∃ C ≥ 0, ∀ Q > 0, ∀ X a b,
    ‖∑ 𝔮 ∈ avoid S Q, w (log (𝔮.absNorm / Q)) * (pair k X a a 𝔮 - pair k X b b 𝔮)‖ₑ ≤ ofReal C * ∑' x, defect S N Q X a b x := by
  obtain ⟨C, le⟩ := HasExpansion.hat_le N h
  have := HasExpansion.density_pos (F := F)
  refine ⟨density F * |C|, by positivity, fun Q q X a a' => ?_⟩
  simp only [defect, total]
  conv_rhs => enter [2, 1, x]; rw [← ENNReal.tsum_fiberwise _ fun ψ : Hecke F => ψ.𝔪]
  have bot {𝔮} (m : 𝔮 ∈ avoid S Q) := (mem_ideals.1 (mem_filter.1 m).1).1
  grw [← ENNReal.tsum_prod, ← ENNReal.sum_le_tsum ((avoid S Q).biUnion triples), sum_biUnion fun _ m _ n e => disjoint_left.2 fun _ i j =>
    e (((mem_triples (bot m)).1 i).symm.trans ((mem_triples (bot n)).1 j)), enorm_sum_le, mul_sum]
  refine sum_le_sum fun 𝔮 m => ?_
  by_cases z : w (log (𝔮.absNorm / Q)) = 0
  · simp [z]
  grw [enorm_mul, ← ofReal_norm (w _), (b _).1, ENNReal.ofReal_one, one_mul, pair_sub h (bot m), enorm_sum_le, mul_sum]
  refine sum_le_sum fun ⟨⟨𝔡, 𝔨⟩, 𝔠⟩ x => enorm_tsum_le_tsum_enorm.trans ?_
  obtain rfl := (mem_triples (bot m)).1 x
  rw [← ENNReal.tsum_mul_left]
  refine le_trans (ENNReal.tsum_le_tsum fun ψ => ?_) (ENNReal.tsum_comp_le_tsum_of_injective (Set.inclusion_injective fun _ m => m.1.1) _)
  obtain ⟨ψ, ⟨rfl : ψ.𝔪 = 𝔠, even, first⟩, p⟩ := ψ
  have l : Large S Q 𝔡 𝔨 ψ := ⟨even, fun v s d => (mem_filter.1 m).2 v s (d.mul_left _), by simpa using (mem_ideals.1 (mem_filter.1 m).1).2, by
    have := ((b _).2 z).1
    rw [le_log_iff_exp_le (div_pos (absNorm_pos (bot m)) q), le_div_iff₀ q, exp_neg, inv_mul_le_iff₀ (exp_pos _)] at this; simpa⟩
  dsimp only
  rw [ite_eq_left_iff.2 fun n => (n ⟨⟨p, first, by simp [even]⟩, l⟩).elim, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun t => ?_)
  have := archSize_pos ψ t
  rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity), norm_mul, norm_mul, Complex.norm_of_nonneg (by positivity), Complex.norm_real, norm_eq_abs]
  grw [(le ψ t).trans (div_le_div_of_nonneg_right (le_abs_self C) (by positivity))]
  exact le_of_eq (by congr 1; ring)

theorem switch (N) (p : 0 ≤ τ) (e : 0 < ε) (z : 0 ≤ K) (r : ∀ 𝔫, 0 ≤ ρ 𝔫) (sum : Summable fun 𝔫 => ρ 𝔫 / (𝔫.absNorm : ℝ) ^ (1 + τ)) :
    ∃ C > 0, ∀ᶠ Q in atTop, ∀ X ≥ 1, ∀ a b, Small τ K ρ X a → Small τ K ρ X b → ∀ U ≥ 0, ∑' x, defect S N Q X a b x ≤ ofReal U →
      mass X a - mass X b ≤ C * (U + X ^ ε * (X / Q) ^ τ) / Q := by
  obtain ⟨k, test, one⟩ : ∃ k : (InfinitePlace F → ℝ) → ℂ, IsTest k ∧ k 0 = 1 :=
    let b : ContDiffBump (0 : InfinitePlace F → ℝ) := default
    ⟨(b ·), ⟨Complex.ofRealCLM.contDiff.comp b.contDiff, b.hasCompactSupport.comp_left Complex.ofReal_zero⟩, by simpa using b.eventuallyEq_one.eq_of_nhds⟩
  obtain ⟨w, t, supp, c, _, big⟩ := exists_testFunction_sum_lower_bound S
  obtain ⟨C, _, off⟩ := off_le S test t p e z r sum
  obtain ⟨D, d, on⟩ := sum_pair_sub S test supp N
  refine ⟨(2 * C + D + 1) / c, by positivity, ?_⟩
  filter_upwards [big, eventually_ge_atTop 1] with Q big q X x a b sa sb U u le
  have o : 0 ≤ X ^ ε * (X / Q) ^ τ := by positivity
  replace off (a) (s : Small τ K ρ X a) : ‖∑ 𝔮 ∈ avoid S Q, w (log (𝔮.absNorm / Q)) * (pair k X a a 𝔮 - mass X a)‖ ≤ C * (X ^ ε * (X / Q) ^ τ) := by
    refine le_of_eq_of_le (congrArg _ (((tsum_eq_sum fun 𝔮 m => ite_eq_right_iff.2 fun h => ?_).trans (sum_congr rfl fun 𝔮 m => ?_)).symm)) (off Q q X x a s)
    · refine mul_eq_zero_of_left (not_not.1 fun n => m (mem_filter.2 ⟨mem_ideals.2 ⟨h.1, ?_⟩, h.2⟩)) _
      exact (div_le_one (by positivity)).1 ((log_nonpos_iff (by positivity)).1 ((supp _).2 n).2)
    rw [ite_eq_left_iff.2 fun n => (n ((mem_filter.1 m).imp_left (mem_ideals.1 · |>.1))).elim]
    simp [HasExpansion.pair_bot, one, mass, Complex.mul_conj']
  specialize on Q (by positivity) X a b
  grw [le, ← ofReal_norm, ← ENNReal.ofReal_mul d, ENNReal.ofReal_le_ofReal_iff (by positivity)] at on
  have := norm_add_le_of_le (norm_sub_le_of_le on (off a sa)) (off b sb)
  rw [← sum_sub_distrib, ← sum_add_distrib, sum_congr rfl (g := fun 𝔮 => w (log (𝔮.absNorm / Q)) * (mass X a - mass X b : ℝ)) fun _ _ => by push_cast; ring,
    ← sum_mul, norm_mul, Complex.norm_real] at this
  grw [← big, ← le_norm_self] at this
  generalize X ^ ε * (X / Q) ^ τ = E at *
  field_simp; nlinarith

end SteinbergRankThree.Analysis.Rankin

import Gln.GaussianModel.Foundations.Zeros.Binomial.Combs
import Gln.GaussianModel.Foundations.Zeros.CrossingMeasure
import Gln.GaussianModel.Foundations.Zeros.RiemannZeta.Mertens

noncomputable section
namespace GaussianFoundations.Zeros.Binom
open MeasureTheory Filter Topology Set Real
variable {Z : Flow} {𝓔 : Energy Z} {S : Spectrum Z} {κ : Measure Z} {A B : Z → ℝ} {a b c d r s t : ℝ} {σ : Z}

structure Band (A : Z → ℝ) (t a b : ℝ) : Prop where
  nonneg (σ : Z) : 0 ≤ A σ
  le (σ : Z) : A σ ≤ t
  mem {σ : Z} : A σ ≠ 0 → a ≤ Z.pos σ ∧ Z.pos σ ≤ b

namespace Band
variable (h : Band A t a b)
include h

theorem mono (l : c ≤ a) (l' : b ≤ d) : Band A t c d := ⟨h.1, h.2, fun n => ⟨l.trans (h.mem n).1, (h.mem n).2.trans l'⟩⟩

theorem of_le (n : 0 ≤ B) (l : B ≤ A) (l' : ∀ σ, B σ ≤ s) : Band B s a b :=
  ⟨n, l', fun z => h.mem fun e => z (((l _).trans e.le).antisymm (n _))⟩

theorem disjoint (k : Band B s c d) (l : d < a) : Disjoint (tsupport A) (tsupport B) :=
  have m {A t a b} (h : Band A t a b) : tsupport A ⊆ Z.pos ⁻¹' Icc a b := closure_minimal (fun _ => h.mem) (Z.isCompact_setOf_pos_mem_Icc a b).isClosed
  disjoint_left.2 fun _ x y => by linarith [(m h x).1, (m k y).2]

theorem inf_eq (k : Band B s c d) (l : d < a) : A ⊓ B = 0 := by
  ext σ; rcases eq_zero_or_of_disjoint (h.disjoint k l) σ with e | e <;> simp [e, h.1, k.1]

theorem comass_le (k : 𝓔.Tame A) : comass A ≤ exp b * mass A := by
  rw [mass, ← integral_const_mul]
  exact integral_mono k.integrable_exp (k.integrable.const_mul _) fun σ => (eq_or_ne (A σ) 0).elim (by simp +contextual)
    fun n => mul_le_mul_of_nonneg_right (exp_le_exp.2 (h.mem n).2) (h.1 σ)

theorem le_comass (k : 𝓔.Tame A) : exp a * mass A ≤ comass A := by
  rw [mass, ← integral_const_mul]
  exact integral_mono (k.integrable.const_mul _) k.integrable_exp fun σ => (eq_or_ne (A σ) 0).elim (by simp +contextual)
    fun n => mul_le_mul_of_nonneg_right (exp_le_exp.2 (h.mem n).1) (h.1 σ)

end Band

theorem tendsto_log_inv : Tendsto (fun r => log r⁻¹) (𝓝[>] 0) atTop := tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero

theorem eventually_small {f g : ℝ → ℝ} (h : f 0 < g 0) (cf : Continuous f := by fun_prop) (cg : Continuous g := by fun_prop) :
    ∀ᶠ r in 𝓝[>] 0, f r < g r := nhdsWithin_le_nhds (cf.continuousAt.eventually_lt cg.continuousAt h)

theorem tendsto_ratio (t s K : ℝ) : Tendsto (fun r => t * exp (s * r) * (log r⁻¹ + K) / log r⁻¹) (𝓝[>] 0) (𝓝 t) := by
  have := (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto (f := fun r => t * exp (s * r)) (by fun_prop) 0)).mul
    ((tendsto_log_inv.const_div_atTop K).const_add 1)
  simp only [mul_zero, exp_zero, add_zero, mul_one] at this
  exact this.congr' ((tendsto_log_inv.eventually_ne_atTop 0).mono fun r n => by simp only [mul_div_assoc, add_div, div_self n])

theorem measure_left (cr : 𝓔.Crosses κ) (full : Full κ) {U : Set ℝ} (m : MeasurableSet U) (s : U ⊆ Ioi 0) :
    κ.real {z | -Z.pos z ∈ U} = ∫ ξ in U, exp (-ξ) ∂primeMeasure := by
  have := congr($(cr.inv) (Z.pos ⁻¹' U))
  rw [Measure.map_apply measurable_inv (Z.measurable_pos m), withDensity_apply _ (Z.measurable_pos m)] at this
  rw [← full, Measure.restrict_restrict_of_subset s, integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => (exp_pos _).le) (by fun_prop),
    setLIntegral_map m (by fun_prop) Z.measurable_pos]
  exact congrArg ENNReal.toReal (by simpa [preimage, exp_neg, Flow.exp] using this)

theorem len_le (cr : 𝓔.Crosses κ) (full : Full κ) (l : t < c) : ∀ᶠ r in 𝓝[>] 0, ∀ {B P s}, 𝓔.Tame B → 𝓔.Tame P → Band B s (-r) r →
    Band P t (-log r⁻¹ - 2) (-3 / 10) → 𝓔.len 0 B P ≤ mass B * (c * log r⁻¹) := by
  obtain ⟨K, mertens⟩ := mertens_measure
  filter_upwards [(tendsto_ratio t 1 (3 + |K|)).eventually_le_const l, tendsto_log_inv.eventually_gt_atTop 0,
    eventually_small (f := fun r => r) (g := fun _ => 1 / 20) (by simp)] with r k pos small B P s tb tp b p
  have t₀ := (p.1 1).trans (p.2 1); have := mass_nonneg tb.nonneg; have := comass_nonneg tb.nonneg
  have c : IsCompact {z | -Z.pos z ∈ Icc (1 / 4) (log r⁻¹ + 3)} := Z.isCompact_preimage_pos isCompact_Icc.neg
  rw [cr.len .zero tb tp (b.disjoint p (by linarith))]
  refine (integral_mono_of_nonneg (.of_forall (tb.self.corr tp.self).nonneg) ((integrableOn_const (C := comass B * t)
    (cr.finite c (by norm_num)).ne).integrable_indicator c.measurableSet) (.of_forall fun z => ?_)).trans ?_
  · refine le_indicator_apply (fun _ => ?_) fun n => integral_nonpos fun σ => le_of_eq ?_
    · rw [comass, ← integral_mul_const]
      have n (σ) := mul_nonneg (Z.exp_pos σ).le (b.1 σ)
      exact integral_mono_of_nonneg (.of_forall fun σ => mul_nonneg (n σ) (p.1 _)) (tb.integrable_exp.mul_const _)
        (.of_forall fun σ => mul_le_mul_of_nonneg_left (p.2 _) (n σ))
    · by_contra e
      have x := b.mem (right_ne_zero_of_mul (left_ne_zero_of_mul e)); have y := p.mem (right_ne_zero_of_mul e)
      rw [Z.pos_mul] at y; exact n ⟨by linarith, by linarith⟩
  · grw [integral_indicator_const _ c.measurableSet, measure_left cr full measurableSet_Icc (Icc_subset_Ici_self.trans (by simp)), smul_eq_mul,
      sub_le_iff_le_add'.1 (le_of_abs_le (mertens _ (by linarith))), le_abs_self K, b.comass_le tb, ← (div_le_iff₀ pos).1 k, one_mul]
    exact le_of_eq (by ring)

theorem le_len (cr : 𝓔.Crosses κ) (full : Full κ) (t₀ : 0 ≤ t) (l : c < t) : ∀ᶠ r in 𝓝[>] 0, ∀ {A B D s}, 𝓔.Tame A → 𝓔.Tame B → 𝓔.Tame D →
    Disjoint (tsupport B) (tsupport D) → Band B s (-1 / 2 * r) (1 / 2 * r) →
    (∀ n : ℕ, 2 ≤ n → log n ≤ log r⁻¹ - 2 → ∀ σ, |Z.pos σ + log n| ≤ 1 / 2 * r → t ≤ D σ) → mass B * (c * log r⁻¹) ≤ 𝓔.len A B D := by
  obtain ⟨K, mertens⟩ := mertens
  filter_upwards [(tendsto_ratio t (-1 / 2) (-2 - K)).eventually_const_le l, tendsto_log_inv.eventually_gt_atTop 2] with r k pos A B D s ta tb td d b h
  let N := Finset.Ioc 1 ⌊exp (log r⁻¹ - 2)⌋₊
  let U := N.image fun n : ℕ => log n
  have m : MeasurableSet {z | -Z.pos z ∈ (U : Set ℝ)} := Z.measurable_pos.neg U.measurableSet
  have := mass_nonneg tb.nonneg; have := comass_nonneg tb.nonneg
  have mem {n} (m : n ∈ N) : 2 ≤ n ∧ log 2 ≤ log n ∧ log n ≤ log r⁻¹ - 2 := by
    obtain ⟨x, y⟩ := Finset.mem_Ioc.1 m
    exact ⟨x, log_le_log two_pos (mod_cast x), (log_le_iff_le_exp (by positivity)).2 ((Nat.le_floor_iff (exp_pos _).le).1 y)⟩
  have sub : (U : Set ℝ) ⊆ Icc (log 2) (log r⁻¹ - 2) := Finset.forall_mem_image.2 fun _ m => (mem m).2
  have two := log_pos one_lt_two
  have large : log r⁻¹ + (-2 - K) ≤ κ.real {z | -Z.pos z ∈ (U : Set ℝ)} := by
    have := neg_le_of_abs_le (mertens (exp (log r⁻¹ - 2)) (one_le_exp (by linarith)))
    rw [log_exp, ← Finset.sum_subset (Finset.Ioc_subset_Ioc_left zero_le_one) fun n x y => by simp [show n = 1 by grind]] at this
    rw [measure_left cr full U.measurableSet fun _ m => two.trans_le (sub m).1,
      setIntegral_finset _ ((integrableOn_primeMeasure two (by fun_prop)).mono_set sub), Finset.sum_image,
      Finset.sum_congr rfl (g := fun n => ArithmeticFunction.vonMangoldt n / n) fun n m => ?_]
    · linarith
    · have := (mem m).1
      rw [Measure.real, primeMeasure_log (by omega), exp_neg, exp_log (by positivity)]; simp [div_eq_mul_inv]
    · intro i x j y e; have := (mem x).1; have := (mem y).1
      exact Nat.cast_injective (log_injOn_pos (mem_Ioi.2 (by positivity)) (mem_Ioi.2 (by positivity)) e)
  rw [cr.len ta tb td d]
  have w := tb.self.within_compl_one_corr_of_disjoint td.self d
  refine le_trans ?_ (integral_mono_of_nonneg (f := indicator {z | -Z.pos z ∈ (U : Set ℝ)} fun _ => comass B * t)
    (.of_forall (indicator_nonneg fun _ _ => by positivity)) (integrable_of_finite w.1 w.2 (cr.finite w.2 fun m => w.sub m rfl))
    (.of_forall (indicator_le' (fun z m => ?_) fun z _ => w.nonneg z)))
  · grw [integral_indicator_const _ m, smul_eq_mul, ← b.le_comass tb, ← large, (le_div_iff₀ (by linarith)).1 k]
    exact le_of_eq (by ring)
  · obtain ⟨n, m, e⟩ := Finset.mem_image.1 (show -Z.pos z ∈ U from m)
    have := tb.2; have := td.2
    rw [comass, ← integral_mul_const]
    refine integral_mono (tb.integrable_exp.mul_const _) (Continuous.integrable_of_hasCompactSupport (by fun_prop) tb.compact.mul_left.mul_right)
      fun σ => (eq_or_ne (B σ) 0).elim (by simp +contextual) fun x => mul_le_mul_of_nonneg_left (h n (mem m).1 (mem m).2.2 _ ?_)
      (mul_nonneg (Z.exp_pos σ).le (b.1 σ))
    rw [Z.pos_mul, abs_le]; constructor <;> linarith [b.mem x]

def scaledBumpProfile (Z : Flow) (χ : ContDiffBump c) (t r : ℝ) : Z → ℝ := plain Z fun ξ => t * χ (ξ / r)

section
variable (χ : ContDiffBump c)

theorem band_narrowProfile (p : 0 ≤ t) (q : 0 < r) : Band (scaledBumpProfile Z χ t r) t ((c - χ.rOut) * r) ((c + χ.rOut) * r) := by
  refine ⟨fun _ => mul_nonneg p χ.nonneg, fun _ => mul_le_of_le_one_right p χ.le_one, fun n => ?_⟩
  have := Ioo_subset_Icc_self ((χ.support_eq.trans (ball_eq_Ioo ..)).le (right_ne_zero_of_mul n))
  rwa [mem_Icc, le_div_iff₀ q, div_le_iff₀ q] at this

theorem narrowProfile_eq_of_mem_inner (q : 0 < r) (l : (c - χ.rIn) * r ≤ Z.pos σ) (l' : Z.pos σ ≤ (c + χ.rIn) * r) : scaledBumpProfile Z χ t r σ = t := by
  rw [scaledBumpProfile, plain, χ.one_of_mem_closedBall, mul_one]
  rw [closedBall_eq_Icc, mem_Icc, le_div_iff₀ q, div_le_iff₀ q]; exact ⟨l, l'⟩

variable [Riemann] (g : S.Gives 𝓔) (h : c + χ.rOut ≤ 1) (p : 0 ≤ t) (q : 0 < r) (l : r ≤ 1)
include g h p q l

theorem tame_narrowProfile_inf_const (n : 0 ≤ s) : 𝓔.Tame (scaledBumpProfile Z χ t r ⊓ fun _ => s) := by
  have k : HasCompactSupport fun ξ => t * χ (ξ / r) := (χ.hasCompactSupport.comp_homeomorph (.mulRight₀ r⁻¹ (by positivity))).mul_left
  obtain ⟨K, lip⟩ := ContDiff.lipschitzWith_of_hasCompactSupport k (contDiff_const.mul ((χ.contDiff (n := 1)).comp (contDiff_id.div_const r))) one_ne_zero
  refine (tame_plain g ⟨K, lip.min_const s⟩ (fun _ => le_min (mul_nonneg p χ.nonneg) n) (k.comp_left (g := (min · s)) (min_eq_left n)) fun ξ m => ?_).1
  rw [χ.zero_of_le_dist (le_trans (by linarith [(one_le_div q).2 (l.trans m)]) (le_abs_self _)), mul_zero, min_eq_left n]

theorem tame_narrowProfile : 𝓔.Tame (scaledBumpProfile Z χ t r) := inf_of_le_left (b := fun _ : Z => t) (band_narrowProfile χ p q).2 ▸ tame_narrowProfile_inf_const χ g h p q l p

end

theorem exists_plateau [Riemann] (g : S.Gives 𝓔) (p : 0 ≤ t) (l : a < b) (l' : b ≤ 1 / 2) :
    ∃ P, 𝓔.Tame P ∧ Band P t (a - 1 / 20) (b + 1 / 20) ∧ ∀ σ, a ≤ Z.pos σ → Z.pos σ ≤ b → t ≤ P σ := by
  let χ : ContDiffBump ((a + b) / 2) := ⟨(b - a) / 2, (b - a) / 2 + 1 / 20, by linarith, by simp⟩
  refine ⟨_, tame_narrowProfile χ g ?_ p one_pos le_rfl, (band_narrowProfile χ p one_pos).mono ?_ ?_, fun σ _ _ => (narrowProfile_eq_of_mem_inner χ one_pos ?_ ?_).ge⟩ <;>
    simp only [χ] <;> linarith

variable (χ : ContDiffBump (0 : ℝ))

theorem mass_narrowProfile_mem_Icc (p : 0 ≤ t) (q : 0 < r) : mass (scaledBumpProfile Z χ t r) ∈ Icc (t * (r * (2 * χ.rIn))) (t * (r * (2 * χ.rOut))) := by
  rw [scaledBumpProfile, mass_plain, integral_const_mul, Measure.integral_comp_div, abs_of_pos q, smul_eq_mul]
  constructor <;> gcongr
  · simpa [χ.rIn_pos.le] using χ.measure_closedBall_le_integral volume
  · simpa [χ.rOut_pos.le] using χ.integral_le_measure_closedBall volume

theorem shape_bump (h : χ.rOut ≤ 1) (p : 0 < t) : Shape fun y => t * χ y :=
  ⟨contDiff_const.mul χ.contDiff, fun _ => mul_nonneg p.le χ.nonneg, by rwa [χ.one_of_mem_closedBall (by simp [χ.rIn_pos.le]), mul_one],
    fun y l => by rw [χ.zero_of_le_dist (by simpa using h.trans l), mul_zero]⟩

variable [Riemann] (g : S.Gives 𝓔) (h : χ.rOut ≤ 1)
include g h

theorem eventually_comass_narrowProfile_le (p : 0 ≤ t) (l : t * (2 * χ.rOut) < c) : ∀ᶠ r in 𝓝[>] 0, comass (scaledBumpProfile Z χ t r) ≤ r * c := by
  filter_upwards [Ioc_mem_nhdsGT one_pos, eventually_small (f := fun r => exp ((0 + χ.rOut) * r) * (t * (2 * χ.rOut))) (g := fun _ => c) (by simpa)]
    with r ⟨q, q'⟩ k
  grw [(band_narrowProfile χ p q).comass_le (tame_narrowProfile χ g (by simpa) p q q'), (mass_narrowProfile_mem_Icc χ p q).2, ← k]; exact le_of_eq (by ring)

theorem eventually_height_narrowProfile_le (p : 0 < t) (l : t ^ 2 * χ.rOut < c) {w : ℝ} (n : 0 ≤ w) :
    ∀ᶠ r in 𝓝[>] 0, w * comass (scaledBumpProfile Z χ t r) + 𝓔.E (scaledBumpProfile Z χ t r) ≤ log r⁻¹ * r * c := by
  have s := shape_bump χ h p
  have i : ∫ y, (t * χ y) ^ 2 ≤ t ^ 2 * (2 * χ.rOut) := by
    simp only [mul_pow, integral_const_mul]; gcongr
    exact (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) χ.integrable (.of_forall fun _ => sq_le χ.nonneg χ.le_one)).trans
      (by simpa [χ.rOut_pos.le] using χ.integral_le_measure_closedBall volume)
  filter_upwards [Ioc_mem_nhdsGT one_pos, eventually_comass_narrowProfile_le χ g h p.le (lt_add_one _), Riemann.narrow s.smooth (compact_window s.zero) _ (sub_pos.2 l),
    tendsto_log_inv.eventually_ge_atTop 0, (tendsto_log_inv.atTop_mul_const (sub_pos.2 l)).eventually_ge_atTop (2 * w * (t * (2 * χ.rOut) + 1))]
    with r ⟨q, q'⟩ m e pos large
  have f := (tame_narrowProfile χ g (by simpa) p.le q q').1
  grw [((hasSum_plain S (𝓔.profile f).isBdd).1 (g.hasSum f)).tsum_eq, i] at e
  rw [← scaledBumpProfile] at e; linear_combination w * m + e / 2 + r / 2 * large

end GaussianFoundations.Zeros.Binom

import Gln.GaussianModel.QuaternionForms.Cone.InertiaCosets
import Gln.GaussianModel.QuaternionForms.Cone.WeightTwoForms.Main
import Gln.GaussianModel.QuaternionForms.GlobalCurve.TranslationsAndPeriods

noncomputable section
namespace QuaternionForms.Cone
open MeasureTheory Set Filter Topology Spin
open GaussianFoundations (Flow)
open GaussianFoundations.Zeros (primeMeasure Full URep Spectrum)
open GaussianFoundations.Laurent (haarLaw)
open scoped ENNReal
variable {Z : Flow} {G G' : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [Scaled G] [Group G'] [TopologicalSpace G'] [MeasurableSpace G'] [Scaled G']
  {κ ν : Measure Z} {D : Spot → Subgroup Z} {μ : Spot → Measure Z} {v : Spot} {Y : Shape G} {ι : ScaledHom G Z} {ξ : ℝ} {a : ℝ → ℂ} {ρ : URep Z}

theorem radius_lt (p : 0 < ξ) : Real.exp (-ξ / 2) < 1 := by simp; linarith

theorem radius_pow (σ : G) (n : ℕ) : Real.exp (-pos (σ ^ n) / 2) = Real.exp (-pos σ / 2) ^ n := by rw [← Real.exp_nat_mul, pos_pow]; ring_nf

namespace Spot

def measure (v : Spot) : Measure ℝ := v.elim volume fun p => Measure.count.restrict (periods p)

def density (v : Spot) (ξ : ℝ) : ℝ := v.elim (1 - Real.exp (-ξ / 2) ^ 4)⁻¹ fun _ => 1

theorem one_le_density (v : Spot) (p : 0 < ξ) : 1 ≤ v.density ξ := by
  cases v; exacts [(one_le_inv₀ (sub_pos.2 (pow_lt_one₀ (by positivity) (radius_lt p) (by simp)))).2 (sub_le_self _ (by positivity)), le_rfl]

theorem line (h : range (pos : G → ℝ) = periods none) : Scaled.Line G := range_eq_univ.1 h

theorem cyclic {p : Nat.Primes} (h : range (pos : G → ℝ) = periods p) : Scaled.Cyclic G (Real.log p) :=
  ⟨log_prime_pos p, h.trans (congrArg range (funext fun _ => zsmul_eq_mul ..))⟩

theorem map_haar (h : range (pos : G → ℝ) = v.periods) : (haar G).map pos = v.measure := by
  cases v; exacts [(line h).map_pos, by rw [map_pos_haar, Scaled.posMeasure, ite_eq_right (cyclic h).not_line, h]; rfl]

theorem exists_nat {p : Nat.Primes} (m : ξ ∈ periods p) (l : 0 < ξ) : ∃ j : ℕ, 0 < j ∧ j * Real.log p = ξ := by
  obtain ⟨j, rfl⟩ := m
  have : 0 < j := by simpa [log_prime_pos] using l
  lift j to ℕ using this.le
  exact ⟨j, by simpa using this⟩

theorem primeMeasure_restrict_own (v : Spot) :
    primeMeasure.restrict v.own = ENNReal.ofReal v.vol • (v.measure.restrict (Ioi 0)).withDensity fun ξ => .ofReal (v.density ξ) := by
  obtain _ | p := v
  · rw [primeMeasure, Measure.restrict_add, Measure.restrict_zero_set (μ := .sum _), add_zero, restrict_withDensity (Spot.measurableSet _),
      Measure.restrict_eq_self_of_ae_mem ((ae_restrict_iff' measurableSet_Ioi).2 (ae_mem_own_none_of_noAtoms (by simp)))]
    · simp [vol, measure, density, ← Real.exp_nat_mul]; ring_nf
    refine Measure.sum_apply_eq_zero.2 fun n => ?_
    by_cases q : IsPrimePow n
    · obtain ⟨p, j, hp, -, rfl⟩ := (isPrimePow_nat_iff n).1 q
      have : j * Real.log p ∉ own none := fun m => m.2 (mem_iUnion₂.2 ⟨⟨p, hp⟩, nofun, j, by simp⟩)
      simp [this]
    · simp [ArithmeticFunction.vonMangoldt_eq_zero_iff.2 q]
  simp only [density, Option.elim, ENNReal.ofReal_one, measure, Measure.restrict_restrict measurableSet_Ioi, own_prime_eq_Ioi_inter_periods, withDensity_const, one_smul,
    ← Measure.restrict_smul]
  have c := (countable p).mono (inter_subset_right (s := Ioi 0))
  rw [← biUnion_of_singleton (_ ∩ _), Measure.restrict_biUnion_congr c]
  rintro _ ⟨l, m⟩
  obtain ⟨j, z, rfl⟩ := exists_nat m l
  simp [GaussianFoundations.Motives.Conductors.atom_eq p.2 z, vol]

end Spot

structure Local (v : Spot) (ν : Measure Z) (Y : Shape G) (ι : ScaledHom G Z) : Prop where
  periods : range (pos : G → ℝ) = v.periods
  eq : ν.restrict (Z.pos ⁻¹' Ioi 0) = ENNReal.ofReal v.vol • ((Y.measure 1 1).restrict (pos ⁻¹' Ioi 0)).map ι

namespace Local
variable (l : Local v (μ v) Y ι) (h : Splits κ D μ) (full : Full κ)
include l h full

theorem base {σ : G} (p : 0 < pos σ) : baseDensity Y σ = .ofReal (v.density (pos σ)) := by
  obtain ⟨ρ, m, e, map⟩ := exists_base Y
  have eq := h.map_pos v
  rw [← Measure.restrict_restrict_of_subset (s := v.own) (t := Ioi 0) fun _ m => m.1.1, show (κ.map Z.pos).restrict (Ioi 0) = _ from full, Spot.primeMeasure_restrict_own,
    Measure.restrict_map Z.measurable_pos measurableSet_Ioi, l.eq, Measure.map_smul _ Z.measurable_pos.aemeasurable,
    Measure.map_map Z.measurable_pos ι.continuous.measurable,
    show Z.pos ∘ ι = pos from funext ι.pos_map, ← Measure.restrict_map measurable_pos measurableSet_Ioi, map, restrict_withDensity measurableSet_Ioi,
    ← Spot.map_haar l.periods, (ENNReal.isUnit_iff.2 (by simp [v.vol_pos])).smul_left_cancel] at eq
  have : IsFiniteMeasureOnCompacts ((haar G).map pos) := ⟨fun K c =>
    (Measure.map_apply measurable_pos c.measurableSet).trans_lt (isProperMap_pos.isCompact_preimage c).measure_lt_top⟩
  rw [withDensity_eq_iff_of_sigmaFinite m.aemeasurable (by cases v <;> simp only [Spot.density, Option.elim] <;> fun_prop),
    Measure.restrict_map measurable_pos measurableSet_Ioi] at eq
  refine Measure.eqOn_open_of_ae_eq (g := fun σ => .ofReal (v.density (pos σ))) ((ae_of_ae_map measurable_pos.aemeasurable eq).mono fun σ => (e σ).symm.trans)
    (isOpen_Ioi.preimage continuous_pos) (continuous_baseDensity Y).continuousOn (ENNReal.continuous_ofReal.comp_continuousOn ?_) p
  cases v; exacts [.inv₀ (by fun_prop) fun σ p => sub_ne_zero.2 (pow_lt_one₀ (by positivity) (radius_lt p) (by simp)).ne', continuousOn_const]

theorem base_pow : ∃ (r : ℝ) (q : S3), 0 < r ∧ r < 1 ∧
    ∀ᶠ n : ℕ in atTop, newton (Y.image (inertia G)) 1 (r ^ n • (q ^ n).1) = .ofReal (v.elim (1 - (r ^ n) ^ 4)⁻¹ fun _ => 1) := by
  obtain ⟨σ, p⟩ := Scaled.exists_pos (D := G)
  refine ⟨_, Y.rot σ, Real.exp_pos _, radius_lt p, (eventually_gt_atTop 0).mono fun n z => ?_⟩
  rw [← radius_pow, ← baseDensity_eq Y (Y.rot_pow_mem σ n), l.base h full (by simp [p, z])]; rfl

theorem image : v.elim (∃ g, Y.image (inertia G) = conjBy g pin) fun _ => Y.image (inertia G) = ⊤ := by
  obtain ⟨r, q, z, u, e⟩ := l.base_pow h full
  cases v; exacts [eq_pin_of_newton_pow z u e, eq_top_of_newton_pow z u (e.mono fun _ e => e.trans ENNReal.ofReal_one)]

theorem mean (t : IsTerms κ ρ a) : ∀ᵐ σ ∂haar G, 0 < pos σ →
    ∫ τ, (Y.density 1 1 (σ * τ)).toReal • ρ.char (ι (σ * τ)) ∂haarLaw (inertia G) = v.density (pos σ) • a (pos σ) := by
  have d : Continuous (Y.density 1 1) := by fun_prop
  have fin {σ : G} (p : 0 < pos σ) : Y.density 1 1 σ ≠ ⊤ := Y.density_ne_top (by simpa [unequal_self] using p.ne')
  have c : ContinuousOn (fun σ => (Y.density 1 1 σ).toReal) (pos ⁻¹' Ioi 0) := ENNReal.continuousOn_toReal.comp d.continuousOn fun _ => fin
  have ma := t.measurable
  have md := d.measurable
  have m : Measurable fun σ : G => ρ.char (ι σ) - a (pos σ) := (ρ.continuous_char.comp ι.continuous).measurable.sub (ma.comp measurable_pos)
  refine (ae_coset (f := fun σ => (Y.density 1 1 σ).toReal • (ρ.char (ι σ) - a (pos σ))) (md.ennreal_toReal.smul m) (fun x y p => ?_) fun x y p s k ms => ?_).mono
    fun σ e p => ?_
  · exact ((c.mono fun _ m => p.trans_le m.1).integrableOn_compact (Scaled.isCompact_pos x y)).smul_bdd _ m.aestronglyMeasurable
      (.of_forall fun _ => norm_sub_le_of_le (ρ.norm_char_le _) (t.bound _))
  · have sub : s ⊆ Ioi 0 := fun _ m => p.trans_le (k m).1
    have := h.mean v t ms sub (measure_ne_top_of_subset k (GaussianFoundations.Zeros.primeMeasure_lt_top isCompact_Icc fun _ m => p.trans_le m.1).ne)
    rw [← Measure.restrict_restrict_of_subset (preimage_mono sub), l.eq, Measure.restrict_smul, integral_smul_measure,
      setIntegral_map (Z.measurable_pos ms) (Measurable.aestronglyMeasurable (by fun_prop)) ι.continuous.aemeasurable, preimage_preimage] at this
    simp only [← pos_flow, ι.pos_map] at this
    rw [Measure.restrict_restrict_of_subset (preimage_mono sub), Shape.measure, setIntegral_withDensity_eq_setIntegral_toReal_smul md
      (ae_restrict_of_forall_mem (measurable_pos ms) fun _ m => (fin (sub m)).lt_top) _ (measurable_pos ms)] at this
    exact (smul_eq_zero.1 this).resolve_left (by simp [v.vol_pos.le, v.vol_pos.ne'])
  have k : Continuous fun τ : inertia G => (Y.density 1 1 (σ * τ)).toReal := c.comp_continuous (by fun_prop) fun τ => (pos_coset σ τ).ge.trans_lt' p
  simp only [smul_sub, pos_coset, p, forall_const] at e
  rwa [integral_sub (Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _))
    (Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)), sub_eq_zero, integral_smul_const,
    integral_toReal (by fun_prop) (.of_forall fun τ => (fin (by rwa [pos_coset])).lt_top), lintegral_density, l.base h full p,
    ENNReal.toReal_ofReal (zero_le_one.trans (v.one_le_density p))] at e

theorem bot_of_terms (t : IsTerms κ ρ a) {C : ℝ} (size : ∀ᵐ ξ ∂v.measure, 0 < ξ → ‖(a + star a) ξ‖ ∈ Icc (Real.exp (-ξ / 2)) (C * Real.exp (-ξ / 2))) :
    Y.H = ⊥ := by
  by_contra ne
  let M (z : Z) := |(∫ τ, ρ.char (z * ι τ) ∂haarLaw (inertia G)).re|
  have cM : Continuous M := (Complex.continuous_re.comp (by
    simpa using continuous_parametric_integral_of_continuous (μ := haarLaw (inertia G)) (f := fun z τ => ρ.char (z * ι τ)) (by fun_prop) isCompact_univ)).abs
  have key : ∀ᵐ σ ∂haar G, let r := Real.exp (-pos σ / 2); r ≤ 1 / 2 → M (ι σ) ∈ Icc (r / 2 - 12 * r ^ 2 * ρ.dim) (C * r + 12 * r ^ 2 * ρ.dim) := by
    filter_upwards [l.mean h full t, ae_of_ae_map measurable_pos.aemeasurable ((Spot.map_haar l.periods).symm ▸ size)] with σ e size r le
    have p : 0 < pos σ := by have := Real.exp_lt_one_iff.1 (le.trans_lt (by norm_num)); linarith
    have z : 0 < r := Real.exp_pos _
    have one := v.one_le_density p
    have two : v.density (pos σ) ≤ 2 := by
      cases v; exacts [inv_le_of_inv_le₀ two_pos (by change _ ≤ 1 - r ^ 4; grw [le]; norm_num), one_le_two]
    have near : ‖v.density (pos σ) • a (pos σ) - ∫ τ, ρ.char (ι σ * ι τ) ∂haarLaw (inertia G)‖ ≤ 12 * r ^ 2 * ρ.dim := by
      have k : Continuous fun τ : inertia G => (Y.density 1 1 (σ * τ)).toReal :=
        ENNReal.continuousOn_toReal.comp_continuous (by fun_prop) fun τ => Y.density_ne_top (by simpa [unequal_self] using p.ne')
      rw [← e p, ← integral_sub (Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _))
        (Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _))]
      refine (norm_integral_le_of_norm_le_const (C := 12 * r ^ 2 * ρ.dim) (.of_forall fun τ => ?_)).trans_eq (by simp)
      rw [← map_mul, ← one_smul ℝ (ρ.char _), smul_smul, ← sub_smul, mul_one, norm_smul, Y.density_one_one, pos_coset]
      refine mul_le_mul ((newton_sub_one_le ne z.le (radius_lt p) _).trans ?_) (ρ.norm_char_le _) (by simp) (by positivity)
      exact (div_le_div_of_nonneg_left (c := (1 / 2) ^ 2) (by positivity) (by simp) (by gcongr; linarith)).trans_eq (by ring)
    replace near := abs_le.1 ((abs_abs_sub_abs_le ..).trans ((Complex.abs_re_le_norm _).trans near))
    obtain ⟨x, y⟩ := size p
    simp only [Pi.add_apply, Pi.star_apply, Complex.star_def, Complex.add_conj, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_two] at x y
    rw [Complex.smul_re, smul_eq_mul, abs_mul, abs_of_nonneg (zero_le_one.trans one)] at near
    constructor <;> simp only [M] <;> nlinarith [near.1, near.2, abs_nonneg (a (pos σ)).re]
  have o : IsOpen {σ : G | Real.exp (-pos σ / 2) < 1 / (24 * ρ.dim + 2)} := isOpen_lt (by fun_prop) continuous_const
  obtain ⟨θ, p⟩ := Scaled.exists_pos (D := G)
  have lim (σ : G) : Tendsto (fun n : ℕ => Real.exp (-pos (θ ^ n * σ) / 2)) atTop (𝓝 0) := by
    simpa only [pos_mul, neg_add, add_div, Real.exp_add, radius_pow, zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (radius_lt p)).mul_const (Real.exp (-pos σ / 2))
  obtain ⟨σ, small, key⟩ := (Measure.dense_of_ae (ae_all_iff.2 fun n : ℕ => (measurePreserving_mul_left _ (θ ^ n)).quasiMeasurePreserving.ae key)).inter_open_nonempty
    _ o (((lim 1).eventually_lt_const (u := (1 / (24 * ρ.dim + 2) : ℝ)) (by positivity)).exists.elim fun n k => ⟨θ ^ n * 1, k⟩)
  have low := key 0
  simp only [pow_zero, one_mul] at low
  replace small := (lt_div_iff₀ (by positivity)).1 small.out
  have z := Real.exp_pos (-pos σ / 2)
  have big : 0 < M (ι σ) := (low (by nlinarith [ρ.dim.cast_nonneg (α := ℝ)])).1.trans_lt' (by nlinarith)
  let g : Z.ker := ⟨Z.phase (ι θ), Z.pos_phase _⟩
  have : Continuous fun g : Z.ker => M (g * ι σ) := by fun_prop
  obtain ⟨n, x, y, w⟩ := (((mapClusterPt_one_atTop_pow g).frequently (this.continuousAt.eventually_const_lt (u := M (ι σ) / 2) (by simpa))).and_eventually
    (((lim σ).eventually_le_const one_half_pos).and ((((lim σ).const_mul C).add ((((lim σ).pow 2).const_mul 12).mul_const (ρ.dim : ℝ))).eventually_lt_const
      (u := M (ι σ) / 2) (by simpa)))).exists
  refine (((key n y).2.trans_lt w).trans x).ne ?_
  simp [M, URep.char, g, Z.phase_apply, ρ.real]

theorem bot {S c N} (k : IsCrossing κ S) (f : HasForm κ c) (w : WeightTwo c N) (bad : ∀ p : Nat.Primes, v = p → p.1 ∣ N ∧ ‖c p‖ = 1) : Y.H = ⊥ := by
  obtain ⟨ρ, a, d, t, even, large⟩ := f.exists_even k w
  replace d : (1 : ℝ) ≤ ρ.dim := mod_cast d
  refine l.bot_of_terms h full t (C := 2 * ρ.dim) ?_
  obtain _ | p := v
  · refine (even.infinity w large).mono fun ξ e p => ?_
    have x := Real.exp_pos (-(3 * ξ) / 2)
    have y : Real.exp (-(3 * ξ) / 2) ≤ Real.exp (-ξ / 2) := by gcongr; linarith
    rw [show (a + star a) ξ = (ρ.dim * (Real.exp (-ξ / 2) + Real.exp (-(3 * ξ) / 2)) : ℝ) by
      rw [e p]; simp only [Pi.add_apply, GaussianFoundations.Zeros.LFun.decay, abs_of_pos p]; push_cast; ring_nf, Complex.norm_of_nonneg (by positivity)]
    constructor <;> nlinarith
  refine ae_restrict_of_forall_mem (Spot.countable p).measurableSet fun ξ m z => ?_
  obtain ⟨j, y, rfl⟩ := Spot.exists_nat m z
  have e : ‖c p / √p‖ = Real.exp (-Real.log p / 2) := by
    rw [neg_div, Real.exp_neg, Real.exp_half, Real.exp_log (mod_cast p.2.pos)]; simp [(bad p rfl).2]
  rw [even.prime w large p.2 (bad p rfl).1 (e ▸ (radius_lt (log_prime_pos p)).le) y, norm_mul, norm_pow, e, ← Real.exp_nat_mul, Complex.norm_natCast,
    show j * (-Real.log p / 2) = -(j * Real.log p) / 2 by ring]
  constructor <;> nlinarith [Real.exp_pos (-(j * Real.log p) / 2)]

end Local
end QuaternionForms.Cone

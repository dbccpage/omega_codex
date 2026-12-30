import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Cover.ColoursFromCover
import Gln.Motives.AbelianVarieties.Shtukas.Basic.Places
import Gln.Motives.AbelianVarieties.Shtukas.Galois.Defs
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory.Positive.Realise
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Set Filter ShtukaTheory.ModelOverPrimes
open AbelianMotives (Z kappa logPrime QGroup)
open AbelianMotives.Cloth (IsRed CurveSquareRulesPrice Realised Almost)
open GaussianFoundations (Lin Sheaves Places Flow)
open GaussianFoundations.Flag (extendedHeight)
open GaussianFoundations.Motives (Onto IsPart)
open GaussianFoundations.Crossings (IsFrob)
open GaussianFoundations.Integers (PrimePlace)
open FiniteCoverTheory.DivisibilityMarkings.Host (IsEmb IsProd)
open ShtukaTheory.Scaling (Indep)
open ShtukaTheory.Positive.Cover Matrix
variable {L : Lin} [GaussianFoundations.World L] [Sheaves L] [Places L] {Zn : Zones L} {S : Sites Zn.D} {𝒲 : HeightedPlaceSystem} {𝒵 : Flow}
  {c : GaussianFoundations.Curve L 𝒵} {γ : 𝒵 →ₜ* GalQ}

variable {I : 𝒲.In S} {X : Colours 𝒲} {π₀ : Onto 𝒵 (Z.flow X.G)} (t : Tied Zn c γ) (h : Carries X I c π₀)
include t h

theorem almost {P : ℕ → X.G → GalQ → Prop} (k : Almost c fun q u => ∀ F, GaussianFoundations.Motives.IsFrobenius q.val F →
    (γ u)⁻¹ * F ∈ GaussianFoundations.Motives.inertia q.val → P q (π₀ u).g F) : ∀ᶠ q in atTop, ∀ᵐ ω ∂𝒲.above q, P q (X.g ω) (𝒲.frob ω) := by
  have := Tied.arith t
  obtain ⟨N, k⟩ := ((eventually_cofinite.1 k).image Subtype.val).bddAbove
  filter_upwards [eventually_gt_atTop N, eventually_ge_atTop X.q₀, eventually_ne_atTop 0] with q a b n
  by_cases hq : q.Prime
  swap; simp [𝒲.above_eq_zero (not_or.2 ⟨n, hq⟩)]
  obtain ⟨q, rfl⟩ : ∃ r : Nat.Primes, r.val = q := ⟨⟨q, hq⟩, rfl⟩
  have five := h.five.trans b
  obtain ⟨θ, fr, e⟩ := h.frob q b
  have l := (Tied.law t I five).quasiMeasurePreserving
  filter_upwards [l.ae (not_not.1 fun m => a.not_ge (k ⟨q, m, rfl⟩)), l.ae (AbelianMotives.Cloth.ae_above_iff.2 fr.eq),
    l.ae (AbelianMotives.Cloth.ae_above_iff.2 (GaussianFoundations.Crossings.ae_over c q)), Tied.ae_frob t I five, 𝒲.ae_above q.val] with ω k fr o F ch
  obtain ⟨u, m, pos⟩ := o.length.mem
  rw [e ω ch, ← fr u m pos]
  exact k u m pos _ F.1 (by simpa using F.2 1 u m (by simpa using pos))

theorem dense {A : Set X.G} (o : IsOpen A) (ne : A.Nonempty) :
    ∃ c > 0, ∀ᶠ x in atTop, c ≤ (windowLaw 𝒲 x).real {ω | X.g ω ∈ A} := by
  have := Tied.arith t
  obtain ⟨g, hg⟩ := ne
  let U : Set (Z X.G) := {z | z.t ∈ Set.Ioo 0 (1 / 2) ∧ z.g ∈ A}
  have oU : IsOpen U := (isOpen_Ioo.preimage Z.continuous_t).inter (o.preimage Z.continuous_g)
  obtain ⟨f, one, zero, supp, bound⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_singleton (x := (⟨1 / 4, g⟩ : Z X.G))) oU.isClosed_compl (by norm_num [U, hg])
  have pos : 0 < ∫ z, f z ∂kappa X.G := f.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero supp
    (fun z => (bound z).1) (x := ⟨1 / 4, g⟩) (by rw [one rfl]; exact one_ne_zero)
  have : Nonempty (Z.flow X.G) := ⟨1⟩
  choose! θ fr e using h.frob
  have lim := GaussianFoundations.Crossings.equidistributed (c := c) (q := π₀) (θ := fun p v => (⟨Real.log p.val, (θ p v).g⟩ : Z X.G)) (fun _ _ => rfl)
    ((Weights.Field.tendsto_primeVal.eventually_ge_atTop X.q₀).mono fun p b => ⟨Z.measurable_mk measurable_const
      (Z.measurable_g.comp (fr p b).measurable), (fr p b).eq.mono fun v k a u m l =>
        Z.ext ((π₀.pos_hom u).trans l) (congrArg Z.g (k a u m l) :)⟩) (f := f) f.continuous supp
  rw [← AbelianMotives.kappa_eq_volume] at lim
  refine ⟨_, half_pos pos, ?_⟩
  filter_upwards [(lim.comp Real.tendsto_log_atTop).eventually_const_le (half_lt_self pos),
    eventually_gt_atTop 0, eventually_ge_atTop (X.q₀ : ℝ)] with x le x0 big
  have sum : windowLaw 𝒲 x {ω | X.g ω ∈ A} = _ :=
    𝒲.withDensity_char (fun q => if q ∈ Galois.window ∅ x then .ofReal (Real.log q / q) else 0) _
  have w0 (p : Nat.Primes) : 0 ≤ Real.log p.val / p.val := by positivity
  refine le.trans (tsum_le_of_sum_le' measureReal_nonneg fun s => (ENNReal.ofReal_le_iff_le_toReal ?_).1 ?_)
  · rw [sum, tsum_eq_sum (s := Galois.window ∅ x) (by simp +contextual)]
    exact ENNReal.sum_ne_top.2 fun q m => by
      simp only [m, ite_true]
      finiteness
  rw [ENNReal.ofReal_sum_of_nonneg fun p _ => mul_nonneg (w0 p) (integral_nonneg fun _ => (bound _).1), sum]
  refine (ENNReal.sum_le_tsum s).trans (le_trans (ENNReal.tsum_le_tsum fun p => ?_)
    (ENNReal.tsum_comp_le_tsum_of_injective (f := fun p : Nat.Primes => p.1) Subtype.val_injective _))
  rw [ENNReal.ofReal_mul (w0 p)]
  refine (mul_le_mul_right (integral_le_measure (s := {v | -Real.log x + Real.log p.1 ∈ Set.Ioo 0 (1 / 2) ∧ 1 * (θ p v).g ∈ A})
    (fun v _ => (bound _).2) fun v n => (zero n).le) _).trans ?_
  by_cases w : -Real.log x + Real.log p.1 ∈ Set.Ioo 0 (1 / 2)
  · have p0 : (0 : ℝ) < p.1 := mod_cast p.2.pos
    have l : x ≤ p.1 := (Real.log_le_log_iff x0 p0).1 (by linarith [w.1])
    have m : p.1 ∈ Galois.window ∅ x := Galois.mem_window.2 ⟨p.2, by simp, l, by
      rw [← Real.log_le_log_iff p0 (by positivity), Real.log_mul (by positivity) x0.ne', Real.log_exp]
      linarith [w.2]⟩
    have b : X.q₀ ≤ p.1 := mod_cast big.trans l
    simp only [w, m, true_and, ite_true, one_mul]
    refine le_of_eq (congrArg _ (((Tied.law t I (h.five.trans b)).measure_preimage
      ((Z.measurable_g.comp (fr p b).measurable) o.measurableSet).nullMeasurableSet).symm.trans ?_))
    exact measure_congr ((𝒲.ae_above p.1).mono fun ω k => congrArg (· ∈ A) (e p b ω k).symm)
  · simp only [w, false_and]
    simp

end ShtukaTheory.Positive.Realise

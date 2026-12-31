import Gln.GaussianModel.Foundations.SlidingFunctions.Values.Models.Levels

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Cells
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real
open Motives.Values (surplus)
variable {L : Lin} [World L] {y y' : L.SubspaceFlag} {b e : ℝ}

theorem integral_surplus (s : y.LawSupportedIn (Icc (-b) b)) (m : y.mean = 0) :
    IntegrableOn (fun a => surplus y (a - b)) (Ioi 0) ∧ ∫ a in Ioi 0, surplus y (a - b) = (‖y‖ ^ 2 + b ^ 2) / 2 := by
  have := integral_posPart_sq (P := y.law) (X := (· + b)) (by fun_prop) (y.memLp.add (memLp_const b))
  have e : ∫ x, max (x + b) 0 ^ 2 ∂y.law = ‖y.shift b‖ ^ 2 :=
    (integral_congr_ae (Eventually.mono s fun x k => by rw [max_eq_left (by linarith [k.1])])).trans (norm_comp_sq ..).symm
  simpa [surplus, e, norm_shift_sq, m, sub_sub_eq_add_sub] using this

theorem sq_norm_le_of_surplus (s : y.LawSupportedIn (Icc (-b) b)) (m : y.mean = 0) (s' : y'.LawSupportedIn (Icc (-b) b)) (m' : y'.mean = 0) (p : 0 ≤ b)
    (h : ∀ τ, surplus y τ ≤ surplus y' τ + e) : ‖y‖ ^ 2 ≤ ‖y'‖ ^ 2 + 4 * b * e := by
  obtain ⟨⟨i, a⟩, i', a'⟩ := And.intro (integral_surplus s m) (integral_surplus s' m')
  have j : IntegrableOn ((Ioc 0 (2 * b)).indicator fun _ => e) (Ioi 0) :=
    ((integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const measure_Ioc_lt_top.ne)).integrableOn
  have := setIntegral_mono_on i (i'.add j) measurableSet_Ioi fun x (k : 0 < x) => by
    by_cases l : x ≤ 2 * b
    · simpa [k, l] using h _
    · simpa [l, Motives.Values.surplus_of_ge (a := x - b) (s.mono fun _ m => m.2.trans (by linarith))] using Motives.Values.surplus_nonneg ..
  rw [integral_add' i' j, a, a', integral_indicator_const _ measurableSet_Ioc] at this
  simp [p] at this; linarith

variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z Z' : Flow} (T : Tower D Z) {m : Z → L.SubspaceFlag}

variable {T} in
theorem Probes.models {t η S κ} {q : Onto Z Z'} {A} (h : Probes T m t η S κ q A) : Models T m t η S q A :=
  ⟨h.probed.some.hasLevels, h.frob, h.t_eq, h.subset, h.near⟩

instance [h : HasPreliminaryModels T] : HasModels T where
  fine a := (h.fine a).imp fun _ k c l e p => (k c l e p).imp fun _ k => k.mono fun _ k H m f t S s =>
    let ⟨_, k⟩ := k H m f S s; let ⟨Z', q, A, k, r⟩ := k t; ⟨Z', q, A, k.models, r⟩
  steady B η p := let ⟨b, δ, d, k⟩ := h.steady B η p; ⟨b, δ, d, fun w l ε e U u => (k w l ε e U u).imp fun _ k => ⟨k.1, k.2.mono
    fun _ k H m a b c t S p s => let ⟨_, Z', q, A, k, r⟩ := k H m a b c t S p s; ⟨Z', q, A, k.models, r⟩⟩⟩
  fixed i z η p := (h.fixed i z η p).imp fun _ k ε e t S s => let ⟨_, _, k⟩ := k ε e S s; let ⟨Z', q, A, k, _, r⟩ := k t; ⟨Z', q, A, k.models, r⟩

variable [Averaging L]

theorem mean_sq_norm {N ε : ℝ} (h : Marked m) (bound : ∀ t z, ‖T.avg m t z‖ ≤ N) (one : 1 ≤ N) (κ) (p : 0 < e) (l : b * ε ≤ e) (small : e ≤ 1) :
    ∃ a, ∀ {Z' t S} {q : Onto Z Z'} {A}, Probes T m t (e ^ 2) S κ q A → A.b = b → A.ε = ε → ∀ {ξ}, A.R ^ 7 ≤ exp ξ →
      ∫ z in unitBand Z ξ, |‖T.avg m t z‖ ^ 2 - a| ≤ 13 * N ^ 2 * e := by
  let Q (y : L.SubspaceFlag) := y.LawSupportedIn (Icc (-b) b) ∧ y.mean = 0 ∧ ∀ τ, |surplus y τ - κ τ| ≤ ε
  refine ⟨min (‖Classical.epsilon Q‖ ^ 2) (N ^ 2), ?_⟩
  rintro Z' t S q A k rfl rfl ξ far
  obtain ⟨P⟩ := k.probed
  have x : P.x ^ 7 ≤ A.ε := by linarith [P.le_pow 1 7, P.x_le]
  have sq (z) : ‖T.avg m t z‖ ^ 2 ≤ N ^ 2 := pow_le_pow_left₀ (Flag.norm_nonneg _) (bound t z) 2
  have := A.bddFlags_Y.comp q.hom.continuous.measurable
  refine (Nearly.integral_le (c := 11 * N * e) (ε := 2 * e) ((((P.law far).onto q).and (Nearly.of_integral (c := e) (ε := e)
    (this.d2 (by fun_prop)).integrable (.of_forall fun _ => d2_nonneg ..) p ((k.near ξ).trans_eq (_root_.sq e)))).mono
    (by nlinarith [A.one_le_b, A.ε_pos]) fun z ⟨a, d⟩ => ?_) (by positivity) (sq_nonneg N)
    fun z => abs_sub_le_of_nonneg_of_le (by positivity) (sq z) (by positivity) (min_le_right ..)).trans
    (by rw [probReal_univ]; nlinarith [mul_le_mul_of_nonneg_left one (by positivity : 0 ≤ N * e)])
  have u : Q (A.Y (q z)) := ⟨A.cellLawSupportedInIcc _, A.mean_Y _, fun τ => (a τ).trans x⟩
  have v := Classical.epsilon_spec ⟨_, u⟩
  have le {y y'} (u : Q y) (v : Q y') := sq_norm_le_of_surplus (e := 2 * A.ε) u.1 u.2.1 v.1 v.2.1 A.b_pos.le fun τ => by
    linarith [abs_le.1 (u.2.2 τ), abs_le.1 (v.2.2 τ)]
  have n := abs_le.1 ((Flag.abs_norm_sub_le (A.Y (q z)) (T.avg m t z)).trans d)
  have c : |‖T.avg m t z‖ ^ 2 - ‖A.Y (q z)‖ ^ 2| ≤ 3 * N * e := by
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (Flag.norm_nonneg _) (Flag.norm_nonneg _)), abs_sub_comm]
    exact mul_le_mul (by linarith [bound t z]) (abs_le.2 n) (abs_nonneg _) (by positivity)
  rw [← min_eq_left (sq z)]; refine (abs_min_sub_min_le_max ..).trans (max_le (abs_le.2 ?_) (by simp; positivity))
  constructor <;> linarith [le u v, le v u, abs_le.1 c, mul_le_mul_of_nonneg_right one p.le]

theorem norm_avg_le_of_marking {B ξ : ℝ} (h : IsMarking B ξ m) (t z) : ‖T.avg m t z‖ ≤ (|B| + 1) * (8 * |ξ| + 4) :=
  (T.norm_avg_le h.marked t z).trans (T.total_le (fun ζ => abs_le_of_sq_le_sq (by
    nlinarith [Averages.sq_norm_le (h.moment ζ), max_le (le_abs_self B) (abs_nonneg B), abs_nonneg B]) (by positivity)) (abs_nonneg ξ)
    (fun ζ n => (h.support (by simpa using n)).trans (le_abs_self _)) z)

variable [HasPreliminaryModels T]

theorem norm_eq : ∃ ε, Tiny ε ∧ ∀ᶠ j in atTop, ∀ H m, T.Fine j H m → ∃ a, ∀ t, ∀ ξ ≥ log j ^ 2, ∫ z in unitBand Z ξ, |‖T.avg m t z‖ ^ 2 - a| ≤ ε j := by
  refine (exists_tiny (P := fun j ε => ∀ H m, T.Fine j H m → ∃ a, ∀ t, ∀ ξ ≥ log j ^ 2, ∫ z in unitBand Z ξ, |‖T.avg m t z‖ ^ 2 - a| ≤ ε) fun n => ?_).imp
    fun _ h => ⟨h.1, h.2.mono fun _ h => h.2⟩
  obtain ⟨k, h⟩ := HasPreliminaryModels.fine (T := T) ((n + 7) * 2)
  obtain ⟨K, h⟩ := h (k + 1) (by omega) (k + (n + 7)) (by omega)
  filter_upwards [h, eventually_cast_ge 100, eventually_log_ge (K * 7)] with j h big far H m f
  obtain ⟨κ, h⟩ := h H m f ∅ countable_empty
  have one : (1 : ℝ) ≤ j := by linarith
  have := log_nonneg one
  obtain ⟨a, near⟩ := mean_sq_norm T (N := j ^ 3) (b := j ^ k) (ε := ((j : ℝ) ^ (k + (n + 7)))⁻¹) (e := ((j : ℝ) ^ (n + 7))⁻¹) f.marked (fun t z => by
    grw [norm_avg_le_of_marking T f.toIsMarking, Nat.abs_cast, abs_of_nonneg this, log_le_self j.cast_nonneg]; nlinarith [sq_nonneg (j : ℝ)])
    (one_le_pow₀ one) κ (by positivity) (by rw [pow_add _ k]; field_simp; rfl) (inv_le_one_of_one_le₀ (one_le_pow₀ one))
  refine ⟨a, fun t ξ l => ?_⟩
  obtain ⟨Z', q, A, p, b, -, e, R, -⟩ := h t
  rw [pow_mul, ← inv_pow] at p
  refine (near p b e ?_).trans (by rw [pow_add]; field_simp; linarith)
  rw [R, ← pow_mul, ← log_le_iff_le_exp (by positivity), log_pow]; push_cast; nlinarith

theorem norm_limit {B ξ₀} (h : IsMarking B ξ₀ m) : ∃ a, ∀ ε > 0, ∀ᶠ ξ in atTop, ∀ t, ∫ z in unitBand Z ξ, |‖T.avg m t z‖ ^ 2 - a| ≤ ε := by
  have marked := h.marked
  have key (ε) (p : 0 < ε) : ∃ a, ∀ᶠ ξ in atTop, ∀ t, ∫ z in unitBand Z ξ, |‖T.avg m t z‖ ^ 2 - a| ≤ ε := by
    obtain ⟨N, l, one⟩ := exists_ge_ge ((|B| + 1) * (8 * |ξ₀| + 4)) 1
    obtain ⟨e, pe, le⟩ := exists_between (by positivity : 0 < min 1 (ε / (13 * N ^ 2)))
    obtain ⟨b, k⟩ := HasPreliminaryModels.fixed (T := T) (x := 1) (y := 0) h (by simp) (e ^ 2) (by positivity)
    obtain ⟨η, pη, lη⟩ := exists_between (by positivity : 0 < min (1 / 10000) (e / (|b| + 1)))
    rw [lt_min_iff, lt_div_iff₀' (by positivity)] at le; rw [lt_min_iff, lt_div_iff₀' (c := |b| + 1) (by positivity)] at lη
    obtain ⟨κ, R, k⟩ := k η ⟨pη, lη.1.le⟩ ∅ countable_empty
    obtain ⟨a, near⟩ := mean_sq_norm T (b := b) (ε := η) marked (fun t z => (norm_avg_le_of_marking T h t z).trans l) one κ pe
      (by nlinarith [le_abs_self b]) le.1.le
    exact ⟨a, (tendsto_exp_atTop.eventually_ge_atTop (R ^ 7)).mono fun ξ far t => let ⟨_, _, _, p, r, b, e, _⟩ := k t; (near p b e (r ▸ far)).trans le.2.le⟩
  have mean (a ξ) : |(∫ z in unitBand Z ξ, ‖T.avg m 0 z‖ ^ 2) - a| ≤ ∫ z in unitBand Z ξ, |‖T.avg m 0 z‖ ^ 2 - a| :=
    le_of_eq_of_le (by rw [integral_sub (BddReal.integrable (by fun_prop)) (integrable_const a), integral_const, probReal_univ, one_smul]) abs_integral_le_integral_abs
  obtain ⟨c, lim⟩ := RampLaws.exists_limit (f := fun ξ => ∫ z in unitBand Z ξ, ‖T.avg m 0 z‖ ^ 2) fun ε p =>
    (key _ (half_pos p)).imp fun a k => k.mono fun ξ k => by linarith [mean a ξ, k 0]
  refine ⟨c, fun ε p => ?_⟩
  obtain ⟨a, k⟩ := key _ (half_pos p)
  have := le_of_tendsto (lim.sub_const a).abs (k.mono fun ξ k => (mean a ξ).trans (k 0))
  filter_upwards [k] with ξ k t
  have i (a) : Integrable (fun z => |‖T.avg m t z‖ ^ 2 - a|) (onBand Z ξ) := BddReal.integrable (by fun_prop)
  refine (integral_mono (i c) ((i a).add (integrable_const |a - c|)) fun _ => abs_sub_le ..).trans ?_
  rw [integral_add' (i a) (integrable_const _), integral_const, probReal_univ, one_smul, abs_sub_comm]; linarith [k t]

end GaussianFoundations.SlidingFunctions.Cells

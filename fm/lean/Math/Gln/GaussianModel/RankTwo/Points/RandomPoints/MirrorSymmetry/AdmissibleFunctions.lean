import Gln.GaussianModel.RankTwo.Square.ModerateSize.Pointwise.Defs
import Gln.GaussianModel.RankTwo.Square.ModerateSize.Drift
import Gln.GaussianModel.RankTwo.Square.FarImages.ExcessLaws
import Gln.GaussianModel.RankTwo.Square.FixedPointFunctions.PlacesOfPeriod

noncomputable section
namespace RankTwoForms.Points.Mirror
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Square Square.Moderate Lin.Sub Filter Topology MeasureTheory Set Real

variable {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} (Q : Square Θ) [Q.Crossings] [Q.Pointwise] {α ι κ : Type} [Finite ι] [Finite κ]

omit [Q.Pointwise] in
variable {Q} in
theorem drift_near [Q.Taylor] {A B : Posn → L.Sub ι} {h δ : ℝ} {t : Posn} (a : Q.IsFn ⊤ A) (b : Q.IsFn ⊤ B) (p : 0 < h) (d : ∀ s : Posn, t.1 ≤ s.1 → dist (A s) (B s) ≤ δ) :
    Q.drift h B t ≤ Q.drift h A t + 4 * δ := by
  have o : 0 < h * exp t.1 := by positivity
  have k := (Posn.eventually_ge_atTop 0).mono fun s l => d (t + s) (le_add_of_nonneg_right l)
  have x := abs_taylor_sub a (isFn_const (A t)) b (isFn_const (B t)) o (k.mono fun _ k => add_le_add k (d _ le_rfl))
  have y := abs_taylor_sub (isFn_const (A t)) a (isFn_const (B t)) b o (k.mono fun _ => add_le_add (d _ le_rfl))
  unfold drift; linarith [(abs_le.1 x).1, (abs_le.1 y).1]

structure Ready (H ε : ℝ) (t : Posn) (A : Posn → L.Sub ι) : Prop where
  spanned : Pointwise.Spanned Q H ε A
  dist_le (s t : Posn) : H ≤ exp t.1 → ‖s - t‖ ≤ exp (-H) → dist (A s) (A t) ≤ ε
  drift_le : Q.drift H⁻¹ A t ≤ ε

namespace Ready
variable {Q} {H ε δ : ℝ} {t : Posn} {A B : Posn → L.Sub ι} (r : Ready Q H ε t A)
include r

theorem mono (l : ε ≤ δ) : Ready Q H δ t A := ⟨Pointwise.mono r.spanned l, fun s t a b => (r.dist_le s t a b).trans l, r.drift_le.trans l⟩

theorem reindex (e : ι ≃ κ) : Ready Q H ε t fun t => (A t).reindex e :=
  ⟨Pointwise.reindex e r.spanned, by simpa using r.dist_le, by simpa [drift, taylor] using r.drift_le⟩

theorem copy (g) : Ready Q H ε t fun t => perm g (A t) := ⟨Pointwise.copy g r.spanned, by simpa using r.dist_le, by simpa [drift_perm] using r.drift_le⟩

variable [Q.Taylor] (p : 0 < H)
include p

theorem prod {B : Posn → L.Sub κ} (k : Ready Q H δ t B) : Ready Q H (ε + δ) t fun t => (A t).prod (B t) :=
  ⟨Pointwise.prod r.spanned k.spanned, fun s t a b => by simpa using add_le_add (r.dist_le s t a b) (k.dist_le s t a b),
    (drift_prod (Pointwise.isFn r.spanned) (inv_pos.2 p) (Pointwise.isFn k.spanned) t).trans_le (add_le_add r.drift_le k.drift_le)⟩

theorem near (b : Q.IsFn ⊤ B) (d : ∀ t, dist (A t) (B t) ≤ δ) : Ready Q H (ε + 4 * δ) t B := by
  have n := dist_nonneg.trans (d 0)
  have a := Pointwise.isFn r.spanned
  refine ⟨Pointwise.mono (Pointwise.near r.spanned b (.of_forall d)) (by linarith), fun s t x y => ?_, ?_⟩
  · linarith [dist_triangle4_right (B s) (B t) (A s) (A t), d s, d t, r.dist_le s t x y, dist_comm (A s) (B s), dist_comm (A t) (B t)]
  grw [drift_near a b (inv_pos.2 p) fun s _ => d s, r.drift_le]

end Ready

variable {I P : Type} [TopologicalSpace P] [MeasurableSpace P] (l : Filter I) (H t : I → ℝ) (μ : I → Measure P)

structure Beyond : Prop where
  tendsto : Tendsto H l atTop
  pow_le (N : ℕ) : ∀ᶠ i in l, H i ^ N ≤ exp (t i)

structure Admissible (A : P → Posn → L.Sub ι) : Prop where
  isFn (g) : Q.IsFn ⊤ (A g)
  continuous : Equicontinuous fun t g => A g t
  ready : ∀ ε > 0, ∀ᶠ i in l, ∀ s : Posn, t i ≤ s.1 → μ i {g | ¬Ready Q (H i) ε s (A g)} ≤ .ofReal ε

variable {Q l H t μ}

theorem Beyond.tendsto_leg (b : Beyond l H t) : Tendsto t l atTop := tendsto_exp_comp_atTop.1 (tendsto_atTop_mono' _ (by simpa using! b.pow_le 1) b.tendsto)

namespace Admissible
variable {A : P → Posn → L.Sub ι} {B : P → Posn → L.Sub κ} {θ ε δ : ℝ}

theorem reindex (a : Admissible Q l H t μ A) (e : ι ≃ κ) : Admissible Q l H t μ fun g t => (A g t).reindex e :=
  ⟨fun g => (a.isFn g).reindex e, fun g => by simpa [Metric.equicontinuousAt_iff_right] using a.continuous g,
    fun ε p => (a.ready ε p).mono fun _ h s k => (measure_mono fun _ => mt (·.reindex e)).trans (h s k)⟩

theorem copy (a : Admissible Q l H t μ A) (p) : Admissible Q l H t μ fun g t => perm p (A g t) :=
  ⟨fun g => (a.isFn g).perm p, fun g => by simpa [Metric.equicontinuousAt_iff_right] using a.continuous g,
    fun ε e => (a.ready ε e).mono fun _ h s k => (measure_mono fun _ => mt (·.copy p)).trans (h s k)⟩

theorem comp {R : Type} [TopologicalSpace R] [MeasurableSpace R] {ν : I → Measure R} {f : R → P} (a : Admissible Q l H t μ A) (c : Continuous f)
    (m : ∀ i, MeasurePreserving f (ν i) (μ i)) : Admissible Q l H t ν fun g => A (f g) :=
  ⟨fun _ => a.isFn _, fun g U u => (c.tendsto g).eventually (a.continuous _ U u),
    fun ε e => (a.ready ε e).mono fun i h s k => ((m i).measure_preimage_le _).trans (h s k)⟩

variable [Q.Taylor] (b : Beyond l H t)
include b

theorem prod (a : Admissible Q l H t μ A) (c : Admissible Q l H t μ B) : Admissible Q l H t μ fun g t => (A g t).prod (B g t) := by
  refine ⟨fun g => (a.isFn g).prod (c.isFn g), fun g => Metric.equicontinuousAt_iff_right.2 fun ε e => ?_, fun ε e => ?_⟩ <;> have o := half_pos e
  · filter_upwards [Metric.equicontinuousAt_iff_right.1 (a.continuous g) _ o, Metric.equicontinuousAt_iff_right.1 (c.continuous g) _ o] with h x y t
    simpa using add_lt_add (x t) (y t)
  filter_upwards [a.ready _ o, c.ready _ o, b.tendsto.eventually_gt_atTop 0] with i x y p s k
  rw [← add_halves ε, ENNReal.ofReal_add o.le o.le]
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans (add_le_add (x s k) (y s k)))
  exact fun g n => not_and_or.1 fun h => n (Ready.prod h.1 p h.2)

theorem const (X : L.Sub ι) : Admissible Q l H t μ fun _ _ => X := ⟨fun _ => isFn_const X, fun _ => Metric.equicontinuousAt_iff_right.2 (by simp_all), fun ε e => by
  filter_upwards [b.tendsto.eventually (Pointwise.const (Q := Q) X e), b.tendsto.eventually_gt_atTop 0] with i h p s _
  simp [show Ready Q (H i) ε s fun _ => X from ⟨h, by simp [e.le], le_of_tendsto' (lim_drift (isFn_const X) (inv_pos.2 p) s) (by simp [e.le])⟩]⟩

theorem sigma [Finite α] {A : α → P → Posn → L.Sub ι} (h : ∀ a, Admissible Q l H t μ (A a)) : Admissible Q l H t μ fun g t => .sigma (A · g t) := by
  revert A
  refine Finite.induction_empty_option (P := fun α => ∀ [Finite α] {A : α → P → Posn → L.Sub ι}, (∀ a, Admissible Q l H t μ (A a)) → Admissible Q l H t μ fun g t => .sigma (A · g t))
    (fun {α β} e k _ A h => ?_) (fun {_ A} _ => ?_) (fun {α} _ k _ A h => ?_) α
  · have := Finite.of_equiv _ e.symm
    convert (k fun a => h (e a)).reindex (Equiv.sigmaCongrLeft (β := fun _ => ι) e) using 3
    ext; simp [e.surjective.forall, Function.comp_def]
  · convert const (Q := Q) (μ := μ) b (⊤ : L.Sub (Σ _ : PEmpty, ι)) using 3; ext; simp
  convert ((h none).prod b (k fun a => h (some a))).reindex (κ := Σ _ : Option α, ι) ⟨Sum.elim (⟨none, ·⟩) fun x => ⟨some x.1, x.2⟩,
    fun x => x.1.elim (.inl x.2) fun a => .inr ⟨a, x.2⟩, by rintro (_ | _) <;> rfl, by rintro ⟨_ | _, _⟩ <;> rfl⟩ using 3
  ext; simp [Option.forall, Function.comp_def]

omit b in
theorem continuous_taylor (a : Admissible Q l H t μ A) (p : 0 < θ) (N) : Continuous fun g => Q.taylor θ 0 (A g) fun _ => N :=
  continuous_iff_continuousAt.2 fun g => Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε e => (Metric.equicontinuousAt_iff_right.1 (a.continuous g) ε e).mono fun h k =>
    abs_taylor_sub (a.isFn h) (isFn_const N) (a.isFn g) (isFn_const N) p (.of_forall fun s => by simpa [dist_comm] using (k s).le)

variable [BorelSpace P] [SecondCountableTopology P] [TopologicalSpace.MetrizableSpace P]

omit b in
theorem measurable_error (a : Admissible Q l H t μ A) (p : 0 < θ) (N) :
    Measurable fun y : PrimePlace L × P => |Q.reductionRankModulo y.1 θ (A y.2 y.1.1.frob) N - Q.taylor θ 0 (A y.2) fun _ => N| := by
  refine measurable_swap_iff.1 (measurable_uncurry_of_continuous_of_measurable (u := fun g x => |Q.reductionRankModulo x θ (A g x.1.frob) N - Q.taylor θ 0 (A g) fun _ => N|)
    (fun x => ?_) fun g => measurable_from_prod_countable_right fun r => ?_)
  · exact ((Q.continuous_reductionRankModulo x θ (a.continuous.continuous _) continuous_const).sub (a.continuous_taylor p N)).abs
  exact ((Orbit.measurable_reductionRankModulo Q r θ (A g r.frob) N).sub_const _).abs

theorem agree [∀ i, IsProbabilityMeasure (μ i)] (a : Admissible Q l H t μ A)
    (M : Mat ι κ) (p : 0 < θ) (e : 0 < ε) (d : 0 < δ) : ∀ᶠ i in l, ∀ s ≥ t i, window Θ.primes 1 s
      {x | .ofReal ε < μ i {g | ε < |Q.reductionRankModulo x θ (A g x.1.frob) (ker M) - Q.taylor θ 0 (A g) fun _ => ker M|}} ≤ .ofReal δ := by
  obtain ⟨C, save⟩ := Pointwise.save (Q := Q)
  obtain ⟨c, -, few⟩ := exists_window Q (ε := ε / 2 * δ) (by positivity)
  have big := b.tendsto.eventually_ge_atTop
  filter_upwards [a.ready (ε / 27) (by positivity), big 1, big c, big θ, big θ⁻¹, big (ε / 27)⁻¹, big (Nat.card ι + 2), b.pow_le 1, b.pow_le (C + 1)]
    with i ready one hc h₁ h₂ h₃ card low high s le
  have o : 0 < H i := by linarith
  let B (r : RayPrime) := toMeasurable (μ i) {g | ¬Ready Q (H i) (ε / 27) r.frob (A g)}
  let E := {y : PrimePlace L × P | ε < |Q.reductionRankModulo y.1 θ (A y.2 y.1.1.frob) (ker M) - Q.taylor θ 0 (A y.2) fun _ => ker M| ∧ y.2 ∉ B y.1.1}
  have m : MeasurableSet E := by
    have x : Measurable fun y : RayPrime × P => y.2 ∉ B y.1 := measurable_from_prod_countable_right fun r => (show MeasurableSet (B r) from measurableSet_toMeasurable ..).mem.not
    exact ((measurable_const.lt (a.measurable_error p _)).and (x.comp (measurable_fst.prodMap measurable_id))).setOf
  have late : ∀ᵐ x ∂window Θ.primes 1 s, t i ≤ log x.1 := by
    rw [ae_iff, window_apply]; exact Finset.sum_eq_zero fun r k => by simp [(le.trans (mem_primesIn.1 k).1).not_gt]
  rw [← ENNReal.mul_le_mul_iff_right (a := .ofReal (ε / 2)) (by positivity) (by finiteness), ← ENNReal.ofReal_mul (by positivity)]
  calc
    _ ≤ .ofReal (ε / 2) * window Θ.primes 1 s {x | .ofReal (ε / 2) ≤ μ i (Prod.mk x ⁻¹' E)} := by
      gcongr _ * ?_
      apply measure_mono_ae; filter_upwards [late] with x k h
      refine le_of_not_ge fun n => LT.lt.not_ge h ?_
      refine (measure_mono (t := Prod.mk x ⁻¹' E ∪ B x.1) (by exact fun g h => (em' (g ∈ B x.1)).imp_left (And.intro h))).trans ?_
      grw [measure_union_le, n, measure_toMeasurable, ready x.1.frob k,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      gcongr; linarith
    _ ≤ ∫⁻ g, window Θ.primes 1 s ((·, g) ⁻¹' E) ∂μ i := by
      rw [← Measure.prod_apply_symm m, Measure.prod_apply m]; exact mul_meas_ge_le_lintegral (measurable_measure_prodMk_left m) _
    _ ≤ _ := lintegral_le_const <| .of_forall fun g => by
      have r {x} (h : (x, g) ∈ E) : Ready Q (H i) (ε / 27) x.1.frob (A g) := not_not.1 fun n => h.2 (subset_toMeasurable _ _ n)
      obtain z | ⟨y, z⟩ := ((·, g) ⁻¹' E).eq_empty_or_nonempty; simp [z]
      have := save M (r z).spanned card (inv_le_of_inv_le₀ (by positivity) h₃) (r z).dist_le ⟨inv_le_of_inv_le₀ p h₂, h₁⟩
      have := few _ s _ this (one_le_pow₀ one) (by grw [hc, ← pow_succ', high, le])
      refine (measure_mono_ae ?_).trans this
      filter_upwards [late] with x k h n
      refine h.1.not_ge ?_
      linarith [(r h).drift_le, n (by grw [← pow_one (H i), low, k, exp_log (mod_cast x.1.2.pos)])]

end Admissible
end RankTwoForms.Points.Mirror

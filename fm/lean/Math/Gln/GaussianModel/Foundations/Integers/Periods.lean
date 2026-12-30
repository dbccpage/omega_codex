import Gln.GaussianModel.Foundations.Integers.LargePrimesUnramified
import Gln.GaussianModel.Foundations.Integers.Codes
import Gln.GaussianModel.Foundations.Integers.CongruentRoots

noncomputable section
namespace GaussianFoundations.Integers
open Lin.Sub Filter Topology Galois Places MeasureTheory Set

class ThetaPeriods : Prop where
  unramified {L : Lin} [World L] [Sheaves L] [Places L] [HasCopies L] (Θ : Theta L) : Unramified Θ.primes Θ.field
  period {L : Lin} [World L] [Sheaves L] [Places L] [HasCopies L] {Θ : Theta L} {Z : Flow} (N : Above Θ Z) : ∀ᶠ x in likely Θ.primes,
    ∀ (ι : Type) [Finite ι] (B : L.Sub ι), Θ.field B → val x.2 (N.act (Z.real (Real.log x.1)) B) = val x.2 B

variable {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Theta L} {ι : Type} [Finite ι] {Z : Flow} {A : L.Sub ι}

theorem Acts.val_mul {F : SubField L} (ρ : Acts Z F) {v u} (h : u ∈ ρ.periods v) (m : F A) (z) : val v (ρ (z * u) A) = val v (ρ z A) := by
  rw [ρ.mul_apply _ _ m, h _ _ (ρ.mem z m)]

namespace Cover
variable [ThetaPeriods] [HasCopies L] (N : Cover Θ Z)

theorem exists_period : ∀ᶠ x in likely Θ.primes, ∃ u ∈ N.act.periods x.2, Z.pos u = Real.log x.1 := (ThetaPeriods.period N.toAbove).mono fun x h => by
  obtain ⟨g, e⟩ := N.galExt.conjugate_point ((SitedFieldEmbedding.id L).toPartialFieldEmb _) _ (point x.2) (point x.2) h
  exact ⟨g.1⁻¹ * Z.real (Real.log x.1), fun ι _ B m => by simpa [m] using e (N.act.mem g.1⁻¹ m), by simp [Z.mem_ker.1 g.2]⟩

variable [Theory]

theorem unramified : Unramified Θ.primes N.field := N.unramified_of (ThetaPeriods.unramified Θ)

theorem dist_period (m : N.field A) {ε : ℝ} (e : 0 < ε) : ∀ᶠ x in likely Θ.primes, ∀ u ∈ N.act.periods x.2, ∀ z, Z.pos (z * u) = 0 →
    dist A (N.act (z * u) A) < dist (val x.2 A) (val x.2 (N.act z A)) + ε :=
  (eventually_forall_dist Z.isCompact_ker (N.act.continuous m) (fun u => N.unramified (N.act.mem u m) m) e).mono fun x h u k z p => by
    simpa only [N.act.val_mul k m, dist_comm] using h _ p

theorem asymptotic (m : N.field A) (i : Function.Injective (N.act · A)) {l : Filter (PrimePlace L)} (le : l ≤ likely Θ.primes) {θ : PrimePlace L → Z}
    (h : Tendsto (fun x : PrimePlace L => dist (val x.2 A) (val x.2 (N.act (θ x)⁻¹ A))) l (𝓝 0)) {V : Set Z} (n : V ∈ 𝓝 1) :
    ∀ᶠ x in l, ∀ u ∈ N.act.periods x.2, Z.pos u = Z.pos (θ x) → (θ x)⁻¹ * u ∈ V := by
  obtain ⟨δ, d, near⟩ := exists_near_one (N.act.continuous m) i n
  filter_upwards [le (N.dist_period m (half_pos d)), h.eventually_lt_const (half_pos d)] with x h k u per pos
  exact near _ (by simp [pos]) (by rw [N.act.one_apply m, dist_comm]; linarith [h u per (θ x)⁻¹ (by simp [pos])])

omit [Theory] in
private theorem exists_cls (m : N.field A) : ∃ θ : PrimePlace L → Z, Measurable θ ∧ (∀ x, Z.pos (θ x) = Real.log x.1) ∧
    Tendsto (fun x : PrimePlace L => dist (val x.2 A) (val x.2 (N.act (θ x)⁻¹ A))) (likely Θ.primes) (𝓝 0) := by
  classical
  obtain ⟨g, dense⟩ := TopologicalSpace.exists_dense_seq Z.ker
  let P (p : Nat.Primes) (v : L.Place) (k : Z.ker) := dist (val v A) (val v (N.act (Z.real (Real.log p) * k)⁻¹ A)) < (Real.log p)⁻¹
  have ex p v : ∃ n, (∃ j, P p v (g j)) → P p v (g n) := by by_cases h : ∃ j, P p v (g j); exacts [h.imp fun _ h _ => h, ⟨0, h.elim⟩]
  refine ⟨fun x => Z.real (Real.log x.1) * g (Nat.find (ex x.1 x.2)), measurable_from_prod_countable_right fun p => ?_, fun x => by simp [Z.mem_ker.1 (g _).2],
    squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ (tendsto_log_prime.comp tendsto_fst_likely).inv_tendsto_atTop⟩
  · have meas n : Measurable (P p · (g n)) := (continuous_dist_val _ _).measurable.lt measurable_const
    exact (measurable_from_nat (f := fun n => Z.real (Real.log p) * g n)).comp
      (measurable_find (ex p) fun n => measurableSet_setOfPred.2 ((Measurable.exists meas).imp (meas n)))
  filter_upwards [N.exists_period] with x ⟨u, per, pos⟩
  refine le_of_lt (Nat.find_spec (ex x.1 x.2) (dense.exists_mem_open (s := {k | P x.1 x.2 k})
    (isOpen_lt (continuous_const.dist ((val _).continuous.comp ((N.act.continuous m).comp (by fun_prop)))) continuous_const) ⟨⟨_, Z.pos_phase u⟩, ?_⟩))
  simpa [P, -mul_inv_rev, ← pos, ← N.act.val_mul per m u⁻¹, m] using log_prime_pos x.1

theorem crosses [CodeSymmetries] (θ : Classes Θ.primes Z) (m : N.field A)
    (near : ∀ V ∈ 𝓝 (1 : Z), ∀ᶠ x in most Θ.primes, ∃ u ∈ N.act.periods x.2, Z.pos u = Real.log x.1 ∧ (θ.cls x)⁻¹ * u ∈ V) : θ.Crosses (N.act · A) := by
  intro ε e
  have p : 0 < ε / 4 := by positivity
  obtain ⟨δ, d, n, n0, κ, _, C, c, norm⟩ := N.exists_norm m p
  obtain ⟨h, h0, cross⟩ := (θ.isCode_of_theta N.toAbove c).crosses (min (δ / 2) (ε / 2)) (by positivity)
  refine ⟨h / n, by positivity, fun z => ?_⟩
  have b := N.act.mem z m
  have good := most_iff.2 ((near _ (Metric.tendsto_nhds.1 (N.act.tendsto_one b) _ p)).and (most_le_likely (N.dist_period b p))) θ.length
  filter_upwards [cross z, good.eventually_le_const (ENNReal.ofReal_pos.2 (half_pos e))] with P h₁ h₂
  refine (measure_mono fun x m' => ?_).trans ((measure_union_le _ _).trans ((add_le_add h₁ h₂).trans ?_))
  swap; · grw [min_le_right, ← ENNReal.ofReal_add (half_pos e).le (half_pos e).le, add_halves]
  by_contra k
  simp only [mem_union, mem_ofPred_eq, m'.1, true_and, not_or, not_lt, not_not] at k
  obtain ⟨l, ⟨u, per, pos, close⟩, defect⟩ := k
  have := Z.exp_pos z; have := weight_pos x.1; have := order_nonneg (Θ.primes.div x.1) x.2
  set a := h / n * Z.exp z * (Real.log x.1 / x.1 * order (Θ.primes.div x.1) x.2) with ha
  obtain ⟨g, g0, l⟩ := norm x.2 z (z * (θ.cls x)⁻¹) a (by positivity) (lt_of_le_of_lt (by rw [ha, thickDist]; apply le_of_eq; congr 1; field_simp)
    ((l.trans (min_le_left ..)).trans_lt (half_lt_self d)))
  obtain ⟨w, hw⟩ := mul_left_surjective z (g * (z * (θ.cls x)⁻¹))
  have w0 : Z.pos (w * u) = 0 := by have := congrArg Z.pos hw; simp [g0, θ.pos_cls] at this; simp [this, pos]
  rw [← hw] at l
  have h₃ := defect u per w w0
  simp only [N.act.apply_apply _ _ m, ← mul_assoc] at h₃ close l
  have h₄ := locDist_le_add x.2 a (N.act z A) (N.act (z * (θ.cls x)⁻¹) A) (N.act z A) (N.act (z * w) A)
  rw [dist_self, ← N.act.dist_mul m m _ _ u] at h₄
  have : ε < locDist x.2 a (N.act z A) (N.act (z * (θ.cls x)⁻¹) A) := m'.2
  linarith [(le_locDist ..).trans l, dist_triangle (N.act (z * (θ.cls x)⁻¹ * u) A) (N.act z A) (N.act (z * w * u) A)]

omit [ThetaPeriods] [Sheaves L] [Places L] in
theorem fieldOf_eq (m : N.field A) (i : Function.Injective (N.act · A)) (k : Θ.field ≤ fieldOf (N.act · A)) : fieldOf (N.act · A) = N.field :=
  have le : fieldOf (N.act · A) ≤ N.field := fieldOf_le.2 ⟨N.act.constants_le, fun _ => N.act.mem _ m⟩
  le.antisymm <| by
    refine fun ι _ X x => N.facts.intermediate k le x fun g h => ?_
    rw [galExt_apply, i (a₁ := g) (a₂ := 1) (by simpa [m] using h _ _ (fieldOf_self _ 1)), N.act.one_apply x]

end Cover

theorem exists_pos_eventually_le_window_univ [PrimeNumbers] (D : PrimeDivisors L Nat.Primes) {ℓ : ℝ} (l : 0 < ℓ) : ∃ c > 0, ∀ᶠ P in atTop, c ≤ window D ℓ P univ := by
  obtain ⟨c, p, h⟩ := ratPrimes.exists_window (r := ℓ / 3) (by positivity)
  refine ⟨.ofReal c, by simpa, ((Probe.tendsto_real.comp (tendsto_atTop_add_const_right _ (ℓ / 2) tendsto_id)).eventually h).mono fun P ⟨s, near, le⟩ => ?_⟩
  simp only [window_apply, mem_univ, ofPred_true, measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun p _ => (weight_pos p).le]
  simp [Primes.weight, Real.exp_log (prime_pos _)] at le
  refine ENNReal.ofReal_le_ofReal (le.trans (Finset.sum_le_sum_of_subset_of_nonneg (fun p m => ?_) fun p _ _ => (weight_pos p).le))
  have := abs_le.1 (show |Real.log p - (P + ℓ / 2)| ≤ _ from near p m)
  exact mem_primesIn.2 ⟨by linarith, by linarith⟩

theorem Cover.exists_classes [PrimeNumbers] [ThetaPeriods] [Theory] [CodeSymmetries] [HasCopies L] (N : Cover Θ Z) (m : N.field A)
    (i : Function.Injective (N.act · A)) : ∃ θ : Classes Θ.primes Z, θ.given = univ ∧
      ∀ {κ : Type} [Finite κ] {B : L.Sub κ}, N.field B → FiniteHeight (N.act · B) → θ.IsCode (N.act · B) := by
  obtain ⟨θ, meas, pos, lim⟩ := N.exists_cls m
  refine ⟨⟨univ, θ, .univ, meas, pos, 1, exists_pos_eventually_le_window_univ _ one_pos⟩, rfl, fun b f => ⟨N.act.uniformContinuous b, f.auxCondition_of_finiteHeight, N.crosses _ b fun V n => most_le_likely ?_⟩⟩
  filter_upwards [N.exists_period, N.asymptotic m i le_rfl lim n] with x ⟨u, per, e⟩ h using ⟨u, per, e, h u per (e.trans (pos x).symm)⟩

end GaussianFoundations.Integers

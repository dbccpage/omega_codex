import Gln.GaussianModel.Foundations.SlidingFunctions.Recurrence.Grading
import Gln.GaussianModel.Foundations.Motives.FlagCodes.Recurrence
import Gln.GaussianModel.Foundations.Motives.Averages.Main
import Gln.GaussianModel.Foundations.Motives.Reductions.Reductions

noncomputable section
namespace GaussianFoundations.SlidingFunctions.RecurrentFamily
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real
open GaussianFoundations.Integers (PrimePlace placesOver most locDist Acts weight_pos)
open Arms (lowOrder HasPositiveWindowDensity most_liesOver Line)
variable {L : Lin} [World L] {E : L.Sub Unit} {y z : L.SubspaceFlag} {ε h H : ℝ}

theorem integral_steps (f : z.IsFinite) (F : L.Sub Unit → ℝ) {a} (i : Integrates (fun t => F (z t)) a) :
    ∑ X ∈ Set.Finite.toFinset f, volume.real (z ⁻¹' {X}) * F X = a := by
  have m X : MeasurableSet (z ⁻¹' {X}) := .of_compl (measurableSet_step z isOpen_compl_singleton)
  rw [← i.2, ← setIntegral_univ, show univ = ⋃ X ∈ Set.Finite.toFinset f, z ⁻¹' {X} from
    (eq_univ_of_forall fun t => mem_iUnion₂.2 ⟨z t, (Set.Finite.mem_toFinset f).2 ⟨t, rfl⟩, rfl⟩).symm,
    integral_biUnion_finset _ (fun X _ => m X) (pairwiseDisjoint_fiber ..) fun _ _ => i.1.integrableOn]
  exact Finset.sum_congr rfl fun X _ => by rw [setIntegral_congr_fun (g := fun _ => F X) (m X) fun _ e => congrArg F e]; simp

variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {v : L.Place} {a : ℝ}

def loss (E : L.Sub Unit) (y : L.SubspaceFlag) (v : L.Place) (a : ℝ) : ℝ := (y.map (redMap v a)).meanOn (redAt v a E) - y.meanOn E

theorem integrates_loss (E : L.Sub Unit) (y : L.SubspaceFlag) (v a) :
    Integrates (fun t => rk (y t ⊔ E) - rk (redAt v a (y t) ⊔ redAt v a E)) (loss E y v a) :=
  (((y.map (redMap v a)).integrates_meanOn (redAt v a E)).sub (y.integrates_meanOn E)).congr (by simp [← rk_redAt_inf_sub]) rfl

theorem cost_liouville_inequality_loss (n : Neutral E) (e : 0 < ε) (p : 0 ≤ H) (l : y.height ≤ .ofReal H) : HasTotalLengthLeCost H fun v a => loss E y v a - ε := by
  obtain ⟨z, s, d, -, le⟩ := exists_simple y (half_pos e)
  have b X (m : X ∈ Set.Finite.toFinset s.isFinite) : Bdl X := let ⟨t, e⟩ := (Set.Finite.mem_toFinset _).1 m; e ▸ s.bdl t
  refine (HasTotalLengthLeCost.sum fun X m => (((cost_lengthBound_sup (b X m) n.1).le (K := ht X) (by
    linarith [n.2, ht_nonneg (Bdl.inf (b X m) n.1), ht_nonneg (Bdl.sup (b X m) n.1)])).const_mul
      (measureReal_nonneg (μ := volume) (s := z ⁻¹' {X})))).mono ?_ fun v _ a _ => ?_
  · exact (integral_steps _ _ (integrates_ht s.height_ne_top)).trans_le (ENNReal.toReal_le_of_le_ofReal p (le.trans l))
  rw [integral_steps s.isFinite _ (integrates_loss E z v a)]
  have := (integrates_loss E y v a).le ((integrates_loss E z v a).add ((integrates_dist z y).mul 2)) fun t => by
    have u := (abs_rk_sub_le _ _).trans (dist_sup_sup (z t) E (y t) E)
    have w := (abs_rk_sub_le _ _).trans (dist_sup_sup (redAt v a (z t)) (redAt v a E) (redAt v a (y t)) (redAt v a E))
    rw [dist_self, abs_le] at u w; linarith [(redAt v a).dist_le (z t) (y t)]
  have := dist_le_d2 z y
  simp at this; linarith

theorem flagDist_grade_le {E'} (h : IsCompl E E') (n : Neutral E) (n' : Neutral E') (r : RegularPlace v) (p : 0 < a) (y z : L.SubspaceFlag) :
    flagDist v a (y.map (grade h)) (z.map (grade h)) ≤ flagDist v a y z + 2 * (loss E y v a + loss E z v a) := by
  have k : IsCompl (redAt v a E) (redAt v a E') := .of_eq (by simp [← redAt_inf n n', h.inf_eq_bot]) (by simp [← redAt_sup n n', h.sup_eq_top])
  have near (y : L.SubspaceFlag) := (integrates_dist ((y.map (redMap v a)).map (grade k)) ((y.map (grade h)).map (redMap v a))).le
    ((integrates_loss E y v a).mul 2) fun t => by
      simp only [Flag.map_apply, redMap_apply, grade_apply]
      grw [dist_sup_redAt, dist_inf_redAt, dist_inf_redAt, dist_sup_redAt]
      rw [← rk_redAt_inf_sub (y t ⊓ E), (k.disjoint.mono ((redAt v a).mono inf_le_right) ((redAt v a).mono inf_le_right)).eq_bot,
        (h.disjoint.mono inf_le_right inf_le_right).eq_bot, (k.codisjoint.mono_left ((redAt v a).mono le_sup_right)).eq_top]
      simp [sup_assoc, h.sup_eq_top, two_mul]
  simp only [r.flagDist_eq p]
  grw [dist_triangle4 _ ((y.map (redMap v a)).map (grade k)) ((z.map (redMap v a)).map (grade k)), near z, dist_comm, near y, (isSpec_grade k).dist_le]
  linarith

theorem IsGrading.most {G : L.SubspaceFlag → L.SubspaceFlag} (g : IsGrading G) (e : 0 < ε) (p : 0 < h) (q : 0 ≤ H) {Y : ℝ → L.SubspaceFlag}
    (f : ∀ ξ, (Y ξ).height ≤ .ofReal (H * exp ξ)) (ξ : ℝ) : ∀ᶠ ω in most D,
      flagDist ω.2 (lowOrder D h ω) (G (Y ξ)) (G (Y (ξ - log ω.1))) ≤ flagDist ω.2 (lowOrder D h ω) (Y ξ) (Y (ξ - log ω.1)) + ε := by
  induction g generalizing ε Y with
  | id => simp [e.le]
  | comp _ g a b =>
    filter_upwards [a (half_pos e) fun ξ => (g.height_le _).trans (f ξ), b (half_pos e) f] with ω a b
    simp only [Function.comp]; linarith
  | @step E E' c n n' =>
    replace e : 0 < ε / 8 := by positivity
    have low : ∀ᶠ ω in GaussianFoundations.Integers.most D, loss E (Y (ξ - log ω.1)) ω.2 (lowOrder D h ω) - ε / 8 ≤ ε / 8 := by
      refine Integers.most_le_likely (Integers.likely_iff.2 (tendsto_nhds_bot_mono' (ENNReal.ofReal_zero ▸ ENNReal.tendsto_ofReal
        (tendsto_const_nhds (x := H * exp ξ / (ε / 8)).div_atTop (Integers.tendsto_log_prime.const_mul_atTop p)) :) fun r => ?_))
      have a := Integers.prime_pos r; have b := Integers.log_prime_pos r
      have l := (cost_liouville_inequality_loss n e (by positivity) (f (ξ - log r))).measure_le D e r (mul_pos p (weight_pos r))
      rw [exp_sub, exp_log a] at l
      refine (ofReal_measureReal (by finiteness)).ge.trans (ENNReal.ofReal_le_ofReal (le_trans ?_ (l.trans_eq (by field_simp))))
      exact measureReal_mono fun v k => ⟨_, le_rfl, not_le.1 k⟩
    filter_upwards [low, (cost_liouville_inequality_loss n e (by positivity) (f ξ)).typical.most D e p, most_liesOver] with ω l u o
    have u := u (lowOrder D h ω) (mul_assoc ..).ge
    grw [flagDist_grade_le c n n' o.regular (mul_pos (mul_pos p (weight_pos _)) o.pos)]; linarith

variable (D) in
structure Levels (A : ℕ → ℝ → L.SubspaceFlag) (e : ℕ → ℝ) : Prop where
  height_le : ∃ H ≥ 0, ∀ a ξ, (A a ξ).height ≤ .ofReal (H * exp ξ)
  continuous (a : ℕ) : UniformContinuous fun ξ => Sq.mk (A a ξ)
  small : Tendsto e atTop (𝓝 0)
  graded (a : ℕ) : ∃ G, IsGrading G ∧ ∀ ξ, d2 (G (A (a + 1) ξ)) (A a ξ) + e (a + 1) ≤ e a
  eventuallyRecurrent (Ξ : Finset ℝ) : ∀ ε > 0, ∀ᶠ a in atTop, ∃ h > 0,
    HasPositiveWindowDensity D fun ω => ∀ ξ ∈ Ξ, rampDist ω.2 (lowOrder D h ω) (A a ξ) (A a (ξ - log ω.1)) ≤ ε

theorem Levels.exists_recurrent {A : ℕ → ℝ → L.SubspaceFlag} {e} (f : Levels D A e) : ∃ (C : ℝ → L.SubspaceFlag) (X : ℝ → L.Sub Unit), (∀ ξ, d2 (A 0 ξ) (C ξ) ≤ e 0) ∧
    Recurrent D X ∧ ∀ {Z : Flow} {N : Galois.SubField L} {ρ : Acts Z N}, LiesAlong ρ X → ∃ l : Line Z, l.Holds ρ C := by
  obtain ⟨C, G, zero, g, near⟩ := exists_corrected f.small f.graded
  obtain ⟨H, q, le⟩ := f.height_le
  have t : TendstoUniformly (fun a ξ => Sq.mk (G a (A a ξ))) (fun ξ => ⟨C ξ⟩) atTop := Metric.tendstoUniformly_iff.2 fun ε p =>
    (f.small.eventually_lt_const p).mono fun a l ξ => (d2_comm ..).trans_lt ((near a ξ).trans_lt l)
  have u := t.uniformContinuous (.of_forall fun a =>
    (LipschitzWith.mk_one (f := fun y : Sq _ => Sq.mk (G a y.1)) fun _ _ => (g a).d2_le ..).uniformContinuous.comp (f.continuous a))
  obtain ⟨S, c, on⟩ : ∃ S : Set Site, S.Countable ∧ ∀ ξ, (C ξ).In (On S ·) := by
    choose S _ c o using fun ξ : ℚ => In.exists_countable (y := C ξ) (S := univ) fun t => let ⟨_, _, o⟩ := exists_on (C ξ t); On.mono o (subset_univ _)
    exact ⟨_, countable_iUnion c, fun ξ => Rat.denseRange_cast.induction_on ξ ((isClosed_in (On.closed _ _)).preimage (Sq.continuous_val.comp u.continuous))
      fun ξ t => On.mono (o ξ t) (subset_iUnion S ξ)⟩
  obtain ⟨K⟩ := IndependentSpectators.nonempty L c Unit
  refine ⟨C, fun ξ => stack K.gauss (C ξ), by simpa [zero] using near 0, ⟨Metric.uniformContinuous_iff.2 fun ε p => ?_, fun ε p => ⟨H, fun ξ => ?_⟩,
    fun Ξ ε p ι i => ?_⟩, fun {Z N ρ} ⟨n, z, c, add, k⟩ => ?_⟩
  · exact (Metric.uniformContinuous_iff.1 u ε p).imp fun δ h => ⟨h.1, fun a b l =>
      ((K.dist_stack_le (on a) (on b)).trans (by simpa using dist_le_d2 (C a) (C b))).trans_lt (h.2 l)⟩
  · have := (eheight_le_iff (by positivity)).1 ((K.eheight_stack_le (on ξ)).trans (height_le_of_tendsto (converges_iff.2 (t.tendsto_at ξ)).tendsto
      (.of_forall fun a => ((g a).height_le _).trans (le a ξ))))
    exact ⟨_, this.1, by simpa using p.le, this.2⟩
  · replace p : 0 < ε / 5 := by positivity
    obtain ⟨a, ⟨h, h₀, r⟩, l⟩ := ((f.eventuallyRecurrent Ξ _ p).and (f.small.eventually_le_const p)).exists
    refine ⟨_, mul_pos p h₀, r.mp ?_ ι i⟩
    filter_upwards [most_liesOver, Ξ.eventually_all.2 fun ξ _ => (g a).most (D := D) p (mul_pos p h₀) q (le a) ξ] with ω o k r ξ m
    have pos {h} (p : 0 < h) : 0 < lowOrder D h ω := mul_pos (mul_pos p (weight_pos _)) o.pos
    have d ξ : dist (C ξ) (G a (A a ξ)) ≤ ε / 5 := le_trans (by simpa [dist_comm] using dist_le_d2 (G a (A a ξ)) (C ξ)) ((near a ξ).trans l)
    rw [Integers.thickDist, ← mul_assoc]
    grw [K.locDist_stack_le o.regular (pos (mul_pos p h₀)) (on _) (on _), flagDist_le_add _ _ _ (pos (mul_pos p h₀)) (G a (A a ξ)) (G a (A a (ξ - log ω.1))),
      k ξ m, d, d, flagDist, reduced_le_rampDist₁ o.regular _ _ (pos h₀) (pos (mul_pos p h₀)), rampDist₁_le, r ξ m]
    rw [show lowOrder D (ε / 5 * h) ω = ε / 5 * lowOrder D h ω by simp only [lowOrder, mul_assoc], mul_div_cancel_right₀ _ (pos h₀).ne']
    linarith
  · have r ξ := K.recover_stack (ρ (z ξ)) (on 0) (on ξ) n (k ξ).2.symm
    exact ⟨⟨z, c, add, fun ξ => (k ξ).1⟩, fun t => (r 0 t).1, fun ξ => Flag.ext fun t => (Arms.move_apply (fun t => (r 0 t).1) t).trans (r ξ t).2⟩

end GaussianFoundations.SlidingFunctions.RecurrentFamily

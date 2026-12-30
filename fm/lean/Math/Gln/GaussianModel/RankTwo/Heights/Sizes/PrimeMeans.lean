import Gln.GaussianModel.RankTwo.Points.RandomPoints.TypicalPrimes
import Gln.GaussianModel.RankTwo.Points.Legs.PrimeLaws
import Gln.GaussianModel.RankTwo.Foundations.TypicalSequences.Integral
import Gln.GaussianModel.RankTwo.Heights.PositionBoxes

noncomputable section
namespace RankTwoForms.Heights
open GaussianFoundations Maass Points Filter Topology MeasureTheory Real

variable {D : MainLog → ℝ} {ℓ ε B : ℝ}

theorem weight_nonneg (p : RayPrime) : 0 ≤ log p / p := div_nonneg (log_natCast_nonneg _) (Nat.cast_nonneg _)

variable (D) in
def atPrincipal (t : ℝ) (p : RayPrime) : ℝ := if p.cls = 0 then D (LogLeg.main p.leg.log - (t, 0)) else 0

theorem eventually_integral_le (c : Continuous D) (pos : ∀ u, 0 ≤ D u) (ℓ) (e : 0 < ε) :
    ∀ᶠ t in atTop, (∫ u in Set.Icc 0 ℓ ×ˢ Metric.closedBall 0 2⁻¹, D u) / rayNum ≤ ∑ p ∈ primesIn ℓ t, log p / p * atPrincipal D t p + ε := by
  obtain ⟨f, c, k, le, zero, lt⟩ := exists_minorant c pos ℓ e
  filter_upwards [((tendsto_frob f c k).comp (Posn.tendsto_mk_atTop 0)).eventually_const_le lt] with t h
  rw [Function.comp, tsum_eq_sum (s := primesIn ℓ t) fun p m => by rw [zero _ fun ⟨h, _⟩ => m (by simp at h ⊢; clear * - h; grind), mul_zero]] at h
  refine sub_le_iff_le_add.1 (h.trans (Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (weight_nonneg p)))
  rw [atPrincipal]; split_ifs with z
  · exact (le _).trans_eq (by rw [← p.lift_frob]; congr 1; ext <;> simp [Posn.lift])
  refine (zero _ fun m => z ((congrArg (·.2.2) p.lift_frob).symm.trans ?_)).le
  rw [Posn.lift, show p.frob.2.2 = 0 by simpa using m.2.2]; ext; simp [RayClass.lift]

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {I : Type} {𝒰 : Ultrafilter I} {t t' : I → ℝ} {q : (I → PrimePlace L) → Prop}

variable (W 𝒰 t) in
def around : Filter (I → PrimePlace L) := ⨆ c, typical 𝒰 fun n => primeLaw W (t n + c)

instance [Unbounded (𝒰 : Filter I)] : CountableInterFilter (around W 𝒰 t) :=
  ⟨fun _ c h => mem_iSup.2 fun k => (countable_sInter_mem c).2 fun s m => mem_iSup.1 (h s m) k⟩

theorem typical_mem_window (ℓ) : ∀ᶠ ω in typical 𝒰 fun n => window W.primes ℓ (t n), ∀ᶠ n in 𝒰, (ω n).1 ∈ primesIn ℓ (t n) :=
  typical_of_ae (p := fun n (x : PrimePlace L) => x.1 ∈ primesIn ℓ (t n)) <| .of_forall fun n => by
    rw [ae_iff, window_apply]; exact Finset.sum_eq_zero fun p m => by simp [m, -mem_primesIn]

theorem tendsto_of_typical {P : Type} [MeasurableSpace P] {μ : I → Measure P} {p : I → P → Prop} (h : ∀ᶠ ω in typical 𝒰 μ, ∀ᶠ n in 𝒰, p n (ω n)) :
    Tendsto (fun n => μ n {x | ¬p n x}) 𝒰 (𝓝 0) := ENNReal.tendsto_nhds_zero.2 fun ε e => by
  cases isEmpty_or_nonempty P
  · simp [Measure.eq_zero_of_isEmpty]
  obtain ⟨B, small, k⟩ := h ε e
  filter_upwards [small, Weight.eventually_forall (p := fun n x => x ∉ B n → p n x) fun ω => Ultrafilter.eventually_imp.2 (k ω)] with n a b
  exact (measure_mono fun x => not_imp_comm.1 (b x)).trans a

variable (W) in
theorem eventually_window : ∀ᶠ t in atTop, ∀ S,
    primeLaw W t S ≤ 2 * window W.primes 1 t S ∧ window W.primes 1 t S ≤ 2 * primeLaw W t S := by
  have k := Motives.PrimeWeights.tendsto_window (D := W.primes) zero_le_one
  filter_upwards [eventually_ge_atTop firstWindow, k.eventually_const_le (u := 2⁻¹) (by simp), k.eventually_le_const (u := 2) (by simp)] with t o a b S
  rw [primeLaw_eq o, Measure.smul_apply, smul_eq_mul]
  exact ⟨by grw [← a, inv_inv], by grw [b, ENNReal.mul_inv_cancel_left two_ne_zero (by simp)]⟩

theorem window_le_around (top : Tendsto t 𝒰 atTop) (b : ∀ᶠ n in 𝒰, |t' n - t n| ≤ B) (ℓ) :
    (typical 𝒰 fun n => window W.primes ℓ (t' n)) ≤ around W 𝒰 t := fun q h ε e => by
  let s := Finset.Icc ⌊-B⌋ ⌊B + ℓ⌋
  choose A small k using fun k : ℤ => mem_iSup.1 h k (ε / s.card / 2) (by simp [e.ne'])
  refine ⟨fun n => ⋂ k ∈ s, A k n, ?_, fun ω m => ((Ultrafilter.eventually_exists_mem_iff s.finite_toSet).1 (by simpa using m)).elim (k · ω ·.2)⟩
  filter_upwards [b, s.eventually_all.2 fun k _ => (small k).and ((tendsto_atTop_add_const_right _ (k : ℝ) top).eventually (eventually_window W))] with n b h
  refine le_trans ?_ ((s.sum_le_card_nsmul (fun k => window W.primes 1 (t n + k) (⋂ k ∈ s, A k n)) (ε / s.card) fun k m => ?_).trans
    (by simp [ENNReal.mul_div_le]))
  · simp only [window_apply]
    rw [← Finset.sum_fiberwise_of_maps_to (t := s) (g := fun p : RayPrime => ⌊log p - t n⌋) fun p m =>
      have := mem_primesIn.1 m; Finset.mem_Icc.2 ⟨Int.floor_mono (by grind), Int.floor_mono (by grind)⟩]
    exact Finset.sum_le_sum fun k _ => Finset.sum_le_sum_of_subset fun p m =>
      have := Int.floor_eq_iff.1 (Finset.mem_filter.1 m).2; mem_primesIn.2 ⟨by linarith, by linarith⟩
  · grw [Set.iInter₂_subset k m, ((h k m).2 _).2, (h k m).1, ENNReal.mul_div_le]

theorem primeLaw_le_window (top : Tendsto t 𝒰 atTop) : (typical 𝒰 fun n => primeLaw W (t n)) ≤ typical 𝒰 fun n => window W.primes 1 (t n) :=
  Legs.tendsto_typical_of_preimage (e := fun _ => id) (C := 2) (by simp) ((top.eventually (eventually_window W)).mono fun _ h S => (h S).1)

theorem primeLaw_le_around (top : Tendsto t 𝒰 atTop) (b : ∀ᶠ n in 𝒰, |t' n - t n| ≤ B) : (typical 𝒰 fun n => primeLaw W (t' n)) ≤ around W 𝒰 t :=
  (primeLaw_le_window (tendsto_atTop_mono' _ (b.mono fun _ _ => by grind) (tendsto_atTop_add_const_right _ (-B) top))).trans (window_le_around top b 1)

theorem tendsto_of_fine {x : I → PrimePlace L} (fine : Tendsto x 𝒰 (Integers.most W.primes)) {G : PrimePlace L → ℝ} {T}
    (h : ∀ 𝒱 : Ultrafilter ℝ, ↑𝒱 ≤ (atTop : Filter ℝ) → ∃ T, ∀ᶠ ω in around W 𝒱 id, Tendsto (fun n => G (ω n)) 𝒱 (𝓝 T))
    (k : ∀ᶠ ω in around W 𝒰 fun n => log (x n).1, Tendsto (fun n => G (ω n)) 𝒰 (𝓝 T)) : Tendsto (fun n => G (x n)) 𝒰 (𝓝 T) := by
  refine Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε e => ?_
  have e : 0 < ε / 5 := by positivity
  let P t a := (primeLaw W t).real {x | ε / 5 < dist (G x) a} ≤ 1 / 3
  have near {I : Type} {𝒰 : Ultrafilter I} {t : I → ℝ} {T} (h : ∀ᶠ ω in typical 𝒰 fun n => primeLaw W (t n), Tendsto (fun n => G (ω n)) 𝒰 (𝓝 T)) :
      ∀ᶠ n in 𝒰, dist (Classical.epsilon (P (t n))) T ≤ ε / 5 + ε / 5 := by
    filter_upwards [(typical_eventually_iff (p := fun _ x => dist (G x) T ≤ ε / 5)).1 (h.mono fun _ h => h (Metric.closedBall_mem_nhds T e)) (1 / 3) (by norm_num)] with n a
    replace a : P (t n) T := by simpa [P] using a
    by_contra! far
    have := (measureReal_union_le _ _).trans (add_le_add (Classical.epsilon_spec ⟨T, a⟩ : P _ _) a)
    rw [Set.eq_univ_of_forall (s := {x | _ < dist (G x) _} ∪ {x | _ < dist (G x) _}) fun x => lt_or_lt_of_add_lt_add (far.trans_le (dist_triangle_left _ _ (G x)))] at this
    norm_num at this
  have most : ∀ᶠ x in Integers.most W.primes, dist (G x) (Classical.epsilon (P (log x.1))) ≤ ε / 5 + (ε / 5 + ε / 5) := by
    refine eventually_iSup.2 fun ℓ => (tendsto_iff_ultrafilter ..).2 fun 𝒱 l => tendsto_of_typical (μ := window _ ℓ) (p := fun _ x => dist (G x) _ ≤ _) ?_
    obtain ⟨T, h⟩ := h 𝒱 l
    filter_upwards [window_le_around (B := 0) (t' := fun n => n) (t := id) l (by simp) ℓ h, typical_mem_window ℓ] with ω t m
    filter_upwards [t (Metric.closedBall_mem_nhds T e), near (primeLaw_le_around (B := ℓ) (t := id) (t' := fun n => log (ω n).1) l
      (m.mono fun _ m => by rw [mem_primesIn] at m; grind) h)] with n a b using (dist_triangle_right ..).trans (add_le_add a b)
  filter_upwards [fine.eventually most, near (eventually_iSup.1 k 0)] with n a b
  rw [add_zero] at b
  exact ((dist_triangle ..).trans (add_le_add a b)).trans_eq (by ring)

theorem integral_le_of_places (top : Tendsto t 𝒰 atTop) (c : Continuous D) (pos : ∀ u, 0 ≤ D u) (bdd : Bdd D) (l : 0 < ℓ) {M} {f : I → PrimePlace L → ℝ}
    {U : Set (PrimePlace L)} (n : ∀ n x, 0 ≤ f n x) (i : ∀ n p, Integrable (fun v => f n (p, v)) (places W p))
    (half : ∀ᶠ p in cofinite, (places W p).real {v | (p, v) ∉ U} ≤ 1 / 2)
    (h : ∀ᶠ ω in around W 𝒰 t, (∀ᶠ n in 𝒰, ω n ∈ U) → ∀ u : MainLog, u.1 ∈ Set.Icc 0 ℓ → Tendsto (fun n => (ω n).1.leg.log - (t n, 0)) 𝒰 (𝓝 (LogLeg.ofMain u)) → ∀ d < D u, ∀ᶠ n in 𝒰, d ≤ f n (ω n))
    (sum : ∀ᶠ n in 𝒰, ∑ p ∈ primesIn ℓ (t n), log p / p * ∫ v, f n (p, v) ∂places W p ≤ M) : ∫ u in Set.Icc 0 ℓ ×ˢ Metric.closedBall 0 2⁻¹, D u ≤ 2 * M * rayNum := by
  rw [← div_le_iff₀ (one_pos.trans_le one_le_rayNum)]
  obtain ⟨C, o, b⟩ := bdd.exists_pos
  refine le_of_forall_pos_le_add fun η e => ?_
  obtain ⟨ε, e, small⟩ := exists_pos_mul_lt e (4 * ℓ + 5 + 2 * C)
  let P n (x : PrimePlace L) := x ∈ U → atPrincipal D (t n) x.1 ≤ f n x + 2 * ε
  have rare := (tendsto_of_typical (𝒰 := 𝒰) (μ := fun n => window W.primes ℓ (t n)) (p := P) ?_).eventually_le_const (ENNReal.ofReal_pos.2 e)
  swap
  · filter_upwards [window_le_around (B := 0) (t' := t) top (by simp) ℓ h, typical_mem_window ℓ] with ω h m
    obtain ⟨u, ⟨m, -⟩, k⟩ := ((isCompact_Icc (a := 0) (b := ℓ)).prod (isCompact_closedBall 0 2⁻¹)).ultrafilter_le_nhds' (𝒰.map fun n => LogLeg.main (ω n).1.leg.log - (t n, 0))
      (m.mono fun n m => by rw [mem_primesIn] at m; exact ⟨by simp; grind, by simpa using (ω n).1.norm_turn_fst_le⟩)
    refine Ultrafilter.eventually_imp.2 fun a => ?_
    replace k : Tendsto (fun n => LogLeg.main (ω n).1.leg.log - (t n, 0)) 𝒰 (𝓝 u) := k
    obtain z | z := 𝒰.em fun n => (ω n).1.cls = 0
    swap; · exact z.mono fun i z => (ite_eq_right z).trans_le (add_nonneg (n ..) (by positivity))
    filter_upwards [h a u m (((LogLeg.continuous_ofMain.tendsto u).comp k).congr' (z.mono fun _ z => by ext : 2 <;> simp [← z])) _ (sub_lt_self _ e),
      ((c.tendsto u).comp k).eventually_le_const (lt_add_of_pos_right _ e), z] with n x y z
    exact (ite_eq_left z).trans_le (y.trans (by linarith))
  obtain ⟨t₀, large⟩ := ((eventually_cofinite.1 half).image fun p : RayPrime => log p).bddAbove
  obtain ⟨k, ⟨rare, sum⟩, late, int, mass⟩ := ((rare.and sum).and (top.eventually ((eventually_gt_atTop t₀).and ((eventually_integral_le c pos ℓ e).and
    ((Motives.PrimeWeights.tendsto_sum l.le).eventually_le_const (lt_add_one _)))))).exists
  have one p (m : p ∈ primesIn ℓ (t k)) : atPrincipal D (t k) p / 2 ≤ ∫ v, f k (p, v) ∂places W p + 2 * ε + C * (places W p).real {v | ¬P k (p, v)} := by
    have a : (places W p).real {v | (p, v) ∉ U} ≤ 1 / 2 := by_contra fun n => late.not_ge ((mem_primesIn.1 m).1.trans (large ⟨p, n, rfl⟩))
    have x := mul_meas_ge_le_integral_of_nonneg (f := fun v => f k (p, v) + 2 * ε) (.of_forall fun v => add_nonneg (n ..) (by positivity))
      ((i k p).add (integrable_const _)) (atPrincipal D (t k) p)
    have y := (measureReal_union_le (μ := places W p) _ {v | atPrincipal D (t k) p ≤ f k (p, v) + 2 * ε}).trans
      (add_le_add (measureReal_union_le {v | (p, v) ∉ U} {v | ¬P k (p, v)}) le_rfl)
    rw [Set.eq_univ_of_forall (s := _ ∪ _) fun v => by simp only [P, Set.mem_union, Set.mem_ofPred_eq]; tauto, probReal_univ] at y
    rw [integral_add (i k p) (integrable_const _), integral_const, probReal_univ, one_smul] at x
    have ⟨_, _⟩ : atPrincipal D (t k) p ∈ Set.Icc 0 C := by rw [atPrincipal]; split_ifs; exacts [⟨pos _, le_of_abs_le (b _)⟩, ⟨le_rfl, o.le⟩]
    nlinarith [measureReal_nonneg (μ := places W p) (s := {v | ¬P k (p, v)})]
  have all := Finset.sum_le_sum fun p m => mul_le_mul_of_nonneg_left (one p m) (weight_nonneg p)
  replace rare : ∑ p ∈ primesIn ℓ (t k), log p / p * (places W p).real {v | ¬P k (p, v)} ≤ ε := by
    replace rare := ENNReal.toReal_le_of_le_ofReal e.le rare
    rw [window_apply, ENNReal.toReal_sum (by finiteness)] at rare
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (weight_nonneg _)] using! rare
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, mul_left_comm _ C, ← Finset.mul_sum, ← mul_div_assoc, ← Finset.sum_div] at all
  nlinarith

end RankTwoForms.Heights

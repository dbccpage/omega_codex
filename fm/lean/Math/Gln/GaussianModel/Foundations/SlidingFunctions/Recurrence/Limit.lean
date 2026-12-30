import Gln.GaussianModel.Foundations.SlidingFunctions.Recurrence.ReturnsAndTraces
import Gln.GaussianModel.Foundations.SlidingFunctions.Recurrence.RecurrentFamily
import Gln.GaussianModel.Foundations.Motives.Limits.Main

noncomputable section
namespace GaussianFoundations.SlidingFunctions.RecurrentFamily
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Real Polynomial Set
open GaussianFoundations.Integers (PrimePlace placesOver log_prime_pos primesIn mem_primesIn window_apply)
open Arms (HasPositiveWindowDensity lowOrder Line)
variable {L : Lin} [World L] {ℓ r j : ℕ} [hℓ : Fact ℓ.Prime] {R : Digits L ℓ} [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow}
  {T : Tower D Z} {c : Lead R} {M : Coefs ℓ} {β ε : ℝ} {Q : ℕ → ℤ[X]}

theorem heavy_of_placesOver_le_half (S : M.RecurrenceHypothesis r β Q) (T : Frobenius D Z) (j) (e : 0 < ε) {P : PrimePlace L → Prop} (k : ∀ p : Nat.Primes, M.Good p →
    (∀ᵐ v ∂placesOver D p, T.galois (T.θ (p, v)) ∈ M.level j) → (∀ z ∈ (Q p).aroots ℂ, dist (z / ((p : ℝ) ^ β : ℝ)) 1 < ε) →
      placesOver D p {v | ¬P (p, v)} ≤ 2⁻¹) : HasPositiveWindowDensity D P := fun ι i => by
  obtain ⟨_, -, tame⟩ := M.tame_level
  obtain ⟨E, _, -, fix, -⟩ := tame (j + 1) j.succ_pos _ le_rfl
  obtain ⟨c, q, h⟩ := S.near E inferInstance ε e ι i
  refine ⟨.ofReal c * 2⁻¹, by simpa, h.mono fun ξ l => ?_⟩
  classical
  let val : Nat.Primes ↪ ℕ := ⟨_, Nat.Primes.coe_nat_injective⟩
  rw [finsum_mem_def, finsum_eq_sum_of_support_subset (s := (primesIn ι ξ).map val) _ (support_indicator_subset.trans
    fun p m => Finset.mem_map.2 ⟨⟨p, m.1.prime⟩, mem_primesIn.2 (Ioo_subset_Ico_self m.2.1), rfl⟩), Finset.sum_map] at l
  grw [l, Finset.le_sum_of_subadditive ENNReal.ofReal (by simp) (fun _ _ => ENNReal.ofReal_add_le), Finset.sum_mul, window_apply]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [indicator_apply]; split_ifs with m
  swap; · simp
  refine mul_le_mul_right (ENNReal.le_of_add_le_add_right (a := 2⁻¹) (by simp) ?_) _
  rw [ENNReal.inv_two_add_inv_two, ← measure_univ (μ := placesOver D p)]
  exact (measure_univ_le_add_compl _).trans (add_le_add le_rfl (k p m.1 ((T.isFrobenius p).mono fun v ⟨σ, f, i⟩ => mul_inv_cancel_left σ (T.galois _) ▸
    mul_mem (M.antitone_level j.le_succ (fix.le (m.2.2.1 σ f))) (m.1.inertia_le_level j i)) m.2.2.2))

namespace Family
variable (F : Family T c M) (Λ : SubspaceLimitRule (hyperfilter ℕ) L L)

def limit (β : ℝ) (j : ℕ) (ξ : ℝ) : L.SubspaceFlag := Λ.flag fun t => F.A β j t (Z.real (t + ξ))

structure AveragesConverge (β : ℝ) : Prop where
  tends {j : ℕ} : F.N + M.slack ≤ j → ∀ ξ, Λ.Tends (fun t => F.A β j t (Z.real (t + ξ))) (F.limit Λ β j ξ)
  low (j : ℕ) : Λ.Tends (fun _ => R.low M.s j (2 * j)) (R.low M.s j (2 * j))
  prime (p) : Λ.Over (D.div p) (D.div p) (placesOver D p) (placesOver D p)

theorem _root_.GaussianFoundations.SlidingFunctions.RecurrentFamily.tendsto_add_hyperfilter_atTop (ξ : ℝ) : Tendsto (fun t : ℕ => t + ξ) (hyperfilter ℕ) atTop :=
  (tendsto_atTop_add_const_right _ ξ tendsto_natCast_atTop_atTop).mono_left Nat.hyperfilter_le_atTop

variable [Averaging L]

theorem height_le (l : F.N + M.slack ≤ j) (t ξ) : (F.A β j t (Z.real (t + ξ))).height ≤ .ofReal (16 * F.B.top ^ 2 * exp ξ) :=
  (T.height_box_le c F.B F.pos l (F.real ..) ..).trans_eq (by congr 1; simp; ring)

variable (S : M.RecurrenceHypothesis r β Q)
include S

theorem exists_settles [HasCopies L] (Fr : Frobenii D) : ∃ Λ, F.AveragesConverge Λ β := by
  have tame {j} (l : F.N + M.slack ≤ j) (ξ : ℝ) : SubspaceLimitRule.IsTameFlag (hyperfilter ℕ) fun t => F.A β j t (Z.real (t + ξ)) := by
    refine .of_height_le (.of_fourth (C := (8 * F.B.top) ^ 4 * gauss4) (.of_forall fun t => ?_)) (.of_forall fun t => F.height_le l t ξ)
    have m : (F.A β j t (Z.real (t + ξ))).MomentLE _ := T.momentLE_box c F.B F.pos l (F.real ..) ..
    have p : 0 ≤ᵐ[(F.A β j t (Z.real (t + ξ))).law] (· ^ 4) := .of_forall fun x => by simp only [Pi.zero_apply]; positivity
    exact ⟨⟨by fun_prop, (hasFiniteIntegral_iff_ofReal p).2 (m.trans_lt (by simp))⟩, (integral_eq_lintegral_of_nonneg_ae p (by fun_prop)).trans_le
      (ENNReal.toReal_le_of_le_ofReal (mul_nonneg (by positivity) gauss4_nonneg) m)⟩
  obtain ⟨Λ, ⟨k, low⟩, h⟩ := (((SubspaceLimitRule.eventually_keeps _ Fr).and (eventually_countable_forall.2 fun j =>
    SubspaceLimitRule.eventually_tends_const _ (R.low M.s j (2 * j)))).and (eventually_countable_forall.2 fun j : {j // F.N + M.slack ≤ j} =>
    SubspaceLimitRule.eventually_forall_tends (tame j.2) fun ξ ε e => by
      obtain ⟨δ, d, ξ₀, h⟩ := F.continuous_A S e
      filter_upwards [Metric.ball_mem_nhds ξ d] with ξ' m
      filter_upwards [(tendsto_add_hyperfilter_atTop ξ').eventually_ge_atTop ξ₀, (tendsto_add_hyperfilter_atTop ξ).eventually_ge_atTop ξ₀] with t a b
      exact (SubspaceLimitRule.dist_le_d2 _ _).trans (h j j.2 t _ a _ b (by simpa using m)))).exists
  exact ⟨Λ, fun l => h ⟨_, l⟩, low, k.prime⟩

variable {F Λ} (s : F.AveragesConverge Λ β)
include s

theorem AveragesConverge.tends_of_tendsto (l : F.N + M.slack ≤ j) {z : ℕ → ℝ} {ξ} (h : Tendsto (fun t => z t - t) (hyperfilter ℕ) (𝓝 ξ)) :
    Λ.Tends (fun t => F.A β j t (Z.real (z t))) (F.limit Λ β j ξ) := by
  refine (s.tends l ξ).congr_d2 (Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε e => ?_)
  obtain ⟨δ, d, ξ₀, k⟩ := F.continuous_A S e
  filter_upwards [(tendsto_add_hyperfilter_atTop ξ).eventually_ge_atTop ξ₀, (h.add_atTop (tendsto_add_hyperfilter_atTop 0)).eventually_ge_atTop ξ₀, h (Metric.ball_mem_nhds ξ d)] with t a b m
  simpa [abs_of_nonneg (d2_nonneg ..)] using k j l t _ a (z t) (by simpa using b) (by simpa [dist_comm, add_comm] using m)

variable [Ladder T c M]

theorem AveragesConverge.congruent (e : 0 < ε) {a : ℝ} (q : 0 < a) : ∃ h > 0, ∃ δ > 0, ∀ᶠ j in atTop, ∀ p : Nat.Primes, M.Good p →
    (∀ᵐ v ∂placesOver D p, T.galois (T.θ (p, v)) ∈ M.level j) → (∀ z ∈ (Q p).aroots ℂ, dist (z / ((p : ℝ) ^ β : ℝ)) 1 < δ) →
      ∀ ξ, placesOver D p {v | ε < rampDist v (D.thick h ξ (p, v)) (F.limit Λ β j ξ) (F.limit Λ β j (ξ + log p))} ≤ .ofReal a := by
  obtain ⟨h, h₀, δ, d, ret⟩ := F.exists_near_recurrence S (mul_pos e q)
  refine ⟨h, h₀, δ, d, ?_⟩
  filter_upwards [ret, eventually_ge_atTop (F.N + M.slack), eventually_ge_atTop F.B.a] with j ret l l' p g split near ξ
  have := log_prime_pos p
  refine (ofReal_measureReal (by finiteness)).ge.trans (ENNReal.ofReal_le_ofReal (not_lt.1 fun lt => ?_))
  obtain ⟨t, lt, w⟩ := ((((s.prime p).law_rampDist (Δ := h * log p * exp ξ) (s.tends l ξ) (s.tends l (ξ + log p)) (by positivity)).eventually_lt
    (isOpen_Ioi (a := ε)) lt).and ((tendsto_add_hyperfilter_atTop ξ).eventually (ret p g near))).exists
  refine lt.not_ge (ENNReal.toReal_le_of_le_ofReal q.le ?_)
  simp only [mem_Ioi, ← not_le]
  refine (w t _ (Z.pos_real _)).fails e (split.mono fun v m η k => ?_)
  rw [F.A_mul l' m, T.pos_θ, add_sub_cancel_left, add_assoc] at k
  exact ⟨(rampDist_nonneg ..).trans k, fun h => k.trans h.le⟩

theorem AveragesConverge.limit_rampDist_shift_le (Ξ : Finset ℝ) (e : 0 < ε) : ∀ᶠ j in atTop, ∃ h > 0,
    HasPositiveWindowDensity D fun ω => ∀ ξ ∈ Ξ, rampDist ω.2 (lowOrder D h ω) (F.limit Λ β j ξ) (F.limit Λ β j (ξ - log ω.1)) ≤ ε := by
  obtain ⟨C, le⟩ := Ξ.bddBelow
  obtain ⟨a, q, small⟩ := exists_pos_mul_lt (a := (2⁻¹ : ℝ)) (by simp) Ξ.card
  obtain ⟨h, h₀, δ, d, ret⟩ := s.congruent S e q
  refine ret.mono fun j ret => ⟨h * exp C, by positivity, heavy_of_placesOver_le_half S T.toFrobenius j d fun p g split near => ?_⟩
  refine (measure_mono_ae ?_).trans ((measure_biUnion_finset_le Ξ _).trans ((Finset.sum_le_sum fun ξ m => ret p g split near (ξ - log p)).trans ?_))
  · filter_upwards [ae_ord_pos D p] with v o (n : ¬_)
    obtain ⟨ξ, k, n⟩ := not_forall₂.1 n
    have := log_prime_pos p; have pp := GaussianFoundations.Integers.prime_pos p
    refine mem_iUnion₂.2 ⟨ξ, k, (not_le.1 n).trans_le ?_⟩
    rw [sub_add_cancel, rampDist_comm]
    refine rampDist_mono _ _ _ (by positivity) ?_
    grw [lowOrder, PrimeDivisors.thick, exp_sub, exp_log pp, le k]; apply le_of_eq; ring
  · simpa [ENNReal.ofReal_inv_of_pos] using ENNReal.ofReal_le_ofReal small.le

variable [HasCopies L]

omit S in
theorem AveragesConverge.graded : ∃ ε, Tiny ε ∧ ∀ᶠ j in atTop, ∃ G, IsGrading G ∧ ∀ ξ, d2 (G (F.limit Λ β (2 * j) ξ)) (F.limit Λ β j ξ) ≤ ε j := by
  obtain ⟨κ, -, ε, tiny, h⟩ := Ladder.lower (T := T) (c := c) (M := M) F.B.top
  obtain ⟨η, tiny', k⟩ := exists_tiny (P := fun _ _ => True) (by simp)
  refine ⟨_, tiny.add tiny', ?_⟩
  filter_upwards [h, k, eventually_ge_atTop (F.N + M.slack), eventually_gt_atTop (10 * F.N)] with j h k l l'
  obtain ⟨G, g, near⟩ := exists_grading (R := κ • R.low M.s j (2 * j)) (S := R.site '' (block 0 M.s 0 j ∪ .inr '' univ)) ((to_countable _).image _)
    ((R.neutral_q _).smul (isLat_class _) κ) (.smul (fun t => On.compl (R.on_q _ t) ((disjoint_image_iff R.site.injective).2 (by
      refine Disjoint.mono_right (Finset.coe_subset.2 (Finsupp.support_indicator_subset (block 0 M.s j (2 * j)) _)) (disjoint_left.2 ?_)
      rintro (⟨_, _, _⟩ | _) <;> simp; omega))) (isLat_class _) κ) k.1
  refine ⟨G, g, fun ξ => (near _ _ ((s.tends l ξ).on (.of_forall fun t => F.on_box l (F.real ..) _ _ fun _ => dependsOn_univ _))).trans (add_le_add_left ?_ _)⟩
  refine le_of_tendsto (((s.tends (by omega) ξ).add ((s.low j).smul κ)).d2 ((s.tends l ξ).add ((s.low j).smul κ))) ?_
  filter_upwards [(tendsto_add_hyperfilter_atTop ξ).eventually_ge_atTop ((2 * j : ℕ) ^ (1 / 4 : ℝ))] with t high
  simpa only [Tower.narrow, T.marks_shifted] using h F.N F.pos l'.le (2 * j) ⟨by omega, le_rfl⟩ _
    (F.B.fits_shifted T.galois (F.real (exp (β * Z.pos (Z.real (t + ξ)))) (Z.real (t + ξ))) (by omega)) t (Z.real (t + ξ)) (by rwa [Z.pos_real])

theorem AveragesConverge.levels (p : 0 < ε) : ∀ᶠ j in atTop, ∃ e, Levels D (fun a => F.limit Λ β (2 ^ a * j)) e ∧ e 0 ≤ ε := by
  obtain ⟨η, tiny, h⟩ := s.graded
  obtain ⟨e, tiny, k⟩ := tiny.exists_tail
  filter_upwards [eventually_forall_ge_atTop.2 (h.and k), tiny.eventually_le p, eventually_ge_atTop (F.N + M.slack), eventually_gt_atTop 0] with j h small l pos
  have le a : j ≤ 2 ^ a * j := Nat.le_mul_of_pos_left _ (by simp)
  have top : Tendsto (2 ^ · * j) atTop atTop := tendsto_atTop_mono (fun a : ℕ => a.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ pos)) tendsto_id
  refine ⟨fun a => e (2 ^ a * j), ⟨⟨_, by positivity, fun a ξ => (s.tends (l.trans (le a)) ξ).height_le (.of_forall fun t => F.height_le (l.trans (le a)) t ξ)⟩,
    fun a => Metric.uniformity_basis_dist.uniformContinuous_iff Metric.uniformity_basis_dist_le |>.2 fun ε p => ?_, tiny.tendsto.comp top,
    fun a => (h _ (le a)).1.imp fun G g => ⟨g.1, fun ξ => ?_⟩, fun Ξ ε p => top.eventually (s.limit_rampDist_shift_le S Ξ p)⟩, by simpa⟩
  · obtain ⟨δ, d, ξ₀, k⟩ := F.continuous_A S p
    refine ⟨δ, d, fun ξ ξ' m => le_of_tendsto ((s.tends (l.trans (le a)) ξ).d2 (s.tends (l.trans (le a)) ξ')) ?_⟩
    filter_upwards [(tendsto_add_hyperfilter_atTop ξ).eventually_ge_atTop ξ₀, (tendsto_add_hyperfilter_atTop ξ').eventually_ge_atTop ξ₀] with t x y using k _ (l.trans (le a)) t _ x _ y (by simpa using m)
  · grw [pow_succ', mul_assoc, g.2, ← (h _ (le a)).2.2, ← le_abs_self]

omit [HasCopies L] in
theorem AveragesConverge.visible (e : 0 < ε) (sees : F.Sees (exp β * ε) (exp β * (r + r))) : ∀ᶠ j in atTop, ∀ᶠ p : Nat.Primes in cofinite,
    (∀ᵐ v ∂placesOver D p, T.galois (T.θ (p, v)) ∈ M.level j) →
      (∀ ξ, 2⁻¹ < (placesOver D p).real {v | rampDist v (exp ξ * D.ord p v) (F.limit Λ β j ξ) (F.limit Λ β j (ξ + log p)) < 1 / 8}) →
        r - 3 * ε ≤ angleSum β Q p 1 := by
  filter_upwards [F.visible S sees, eventually_ge_atTop (F.N + M.slack)] with j h l
  filter_upwards [h, eventually_good M] with p h g split close
  have P := log_prime_pos p
  obtain ⟨G, dense⟩ := exists_dense S g e
  choose k m near using fun t : ℕ => dense ⌈t / log p⌉₊
  obtain ⟨ξ, -, lim⟩ := (isCompact_Icc (a := -1) (b := (G + 1) * log p)).ultrafilter_le_nhds' ((hyperfilter ℕ).map fun t => k t * log p - 1 - t) (by
    refine Eventually.of_forall (f := (hyperfilter ℕ : Filter ℕ)) fun t => ⟨?_, ?_⟩
    · linarith [(div_le_iff₀ P).1 (Nat.ceil_le.1 (m t).1)]
    · dsimp only; grw [(m t).2, Nat.cast_add, Nat.ceil_lt_add_one (by positivity)]; field_simp; linarith)
  replace lim : Tendsto (fun t : ℕ => k t * log p - 1 - t) (hyperfilter ℕ) (𝓝 ξ) := lim
  have top : Tendsto k (hyperfilter ℕ) atTop := tendsto_atTop_mono (m · |>.1) (tendsto_nat_ceil_atTop.comp (by simpa using (tendsto_add_hyperfilter_atTop 0).atTop_div_const P))
  obtain ⟨t, often, h, deep⟩ := ((((s.prime p).law_rampDist (s.tends_of_tendsto S l lim) (s.tends_of_tendsto S l (z := fun t => k t * log p - 1 + log p)
    ((lim.add_const (log p)).congr fun t => by ring)) (exp_pos ξ)).eventually_lt (isOpen_Iio (a := 1 / 8)) (close ξ)).and ((top.eventually (h split)).and
      ((lim.rexp.mul_const 2⁻¹).eventually_le_const (u := exp ξ) (by linarith [exp_pos ξ])))).exists
  have a := abs_le.1 (near t 0)
  rw [add_zero, angleSum_zero S g] at a
  linarith [abs_lt.1 (h t _ deep often), abs_le.1 (near t 1)]

theorem AveragesConverge.exists_recurrent (e : 0 < ε) (sees : F.Sees (exp β * ε) (exp β * (r + r))) : ∃ (C : ℝ → L.SubspaceFlag) (X : ℝ → L.Sub Unit) (j : ℕ), Recurrent D X ∧
    (∀ {Z : Flow} {N : Galois.SubField L} {ρ : GaussianFoundations.Integers.Acts Z N}, LiesAlong ρ X → ∃ l : Line Z, l.Holds ρ C) ∧
    ∀ᶠ p : Nat.Primes in cofinite, (∀ᵐ v ∂placesOver D p, T.galois (T.θ (p, v)) ∈ M.level j) →
      (∀ ξ, placesOver D p {v | ¬rampDist v (exp ξ * D.ord p v) (C ξ) (C (ξ + log p)) ≤ 1 / 32} ≤ .ofReal 4⁻¹) → r - 3 * ε ≤ angleSum β Q p 1 := by
  obtain ⟨j, ⟨η, f, small⟩, h⟩ := ((s.levels S (ε := 1 / 32) (by simp)).and (s.visible S e sees)).exists
  obtain ⟨C, X, near, recur, holds⟩ := f.exists_recurrent
  simp only [pow_zero, one_mul] at near
  refine ⟨C, X, j, recur, holds, h.mono fun p h split close => h split fun ξ => ?_⟩
  have := (measureReal_mono (μ := placesOver D p) (s₁ := univ) fun v _ => ?_).trans ((measureReal_union_le
    {v | rampDist v (exp ξ * D.ord p v) (F.limit Λ β j ξ) (F.limit Λ β j (ξ + log p)) < 1 / 8} _).trans
      (add_le_add_right (ENNReal.toReal_le_of_le_ofReal (by simp) (close ξ)) _))
  · rw [probReal_univ] at this; linarith
  have := abs_le.1 ((Arms.abs_rampDist_sub_le v (exp ξ * D.ord p v) ..).trans (add_le_add (near ξ) (near (ξ + log p))))
  simp only [mem_union, mem_ofPred_eq]; by_contra! k; linarith

end GaussianFoundations.SlidingFunctions.RecurrentFamily.Family

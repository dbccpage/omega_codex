import Gln.GaussianModel.Foundations.SlidingFunctions.MaximumPrinciple.Principle
import Gln.GaussianModel.Foundations.SlidingFunctions.MaximumPrinciple.LocalEstimate
import Gln.GaussianModel.Foundations.SlidingFunctions.FunctionSpace.Defs

namespace GaussianFoundations.SlidingFunctions.Max
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real
open Integers (PrimePlace placesOver window)
open Motives.Marks (MeanLE)
variable {L : Lin} [World L] {ℓ r : ℕ} [Fact ℓ.Prime] {R : Digits L ℓ} [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow}
  {T : Tower D Z} {c : Lead R} {M : Coefs ℓ} (B : Frame M) {Φ f : Z → ℝ} {β : ℝ} {x : Fin M.s → ℤ_[ℓ]} {Q : ℕ → Polynomial ℤ} {p : Nat.Primes}

theorem invariant_of_mem {H : Subgroup Z} (n : H.Normal) (h : ∀ u ∈ H, ∀ ζ, Φ (ζ * u) = Φ ζ) (m : f ∈ translates Φ) {u} (k : u ∈ H) (ζ) : f (ζ * u) = f ζ := by
  induction m using Submodule.span_induction with
  | mem f m => obtain ⟨z, rfl⟩ := m; simpa [mul_assoc] using h _ (n.conj_mem' u k z) (ζ * z)
  | _ => simp [*]

variable [Space T c M] (con : Continuous Φ) (sl : T.Slide c M fun _ => Φ)
include con sl

theorem slide_of_mem (m : f ∈ translates Φ) : Continuous f ∧ T.Slide c M fun _ => f := by
  induction m using Submodule.span_induction with
  | mem f m => obtain ⟨z, rfl⟩ := m; exact ⟨con.comp (continuous_mul_const z), Space.translate z sl⟩
  | zero => exact ⟨continuous_zero, Space.zero⟩
  | add f g _ _ a b => exact ⟨a.1.add b.1, Space.add a.2 b.2⟩
  | smul t f _ a => exact ⟨a.1.const_smul t, Space.smul t a.2⟩

theorem finiteDimensional_translates : FiniteDimensional ℝ (translates Φ) := by
  obtain ⟨S, _, -, h⟩ := Space.finrank_le (T := T) (c := c) (M := M)
  exact Submodule.finiteDimensional_of_le (S₂ := S.map (ContinuousMap.coeFnLinearMap ℝ ∘ₗ LinearMap.proj 0)) fun f m =>
    have k := slide_of_mem con sl m
    ⟨fun _ => ⟨f, k.1⟩, (h _).2 k.2, rfl⟩

theorem isShift {E : Chart Φ} {K m N} (C : Cube ℓ E β K m N) : T.IsShift c M C.shift :=
  ⟨⟨_, C.dependsOn_shift⟩, fun u => (slide_of_mem con sl (C.shift_mem u)).1, fun u => (slide_of_mem con sl (C.shift_mem u)).2⟩

variable [Averaging L] [Box T c B] [Thick T] (pure : M.Pure r β Q) (ag : Agrees Φ β T x)
include pure ag

theorem step_two (E : Chart Φ) {h δ K₀ P : ℝ} (h0 : 0 < h) (δ0 : 0 < δ) (K0 : 0 ≤ K₀) (P0 : 0 < P) : ∀ᶠ N in atTop, ∃ K ≥ K₀, ∃ (m : ℕ) (C : Cube ℓ E β K m N),
    ∀ᶠ k : ℕ in atTop, ∀ g, Z.pos g = k * P → volume {z ∈ unitBand Z (-2) | ¬∀ a, C.reg.Off a → (∀ u, |a u| * exp (β * Z.pos (z * g)) ≤ K₀) →
      window D 1 k {ω | δ < moved ω.2 (D.thick h (Z.pos (z * g)) ω) (R.gate (C.γ T x (k ^ 2) a (z * g))) (T.box c B N (k ^ 2) C.shift 0 (z * g * T.θ ω))} ≤ 2⁻¹} ≤
        .ofReal (1 / 2) := by
  obtain ⟨m, K, K1, rel⟩ := E.exists_relation ag.grows r
  obtain ⟨j, tj, index⟩ := exists_index M
  obtain ⟨ε, ε0, ε1⟩ := exists_pos_mul_lt (a := δ / 16) (by positivity) (2 * ∑ i ∈ .range m, (i + 1 : ℝ) ^ 2)
  obtain ⟨δ', δ'0, thin⟩ := Thick.thin (T := T) (B.top ^ 4 * gauss4) ε ε0
  filter_upwards [Box.defect (T := T) (c := c) (B := B) h h0 (δ / 64) (by positivity), err_small c ((8 * m + 40) * B.top) (half_pos δ0), eventually_gt_atTop M.slack]
    with N defect small slack
  have N0 : 0 < N := by omega
  obtain ⟨C⟩ := nonempty_cube (ℓ := ℓ) E ag.grows (K * K₀) m N0
  have sh := isShift con sl C
  obtain ⟨η, η0, ξ, still⟩ := ag.still c C B N0 (by positivity) sh.real
  obtain ⟨U, hU, steady⟩ := T.exists_steady_main c B N0 sh δ'0
  refine ⟨_, le_mul_of_one_le_left K0 K1, m, C, ?_⟩
  filter_upwards [(tendsto_pow_atTop two_ne_zero).eventually (index.and <| steady.and <| (tj.eventually (thin U hU)).and <| (eventually_ge_atTop (10 * N)).and <|
      eventually_of_high ((eventually_ge_atTop ξ).and (eventually_ge_atTop 0))), eventually_high P0 2, eventually_high one_pos 0, eventually_high one_pos (log h),
    tendsto_natCast_atTop_atTop.eventually ((eventually_good M).and (eventually_ge_atTop 1)), rounding_small ℓ (2 * K + |β| * (P + 2 * m)) (ε := η / 2 / K) (by positivity)]
    with k ⟨⟨tame, far⟩, steady, thin, l, beyond⟩ high high₁ high₂ ⟨good, k1⟩ round g pg
  rw [mul_one, sub_zero] at high₁
  have l' : N + M.slack ≤ k ^ 2 := by omega
  have mY := T.marked_main c B N0 l' sh.real
  have mX := T.marked_main c B N0 l' .zero
  have dY := meanLE_chain T (ξ := -2) (g := g) (Y := T.box c B N (k ^ 2) C.shift 0) (h₀ := exp (-log (j (k ^ 2)) ^ 2)) (by fun_prop) k.cast_nonneg ε0.le h0
    (by rw [← exp_add, ← log_le_iff_le_exp h0]; linarith [far high₂]) fun ξ' le => by
      simpa only [sub_zero] using thin _ _ tame (T.isMarking_main c B N0 l' sh.real) steady 0 ξ' (by linarith [far high]) k (far high₁)
  have dX := meanLE_translate T (ξ := -2) (g := g) (ε := δ / 64) (f := fun y => rampDist y.2.2 (D.thick h (Z.pos y.1) y.2) (T.box c B N (k ^ 2) 0 0 y.1)
    (T.box c B N (k ^ 2) 0 0 (y.1 * T.θ y.2))) (by fun_prop) (by simp) k.cast_nonneg (fun ξ' le =>
      (setIntegral_mono_on (BddReal.integrable (by fun_prop)) (integrable_const (δ / 64)) (band_measurableSet _ _) fun z m => by
        simpa only [sub_zero] using defect _ l 0 z k (le_trans high (by linarith [m.1])) high₁).trans (by rw [integral_const, probReal_univ, one_smul])) 0
  have few := markov (a := δ / 2) (ε := 1 / 2) ((((MeanLE.sum (.range m) dY).mul zero_le_two).add (dX.mul zero_le_four)).le
    (by rw [← Finset.sum_mul]; push_cast; linarith)) (fun _ => add_nonneg (by simp [Finset.sum_nonneg]) (by simp)) (half_pos δ0)
  refine le_trans (measure_mono ?_) few
  refine fun z ⟨mz, bad⟩ => ⟨mz, fun few => bad fun a off le => le_trans (measure_mono_ae ?_) few⟩
  refine Marks.ae_window fun q ⟨q1, q2⟩ => (ae_frobenius T (good q q1)).mono fun v ⟨σ, fr, e⟩ (lt : δ < _) => ?_
  have pθ : Z.pos (T.θ (q, v)) = log q := T.pos_θ _
  obtain ⟨U, rel⟩ := rel (T.θ (q, v)) _ (pure.monic (good q q1)) (pure.natDegree (good q q1)) fun z m => by
    rw [pure.norm_root (good q q1) z m, rpow_def_of_pos (Integers.prime_pos _), pθ, mul_comm]
  have pz := Z.pos_mul z g
  obtain ⟨z1, z2⟩ := beyond (Z.pos (z * g)) (le_trans high (by linarith [mz.1]))
  have := (still _ l').moved_le rel (e ▸ pure.kills (good q q1) fr) sh.real N0 l' z1 (by linarith) K1 off (fun u => by grw [le]) (fun i le => by
    have q0 := Integers.log_prime_pos q
    have : K * log q + β * (Z.pos (z * g) + i * log q) ≤ (2 * K + |β| * (P + 2 * m)) * k := by
      refine le_trans (b := K * (2 * k) + |β| * (k * P + m * (2 * k))) ?_ (by linarith)
      gcongr <;> linarith [le_abs_self β, mz.2]
    grw [Z.pos_mul (z * g), Z.pos_pow, pθ, abs_of_pos q0, div_mul_eq_mul_div, mul_assoc, ← exp_add, this, mul_div_assoc, round, mul_div_cancel₀ _ (by positivity)])
    v (D.thick h (Z.pos (z * g)) (q, v))
  show δ / 2 < _
  simp only [pow_zero, mul_one] at this ⊢; linarith

variable [Scrambling c]
include B

theorem step_three (good : M.Good p) (inv : ∀ u ∈ T.inertia p, ∀ ζ, Φ (ζ * u) = Φ ζ) {ε : ℝ} (ε0 : 0 < ε) (A : ℝ) : ∀ᶠ k : ℕ in atTop, ∀ᵐ v ∂placesOver D p,
    M.Small x (T.galois (T.θ (p, v) ^ k)) (exp (A * k)) → |M.int x 0 (T.galois (T.θ (p, v) ^ k)) - Φ (T.θ (p, v) ^ k)| < ε * exp (β * (k * log p)) := by
  have := finiteDimensional_translates con sl
  obtain ⟨E⟩ := nonempty_chart (Φ := Φ)
  have P0 := Integers.log_prime_pos p
  obtain ⟨j, tj, index⟩ := exists_index M
  obtain ⟨C₀, thick⟩ := Thick.thick (T := T) (B.top ^ 4 * gauss4)
  obtain ⟨h, h0, δ, δ0, thick⟩ := thick (1 / 8) (by simp)
  obtain ⟨N, ⟨K, K1, m, C, two⟩, held, escape, slack⟩ := ((step_two B con sl pure ag E h0 δ0 (K₀ := exp (|β| * 2) / ε) (by positivity) P0).and <|
    (exists_value_seven_eighths_sub_le_natural T c B h0 (ε := 1 / 8) (by simp)).and <| (exists_escape c C₀).and (eventually_gt_atTop M.slack)).exists
  have N0 : 0 < N := by omega
  have sh := isShift con sl C
  obtain ⟨U, hU, steady⟩ := T.exists_steady_main c B N0 sh δ0
  filter_upwards [two, (tendsto_pow_atTop two_ne_zero).eventually (index.and <| steady.and <| (tj.eventually (thick U hU)).and (eventually_ge_atTop (10 * N))),
    eventually_high P0 0, eventually_high one_pos 0, rounding_small ℓ A (half_pos (inv_pos.2 (pow_pos' ℓ N)))] with k two ⟨⟨tame, far⟩, steady, thick, l⟩ high high₁ round
  simp only [mul_one, sub_zero] at high high₁
  have l' : N + M.slack ≤ k ^ 2 := by omega
  filter_upwards [thick _ _ tame (T.isMarking_main c B N0 l' sh.real) steady _ (countable_range R.site) 0 p (good.inertia_le_level _)
    (main_inertia T c B good fun u m ζ => funext fun y => invariant_of_mem (T.normal p) inv (C.shift_mem y) m ζ)] with v value small
  replace value := (eventually_ge_atTop _).mono fun P₀ m => value k (far high) P₀ m k (far high₁)
  have pg : Z.pos (T.θ (p, v) ^ k) = k * log p := by rw [Z.pos_pow, T.pos_θ]
  obtain ⟨int, le⟩ := small 0
  generalize T.θ (p, v) ^ k = g at int le pg value ⊢
  generalize M.int x 0 (T.galois g) = F at int le ⊢
  by_contra! big
  have pos : 0 < |F - Φ g| := lt_of_lt_of_le (by positivity) big
  obtain ⟨z, ⟨mz, still⟩, Λ, P₀, val, held⟩ := held _ l _ sh value sdiff_subset <| lt_of_lt_of_le
    (by rw [volume_band_eq_one, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by simp), ENNReal.ofReal_lt_ofReal_iff] <;> norm_num)
    ((tsub_le_tsub_left (two g pg) _).trans le_measure_sdiff)
  have near : |Z.pos z| ≤ 2 := by grind [unitBand]
  obtain ⟨u, S, dis, du, u1, out⟩ := escape val.isPairing (M.ample N0 l' 0 (T.galois z⁻¹)) (C.dependsOn_shift z⁻¹)
  let a (y) := u y / (F - Φ g)
  have off : C.reg.Off a := .comp ⟨S, Finset.disjoint_left.1 dis, du⟩ (· / (F - Φ g))
  have la (y) : |a y| * exp (β * Z.pos (z * g)) ≤ exp (|β| * 2) / ε := by
    grw [abs_div, u1, ← big, Z.pos_mul, pg, mul_add, exp_add, le_abs_self (β * Z.pos z), abs_mul, near]; field_simp; rfl
  have fixed := val.fixed (γ := R.gate (C.γ T x (k ^ 2) a (z * g))) (isConstant_natural T c B N (k ^ 2) C.shift z⁻¹)
    (On.mono (R.on_gate (Gate.exists_finset _).choose_spec) (image_subset_range _ _)) (by rw [sub_zero]; exact not_not.1 (not_and.1 still mz) a off la)
  have hidden := out (R.gate (C.γ T x (k ^ 2) a (z * g)) • T.natural c M N (k ^ 2) C.shift 0 z⁻¹) ((in_neutral_aut _).2 (T.neutral_natural c _ _ _ _ _)) <|
    Cube.l2Dist_gate_le c (z := z * g) N0 l' (off.comp fun t => C.step T x (z * g) t ⌊ℓ ^ k ^ 2 * t⌋) ⟨S, du⟩ (by simpa) (by rwa [inv_mul_cancel_left])
      fun y => ⟨_, _, C.rounds_step T x ((la y).trans K1) _, by
        grw [← round, ← le, ← one_div_mul_eq_div _ |(F : ℝ)|, ← abs_floor_div_sub_le (pow_pos' ℓ _) (a y), ← abs_mul, inv_mul_cancel_left,
          show u y = a y * (F - Φ g) from (div_mul_cancel₀ _ (abs_pos.1 pos)).symm]
        exact le_of_eq (congrArg _ (by ring))⟩
  linarith [neg_le_of_abs_le fixed]

omit con sl pure ag in
variable (T c) in
theorem everyPrime : EveryPrime T c M := by
  refine ⟨fun {r β Q x Φ} pure int con sl grows most p good inv => ?_⟩
  choose k₀ h using fun i A : ℕ => eventually_atTop.1 (step_three B con sl pure ⟨int, grows, most⟩ good inv (ε := 1 / (i + 1)) (by positivity) A)
  simp only [← eventually_imp_distrib_left, ← ae_all_iff] at h
  filter_upwards [h] with v h ⟨C, small⟩
  refine NormedAddGroup.tendsto_nhds_zero.2 fun ε e => ?_
  obtain ⟨i, lt⟩ := exists_nat_one_div_lt e
  obtain ⟨A, le⟩ := exists_nat_ge |C|
  filter_upwards [eventually_gt_atTop (k₀ i A)] with k l
  have := h i A k l.le fun t => (small k (by omega) t).imp_right fun m => by
    grw [m, le_abs_self (C ^ k), abs_pow, le, mul_comm, exp_nat_mul, ← add_one_le_exp]; gcongr; simp
  rw [rpow_def_of_pos (Integers.prime_pos p), norm_div, norm_of_nonneg (exp_pos _).le, div_lt_iff₀ (exp_pos _)]
  exact this.trans_le (by grw [lt]; ring_nf; rfl)

end GaussianFoundations.SlidingFunctions.Max

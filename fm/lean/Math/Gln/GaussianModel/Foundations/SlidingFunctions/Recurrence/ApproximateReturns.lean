import Gln.GaussianModel.Foundations.SlidingFunctions.Recurrence.Shifts
import Gln.GaussianModel.Foundations.SlidingFunctions.Recurrence.Polynomials
import Gln.GaussianModel.Foundations.SlidingFunctions.Levels.Defs
import Gln.GaussianModel.Foundations.Motives.Boxes.MeanErrors

noncomputable section
namespace GaussianFoundations.SlidingFunctions.RecurrentFamily.Family
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Real Polynomial Finset
open GaussianFoundations.Integers (PrimePlace placesOver prime_pos)
variable {L : Lin} [World L] {ℓ r : ℕ} [hℓ : Fact ℓ.Prime] {R : Digits L ℓ} [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow}
  {T : Tower D Z} {c : Lead R} {M : Coefs ℓ} {β ε : ℝ} {Q : ℕ → ℤ[X]} (F : Family T c M)

theorem ladder [Ladder T c M] (e : 0 < ε) {h : ℝ} (q : 0 < h) : ∀ᶠ j in atTop, ∀ p : Nat.Primes, M.Good p → ∀ᶠ ξ in atTop, ∀ t,
    WithError D p ε fun v η => 0 ≤ η ∧ ∀ a ≥ exp (ξ - t) * h * D.ord p v, ∀ {δ δ'}, RealShift δ → RealShift δ' → ∀ z z', Z.pos z = ξ →
      Z.pos z' = ξ ∨ Z.pos z' = ξ + log p →
        let d (n) := rampDist v a (T.box c F.B F.N n δ t z) (T.box c F.B F.N n δ' t z')
        d j ≤ d (level ξ) + η ∧ (z = z' → d (level ξ) ≤ d j + η) := by
  obtain ⟨τ, tiny, k⟩ := Ladder.prime (T := T) (c := c) (M := M) F.B.top 1
  filter_upwards [k, tiny.eventually_le e, eventually_ge_atTop (10 * F.N), eventually_gt_atTop 0,
    (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_le_const q] with j k small l pos inv p g
  filter_upwards [tendsto_level.eventually_ge_atTop j, high_level, eventually_ge_atTop (2 * log p)] with ξ le high two t
  refine Boxes.withError_mono (k F.N F.pos l _ le t ξ p g high two) small (.of_forall fun v η k => ⟨?_, fun a deep δ δ' s s' z z' e e' => ?_⟩)
  · simpa using (k _ le_rfl _ _ (F.B.fits_style T.galois pos) (F.B.fits_style T.galois pos) (Z.real ξ) (Z.real ξ) (by simp) (by simp)).1
  have := Places.order_nonneg (D.div p) v
  simpa only [Tower.narrow, T.marks_shifted] using k a (by grw [deep, div_eq_mul_inv, pow_one, inv]) _ _ (F.B.fits_shifted T.galois s pos)
    (F.B.fits_shifted T.galois s' pos) z z' (.inl e) e'

variable [Averaging L] (S : M.RecurrenceHypothesis r β Q)

theorem integrable_dist {n} (l : F.N + M.slack ≤ n) (h ξ t z) (p : Nat.Primes) (k : ℕ) :
    Integrable (fun v => rampDist v (D.thick h ξ (p, v)) (F.X n t z) (F.X n t (z * T.θ (p, v) ^ k))) (placesOver D p) :=
  have := T.marked_main c F.B F.pos l .zero
  BddReal.integrable (by unfold X Tower.box; fun_prop)

include S

theorem rampDist_A_le (P : ℝ) (e : 0 < ε) : ∀ᶠ ξ in atTop, ∀ t z z' v d, Z.pos z' = ξ + P →
    rampDist v d (R.gate (push 0 (level ξ) (F.elt β (level ξ) z')) • F.X (level ξ) t z) (F.A β (level ξ) t z') ≤
      rampDist v d (F.X (level ξ) t z) (F.X (level ξ) t z') + ε :=
  (F.near_A S P e).mono fun _ h t _ z' _ _ p => (rampDist_triangle ..).trans (add_le_add (rampDist_aut ..).le ((rampDist_le_l2Dist ..).trans (h t z' p)))

theorem moved_le : ∃ K ≥ 0, ∀ᶠ ξ in atTop, ∀ n ≥ F.N + M.slack, ∀ t z z' v d, Z.pos z' = ξ → ∀ {w : Controls ℓ → ℤ} {η : ℝ}, Finitary w →
    (∀ x, |(w x : ℝ)| / ℓ ^ n * exp (β * ξ) ≤ η) →
      moved R n v d (F.X n t z) (w · • translate M T.galois z') ≤ 2 * rampDist v d (F.X n t z) (F.X n t z') + K * η ^ (3⁻¹ : ℝ) := by
  refine (F.near_push S).imp fun K h => ⟨h.1, h.2.mono fun ξ h n l t z z' v d p w η f k => ?_⟩
  have := (rampDist_le_l2Dist v d ..).trans (h n l t z' p (a := 0) (a' := 0) (η := η) (.const 0) (.const 0) f (by simpa [abs_div]))
  rw [shift_zero] at this
  exact (rampDist_triangle ..).trans ((add_le_add (rampDist_aut ..).le ((rampDist_triangle ..).trans (add_le_add this (rampDist_comm ..).le))).trans_eq (by ring))

theorem exists_near_recurrence_high (e : 0 < ε) : ∃ h > 0, ∃ δ > 0, ∀ p : Nat.Primes, M.Good p → (∀ z ∈ (Q p).aroots ℂ, dist (z / ((p : ℝ) ^ β : ℝ)) 1 < δ) →
    ∀ᶠ ξ in atTop, ∀ t z, Z.pos z = ξ → WithError D p ε fun v η =>
      rampDist v (D.thick h (ξ - t) (p, v)) (F.A β (level ξ) t z) (F.A β (level ξ) t (z * T.θ (p, v))) ≤ η := by
  replace e : 0 < ε / 4 := by positivity
  obtain ⟨C, C₀, mov⟩ := F.moved_le S
  obtain ⟨ε', e', small⟩ := exists_pos_mul_lt e C
  obtain ⟨K, δ, d, poly⟩ := exists_return r e'
  obtain ⟨τ, τ₀, few⟩ := exists_pos_mul_lt e (1 + 2 * K)
  obtain ⟨h, h₀, cross⟩ := F.crosses τ τ₀
  refine ⟨h, h₀, δ, d, fun p g near => ?_⟩
  obtain ⟨b, B, sum, H⟩ := poly (Q p) _ (S.monic g) (S.natDegree g) (rpow_pos_of_pos (prime_pos p) β) near
  choose a le dvd using H
  have lim := tendsto_finsetSum (range K) fun m _ =>
    (((tendsto_exp_div_pow_level ℓ β).mul_const (B m * exp (β * (m * log p)))).const_add |b m|).rpow_const (p := 3⁻¹) (by simp)
  filter_upwards [lim.eventually_le_const (u := ε') (by simpa), tendsto_level.eventually cross, high_level, F.ample, F.near_A S 0 e, F.rampDist_A_le S (log p) e,
    (range K).eventually_all.2 fun m _ => (tendsto_atTop_add_const_right _ (m * log p) tendsto_id).eventually mov] with ξ lim cross high l zero one mov t z pos
  subst pos
  have i := F.integrable_dist l h (Z.pos z - t) t z p
  have j := (integrable_finsetSum (range K) fun m _ => i m).const_mul 2
  refine ⟨_, ((i 1).add j).add (integrable_const (3 * (ε / 4))), ?_, (ae_relation S T.toFrobenius g).mono fun v rel => ?_⟩
  · rw [integral_add' ((i 1).add j) (integrable_const _), integral_add' (i 1) j, integral_const_mul, integral_finsetSum _ fun m _ => i m]
    grw [cross t z high p g 1, sum_le_sum fun m _ => cross t z high p g m]; simp; linarith
  set n := level (Z.pos z)
  let x (y) := ℓ ^ n * F.u y / exp (β * Z.pos z)
  have eq : F.elt β n (z * T.θ (p, v)) - F.elt β n z = fun y => ∑ m ∈ range K, a (x y) m • translate M T.galois (z * T.θ (p, v) ^ m) := funext fun y => by
    rw [← rel z _ _ _ _ (dvd (x y))]
    simp only [Pi.sub_apply, elt, x, Z.pos_mul, T.pos_θ, add_mul, exp_add, div_div, rpow_def_of_pos (prime_pos p), mul_comm β]
  have key := (moved_sum R n v (D.thick h (Z.pos z - t) (p, v)) (F.X n t z) (F.finitary.of_factors fun _ _ e => by simp only [x, e]) (range K)
    (e := fun m y => a (x y) m • translate M T.galois (z * T.θ (p, v) ^ m))).trans <| sum_le_sum fun m k =>
      mov m k n l t z _ v _ (by simp [T.pos_θ]) (η := |b m| + exp (β * Z.pos z) / ℓ ^ n * (B m * exp (β * (m * log p))))
        (F.finitary.of_factors fun _ _ e => by simp only [x, e]) fun y => by
          have := hℓ.out.pos
          grw [sub_le_iff_le_add'.1 ((abs_sub_abs_le_abs_sub ..).trans (le (x y) m)), rpow_def_of_pos (prime_pos p), ← exp_nat_mul, ← mul_rotate' β]
          simp only [x, abs_div, abs_mul, abs_exp, abs_pow, Nat.abs_cast, id, mul_add, exp_add]
          grw [F.le_one]; apply le_of_eq; field_simp
  grw [← eq, moved_sub _ _ _ _ _ (F.elt_finitary ..) (F.elt_finitary ..), sum_add_distrib, ← mul_sum, ← mul_sum, lim, rampDist_comm] at key
  refine (rampDist_triangle ..).trans ((add_le_add ((rampDist_le_l2Dist ..).trans ((d2_comm ..).trans_le (zero t z (by simp))))
    ((rampDist_triangle ..).trans (add_le_add key (one t z _ v _ (by simp [T.pos_θ]))))).trans ?_)
  simp only [Pi.add_apply, pow_one]; linarith

theorem exists_near_recurrence [Ladder T c M] (e : 0 < ε) : ∃ h > 0, ∃ δ > 0, ∀ᶠ j in atTop, ∀ p : Nat.Primes, M.Good p →
    (∀ z ∈ (Q p).aroots ℂ, dist (z / ((p : ℝ) ^ β : ℝ)) 1 < δ) → ∀ᶠ ξ in atTop, ∀ t z, Z.pos z = ξ → WithError D p ε fun v η =>
      rampDist v (D.thick h (ξ - t) (p, v)) (F.A β j t z) (F.A β j t (z * T.θ (p, v))) ≤ η := by
  obtain ⟨h, h₀, δ, d, H⟩ := F.exists_near_recurrence_high S (half_pos e)
  refine ⟨h, h₀, δ, d, (F.ladder (half_pos e) (mul_pos h₀ (log_pos one_lt_two))).mono fun j k p g near => ?_⟩
  filter_upwards [H p g near, k p g] with ξ H k t z pos
  refine Boxes.withError_add (H t z pos) (k t) (add_halves ε).le fun v x y a b => ?_
  have := Places.order_nonneg (D.div p) v
  have : (2 : ℝ) ≤ p := mod_cast p.2.two_le
  exact (b.2 _ (by rw [PrimeDivisors.thick, mul_comm (exp _)]; gcongr) (F.real ..) (F.real ..) z _ pos (by simp [pos, T.pos_θ])).1.trans (add_le_add a le_rfl)

end GaussianFoundations.SlidingFunctions.RecurrentFamily.Family

import Gln.GaussianModel.Foundations.SlidingFunctions.IntegerTraces.Ideals
import Gln.GaussianModel.Foundations.SlidingFunctions.Box.Basic
import Gln.GaussianModel.Foundations.SlidingFunctions.Digits.Scrambling.Defs

namespace GaussianFoundations.SlidingFunctions.Traces
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real Matrix
open Integers (PrimePlace placesOver window placesOver_lt_le log_prime_pos prime_pos)
variable {L : Lin} [World L] {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {R : Digits L ℓ} [Sheaves L] [Places L] [Averaging L] {D : PrimeDivisors L Nat.Primes}
  {Z : Flow} (T : Tower D Z) (c : Lead R) {M : Coefs ℓ} (B : Frame M) {k : IntermediateField ℚ Qbar} [NumberField k] {S : System k ℓ} {β ε : ℝ}
  {p : Nat.Primes} {K : ℕ} {σ : GalQ}

theorem push_small [Traces.Inputs] (o : M.IsModuleOfSystem S) (h : SmallTraces S.ρ β) (e : 0 < ε) : ∃ η > 0, ∃ ξ, ∀ z, ξ ≤ Z.pos z → ∀ N > 0, ∀ n,
    N + M.slack ≤ n → ∀ u : Controls ℓ → ℕ, Finitary u → (∀ x, ℓ ^ N * (u x / ℓ ^ n) * exp (β * Z.pos z) ≤ η) →
      d2 (R.gate (push 0 n fun x => u x • (M.act (T.galois z) *ᵥ M.f)) • T.box c B N n 0 0 z) (T.box c B N n 0 0 z) ≤ ε := by
  obtain ⟨C, C0, most⟩ := most_small T h
  have t := B.top_pos
  have := c.C_pos
  obtain ⟨ε, rfl⟩ : ∃ ε', ε = 10 * B.top * ε' := ⟨ε / (10 * B.top), by field_simp⟩
  have e : 0 < ε := pos_of_mul_pos_right e (by positivity)
  obtain ⟨ξ, most⟩ := eventually_atTop.1 ((most 1).eventually_le_const (ENNReal.ofReal_pos.2 e))
  refine ⟨(ε / c.C) ^ (3 : ℝ) / (C * exp |β|), by positivity, ξ, fun z l N N0 n s u f small => ?_⟩
  have bad := most _ l
  rw [window_eq_restrict, Measure.restrict_apply' (measurableSet_prime fun p => log p ∈ Ico (Z.pos z) (Z.pos z + 1))] at bad
  replace bad := (measure_toMeasurable _).trans_le bad
  generalize hE : toMeasurable (weights D) _ = E at bad
  have mE : MeasurableSet E := hE ▸ measurableSet_toMeasurable ..
  have sub := (subset_toMeasurable ..).trans hE.subset
  have i := (T.integrable_total (B.confined T.galois) z).mul_const ε
  have i' := (integrableOn_const (C := 2 * B.top) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top bad)).integrable_indicator mE
  refine (T.d2_aut_box_le c B N0 s .zero .zero _ 0 z).trans ((integral_mono_of_nonneg
    (.of_forall fun _ => mul_nonneg (B.strength_nonneg ..) (d2_nonneg ..)) (i.fun_add i') (.of_forall fun ω => ?_)).trans ?_)
  swap
  · rw [integral_add i i', integral_mul_const, integral_indicator_const _ mE, smul_eq_mul, ← Frobenius.total, Measure.real]
    grw [T.total_strength_le B z, ENNReal.toReal_le_of_le_ofReal e.le bad]; linarith
  have k0 := B.strength_nonneg T.galois (T.θ ω * z⁻¹)
  dsimp only
  by_cases m : ω ∈ E
  · rw [indicator_of_mem m, mul_comm 2]
    refine le_add_of_nonneg_of_le (by positivity) (mul_le_mul (B.strength_le ..) ?_ (d2_nonneg ..) t.le)
    refine (d2_triangle _ 0 _).trans ?_
    simpa [d2_comm 0, ← two_mul] using T.norm_natural_le c (M := M) N n 0 0 (T.θ ω * z⁻¹)
  rw [indicator_of_notMem m, add_zero]
  rcases k0.eq_or_lt with k0 | k0; · simp [← k0]
  have w := T.pos_θ_mul_inv z ω ▸ Frame.pos_mem k0.ne'
  obtain ⟨a, ea, la⟩ := not_not.1 fun n => m (sub ⟨n, by linarith [w.1], by linarith [w.2]⟩)
  have ea : M.form 0 (T.galois (T.θ ω * z⁻¹)) ⬝ᵥ M.act (T.galois z) *ᵥ M.f = a := PadicInt.ext <| by
    rw [PadicInt.coe_intCast, ← ea, ← o, dotProduct_mulVec, Coefs.form, vecMul_vecMul, ← map_mul, ← map_mul, inv_mul_cancel_right]; rfl
  have la : |(a : ℝ)| ≤ C * (exp |β| * exp (β * Z.pos z)) := by
    grw [la, rpow_def_of_pos (prime_pos _), ← exp_add]; gcongr
    nlinarith [le_abs_self β, abs_nonneg β, w.1, w.2]
  have F := f.map fun u => u • (M.act (T.galois z) *ᵥ M.f)
  have := hℓ.1.pos
  gcongr
  rw [T.push_natural c F]
  refine (c.d2_mark_le (ε := (ε / c.C) ^ (3 : ℝ) / ℓ ^ N) (M.ample N0 s ..) (f.of_factors fun _ _ e => by simp only [e, Pi.zero_apply])
    (f.of_factors fun _ _ _ => rfl) fun x => ?_).trans_eq ?_
  · rw [dist_self_add_left, dotProduct_smul, ea, map_nsmul, fracPow_intCast]
    have := (le_div_iff₀ (by positivity)).1 (small x)
    grw [norm_nsmul_le, QuotientAddGroup.norm_mk_le_norm, norm_div, norm_eq_abs, la, ← this, norm_of_nonneg (by positivity)]
    exact le_of_eq (by field_simp)
  · rw [mul_div_cancel₀ _ (by positivity), rpow_rpow_inv (by positivity) (by simp)]; field_simp

variable [Values T] [WeakBox T c B]

theorem exists_place (g : M.Good p) {E} (e : 0 < placesOver D p E) (l : 10 ≤ K) : ∀ᶠ N in atTop, ∀ j : ℕ, ∃ z ∈ unitBand Z (log ↑(K * N) ^ 4), ∃ v ∈ E, ∃ a,
    1 / 2 ≤ response v a (T.box c B N (K * N) 0 0 (z * T.θ (p, v) ^ j)) (T.natural c M N (K * N) 0 0 z⁻¹) := by
  obtain ⟨ε, e0, e1, e⟩ : ∃ ε > 0, ε ≤ 1 ∧ .ofReal ε < placesOver D p E := let ⟨ε, _, a, b⟩ := ENNReal.lt_iff_exists_real_btwn.1 e
    ⟨ε, by simpa using a, by simpa using b.le.trans prob_le_one, b⟩
  obtain ⟨C, thin⟩ := Values.thin (T := T) 1
  have t : Tendsto (K * ·) atTop atTop := tendsto_id.const_mul_atTop' (by omega)
  have t' := (tendsto_pow_atTop three_ne_zero).comp t
  filter_upwards [WeakBox.out (T := T) (c := c) (B := B) K (ε / 8) (by positivity), t'.eventually (thin.and (eventually_cast_ge (ε / 8)⁻¹)),
    t.eventually ((T.fine_main c B).and (M.eventually_slack.and (eventually_log_ge 3))), eventually_gt_atTop 0]
    with N box ⟨thin, big⟩ ⟨fine, s, far⟩ N0 j
  have l : 10 * N ≤ K * N := by gcongr
  replace box := box _ l (by simp)
  simp only [Function.comp, pow_one] at thin big
  generalize K * N = n at *
  replace thin := (thin _ _ (fine N N0 l 0 .zero (isPlain_zero n) _ le_rfl) 0 (log n ^ 4)
    (by rw [Nat.cast_pow, log_pow, show log n ^ 4 = (log n * log n) ^ 2 by ring]; gcongr; exact far) p (g.inertia_le_level n) j).trans
    (inv_le_of_inv_le₀ (by positivity) big)
  generalize ((((n ^ 3 : ℕ) : ℝ)) ^ C)⁻¹ = h at thin
  have m := T.marked_main c B N0 (s N l) .zero
  have m' := T.bddFlags_natural c N0 (s N l) .zero 0
  let F (z) := max (1 - pair (T.avg (T.main c B N n 0) 0 z) (T.natural c M N n 0 0 z⁻¹)) 0
  let G (z v) := rampDist v (D.thick h (Z.pos z - 0) (p, v)) (T.avg (T.main c B N n 0) 0 z) (T.avg (T.main c B N n 0) 0 (z * T.θ (p, v) ^ j))
  have f : BddReal F := by fun_prop
  have g : BddReal fun z => ∫ v, G z v ∂placesOver D p := by fun_prop
  obtain ⟨z, b, le⟩ := exists_le_setAverage (μ := volume) (s := unitBand Z (log n ^ 4)) (by simp) (by simp) (f.add g).integrable
  rw [average_eq_integral, integral_add f.integrable g.integrable] at le
  replace le := le.trans (add_le_add box thin)
  have g0 : 0 ≤ ∫ v, G z v ∂placesOver D p := integral_nonneg fun _ => rampDist_nonneg ..
  have f0 : _ ∧ 0 ≤ F z := max_le_iff.1 (le_refl (F z))
  obtain ⟨v, m, near⟩ : ∃ v ∈ E, G z v < 1 / 4 := by
    by_contra! n
    exact e.not_ge ((measure_mono n).trans ((placesOver_lt_le (f := G z) (BddReal.integrable (by fun_prop)) (fun _ => rampDist_nonneg ..)
      (by norm_num)).trans (ENNReal.ofReal_le_ofReal (by linarith))))
  refine ⟨z, b, v, m, D.thick h (Z.pos z - 0) (p, v), ?_⟩
  have := (le_of_abs_le (abs_rampPairing_sub_left ..)).trans (mul_le_mul near.le (T.norm_natural_le c (M := M) N n 0 0 z⁻¹) (by simp) (by simp))
  linarith [pair_le_rampPairing v (D.thick h (Z.pos z - 0) (p, v)) (T.box c B N n 0 0 z) (T.natural c M N n 0 0 z⁻¹)]

include T in
theorem exists_pairing [Traces.Inputs] (o : M.IsModuleOfSystem S) (h : SmallTraces S.ρ β) (g : S.Good p) (f : IsFrobMod p σ) (l : 10 ≤ K) :
    ∀ᶠ N in atTop, ∀ j : ℕ, ∃ Λ τ, IsPairing (8 * B.top) Λ ∧
      ∀ u : Controls ℓ → ℕ, Finitary u → (∀ x, u x ≤ ℓ ^ (K * N) / ((ℓ ^ N) ^ 2 * ((p : ℝ) ^ β) ^ j)) →
        1 / 4 ≤ Λ (c.mark N (K * N) (M.form 0 τ) fun x => u x • fracPow (K * N) (M.form 0 (σ ^ j) ⬝ᵥ M.f)) := by
  obtain ⟨η, η0, ξ, push⟩ := push_small T c B o h (ε := 1 / 4) (by simp)
  have t : Tendsto (K * ·) atTop atTop := tendsto_id.const_mul_atTop' (by omega)
  have ℓ1 : (1 : ℝ) < ℓ := mod_cast hℓ.1.one_lt
  have := log_pos ℓ1
  have slow := (((isLittleO_pow_log_id_atTop (n := 4)).const_mul_left |β|).add (Asymptotics.isLittleO_const_id_atTop (|β| - log η))).def
    (c := log ℓ / K) (by positivity)
  filter_upwards [exists_place T c B ((Systems.Links.coefs_good o).2 g) (measure_conjMod_pos T k.fixingSubgroup_isOpen f) l, eventually_gt_atTop 0,
    t.eventually (M.eventually_slack.and (slow.and
      (((tendsto_pow_atTop four_ne_zero).comp tendsto_log_atTop).eventually_ge_atTop ξ)).natCast_atTop)] with N place N0 ⟨s, slow, far⟩ j
  replace s := s N (by gcongr)
  replace slow := (le_abs_self _).trans (slow.trans_eq (show _ = N * log ℓ by simp; field_simp))
  dsimp only [Function.comp] at far
  generalize K * N = n at *
  obtain ⟨z, b, v, m, a, r⟩ := place j
  have pos : Z.pos (z * T.θ (p, v) ^ j) = Z.pos z + j * log p := by simp [Z.pos_mul, T.pos_θ]
  refine ⟨_, T.galois z⁻¹, BesselInequality.isPairing_response v a (T.norm_box_le c B N0 s .zero 0 (z * T.θ (p, v) ^ j)), fun u F small => ?_⟩
  have := log_prime_pos p
  have p0 := prime_pos p
  replace push := push (z * T.θ (p, v) ^ j) (pos ▸ le_add_of_le_of_nonneg (far.trans b.1) (by positivity)) N N0 n s u F fun x => by
    have : exp (β * Z.pos z) ≤ η * ℓ ^ N := by
      rw [← le_log_iff_exp_le (by positivity), log_mul η0.ne' (by positivity), log_pow]
      linarith [mul_le_mul (le_abs_self β) b.2.le (le_trans (by positivity) b.1) (abs_nonneg β)]
    rw [pos, mul_add, exp_add, mul_left_comm β, exp_nat_mul, mul_comm β (log _), ← rpow_def_of_pos p0]
    grw [small x, this]; exact le_of_eq (by field_simp)
  have e : M.form 0 (T.galois z⁻¹) ⬝ᵥ M.act (T.galois (z * T.θ (p, v) ^ j)) *ᵥ M.f = M.form 0 (σ ^ j) ⬝ᵥ M.f := PadicInt.ext <| by
    rw [o, ← ConjMod.f_eq g m, ← o, dotProduct_mulVec, Coefs.form, vecMul_vecMul, ← map_mul, ← map_mul, inv_mul_cancel_left, map_pow T.galois]; rfl
  have := r.trans ((BesselInequality.response_le_moved v a _ _ _).trans (add_le_add le_rfl
    (mul_le_mul ((rampDist_le_l2Dist ..).trans push) (T.norm_natural_le c ..) (by simp) (by simp))))
  rw [T.push_natural c (F.map fun u => u • _)] at this
  simp only [dotProduct_smul, e, map_nsmul, Pi.zero_apply, AddCircle.coe_zero, zero_add] at this
  linarith

end GaussianFoundations.SlidingFunctions.Traces

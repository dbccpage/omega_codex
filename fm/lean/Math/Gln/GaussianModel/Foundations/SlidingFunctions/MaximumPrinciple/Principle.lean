import Gln.GaussianModel.Foundations.SlidingFunctions.MaximumPrinciple.Defs
import Gln.GaussianModel.Foundations.SlidingFunctions.MaximumPrinciple.Fubini
import Gln.GaussianModel.Foundations.SlidingFunctions.Box.Basic
import Gln.GaussianModel.Foundations.SlidingFunctions.Values.ThickStrips
import Gln.GaussianModel.Foundations.SlidingFunctions.Systems.Levels

namespace GaussianFoundations.SlidingFunctions.Max
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real
open Integers (PrimePlace placesOver window)
variable {L : Lin} [World L] {ℓ N n : ℕ} [Fact ℓ.Prime] {R : Digits L ℓ} [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow}
  (T : Tower D Z) (c : Lead R) {M : Coefs ℓ} (B : Frame M)

theorem eventually_of_high {Q : ℝ → Prop} (h : ∀ᶠ ξ in atTop, Q ξ) : ∀ᶠ n in atTop, ∀ ξ, High n ξ → Q ξ :=
  ((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop).eventually_forall_ge_atTop h

variable (M) in
theorem exists_index : ∃ j : ℕ → ℕ, Tendsto j atTop atTop ∧ ∀ᶠ n in atTop, Tame (j n) (M.level n) ∧ ∀ {ξ}, High n ξ → log (j n) ^ 2 ≤ ξ := by
  obtain ⟨C, -, h⟩ := M.tame_level
  refine ⟨(· ^ 2), tendsto_pow_atTop two_ne_zero, ?_⟩
  filter_upwards [eventually_gt_atTop C, tendsto_natCast_atTop_atTop.eventually
    ((isLittleO_log_rpow_rpow_atTop 2 (s := 1 / 4) (by norm_num)).bound (c := 1 / 4) (by norm_num))] with n l k
  refine ⟨h n (by omega) _ (by rw [sq]; exact_mod_cast Nat.mul_le_mul_right n l.le), fun {ξ} => le_trans ?_⟩
  rw [rpow_two, norm_of_nonneg (by positivity), norm_of_nonneg (by positivity)] at k
  rw [Nat.cast_pow, log_pow]; push_cast; linarith

theorem isConstant_natural (N n δ ζ) : IsConstant (range R.site) (B.top ^ 4 * gauss4) (T.natural c M N n δ 0 ζ) :=
  ⟨c.neutral_mark _ _ _ _, fun t => On.mono (c.on_mark N n _ (dependsOn_univ _) t) (image_subset_range _ _), c.mean_mark ..,
    Boxes.momentLE_mono (c.momentLE_mark ..) (le_mul_of_one_le_left gauss4_nonneg (one_le_pow₀ B.one_le_top))⟩

theorem main_inertia {p : Nat.Primes} {δ} (good : M.Good p) (h : ∀ u ∈ T.inertia p, ∀ ζ, δ (ζ * u) = δ ζ) :
    ∀ u ∈ T.inertia p, ∀ ζ, T.main c B N n δ (ζ * u) = T.main c B N n δ ζ := fun u m ζ => by
  have k := T.galois_inertia p u m
  rw [Tower.main, B.strength_mul T.galois (good.inertia_le_level _ k) (by simp [Z.pos_mul, T.pos_inertia p u m])]
  simp only [Tower.main, Tower.natural, h u m, Coefs.form, map_mul, good.unramified _ k, mul_one]

variable [Averaging L] [Box T c B]

theorem exists_value_seven_eighths_sub_le_natural {h ε : ℝ} (h0 : 0 < h) (ε0 : 0 < ε) : ∀ᶠ N : ℕ in atTop, ∀ n ≥ 10 * N, ∀ δ, T.IsShift c M δ → ∀ {t C η P v g} {G : Set Z},
    (∀ᶠ P₀ in atTop, volume {z ∈ unitBand Z (-2) |
      ¬∃ Λ, T.IsValue (T.box c B N n δ t) (range R.site) (B.top ^ 4 * gauss4) C h η ε t P₀ P v z (z * g) Λ} ≤ .ofReal ε) →
    G ⊆ unitBand Z (-2) → .ofReal (2 * ε) < volume G → ∃ z ∈ G, ∃ Λ P₀,
      T.IsValue (T.box c B N n δ t) (range R.site) (B.top ^ 4 * gauss4) C h η ε t P₀ P v z (z * g) Λ ∧ 7 / 8 - ε ≤ Λ (T.natural c M N n δ 0 z⁻¹) := by
  filter_upwards [Box.responds (T := T) (c := c) (B := B) h h0 (1 / 8 * ε / 2) (by positivity), eventually_gt_atTop M.slack]
    with N resp slack n l δ sh t C η P v g G value sub big
  obtain ⟨P₀, value, resp⟩ := (value.and (resp n l δ sh t)).exists
  have a := T.marked_main c B (N := N) (n := n) (by omega) (by omega) sh.real
  have b := T.bddFlags_natural c (M := M) (N := N) (n := n) (by omega) (by omega) sh.real 0
  have few := markov (meanLE_of (f := fun y => max (1 - response y.2.2 (D.thick h (Z.pos y.1 - t) y.2) (T.natural c M N n δ 0 y.1⁻¹)
    (T.box c B N n δ t (y.1 * T.θ y.2))) 0) (by fun_prop) resp) (by simp) (by simp)
  rw [two_mul, ENNReal.ofReal_add ε0.le ε0.le] at big
  obtain ⟨z, m, k⟩ := not_subset.1 fun s => big.not_ge ((measure_mono s).trans ((measure_union_le _ _).trans (add_le_add value few)))
  simp only [mem_union, mem_ofPred_eq, sub m, true_and, not_or, not_not] at k
  obtain ⟨⟨Λ, val⟩, k⟩ := k
  refine ⟨z, m, Λ, P₀, val, val.holds (isConstant_natural T c B ..) (le_trans (measure_mono fun ω l => ?_) k)⟩
  rw [mem_ofPred_eq] at l ⊢; exact lt_max_of_lt_left (by linarith)

theorem maximum [Thick T] : Maximum T c B := by
  obtain ⟨A, A0, lip⟩ := T.lipschitz_box c B
  obtain ⟨r, r0, r1, r2⟩ : ∃ r > 0, r ≤ 1 ∧ r ≤ 1 / 40 / A := ⟨_, by positivity, min_le_left _ _, min_le_right _ _⟩
  have i0 := Box.index_pos M B.a
  have top := B.top_pos
  obtain ⟨ε, ε0, ε1, ε2⟩ : ∃ ε > 0, ε ≤ 1 / 40 ∧ ε ≤ r / (M.level B.a).index / 3 := ⟨_, by positivity, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨C, thick⟩ := Thick.thick (T := T) (B.top ^ 4 * gauss4)
  obtain ⟨h, h0, δ, δ0, thick⟩ := thick ε ε0
  obtain ⟨j, tj, index⟩ := exists_index M
  replace thick := tj.eventually (thick {u | |Z.pos u| ≤ δ / B.top / 4}
    ((Z.continuous_pos.abs.tendsto 1).eventually_le_const (by rw [Z.pos_one, abs_zero]; positivity)))
  constructor
  filter_upwards [exists_value_seven_eighths_sub_le_natural T c B h0 ε0, Box.defect (T := T) (c := c) (B := B) h h0 (δ / 2) (by positivity), eventually_gt_atTop (M.slack + B.a),
    eventually_forall_ge_atTop.2 (thick.and (index.and (eventually_of_high
      ((tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.atBot_div_const four_pos)).eventually_le_const r0))))]
    with N held defect slack all n l t p k good high
  obtain ⟨thick, ⟨tame, far⟩, tiny⟩ := all n (by omega)
  have N0 : 0 < N := by omega
  have l' : N + M.slack ≤ n := by omega
  have steady := T.steady_main c B N0 l' .zero (by omega) (U := {u | |Z.pos u| ≤ δ / B.top / 4}) (by positivity) le_rfl (fun _ => id) (by simp)
  rw [mul_zero, zero_rpow (by simp), mul_zero, add_zero, mul_div_cancel₀ _ four_ne_zero, mul_div_cancel₀ _ top.ne'] at steady
  filter_upwards [thick _ _ tame (T.isMarking_main c B N0 l' .zero) steady _ (countable_range R.site) t p (good.inertia_le_level n)
    (main_inertia T c B good fun _ _ _ => rfl)] with v value
  set g := T.θ (p, v) ^ k
  have pg : Z.pos g = k * log p := by rw [Z.pos_pow, T.pos_θ]
  obtain ⟨z, ⟨⟨z1, z2⟩, colour⟩, Λ, P₀, val, held⟩ := held n l 0 (T.isShift_zero c M)
    (G := {z | Z.pos z ∈ Ioo (-1 - r) (-1) ∧ (T.galois g)⁻¹⁻¹ * T.galois z ∈ M.level B.a})
    ((eventually_ge_atTop _).mono fun P₀ m => value k (by linarith [far high]) P₀ m _ (far high)) (fun z m => by grind [unitBand]) (by
      refine lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).2 ?_) ENNReal.ofReal_toReal_le
      rw [← measureReal_def, Box.volume_coset T.surjective _ _ _ measurableSet_Ioo, volume_real_Ioo_of_le (by linarith), sub_sub_cancel]; linarith)
  have pz : Z.pos (z * g) = Z.pos z + k * log p := by rw [Z.pos_mul, pg]
  have high' : High n (Z.pos (z * g)) := le_trans high (by linarith)
  have mk := T.marked_main c B N0 l' .zero
  filter_upwards [val.le_rampPairing_of_small_defect (isConstant_natural T c B N n 0 z⁻¹) (markov_half (by fun_prop) (by simp) δ0 (defect n l t _ _ high' high))] with a le
  set u := Z.phase (z * g)
  have e1 : z * g = u * Z.real (Z.pos (z * g)) := by rw [← Z.real_comm, Z.real_mul_phase]
  have e2 : T.galois u = T.galois z * T.galois g := by simp only [u, Z.phase_apply, map_mul, Box.map_real, one_mul]
  have e3 : T.natural c M N n 0 0 z⁻¹ = R.gate (M.gate 0 n (T.galois u)) • T.natural c M N n 0 0 g := by
    simp only [Tower.natural, c.galois_mark, e2, map_inv, mul_inv_rev, mul_inv_cancel_left, Pi.zero_apply]
  rw [e3] at held
  rw [e3, e1, T.box_zero_mul c B N0 l' (Z.pos_phase _) (e2 ▸ (M.normal_level _).mem_comm (by simpa using colour)), rampPairing_aut] at le
  have move := lip N N0 n l' t (Z.real (Z.pos (z * g))) (-1 - Z.pos z) (by linarith)
  grw [← Z.real_add, Z.pos_real, show Z.pos (z * g) + (-1 - Z.pos z) = k * log p - 1 by linarith, show exp (-Z.pos (z * g) / 4) ≤ r from tiny _ high',
    show -1 - Z.pos z ≤ r by linarith] at move
  have := le_of_abs_le ((abs_rampPairing_sub_left v a _ _ _).trans
    (mul_le_mul ((rampDist_le_l2Dist ..).trans move) (T.norm_natural_le c (M := M) N n 0 0 g) (Flag.norm_nonneg _) (by positivity)))
  linarith [(le_div_iff₀ A0).1 r2]

end GaussianFoundations.SlidingFunctions.Max

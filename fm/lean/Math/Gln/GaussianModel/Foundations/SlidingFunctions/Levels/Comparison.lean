import Gln.GaussianModel.Foundations.SlidingFunctions.Levels.WideAverage

noncomputable section
namespace GaussianFoundations.SlidingFunctions.BlindLevelPairingComparison
open GaussianFoundations.Flag GaussianFoundations.Motives Set Filter Topology Matrix MeasureTheory Real
open Integers (PrimePlace placesOver window)
variable {L : Lin} [World L] [Sheaves L] [Places L] {ℓ J : ℕ} [hℓ : Fact ℓ.Prime] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {T : Tower D Z}
  {R : Digits L ℓ} {M : Coefs ℓ}

open Motives.RampLaws in
theorem midRampPairing_smul (v : L.Place) {a c : ℝ} (y y' z : L.SubspaceFlag) (q : 0 < a) (h : 0 < c) :
    midRampPairing v a (c • y) (c • y') z = c * midRampPairing v (c * a) y y' z := by
  at_order N p
  simp only [unit_eq q, unit_eq (mul_pos h q), ramp_smul_eq_smul_ramp p q h, mid, ← Flag.smul_add _ _ h.le, pair_smul_left _ _ h.le,
    pair_smul_left _ _ (inv_nonneg.2 zero_le_two)]
  ring

variable (D) in
theorem window_mass (P) : (window D 1 P).real univ ≤ 4 := ENNReal.toReal_le_of_le_ofReal (by simp) (by simpa using window_one_le D P)

theorem ae_window {P} {Q : PrimePlace L → Prop} (h : ∀ p, ∀ᵐ v ∂placesOver D p, Q (p, v)) : ∀ᵐ ω ∂window D 1 P, Q ω :=
  window_eq_restrict D 1 P ▸ ae_restrict_of_ae (ae_weights.2 h)

namespace Wide
variable (W : Wide T R M)

def midMean (t h P : ℝ) (y : L.SubspaceFlag) (z : Z) : ℝ :=
  ∫ ω, midRampPairing ω.2 (D.thick h (Z.pos z - t) ω) (W.avg t z) (W.avg t (z * T.θ ω)) y ∂window D 1 P

structure Tests (J : ℕ) (y : L.SubspaceFlag) : Prop where
  neutral : y.In (Neutral ·)
  mean : y.mean = 0
  moment : y.MomentLE J
  norm : ‖y‖ ≤ J
  fix {σ} : σ ∈ M.level 1 → W.gal σ • y = y

namespace Fits
variable {W} (h : W.Fits J)
include h

theorem tests_linear_action {c : Digit →₀ ℝ} (s : c.support ⊆ block 1 M.s 0 W.n) (l : ∀ i, c i ∈ Icc 0 (W.n : ℝ))
    (fix : ∀ g ∈ congruent ℓ M.s, R.gate (linear 1 W.n g) • R.q c = R.q c) (g : GL (Fin M.s) ℤ_[ℓ]) : W.Tests J (R.gate (linear 1 W.n g) • R.q c) := by
  have n : ‖R.q c‖ ≤ log J ^ 14 := le_of_sq_le_sq (by
    rw [R.norm_q_sq]
    refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => pow_le_pow_left₀ (l i).1 (l i).2 2).trans ?_
    grw [nsmul_eq_mul, Finset.card_le_card s, card_block, Nat.sub_zero, Nat.cast_mul, h.rank, h.level, h.level]; apply le_of_eq; ring) (by positivity)
  refine ⟨(in_neutral_aut _).2 (R.neutral_q _), by simp, ?_, by simpa using n.trans (h.pow_le _), fun {σ} m => ?_⟩
  · rw [MomentLE, law_aut, R.law_q, Boxes.lintegral_gauss4, ← R.norm_q_sq, coe_toNNReal _ (sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ (h.pow_le 57))
    have := (R.q c).norm_nonneg
    grw [h.gauss, n]; apply le_of_eq; ring
  · simpa only [gal_eq, map_mul, map_inv, mul_smul, inv_smul_eq_iff] using
      fix _ (Subgroup.Normal.conj_mem' inferInstance (M.act.toMonoidHom.toHomUnits σ) m g)

theorem low_tests : W.Tests J W.low := by
  rw [low, ← linear_low R 1]
  refine h.tests_linear_action (by simpa using block_mono (Nat.zero_le _) le_rfl) ?_ (fun g _ => linear_low R g) 1
  rintro (⟨_, _, _⟩ | _) <;> simp only [ones_apply, mem_Icc] <;> norm_cast <;> simp; grind

theorem tests_gate_smul_short (g : GL (Fin M.s) ℤ_[ℓ]) (b) : W.Tests J (R.gate (linear 1 W.n g) • short R M.s W.j W.n b) := by
  refine h.tests_linear_action Finsupp.support_onFinset_subset ?_ (fun _ m => linear_short R m b) g
  rintro (⟨_, _, _⟩ | _) <;> refine ⟨Nat.cast_nonneg _, Nat.cast_le.2 ?_⟩ <;> grind [stairs]

theorem integrable_mid [Averaging L] (t b P y z) :
    Integrable (fun ω => midRampPairing ω.2 (D.thick b (Z.pos z - t) ω) (W.avg t z) (W.avg t (z * T.θ ω)) y) (window D 1 P) :=
  have := h.marked; BddReal.integrable (by fun_prop)

end Fits

variable (T R M) [Averaging L] [Values T]

omit [Averaging L] [Values T] in
theorem isOpen_colours : IsOpen ((M.level 1).comap T.galois.toMonoidHom : Set Z) := (M.isOpen_level 1).preimage T.galois.2

theorem pair_alike : ∃ ε, Tiny ε ∧ ∀ᶠ J in atTop, ∀ W : Wide T R M, W.Fits J → ∀ t y, W.Tests J y → ∀ z z' σ, log J ^ 2 ≤ Z.pos z →
    log J ^ 2 ≤ Z.pos z' → pair (W.avg t z) (W.gal σ • y) ≤ pair (W.avg t z') y + ε J := by
  obtain ⟨ε, hε, alike⟩ := Values.pairing (T := T)
  obtain ⟨η, hη, point⟩ := exists_tiny_point (isOpen_colours T M) (Moderate.index.mul .index) hε
  refine ⟨_, hη.add hη, ?_⟩
  filter_upwards [alike, point, eventually_fine T R M] with J alike point fine W h t y k z z' σ far far'
  obtain ⟨a, alike⟩ := alike _ _ (fine W h) t y k.neutral k.mean k.moment
  replace point (z far) := abs_le.1 <| point _ (Slow.sub (f := fun z => pair (W.avg t z) y)
    ⟨fun z u m e => by rw [h.avg_mul e, ← pair_aut (W.gal (T.galois u)) (W.avg t z), k.fix (σ := T.galois u) m],
      fun z δ m => by grw [abs_pair_sub_le, k.norm, h.d2_avg m, mul_right_comm]; simp⟩ a) z (alike _ far)
  obtain ⟨u, e, rfl⟩ := exists_colour T σ
  rw [← mul_inv_cancel_left u z, h.avg_mul e, pair_aut]
  linarith [(point (u⁻¹ * z) (by simpa [Z.pos_mul, e])).2, (point z' far').1]

theorem mid_alike : ∃ ε, Tiny ε ∧ ∀ᶠ J in atTop, ∀ W : Wide T R M, W.Fits J → ∀ t y, W.Tests J y → ∀ h ∈ Icc (J : ℝ)⁻¹ J, ∀ z z' σ,
    log J ^ 2 ≤ Z.pos z → log J ^ 2 ≤ Z.pos z' → ∀ P ≥ log J ^ 2, ∀ P' ≥ log J ^ 2,
      W.midMean t h P (W.gal σ • y) z ≤ W.midMean t h P' y z' + ε J := by
  obtain ⟨ε, hε, alike⟩ := Values.midpoint (T := T)
  obtain ⟨η, hη, point⟩ := exists_tiny_point (isOpen_colours T M) (A := fun J => 40 * J * (J / 2)) (by moderate) hε
  refine ⟨_, hη.add hη, ?_⟩
  filter_upwards [alike, point, eventually_fine T R M] with J alike point fine W h t y k b hb z z' σ far far' P hP P' hP'
  obtain ⟨a, alike⟩ := alike _ _ (fine W h) t y k.neutral k.mean k.moment b hb
  have one := h.one_le
  have slow (P) : Slow ((M.level 1).comap T.galois.toMonoidHom) (40 * J * (J / 2)) (W.midMean t b P y) :=
    h.slow id T.θ (midRampPairing · · · · y) (by positivity) (lt_of_lt_of_le (by positivity) hb.1) (window_mass D P) (ae_window (ae_ord_pos D))
      (fun u m v a w w' => by rw [← midRampPairing_aut v a (W.gal (T.galois u)) w, k.fix (σ := T.galois u) m]) (by simp) (fun v _ _ w w' => midRampPairing_smul v w w' y)
      (fun v a x x' w w' => by
        grw [abs_midRampPairing_sub_left, k.norm, rampDist_le_l2Dist, rampDist_le_l2Dist]; exacts [by linarith, by simp [add_nonneg, div_nonneg]])
      (h.integrable_mid t b P y)
  replace point (z far P hP) := abs_le.1 (point _ ((slow P).sub a) z (alike _ far P hP))
  obtain ⟨u, e, rfl⟩ := exists_colour T σ
  have (z : Z) : W.midMean t b P (W.gal (T.galois u) • y) (u * z) = W.midMean t b P y z := by simp [midMean, mul_assoc, h.avg_mul e, Z.pos_mul, e]
  rw [← mul_inv_cancel_left u z, this]
  linarith [(point (u⁻¹ * z) (by simpa [Z.pos_mul, e]) P hP).2, (point z' far' P' hP').1]

def Agrees {T : Tower D Z} {R M} (W : Wide T R (ℓ := ℓ) M) (t ξ : ℝ) (p : Nat.Primes) (k : ℕ) (h ε : ℝ) : Prop := InMean (placesOver D p) ε fun v η =>
  ∀ z, Z.pos z = ξ → ∀ a > 0, a ≤ D.thick h (ξ - t) (p, v) → rampDist v a (W.avg t z) (W.avg t (z * T.θ (p, v) ^ k)) ≤ η

theorem agrees (A : ℕ) : ∃ C : ℕ, ∀ᶠ J in atTop, ∀ W : Wide T R M, W.Fits J → ∀ t, ∀ ξ ≥ log J ^ 2, ∀ p : Nat.Primes, M.Good p → ∀ k,
    W.Agrees t ξ p k ((J : ℝ) ^ C)⁻¹ ((J : ℝ) ^ A)⁻¹ := by
  obtain ⟨C, thin⟩ := Values.thin (T := T) (2 * A + 3)
  obtain ⟨B, point⟩ := exists_point (Z := Z) (K := ⊤) isOpen_univ
  refine ⟨C, ?_⟩
  filter_upwards [thin, eventually_fine T R M, eventually_cast_ge (40 + B)] with J thin fine big W h t ξ far p g k
  have one := h.one_le
  have := h.marked
  have int (z) : Integrable (fun v => rampDist v (D.thick ((J : ℝ) ^ C)⁻¹ (Z.pos z - t) (p, v)) (W.avg t z) (W.avg t (z * T.θ (p, v) ^ k)))
    (placesOver D p) := BddReal.integrable (by fun_prop)
  refine ⟨_, int (Z.real ξ), le_of_abs_le ((point _ _ (h.slow (Prod.mk p) (fun v => T.θ (p, v) ^ k) rampDist zero_le_one (by positivity) (by simp)
    (ae_ord_pos D p) (by simp) (by simp) (fun v _ _ => rampDist_smul v) (fun v a y y' w w' => ?_) int) (Z.real ξ) ((J : ℝ) ^ (A + 2))⁻¹
      ⟨by positivity, inv_le_one_of_one_le₀ (one_le_pow₀ one)⟩).trans ?_), .of_forall ?_⟩
  · have k (y y' w w' : L.SubspaceFlag) : rampDist v a y y' ≤ d2 y w + (rampDist v a w w' + d2 w' y') := by
      grw [← rampDist_le_l2Dist v a, ← rampDist_le_l2Dist v a, ← rampDist_triangle, ← rampDist_triangle]
    rw [abs_le]; constructor <;> linarith [k y y' w w', k w w' y y', d2_comm y w, d2_comm y' w']
  · simp (disch := exact integral_nonneg fun _ => rampDist_nonneg _ _ _ _) only [Z.pos_real, abs_of_nonneg]
    grw [thin _ _ (fine W h) t ξ far p (g.inertia_le_level _) k]
    rw [← div_le_one (by positivity)] at big ⊢
    convert big using 1; field_simp; ring
  rintro v z rfl a a0 l
  refine (rampDist_mono v _ _ a0 l).trans_eq (.trans ?_ (rampDist_aut _ _ (W.gal (T.galois (Z.phase z))) _ _))
  simp only [← h.avg_mul (Z.pos_phase z), ← mul_assoc, ← Z.real_comm, Z.real_mul_phase, Z.pos_real]

theorem agrees_tiny : ∃ ε, Tiny ε ∧ ∀ᶠ J in atTop, ∀ W : Wide T R M, W.Fits J → ∀ t, ∀ ξ ≥ log J ^ 2, ∀ p : Nat.Primes, M.Good p → ∀ k,
    W.Agrees t ξ p k (J * exp (-log J ^ 2)) (ε J) := by
  refine (exists_tiny (P := fun J ε => ∀ W : Wide T R M, W.Fits J → ∀ t, ∀ ξ ≥ log J ^ 2, ∀ p : Nat.Primes, M.Good p → ∀ k,
    W.Agrees t ξ p k (J * exp (-log J ^ 2)) ε) fun A => ?_).imp fun _ h => ⟨h.1, h.2.mono fun _ => And.right⟩
  obtain ⟨C, thin⟩ := agrees T R M A
  filter_upwards [thin, tiny_exp_sq.mul_left .index C] with J thin small W h t ξ far p g k
  refine (thin W h t ξ far p g k).mono le_rfl ((ae_ord_pos D p).mono fun v o η h z e a a0 l => h z e a a0 (l.trans ?_))
  unfold PrimeDivisors.thick; gcongr ?_ * _ * _ * _; exact le_of_abs_le small

end GaussianFoundations.SlidingFunctions.BlindLevelPairingComparison.Wide

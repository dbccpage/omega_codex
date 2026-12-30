import Gln.GaussianModel.Foundations.SlidingFunctions.Recurrence.Traces

noncomputable section
namespace GaussianFoundations.SlidingFunctions.RecurrentFamily
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real Polynomial Matrix
open GaussianFoundations.Integers (PrimePlace placesOver)
variable {L : Lin} [World L] {ℓ r n : ℕ} [hℓ : Fact ℓ.Prime] {R : Digits L ℓ} [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow}
  {T : Tower D Z} {c : Lead R} {M : Coefs ℓ} {β ε : ℝ} {Q : ℕ → ℤ[X]} {a : Controls ℓ → ℝ} {e e' : Controls ℓ → Fin M.s → ℤ_[ℓ]}

section
variable (R) (n : ℕ) (v : L.Place) (d : ℝ) (Y : L.SubspaceFlag)

def moved (e : Controls ℓ → Fin M.s → ℤ_[ℓ]) : ℝ := rampDist v d (R.gate (push 0 n e) • Y) Y

theorem moved_sub (f : Finitary e) (f' : Finitary e') : moved R n v d Y (e - e') = rampDist v d (R.gate (push 0 n e) • Y) (R.gate (push 0 n e') • Y) := by
  rw [moved, ← rampDist_aut v d (R.gate (push 0 n e')), ← mul_smul, ← map_mul, ← push_add (e' := e - e') f' ((f.pair f').map fun x => x.1 - x.2), add_sub_cancel]

theorem moved_sum {e : ℕ → Controls ℓ → Fin M.s → ℤ_[ℓ]} (f : Finitary fun x m => e m x) (s : Finset ℕ) :
    moved R n v d Y (fun x => ∑ m ∈ s, e m x) ≤ ∑ m ∈ s, moved R n v d Y (e m) := by
  induction s using Finset.cons_induction with
  | empty => simp [moved, ← Pi.zero_def]
  | cons m s o i =>
    have := moved_sub R n v d Y (f.map (∑ i ∈ s.cons m o, · i)) (f.map (∑ i ∈ s, · i))
    exact (rampDist_triangle ..).trans ((add_le_add this.ge i).trans_eq (by simp only [Finset.sum_cons, Pi.sub_def (_ : Controls ℓ → _), add_sub_cancel_right]))

end

variable (T M) in
def shift (a : Controls ℓ → ℝ) (z ζ : Z) (x : Controls ℓ) : ℝ := a x * M.int M.f 0 (T.galois (ζ * z))

theorem realShift (f : Finitary a) (z) : RealShift (shift T M a z) := .mul f ((measurable_trace M T.galois).comp (measurable_mul_const z))

@[simp] theorem shift_zero (z) : shift T M 0 z = 0 := by ext; simp [shift]
theorem shift_real (ξ) : shift T M a (Z.real ξ) = shift T M a 1 := by ext; simp [shift, Box.map_real]

structure Family (T : Tower D Z) (c : Lead R) (M : Coefs ℓ) where
  B : Frame M
  N : ℕ
  pos : 0 < N
  u : Controls ℓ → ℝ
  finitary : Finitary u
  le_one (x) : |u x| ≤ 1
  crosses : ∀ ε > 0, ∃ h > 0, ∀ᶠ n in atTop, ∀ t z, High n (Z.pos z) → ∀ p : Nat.Primes, M.Good p → ∀ k : ℕ,
    ∫ v, rampDist v (D.thick h (Z.pos z - t) (p, v)) (T.box c B N n 0 t z) (T.box c B N n 0 t (z * T.θ (p, v) ^ k)) ∂placesOver D p ≤ ε

namespace Family
variable (F : Family T c M)

abbrev X (n : ℕ) (t : ℝ) (z : Z) : L.SubspaceFlag := T.box c F.B F.N n 0 t z

abbrev A (β : ℝ) (n : ℕ) (t : ℝ) (z : Z) : L.SubspaceFlag := T.box c F.B F.N n (shift T M (F.u · / exp (β * Z.pos z)) z) t z

theorem real (a : ℝ) (z) : RealShift (shift T M (F.u · / a) z) := realShift (F.finitary.map (· / a)) z

def elt (β : ℝ) (n : ℕ) (z : Z) (x : Controls ℓ) : Fin M.s → ℤ_[ℓ] := _root_.round (ℓ ^ n * F.u x / exp (β * Z.pos z)) • translate M T.galois z

theorem elt_finitary (β n z) : Finitary (F.elt β n z) := F.finitary.of_factors fun _ _ e => by simp [elt, e]

theorem ample : ∀ᶠ ξ in atTop, F.N + M.slack ≤ level ξ := tendsto_level.eventually_ge_atTop _

variable [Averaging L]

theorem on_box (l : F.N + M.slack ≤ n) {δ S} (h : RealShift δ) (t z) (d : ∀ ζ, DependsOn (δ ζ) S) :
    (T.box c F.B F.N n δ t z).In (On (R.site '' (block 0 M.s 0 n ∪ .inr '' S)) ·) :=
  T.on_avg (T.marked_main c F.B F.pos l h) t z fun ζ => (c.on_mark _ _ _ (dependsOn_map (d ζ) _)).smul (isLat_class _) _

theorem exists_shift (l : F.N + M.slack ≤ n) (f : Finitary e) : ∃ δ, RealShift δ ∧ ∀ t z, R.gate (push 0 n e) • F.X n t z = T.box c F.B F.N n δ t z := by
  refine ⟨fun ζ x => (residue n (M.form 0 (T.galois ζ)) ⬝ᵥ residue n (e x)).val / (ℓ ^ n : ℕ), .of_finitary (fun x => ?_) (f.of_factors fun _ _ e => by simp [e]),
    fun t z => (T.push_box c F.B F.pos l .zero f t z).trans ?_⟩
  · exact ((continuous_of_discreteTopology (f := fun b => ((b ⬝ᵥ residue n (e x)).val / (ℓ ^ n : ℕ) : ℝ))).comp
      ((M.continuous_residue_form n 0).comp T.galois.continuous)).measurable
  simp only [residue_dot, fracPow_apply, ZMod.toAddCircle_apply, Pi.zero_apply, QuotientAddGroup.mk_zero, zero_add]; rfl

theorem A_mul (l : F.B.a ≤ n) {u : Z} (m : T.galois u ∈ M.level n) (t ξ) : F.A β n t (Z.real ξ * u) = F.A β n t (Z.real (ξ + Z.pos u)) := by
  simp only [A, Tower.box, Frobenius.avg, Z.pos_mul, Z.pos_real, Tower.main, Tower.natural, shift, inv_mul_cancel_right]
  congr! 3 with ω
  · rw [Frame.strength, Frame.strength]; congr 1; simp [Box.map_real, ← mul_assoc, Subgroup.mul_mem_cancel_right _ (inv_mem (M.antitone_level l m))]; grind
  · exact c.mark_congr (by simpa [Box.map_real] using M.residue_form_mul (inv_mem m) 0 _)

variable (S : M.RecurrenceHypothesis r β Q)
include S

theorem near_push : ∃ K ≥ 0, ∀ᶠ ξ in atTop, ∀ n ≥ F.N + M.slack, ∀ t z, Z.pos z = ξ → ∀ {a a' : Controls ℓ → ℝ} {w : Controls ℓ → ℤ} {η : ℝ},
    Finitary a → Finitary a' → Finitary w → (∀ x, |a x + w x / ℓ ^ n - a' x| * exp (β * ξ) ≤ η) →
      d2 (R.gate (push 0 n (w · • translate M T.galois z)) • T.box c F.B F.N n (shift T M a z) t z) (T.box c F.B F.N n (shift T M a' z) t z) ≤
        K * η ^ (3⁻¹ : ℝ) := by
  have := F.B.top_pos; have := c.C_pos
  refine ⟨8 * F.B.top * (c.C * (ℓ ^ F.N * (exp |β| * r)) ^ (3⁻¹ : ℝ)), by positivity,
    (ae_small S T.toFrobenius).mono fun ξ small n l t z pos a a' w η f f' g h => ?_⟩
  have p : 0 ≤ η := le_trans (by positivity) (h 0)
  refine (T.d2_push_box_le c F.B F.pos l (realShift f z) (realShift f' z) (g.map (· • translate M T.galois z)) t z (η := (exp |β| * r) * η) (by positivity) ?_).trans_eq
    (by rw [← mul_assoc _ _ η, mul_rpow (by positivity) p]; ring)
  filter_upwards [small] with ω s ζ m x
  obtain ⟨e, s⟩ := s (by simpa only [ζ, T.pos_θ_mul_inv, pos] using m)
  simp only [ζ, shift, dotProduct_smul, form_translate, inv_mul_cancel_right, e]
  rw [zsmul_eq_mul, ← Int.cast_mul, fracPow_intCast, ← AddCircle.coe_add, dist_eq_norm, ← AddCircle.coe_sub]
  refine QuotientAddGroup.norm_mk_le_norm.trans ?_
  grw [← h x, mul_comm (exp |β| * r), mul_assoc, ← s, ← abs_mul, norm_eq_abs]
  push_cast; ring_nf; rfl

theorem near_A (P : ℝ) (e : 0 < ε) : ∀ᶠ ξ in atTop, ∀ t z, Z.pos z = ξ + P →
    d2 (R.gate (push 0 (level ξ) (F.elt β (level ξ) z)) • F.X (level ξ) t z) (F.A β (level ξ) t z) ≤ ε := by
  obtain ⟨K, -, h⟩ := F.near_push S
  filter_upwards [(tendsto_atTop_add_const_right _ P tendsto_id).eventually h, F.ample,
    ((((tendsto_exp_div_pow_level ℓ β).mul_const (exp (β * P))).rpow_const (p := 3⁻¹) (by simp)).const_mul K).eventually_le_const (u := ε) (by simpa)] with ξ h l s t z pos
  have := hℓ.out.pos
  refine le_trans ?_ s
  rw [X, ← shift_zero (T := T) (M := M) z]
  refine h _ l t z pos (.const 0) (F.finitary.map (· / _)) (F.finitary.of_factors fun _ _ e => by simp [e]) fun x => ?_
  calc _ = |ℓ ^ level ξ * F.u x / exp (β * Z.pos z) - _root_.round (ℓ ^ level ξ * F.u x / exp (β * Z.pos z))| / |(ℓ : ℝ) ^ level ξ| * exp (β * (ξ + P)) := by
        rw [← abs_div, abs_sub_comm]; congr 2; rw [Pi.zero_apply, zero_add]; field_simp
    _ ≤ _ := by grw [(abs_sub_round _).trans (half_le_self zero_le_one), abs_of_pos (by positivity), mul_add, exp_add]; apply le_of_eq; ring

theorem continuous_A (e : 0 < ε) : ∃ δ > 0, ∃ ξ₀, ∀ n ≥ F.N + M.slack, ∀ t, ∀ ξ ≥ ξ₀, ∀ ξ' ≥ ξ₀, dist ξ ξ' < δ → d2 (F.A β n t (Z.real ξ)) (F.A β n t (Z.real ξ')) ≤ ε := by
  obtain ⟨K, -, h⟩ := F.near_push S
  obtain ⟨C, -, lip⟩ := T.lipschitz_avg
  obtain ⟨δ, d, small⟩ := Metric.eventually_nhds_iff.1 ((Continuous.tendsto' (f := fun x => 20 * F.B.top * x + K * |exp (β * x) - 1| ^ (3⁻¹ : ℝ))
    (by fun_prop (disch := simp)) 0 0 (by simp)).eventually_le_const (half_pos e))
  obtain ⟨ξ₀, h⟩ := eventually_atTop.1 (h.and (((tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.atBot_div_const four_pos)).const_mul
    (4 * F.B.top * C)).eventually_le_const (u := ε / 2) (by simpa)))
  refine ⟨δ, d, ξ₀, fun n l t ξ k ξ' k' near => ?_⟩
  wlog le : ξ ≤ ξ' generalizing ξ ξ'
  · exact (d2_comm ..).trans_le (this _ k' _ k (dist_comm ξ _ ▸ near) (le_of_not_ge le))
  obtain ⟨x, p, rfl⟩ := exists_nonneg_add_of_le le
  have a := lip _ F.B.top 0 {0, 1 / 2} (T.marked_main c F.B F.pos l (F.real (exp (β * ξ)) 1)) (fun ζ => (T.norm_main_le ..).trans (F.B.strength_le ..)) (by simp)
    (fun ζ x p k => by
      rw [Tower.main, F.B.strength_mul _ (by rw [Box.map_real]; exact one_mem _) (by clear * - k p; simp [Z.pos_mul] at k ⊢; grind)]
      simp [Tower.main, Tower.natural, shift, Box.map_real]) t (Z.real ξ) x p
  have b := (h _ k').1 n l t _ (Z.pos_real _) (η := |exp (β * x) - 1|) (F.finitary.map (· / exp (β * ξ))) (F.finitary.map (· / exp (β * (ξ + x)))) (.const 0) fun y => by
    grw [← mul_one |exp (β * x) - 1|, ← abs_exp (β * (ξ + x)), ← abs_mul, abs_exp]
    exact le_of_eq_of_le (by rw [← abs_mul, mul_add, exp_add, Int.cast_zero, zero_div]; congr 1; field_simp; ring) (mul_le_mul_of_nonneg_left (F.le_one y) (abs_nonneg _))
  have s := @small x (by simpa using near)
  have s' := (h _ k).2
  grw [T.total_main_le c F.B F.pos l (F.real ..), ← Z.real_add, Finset.card_pair (by simp)] at a
  simp only [A, shift_real, Z.pos_real, zero_smul, ← Pi.zero_def, push_zero, map_one, one_smul, Function.comp, add_zero, Nat.cast_ofNat] at a b s' ⊢
  exact (d2_triangle _ _ _).trans ((add_le_add a b).trans (by linarith))

end Family
end GaussianFoundations.SlidingFunctions.RecurrentFamily

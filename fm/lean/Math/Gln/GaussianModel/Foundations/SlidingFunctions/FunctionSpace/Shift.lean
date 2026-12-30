import Gln.GaussianModel.Foundations.SlidingFunctions.FunctionSpace.Constructions
import Gln.GaussianModel.Foundations.SlidingFunctions.Averages.Basic
import Gln.GaussianModel.Foundations.SlidingFunctions.Digits.Styles
import Gln.GaussianModel.Foundations.SlidingFunctions.Levels.Defs

noncomputable section
namespace GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real Matrix
variable {L : Lin} [World L] {ℓ : ℕ} [Fact ℓ.Prime] {R : Digits L ℓ} [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow}
  (T : Tower D Z) (c : Lead R) {M : Coefs ℓ} {N n : ℕ} {x : Fin M.s → ℤ_[ℓ]}

namespace Space

theorem ae_small (h : M.IsIntegral x) : ∃ (C : ℕ) (P : ℝ), ∀ᵐ ω ∂weights D, P ≤ log ω.1 → M.Small x (T.galois (T.θ ω)) (ω.1 ^ C) := by
  obtain ⟨C, h⟩ := h
  obtain ⟨P, g⟩ := eventually_atTop.1 (M.unramified.and (eventually_ne_atTop ℓ))
  refine ⟨C, P, ae_weights.2 fun p => (T.isFrobenius p).mono fun v ⟨σ, f, i⟩ l => ?_⟩
  obtain ⟨u, n⟩ := g p (mod_cast l.trans (log_le_self (by simp)))
  have : M.act (T.galois (T.θ (p, v))) = M.act σ := by rw [← mul_one (M.act σ), ← u p.2 _ i, ← map_mul, mul_inv_cancel_left]
  unfold Coefs.Small Coefs.int Coefs.form
  rw [this]; exact h p σ ⟨p.2, n, u p.2⟩ f

variable [Averaging L]

theorem exists_push (h : M.IsIntegral x) (p : 0 < N) (n : ℕ) (W : ℝ) {ε : ℝ} (e : 0 < ε) : ∀ᶠ z in comap Z.pos atTop, ∃ k ≥ n, High k (Z.pos z) ∧
    ∀ (A A' : Style M Z) (u : Controls ℓ → ℝ), (∀ ζ, A.strength ζ ≠ 0 → |Z.pos ζ| ≤ W) → Finitary u →
      A.Shifted A' (fun i ζ y => u y * M.int x i (T.galois (ζ * z))) →
        ∃ γ, ∀ t, d2 (T.narrow c N k A' t z) (R.gate γ • T.narrow c N k A t z) ≤ T.total A.strength z * ε := by
  obtain ⟨C, P, small⟩ := ae_small T h
  obtain ⟨η, q, near⟩ := c.exists_d2_mark_le N e
  have o : (1 : ℝ) < ℓ := mod_cast (Fact.out : ℓ.Prime).one_lt
  have : ∀ᶠ j : ℕ in atTop, n + (N + M.slack) ≤ j ^ 2 ∧ P + W ≤ j ∧ exp (C * (j + 1 + W)) / ℓ ^ j ^ 2 ≤ η := by
    filter_upwards [eventually_ge_atTop (n + (N + M.slack)), eventually_cast_ge (P + W), eventually_cast_ge ((C + 1) / log ℓ),
      eventually_cast_ge (C * (1 + W) - log η)] with j a b c d
    refine ⟨by nlinarith, b, ?_⟩
    rw [← log_le_log_iff (by positivity) q, log_div (by positivity) (by positivity), log_exp, log_pow, Nat.cast_pow]
    nlinarith [(div_le_iff₀ (log_pos o)).1 c, j.cast_nonneg (α := ℝ)]
  filter_upwards [((tendsto_nat_floor_atTop.eventually this).and (eventually_ge_atTop 0)).comap Z.pos] with z ⟨⟨l, a, b⟩, z0⟩
  refine ⟨⌊Z.pos z⌋₊ ^ 2, by omega, le_trans ?_ (Nat.floor_le z0), fun A A' u w f s => ?_⟩
  · rw [one_div, rpow_inv_le_iff_of_pos (by simp) (by simp) (by simp)]
    exact_mod_cast (Nat.le_self_pow two_ne_zero _).trans (pow_mul ⌊Z.pos z⌋₊ 2 2).ge
  generalize ⌊Z.pos z⌋₊ ^ 2 = k at *
  have m (A : Style M Z) : Marked (A.marks c N k T.galois) := let ⟨_, _, h⟩ := A.exists_isMarking c p (by omega) (map_continuous T.galois); h.marked
  let v (a : ℝ) := (⌊a * ℓ ^ k⌋ : ℤ_[ℓ]) • (M.act (T.galois z) *ᵥ x)
  refine ⟨SlidingFunctions.push 0 k fun y => v (u y), fun t => ?_⟩
  rw [Tower.narrow, Tower.narrow, ← T.avg_aut (m A), ← T.total_mul_const]
  refine (T.d2_avg_le (m A') ((m A).aut _) t z).trans (integral_mono_of_nonneg (.of_forall fun _ => d2_nonneg ..)
    ((T.integrable_total A.narrow.confined z).mul_const ε) (small.mono fun ω small => ?_))
  simp only [Style.marks, s.1, s.2, aut_smul, c.push_mark (f.map v), d2_smul _ _ (A.nonneg _)]
  by_cases n : A.strength (T.θ ω * z⁻¹) = 0
  · simp [n]
  have w := abs_le.1 (T.pos_θ_mul_inv z ω ▸ w _ n)
  obtain ⟨i, size⟩ := small (by linarith [Nat.floor_le z0]) (A.type (T.θ ω * z⁻¹))
  refine mul_le_mul_of_nonneg_left (near (M.ample p (by omega) ..) (A'.finitary_shift _)
    (((A.finitary_shift (T.θ ω * z⁻¹)).pair f).of_factors fun _ _ e => by simp_all only [Prod.mk.injEq]) fun y => ?_) (A.nonneg _)
  have : M.form (A.type (T.θ ω * z⁻¹)) (T.galois (T.θ ω * z⁻¹)) ⬝ᵥ v (u y) =
      (⌊u y * ℓ ^ k⌋ * M.int x (A.type (T.θ ω * z⁻¹)) (T.galois (T.θ ω)) : ℤ) := by
    rw [Int.cast_mul, ← i, dotProduct_smul, dotProduct_mulVec, Coefs.form, vecMul_vecMul, ← map_mul, ← map_mul, inv_mul_cancel_right]; rfl
  rw [this, s.3, dist_add_left, fracPow_intCast, inv_mul_cancel_right, dist_eq_norm, ← AddCircle.coe_sub, Int.cast_mul]
  generalize (M.int .. : ℝ) = r at size
  grw [QuotientAddGroup.norm_mk_le_norm, ← b, show u y * r - ⌊u y * ℓ ^ k⌋ * r / ℓ ^ k = Int.fract (u y * ℓ ^ k) * r / ℓ ^ k by
    rw [Int.fract]; field_simp, norm_eq_abs, abs_div, abs_mul, size, Int.abs_fract, Int.fract_lt_one, one_mul, abs_of_pos (by positivity)]
  gcongr
  refine le_exp_of_log_le ?_
  rw [log_pow]; gcongr; linarith [Nat.lt_floor_add_one (Z.pos z)]

end Space

theorem Tower.push_integral [Averaging L] [Ladder T c M] (B : ℝ) (h : M.IsIntegral x) : ∃ ε, Tiny ε ∧ ∀ᶠ n in atTop, ∀ N > 0, 10 * N ≤ n →
    ∀ᶠ z in comap Z.pos atTop, ∀ (A A' : Style M Z) (u : Controls ℓ → ℝ) (t), A.Fits B n → Finitary u →
      A.Shifted A' (fun i ζ y => u y * M.int x i (T.galois (ζ * z))) → |‖T.narrow c N n A' t z‖ ^ 2 - ‖T.narrow c N n A t z‖ ^ 2| ≤ ε n := by
  obtain ⟨ε, _, ladder⟩ := Ladder.norm (T := T) (c := c) (M := M) B
  obtain ⟨η, _, pos⟩ := exists_tiny (P := fun _ _ => True) (by simp)
  refine ⟨fun n => 2 * ε n + η n, by tiny, ?_⟩
  filter_upwards [ladder, pos, M.eventually_slack] with n ladder ⟨pos, _⟩ slack N p l
  let Λ := B * (8 * (n : ℝ) ^ (1 / 20 : ℝ) + 4)
  filter_upwards [Space.exists_push T c h p n (n ^ (1 / 20 : ℝ)) (ε := η n / (2 * Λ ^ 2 + 1)) (by positivity)] with z ⟨k, nk, high, push⟩ A A' u t f fin s
  obtain ⟨γ, d⟩ := push A A' u @f.near fin s
  have tot {A : Style M Z} (f : A.Fits B n) : T.total A.strength z ≤ Λ :=
    T.total_le (fun ζ => (abs_of_nonneg (A.nonneg ζ)).trans_le (f.le ζ)) (by positivity) @f.near z
  have bd {A : Style M Z} (f : A.Fits B n) : ‖T.narrow c N k A t z‖ ≤ Λ :=
    let ⟨_, _, m⟩ := A.exists_isMarking c p ((slack N l).trans nk) (map_continuous T.galois)
    (T.norm_avg_le m.marked t z).trans ((T.total_mono m.marked.norm A.narrow.confined (A.norm_marks_le c N k _) z).trans (tot f))
  have : 0 ≤ Λ := (bd f).trans' (by simp)
  have : |‖T.narrow c N k A' t z‖ ^ 2 - ‖T.narrow c N k A t z‖ ^ 2| ≤ η n := by
    have d := (Flag.abs_norm_sub_le ..).trans (d t)
    rw [norm_aut] at d
    grw [sq_sub_sq, abs_mul, d, tot f, abs_of_nonneg (add_nonneg (by simp) (by simp)), bd f, bd (s.fits f)]
    field_simp; linarith
  have a := ladder N p l k nk A f t z high
  have b := ladder N p l k nk A' (s.fits f) t z high
  rw [abs_le] at *
  constructor <;> linarith

end GaussianFoundations.SlidingFunctions

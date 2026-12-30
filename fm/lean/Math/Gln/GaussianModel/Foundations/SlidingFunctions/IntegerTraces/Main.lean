import Gln.GaussianModel.Foundations.SlidingFunctions.IntegerTraces.Shift
import Gln.GaussianModel.Foundations.SlidingFunctions.IntegerTraces.Consequences
import Gln.GaussianModel.Foundations.SlidingFunctions.Digits.Scrambling.Main

namespace GaussianFoundations.SlidingFunctions
open GaussianFoundations.Motives Filter Matrix
open Integers (most_iff prime_pos)
open scoped Traces
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (T : Tower D Z) {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
  {M : Coefs ℓ} {k : IntermediateField ℚ Qbar} [NumberField k] {S : System k ℓ}

theorem Traces.exists_residue (n : ℕ) (a : ℤ_[ℓ]) : ∃ m : ℤ, |(m : ℝ)| = ℓ ^ n * ‖fracPow n a‖ ∧ ‖(a - m : ℚ_[ℓ])‖ ≤ ((ℓ : ℝ) ^ n)⁻¹ := by
  have := hℓ.1.pos
  refine ⟨(a.toZModPow n).val - ℓ ^ n * round ((a.toZModPow n).val / ℓ ^ n : ℝ), ?_, ?_⟩
  · rw [fracPow_apply, ZMod.toAddCircle_apply, UnitAddCircle.norm_eq]
    generalize ZMod.val _ = m
    conv_rhs => rw [← abs_of_pos (by positivity : (0 : ℝ) < ℓ ^ n), ← abs_mul]
    push_cast; rw [mul_sub, mul_div_cancel₀ _ (by positivity)]
  · rw [← PadicInt.coe_intCast, ← PadicInt.coe_sub, ← PadicInt.norm_def]
    refine ((PadicInt.norm_le_pow_iff_mem_span_pow _ n).2 ?_).trans_eq (by simp)
    simp [← PadicInt.ker_toZModPow, show (ℓ : ZMod (ℓ ^ n)) ^ n = 0 from mod_cast ZMod.natCast_self (ℓ ^ n)]

variable [Traces.Inputs]

theorem Tower.mostlyIntegral (o : M.IsModuleOfSystem S) (t : M.t = 0) : T.MostlyIntegral M := by
  obtain ⟨β, s⟩ := S.small
  obtain ⟨C, -, h⟩ := Traces.most_small T s
  refine (Traces.exists_le_pow C β).imp fun n c => most_iff.2 <| (most_iff.1 h).mono fun ω ⟨a, e, l⟩ i => ?_
  obtain rfl : i = 0 := Fin.ext (by have := i.2; simp only [Fin.val_zero]; omega)
  have e : M.form 0 (T.galois (T.θ ω)) ⬝ᵥ M.f = a := PadicInt.ext (by rw [o, e, PadicInt.coe_intCast])
  simpa [Coefs.int, e] using l.trans (c _ ω.1.2)

variable [Averaging L] [Values T]

theorem Traces.approximable {R : Digits L ℓ} (c : Lead R) (B : Frame M) [WeakBox T c B] {p : Nat.Primes} {σ β} (o : M.IsModuleOfSystem S) (h : SmallTraces S.ρ β)
    (g : S.Good p) (f : IsFrobMod p σ) : Approximable (fun j => S.f (σ ^ j)) ((p : ℝ) ^ β) := by
  obtain ⟨A, scramble⟩ := Scrambling.rational (c := c)
  have ℓ1 : (1 : ℝ) < ℓ := mod_cast hℓ.1.one_lt
  refine ⟨ℓ ^ (A + 3), one_le_pow₀ ℓ1.le, fun W w => ?_⟩
  obtain ⟨K, l, big⟩ := ((eventually_ge_atTop 10).and ((tendsto_pow_atTop_atTop_of_one_lt ℓ1).eventually_ge_atTop W)).exists
  filter_upwards [scramble (8 * B.top) (1 / 4) (by simp), exists_pairing T c B o h g f l, eventually_gt_atTop M.slack] with N scramble pairing s j
  obtain ⟨Λ, τ, i, holds⟩ := pairing j
  have V0 : 0 < ((p : ℝ) ^ β) ^ j := pow_pos (Real.rpow_pos_of_pos (prime_pos p) β) j
  rw [← o]
  generalize ((p : ℝ) ^ β) ^ j = V, M.form 0 (σ ^ j) ⬝ᵥ M.f = a at V0 holds
  have x0 : 0 < ℓ ^ (K * N) / ((ℓ ^ N) ^ 2 * V) := by positivity
  obtain ⟨q, q0, le, near⟩ : ∃ q : ℕ, 0 < q ∧ q ≤ ℓ ^ (A * N) ∧ ‖q • fracPow (K * N) a‖ ≤ ℓ ^ (A * N + 1) / (ℓ ^ (K * N) / ((ℓ ^ N) ^ 2 * V)) := by
    generalize ℓ ^ (K * N) / ((ℓ ^ N) ^ 2 * V) = x at x0 holds
    rcases le_total x 1 with x1 | x1
    · refine ⟨1, one_pos, Nat.one_le_pow _ _ hℓ.1.pos, le_trans ?_ ((one_le_div x0).2 (x1.trans (one_le_pow₀ ℓ1.le)))⟩
      exact (AddCircle.norm_le_half_period 1 one_ne_zero).trans (by norm_num)
    obtain ⟨J, lo, hi⟩ := exists_nat_pow_near x1 ℓ1
    have v := (M.ample (N := N) (n := K * N) (by omega) (by nlinarith) 0 τ).isVariable (r := 0) (δ := 0) ⟨∅, fun _ _ _ => rfl⟩
    obtain ⟨q, q0, le, near⟩ := scramble _ J i (by simpa using v)
      fun U e => holds U.u ⟨U.digits, fun _ _ h => (U.u_eq ..).2 h⟩ fun y => le_trans (mod_cast e ▸ (U.u_lt y).le) lo
    exact ⟨q, q0, le, by rw [le_div_iff₀ x0]; grw [near, hi]; exact le_of_eq (by field_simp; ring)⟩
  obtain ⟨m, e, r⟩ := exists_residue (K * N) (q • a)
  refine ⟨q, m, q0, ?_, ?_, le_trans (by simpa using r) (by rw [pow_mul]; gcongr : ((ℓ : ℝ) ^ (K * N))⁻¹ ≤ _)⟩
  · rw [← pow_mul]; exact_mod_cast le.trans (Nat.pow_le_pow_right hℓ.1.pos (by nlinarith))
  · grw [e, map_nsmul, near, pow_le_pow_right₀ ℓ1.le (by omega : A * N + 1 ≤ A * N + N)]
    exact le_of_eq (by field_simp; ring)

variable (h : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (M : Coefs ℓ), M.t = 0 → T.MostlyIntegral M → ∃ (R : Digits L ℓ) (c : Lead R) (B : Frame M), WeakBox T c B)
include h

theorem Tower.integerTraces : IntegerTraces := Traces.Congruences.integerTraces @fun _ _ ℓ _ _ p _ _ r g f s =>
  let ⟨M, o, t⟩ := Systems.Links.exists_coefs r
  let ⟨_, c, B, _⟩ := h ℓ M t (T.mostlyIntegral o t)
  Traces.approximable T c B (p := ⟨p, g.prime⟩) o s g f

theorem Tower.integerFacts : IntegerFacts := (T.integerTraces h).facts

end GaussianFoundations.SlidingFunctions

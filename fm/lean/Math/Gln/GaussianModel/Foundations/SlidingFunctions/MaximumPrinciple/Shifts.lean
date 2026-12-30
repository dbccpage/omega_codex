import Gln.GaussianModel.Foundations.SlidingFunctions.MaximumPrinciple.GateDisplacement
import Gln.GaussianModel.Foundations.SlidingFunctions.Box.Basic
import Gln.GaussianModel.Foundations.SlidingFunctions.Digits.Scrambling.Defs

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Max
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real Matrix
open Integers (PrimePlace placesOver window HoldsForMostPlaces most)
variable {L : Lin} [World L] {ℓ N n : ℕ} [Fact ℓ.Prime] {R : Digits L ℓ} (c : Lead R)

theorem exists_escape [Scrambling c] (C : ℝ) : ∀ᶠ N in atTop, ∀ {Λ n s} {b : Fin s → ℤ_[ℓ]} {δ : Controls ℓ → ℝ} {S : Finset ℕ}, IsPairing C Λ →
    Ample N n b → DependsOn δ S → ∃ (u : Controls ℓ → ℝ) (S' : Finset ℕ), Disjoint S' S ∧ DependsOn u S' ∧ (∀ x, |u x| ≤ 1) ∧
      ∀ y : L.SubspaceFlag, y.In (Neutral ·) → d2 y (c.mark N n b fun x => ↑(δ x + u x)) ≤ err c N → Λ y < 1 / 2 := by
  obtain ⟨d, h⟩ := Scrambling.offsets (c := c) C (1 / 4) (by norm_num)
  filter_upwards [h, err_small c |C| (ε := 1 / 4) (by norm_num)] with N h small Λ n s b δ S pa am dδ
  obtain ⟨J, out, dis⟩ := exists_controls (ℓ := ℓ) (m := N) (Fin (ℓ ^ N)) (by simp) S
  choose K e using fun i : Fin d => Control.exists_digits (ℓ := ℓ) (J i).digits
  obtain ⟨i, lt⟩ := h (δ := fun x => ↑(δ x)) K pa (am.variesOn le_rfl fun _ _ _ => rfl) (.map ⟨S, dδ⟩ _)
    (fun i j k => by simpa [Function.onFun, e] using dis (Fin.val_injective.ne k))
    (fun i => (dependsOn_map dδ _).mono (e i ▸ (Finset.disjoint_coe.2 (out i)).subset_compl_left))
    fun i => (Nat.pow_right_injective (Fact.out : ℓ.Prime).two_le (by simpa [e] using (J i).card_eq)).le
  refine ⟨fun x => (K i).u x / (K i).U, _, e i ▸ out i, dependsOn_map (K i).dependsOn_u (· / (K i).U), fun x => ?_, fun y ne near => ?_⟩
  · rw [abs_div, abs_of_pos (K i).U_pos, div_le_one (K i).U_pos, Nat.abs_cast, Control.U]; exact_mod_cast ((K i).u_lt x).le
  · have : (fun x => (δ x : UnitAddCircle)) + (K i).offset = fun x => ↑(δ x + (K i).u x / (K i).U) := by
      ext x; simp [Control.offset, ZMod.toAddCircle_natCast, Control.U]
    have k := (pa.lipschitz ne (c.neutral_mark _ _ _ _)).trans (mul_le_mul (le_abs_self C) near (d2_nonneg _ _) (abs_nonneg C))
    rw [this] at lt; linarith

theorem tendsto_log_primes : Tendsto (fun p : Nat.Primes => log p) cofinite atTop :=
  tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (Nat.cofinite_eq_atTop ▸ Nat.Primes.coe_nat_injective.tendsto_cofinite))

theorem eventually_good (M : Coefs ℓ) : ∀ᶠ P in atTop, ∀ p : Nat.Primes, P ≤ log p → M.Good p := by
  obtain ⟨a, h⟩ := eventually_atTop.1 (M.unramified.and (eventually_ne_atTop ℓ))
  filter_upwards [eventually_ge_atTop (a : ℝ)] with P l p k
  have := h p (mod_cast l.trans (k.trans (log_le_self (Nat.cast_nonneg _))))
  exact ⟨p.2, this.2, this.1 p.2⟩

variable (ℓ) in
theorem pow_pos' (n : ℕ) : (0 : ℝ) < ℓ ^ n := pow_pos (mod_cast (Fact.out : ℓ.Prime).pos) n

variable (ℓ) in
theorem rounding_small (A : ℝ) {ε : ℝ} (p : 0 < ε) : ∀ᶠ k : ℕ in atTop, exp (A * k) / ℓ ^ k ^ 2 ≤ ε := by
  have l : 0 < log ℓ := log_pos (mod_cast (Fact.out : ℓ.Prime).one_lt)
  have t := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [(tendsto_exp_neg_atTop_nhds_zero.comp (t.atTop_mul_atTop₀ (tendsto_atTop_add_const_right _ (-A) (t.atTop_mul_const l)))).eventually_le_const p] with k h
  rw [← exp_log (pow_pos' ℓ _), ← exp_sub, log_pow]
  exact (exp_le_exp.2 (by push_cast; linarith)).trans h

theorem abs_floor_div_sub_le {q : ℝ} (p : 0 < q) (a : ℝ) : |⌊q * a⌋ / q - a| ≤ 1 / q := by
  rw [div_sub' p.ne', abs_div, abs_of_pos p, abs_sub_comm, Int.self_sub_floor, Int.abs_fract]; gcongr; exact (Int.fract_lt_one _).le

theorem eventually_high {P : ℝ} (p : 0 < P) (a : ℝ) : ∀ᶠ k : ℕ in atTop, High (k ^ 2) (k * P - a) := by
  have t := tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [(t.atTop_mul_atTop₀ (tendsto_atTop_add_const_right _ (-1) (t.atTop_mul_const p))).eventually_ge_atTop a] with k h
  have : ((k ^ 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ) = √k := by rw [Nat.cast_pow, ← rpow_natCast, ← rpow_mul k.cast_nonneg, sqrt_eq_rpow]; norm_num
  simp only [Function.comp, mul_add, ← mul_assoc, mul_self_sqrt k.cast_nonneg] at h
  rw [High, this]; linarith

variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (T : Tower D Z) {M : Coefs ℓ} {x : Fin M.s → ℤ_[ℓ]} {p : Nat.Primes}

theorem ae_frobenius (g : M.Good p) : ∀ᵐ v ∂placesOver D p, ∃ σ, IsFrobenius p σ ∧ M.act (T.galois (T.θ (p, v))) = M.act σ := by
  filter_upwards [T.isFrobenius p] with v ⟨σ, h, k⟩
  exact ⟨σ, h, by rw [← mul_inv_cancel_left σ (T.galois _), map_mul, g.unramified _ k, mul_one]⟩

theorem ae_small (h : M.IsIntegral x) : ∃ C : ℕ, ∀ᶠ p : Nat.Primes in cofinite, M.Good p ∧ ∀ᵐ v ∂placesOver D p, M.Small x (T.galois (T.θ (p, v))) (p ^ C) := by
  refine h.imp fun C h => ?_
  filter_upwards [tendsto_log_primes.eventually (eventually_good M)] with p g
  refine ⟨g p le_rfl, (ae_frobenius T (g p le_rfl)).mono fun v ⟨σ, f, e⟩ => ?_⟩
  unfold Coefs.Small Coefs.int Coefs.form
  rw [e]; exact h p σ (g p le_rfl) f

theorem most_int (h : M.IsIntegral x) : ∀ᶠ ω in most D, M.form 0 (T.galois (T.θ ω)) ⬝ᵥ x = M.int x 0 (T.galois (T.θ ω)) := by
  obtain ⟨C, h⟩ := ae_small T h
  refine .filter_mono Integers.most_le_likely (Integers.likely_iff.2 (tendsto_const_nhds.congr' (h.mono fun p h => ?_)))
  exact (ae_iff.1 (h.2.mono fun v k => (k 0).1)).symm

def vec (x : Fin M.s → ℤ_[ℓ]) (z : Z) : Fin M.s → ℤ_[ℓ] := M.act (T.galois z) *ᵥ x

variable {T} {ζ z : Z} {F : ℤ}

theorem fracPow_vec (h : M.form 0 (T.galois (ζ * z)) ⬝ᵥ x = F) (b : ℤ) : fracPow n (M.form 0 (T.galois ζ) ⬝ᵥ b • vec T x z) = ↑(b / ℓ ^ n * F : ℝ) := by
  rw [Coefs.form, map_mul, map_mul, ← vecMul_vecMul] at h
  rw [dotProduct_smul, vec, dotProduct_mulVec, Coefs.form, h, zsmul_eq_mul, ← Int.cast_mul, fracPow_intCast, Int.cast_mul, mul_div_right_comm]

theorem d2_push_le {b : Controls ℓ → ℤ} {σ : Controls ℓ → ℝ} (p : 0 < N) (l : N + M.slack ≤ n) (h : M.form 0 (T.galois (ζ * z)) ⬝ᵥ x = F) (fb : Finitary b)
    (fσ : Finitary σ) (e : ∀ u, |b u / ℓ ^ n * F - σ u| ≤ ((ℓ : ℝ) ^ N)⁻¹) :
    d2 (R.gate (push 0 n (b · • vec T x z)) • T.natural c M N n 0 0 ζ) (c.mark N n (M.form 0 (T.galois ζ)) fun u => ↑(σ u)) ≤ err c N := by
  rw [T.push_natural c (fb.map (· • vec T x z))]
  simp only [fracPow_vec h, Pi.zero_apply, AddCircle.coe_zero, zero_add]
  exact d2_mark_le_err c (E := ∅) (M.ample p l _ _) (fb.map fun b : ℤ => ((b / ℓ ^ n * F : ℝ) : UnitAddCircle)) fσ (by simp) fun u _ => ⟨_, rfl, e u⟩

end GaussianFoundations.SlidingFunctions.Max

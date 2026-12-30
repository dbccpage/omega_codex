import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.DivisionTower.Defs
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Curves.Radius
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Prime

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Curves
open ShtukaTheory hiding Qbar
open ShtukaTheory.Abelian

open Radius PowerSeries Filter in
theorem finiteRadius {ℓ g : ℕ} [Fact ℓ.Prime] {Y : Family ℓ g} {P : Patch Y} (S : Standard' P)
    (unit : ∃ u, ∀ x, P.In x → P.ev x (u * P.δ.coeff 0) = 1)
    (generic : ∀ x, P.In x → (P.tower x).Generic P.d (P.δ.map (P.ev x))) : P.FiniteRadius := by
  choose G H eq using S.parameter
  obtain ⟨u, hu⟩ := unit
  have all (Q : MvPolynomial (Fin (P.r + 1)) _) := (eventually_all_finset Q.support).2 fun d _ => eventually_le P (Q.coeff d)
  obtain ⟨k, hG, hH, hδ, hℓ⟩ := ((eventually_all.2 fun i => all (G i)).and <|
    (eventually_all.2 fun i => eventually_all.2 fun a => eventually_all.2 fun b => all (H i a b)).and <|
    ((eventually_all_finset P.δ.support).2 fun m _ => eventually_le P (u * P.δ.coeff m)).and
      (eventually_le P (.C (ℓ : ℚ)⁻¹))).exists
  refine ⟨2 * k, fun x hx n v hv f hf => ?_⟩
  have gen := generic x hx
  set B := Real.exp (k * cost P k x v) with eB
  have B1 : 1 ≤ B := Real.one_le_exp (mul_nonneg k.cast_nonneg (cost_radiusTerm_nonneg P k x v))
  have B0 : 0 < B := Real.exp_pos _
  have ε1 : B⁻¹ ≤ 1 := inv_le_one_of_one_le₀ B1
  have o : Ok v.abs (B⁻¹ * B⁻¹) := ⟨AlgebraicPrime.isNonarchimedean hv, by positivity⟩
  have ρB : B⁻¹ * B⁻¹ * B = B⁻¹ := by field_simp
  have hy (K : ℕ) : ∀ i, InitialTermsLe v.abs (B⁻¹ * B⁻¹) K B⁻¹ ((P.tower x).taylor ((P.tower x).y i)) := by
    induction K with
    | zero => intro i m h; omega
    | succ K ih =>
      intro i m hm
      have one (i) := (ih i).mono ε1
      have e := congrArg (P.tower x).taylor (eq i x hx)
      simp only [map_add, map_sum, map_mul, taylor_eval₂, gen.taylor_t] at e
      refine le_of_le_of_eq ?_ ρB
      rw [e]
      refine o.add (o.le_mul_succ B0.le (by simp) (fun m _ => ?_)
          (o.le_eval₂ _ _ B0.le one fun d hd => hG i d hd x v hv) m hm)
        (o.sum (by positivity) fun a _ => o.sum (by positivity) fun b _ => o.le_mul_succ B0.le (by simp [gen.origin])
          (o.le_mul_both (by positivity) (gen.origin a) (gen.origin b) (ih a) (ih b))
          (o.le_eval₂ _ _ B0.le one fun d hd => hH i a b d hd x v hv) m hm)
      rw [nm, coeff_X]
      split_ifs with h <;> simp [h, o.pos.le]
  have low : ∀ f ∈ (P.tower x).level 0, (P.tower x).taylor f ∈ o.bounded := fun f hf => by
    rw [gen.level_zero] at hf
    induction hf using Algebra.adjoin_induction with
    | mem _ h => obtain ⟨i, rfl⟩ := h; exact ⟨_, fun m => hy _ i m m.lt_succ_self⟩
    | algebraMap a => simpa using o.C_mem a
    | add _ _ _ _ a b => simpa using add_mem a b
    | mul _ _ _ _ a b => simpa using mul_mem a b
  have inv : ∃ w ∈ o.bounded, w * (P.δ.map (P.ev x) : Polynomial Qbar) = 1 := by
    let D : Qbar⟦X⟧ := C (P.ev x u) * (P.δ.map (P.ev x) : Polynomial Qbar)
    have co (m : ℕ) : coeff m D = P.ev x (u * P.δ.coeff m) := by
      rw [coeff_C_mul, Polynomial.coeff_coe, Polynomial.coeff_map, map_mul]
    have D0 : constantCoeff D = 1 := by rw [← coeff_zero_eq_constantCoeff_apply, co, hu x hx]
    have e := D.mul_inv_cancel (D0 ▸ one_ne_zero)
    refine ⟨D⁻¹ * C (P.ev x u), mul_mem ⟨1, o.inv D0 (fun m => ?_) e⟩ (o.C_mem _), by rw [mul_assoc, mul_comm]; exact e⟩
    by_cases m0 : m = 0
    · simp [m0, nm, D0]
    rw [nm, co]
    by_cases h : m ∈ P.δ.support
    · refine (mul_le_mul (hδ m h x v hv) (pow_le_of_le_one o.pos.le (by nlinarith [inv_pos.2 B0]) m0)
        (by positivity) B0.le).trans ?_
      rw [mul_comm]; exact ρB.trans_le ε1
    · simp [Polynomial.notMem_support_iff.1 h]
  obtain ⟨M, hM⟩ := bounded_level gen o low inv hf
  have ℓ0 : 0 < v.abs ℓ := v.abs.pos (Nat.cast_ne_zero.2 (NeZero.ne ℓ))
  have le : B⁻¹ ≤ v.abs ℓ := inv_le_of_inv_le₀ ℓ0 (by simpa [Patch.ev] using hℓ x v hv)
  refine ⟨M, fun m => ?_⟩
  rw [← mul_inv_le_iff₀ (Real.exp_pos _), Real.exp_nat_mul, ← inv_pow]
  refine le_trans ?_ (hM m)
  rw [nm, Nat.cast_pow, map_pow]
  gcongr
  calc _ ≤ (B ^ (2 * (n + 1)))⁻¹ := by
        refine inv_anti₀ (by positivity) ?_
        rw [eB, ← Real.exp_nat_mul, Real.exp_le_exp]
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (cost_radiusTerm_mono P (by omega : k ≤ 2 * k) x v) (by positivity))
        push_cast; ring
    _ = B⁻¹ * B⁻¹ * (B⁻¹ ^ n * B⁻¹ ^ n) := by rw [← inv_pow]; generalize B⁻¹ = ε; ring
    _ ≤ _ := by gcongr

theorem lSpan (ℓ g : ℕ) [Fact ℓ.Prime] : TaylorCoefficientsBoundedLargePrimes ℓ g := by
  intro X P S unit generic
  obtain ⟨C, hC⟩ := finiteRadius S unit generic
  refine ⟨C + 1, fun p v x j le good f hf => ?_⟩
  have hv := good.prime
  obtain ⟨w, rfl, rfl⟩ := hv.exists_algebraicPrime
  obtain ⟨M, hM⟩ := hC x good.mem j w hv.prime f hf
  have h0 : localHeight (P.coord x) w = 0 := by simp [localHeight, good.integral]
  have big : ¬ w.p ≤ C := by omega
  simp only [h0, big, ite_false, add_zero, mul_zero, Real.exp_zero, mul_one] at hM
  have p1 : (1 : ℝ) < w.p := by exact_mod_cast hv.prime.one_lt
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt M p1
  refine ⟨(w.p : Qbar) ^ k, pow_ne_zero _ (Nat.cast_ne_zero.2 hv.prime.ne_zero),
    (Tower.mem_model hv.ultra).2 ⟨Subalgebra.smul_mem _ hf _, fun n => ?_⟩⟩
  rw [map_smul, map_smul, smul_eq_mul, map_mul, map_pow, hv.apply_eq, inv_pow, inv_mul_le_iff₀ (by positivity), mul_one]
  exact (hM n).trans hk.le

end AbelianMotives.ClassicalResults₂.Curves

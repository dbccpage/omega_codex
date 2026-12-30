import Gln.GaussianModel.RankTwo.Points.Grid.ExplicitRing
import Mathlib.FieldTheory.Finite.Basic

namespace RankTwoForms.Points.Grid
open Polynomial Algebra

variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A] {S : Subalgebra R A} {p l m e y : ℕ} {t u x z θ : A}

theorem exists_adjoin_nilpotent (n : θ ^ e = 0) (h : p * θ ∈ S) : ∃ S' ≥ S, θ ∈ S' ∧ ∀ f ∈ S', p ^ e * f ∈ S := by
  refine ⟨(adjoin S {θ}).restrictScalars R, fun f m => (adjoin S {θ}).algebraMap_mem ⟨f, m⟩, self_mem_adjoin_singleton S θ, fun f m => ?_⟩
  obtain ⟨q, rfl⟩ := adjoin_mem_exists_aeval S θ m
  rw [aeval_eq_sum_range, Finset.mul_sum]; refine sum_mem fun i _ => ?_
  obtain l | l := le_total e i
  · simp [pow_eq_zero_of_le l n]
  obtain ⟨k, rfl⟩ := exists_add_of_le l
  convert mul_mem (mul_mem (q.coeff i).2 (pow_mem h i)) (pow_mem (natCast_mem S p) k) using 1
  rw [Subalgebra.smul_def, smul_eq_mul]; ring

variable (R y) in
theorem exists_frobenius (prime : p.Prime) (h : ∃ k, l = p ^ k) (u : A) : ∃ h ∈ below R u (l + 1), (u - y) ^ l = u ^ l - y + p * h := by
  have := Fact.mk prime
  obtain ⟨q, e⟩ : C (p : ℤ) ∣ (X - (y : ℤ[X])) ^ l - (X ^ l - (y : ℤ[X])) := (C_dvd_iff_dvd_coeff ..).2 fun i => by
    have : ((X - (y : ℤ[X])) ^ l - (X ^ l - (y : ℤ[X]))).map (Int.castRingHom (ZMod p)) = 0 := by
      obtain ⟨k, rfl⟩ := h
      have : (y : (ZMod p)[X]) ^ p ^ k = y := by rw [← map_natCast C, ← map_pow, ZMod.pow_card_pow]
      simp [sub_pow_char_pow, this]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd ..).1 ((coeff_map ..).symm.trans (congrArg (coeff · i) this))
  refine ⟨aeval u (q.map (algebraMap ℤ R)), aeval_mem_below (degree_map_le.trans_lt (degree_le_natDegree.trans_lt (mod_cast Nat.lt_succ_of_le ?_))), ?_⟩
  · rw [← natDegree_C_mul (a := (p : ℤ)) (mod_cast prime.ne_zero), ← e]; compute_degree
  · rw [aeval_map_algebraMap]; simpa [sub_eq_iff_eq_add'] using congrArg (aeval u) e

theorem mul_mem_of_mem_ring [Module.Finite R A] (prime : p.Prime) (hl : ∃ k, l = p ^ k) (hm : ∃ k, m = p ^ k) (n : (u - y) ^ (l * e) = 0)
    (unit : IsUnit (u ^ l - x ^ m)) (ht : t * (u ^ l - x ^ m) = p) {w} (hw : w * (x - y) ^ m = 1) (hu : u ∈ S) (hx : ∀ b ≤ m, p * w * x ^ b ∈ S)
    {f} (h : f ∈ ring R l m e t u x) : p ^ (e + e) * w ^ e * f ∈ S := by
  obtain ⟨⟨a, ha, ea⟩, b, hb, eb⟩ := And.intro (exists_frobenius R y prime hl u) (exists_frobenius R y prime hm x)
  have ha : a ∈ S := below_le (U := S.toSubmodule) (fun _ _ => S.pow_mem hu _) ha
  have hb : p * w * b ∈ S := below_le (U := S.toSubmodule.comap (.mulLeft R (p * w))) (fun _ l => hx _ (Nat.le_of_lt_succ l)) hb
  have hz : p * w ∈ S := by simpa using hx 0
  obtain ⟨S', le, hθ, back⟩ := exists_adjoin_nilpotent (S := S) (p := p) (e := e) (θ := w * (u - y) ^ l) (by rw [mul_pow, ← pow_mul, n, mul_zero])
    (by rw [← mul_assoc]; exact mul_mem hz (pow_mem (sub_mem hu (natCast_mem ..)) _))
  obtain ⟨v, hv⟩ := unit.exists_right_inv
  have q : v * (x - y) ^ m ∈ S' := mem_of_mul_eq_one (add_mem (sub_mem hθ (one_mem _)) (le (sub_mem hb (mul_mem hz ha)))) <| by
    linear_combination v * (x - y) ^ m * (w * (ea - eb) + hw) + w * (x - y) ^ m * hv + hw
  have pow (i) : ∀ b ≤ m * i, (p * w) ^ i * x ^ b ∈ S := by
    induction i with | zero => simp | succ i ih => ?_
    intro b l
    convert mul_mem (ih (b - m) (Nat.sub_le_of_le_add l)) (hx _ (min_le_right b m)) using 1
    rw [mul_mul_mul_comm, ← pow_add, Nat.sub_add_min_cancel, pow_succ]
  refine ring_le (U := S.toSubmodule.comap (.mulLeft R (p ^ (e + e) * w ^ e))) (fun i a b _ k => ?_) h
  change _ * _ ∈ S
  convert back _ (mul_mem (pow_mem q i) (le (mul_mem (pow_mem hu a) (pow _ _ k)))) using 1
  rw [show t = v * (x - y) ^ m * (p * w) by linear_combination v * ht - t * hv - p * v * hw]; simp only [mul_pow]; ring

end RankTwoForms.Points.Grid

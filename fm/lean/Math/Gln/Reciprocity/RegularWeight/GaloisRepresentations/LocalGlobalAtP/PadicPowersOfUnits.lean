import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TangentBound.Statements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodData.ComponentEigenvectors
section

open PadicHodge

namespace SemistableCompatibility
namespace PadicUnitPowers
noncomputable section
variable {p : ℕ} [Fact p.Prime]
open PeriodModule.PrincipalUnitRoots PeriodModule.PadicExponentPower
set_option linter.unusedSectionVars false

def padicRemainder (K : ℕ) (z : ℤ_[p]) : ℕ := z.appr K

theorem pow_dvd_sub_padicRemainder (K : ℕ) (z : ℤ_[p]) : (p : ℤ_[p]) ^ K ∣ z - padicRemainder K z :=
  Ideal.mem_span_singleton.1 (PadicInt.appr_spec K z)

def padicQuotient (K : ℕ) (z : ℤ_[p]) : ℤ_[p] := Classical.choose (pow_dvd_sub_padicRemainder K z)

theorem decomp (K : ℕ) (z : ℤ_[p]) : z = padicRemainder K z + (p : ℤ_[p]) ^ K * padicQuotient K z := by
  have := Classical.choose_spec (pow_dvd_sub_padicRemainder K z)
  rw [padicQuotient, ← this]; ring

theorem toZModPow_p_pow_eq_zero (K : ℕ) : PadicInt.toZModPow K ((p : ℤ_[p]) ^ K) = 0 := by
  rw [map_pow, map_natCast, ← Nat.cast_pow, ZMod.natCast_self]

theorem p_pow_ne_zero_padicInt (K : ℕ) : (p : ℤ_[p]) ^ K ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)

theorem uniq {K : ℕ} {z : ℤ_[p]} {a : ℕ} {q : ℤ_[p]} (ha : a < p ^ K) (h : z = a + (p : ℤ_[p]) ^ K * q) :
    padicRemainder K z = a ∧ padicQuotient K z = q := by
  have e := (decomp K z).symm.trans h
  have e2 := congrArg (PadicInt.toZModPow (p := p) K) e
  simp only [map_add, map_mul, toZModPow_p_pow_eq_zero, zero_mul, add_zero, map_natCast] at e2
  have e3 := (ZMod.natCast_eq_natCast_iff' _ _ _).1 e2
  rw [Nat.mod_eq_of_lt (show padicRemainder K z < p ^ K from PadicInt.appr_lt z K), Nat.mod_eq_of_lt ha] at e3
  refine ⟨e3, ?_⟩
  rw [e3, add_right_inj] at e
  exact mul_left_cancel₀ (p_pow_ne_zero_padicInt K) e

section
variable {w : Qp p} {K : ℕ}

def unitPadicPow (w : Qp p) (K : ℕ) (z : ℤ_[p]) : Qp p := w ^ padicRemainder K z * padicPower (w ^ p ^ K) (padicQuotient K z)

variable (hw : ‖w‖ = 1) (hV : ‖w ^ p ^ K - 1‖ ≤ ‖(p : Qp p)‖)
include hw hV

theorem unitPadicPow_nat (n : ℕ) : unitPadicPow w K (n : ℤ_[p]) = w ^ n := by
  have h : ((n : ℕ) : ℤ_[p]) = ((n % p ^ K : ℕ) : ℤ_[p]) + (p : ℤ_[p]) ^ K * ((n / p ^ K : ℕ) : ℤ_[p]) := by
    rw [← Nat.cast_pow, ← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div]
  obtain ⟨e1, e2⟩ := uniq (Nat.mod_lt _ (pow_pos (Fact.out : p.Prime).pos K)) h
  rw [unitPadicPow, e1, e2, padicPower_natCast hV, ← pow_mul, ← pow_add, Nat.mod_add_div]

theorem unitPadicPow_add (z z' : ℤ_[p]) : unitPadicPow w K (z + z') = unitPadicPow w K z * unitPadicPow w K z' := by
  set a := padicRemainder K z; set a' := padicRemainder K z'
  set s := (a + a') % p ^ K; set t := (a + a') / p ^ K
  have hs : s < p ^ K := Nat.mod_lt _ (pow_pos (Fact.out : p.Prime).pos K)
  have h : z + z' = (s : ℤ_[p]) + (p : ℤ_[p]) ^ K * ((t : ℤ_[p]) + padicQuotient K z + padicQuotient K z') := by
    have e : ((a + a' : ℕ) : ℤ_[p]) = (s : ℤ_[p]) + (p : ℤ_[p]) ^ K * (t : ℤ_[p]) := by
      rw [← Nat.cast_pow, ← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div]
    have dz := decomp K z
    have dz' := decomp K z'
    push_cast at e
    linear_combination dz + dz' + e
  obtain ⟨e1, e2⟩ := uniq hs h
  rw [unitPadicPow, unitPadicPow, unitPadicPow, e1, e2, padicPower_add hV, padicPower_add hV, padicPower_natCast hV, ← pow_mul]
  have : w ^ (a + a') = w ^ s * w ^ (p ^ K * t) := by rw [← pow_add, Nat.mod_add_div]
  rw [pow_add] at this
  rw [show w ^ padicRemainder K z = w ^ a from rfl, show w ^ padicRemainder K z' = w ^ a' from rfl]
  linear_combination (-(padicPower (w ^ p ^ K) (padicQuotient K z) * padicPower (w ^ p ^ K) (padicQuotient K z'))) * this

theorem unitPadicPow_zero : unitPadicPow w K 0 = 1 := by
  have := unitPadicPow_nat hw hV 0
  simpa using this

theorem unitPadicPow_norm (z : ℤ_[p]) : ‖unitPadicPow w K z‖ = 1 := by
  rw [unitPadicPow, norm_mul, norm_pow, hw, one_pow, one_mul, norm_padicPower hV]

theorem norm_unitPadicPow_sub_one_le {z : ℤ_[p]} {k : ℕ} (hz : PadicInt.toZModPow (k + K) z = 0) :
    ‖unitPadicPow w K z - 1‖ ≤ ‖(p : Qp p)‖ ^ k := by
  have hm : z ∈ Ideal.span {(p : ℤ_[p]) ^ (k + K)} := by rwa [← PadicInt.ker_toZModPow, RingHom.mem_ker]
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.1 hm
  have h : z = ((0 : ℕ) : ℤ_[p]) + (p : ℤ_[p]) ^ K * ((p : ℤ_[p]) ^ k * y) := by rw [hy]; push_cast; ring
  obtain ⟨e1, e2⟩ := uniq (pow_pos (Fact.out : p.Prime).pos K) h
  rw [unitPadicPow, e1, e2, pow_zero, one_mul]
  refine norm_zpwr_sub_one_le hV ?_
  rw [map_mul, map_pow, map_natCast, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]

end
end
end PadicUnitPowers
end SemistableCompatibility
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory

noncomputable section
namespace SemistableCompatibility.GenericParameterCore
variable {x : Pt} {n : ℕ}

theorem eq_zero_of_twisted_commute_frobenius (V : WeilDeligneRep₂ x.k x.P ℂ n) (c : ℝ) (hs : ∀ a ∈ V.par, |a.2 - c| < 1 / 2) (F : x.W)
    (hd : deg x.k x.P F = -1) (T : Mat n ℂ) (hTA : T * V.ρ F = ((x.q : ℂ))⁻¹ • (V.ρ F * T))
    (hTN : Commute T V.N) : T = 0 := by
  have hq1 : (1 : ℝ) < x.q := by have := (weil.phi x).2.2.1; exact_mod_cast this
  have q0 : (x.q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by have := (weil.phi x).2.2.1; omega)
  have H : PhiModuleTheory.N.ComponentEigenvectors₂.Hyp (WeilDeligneTheory.P.L (V.ρ F)) (WeilDeligneTheory.P.L V.N) (WeilDeligneTheory.P.L T) (x.q : ℂ)
      (fun μ => -Real.logb x.q ‖μ‖) (c - 1 / 2) n := by
    refine ⟨q0, ?_, ?_, ?_, ?_, ?_, WeilDeligneTheory.P.N_pow V, ?_⟩
    · have e := WeilDeligneTheory.P.rel V F
      rw [hd, zpow_neg_one] at e
      rw [e, smul_smul, mul_inv_cancel₀ q0, one_smul]
    · rw [← WeilDeligneTheory.P.L_mul, hTA, WeilDeligneTheory.P.L_smul, WeilDeligneTheory.P.L_mul]
    · show WeilDeligneTheory.P.L T * WeilDeligneTheory.P.L V.N = WeilDeligneTheory.P.L V.N * WeilDeligneTheory.P.L T
      rw [← WeilDeligneTheory.P.L_mul, hTN.eq, WeilDeligneTheory.P.L_mul]
    · intro v hv
      have e : V.ρ F⁻¹ * V.ρ F = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
      have := congrArg (WeilDeligneTheory.P.L (V.ρ F⁻¹)) hv
      rw [map_zero, ← Module.End.mul_apply, ← WeilDeligneTheory.P.L_mul, e] at this
      simpa [WeilDeligneTheory.P.L] using this
    · intro μ hμ
      have hq : (0 : ℝ) < x.q := by linarith
      rw [norm_mul, norm_inv, Complex.norm_natCast, Real.logb_mul (inv_ne_zero hq.ne') (norm_ne_zero_iff.2 hμ),
        Real.logb_inv, Real.logb_self_eq_one hq1]
      ring
    · intro j μ v h1 h2 h3
      obtain ⟨e, he, hej, hμ⟩ := PhiModuleTheory.N.FrobeniusEigenvalueNorm.pf V F hd h1 h2 h3
      have hs' := abs_lt.1 (hs e he)
      have hw : -Real.logb x.q ‖μ‖ = e.2 + (j : ℝ) / 2 := by
        rw [hμ, Real.logb_rpow (by linarith) hq1.ne']; ring
      rw [hw]
      constructor <;> linarith [hs'.1, hs'.2]
  have h0 := PhiModuleTheory.N.ComponentEigenvectors₂.core H
  exact WeilDeligneTheory.P.L_inj (by rw [h0]; exact (map_zero _).symm)

end SemistableCompatibility.GenericParameterCore
end
end

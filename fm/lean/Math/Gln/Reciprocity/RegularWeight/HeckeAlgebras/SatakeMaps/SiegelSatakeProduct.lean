import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.ShimuraVariety
import Gln.Functoriality.SmallRank.AutomorphicForms.WeightCongruences.NewtonIdentities
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.CosetSums.TranslatesAndDiamonds
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TraceLimits.MatricesFromTraces
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.HeckePolynomialLimits
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TraceLimits.TraceSeparation
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TraceLimits.AbsolutelyIrreducibleTrace
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.Places
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeightedPoints.TaylorTraceConstruction
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DegreeShifting.Congruences
import Gln.Reciprocity.RegularWeight.ClassFieldTheory.RayClassCharacters.FiniteFieldPowerResidues
section
open Polynomial
noncomputable section
namespace WeightedShifting
namespace HeckePolynomialMonicScaling
variable {R : Type} [CommRing R]

theorem tri_add (a b : ℕ) : (a + b) * (a + b - 1) / 2 = a * (a - 1) / 2 + b * (b - 1) / 2 + a * b := by
  rw [← Finset.sum_range_id, ← Finset.sum_range_id, ← Finset.sum_range_id, Finset.sum_range_add,
    Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
  ring

theorem hpoly_monic [Nontrivial R] (N q : ℕ) (t : ℕ → R) (h0 : t 0 = 1) :
    (UnitarySimilitudeShimura.hpoly N q t).Monic ∧ (UnitarySimilitudeShimura.hpoly N q t).natDegree = N := by
  have hc : (UnitarySimilitudeShimura.hpoly N q t).coeff N = 1 := by
    have := UnitarySimilitudeShimura.Cg.hpoly_coeff N q t (Nat.zero_le N)
    simpa [h0] using this
  have hd := UnitarySimilitudeShimura.CC.natDeg_hpoly N q t
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one N hd hc,
    le_antisymm hd (le_natDegree_of_ne_zero (by rw [hc]; exact one_ne_zero))⟩

theorem coeff_scale (N q : ℕ) (t : ℕ → R) (c : R) (i : ℕ) :
    (UnitarySimilitudeShimura.hpoly N q fun a => c ^ a * t a).coeff i = c ^ (N - i) * (UnitarySimilitudeShimura.hpoly N q t).coeff i := by
  by_cases hi : i ≤ N
  · obtain ⟨n, hn, rfl⟩ : ∃ n ≤ N, i = N - n := ⟨N - i, Nat.sub_le _ _, by omega⟩
    rw [UnitarySimilitudeShimura.Cg.hpoly_coeff N q _ hn, UnitarySimilitudeShimura.Cg.hpoly_coeff N q _ hn, show N - (N - n) = n by omega]
    ring
  · rw [UnitarySimilitudeShimura.Cg.hpoly_coeff_gt N q _ (by omega), UnitarySimilitudeShimura.Cg.hpoly_coeff_gt N q _ (by omega), mul_zero]

def cu (U : Rˣ) (n : ℤ) : R := ((U ^ n : Rˣ) : R)

theorem unitZPow_mul (U : Rˣ) (x y : ℤ) : cu U x * cu U y = cu U (x + y) := by
  simp only [cu, ← Units.val_mul, ← zpow_add]

theorem unitZPow_pow (U : Rˣ) (x : ℤ) (n : ℕ) : cu U x ^ n = cu U (x * n) := by
  simp only [cu, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul]

theorem q_pow {q : ℕ} (U : Rˣ) (hU : (q : R) = U) (n : ℕ) : (q : R) ^ n = cu U n := by
  rw [hU, cu, zpow_natCast, Units.val_pow_eq_pow_val]

end HeckePolynomialMonicScaling
end WeightedShifting
end
end
section
open Polynomial
noncomputable section
namespace WeightedShifting
namespace SiegelSatakeProduct
open HeckePolynomialMonicScaling
variable {R : Type} [CommRing R]

def sv (U : Rˣ) (m : ℕ) (j : ℤ) (tp tm : ℕ → R) (i : ℕ) : R :=
  ∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m + 1), if a + b = i then
    cu U ((a * (m - b) : ℕ) : ℤ) * (cu U (j * (a : ℕ)) * tp a) * (cu U (-(j * (b : ℕ))) * tm b) else 0

theorem coeff_id {q : ℕ} (U : Rˣ) (hU : (q : R) = U) (m : ℕ) (j : ℤ) (tp tm : ℕ → R) {a b : ℕ} (hb : b ≤ m) :
    (-1) ^ (a + b) * (q : R) ^ ((a + b) * (a + b - 1) / 2) *
        (cu U ((a * (m - b) : ℕ) : ℤ) * (cu U (j * (a : ℕ)) * tp a) * (cu U (-(j * (b : ℕ))) * tm b)) =
      ((-1) ^ a * (q : R) ^ (a * (a - 1) / 2) * (cu U ((m : ℤ) + j) ^ a * tp a)) *
        ((-1) ^ b * (q : R) ^ (b * (b - 1) / 2) * (cu U (-j) ^ b * tm b)) := by
  rw [q_pow U hU, q_pow U hU, q_pow U hU, unitZPow_pow, unitZPow_pow, tri_add]
  have key : (((a * (a - 1) / 2 + b * (b - 1) / 2 + a * b : ℕ) : ℤ) + ((a * (m - b) : ℕ) : ℤ) + j * (a : ℕ) +
      -(j * (b : ℕ))) = ((a * (a - 1) / 2 : ℕ) : ℤ) + ((m : ℤ) + j) * (a : ℕ) + ((b * (b - 1) / 2 : ℕ) : ℤ) +
      -j * (b : ℕ) := by
    push_cast [Nat.cast_sub hb]; ring
  calc _ = (-1) ^ (a + b) * (((cu U ((a * (a - 1) / 2 + b * (b - 1) / 2 + a * b : ℕ) : ℤ) *
        cu U ((a * (m - b) : ℕ) : ℤ)) * cu U (j * (a : ℕ))) * cu U (-(j * (b : ℕ)))) * (tp a * tm b) := by ring
    _ = (-1) ^ (a + b) * cu U (((a * (a - 1) / 2 : ℕ) : ℤ) + ((m : ℤ) + j) * (a : ℕ) + ((b * (b - 1) / 2 : ℕ) : ℤ) +
        -j * (b : ℕ)) * (tp a * tm b) := by rw [unitZPow_mul, unitZPow_mul, unitZPow_mul, key]
    _ = _ := by rw [← unitZPow_mul, ← unitZPow_mul, ← unitZPow_mul, pow_add]; ring

theorem hpoly_mul {q : ℕ} (U : Rˣ) (hU : (q : R) = U) (m : ℕ) (j : ℤ) (tp tm : ℕ → R) :
    UnitarySimilitudeShimura.hpoly (2 * m) q (sv U m j tp tm) =
      UnitarySimilitudeShimura.hpoly m q (fun a => cu U ((m : ℤ) + j) ^ a * tp a) * UnitarySimilitudeShimura.hpoly m q (fun b => cu U (-j) ^ b * tm b) := by
  unfold UnitarySimilitudeShimura.hpoly
  rw [Finset.sum_mul_sum]
  calc _ = ∑ i ∈ Finset.range (2 * m + 1), ∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m + 1),
        if a + b = i then monomial (2 * m - (a + b)) ((-1) ^ (a + b) * (q : R) ^ ((a + b) * (a + b - 1) / 2) *
          (cu U ((a * (m - b) : ℕ) : ℤ) * (cu U (j * (a : ℕ)) * tp a) * (cu U (-(j * (b : ℕ))) * tm b))) else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [sv, Finset.mul_sum, map_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        split_ifs with h
        · subst h; rfl
        · simp
    _ = ∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m + 1), ∑ i ∈ Finset.range (2 * m + 1),
        if a + b = i then monomial (2 * m - (a + b)) ((-1) ^ (a + b) * (q : R) ^ ((a + b) * (a + b - 1) / 2) *
          (cu U ((a * (m - b) : ℕ) : ℤ) * (cu U (j * (a : ℕ)) * tp a) * (cu U (-(j * (b : ℕ))) * tm b))) else 0 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
        have ha' := Finset.mem_range.1 ha
        have hb' := Finset.mem_range.1 hb
        rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.2 (by omega)), monomial_mul_monomial,
          show m - a + (m - b) = 2 * m - (a + b) by omega, coeff_id U hU m j tp tm (by omega)]

end SiegelSatakeProduct
end WeightedShifting
end
end
section
open Polynomial Matrix
namespace WeightedShifting
namespace CayleyHamiltonNewtonTrace
variable {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]

theorem coeff_dim [Nontrivial R] (M : Matrix n n R) : M.charpoly.coeff (Fintype.card n) = 1 := by
  have h := (charpoly_monic M).coeff_natDegree
  rwa [charpoly_natDegree_eq_dim] at h

theorem coeff_gt [Nontrivial R] (M : Matrix n n R) {i : ℕ} (hi : Fintype.card n < i) : M.charpoly.coeff i = 0 :=
  coeff_eq_zero_of_natDegree_lt (by rw [charpoly_natDegree_eq_dim]; exact hi)

theorem cayleyHamilton_trace_pow [Nontrivial R] (M : Matrix n n R) (d : ℕ) :
    ∑ i ∈ Finset.range (Fintype.card n + 1), M.charpoly.coeff i * (M ^ (d + i)).trace = 0 := by
  have h := aeval_self_charpoly M
  rw [aeval_eq_sum_range, charpoly_natDegree_eq_dim] at h
  have h2 := congrArg (fun A => (M ^ d * A).trace) h
  simp only [Matrix.mul_sum, Matrix.mul_smul, ← pow_add, trace_sum, trace_smul, smul_eq_mul, Matrix.mul_zero,
    trace_zero] at h2
  exact h2

theorem newton_identity_charpoly_trace [Nontrivial R] (M : Matrix n n R) (k : ℕ) (hk : k + 1 ≤ Fintype.card n) :
    ((k : R) + 1) * M.charpoly.coeff (Fintype.card n - (k + 1)) +
      ∑ i ∈ Finset.range k, M.charpoly.coeff (Fintype.card n - (k + 1) + 1 + i) * (M ^ (i + 1)).trace +
      (M ^ (k + 1)).trace = 0 := by
  obtain ⟨L0, h0⟩ := NewtonIdentitiesCharpoly.newton_charpoly M (Fintype.card n - (k + 1))
  have h := h0 (L0 + k + 1) (by omega)
  have hs : ∑ i ∈ Finset.range (L0 + k + 1), M.charpoly.coeff (Fintype.card n - (k + 1) + 1 + i) * (M ^ (i + 1)).trace =
      ∑ i ∈ Finset.range (k + 1), M.charpoly.coeff (Fintype.card n - (k + 1) + 1 + i) * (M ^ (i + 1)).trace := by
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi => ?_
    rw [coeff_gt M (by simp at hi; omega), zero_mul]
  rw [hs, Finset.sum_range_succ, show Fintype.card n - (k + 1) + 1 + k = Fintype.card n by omega, coeff_dim, one_mul] at h
  have hc : ((Fintype.card n : R) - ((Fintype.card n - (k + 1) : ℕ) : R)) = (k : R) + 1 := by
    rw [Nat.cast_sub hk]; push_cast; ring
  rw [hc] at h
  linear_combination h

end CayleyHamiltonNewtonTrace
end WeightedShifting
end
section
open Polynomial Matrix
namespace WeightedShifting
namespace TracePowerScaling
variable {R : Type*} [CommRing R] {n o : Type*} [Fintype n] [DecidableEq n] [Fintype o] [DecidableEq o]

theorem tr_pow_scale (M : Matrix n n R) (N : Matrix o o R) (u : R) (hc : Fintype.card n = Fintype.card o)
    (h : ∀ i, M.charpoly.coeff i = u ^ (Fintype.card o - i) * N.charpoly.coeff i) :
    ∀ k, (M ^ k).trace = u ^ k * (N ^ k).trace := by
  nontriviality R
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp [hc]
  by_cases hkn : k ≤ Fintype.card o
  · obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hM := CayleyHamiltonNewtonTrace.newton_identity_charpoly_trace M k (by omega)
    have hN := CayleyHamiltonNewtonTrace.newton_identity_charpoly_trace N k (by omega)
    rw [hc] at hM
    have hs : ∑ i ∈ Finset.range k, M.charpoly.coeff (Fintype.card o - (k + 1) + 1 + i) * (M ^ (i + 1)).trace =
        u ^ (k + 1) * ∑ i ∈ Finset.range k, N.charpoly.coeff (Fintype.card o - (k + 1) + 1 + i) * (N ^ (i + 1)).trace := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.1 hi
      rw [h, ih (i + 1) (by omega)]
      have he : u ^ (k + 1) = u ^ (Fintype.card o - (Fintype.card o - (k + 1) + 1 + i)) * u ^ (i + 1) := by
        rw [← pow_add]; congr 1; omega
      rw [he]; ring
    rw [hs, h, show Fintype.card o - (Fintype.card o - (k + 1)) = k + 1 by omega] at hM
    linear_combination hM - u ^ (k + 1) * hN
  · obtain ⟨d, rfl⟩ : ∃ d, k = d + Fintype.card o := ⟨k - Fintype.card o, by omega⟩
    have hM := CayleyHamiltonNewtonTrace.cayleyHamilton_trace_pow M d
    have hN := CayleyHamiltonNewtonTrace.cayleyHamilton_trace_pow N d
    rw [Finset.sum_range_succ, CayleyHamiltonNewtonTrace.coeff_dim, one_mul, hc] at hM
    rw [Finset.sum_range_succ, CayleyHamiltonNewtonTrace.coeff_dim, one_mul] at hN
    have hs : ∑ i ∈ Finset.range (Fintype.card o), M.charpoly.coeff i * (M ^ (d + i)).trace =
        u ^ (d + Fintype.card o) * ∑ i ∈ Finset.range (Fintype.card o), N.charpoly.coeff i * (N ^ (d + i)).trace := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.1 hi
      rw [h, ih (d + i) (by omega)]
      have he : u ^ (d + Fintype.card o) = u ^ (Fintype.card o - i) * u ^ (d + i) := by
        rw [← pow_add]; congr 1; omega
      rw [he]; ring
    rw [hs] at hM
    linear_combination hM - u ^ (d + Fintype.card o) * hN

end TracePowerScaling
end WeightedShifting
end
section
open Polynomial Matrix
noncomputable section
namespace WeightedShifting
namespace BlockPowerTrace
variable {R : Type} [CommRing R]

theorem fromBlocks_pow {m : ℕ} (A D : Matrix (Fin m) (Fin m) R) (k : ℕ) :
    (fromBlocks A 0 0 D) ^ k = fromBlocks (A ^ k) 0 0 (D ^ k) := by
  induction k with
  | zero => simp [fromBlocks_one]
  | succ k ih => rw [pow_succ, ih, fromBlocks_multiply]; simp [pow_succ]

theorem tr_block {m : ℕ} (A D : Matrix (Fin m) (Fin m) R) (k : ℕ) :
    ((fromBlocks A 0 0 D) ^ k).trace = (A ^ k).trace + (D ^ k).trace := by
  rw [fromBlocks_pow]; simp [Matrix.trace, Fintype.sum_sum_type]

theorem tr_prod (m : ℕ) (P Q H₁ H₂ : R[X]) (u v : R) (hP : P.Monic) (hPd : P.natDegree = m) (hQ : Q.Monic)
    (hQd : Q.natDegree = m) (hH₁ : H₁.Monic) (hH₁d : H₁.natDegree = m) (hH₂ : H₂.Monic) (hH₂d : H₂.natDegree = m)
    (h₁ : ∀ i, P.coeff i = u ^ (m - i) * H₁.coeff i) (h₂ : ∀ i, Q.coeff i = v ^ (m - i) * H₂.coeff i) (k : ℕ) :
    ((companionMatrix₂ (2 * m) (P * Q)) ^ k).trace = u ^ k * ((companionMatrix₂ m H₁) ^ k).trace + v ^ k * ((companionMatrix₂ m H₂) ^ k).trace := by
  have hPQ : (P * Q).natDegree = 2 * m := by rw [hP.natDegree_mul hQ, hPd, hQd]; ring
  have e1 := TracePowerScaling.tr_pow_scale (companionMatrix₂ (2 * m) (P * Q)) (fromBlocks (companionMatrix₂ m P) 0 0 (companionMatrix₂ m Q)) 1
    (by simp; omega) (fun i => by
      rw [one_pow, one_mul, CompanionCharpolyMonic.charpoly_companionMatrix _ _ (hP.mul hQ) hPQ, charpoly_fromBlocks_zero₁₂,
        CompanionCharpolyMonic.charpoly_companionMatrix _ _ hP hPd, CompanionCharpolyMonic.charpoly_companionMatrix _ _ hQ hQd]) k
  rw [e1, one_pow, one_mul, tr_block]
  rw [TracePowerScaling.tr_pow_scale (companionMatrix₂ m P) (companionMatrix₂ m H₁) u rfl (fun i => by
      rw [CompanionCharpolyMonic.charpoly_companionMatrix _ _ hP hPd, CompanionCharpolyMonic.charpoly_companionMatrix _ _ hH₁ hH₁d, Fintype.card_fin, h₁]) k,
    TracePowerScaling.tr_pow_scale (companionMatrix₂ m Q) (companionMatrix₂ m H₂) v rfl (fun i => by
      rw [CompanionCharpolyMonic.charpoly_companionMatrix _ _ hQ hQd, CompanionCharpolyMonic.charpoly_companionMatrix _ _ hH₂ hH₂d, Fintype.card_fin, h₂]) k]

end BlockPowerTrace
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace HeckeCompanionMatrixTrace

theorem companionMatrix_map₅ {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (n : ℕ) (P : Polynomial A) :
    (companionMatrix₂ n P).map f = companionMatrix₂ n (P.map f) := by
  ext i j
  simp only [companionMatrix₂, Matrix.map_apply, Matrix.of_apply, Polynomial.coeff_map]
  split_ifs <;> simp

theorem trace_map {A B : Type} [CommRing A] [CommRing B] {n : ℕ} (f : A →+* B) (M : Matrix (Fin n) (Fin n) A) :
    (M.map f).trace = f M.trace := by
  simp [Matrix.trace, map_sum]

theorem map_trace_companion_heckePolynomial_pow {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (n N q k : ℕ) (t : ℕ → A) :
    f ((companionMatrix₂ n (UnitarySimilitudeShimura.hpoly N q t) ^ k).trace) = (companionMatrix₂ n (UnitarySimilitudeShimura.hpoly N q (f ∘ t)) ^ k).trace := by
  rw [← trace_map, Matrix.map_pow, companionMatrix_map₅, UnitarySimilitudeShimura.CC.hpoly_map]

theorem hpoly_congr {A : Type} [CommRing A] (N q : ℕ) (t t' : ℕ → A) (h : ∀ i ≤ N, t i = t' i) :
    UnitarySimilitudeShimura.hpoly N q t = UnitarySimilitudeShimura.hpoly N q t' := by
  unfold UnitarySimilitudeShimura.hpoly
  exact Finset.sum_congr rfl fun i hi => by rw [h i (by simpa [Nat.lt_succ_iff] using hi)]

variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime]

def tuE (E : Cf p) (N : ℕ) (S : Finset (Pl F)) (w : Pl F) (i : ℕ) : MvPolynomial (UnitaryTraceFormula.Ix N S) (OE E) :=
  if i = 0 then 1 else if h : w ∉ S ∧ cP w ≠ w ∧ i ≤ N then X (⟨w, h.1, h.2.1⟩, ⟨i, by omega⟩) else 0

def nk (E : Cf p) (m : ℕ) (S : Finset (Pl F)) (w : Pl F) (k : ℕ) : MvPolynomial (UnitaryTraceFormula.Ix (2 * m) S) (OE E) :=
  (companionMatrix₂ (2 * m) (UnitarySimilitudeShimura.hpoly (2 * m) (Ideal.absNorm w.asIdeal) (tuE E (2 * m) S w)) ^ k).trace

theorem integralHeckeOperator_mem_supported (E : Cf p) (N : ℕ) (S : Finset (Pl F)) (w : Pl F) (i : ℕ) :
    tuE E N S w i ∈ supported (OE E) {v : UnitaryTraceFormula.Ix N S | v.1.1 = w} := by
  unfold tuE
  split_ifs with h0 h1
  · exact one_mem _
  · exact X_mem_supported.2 rfl
  · exact zero_mem _

theorem place_eq_of_mem_vars_nk (E : Cf p) (m : ℕ) (S : Finset (Pl F)) (w : Pl F) (k : ℕ) :
    ∀ v ∈ (nk E m S w k).vars, v.1.1 = w := by
  set A := supported (OE E) {v : UnitaryTraceFormula.Ix (2 * m) S | v.1.1 = w}
  have e := map_trace_companion_heckePolynomial_pow (A.val.toRingHom) (2 * m) (2 * m) (Ideal.absNorm w.asIdeal) k
    (fun i => (⟨tuE E (2 * m) S w i, integralHeckeOperator_mem_supported E (2 * m) S w i⟩ : A))
  have h2 : ((A.val.toRingHom : A →+* _) ∘ fun i => (⟨tuE E (2 * m) S w i, integralHeckeOperator_mem_supported E (2 * m) S w i⟩ : A)) =
      tuE E (2 * m) S w := funext fun i => rfl
  rw [h2] at e
  have hm : nk E m S w k ∈ A := by unfold nk; rw [← e]; exact SetLike.coe_mem _
  intro v hv
  exact (mem_supported.1 hm) hv

end HeckeCompanionMatrixTrace
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace GaloisTraceResidueCardinality
open HeckeCompanionMatrixTrace
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime]

theorem residueCard_eq_absNorm₃ (w : Pl F) : UnitarySimilitudeShimura.qw w = Ideal.absNorm w.asIdeal := by
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]; rfl

theorem galois {ι : Ql p ≃+* ℂ} {E₀ : Fld} (E : Cf p) (m : ℕ) {S : Finset (Pl F)} (Y : GPt p ι E₀ (2 * m) S)
    {w : Pl F} (hw : w ∉ S) (hcw : cP w ≠ w) (hs : UnitarySimilitudeShimura.SplitE E₀ w) (k : ℕ) {P : Ideal Zb} {φ : G}
    (hP : TameTaylorWilesSystems.Ov w P) (hφ : IsFrob F P φ) :
    ((eval₂ (integersInclusion E) Y.b (nk E m S w k) : Ol p) : Ql p) = ((AutomorphyLiftingStatement.gen Y.r φ⁻¹).val ^ k).trace := by
  apply ι.injective
  set f : MvPolynomial (UnitaryTraceFormula.Ix (2 * m) S) (OE E) →+* ℂ :=
    ι.toRingHom.comp ((Ol p).toSubring.subtype.comp (eval₂Hom (integersInclusion E) Y.b)) with hf
  have e1 : ι ((eval₂ (integersInclusion E) Y.b (nk E m S w k) : Ol p) : Ql p) = f (nk E m S w k) := rfl
  rw [e1, nk, map_trace_companion_heckePolynomial_pow]
  set M := (AutomorphyLiftingStatement.gen Y.r φ⁻¹).val
  have e2 : ι ((M ^ k).trace) = ((M.map ι.toRingHom) ^ k).trace := by rw [← Matrix.map_pow, trace_map]; rfl
  rw [e2]
  have hF := (Y.at'.2.2 w ⟨P, hP.1, hP.2.symm⟩ (by simpa using hw) hs).2 φ hφ
  have hcard : (Y.lam w).card = 2 * m := (Y.ev (⟨w, hw, hcw⟩, 0)).1
  have ht : ∀ i ≤ 2 * m, (f ∘ tuE E (2 * m) S w) i = UnitaryTraceFormula.ev w (2 * m) i (Y.lam w) := by
    intro i hi
    simp only [Function.comp_apply, tuE]
    by_cases h0 : i = 0
    · subst h0; simp [UnitaryTraceFormula.ev, Multiset.esymm, Multiset.powersetCard_zero_left]
    · rw [if_neg h0, dif_pos ⟨hw, hcw, hi⟩]
      have := (Y.ev (⟨w, hw, hcw⟩, ⟨i, by omega⟩)).2
      simpa [hf] using this
  have hHP : UnitaryTraceFormula.NormalizedHeckePolynomial (2 * m) w (Y.lam w) = UnitarySimilitudeShimura.hpoly (2 * m) (Ideal.absNorm w.asIdeal) (f ∘ tuE E (2 * m) S w) := by
    rw [UnitaryTraceFormula.HeckePolynomialLimits.HP_eq w hcard ht, residueCard_eq_absNorm₃]
  have h0 : (f ∘ tuE E (2 * m) S w) 0 = 1 := by simp [tuE]
  obtain ⟨hmo, hde⟩ := HeckePolynomialMonicScaling.hpoly_monic (2 * m) (Ideal.absNorm w.asIdeal) _ h0
  rw [TracePowerScaling.tr_pow_scale (companionMatrix₂ (2 * m) (UnitarySimilitudeShimura.hpoly (2 * m) (Ideal.absNorm w.asIdeal) (f ∘ tuE E (2 * m) S w)))
    (M.map ι.toRingHom) 1 rfl (fun i => by
      rw [one_pow, one_mul, CompanionCharpolyMonic.charpoly_companionMatrix _ _ hmo hde, Matrix.charpoly_map, hF, hHP]) k, one_pow, one_mul]

end GaloisTraceResidueCardinality
end WeightedShifting
end
end
section
set_option linter.unusedVariables false
open scoped Matrix Classical
noncomputable section
namespace WeightedShifting
namespace SemisimpleOfSpan
open WeilDeligneTheory AutomorphicRepresentationsGL.GaloisRepresentationBasics

theorem semisimple_of_span_eq_top {L H : Type} [Field L] [Group H] {n : ℕ} (R : H →* Matrix (Fin n) (Fin n) L)
    (hsp : Submodule.span L (Set.range R) = ⊤) : AutomorphicRepresentationsGL.GaloisRepresentationBasics.IsSemisimpleMatrixRep R := fun U hU => by
  rcases AbsolutelyIrreducibleTrace.inv_all U (fun M => AbsolutelyIrreducibleTrace.stab_span R U hU M (hsp ▸ Submodule.mem_top)) with h | h
  · exact ⟨⊤, fun g v _ => Submodule.mem_top, h ▸ isCompl_bot_top⟩
  · exact ⟨⊥, fun g v hv => by rw [(Submodule.mem_bot L).1 hv, Matrix.mulVec_zero]; exact Submodule.zero_mem _,
      h ▸ isCompl_top_bot⟩

theorem finAlg_holds : FaceTraceLimitStatements.FinAlg := by
  intro K Γ _ _ _ _ m a' b' ψ A₁ A₂ R hD0 hle hlt hψ hs1 hs2 hsp htr
  have hSR := semisimple_of_span_eq_top R hsp
  obtain ⟨D, I, Pm, hDs, hDt, hPI, hI⟩ := SemisimpleDirectSumProof.directSumSemisimple_holds K Γ a' b' (a' + b') A₁ A₂ rfl hs1 hs2
  have hord : ∀ e : ℕ, 0 < e → e ≤ (a' + b' + m) ^ 2 → ψ ^ e ≠ 1 := fun e he he' =>
    hψ e he (le_trans he' (Nat.pow_le_pow_left (by omega) 2))
  have hall := hD0 K Γ (a' + b') m ψ D R hord hDs hSR (fun g hg => by rw [hDt g]; exact htr g hg)
  have h1 := hall 1
  rw [map_one, map_one, Matrix.trace_one, Matrix.trace_one] at h1
  simp only [Fintype.card_fin] at h1
  have hsum : a' + b' = m := by exact_mod_cast h1
  subst hsum
  have ha0 : 0 < a' := by
    rcases Nat.eq_zero_or_pos a' with h | h
    · subst h; simp at hlt
    · exact h
  have hb0 : a' < a' + b' := by
    rcases Nat.eq_zero_or_pos b' with h | h
    · subst h; simp at hlt
    · omega
  exact AbsolutelyIrreducibleTrace.no_red R D A₁ I Pm ha0 hb0 hDs hPI hI (fun g => (hall g).symm) hsp

end SemisimpleOfSpan
end WeightedShifting
end
end
section
set_option linter.unusedVariables false
open scoped Classical
namespace WeightedShifting
namespace FaceChoice

theorem face_eq {a : ℕ} {σ : Finset ℕ} (haσ : a ∈ σ) (hmin : ∀ j ∈ σ, a ≤ j) :
    insert a (((σ.erase a).image (· - a)).image (a + ·)) = σ := by
  ext j
  simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase]
  constructor
  · rintro (rfl | ⟨i, ⟨k, ⟨hka, hk⟩, rfl⟩, rfl⟩)
    · exact haσ
    · rwa [Nat.add_sub_cancel' (hmin k hk)]
  · intro hj
    by_cases hja : j = a
    · exact Or.inl hja
    · exact Or.inr ⟨j - a, ⟨j, ⟨hja, hj⟩, rfl⟩, Nat.add_sub_cancel' (hmin j hj)⟩

theorem facePick_holds : FaceTraceLimitStatements.FacePick := by
  intro m U Q h
  have key : ∃ a, ∀ᶠ n in (U : Filter ℕ), ∃ σ : Finset ℕ, (∀ j ∈ σ, 0 < j ∧ j < m) ∧ a ∈ σ ∧ (∀ j ∈ σ, a ≤ j) ∧ Q n σ := by
    by_contra hc
    rw [not_exists] at hc
    have h2 : ∀ a ∈ Finset.range m, ∀ᶠ n in (U : Filter ℕ),
        ¬ ∃ σ : Finset ℕ, (∀ j ∈ σ, 0 < j ∧ j < m) ∧ a ∈ σ ∧ (∀ j ∈ σ, a ≤ j) ∧ Q n σ :=
      fun a _ => Ultrafilter.eventually_not.2 (hc a)
    have h3 := (Filter.eventually_all_finset _).2 h2
    obtain ⟨n, hn1, hn2⟩ := (h.and h3).exists
    obtain ⟨σ, hne, hσ, hQ⟩ := hn1
    have hmin := σ.min'_mem hne
    exact hn2 (σ.min' hne) (Finset.mem_range.2 (hσ _ hmin).2) ⟨σ, hσ, hmin, fun j hj => σ.min'_le j hj, hQ⟩
  obtain ⟨a, ha⟩ := key
  obtain ⟨n0, σ0, hσ0, ha0, -, -⟩ := ha.exists
  have hb := hσ0 a ha0
  refine ⟨a, m - a, hb.1, by omega, by omega, ha.mono fun n hn => ?_⟩
  obtain ⟨σ, hσ, haσ, hmin, hQ⟩ := hn
  refine ⟨(σ.erase a).image (· - a), ?_⟩
  rw [face_eq haσ hmin]
  exact hQ

end FaceChoice
end WeightedShifting
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace FaceAnnihilation

theorem faceKill_holds : FaceTraceLimitStatements.FaceKill := by
  intro a b B F _ _ p _ ι E₀ cg j₀ S U E E' hE Kn k mm A x hFL ha hb hB0 hBs hS hov hk hsym hsph hKn hC hkill hgood
  obtain ⟨N, hN⟩ := hFL a b (Fintype.card (AutomorphicRepresentationsGL.CP F)) B ha hb
  have hM1 : 0 < max N 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  let K' : ℕ → ℕ := fun n => Kn n / max N 1 - (cg + 1)
  have hK : ∀ n, K' n ≤ Kn n := fun n => le_trans (Nat.sub_le _ _) (Nat.div_le_self _ _)
  have hc : ∀ v : Pl F, cP v ∈ UnitaryTraceFormula.ovP F p ↔ v ∈ UnitaryTraceFormula.ovP F p := fun v => UnitarySimilitudeShimura.E.nat_mem_cPl v p
  let Good : ℕ → Prop := fun n =>
    (∃ σ' : Finset ℕ, ∃ q ≤ B, KillsContractedIdeal (m := a + b) (S := S n) (x n) (Module.annihilator (HeckeRingGLAwayS p (a + b) (S n))
      (HeckeCohomologyGL p (A n) (cong (a + b) (S n) (mm n) ⊓ AutomorphicCohomology.standardParabolic F (a + b) (insert a (σ'.image (a + ·)))) (k n) q))) ∧
    (∀ bad : Finset ℕ, ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ∉ bad ∧ MiddleDegreeVanishing.SplitsCompletelyIn F ℓ ∧ ∀ j : ℤ, j₀ - (a + b : ℕ) ≤ j → j ≤ j₀ + 2 * (a + b : ℕ) + 1 →
      ∃ g : MvPolynomial (IxG (a + b) (S n)) (OE E), g.map (integersInclusion E) = siegelSatake p (a + b) (S n) j (gen p (2 * (a + b)) (S n) ℓ) ∧
        ∃ o : OE E', Ideal.Quotient.mk _ o = x n g ∧ ‖(p : Ql p)‖ ^ cg ≤ ‖(o : Ql p)‖) ∧
    max N 1 * (cg + 1) ≤ Kn n
  have fam : ∀ n, ∃ (J₁ J₂ : ℤ → Type) (_ : ∀ j, Fintype (J₁ j)) (_ : ∀ j, Fintype (J₂ j))
      (X₁ : ∀ j, J₁ j → GPt p ι E₀ (2 * a) (S n)) (X₂ : ∀ j, J₂ j → GPt p ι E₀ (2 * b) (S n)),
      Good n → KillP (SpV E₀) ((truncationReduction₂ E' (hK n)).comp (x n)) (bdI j₀ (k n) X₁ X₂) := by
    intro n
    by_cases hg : Good n
    · obtain ⟨⟨σ', q, hq, hkc⟩, hℓ, hKn'⟩ := hg
      have hsm : ∀ v, (fun v => if v ∈ UnitaryTraceFormula.ovP F p then 0 else mm n v) (cP v) =
          (fun v => if v ∈ UnitaryTraceFormula.ovP F p then 0 else mm n v) v := by
        intro v
        by_cases hv : v ∈ UnitaryTraceFormula.ovP F p
        · simp only [if_pos ((hc v).2 hv), if_pos hv]
        · simp only [if_neg (mt (hc v).1 hv), if_neg hv, hsym n v hv]
      obtain ⟨bad, hbad⟩ := hN F p ι E₀ (S n) (fun v => if v ∈ UnitaryTraceFormula.ovP F p then 0 else mm n v) rfl hB0 hBs
        ⟨hS n, hov n⟩ hsm
      obtain ⟨ℓ, hℓp, hℓb, hℓs, hgen⟩ := hℓ bad
      have h1 : cg + 1 ≤ Kn n / max N 1 := (Nat.le_div_iff_mul_le hM1).2 (by rw [mul_comm]; exact hKn')
      have h2 : K' n + cg + 1 = Kn n / max N 1 := by simp only [K']; omega
      have hbd : N * (K' n + cg + 1) ≤ Kn n := by
        rw [h2]; exact le_trans (Nat.mul_le_mul_right _ (le_max_left N 1)) (Nat.mul_div_le (Kn n) (max N 1))
      obtain ⟨J₁, J₂, i₁, i₂, X₁, X₂, hX⟩ := hbad ℓ hℓp hℓb hℓs E E' hE (Kn n) (K' n) (k n) q cg (hK n) j₀ (mm n) σ'
        (A n) (x n) (fun w hw => by simp only [if_neg hw]) (hk n) (hsph n) hq hbd (hC n) hgen
        (fun t _ ht => hkc t ht)
      exact ⟨J₁, J₂, i₁, i₂, X₁, X₂, fun _ => hX⟩
    · exact ⟨fun _ => PEmpty, fun _ => PEmpty, fun _ => inferInstance, fun _ => inferInstance, fun _ i => i.elim,
        fun _ i => i.elim, fun h => absurd h hg⟩
  choose J₁ J₂ i₁ i₂ X₁ X₂ hX using fam
  have tK : Filter.Tendsto K' (U : Filter ℕ) Filter.atTop := Filter.tendsto_atTop.2 fun c0 =>
    (Filter.tendsto_atTop.1 hKn (max N 1 * (c0 + cg + 1))).mono fun n hn => by
      have : c0 + cg + 1 ≤ Kn n / max N 1 := (Nat.le_div_iff_mul_le hM1).2 (by rw [mul_comm]; exact hn)
      simp only [K']; omega
  have ev : ∀ᶠ n in (U : Filter ℕ), max N 1 * (cg + 1) ≤ Kn n := Filter.tendsto_atTop.1 hKn _
  exact ⟨K', hK, J₁, J₂, i₁, i₂, X₁, X₂, tK, (hkill.and (hgood.and ev)).mono fun n h => hX n h⟩

end FaceAnnihilation
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace SumOfSquaresInequality

theorem sq_lt_sq {a b a' b' : ℕ} (ha : 0 < a) (hb : 0 < b) (ha' : a' ≤ a) (hb' : b' ≤ b) :
    a' ^ 2 + b' ^ 2 < (a + b) ^ 2 := by
  nlinarith [Nat.mul_le_mul ha' ha', Nat.mul_le_mul hb' hb', Nat.mul_pos ha hb]

end SumOfSquaresInequality

theorem bdPtS_of_sub (hP : FaceTraceLimitStatements.FacePick) (hF : FaceTraceLimitStatements.FaceKill) (hT : FaceTraceLimitStatements.TrLim) (hA : FaceTraceLimitStatements.FinAlg) :
    BdPtSOf := by
  intro hFA hCyc hL0 hD0 hLL hFL
  intro m B F _ _ p _ ι E₀ c cg j₀ S U E E' hE Kn k mm A x ρ hm hB0 hBig hEf hBs hS hov hk hsym hsph hU hKn hk' hC
    hkill hgood hmul hspan hint hfrob
  obtain ⟨a, b, ha, hb, hab, hσ⟩ := hP m U (fun n σ => ∃ q ≤ B, KillsContractedIdeal (m := m) (S := S n) (x n)
    (Module.annihilator (HeckeRingGLAwayS p m (S n)) (HeckeCohomologyGL p (A n) (cong m (S n) (mm n) ⊓ AutomorphicCohomology.standardParabolic F m σ) (k n) q))) hkill
  subst hab
  obtain ⟨K', hK, J₁, J₂, f1, f2, X₁, X₂, hK't, hbk⟩ := hF a b B F p ι E₀ cg j₀ S U E E' hE Kn k mm A x hFL ha hb hB0
    hBs hS hov hk hsym hsph hKn hC hσ hgood
  have : (ultrafilterNullIdeal p U).IsPrime := (ultraO_holds p U hU).2.1
  obtain ⟨Γ', a', b', A₁, A₂, ψ, ι', ha', hb', hs1, hs2, hψ, htr, hrep⟩ := hT a b F p ι E₀ c j₀ S U E E' hE Kn K' k hK x
    J₁ J₂ f1 f2 X₁ X₂ ρ hFA hCyc hL0 hLL ha hb hB0 hBig hEf hS hov hU hKn hK't hC hbk hmul hspan hint hfrob
  have : CharZero (UltraproductAlgebraicClosure p U) := (hL0 p U hU).2.2.1
  have hmem : ∀ g : ℕ → Gal F, ∀ n, ((fun n => (g n : G)) : ℕ → G) n ∈ Gal F := fun g n => (g n).2
  have one : ρ 1 = 1 := WeightedShifting.SpanBaseChange.one_of_span ρ {γ | ∀ n, γ n ∈ Gal F} 1
    (fun γ hγ => by rw [← hmul 1 γ (fun n => (Gal F).one_mem) hγ, one_mul]) hspan
  let R : ↥Γ' →* Matrix (Fin (a + b)) (Fin (a + b)) (UltraproductAlgebraicClosure p U) :=
    { toFun := fun g => (ρ fun n => (((g : ℕ → Gal F) n : Gal F) : G)).map ι'
      map_one' := by
        have e1 : (fun n => ((((1 : ↥Γ') : ℕ → Gal F) n : Gal F) : G)) = 1 := rfl
        rw [e1, one]; simp
      map_mul' := fun g h => by
        have e2 : (fun n => ((((g * h : ↥Γ') : ℕ → Gal F) n : Gal F) : G)) =
            (fun n => (((g : ℕ → Gal F) n : Gal F) : G)) * (fun n => (((h : ℕ → Gal F) n : Gal F) : G)) := rfl
        rw [e2, hmul _ _ (hmem g) (hmem h), Matrix.map_mul] }
  have hsp : Submodule.span (UltraproductAlgebraicClosure p U) (Set.range R) = ⊤ := by
    have h1 := WeightedShifting.SpanBaseChange.span_map ι' _ hspan
    rw [eq_top_iff, ← h1]
    refine Submodule.span_mono ?_
    rintro _ ⟨_, ⟨γ, hγ, rfl⟩, rfl⟩
    obtain ⟨γ', hγ', he⟩ := hrep fun n => ⟨γ n, hγ n⟩
    exact ⟨⟨γ', hγ'⟩, by simp only [R, MonoidHom.coe_mk, OneHom.coe_mk]; rw [he]⟩
  refine hA (UltraproductAlgebraicClosure p U) ↥Γ' (a + b) a' b' ψ A₁ A₂ R hD0 (by omega) (SumOfSquaresInequality.sq_lt_sq ha hb ha' hb') hψ hs1 hs2
    hsp (fun g hg => ?_)
  rw [htr g hg]
  simp [R, Matrix.trace, map_sum]

theorem bdPtS_of (hT : FaceTraceLimitStatements.TrLim) : BdPtSOf :=
  bdPtS_of_sub FaceChoice.facePick_holds FaceAnnihilation.faceKill_holds hT SemisimpleOfSpan.finAlg_holds
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace TraceLimitStatements
def sqm (p : ℕ) [Fact p.Prime] (c : ℕ) (χ : G →* ℤ_[p]ˣ) : G →* (ZMod (p ^ (c + 1)))ˣ :=
  (powMonoidHom 2).comp ((Units.map (PadicInt.toZModPow (c + 1) : ℤ_[p] →+* ZMod (p ^ (c + 1))).toMonoidHom).comp χ)
def RestrictionNormalSemisimple : Prop := ∀ (E H : Type) [Field E] [Group H] (N : Subgroup H) [N.Normal] (n : ℕ) (A : H →* Matrix (Fin n) (Fin n) E),
  AutomorphicRepresentationsGL.GaloisRepresentationBasics.IsSemisimpleMatrixRep A → AutomorphicRepresentationsGL.GaloisRepresentationBasics.IsSemisimpleMatrixRep (A.comp N.subtype)
def ChrBig : Prop := ∀ (K H : Type) [Field K] [IsAlgClosed K] [CharZero K] [CommGroup H] [Finite H] (u : H) (B : ℕ),
  (∀ e : ℕ, 0 < e → e ≤ B → u ^ e ≠ 1) → ∃ l : H →* Kˣ, ∀ e : ℕ, 0 < e → e ≤ B → l u ^ e ≠ 1
def CycBig : Prop := ∀ (F : Fld) [NumberField F] (p : ℕ) [Fact p.Prime] (χ : G →* ℤ_[p]ˣ) (c B : ℕ), IsCyc F χ →
  IsLargePrimeExponent F p c B → ∃ g ∈ Gal F, ∀ e : ℕ, 0 < e → e ≤ B → sqm p c χ g ^ e ≠ 1
def IotaEx : Prop := ∀ (p : ℕ) [Fact p.Prime] (U : Ultrafilter ℕ) [(ultrafilterNullIdeal p U).IsPrime], LosUniformVanishing → (U : Filter ℕ) ≤ Filter.cofinite →
  ∃ ι' : Ql p →+* UltraproductAlgebraicClosure p U, Function.Injective ι' ∧ ∀ o : Ol p, ι' (o : Ql p) = ultraproductClass U fun _ => o
def RhoCls : Prop := ∀ (m p : ℕ) [Fact p.Prime] (F : Fld) (U : Ultrafilter ℕ) (ρ : (ℕ → G) → Matrix (Fin m) (Fin m) (Ql p)),
  (∀ K : ℕ, ∃ ρn : ℕ → G → Matrix (Fin m) (Fin m) (Ol p), ∀ γ : ℕ → G, (∀ n, γ n ∈ Gal F) → ∀ᶠ n in (U : Filter ℕ), ∀ i i',
    ‖((ρn n (γ n) i i' : Ol p) : Ql p) - ρ γ i i'‖ ≤ ‖(p : Ql p)‖ ^ K) →
  ∀ γ γ' : ℕ → G, (∀ n, γ n ∈ Gal F) → (∀ n, γ' n ∈ Gal F) → (∀ᶠ n in (U : Filter ℕ), γ n = γ' n) → ρ γ = ρ γ'
def Core : Prop := ∀ (a b : ℕ) (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (E₀ : Fld) (c : ℕ)
  (S : ℕ → Finset (Pl F)) (U : Ultrafilter ℕ) [(ultrafilterNullIdeal p U).IsPrime] (E E' : Cf p) (Kn K' : ℕ → ℕ) (hK : ∀ n, K' n ≤ Kn n)
  (x : ∀ n, MvPolynomial (IxG (a + b) (S n)) (OE E) →+* FramedDeformation.Trc E' (Kn n))
  (ρ : (ℕ → G) → Matrix (Fin (a + b)) (Fin (a + b)) (Ql p)) (χ : G →* ℤ_[p]ˣ) (a' b' : ℕ)
  (A₁ : (ℕ → Gal F) →* Matrix (Fin a') (Fin a') (UltraproductAlgebraicClosure p U)) (A₂ : (ℕ → Gal F) →* Matrix (Fin b') (Fin b') (UltraproductAlgebraicClosure p U))
  (N : ℕ → Fld) (ι' : Ql p →+* UltraproductAlgebraicClosure p U) (γ : ℕ → Gal F),
  FrobAp → LosUniformVanishing → UnitarySimilitudeShimura.Base F E₀ → IsCyc F χ → (∀ n, UnitaryTraceFormula.ovP F p ⊆ S n) → (U : Filter ℕ) ≤ Filter.cofinite →
  Filter.Tendsto K' (U : Filter ℕ) Filter.atTop → (∀ n, FiniteDimensional ℚ (N n)) →
  (∀ δ : ℕ → Gal F, (∀ n, (δ n : G) ∈ Gal (N n)) → A₁ δ = 1 ∧ A₂ δ = 1) →
  (∀ (w : ℕ → Pl F) (P : ℕ → Ideal Zb) (φ : ℕ → Gal F) (o : ∀ n, OE E'), (∀ n, w n ∈ ComparisonPlaces₃ p c E₀ (S n) ∧ TameTaylorWilesSystems.Ov (w n) (P n) ∧
      IsFrob F (P n) (φ n) ∧ NormFunctor.mkT E' (K' n) (o n) = xv ((truncationReduction₂ E' (hK n)).comp (x n)) (w n) true 1) →
      (A₁ φ⁻¹).trace + (A₂ φ⁻¹).trace = ultraproductClass U fun n => integersInclusion E' (o n)) →
  (∀ o : Ol p, ι' (o : Ql p) = ultraproductClass U fun _ => o) →
  (∀ γ γ' : ℕ → G, (∀ n, γ n ∈ Gal F) → (∀ n, γ' n ∈ Gal F) → ρ (γ * γ') = ρ γ * ρ γ') →
  (∀ K : ℕ, ∃ (ρn : ℕ → G → Matrix (Fin (a + b)) (Fin (a + b)) (Ol p)) (M : ℕ → Fld), (∀ n, FiniteDimensional ℚ (M n)) ∧
    (∀ᶠ n in (U : Filter ℕ), ∀ g ∈ Gal F, ∀ g' ∈ Gal F, g⁻¹ * g' ∈ Gal (M n) →
      ∀ i i', ‖(((ρn n g i i' : Ol p) : Ql p) - ((ρn n g' i i' : Ol p) : Ql p))‖ ≤ ‖(p : Ql p)‖ ^ K) ∧
    ∀ γ : ℕ → G, (∀ n, γ n ∈ Gal F) → ∀ᶠ n in (U : Filter ℕ), ∀ i i',
      ‖((ρn n (γ n) i i' : Ol p) : Ql p) - ρ γ i i'‖ ≤ ‖(p : Ql p)‖ ^ K) →
  (∀ (w : ℕ → Pl F) (hw : ∀ n, w n ∈ ComparisonPlaces₃ p c E₀ (S n)) (P : ℕ → Ideal Zb) (φ : ℕ → G), (∀ n, TameTaylorWilesSystems.Ov (w n) (P n) ∧ IsFrob F (P n) (φ n)) →
    ∀ (i : Fin (a + b + 1)), 0 < (i : ℕ) → ∀ K : ℕ, ∀ᶠ n in (U : Filter ℕ), ∃ o : OE E',
      Ideal.Quotient.mk _ o = x n (MvPolynomial.X (⟨w n, (hw n).1, (hw n).2.1⟩, i, true)) ∧
      ‖((Ideal.absNorm (w n).asIdeal : ℕ) : Ql p) ^ ((i : ℕ) * ((i : ℕ) - 1) / 2) * (o : Ql p) -
        (-1) ^ (i : ℕ) * (ρ fun n => (φ n)⁻¹).charpoly.coeff (a + b - i)‖ ≤ ‖(p : Ql p)‖ ^ K) →
  (∀ n, sqm p c χ (γ n) ≠ 1) →
  (A₁ γ).trace + (A₂ γ).trace = ι' (ρ fun n => ((γ n : Gal F) : G)).trace
end TraceLimitStatements
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace DifferenceKernelModification
def dif {H : Type} [CommGroup H] (F : Fld) (s : G →* H) : (ℕ → Gal F) →* (ℕ → H) where
  toFun γ n := s (γ n) / s (γ 0)
  map_one' := by ext n; simp
  map_mul' γ γ' := by ext n; simp [div_mul_div_comm]

theorem mem_ker_dif {H : Type} [CommGroup H] (F : Fld) (s : G →* H) (γ : ℕ → Gal F) :
    γ ∈ (dif F s).ker ↔ ∀ n, s (γ n) = s (γ 0) := by
  simp only [MonoidHom.mem_ker, funext_iff]
  exact forall_congr' fun n => by simp [dif, div_eq_one]

theorem ev_const {H : Type} [Finite H] (U : Ultrafilter ℕ) (f : ℕ → H) : ∃ v, ∀ᶠ n in (U : Filter ℕ), f n = v := by
  obtain ⟨v, hv⟩ := Ultrafilter.eq_pure_of_finite (U.map f)
  refine ⟨v, ?_⟩
  have : ({v} : Set H) ∈ U.map f := by rw [hv]; exact Ultrafilter.mem_pure.2 rfl
  exact this

theorem modify {H : Type} [CommGroup H] [Finite H] (F : Fld) (U : Ultrafilter ℕ) (s : G →* H) (γ : ℕ → Gal F) :
    ∃ γ' ∈ (dif F s).ker, ∀ᶠ n in (U : Filter ℕ), γ' n = γ n := by
  obtain ⟨v, hv⟩ := ev_const U fun n => s (γ n)
  obtain ⟨n₀, hn₀⟩ := hv.exists
  refine ⟨fun n => if s (γ n) = v then γ n else γ n₀, ?_, hv.mono fun n h => by simp [h]⟩
  rw [mem_ker_dif]
  have key : ∀ n, s (((fun n => if s (γ n) = v then γ n else γ n₀) n : Gal F) : G) = v := fun n => by
    by_cases h : s (γ n) = v <;> simp [h, hn₀]
  intro n; rw [key n, key 0]
end DifferenceKernelModification
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace SmallNormEquality

theorem norm_p_lt (p : ℕ) [Fact p.Prime] : ‖(p : Ql p)‖ < 1 := by
  have : (p : Ql p) = ((p : ℚ_[p]) : Ql p) := by simp
  rw [this, PadicAlgCl.norm_extends]; exact Padic.norm_p_lt_one

theorem eq_of_small (p : ℕ) [Fact p.Prime] (y z : Ql p) (h : ∀ K : ℕ, ‖y - z‖ ≤ 2 * ‖(p : Ql p)‖ ^ K) : y = z := by
  have ht : Filter.Tendsto (fun K : ℕ => 2 * ‖(p : Ql p)‖ ^ K) Filter.atTop (nhds (2 * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (norm_p_lt p)).const_mul 2
  rw [mul_zero] at ht
  have : ‖y - z‖ ≤ 0 := ge_of_tendsto' ht h
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

theorem rhoCls : TraceLimitStatements.RhoCls := by
  intro m p _ F U ρ hint γ γ' hγ hγ' hev
  ext i i'
  refine eq_of_small p _ _ fun K => ?_
  obtain ⟨ρn, h⟩ := hint K
  obtain ⟨n, ⟨h1, h2⟩, h3⟩ := (((h γ hγ).and (h γ' hγ')).and hev).exists
  have e : ρ γ i i' - ρ γ' i i' = (((ρn n (γ' n) i i' : Ol p) : Ql p) - ρ γ' i i') -
      (((ρn n (γ n) i i' : Ol p) : Ql p) - ρ γ i i') := by rw [h3]; ring
  rw [e, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (h2 i i') (h1 i i'))
end SmallNormEquality
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace ComplexEmbeddingExistence

theorem iotaEx : TraceLimitStatements.IotaEx := by
  intro p _ U _ hL0 hU
  obtain ⟨⟨ψ0, hψ0⟩, hker, -, -⟩ := hL0 p U hU
  let j : Ol p →+* UltraproductAlgebraicClosure p U := ψ0.comp (Pi.constRingHom ℕ (Ol p))
  have hj : ∀ o, j o = ultraproductClass U fun _ => o := fun o => hψ0 _
  have hinj : Function.Injective j := by
    rw [injective_iff_map_eq_zero]
    intro o ho
    rw [hj, hker] at ho
    have hs : ∀ K : ℕ, ‖((o : Ol p) : Ql p)‖ ≤ 2 * ‖(p : Ql p)‖ ^ K := fun K => by
      obtain ⟨n, hn⟩ := (ho K).exists
      have := norm_nonneg ((p : Ql p) ^ K)
      rw [norm_pow] at this
      linarith
    have : ((o : Ol p) : Ql p) = 0 := by
      have := SmallNormEquality.eq_of_small p ((o : Ol p) : Ql p) 0 (by simpa using hs)
      exact this
    exact Subtype.ext this
  refine ⟨IsFractionRing.lift hinj, RingHom.injective _, fun o => ?_⟩
  rw [← hj]
  exact IsFractionRing.lift_algebraMap hinj o
end ComplexEmbeddingExistence
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace CharacterLargeImage

theorem chrBig : TraceLimitStatements.ChrBig := by
  intro K H _ _ _ _ _ u B hu
  have hex : Monoid.exponent H ≠ 0 := Monoid.exponent_ne_zero_of_finite
  haveI : NeZero ((Monoid.exponent H : ℕ) : K) := ⟨by exact_mod_cast hex⟩
  let R : Subgroup Kˣ := (MonoidHom.eval u : (H →* Kˣ) →* Kˣ).range
  have hd : 0 < orderOf u := orderOf_pos u
  haveI : NeZero (orderOf u) := ⟨hd.ne'⟩
  have hsub : ∀ r ∈ R, r ^ orderOf u = 1 := by
    rintro _ ⟨l, rfl⟩
    simp only [MonoidHom.eval_apply_apply, ← map_pow, pow_orderOf_eq_one, map_one]
  haveI : Finite R := by
    have hs : (R : Set Kˣ) ⊆ ((rootsOfUnity (orderOf u) K : Subgroup Kˣ) : Set Kˣ) :=
      fun r hr => (mem_rootsOfUnity _ _).2 (hsub r hr)
    have hf : Finite ↥(rootsOfUnity (orderOf u) K) := inferInstance
    exact ((Set.finite_coe_iff.1 hf).subset hs).to_subtype
  have := isCyclic_subgroup_units R
  obtain ⟨ζ, hζ⟩ := IsCyclic.exists_generator (α := R)
  obtain ⟨l, hl⟩ := ζ.2
  have hl' : (ζ : Kˣ) = l u := hl.symm
  refine ⟨l, fun e he0 he1 h => ?_⟩
  obtain ⟨φ, hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity H K (hu e he0 he1)
  apply hφ
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hζ ⟨φ u, φ, rfl⟩)
  have h1 : φ u = (ζ : Kˣ) ^ k := by
    have := congrArg Subtype.val hk
    simpa using this.symm
  calc φ (u ^ e) = ((ζ : Kˣ) ^ e) ^ k := by
        rw [map_pow, h1, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
    _ = 1 := by rw [hl', h, one_zpow]
end CharacterLargeImage
end WeightedShifting
end
end
section
open Matrix
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace CliffordSemisimpleRestriction
variable {E H : Type} [Field E] [Group H] {n : ℕ} {A : H →* Matrix (Fin n) (Fin n) E} {N : Subgroup H}

def IsStableUnderSubgroup₂ (N : Subgroup H) (A : H →* Matrix (Fin n) (Fin n) E) (U : Submodule E (Fin n → E)) : Prop :=
  ∀ g ∈ N, ∀ v ∈ U, A g *ᵥ v ∈ U
def IsMinimalStableSubspace₃ (N : Subgroup H) (A : H →* Matrix (Fin n) (Fin n) E) (U : Submodule E (Fin n → E)) : Prop :=
  IsStableUnderSubgroup₂ N A U ∧ U ≠ ⊥ ∧ ∀ T ≤ U, IsStableUnderSubgroup₂ N A T → T = ⊥ ∨ T = U

theorem IsStableUnderSubgroup₂.inf {U W} (h : IsStableUnderSubgroup₂ N A U) (h' : IsStableUnderSubgroup₂ N A W) : IsStableUnderSubgroup₂ N A (U ⊓ W) :=
  fun g hg v hv => ⟨h g hg v hv.1, h' g hg v hv.2⟩

theorem IsStableUnderSubgroup₂.sup {U W} (h : IsStableUnderSubgroup₂ N A U) (h' : IsStableUnderSubgroup₂ N A W) : IsStableUnderSubgroup₂ N A (U ⊔ W) := fun g hg v hv => by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
  rw [mulVec_add]; exact Submodule.add_mem_sup (h g hg a ha) (h' g hg b hb)

theorem ex_min {W} (h : IsStableUnderSubgroup₂ N A W) (h0 : W ≠ ⊥) : ∃ U ≤ W, IsMinimalStableSubspace₃ N A U := by
  obtain ⟨U, ⟨a, b, c⟩, m⟩ := exists_minimal_of_wellFoundedLT (fun U => U ≤ W ∧ IsStableUnderSubgroup₂ N A U ∧ U ≠ ⊥) ⟨W, le_rfl, h, h0⟩
  exact ⟨U, a, b, c, fun T t i => or_iff_not_imp_left.2 fun e => le_antisymm t (m ⟨t.trans a, i, e⟩ t)⟩

theorem cancel (A : H →* Matrix (Fin n) (Fin n) E) (g : H) (v : Fin n → E) : A g⁻¹ *ᵥ (A g *ᵥ v) = v := by
  rw [mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, one_mulVec]

theorem IsMinimalStableSubspace₃.map [N.Normal] {U} (h : IsMinimalStableSubspace₃ N A U) (g : H) : IsMinimalStableSubspace₃ N A (U.map (A g).mulVecLin) := by
  have iv : ∀ g : H, ∀ U, IsStableUnderSubgroup₂ N A U → IsStableUnderSubgroup₂ N A (U.map (A g).mulVecLin) := fun g U h u hu => by
    rintro _ ⟨v, hv, rfl⟩
    have hu' : g⁻¹ * u * g ∈ N := by simpa using Subgroup.Normal.conj_mem inferInstance u hu g⁻¹
    refine ⟨_, h _ hu' v hv, ?_⟩
    simp only [mulVecLin_apply, mulVec_mulVec, ← map_mul]
    congr 2; group
  refine ⟨iv g U h.1, fun e => h.2.1 (eq_bot_iff.2 fun v hv => ?_), fun T t i => ?_⟩
  · have : A g *ᵥ v ∈ (⊥ : Submodule E _) := e ▸ ⟨v, hv, rfl⟩
    rw [← cancel A g v, (Submodule.mem_bot _).1 this]; simp
  · have c' := cancel A g⁻¹
    rw [inv_inv] at c'
    refine (h.2.2 (T.map (A g⁻¹).mulVecLin) ?_ (iv _ T i)).imp (fun e => ?_) fun e => ?_
    · rintro _ ⟨_, hv, rfl⟩
      obtain ⟨v, hv', rfl⟩ := t hv
      simpa [cancel A g, -mulVec_mulVec] using hv'
    · refine eq_bot_iff.2 fun v hv => ?_
      have : A g⁻¹ *ᵥ v ∈ (⊥ : Submodule E _) := e ▸ ⟨v, hv, rfl⟩
      rw [← c' v, (Submodule.mem_bot _).1 this]; simp
    · refine le_antisymm t ?_
      rintro _ ⟨v, hv, rfl⟩
      obtain ⟨w, hw, rfl⟩ : v ∈ T.map (A g⁻¹).mulVecLin := e ▸ hv
      simpa [c', -mulVec_mulVec] using hw

theorem restrictionNormalSemisimple_holds : TraceLimitStatements.RestrictionNormalSemisimple := by
  intro E H _ _ N _ n A hA U hU
  have hU' : IsStableUnderSubgroup₂ N A U := fun g hg v hv => hU ⟨g, hg⟩ v hv
  have top : sSup {U | IsMinimalStableSubspace₃ N A U} = ⊤ := by
    obtain ⟨W, w1, w2⟩ := hA (sSup {U | IsMinimalStableSubspace₃ N A U}) fun g v hv => by
      have : sSup {U | IsMinimalStableSubspace₃ N A U} ≤ (sSup {U | IsMinimalStableSubspace₃ N A U}).comap (A g).mulVecLin :=
        sSup_le fun T hT => Submodule.map_le_iff_le_comap.1 (le_sSup (hT.map g))
      exact this hv
    by_cases e : W = ⊥
    · simpa [e] using w2.2.eq_top
    · obtain ⟨T, t, m⟩ := ex_min (N := N) (A := A) (fun g _ => w1 g) e
      exact absurd (le_bot_iff.1 (w2.1 (le_sSup m) t)) m.2.1
  obtain ⟨C, ⟨a, b⟩, m⟩ := exists_maximal_of_wellFoundedGT (fun C => IsStableUnderSubgroup₂ N A C ∧ Disjoint U C)
    ⟨⊥, fun _ _ v hv => by simp [(Submodule.mem_bot _).1 hv], disjoint_bot_right⟩
  refine ⟨C, fun g v hv => a g g.2 v hv, b, codisjoint_iff.2 (eq_top_iff.2 (top ▸ sSup_le fun T hT => ?_))⟩
  rcases hT.2.2 (T ⊓ (U ⊔ C)) inf_le_left (hT.1.inf (hU'.sup a)) with e | e
  · have d : Disjoint (U ⊔ C) T := (disjoint_iff.2 e).symm
    exact (le_sup_right.trans (m ⟨a.sup hT.1, b.disjoint_sup_right_of_disjoint_sup_left d⟩ le_sup_left)).trans
      le_sup_right
  · exact inf_eq_left.1 e
end CliffordSemisimpleRestriction
end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace CharacterSquareModPower
theorem squareModPrimePow_pow {p : ℕ} [Fact p.Prime] (c : ℕ) (χ : G →* ℤ_[p]ˣ) (g : G) (e : ℕ) :
    ((TraceLimitStatements.sqm p c χ g ^ e : (ZMod (p ^ (c + 1)))ˣ) : ZMod (p ^ (c + 1))) =
      PadicInt.toZModPow (c + 1) ((χ (g ^ (2 * e)) : ℤ_[p]ˣ) : ℤ_[p]) := by
  simp [TraceLimitStatements.sqm, map_pow, pow_mul, Units.val_pow_eq_pow_val]
theorem dvd_of_cast {m N : ℕ} (h : ((N : ℕ) : ZMod m) = 1) (hN : ¬ m ∣ N - 1) : False := by
  apply hN
  have h1 : ((N : ℕ) : ZMod m) = ((1 : ℕ) : ZMod m) := by simpa using h
  rw [ZMod.natCast_eq_natCast_iff] at h1
  by_cases hN0 : 1 ≤ N
  · exact (Nat.modEq_iff_dvd' hN0).1 h1.symm
  · rw [show N - 1 = 0 by omega]; exact dvd_zero _
end CharacterSquareModPower
theorem cycBig_holds : TraceLimitStatements.CycBig := by
  intro F _ p _ χ c B hχ hB
  obtain ⟨w, hp, hw⟩ := hB
  obtain ⟨P, hPm, hPu⟩ := WeilDeligneTheory.exists_over F w
  obtain ⟨φ, hφ⟩ := WeilDeligneTheory.ex_frob F P
  have hov : TameTaylorWilesSystems.Ov w P := ⟨hPm, hPu⟩
  refine ⟨φ⁻¹, inv_mem hφ.1, ?_⟩
  intro e he heB h
  have h2 := CharacterSquareModPower.squareModPrimePow_pow c χ φ⁻¹ e
  rw [h, Units.val_one, NormFunctor.TwistedGramCongruence.chi_frob hχ hp hov hφ (2 * e)] at h2
  exact CharacterSquareModPower.dvd_of_cast (by simpa using h2.symm) (hw e he heB)
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace TraceLimit

theorem trLim_of (hR : TraceLimitStatements.RestrictionNormalSemisimple) (hCh : TraceLimitStatements.ChrBig) (hY : TraceLimitStatements.CycBig) (hI : TraceLimitStatements.IotaEx)
    (hRC : TraceLimitStatements.RhoCls) (hCo : TraceLimitStatements.Core) : FaceTraceLimitStatements.TrLim := by
  intro a b F _ _ p _ ι E₀ c j₀ S U _ E E' hE Kn K' k hK x J₁ J₂ f1 f2 X₁ X₂ ρ hFA hCyc hL0 hLL ha hb hBase hBig hEf hS hov hU
    hKn hK't hC hkill hmul hspan hint hfrob
  obtain ⟨χ, hχ⟩ := hCyc F p
  have hB1 : IsLargePrimeExponent F p c 1 := by
    obtain ⟨w, hw, he⟩ := hBig
    exact ⟨w, hw, fun e h0 h1 => he e h0 (h1.trans (Nat.one_le_iff_ne_zero.2 (by positivity)))⟩
  obtain ⟨a', b', A₁, A₂, N, ha', hb', hs1, hs2, hN, hNt, htr⟩ := hLL a b F p ι E₀ c j₀ S U E (fun _ => E') (fun _ => hE)
    K' k (fun n => (truncationReduction₂ E' (hK n)).comp (x n)) J₁ J₂ f1 f2 X₁ X₂ ha hb hBase hB1 hEf (fun n => ⟨hS n, hov n⟩) hU hK't
    (fun n o => by simp only [RingHom.comp_apply, hC n o]; rfl) hkill
  obtain ⟨ι', -, hιc⟩ := hI p U hL0 hU
  have : CharZero (UltraproductAlgebraicClosure p U) := (hL0 p U hU).2.2.1
  set s := TraceLimitStatements.sqm p c χ with hsdef
  obtain ⟨g₀, hg₀, hg₀e⟩ := hY F p χ c ((2 * (a + b)) ^ 2) hχ hBig
  obtain ⟨l, hl⟩ := hCh (UltraproductAlgebraicClosure p U) (ZMod (p ^ (c + 1)))ˣ (s g₀) ((2 * (a + b)) ^ 2) hg₀e
  let Γ' := (DifferenceKernelModification.dif F s).ker
  let ev : (ℕ → Gal F) →* G := ((Gal F).subtype).comp (Pi.evalMonoidHom (fun _ => Gal F) 0)
  let ψ : ↥Γ' →* (UltraproductAlgebraicClosure p U)ˣ := ((l.comp s).comp ev).comp Γ'.subtype
  have hψ : ∀ γ : ↥Γ', ψ γ = l (s ((γ : ℕ → Gal F) 0)) := fun γ => rfl
  refine ⟨Γ', a', b', A₁.comp Γ'.subtype, A₂.comp Γ'.subtype, ψ, ι', ha', hb', hR _ _ Γ' a' A₁ hs1, hR _ _ Γ' b' A₂ hs2,
    ?_, ?_, ?_⟩
  · intro e he0 he1 hψe
    have hm : (fun _ => ⟨g₀, hg₀⟩ : ℕ → Gal F) ∈ Γ' := (DifferenceKernelModification.mem_ker_dif F s _).2 fun n => rfl
    have := DFunLike.congr_fun hψe ⟨_, hm⟩
    rw [MonoidHom.pow_apply, hψ, MonoidHom.one_apply] at this
    exact hl e he0 he1 this
  · intro γ hγ
    have h0 : s ((γ : ℕ → Gal F) 0) ≠ 1 := fun h => hγ (by rw [hψ, h, map_one])
    have hall : ∀ n, s ((γ : ℕ → Gal F) n) ≠ 1 := fun n => by
      rw [(DifferenceKernelModification.mem_ker_dif F s _).1 γ.2 n]; exact h0
    exact hCo a b F p E₀ c S U E E' Kn K' hK x ρ χ a' b' A₁ A₂ N ι' γ hFA hL0 hBase hχ hov hU hK't hN hNt htr hιc hmul
      hint hfrob hall
  · intro γ
    obtain ⟨γ', hγ', hev⟩ := DifferenceKernelModification.modify F U s γ
    refine ⟨γ', hγ', hRC (a + b) p F U ρ (fun K => ?_) _ _ (fun n => (γ' n).2) (fun n => (γ n).2)
      (hev.mono fun n h => by simp [h])⟩
    obtain ⟨ρn, -, -, -, h3⟩ := hint K
    exact ⟨ρn, h3⟩
end TraceLimit

theorem trLim_holds (hCo : TraceLimitStatements.Core) : FaceTraceLimitStatements.TrLim :=
  TraceLimit.trLim_of CliffordSemisimpleRestriction.restrictionNormalSemisimple_holds CharacterLargeImage.chrBig cycBig_holds ComplexEmbeddingExistence.iotaEx SmallNormEquality.rhoCls hCo
end WeightedShifting
end
end
section
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace TruncationNormTransfer
variable {p : ℕ} [Fact p.Prime]

lemma norm_integers_le_one₂ {E' : Cf p} (t : OE E') : ‖(t : Ql p)‖ ≤ 1 := AutomorphyLiftingStatement.mem_padicClosureIntegers_iff_norm_le_one₂.1 (Subring.mem_inf.1 t.2).2

lemma norm_padicInt_cast_le_one (a : ℤ_[p]) : ‖(a : Ql p)‖ ≤ 1 := by
  have h := PadicInt.norm_le_one a
  simpa using h

lemma mk_norm {E' : Cf p} (k : ℕ) (o o' : OE E') (h : NormFunctor.mkT E' k o = NormFunctor.mkT E' k o') :
    ‖(o : Ql p) - (o' : Ql p)‖ ≤ ‖(p : Ql p)‖ ^ k := by
  have h' : o - o' ∈ Ideal.span {(p : OE E') ^ k} := Ideal.Quotient.eq.1 h
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 h'
  have e : (o : Ql p) - o' = (t : Ql p) * (p : Ql p) ^ k := by
    have := congrArg (fun z : OE E' => (z : Ql p)) ht
    simpa using this.symm
  rw [e, norm_mul, norm_pow]
  exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) (norm_integers_le_one₂ t)

lemma transfer {m k : ℕ} (H : Set G) (c : G →₀ ℤ_[p]) (hc : ∀ g ∈ c.support, g ∈ H)
    (A B : G → Matrix (Fin m) (Fin m) (Ql p)) (hAB : ∀ g ∈ H, ∀ i j, ‖A g i j - B g i j‖ ≤ ‖(p : Ql p)‖ ^ k)
    (hB : ∀ i j, ‖(c.sum fun g a => (a : Ql p) • B g) i j‖ ≤ ‖(p : Ql p)‖ ^ k) (i j : Fin m) :
    ‖(c.sum fun g a => (a : Ql p) • A g) i j‖ ≤ ‖(p : Ql p)‖ ^ k := by
  have e : (c.sum fun g a => (a : Ql p) • A g) i j =
      (c.sum fun g a => (a : Ql p) • B g) i j + (c.sum fun g a => (a : Ql p) • (A g - B g)) i j := by
    simp only [Finsupp.sum, Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun g _ => by ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hB i j) ?_)
  rw [Finsupp.sum, Matrix.sum_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg (norm_nonneg _) _) fun g hg => ?_
  rw [Matrix.smul_apply, smul_eq_mul, norm_mul, Matrix.sub_apply]
  calc ‖(c g : Ql p)‖ * ‖A g i j - B g i j‖ ≤ 1 * ‖(p : Ql p)‖ ^ k :=
        mul_le_mul (norm_padicInt_cast_le_one _) (hAB g (hc g hg) i j) (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

end TruncationNormTransfer
end WeightedShifting
end
end

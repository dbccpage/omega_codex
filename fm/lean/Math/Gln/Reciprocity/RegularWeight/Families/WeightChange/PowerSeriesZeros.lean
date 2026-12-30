import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing PowerSeries

noncomputable section
namespace PeriodModule
namespace PowerSeriesFiniteZeros
variable {p : ℕ} [Fact p.Prime] {E : Cf p}

theorem content {ϖ : OE E} (h1 : ‖(ϖ : Ql p)‖ < 1)
    (h2 : ∀ o : OE E, ‖(o : Ql p)‖ < 1 → ϖ ∣ o) {F : PowerSeries (OE E)} (hF : F ≠ 0) :
    ∃ (m : ℕ) (G : PowerSeries (OE E)), F = C (ϖ ^ m) * G ∧ G.map (residue (OE E)) ≠ 0 := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, coeff i F ≠ 0 := by
    by_contra hc
    simp only [not_exists, not_not] at hc
    exact hF (PowerSeries.ext fun n => by simpa using hc n)
  have hai : ((coeff i F : OE E) : Ql p) ≠ 0 := fun h => hi (Subtype.ext h)
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 hai) h1
  have hex : ∃ m, ¬ ∀ j, ϖ ^ m ∣ coeff j F := ⟨M, fun h => by
    have := norm_of_dvd (h i)
    simp only [SubmonoidClass.coe_pow, norm_pow] at this
    linarith⟩
  have hpos : Nat.find hex ≠ 0 := fun h => Nat.find_spec hex (by rw [h]; intro j; simp)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  have hQ : ∀ j, ϖ ^ m ∣ coeff j F := by
    by_contra hc
    exact Nat.find_min hex (by omega : m < Nat.find hex) hc
  have hnQ : ¬ ∀ j, ϖ ^ (m + 1) ∣ coeff j F := by
    have := Nat.find_spec hex
    rwa [hm] at this
  choose g hg using hQ
  refine ⟨m, PowerSeries.mk g, PowerSeries.ext fun n => ?_, ?_⟩
  · rw [coeff_C_mul, coeff_mk]
    exact hg n
  · intro hz
    apply hnQ
    intro j
    have hj : residue (OE E) (g j) = 0 := by
      have := congrArg (coeff j) hz
      simpa using this
    rw [residue_eq_zero_iff, mem_lam] at hj
    obtain ⟨c, hc⟩ := h2 _ hj
    exact ⟨c, by rw [hg j, hc]; ring⟩

theorem alg_C (e : PowerSeries (OE E) →ₐ[OE E] OE E) (a : OE E) : e (C a) = a := by
  have := e.commutes a
  rwa [PowerSeries.algebraMap_eq] at this

theorem eval_coe (e : PowerSeries (OE E) →ₐ[OE E] OE E) (P : Polynomial (OE E)) :
    e (P : PowerSeries (OE E)) = P.eval (e X) := by
  induction P using Polynomial.induction_on' with
  | add f g hf hg => rw [Polynomial.coe_add, map_add, hf, hg, Polynomial.eval_add]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow,
      Polynomial.coe_X, map_mul, map_pow, alg_C]
    simp

theorem zeros_fin (fd : FiniteDimensional ℚ_[p] E) {F : PowerSeries (OE E)} (hF : F ≠ 0) :
    {o : OE E | ∃ e : PowerSeries (OE E) →ₐ[OE E] OE E, e X = o ∧ e F = 0}.Finite := by
  classical
  obtain ⟨ϖ, h0, h1, h2⟩ := unif fd
  obtain ⟨m, G, rfl, hG⟩ := content h1 h2 hF
  have := complO' fd
  obtain ⟨P, U, H⟩ := PowerSeries.exists_isWeierstrassFactorization hG
  have hP : P ≠ 0 := H.isDistinguishedAt.monic.ne_zero
  refine (P.roots.toFinset.finite_toSet).subset ?_
  rintro o ⟨e, rfl, he⟩
  rw [H.eq_mul, map_mul, map_mul, eval_coe, alg_C] at he
  have hU : e U ≠ 0 := (H.isUnit.map e).ne_zero
  have hw : ϖ ^ m ≠ 0 := pow_ne_zero _ fun h => h0 (by simp [h])
  simp only [Finset.mem_coe, Multiset.mem_toFinset]
  refine (Polynomial.mem_roots hP).2 ?_
  rcases mul_eq_zero.1 he with h | h
  · exact absurd h hw
  · rcases mul_eq_zero.1 h with h | h
    · exact h
    · exact absurd h hU

end PowerSeriesFiniteZeros
end PeriodModule
end
end
section

open scoped Matrix

namespace PeriodModule
namespace DiagonalVecMulVec
variable {K : Type} [Field K] {m : ℕ}

theorem prod_succ (α : Fin m → K) (j : Fin m) :
    (∏ l : Fin m, if l.val < j.succ.val then α l else 1) =
      (∏ l : Fin m, if l.val < j.castSucc.val then α l else 1) * α j := by
  have e : ∀ l : Fin m, (if l.val < j.succ.val then α l else 1) =
      (if l.val < j.castSucc.val then α l else 1) * (if l = j then α l else 1) := by
    intro l
    by_cases h : l = j
    · subst h; simp
    · have h' : l.val ≠ j.val := fun e => h (Fin.ext e)
      simp only [Fin.val_succ, Fin.val_castSucc, h, if_false, mul_one]
      by_cases hl : l.val < j.val
      · rw [if_pos (by omega), if_pos hl]
      · rw [if_neg (by omega), if_neg hl]
  rw [Finset.prod_congr rfl (fun l _ => e l), Finset.prod_mul_distrib, Finset.prod_ite_eq']
  simp

theorem diag_ne {T : Matrix (Fin m) (Fin m) K} (hT : T.BlockTriangular id) (hd : T.det ≠ 0) (j : Fin m) :
    T j j ≠ 0 := by
  rw [Matrix.det_of_upperTriangular hT] at hd
  exact (Finset.prod_ne_zero_iff.1 hd) j (Finset.mem_univ j)

theorem diag (α : Fin m → K) {T : Matrix (Fin m) (Fin m) K} (hT : T.BlockTriangular id) (hd : T.det ≠ 0)
    (h : ∀ j : Fin m, (∏ l : Fin m, if l.val < j.castSucc.val then α l else 1) * T j j =
      ∏ l : Fin m, if l.val < j.succ.val then α l else 1) (j : Fin m) : α j = T j j ∧ T j j ≠ 0 := by
  have hP : ∀ k, k ≤ m → (∏ l : Fin m, if l.val < k then α l else 1) ≠ 0 := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have e := h ⟨k, by omega⟩
      simp only [Fin.val_castSucc, Fin.val_succ] at e
      rw [← e]
      exact mul_ne_zero (ih (by omega)) (diag_ne hT hd _)
  refine ⟨?_, diag_ne hT hd j⟩
  have e := h j
  rw [prod_succ] at e
  exact (mul_left_cancel₀ (hP _ (by simp only [Fin.val_castSucc]; omega)) e).symm

theorem det_zero (A : Matrix (Fin m) (Fin m) K) (Y : GL (Fin m) K)
    (hT : (Y⁻¹.val * A * Y.val).BlockTriangular id) (j : Fin m) :
    (A - (Y⁻¹.val * A * Y.val) j j • (1 : Matrix (Fin m) (Fin m) K)).det = 0 := by
  set T := Y⁻¹.val * A * Y.val
  set c := T j j
  have e : Y⁻¹.val * (A - c • (1 : Matrix (Fin m) (Fin m) K)) * Y.val = T - c • 1 := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Units.inv_mul]
  have hT' : (T - c • (1 : Matrix (Fin m) (Fin m) K)).BlockTriangular id := by
    intro a b hab
    have hne : a ≠ b := fun e => by subst e; exact lt_irrefl _ hab
    simp [Matrix.sub_apply, hT hab, Matrix.one_apply_ne hne]
  rw [← Matrix.det_units_conj' Y, e, Matrix.det_of_upperTriangular hT']
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [c])

theorem eig_right (A : Matrix (Fin m) (Fin m) K) (Y : GL (Fin m) K)
    (hT : (Y⁻¹.val * A * Y.val).BlockTriangular id) (j : Fin m) :
    ∃ u : Fin m → K, u ≠ 0 ∧ A *ᵥ u = (Y⁻¹.val * A * Y.val) j j • u := by
  obtain ⟨u, hu, e⟩ := Matrix.exists_mulVec_eq_zero_iff.2 (det_zero A Y hT j)
  refine ⟨u, hu, ?_⟩
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at e
  exact e

theorem eig_left (A : Matrix (Fin m) (Fin m) K) (Y : GL (Fin m) K)
    (hT : (Y⁻¹.val * A * Y.val).BlockTriangular id) (j : Fin m) :
    ∃ v : Fin m → K, v ≠ 0 ∧ v ᵥ* A = (Y⁻¹.val * A * Y.val) j j • v := by
  obtain ⟨v, hv, e⟩ := Matrix.exists_vecMul_eq_zero_iff.2 (det_zero A Y hT j)
  refine ⟨v, hv, ?_⟩
  rw [Matrix.vecMul_sub, Matrix.vecMul_smul, Matrix.vecMul_one, sub_eq_zero] at e
  exact e

theorem mul_vecMulVec_of_mulVec_eq_smul {A : Matrix (Fin m) (Fin m) K} {u v : Fin m → K} {c : K} (hu : A *ᵥ u = c • u) :
    A * Matrix.vecMulVec u v = c • Matrix.vecMulVec u v := by
  ext i j
  have e := congrFun hu i
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at e
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← mul_assoc, ← e, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem vecMulVec_mul_of_vecMul_eq_smul {A : Matrix (Fin m) (Fin m) K} {u v : Fin m → K} {c : K} (hv : v ᵥ* A = c • v) :
    Matrix.vecMulVec u v * A = c • Matrix.vecMulVec u v := by
  ext i j
  have e := congrFun hv j
  simp only [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul] at e
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul]
  rw [mul_left_comm, ← e, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem vecMulVec_ne_zero_of_ne_zero {u v : Fin m → K} (hu : u ≠ 0) (hv : v ≠ 0) : Matrix.vecMulVec u v ≠ 0 := by
  intro h
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hu
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hv
  have := congrFun (congrFun h i) j
  simp only [Matrix.vecMulVec_apply, Matrix.zero_apply] at this
  exact mul_ne_zero hi hj this

end DiagonalVecMulVec
end PeriodModule
end

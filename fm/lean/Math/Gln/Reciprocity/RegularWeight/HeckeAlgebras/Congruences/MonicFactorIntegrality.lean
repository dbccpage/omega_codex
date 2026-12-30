import Mathlib
import Gln.ForMathlib.Compatibility.ShortNames
section
noncomputable section
namespace WeightedShifting
namespace LyingOverStatements
def LyingOverKillingIdeal : Prop := ∀ (A B K : Type) [CommRing A] [CommRing B] [Field K] [IsAlgClosed K] [Algebra A B] [Algebra.IsIntegral A B]
  (φ : A →+* K) (J : Ideal B), (∀ a, algebraMap A B a ∈ J → φ a = 0) →
  ∃ ψ : B →+* K, (∀ a, ψ (algebraMap A B a) = φ a) ∧ ∀ b ∈ J, ψ b = 0
def FactorCoefficientsIntegral : Prop := ∀ a b : ℕ, ∃ D : ℕ, ∀ (R : Type) [CommRing R] (T : Subring R) (u v : ℕ → R), u 0 = 1 → v 0 = 1 →
  (∀ k, (∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1), if i + j = k then u i * v j else 0) ∈ T) →
  ∀ i, 0 < i → i ≤ a → ∃ P : Polynomial T, P.Monic ∧ P.natDegree ≤ D ∧ Polynomial.aeval (u i) P = 0
end LyingOverStatements
end WeightedShifting
end
end
section
noncomputable section
open Polynomial
namespace WeightedShifting
namespace UniversalFactorCoefficients
open LyingOverStatements
def cv {R : Type} [CommRing R] (a b : ℕ) (u v : ℕ → R) (k : ℕ) : R :=
  ∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1), if i + j = k then u i * v j else 0
def gp {R : Type} [CommRing R] (a : ℕ) (u : ℕ → R) : R[X] := ∑ i ∈ Finset.range (a + 1), C (u i) * X ^ (a - i)
theorem reversedPolynomial_mul {R : Type} [CommRing R] (a b : ℕ) (u v : ℕ → R) :
    gp a u * gp b v = gp (a + b) (cv a b u v) := by
  have h1 : ∀ k, C (cv a b u v k) * X ^ (a + b - k) = ∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1),
      if i + j = k then C (u i * v j) * X ^ (a + b - k) else 0 := by
    intro k; simp only [cv, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  rw [gp, gp, gp, Finset.sum_mul_sum]
  simp_rw [h1]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range] at hi hj
  rw [if_pos (by simp only [Finset.mem_range]; omega), C_mul, show a + b - (i + j) = (a - i) + (b - j) by omega, pow_add]
  ring
theorem reversedPolynomial_coeff {R : Type} [CommRing R] (a : ℕ) (u : ℕ → R) (m : ℕ) (hm : m ≤ a) : (gp a u).coeff m = u (a - m) := by
  rw [gp, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single (a - m)]
  · rw [if_pos (by omega)]
  · intro i hi hne; rw [if_neg]; simp only [Finset.mem_range] at hi; omega
  · intro h; simp only [Finset.mem_range] at h; omega
theorem natDegree_gp_le {R : Type} [CommRing R] (a : ℕ) (u : ℕ → R) : (gp a u).natDegree ≤ a :=
  natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le _ _)
theorem reversedPolynomial_monic {R : Type} [CommRing R] (a : ℕ) (u : ℕ → R) (hu : u 0 = 1) : (gp a u).Monic :=
  monic_of_natDegree_le_of_coeff_eq_one a (natDegree_gp_le a u) (by rw [reversedPolynomial_coeff a u a le_rfl, Nat.sub_self, hu])
theorem reversedPolynomial_map {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (a : ℕ) (u : ℕ → R) :
    (gp a u).map f = gp a (fun i => f (u i)) := by
  simp [gp, Polynomial.map_sum]
theorem convolution_zero_eq_one {R : Type} [CommRing R] (a b : ℕ) (u v : ℕ → R) (hu : u 0 = 1) (hv : v 0 = 1) : cv a b u v 0 = 1 := by
  rw [cv, Finset.sum_eq_single 0, Finset.sum_eq_single 0]
  · simp [hu, hv]
  · intro j _ hj; rw [if_neg (by omega)]
  · intro h; simp at h
  · intro i _ hi; refine Finset.sum_eq_zero fun j _ => ?_; rw [if_neg (by omega)]
  · intro h; simp at h
end UniversalFactorCoefficients
end WeightedShifting
end
end
section
noncomputable section
open Polynomial
namespace WeightedShifting
namespace UniversalFactorIntegrality
open LyingOverStatements UniversalFactorCoefficients
abbrev UniversalFactorRing (a b : ℕ) : Type := MvPolynomial (Fin a ⊕ Fin b) ℤ
def uu (a b i : ℕ) : UniversalFactorRing a b :=
  if h : 0 < i ∧ i ≤ a then MvPolynomial.X (Sum.inl ⟨i - 1, by omega⟩) else if i = 0 then 1 else 0
def vu (a b j : ℕ) : UniversalFactorRing a b :=
  if h : 0 < j ∧ j ≤ b then MvPolynomial.X (Sum.inr ⟨j - 1, by omega⟩) else if j = 0 then 1 else 0
abbrev ProductCoefficientRing : Type := MvPolynomial ℕ ℤ
def eps (a b : ℕ) : ProductCoefficientRing →+* UniversalFactorRing a b := MvPolynomial.eval₂Hom (Int.castRingHom _) (cv a b (uu a b) (vu a b))
def pe (a b : ℕ) : ProductCoefficientRing[X] := gp (a + b) (fun k => if k = 0 then 1 else MvPolynomial.X k)
theorem uu0 (a b : ℕ) : uu a b 0 = 1 := by simp [uu]
theorem vu0 (a b : ℕ) : vu a b 0 = 1 := by simp [vu]
theorem universalProduct_map (a b : ℕ) : (pe a b).map (eps a b) = gp a (uu a b) * gp b (vu a b) := by
  rw [pe, reversedPolynomial_map, reversedPolynomial_mul]
  congr 1; funext k
  by_cases hk : k = 0
  · subst hk; simp [convolution_zero_eq_one _ _ _ _ (uu0 a b) (vu0 a b)]
  · simp [hk, eps]
theorem uInt (a b i : ℕ) (hi : 0 < i ∧ i ≤ a) : ∃ P₀ : ProductCoefficientRing[X], P₀.Monic ∧ P₀.eval₂ (eps a b) (uu a b i) = 0 := by
  letI : Algebra ProductCoefficientRing (UniversalFactorRing a b) := (eps a b).toAlgebra
  have h := isIntegral_coeff_of_dvd (pe a b) (gp a (uu a b)) (reversedPolynomial_monic _ _ (by simp)) (reversedPolynomial_monic _ _ (uu0 a b))
    ⟨gp b (vu a b), universalProduct_map a b⟩ (a - i)
  rw [reversedPolynomial_coeff _ _ _ (Nat.sub_le _ _), Nat.sub_sub_self hi.2] at h
  obtain ⟨P₀, hm, he⟩ := h
  exact ⟨P₀, hm, he⟩
section spec
variable {R : Type} [CommRing R] (a b : ℕ) (u v : ℕ → R)
def sg : UniversalFactorRing a b →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) (Sum.elim (fun i => u (i + 1)) (fun j => v (j + 1)))
theorem sg_uu_eq (hu : u 0 = 1) (i : ℕ) (hi : i ≤ a) : sg a b u v (uu a b i) = u i := by
  rcases Nat.eq_zero_or_pos i with rfl | h
  · simp [uu, hu]
  · rw [uu, dif_pos ⟨h, hi⟩]; simp only [sg, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, Sum.elim_inl]
    congr 1; omega
theorem sg_vu_eq (hv : v 0 = 1) (j : ℕ) (hj : j ≤ b) : sg a b u v (vu a b j) = v j := by
  rcases Nat.eq_zero_or_pos j with rfl | h
  · simp [vu, hv]
  · rw [vu, dif_pos ⟨h, hj⟩]; simp only [sg, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, Sum.elim_inr]
    congr 1; omega
theorem sg_cv_eq_cv (hu : u 0 = 1) (hv : v 0 = 1) (k : ℕ) : sg a b u v (cv a b (uu a b) (vu a b) k) = cv a b u v k := by
  simp only [cv, map_sum]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  simp only [Finset.mem_range] at hi hj
  split_ifs
  · rw [map_mul, sg_uu_eq a b u v hu i (by omega), sg_vu_eq a b u v hv j (by omega)]
  · exact map_zero _
end spec
theorem spec (a b i : ℕ) (hi : i ≤ a) (P₀ : ProductCoefficientRing[X]) (hm : P₀.Monic) (he : P₀.eval₂ (eps a b) (uu a b i) = 0)
    (R : Type) [CommRing R] (T : Subring R) (u v : ℕ → R) (hu : u 0 = 1) (hv : v 0 = 1) (hT : ∀ k, cv a b u v k ∈ T) :
    ∃ P : T[X], P.Monic ∧ P.natDegree ≤ P₀.natDegree ∧ aeval (u i) P = 0 := by
  let τ : ProductCoefficientRing →+* T := MvPolynomial.eval₂Hom (Int.castRingHom T) (fun k => ⟨cv a b u v k, hT k⟩)
  have hτ : T.subtype.comp τ = (sg a b u v).comp (eps a b) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [τ, eps]
    · intro k; simp [τ, eps, ← sg_cv_eq_cv a b u v hu hv]
  refine ⟨P₀.map τ, hm.map τ, natDegree_map_le, ?_⟩
  rw [aeval_def, eval₂_map]
  have : (algebraMap T R).comp τ = (sg a b u v).comp (eps a b) := hτ
  rw [this, ← sg_uu_eq a b u v hu i hi, ← hom_eval₂, he, map_zero]
theorem uFac_holds : FactorCoefficientsIntegral := by
  intro a b
  have hI : ∀ i : ℕ, ∃ P₀ : ProductCoefficientRing[X], (0 < i ∧ i ≤ a) → P₀.Monic ∧ P₀.eval₂ (eps a b) (uu a b i) = 0 := by
    intro i
    by_cases h : 0 < i ∧ i ≤ a
    · obtain ⟨P₀, h1, h2⟩ := uInt a b i h; exact ⟨P₀, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose P₀ hP₀ using hI
  refine ⟨(Finset.range (a + 1)).sup fun i => (P₀ i).natDegree, ?_⟩
  intro R _ T u v hu hv hT i hi0 hia
  obtain ⟨P, hm, hd, he⟩ := spec a b i hia (P₀ i) (hP₀ i ⟨hi0, hia⟩).1 (hP₀ i ⟨hi0, hia⟩).2 R T u v hu hv hT
  exact ⟨P, hm, hd.trans (Finset.le_sup (f := fun i => (P₀ i).natDegree) (Finset.mem_range.2 (by omega))), he⟩
end UniversalFactorIntegrality
end WeightedShifting
end
end
section
noncomputable section
open Polynomial
namespace WeightedShifting
namespace ProductIntegrality
theorem piInt {R : ℕ → Type} [∀ n, CommRing (R n)] (T : ∀ n, Subring (R n)) (A : Subring (∀ n, R n))
    (hA : ∀ f, (∀ n, f n ∈ T n) → f ∈ A) (D : ℕ) (f : ∀ n, R n)
    (hf : ∀ n, ∃ P : (T n)[X], P.Monic ∧ P.natDegree ≤ D ∧ aeval (f n) P = 0) : IsIntegral A f := by
  choose P hm hd he using hf
  let P' : ∀ n, (T n)[X] := fun n => P n * X ^ (D - (P n).natDegree)
  have hd' : ∀ n, (P' n).natDegree ≤ D := fun n => natDegree_mul_le.trans (by
    have := hd n; have := natDegree_X_pow_le (R := T n) (D - (P n).natDegree); omega)
  have hc : ∀ n, (P' n).coeff D = 1 := fun n => by
    have h := coeff_mul_X_pow (P n) (D - (P n).natDegree) (P n).natDegree
    rw [show (P n).natDegree + (D - (P n).natDegree) = D by have := hd n; omega] at h
    exact h.trans (hm n).coeff_natDegree
  have he' : ∀ n, aeval (f n) (P' n) = 0 := fun n => by simp [P', he n]
  let c : ℕ → A := fun k => ⟨fun n => ((P' n).coeff k : R n), hA _ fun n => ((P' n).coeff k).2⟩
  have cD : c D = 1 := by
    apply Subtype.ext; funext n
    simp [c, hc n]
  refine ⟨∑ k ∈ Finset.range (D + 1), C (c k) * X ^ k, ?_, ?_⟩
  · refine monic_of_natDegree_le_of_coeff_eq_one D
      (natDegree_sum_le_of_forall_le _ _ fun k hk => (natDegree_C_mul_X_pow_le _ _).trans
        (by simp only [Finset.mem_range] at hk; omega)) ?_
    rw [finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single D]
    · rw [if_pos rfl, cD]
    · intro k _ hk; rw [if_neg (Ne.symm hk)]
    · intro h; simp at h
  · rw [eval₂_finset_sum]
    funext n
    have e := he' n
    rw [aeval_eq_sum_range' (Nat.lt_succ_of_le (hd' n))] at e
    rw [Finset.sum_apply]
    refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) e
    simp only [eval₂_mul, eval₂_C, eval₂_X_pow, Pi.mul_apply, Pi.pow_apply, Algebra.smul_def]
    rfl
end ProductIntegrality
end WeightedShifting
end
end
section
noncomputable section
namespace WeightedShifting
namespace AbstractLyingOver
open LyingOverStatements
theorem lyAbs : LyingOverKillingIdeal := by
  intro A B K _ _ _ _ _ _ φ J hJ
  classical
  haveI : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  obtain ⟨Q, hJQ, hQ, hQP⟩ := CompatibilityTheory.Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker φ) J (fun a ha => hJ a ha)
  set P := Q.comap (algebraMap A B) with hP
  haveI : P.IsPrime := Ideal.IsPrime.comap _
  let φ' : A ⧸ P →+* K := Ideal.Quotient.lift P φ (fun a ha => by rw [hQP] at ha; exact ha)
  have hφ' : Function.Injective φ' := by
    intro x y hxy
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [Ideal.Quotient.eq, hQP, RingHom.mem_ker, map_sub, sub_eq_zero]
    exact hxy
  letI : Algebra (A ⧸ P) K := φ'.toAlgebra
  haveI : Module.IsTorsionFree (A ⧸ P) (B ⧸ Q) :=
    Module.isTorsionFree_iff_algebraMap_injective.2 Ideal.algebraMap_quotient_injective
  haveI : Module.IsTorsionFree (A ⧸ P) K := Module.isTorsionFree_iff_algebraMap_injective.2 hφ'
  haveI : Algebra.IsAlgebraic (A ⧸ P) (B ⧸ Q) := Algebra.IsIntegral.isAlgebraic
  let L : B ⧸ Q →ₐ[A ⧸ P] K := IsAlgClosed.lift
  refine ⟨L.toRingHom.comp (Ideal.Quotient.mk Q), fun a => ?_, fun b hb => ?_⟩
  · show L (Ideal.Quotient.mk Q (algebraMap A B a)) = φ a
    have : Ideal.Quotient.mk Q (algebraMap A B a) = algebraMap (A ⧸ P) (B ⧸ Q) (Ideal.Quotient.mk P a) := rfl
    rw [this, L.commutes]; rfl
  · show L (Ideal.Quotient.mk Q b) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.2 (hJQ hb), map_zero]
end AbstractLyingOver
end WeightedShifting
end
end
section
open Polynomial
noncomputable section
namespace AutomorphicCohomology
namespace BezoutCancellation
variable {A : Type} [CommRing A]

theorem eq_of_bezout_of_mul_eq_mul (χ₁ χ₂ H P' : A[X]) (hP : P'.Monic) (h2 : χ₂.Monic) (hd : χ₂.natDegree = P'.natDegree)
    (hb : ∃ a b : A[X], a * P' + b * χ₁ = 1) (he : χ₁ * χ₂ = H * P') : χ₁ = H := by
  cases subsingleton_or_nontrivial A
  · exact Subsingleton.elim _ _
  obtain ⟨a, b, hab⟩ := hb
  have hD : χ₂ = P' * (a * χ₂ + b * H) := by
    calc χ₂ = χ₂ * (a * P' + b * χ₁) := by rw [hab, mul_one]
      _ = P' * (a * χ₂) + b * (χ₁ * χ₂) := by ring
      _ = P' * (a * χ₂ + b * H) := by rw [he]; ring
  set D := a * χ₂ + b * H with hDdef
  have hD0 : D ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hD; exact h2.ne_zero hD
  have hdeg : χ₂.natDegree = P'.natDegree + D.natDegree := by
    rw [hD]; exact hP.natDegree_mul' hD0
  have hD1 : D.natDegree = 0 := by omega
  have hDc : D = C (D.coeff 0) := eq_C_of_natDegree_eq_zero hD1
  have hcoef : χ₂.coeff P'.natDegree = P'.coeff P'.natDegree * D.coeff 0 := by
    rw [hD, hDc, coeff_mul_C, coeff_C_zero]
  have hd1 : D.coeff 0 = 1 := by
    have e1 : χ₂.coeff P'.natDegree = 1 := by rw [← hd]; exact h2.coeff_natDegree
    rw [e1, hP.coeff_natDegree, one_mul] at hcoef
    exact hcoef.symm
  have hχ : χ₂ = P' := by rw [hD, hDc, hd1, C_1, mul_one]
  rw [hχ] at he
  have hz : P' * (χ₁ - H) = 0 := by rw [mul_sub, mul_comm P' χ₁, he]; ring
  exact sub_eq_zero.1 (hP.mul_right_eq_zero_iff.1 hz)

end BezoutCancellation
end AutomorphicCohomology
end
end
section
open Polynomial Matrix
noncomputable section
namespace AutomorphicCohomology
namespace TwoBlockDiagonalCharpoly
variable {A B : Type} [CommRing A] [CommRing B] {m : ℕ}

def bd (X Y : Matrix (Fin m) (Fin m) A) : Matrix (Fin (m + m)) (Fin (m + m)) A :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks X 0 0 Y)

theorem fromBlocks_pow (X Y : Matrix (Fin m) (Fin m) A) (k : ℕ) :
    (Matrix.fromBlocks X 0 0 Y) ^ k = Matrix.fromBlocks (X ^ k) 0 0 (Y ^ k) := by
  induction k with
  | zero => simp [Matrix.fromBlocks_one]
  | succ k ih => rw [pow_succ, ih, Matrix.fromBlocks_multiply]; simp [pow_succ]

theorem bd_pow (X Y : Matrix (Fin m) (Fin m) A) (k : ℕ) : bd X Y ^ k = bd (X ^ k) (Y ^ k) := by
  unfold bd
  rw [← fromBlocks_pow]
  simp only [Matrix.reindex_apply]
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, pow_succ, Matrix.submatrix_mul_equiv]

theorem bd_trace (X Y : Matrix (Fin m) (Fin m) A) : (bd X Y).trace = X.trace + Y.trace := by
  unfold bd Matrix.trace
  rw [← finSumFinEquiv.sum_comp]
  simp [Fintype.sum_sum_type, Matrix.diag]

theorem bd_trace_pow (X Y : Matrix (Fin m) (Fin m) A) (k : ℕ) :
    (bd X Y ^ k).trace = (X ^ k).trace + (Y ^ k).trace := by
  rw [bd_pow, bd_trace]

theorem bd_charpoly (X Y : Matrix (Fin m) (Fin m) A) : (bd X Y).charpoly = X.charpoly * Y.charpoly := by
  unfold bd
  rw [Matrix.charpoly_reindex, Matrix.charpoly_fromBlocks_zero₁₂]

theorem bd_map (f : A →+* B) (X Y : Matrix (Fin m) (Fin m) A) : (bd X Y).map f = bd (X.map f) (Y.map f) := by
  unfold bd
  ext i j
  simp only [Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  rcases (finSumFinEquiv.symm i) with a | a <;> rcases (finSumFinEquiv.symm j) with b | b <;> simp

end TwoBlockDiagonalCharpoly
end AutomorphicCohomology
end
end

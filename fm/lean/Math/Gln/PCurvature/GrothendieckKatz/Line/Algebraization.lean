import Gln.PCurvature.GrothendieckKatz.Line.Conjugates
import Gln.PCurvature.GrothendieckKatz.Line.Poles
import Gln.PCurvature.GrothendieckKatz.Line.Krull

noncomputable section

open Polynomial
open scoped PowerSeries RatFunc
open scoped Matrix

namespace GrothendieckKatz

namespace Algebraization

variable {k R S ι : Type} [Field k] [CommRing R] [CommRing S]

def IsSeriesSolution [Fintype ι] (Q : R[X]) (B : Matrix ι ι R[X]) (v : ι → R⟦X⟧) : Prop :=
  ∀ i, (Q : R⟦X⟧) * PowerSeries.derivative (R := R) (v i) = ∑ j, (B i j : R⟦X⟧) * v j

theorem map_derivative (φ : R →+* S) (f : R⟦X⟧) :
    PowerSeries.map φ (PowerSeries.derivative (R := R) f) =
      PowerSeries.derivative (R := S) (PowerSeries.map φ f) := by
  ext m
  simp [PowerSeries.coeff_derivative]

theorem IsSeriesSolution.map [Fintype ι] {Q : R[X]} {B : Matrix ι ι R[X]} {v : ι → R⟦X⟧}
    (hv : IsSeriesSolution Q B v) (φ : R →+* S) :
    IsSeriesSolution (Q.map φ) (B.map (Polynomial.map φ)) fun i => PowerSeries.map φ (v i) := by
  intro i
  simpa only [map_mul, map_sum, map_derivative, Matrix.map_apply, polynomial_map_coe] using
    congrArg (PowerSeries.map φ) (hv i)

def scaledDerivative (Q : R[X]) (y : R⟦X⟧) (j : ℕ) : R⟦X⟧ :=
  (Q : R⟦X⟧) ^ j * (PowerSeries.derivative (R := R))^[j] y

theorem map_scaledDerivative (φ : R →+* S) (Q : R[X]) (y : R⟦X⟧) (j : ℕ) :
    PowerSeries.map φ (scaledDerivative Q y j) =
      scaledDerivative (Q.map φ) (PowerSeries.map φ y) j := by
  have h : Function.Semiconj (PowerSeries.map φ) (PowerSeries.derivative (R := R))
      (PowerSeries.derivative (R := S)) := map_derivative φ
  simp only [scaledDerivative, map_mul, map_pow, polynomial_map_coe, h.iterate_right j y]

theorem mul_derivative_scaledDerivative (Q : R[X]) (y : R⟦X⟧) (j : ℕ) :
    (Q : R⟦X⟧) * PowerSeries.derivative (R := R) (scaledDerivative Q y j) =
      scaledDerivative Q y (j + 1) +
        ((C (j : R) * derivative Q : R[X]) : R⟦X⟧) * scaledDerivative Q y j := by
  have hpow : (Q : R⟦X⟧) * PowerSeries.derivative (R := R) ((Q : R⟦X⟧) ^ j) =
      ((C (j : R) * derivative Q : R[X]) : R⟦X⟧) * (Q : R⟦X⟧) ^ j := by
    rw [PowerSeries.derivative_pow, PowerSeries.derivative_coe, Polynomial.coe_mul,
      Polynomial.coe_C, map_natCast]
    cases j with
    | zero => simp
    | succ j => rw [Nat.add_sub_cancel]; ring
  simp only [scaledDerivative, Derivation.leibniz, smul_eq_mul, Function.iterate_succ_apply']
  linear_combination (PowerSeries.derivative (R := R))^[j] y * hpow

section Equation

variable {ν : ℕ} {Q : R[X]} {b : Fin (ν + 1) → R[X]} {y : R⟦X⟧}

def systemMatrix (Q : R[X]) (b : Fin (ν + 1) → R[X]) : Matrix (Fin (ν + 1)) (Fin (ν + 1)) R[X] :=
  (companion b)ᵀ + Matrix.diagonal fun j : Fin (ν + 1) => C ((j : ℕ) : R) * derivative Q

theorem sum_companion_mul (hy : IsFuchsianEquation Q b y) (i : Fin (ν + 1)) :
    ∑ j, ((companion b j i : R[X]) : R⟦X⟧) * scaledDerivative Q y j =
      scaledDerivative Q y (i + 1) := by
  induction i using Fin.lastCases with
  | last => simpa [companion, scaledDerivative] using hy.eq.symm
  | cast i =>
    rw [Fintype.sum_eq_single i.succ]
    · simp [companion]
    · intro j hj
      have hji : (j : ℕ) ≠ i + 1 := fun h => hj (Fin.ext h)
      simp [companion, hji]

theorem isSeriesSolution_systemMatrix (hy : IsFuchsianEquation Q b y) :
    IsSeriesSolution Q (systemMatrix Q b) fun j => scaledDerivative Q y j := by
  intro i
  simp only [systemMatrix, Matrix.add_apply, Matrix.transpose_apply, Polynomial.coe_add, add_mul,
    Finset.sum_add_distrib, sum_companion_mul hy, mul_derivative_scaledDerivative]
  rw [Fintype.sum_eq_single i, Matrix.diagonal_apply_eq]
  intro j hj
  simp [Matrix.diagonal_apply_ne' _ hj]

theorem isFuchsianAtInfinity_companion (hy : IsFuchsianEquation Q b y) :
    IsFuchsianAtInfinity Q (companion b)ᵀ fun j => (j : ℕ) * (Q.natDegree - 1) := by
  intro i j m hm
  have hpos := hy.pos
  suffices h : m + j * (Q.natDegree - 1) ≤ (i + 1) * (Q.natDegree - 1) by
    rw [add_mul] at h
    beta_reduce
    omega
  simp only [Matrix.transpose_apply, companion, Matrix.of_apply] at hm
  split_ifs at hm with hi hj
  · refine (Nat.add_le_add_right ((le_natDegree_of_ne_zero hm).trans (hy.degree j)) _).trans ?_
    rw [← add_mul, Nat.sub_add_cancel j.2.le, hi, Fin.val_last]
  · obtain rfl : m = 0 := by simpa using le_natDegree_of_ne_zero hm
    rw [zero_add, hj]
  · simp at hm

theorem isFuchsianAtInfinity_systemMatrix (hy : IsFuchsianEquation Q b y) :
    IsFuchsianAtInfinity Q (systemMatrix Q b) fun j => (j : ℕ) * (Q.natDegree - 1) := by
  intro i j m hm
  by_cases hc : ((companion b)ᵀ i j).coeff m = 0
  · rw [systemMatrix, Matrix.add_apply, coeff_add, hc, zero_add, Matrix.diagonal_apply] at hm
    split_ifs at hm with hij
    · rw [coeff_C_mul, coeff_derivative] at hm
      have hdeg := le_natDegree_of_ne_zero (left_ne_zero_of_mul (right_ne_zero_of_mul hm))
      subst hij
      omega
    · simp at hm
  · exact isFuchsianAtInfinity_companion hy i j m hc

end Equation

section TensorPower

variable [Fintype ι] [DecidableEq ι] {Q : R[X]} {B : Matrix ι ι R[X]} {w : ι → ℕ}

theorem tensorPowerLie_map (φ : R →+* S) (n : ℕ) (N : Matrix ι ι R) :
    tensorPowerLie n (N.map φ) = (tensorPowerLie n N).map φ := by
  ext s t
  simp only [tensorPowerLie, Matrix.map_apply, Matrix.of_apply, map_sum, apply_ite φ, map_zero]

theorem isFuchsianAtInfinity_tensorPowerLie (hB : IsFuchsianAtInfinity Q B w) (n : ℕ) :
    IsFuchsianAtInfinity Q (tensorPowerLie n B) fun s => ∑ a, w (s a) := by
  intro s t m hm
  simp only [tensorPowerLie, Matrix.of_apply, finsetSum_coeff] at hm
  obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  split_ifs at hj with ht
  · have hdeg := hB _ _ _ hj
    have hrest : ∑ c ∈ Finset.univ.erase a, w (t c) = ∑ c ∈ Finset.univ.erase a, w (s c) :=
      Finset.sum_congr rfl fun c hc => by
        rw [ht, Function.update_of_ne (Finset.ne_of_mem_erase hc)]
    simp only [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
    rw [hrest, ht, Function.update_self]
    omega
  · simp at hj

theorem exists_pole_bound_tensorPowerLie [Algebra ℚ R] (𝔪 : Ideal R) [𝔪.IsMaximal] (hQ : Q.Monic)
    (hsep : Q.Separable) (hB : IsFuchsianAtInfinity Q B w) (d : ℕ) :
    ∃ c δ : ℕ, ∀ j ≤ d, ∀ (N : ℕ) (h : (R ⧸ 𝔪 ^ N)[X]) (u : (Fin j → ι) → (R ⧸ 𝔪 ^ N)[X]),
      h.Monic → IsRationalSolution (Q.map (Ideal.Quotient.mk _))
        (tensorPowerLie j (B.map (Polynomial.map (Ideal.Quotient.mk _)))) h u →
      ∀ s, ∃ P : (R ⧸ 𝔪 ^ N)[X], P.natDegree ≤ δ ∧
        Q.map (Ideal.Quotient.mk _) ^ c * u s = h * P := by
  choose c δ hbound using fun j =>
    exists_pole_bound 𝔪 hQ hsep (isFuchsianAtInfinity_tensorPowerLie hB j)
  refine ⟨(Finset.Iic d).sup c, (Finset.Iic d).sup c * Q.natDegree + (Finset.Iic d).sup δ,
    fun j hj N h u hh hu s => ?_⟩
  have hmap := tensorPowerLie_map (mapRingHom (Ideal.Quotient.mk (𝔪 ^ N))) j B
  rw [coe_mapRingHom] at hmap
  rw [hmap] at hu
  obtain ⟨P, hdeg, hP⟩ := hbound j N h u hh hu s
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le' (Finset.le_sup (f := c) (Finset.mem_Iic.2 hj))
  rw [he]
  refine ⟨Q.map (Ideal.Quotient.mk _) ^ e * P, natDegree_mul_le_of_le ?_ ?_, ?_⟩
  · exact natDegree_pow_le.trans (Nat.mul_le_mul (Nat.le_add_right _ _) natDegree_map_le)
  · exact hdeg.trans (Finset.le_sup (Finset.mem_Iic.2 hj))
  · rw [pow_add, mul_assoc, hP, mul_left_comm]

end TensorPower

section Components

variable [Algebra k R] {F : IntermediateField (RatFunc k) (LaurentSeries k)} {f : R⟦X⟧}

def ComponentsIn (F : IntermediateField (RatFunc k) (LaurentSeries k)) (f : R⟦X⟧) : Prop :=
  ∀ ℓ : R →ₗ[k] k, (component ℓ f : LaurentSeries k) ∈ F

theorem component_add (ℓ : R →ₗ[k] k) (f g : R⟦X⟧) :
    component ℓ (f + g) = component ℓ f + component ℓ g := by
  ext m
  simp [component]

theorem component_monomial_mul (ℓ : R →ₗ[k] k) (n : ℕ) (a : R) (f : R⟦X⟧) :
    component ℓ (((monomial n a : R[X]) : R⟦X⟧) * f) =
      ((X ^ n : k[X]) : k⟦X⟧) * component (ℓ ∘ₗ LinearMap.mulLeft k a) f := by
  ext m
  simp only [component, ← C_mul_X_pow_eq_monomial, Polynomial.coe_mul, Polynomial.coe_C,
    Polynomial.coe_pow, Polynomial.coe_X, mul_assoc, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow_mul']
  split_ifs <;> simp

theorem component_derivative (ℓ : R →ₗ[k] k) (f : R⟦X⟧) :
    component ℓ (PowerSeries.derivative (R := R) f) =
      PowerSeries.derivative (R := k) (component ℓ f) := by
  ext m
  simp only [component, PowerSeries.coeff_mk, PowerSeries.coeff_derivative, ← Nat.cast_succ,
    ← nsmul_eq_mul', map_nsmul]

theorem ComponentsIn.polynomial_mul (hf : ComponentsIn F f) (P : R[X]) :
    ComponentsIn F ((P : R⟦X⟧) * f) := by
  intro ℓ
  induction P using Polynomial.induction_on' with
  | add P P' hP hP' =>
    rw [Polynomial.coe_add, add_mul, component_add, PowerSeries.coe_add]
    exact F.add_mem hP hP'
  | monomial n a =>
    rw [component_monomial_mul, PowerSeries.coe_mul, RatFunc.coe_coe]
    exact F.mul_mem (F.algebraMap_mem _) (hf _)

theorem ComponentsIn.iterate_derivative [CharZero k] [FiniteDimensional (RatFunc k) F]
    (hf : ComponentsIn F f) (j : ℕ) : ComponentsIn F ((PowerSeries.derivative (R := R))^[j] f) := by
  intro ℓ
  induction j with
  | zero => exact hf ℓ
  | succ j ih =>
    rw [Function.iterate_succ_apply', component_derivative, ← laurent_derivative_coe]
    exact laurent_derivative_mem F ih

theorem componentsIn_scaledDerivative [CharZero k] [FiniteDimensional (RatFunc k) F]
    (hf : ComponentsIn F f) (Q : R[X]) (j : ℕ) : ComponentsIn F (scaledDerivative Q f j) := by
  rw [scaledDerivative, ← Polynomial.coe_pow]
  exact (hf.iterate_derivative j).polynomial_mul _

theorem componentsIn_map_mk {I : Ideal R}
    (hf : ∀ ℓ : R →ₗ[k] k, (∀ r ∈ I, ℓ r = 0) → (component ℓ f : LaurentSeries k) ∈ F) :
    ComponentsIn F (PowerSeries.map (Ideal.Quotient.mk I) f) := by
  intro ℓ
  have hcomp : component ℓ (PowerSeries.map (Ideal.Quotient.mk I) f) =
      component (ℓ ∘ₗ (Ideal.Quotient.mkₐ k I).toLinearMap) f := by
    ext m
    simp [component]
  rw [hcomp]
  exact hf _ fun r hr => by simp [Ideal.Quotient.eq_zero_iff_mem.2 hr]

end Components

theorem eq_zero_of_map_mul_eq_zero (φ : k →+* R) {q : k⟦X⟧} (hq : q ≠ 0) {f : R⟦X⟧}
    (hf : PowerSeries.map φ q * f = 0) : f = 0 := by
  have hunit := (PowerSeries.isUnit_divided_by_X_pow_order hq).map (PowerSeries.map φ)
  rw [← PowerSeries.X_pow_order_mul_divXPowOrder (f := q), map_mul, map_pow, PowerSeries.map_X,
    mul_assoc] at hf
  exact hunit.mul_right_eq_zero.1 (PowerSeries.X_pow_mul_cancel (hf.trans (mul_zero _).symm))

variable (k) in
theorem eq_zero_of_monic_mul_eq_zero [Algebra k R] [Module.Finite k R] {h : R[X]} (hh : h.Monic)
    {f : R⟦X⟧} (hf : (h : R⟦X⟧) * f = 0) : f = 0 := by
  obtain ⟨q, hq, hroot⟩ : IsAlgebraic k (AdjoinRoot.root h) :=
    (isIntegral_trans (R := k) _ (AdjoinRoot.isIntegral_root' hh)).isAlgebraic
  rw [AdjoinRoot.aeval_eq_of_algebra, AdjoinRoot.mk_eq_zero] at hroot
  obtain ⟨g, hg⟩ := hroot
  refine eq_zero_of_map_mul_eq_zero (algebraMap k R) (mt Polynomial.coe_eq_zero_iff.1 hq) ?_
  rw [← polynomial_map_coe, hg, Polynomial.coe_mul, mul_right_comm, hf, zero_mul]

theorem IsSeriesSolution.isAlgebraic [CharZero k] [IsDomain R] [IsNoetherianRing R] [Algebra k R]
    [Fintype ι] [DecidableEq ι] {Q : R[X]} {B : Matrix ι ι R[X]} {w : ι → ℕ} {v : ι → R⟦X⟧}
    (hv : IsSeriesSolution Q B v) (hQ : Q.Monic) (hsep : Q.Separable)
    (hB : IsFuchsianAtInfinity Q B w) (𝔪 : Ideal R) [𝔪.IsMaximal]
    (hfin : ∀ N : ℕ, Module.Finite k (R ⧸ 𝔪 ^ N))
    (F : IntermediateField (RatFunc k) (LaurentSeries k)) [FiniteDimensional (RatFunc k) F]
    (hF : ∀ (N : ℕ) i, ComponentsIn F (PowerSeries.map (Ideal.Quotient.mk (𝔪 ^ N)) (v i)))
    (i : ι) : IsAlgebraic R[X] (v i) := by
  let _ : Algebra ℚ R := ((algebraMap k R).comp (Rat.castHom k)).toAlgebra
  obtain ⟨d, hd⟩ := exists_conjugate_relation F
  obtain ⟨c, δ, hbound⟩ := exists_pole_bound_tensorPowerLie 𝔪 hQ hsep hB d
  refine isAlgebraic_of_bounded_relations 𝔪 d δ fun N => ?_
  obtain ⟨h, u, hh, hzero, hu, hrel⟩ :=
    hd (R ⧸ 𝔪 ^ N) ι _ _ _ (hv.map (Ideal.Quotient.mk (𝔪 ^ N))) fun ℓ i => hF N i ℓ
  choose! P hdeg hP using fun j hj => hbound j hj N h (u j) hh (hu j hj) fun _ => i
  refine ⟨P, hh.of_mul_monic_left ?_, hdeg, eq_zero_of_monic_mul_eq_zero k hh ?_⟩
  · rw [← hP 0 d.zero_le, hzero]
    exact ((hQ.map _).pow c).mul hh
  · refine Eq.trans ?_ (mul_eq_zero_of_right
      ((Q.map (Ideal.Quotient.mk _) ^ c : (R ⧸ 𝔪 ^ N)[X]) : (R ⧸ 𝔪 ^ N)⟦X⟧) (hrel i))
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [← mul_assoc, ← Polynomial.coe_mul, hP j (Finset.mem_range_succ_iff.1 hj)]

end Algebraization

open Algebraization in
theorem IsFuchsianEquation.isAlgebraic {k R : Type} [Field k] [CharZero k] [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [Algebra k R] {ν : ℕ} {Q : R[X]} {b : Fin (ν + 1) → R[X]} {y : R⟦X⟧}
    (hy : IsFuchsianEquation Q b y) (𝔪 : Ideal R) [𝔪.IsMaximal]
    (hfin : ∀ N : ℕ, Module.Finite k (R ⧸ 𝔪 ^ N))
    (F : IntermediateField (RatFunc k) (LaurentSeries k)) [FiniteDimensional (RatFunc k) F]
    (hF : ∀ (N : ℕ) (ℓ : R →ₗ[k] k), (∀ r ∈ 𝔪 ^ N, ℓ r = 0) →
      (component ℓ y : LaurentSeries k) ∈ F) : IsAlgebraic R[X] y := by
  have hmem (N : ℕ) (j : Fin (ν + 1)) :
      ComponentsIn F (PowerSeries.map (Ideal.Quotient.mk (𝔪 ^ N)) (scaledDerivative Q y j)) := by
    rw [map_scaledDerivative]
    exact componentsIn_scaledDerivative (componentsIn_map_mk (hF N)) _ _
  simpa [scaledDerivative] using (isSeriesSolution_systemMatrix hy).isAlgebraic hy.monic
    hy.separable (isFuchsianAtInfinity_systemMatrix hy) 𝔪 hfin F hmem 0

end GrothendieckKatz

import Mathlib.RingTheory.AdicCompletion.RingHom
import Mathlib.RingTheory.PowerSeries.Trunc
import Gln.Reciprocity.RegularWeight.RigidGeometry.TateSeries.NullFamilies

noncomputable section
namespace ChangeOfWeight.BinomialWeightCongruence

variable {O A : Type} [CommRing O] [CommRing A] [Algebra O A]

def trVal (σ : A) (n : ℕ) (f : PowerSeries O) : A :=
  Polynomial.eval₂ (algebraMap O A) σ (PowerSeries.trunc n f)

theorem trVal_eq (σ : A) (n : ℕ) (f : PowerSeries O) :
    trVal σ n f = ∑ i ∈ Finset.range n, algebraMap O A (PowerSeries.coeff i f) * σ ^ i := by
  rw [trVal, PowerSeries.eval₂_trunc_eq_sum_range]

theorem sum_tail_mem (I : Ideal A) {σ : A} (hσ : σ ∈ I) (a : ℕ → A) (m k : ℕ) :
    ∑ i ∈ Finset.range (m + k), a i * σ ^ i - ∑ i ∈ Finset.range m, a i * σ ^ i ∈ I ^ m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, Finset.sum_range_succ, add_sub_right_comm]
    refine Ideal.add_mem _ ih (Ideal.mul_mem_left _ _ ?_)
    exact Ideal.pow_le_pow_right (by omega) (Ideal.pow_mem_pow hσ _)

theorem trVal_sub_mem (I : Ideal A) {σ : A} (hσ : σ ∈ I) (f : PowerSeries O) (m k : ℕ) :
    trVal σ (m + k) f - trVal σ m f ∈ I ^ m := by
  rw [trVal_eq, trVal_eq]; exact sum_tail_mem I hσ _ m k

theorem trVal_poly (I : Ideal A) {σ : A} (hσ : σ ∈ I) (n : ℕ) (P : Polynomial O) :
    trVal σ n (P : PowerSeries O) - Polynomial.eval₂ (algebraMap O A) σ P ∈ I ^ n := by
  set N := max n (P.natDegree + 1) with hN
  have h1 : Polynomial.eval₂ (algebraMap O A) σ P =
      ∑ i ∈ Finset.range N, algebraMap O A (P.coeff i) * σ ^ i :=
    Polynomial.eval₂_eq_sum_range' _ (by omega) _
  have h2 := sum_tail_mem I hσ (fun i => algebraMap O A (P.coeff i)) n (N - n)
  rw [show n + (N - n) = N by omega] at h2
  rw [h1, trVal_eq]
  simp only [Polynomial.coeff_coe]
  rw [← neg_sub]; exact (I ^ n).neg_mem h2

theorem trVal_mul (I : Ideal A) {σ : A} (hσ : σ ∈ I) (n : ℕ) (f g : PowerSeries O) :
    trVal σ n (f * g) - trVal σ n f * trVal σ n g ∈ I ^ n := by
  have h := trVal_poly I hσ n (PowerSeries.trunc n f * PowerSeries.trunc n g)
  rw [Polynomial.coe_mul, trVal, PowerSeries.trunc_trunc_mul_trunc, Polynomial.eval₂_mul] at h
  exact h

theorem trVal_one (I : Ideal A) {σ : A} (hσ : σ ∈ I) (n : ℕ) : trVal σ n (1 : PowerSeries O) - 1 ∈ I ^ n := by
  have h := trVal_poly I hσ n (1 : Polynomial O)
  rwa [Polynomial.coe_one, Polynomial.eval₂_one] at h

def trHom (I : Ideal A) {σ : A} (hσ : σ ∈ I) (n : ℕ) : PowerSeries O →+* A ⧸ I ^ n where
  toFun f := Ideal.Quotient.mk _ (trVal σ n f)
  map_one' := by rw [← map_one (Ideal.Quotient.mk (I ^ n)), Ideal.Quotient.eq]; exact trVal_one I hσ n
  map_mul' f g := by rw [← map_mul, Ideal.Quotient.eq]; exact trVal_mul I hσ n f g
  map_zero' := by simp [trVal]
  map_add' f g := by simp [trVal, map_add, Polynomial.eval₂_add]

theorem factorPow_comp_trHom (I : Ideal A) {σ : A} (hσ : σ ∈ I) {m n : ℕ} (hle : m ≤ n) :
    (Ideal.Quotient.factorPow I hle).comp (trHom (O := O) I hσ n) = trHom I hσ m := by
  refine RingHom.ext fun f => ?_
  show (Ideal.Quotient.factorPow I hle) (Ideal.Quotient.mk _ (trVal σ n f)) = Ideal.Quotient.mk _ (trVal σ m f)
  rw [Ideal.Quotient.factorPow, Ideal.Quotient.factor_mk, Ideal.Quotient.eq]
  have := trVal_sub_mem I hσ f m (n - m)
  rwa [show m + (n - m) = n by omega] at this

variable (I : Ideal A) [IsAdicComplete I A] {σ : A} (hσ : σ ∈ I)

def evSer : PowerSeries O →+* A := IsAdicComplete.liftRingHom I (trHom I hσ) (fun hle => factorPow_comp_trHom I hσ hle)

theorem evSer_sub_mem (f : PowerSeries O) (n : ℕ) : evSer I hσ f - trVal σ n f ∈ I ^ n := by
  rw [← Ideal.Quotient.eq, evSer, IsAdicComplete.mk_liftRingHom]; rfl

theorem evSer_C (a : O) : evSer I hσ (PowerSeries.C a) = algebraMap O A a := by
  refine ChangeOfWeight.TateRestrictedSeries.eq_of_forall_sub_mem (I := I) (fun n => ?_)
  have h := evSer_sub_mem I hσ (PowerSeries.C a) (n + 1)
  rw [trVal, PowerSeries.trunc_C, Polynomial.eval₂_C] at h
  exact Ideal.pow_le_pow_right (by omega) h

theorem evSer_X : evSer I hσ (PowerSeries.X : PowerSeries O) = σ := by
  refine ChangeOfWeight.TateRestrictedSeries.eq_of_forall_sub_mem (I := I) (fun n => ?_)
  have h := evSer_sub_mem I hσ (PowerSeries.X : PowerSeries O) (n + 2)
  rw [trVal, PowerSeries.trunc_X_of (by omega), Polynomial.eval₂_X] at h
  exact Ideal.pow_le_pow_right (by omega) h

end ChangeOfWeight.BinomialWeightCongruence

import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Over
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Operations
import Mathlib.Algebra.Polynomial.GroupRingAction
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

open Polynomial

namespace NormFunctor.IntegralPointExtension

theorem ext_pt {A B K : Type} [CommRing A] [CommRing B] [Field K] [IsAlgClosed K] (φ : A →+* B)
    (hφ : φ.IsIntegral) (z : A →+* K) (I : Ideal B) (hI : I.comap φ ≤ RingHom.ker z) :
    ∃ z' : B →+* K, z'.comp φ = z ∧ I ≤ RingHom.ker z' := by
  let _ := φ.toAlgebra
  have : Algebra.IsIntegral A B := ⟨hφ⟩
  have := RingHom.ker_isPrime z
  obtain ⟨Q, hQI, hQ, hQp⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker z) I hI
  have : Q.LiesOver (RingHom.ker z) := ⟨hQp.symm⟩
  let _ : Algebra (A ⧸ RingHom.ker z) K := (RingHom.kerLift z).toAlgebra
  have : Module.IsTorsionFree (A ⧸ RingHom.ker z) K :=
    Module.isTorsionFree_iff_algebraMap_injective.2 (RingHom.kerLift_injective z)
  let j : (B ⧸ Q) →ₐ[A ⧸ RingHom.ker z] K := IsAlgClosed.lift
  refine ⟨j.toRingHom.comp (Ideal.Quotient.mk Q), ?_, fun b hb => ?_⟩
  · ext a
    have h := j.commutes (Ideal.Quotient.mk _ a)
    exact h
  · rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 (hQI hb), map_zero]

section
variable {W : Type} [Group W] {S : Type} [CommRing S] [MulSemiringAction W S]

noncomputable def orbitPolynomial [Fintype W] (x : S) : S[X] := ∏ w : W, (X - C (w • x))

variable [Fintype W]
theorem orb_monic (x : S) : (orbitPolynomial (W := W) x).Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

theorem orb_deg [Nontrivial S] (x : S) : (orbitPolynomial (W := W) x).natDegree = Fintype.card W := by
  rw [orbitPolynomial, natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
  simp [natDegree_X]

theorem orb_eval (x : S) : (orbitPolynomial (W := W) x).eval x = 0 := by
  rw [orbitPolynomial, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ 1) (by simp)

theorem orb_coeff (x : S) (v : W) (k : ℕ) : v • (orbitPolynomial (W := W) x).coeff k = (orbitPolynomial (W := W) x).coeff k := by
  have h : (orbitPolynomial (W := W) x).map (MulSemiringAction.toRingHom W S v) = orbitPolynomial (W := W) x := by
    rw [orbitPolynomial, Polynomial.map_prod]
    simp only [Polynomial.map_sub, map_X, map_C, MulSemiringAction.toRingHom_apply, smul_smul]
    exact Fintype.prod_equiv (Equiv.mulLeft v) _ _ fun w => rfl
  conv_rhs => rw [← h]
  rw [coeff_map]
  rfl
end

section
variable {W : Type} [Group W] {R : ℕ → Type} [∀ n, CommRing (R n)] [∀ n, MulSemiringAction W (R n)]

variable (W R) in
def incl : (∀ n, FixedPoints.subring (R n) W) →+* ∀ n, R n :=
  RingHom.pi fun n => (FixedPoints.subring (R n) W).subtype.comp (Pi.evalRingHom _ n)

theorem incl_apply (f : ∀ n, FixedPoints.subring (R n) W) (n : ℕ) : incl W R f n = (f n : R n) := rfl

theorem incl_int [Finite W] : (incl W R).IsIntegral := by
  intro f
  classical
  let _ := Fintype.ofFinite W
  let c : Fin (Fintype.card W) → ∀ n, FixedPoints.subring (R n) W := fun i n =>
    ⟨(orbitPolynomial (W := W) (f n)).coeff i, fun v => orb_coeff (f n) v i⟩
  refine ⟨X ^ Fintype.card W + ∑ i : Fin (Fintype.card W), C (c i) * X ^ (i : ℕ),
    monic_X_pow_add (degree_sum_fin_lt _), ?_⟩
  funext n
  rcases subsingleton_or_nontrivial (R n) with hs | hs
  · exact Subsingleton.elim _ _
  simp only [eval₂_add, eval₂_X_pow, eval₂_finsetSum, eval₂_mul, eval₂_C, Pi.add_apply, Finset.sum_apply,
    Pi.mul_apply, Pi.pow_apply, incl_apply, Pi.zero_apply]
  have h := orb_eval (W := W) (f n)
  have hN : (orbitPolynomial (W := W) (f n)).coeff (Fintype.card W) = 1 := by
    have := (orb_monic (W := W) (f n)).coeff_natDegree
    rwa [orb_deg] at this
  rw [eval_eq_sum_range' (n := Fintype.card W + 1) (by rw [orb_deg]; omega), Finset.sum_range_succ, hN] at h
  rw [Fin.sum_univ_eq_sum_range (fun i => (orbitPolynomial (W := W) (f n)).coeff i * f n ^ i)]
  linear_combination h

theorem span_dec {G : ℕ} (γ : ∀ n, Fin G → R n)
    (hγ : ∀ n, Submodule.span (FixedPoints.subring (R n) W) (Set.range (γ n)) = ⊤) (f : ∀ n, R n) :
    ∃ b : Fin G → ∀ n, FixedPoints.subring (R n) W, f = ∑ i, incl W R (b i) * fun n => γ n i := by
  have : ∀ n, ∃ b : Fin G → FixedPoints.subring (R n) W, ∑ i, b i • γ n i = f n := fun n =>
    (Submodule.mem_span_range_iff_exists_fun _).1 (by rw [hγ n]; trivial)
  choose b hb using this
  refine ⟨fun i n => b n i, ?_⟩
  funext n
  rw [← hb n, Finset.sum_apply]
  simp [Subring.smul_def, incl_apply]
end

section
variable {S : Type} [CommRing S] (T : Subring S) {G : ℕ} (γ : Fin G → S)
  (hγ : Submodule.span T (Set.range γ) = ⊤)
include hγ

theorem exists_eq_sum_mul_generators (s : S) : ∃ a : Fin G → T, s = ∑ i, (a i : S) * γ i := by
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun T).1 (by rw [hγ]; trivial : s ∈ _)
  exact ⟨a, by rw [← ha]; simp [Subring.smul_def]⟩

theorem map_dec (𝔨 : Ideal T) (r : S) (hr : r ∈ 𝔨.map T.subtype) :
    ∃ b : Fin G → T, (∀ i, b i ∈ 𝔨) ∧ r = ∑ i, (b i : S) * γ i := by
  rw [Ideal.map, Ideal.span] at hr
  induction hr using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, hk, rfl⟩ := hx
    obtain ⟨a, ha⟩ := exists_eq_sum_mul_generators T γ hγ 1
    refine ⟨fun i => k * a i, fun i => Ideal.mul_mem_right _ _ hk, ?_⟩
    simp only [Subring.coe_mul, mul_assoc, ← Finset.mul_sum, ← ha, mul_one]
    rfl
  | zero => exact ⟨0, fun _ => zero_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨b, hb, rfl⟩ := hx
    obtain ⟨b', hb', rfl⟩ := hy
    exact ⟨b + b', fun i => add_mem (hb i) (hb' i), by simp [add_mul, Finset.sum_add_distrib]⟩
  | smul a x _ hx =>
    obtain ⟨b, hb, rfl⟩ := hx
    choose d hd using fun i => exists_eq_sum_mul_generators T γ hγ (a * γ i)
    refine ⟨fun j => ∑ i, b i * d i j, fun j => sum_mem fun i _ => Ideal.mul_mem_right _ _ (hb i), ?_⟩
    rw [smul_eq_mul, Finset.mul_sum]
    calc ∑ i, a * ((b i : S) * γ i) = ∑ i, ∑ j, (b i : S) * (d i j : S) * γ j := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [mul_left_comm, hd i, Finset.mul_sum]
          simp only [mul_assoc]
      _ = _ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          push_cast
          rw [Finset.sum_mul]

theorem card_map (𝔨 : Ideal T) (c : ℕ) (hfin : Finite (T ⧸ 𝔨)) (hc : Nat.card (T ⧸ 𝔨) ≤ c) :
    Finite (S ⧸ 𝔨.map T.subtype) ∧ Nat.card (S ⧸ 𝔨.map T.subtype) ≤ c ^ G := by
  let out := Function.surjInv (Ideal.Quotient.mk_surjective (I := 𝔨))
  let Φ : (Fin G → T ⧸ 𝔨) → S ⧸ 𝔨.map T.subtype := fun a =>
    Ideal.Quotient.mk _ (∑ i, (out (a i) : S) * γ i)
  have hΦ : Function.Surjective Φ := by
    intro y
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨a, rfl⟩ := exists_eq_sum_mul_generators T γ hγ r
    refine ⟨fun i => Ideal.Quotient.mk _ (a i), Ideal.Quotient.eq.2 ?_⟩
    rw [← Finset.sum_sub_distrib]
    refine sum_mem fun i _ => ?_
    rw [← sub_mul]
    refine Ideal.mul_mem_right _ _ ?_
    have h1 : out (Ideal.Quotient.mk 𝔨 (a i)) - a i ∈ 𝔨 :=
      Ideal.Quotient.eq.1 (Function.surjInv_eq (Ideal.Quotient.mk_surjective (I := 𝔨)) _)
    exact Ideal.mem_map_of_mem T.subtype h1
  refine ⟨Finite.of_surjective Φ hΦ, (Nat.card_le_card_of_surjective Φ hΦ).trans ?_⟩
  rw [Nat.card_fun, Nat.card_fin]
  exact Nat.pow_le_pow_left hc G
end

end NormFunctor.IntegralPointExtension

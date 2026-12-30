import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TraceLimits.BorderedDeterminant
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.Congruences.MonicFactorIntegrality
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.Congruences.FrobeniusTrace
section
open WeightedShifting
open LocalLiftingRing (Cf OE)
noncomputable section
namespace AutomorphicCohomology
namespace TruncatedRingCancellation
variable {p : ℕ} [Fact p.Prime]

theorem truncationReduction_apply_mk (E' : Cf p) {K' K : ℕ} (h : K' ≤ K) (z : OE E') : truncationReduction₂ E' h (NormFunctor.mkT E' K z) = NormFunctor.mkT E' K' z := rfl

theorem truncationReduction_comp₂ (E' : Cf p) {K'' K' K : ℕ} (h1 : K' ≤ K) (h2 : K'' ≤ K') :
    (truncationReduction₂ E' h2).comp (truncationReduction₂ E' h1) = truncationReduction₂ E' (h2.trans h1) := by
  apply Ideal.Quotient.ringHom_ext
  ext z
  rfl

theorem truncationReduction_trans (E' : Cf p) {K'' K' K : ℕ} (h1 : K' ≤ K) (h2 : K'' ≤ K') (y : FramedDeformation.Trc E' K) :
    truncationReduction₂ E' h2 (truncationReduction₂ E' h1 y) = truncationReduction₂ E' (h2.trans h1) y := by
  rw [← truncationReduction_comp₂ E' h1 h2]; rfl

theorem prime_pow_eq_zero_truncation (E' : Cf p) (K : ℕ) : (p : FramedDeformation.Trc E' K) ^ K = 0 := by
  rw [show (p : FramedDeformation.Trc E' K) ^ K = NormFunctor.mkT E' K ((p : OE E') ^ K) by rw [map_pow, map_natCast]]
  exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)

theorem cancel_v (E' : Cf p) (K v : ℕ) (hv : ¬ p ∣ v) (y : FramedDeformation.Trc E' K) (h : (v : FramedDeformation.Trc E' K) * y = 0) : y = 0 := by
  have hc : Nat.Coprime v (p ^ K) :=
    Nat.Coprime.pow_right K ((Nat.coprime_comm).1 ((Nat.Prime.coprime_iff_not_dvd (Fact.out)).2 hv))
  have hg := Nat.gcd_eq_gcd_ab v (p ^ K)
  rw [hc.gcd_eq_one, Nat.cast_one] at hg
  have h1 : (1 : FramedDeformation.Trc E' K) = (v : FramedDeformation.Trc E' K) * (Nat.gcdA v (p ^ K) : FramedDeformation.Trc E' K) +
      ((p : FramedDeformation.Trc E' K) ^ K) * (Nat.gcdB v (p ^ K) : FramedDeformation.Trc E' K) := by
    have := congrArg (Int.cast : ℤ → FramedDeformation.Trc E' K) hg
    push_cast at this
    exact this
  rw [prime_pow_eq_zero_truncation, zero_mul, add_zero] at h1
  calc y = 1 * y := (one_mul y).symm
    _ = _ := by rw [h1, mul_comm (v : FramedDeformation.Trc E' K), mul_assoc, h, mul_zero]

theorem truncationReduction_eq_zero_of_pow_mul (E' : Cf p) (K e : ℕ) (y : FramedDeformation.Trc E' K) (h : (p : FramedDeformation.Trc E' K) ^ e * y = 0) :
    truncationReduction₂ E' (Nat.sub_le K e) y = 0 := by
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact PadicScalarCancellation.cancel_p K e z h

theorem newton_charpoly_map_eq_of_trace_pow_eq₂ (hN : NewtonPowerSumsCharpolyWithLoss) (E' : Cf p) (K n e v : ℕ) (hv : ¬ p ∣ v) (hn : n.factorial ^ n = p ^ e * v)
    (Y Z : Matrix (Fin n) (Fin n) (FramedDeformation.Trc E' K)) (htr : ∀ k, 1 ≤ k → k ≤ n → (Y ^ k).trace = (Z ^ k).trace) :
    Y.charpoly.map (truncationReduction₂ E' (Nat.sub_le K e)) = Z.charpoly.map (truncationReduction₂ E' (Nat.sub_le K e)) := by
  ext i
  rw [Polynomial.coeff_map, Polynomial.coeff_map, ← sub_eq_zero, ← map_sub]
  have h := hN _ n Y Z htr i
  have hc : ((n.factorial : FramedDeformation.Trc E' K) ^ n) = (p : FramedDeformation.Trc E' K) ^ e * (v : FramedDeformation.Trc E' K) := by
    rw [← Nat.cast_pow, hn, Nat.cast_mul, Nat.cast_pow]
  rw [hc, mul_assoc] at h
  apply truncationReduction_eq_zero_of_pow_mul
  apply cancel_v E' K v hv
  rw [← mul_assoc, mul_comm (v : FramedDeformation.Trc E' K), mul_assoc]
  exact h

end TruncatedRingCancellation
end AutomorphicCohomology
end
end
section
open Polynomial WeightedShifting
open LocalLiftingRing (Cf OE)
noncomputable section
namespace AutomorphicCohomology
namespace TruncatedCharpolyIdentity
open TwoBlockDiagonalCharpoly ShiftedPolynomialCoefficients
variable {p : ℕ} [Fact p.Prime]

theorem fin_alg (hN : NewtonPowerSumsCharpolyWithLoss) (E' : Cf p) (K' e v : ℕ) {m : ℕ} (hv : ¬ p ∣ v)
    (hn : (m + m).factorial ^ (m + m) = p ^ e * v)
    (ρ1 ρ2 : Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K')) (tt : Fin m → FramedDeformation.Trc E' K') (htt : ∀ s, IsUnit (tt s))
    (b : Fin (m + 1) → FramedDeformation.Trc E' K') (hb : b 0 = 1)
    (htr : ∀ k, 1 ≤ k → k ≤ m + m → (∏ s, tt s) ^ k * ((ρ1 ^ k).trace + (ρ2 ^ k).trace) =
      ∑ s, ∏ s' ∈ Finset.univ.erase s, tt s' ^ k +
        (∏ s, tt s) ^ k * (companionMatrix₂ m (hm (fun k : Fin (m + 1) => (-1) ^ (k : ℕ) * b k)) ^ k).trace)
    (hbz : ∃ A B : Polynomial (FramedDeformation.Trc E' K'), A * ∏ s, (C (tt s) * X - 1) + B * ρ1.charpoly = 1) :
    ρ1.charpoly.map (truncationReduction₂ E' (Nat.sub_le K' e)) =
      ∑ k : Fin (m + 1), C ((-1) ^ (k : ℕ) * truncationReduction₂ E' (Nat.sub_le K' e) (b k)) * X ^ (m - (k : ℕ)) := by
  set rd := truncationReduction₂ E' (Nat.sub_le K' e) with hrd
  cases subsingleton_or_nontrivial (FramedDeformation.Trc E' (K' - e))
  · exact Subsingleton.elim _ _
  have : Nontrivial (FramedDeformation.Trc E' K') := rd.domain_nontrivial
  set f1 : Fin (m + 1) → FramedDeformation.Trc E' K' := fun k => (-1) ^ (k : ℕ) * b k with hf1
  let u : Fin m → (FramedDeformation.Trc E' K')ˣ := fun s => (htt s).unit
  have hu : ∀ s, ((u s : (FramedDeformation.Trc E' K')ˣ) : FramedDeformation.Trc E' K') = tt s := fun s => (htt s).unit_spec
  set Z := bd (companionMatrix₂ m (hm f1)) (Matrix.diagonal fun s => (((u s)⁻¹ : (FramedDeformation.Trc E' K')ˣ) : FramedDeformation.Trc E' K')) with hZ
  have hY : ∀ k, 1 ≤ k → k ≤ m + m → (bd ρ1 ρ2 ^ k).trace = (Z ^ k).trace := by
    intro k hk1 hk2
    rw [bd_trace_pow, hZ, bd_trace_pow, Matrix.diagonal_pow, Matrix.trace_diagonal]
    have hU : IsUnit ((∏ s, tt s) ^ k) := by
      refine IsUnit.pow k ?_
      rw [show (∏ s, tt s) = ((∏ s, u s : (FramedDeformation.Trc E' K')ˣ) : FramedDeformation.Trc E' K') by rw [Units.coe_prod]; simp [hu]]
      exact Units.isUnit _
    apply hU.mul_left_cancel
    rw [htr k hk1 hk2, mul_add, add_comm]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.mul_prod_erase Finset.univ tt (Finset.mem_univ s), Pi.pow_apply, ← hu s, mul_pow, mul_comm,
      ← mul_assoc, ← mul_pow, Units.inv_mul, one_pow, one_mul, Finset.prod_pow]
  have hN' := TruncatedRingCancellation.newton_charpoly_map_eq_of_trace_pow_eq₂ hN E' K' (m + m) e v hv hn _ _ hY
  rw [bd_charpoly, hZ, bd_charpoly, Polynomial.map_mul, Polynomial.map_mul,
    MonicCompanionMatrixCharpoly.companionMatrix_charpoly _ _ (monic_hm _) (natDegree_hm _), Matrix.charpoly_diagonal] at hN'
  have hP : ((∏ s, (X - C (((u s)⁻¹ : (FramedDeformation.Trc E' K')ˣ) : FramedDeformation.Trc E' K'))).map rd).Monic :=
    (monic_prod_of_monic _ _ fun s _ => monic_X_sub_C _).map rd
  have h2 : (ρ2.charpoly.map rd).Monic := (Matrix.charpoly_monic ρ2).map rd
  have hd : (ρ2.charpoly.map rd).natDegree = ((∏ s, (X - C (((u s)⁻¹ : (FramedDeformation.Trc E' K')ˣ) : FramedDeformation.Trc E' K'))).map rd).natDegree := by
    rw [(Matrix.charpoly_monic ρ2).natDegree_map, (monic_prod_of_monic _ _ fun s _ => monic_X_sub_C _).natDegree_map,
      Matrix.charpoly_natDegree_eq_dim, natDegree_prod_of_monic _ _ fun s _ => monic_X_sub_C _]
    simp
  have hbz' : ∃ A B : Polynomial (FramedDeformation.Trc E' (K' - e)),
      A * (∏ s, (X - C (((u s)⁻¹ : (FramedDeformation.Trc E' K')ˣ) : FramedDeformation.Trc E' K'))).map rd + B * ρ1.charpoly.map rd = 1 := by
    obtain ⟨A, B, hAB⟩ := hbz
    refine ⟨A.map rd * C (rd (∏ s, tt s)), B.map rd, ?_⟩
    have hf : ∏ s, (C (tt s) * X - 1) = C (∏ s, tt s) * ∏ s, (X - C (((u s)⁻¹ : (FramedDeformation.Trc E' K')ˣ) : FramedDeformation.Trc E' K')) := by
      rw [map_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun s _ => ?_
      rw [mul_sub, ← C_mul, ← hu s, Units.mul_inv, C_1]
    rw [hf] at hAB
    have := congrArg (Polynomial.map rd) hAB
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_one] at this
    rw [← this]
    ring
  have hfin := BezoutCancellation.eq_of_bezout_of_mul_eq_mul _ _ _ _ hP h2 hd hbz' hN'
  rw [hfin, coefficientPolynomial_map, ← coefficientPolynomials_eq_of_zero_eq_one _ (by simp [hf1, hb]), sh]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [hf1, hrd]

end TruncatedCharpolyIdentity
end AutomorphicCohomology
end
end
section
open MvPolynomial WeightedShifting
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
noncomputable section
namespace AutomorphicCohomology
namespace TruncatedEvaluationTransfer
open PadicScalarCancellation TwistCharacterConstancy
variable {p : ℕ} [Fact p.Prime]

theorem ev_coe {V : Type} (E' : Cf p) (fo : V → OE E') (Q : MvPolynomial V ℤ_[p]) :
    aeval (fun v => ((fo v : OE E') : Ql p)) Q = ((eval₂Hom (padicIntToIntegers₂ E') fo Q : OE E') : Ql p) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [coe_padicIntToIntegers₂]; rfl
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P v hP => simp [hP]

theorem ev_mk {V : Type} (E' : Cf p) (K : ℕ) (fo : V → OE E') (Q : MvPolynomial V ℤ_[p]) :
    NormFunctor.mkT E' K (eval₂Hom (padicIntToIntegers₂ E') fo Q) = eval₂Hom (th E' K) (fun v => NormFunctor.mkT E' K (fo v)) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [th]
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P v hP => simp only [map_mul, hP, eval₂Hom_X']

theorem eval_truncation_eq_zero_of_congr {V : Type} (E' : Cf p) (K : ℕ) (fo : V → OE E') (Q : MvPolynomial V ℤ_[p])
    (h : Cg p K (aeval (fun v => ((fo v : OE E') : Ql p)) Q) 0) :
    eval₂Hom (th E' K) (fun v => NormFunctor.mkT E' K (fo v)) Q = 0 := by
  rw [← ev_mk]
  apply mk_zero
  rw [← ev_coe]
  simpa [Cg] using h

theorem kap_one {E' : Cf p} {K : ℕ} (χ : G →* ℤ_[p]ˣ) (κ : G → (FramedDeformation.Trc E' K)ˣ)
    (hk : ∀ g, ∃ o : OE E', (κ g : FramedDeformation.Trc E' K) = NormFunctor.mkT E' K o ∧ (o : Ql p) = sQ χ g) (g : G)
    (h1 : th E' K ((χ g : ℤ_[p]ˣ) : ℤ_[p]) = 1) (k : ℕ) : κ (g ^ k) = 1 := by
  rw [kap_eq χ κ hk]
  ext
  simp only [Units.coe_map, map_pow, Units.val_pow_eq_pow_val, Units.val_one]
  rw [RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, h1, one_pow]

end TruncatedEvaluationTransfer
end AutomorphicCohomology
end
end

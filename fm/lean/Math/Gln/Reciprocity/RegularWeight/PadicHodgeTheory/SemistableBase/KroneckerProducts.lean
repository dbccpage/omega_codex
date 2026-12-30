import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableBase.CompoundMatrices
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.BlockCompoundMatrix
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TangentBound.TorsionFreeQuotient
section

open scoped TensorProduct Matrix Kronecker
open PadicHodge BreuilKisin Polynomial

namespace PeriodModule
namespace AdjointKroneckerProduct
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def mat {R : Type} {m : ℕ} (x : Fin m × Fin m → R) : Matrix (Fin m) (Fin m) R := fun i j => x (i, j)

theorem kron_mulVec {R : Type} [CommRing R] {m : ℕ} (A B : Matrix (Fin m) (Fin m) R) (x : Fin m × Fin m → R)
    (i j : Fin m) : ((A ⊗ₖ Bᵀ) *ᵥ x) (i, j) = (A * mat x * B) i j := by
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.transpose_apply, Matrix.mul_apply, mat,
    Fintype.sum_prod_type, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
  ring

theorem kron_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {m : ℕ} (A B : Matrix (Fin m) (Fin m) R) :
    (A ⊗ₖ B).map f = A.map f ⊗ₖ B.map f := by
  ext a b; simp [Matrix.kroneckerMap_apply]

section dat
variable {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {m : ℕ} {lam : Sg E → Fin m → ℕ}
  {δ : Dat lam (inc (le_refl E))} {N : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE E))} {H : Subgroup (Γ p)}
  {ρ₀ : Γ p → GL (Fin m) (OE E)}

theorem gq (hE : SemistableCompatibility.T.NilpotentExpLaws p) (hI : SemistableCompatibility.T.PeriodInvariants₂ p) (hN : SemistableCompatibility.GalN δ N H ρ₀) (g : Γ p) (hg : g ∈ H) :
    (CompoundDualStructure.qT δ N).map (SemistableCompatibility.galoisActionPolynomial _ g) =
      (C (W.zB p (OE E) (chi g)) ^ δ.c) • (CompoundDualStructure.qT δ N * (ρ₀ g).val.map (SemistableCompatibility.coeffToPolynomialPeriods p (OE E))) := by
  have hInv := hI.ofN (OE E) H m m ρ₀ δ.P N hN.mon.nil hN.fixN hN.inv g hg
  have hpq := CompoundDualStructure.periodMatrixMul_T (δ := δ) hE hN.mon.nil
  have ht : SemistableCompatibility.tSp p (OE E) ^ δ.c ∈ nonZeroDivisors (SemistableCompatibility.SemistablePeriodRing₂ p (OE E)) := SemistableCompatibility.AdmissibleWeightRange.t_pow_mem_nonZeroDivisors δ.c
  have hqp := FrobeniusEigenvalueNonzero.mul_comm_eq_smul_one_of_nonZeroDivisor _ _ _ ht hpq
  have e1 : (CompoundDualStructure.pT δ N).map (SemistableCompatibility.galoisActionPolynomial _ g) * (CompoundDualStructure.qT δ N).map (SemistableCompatibility.galoisActionPolynomial _ g) =
      (C (W.zB p (OE E) (chi g)) ^ δ.c * SemistableCompatibility.tSp p (OE E) ^ δ.c) • (1 : Matrix (Fin m) (Fin m) _) := by
    rw [← Matrix.map_mul, hpq]; ext a b
    by_cases hab : a = b
    · subst hab; simp [SemistableCompatibility.AdmissibleWeightRange.galoisActionPolynomial_t_pow]
    · simp [hab]
  have e2 : CompoundDualStructure.pT δ N * ((CompoundDualStructure.qT δ N).map (SemistableCompatibility.galoisActionPolynomial _ g) -
      (C (W.zB p (OE E) (chi g)) ^ δ.c) • (CompoundDualStructure.qT δ N * (ρ₀ g).val.map (SemistableCompatibility.coeffToPolynomialPeriods p (OE E)))) = 0 := by
    have e3 : CompoundDualStructure.pT δ N * (CompoundDualStructure.qT δ N).map (SemistableCompatibility.galoisActionPolynomial _ g) =
        (C (W.zB p (OE E) (chi g)) ^ δ.c * SemistableCompatibility.tSp p (OE E) ^ δ.c) • (ρ₀ g).val.map (SemistableCompatibility.coeffToPolynomialPeriods p (OE E)) := by
      have : CompoundDualStructure.pT δ N = (ρ₀ g).val.map (SemistableCompatibility.coeffToPolynomialPeriods p (OE E)) * (CompoundDualStructure.pT δ N).map (SemistableCompatibility.galoisActionPolynomial _ g) := hInv.symm
      conv_lhs => rw [this]
      rw [Matrix.mul_assoc, e1, Matrix.mul_smul, Matrix.mul_one]
    rw [Matrix.mul_sub, e3, Matrix.mul_smul, ← Matrix.mul_assoc, hpq, Matrix.smul_mul, Matrix.one_mul, smul_smul,
      sub_self]
  have e4 := congrArg (CompoundDualStructure.qT δ N * ·) e2
  rw [← Matrix.mul_assoc, hqp, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_zero] at e4
  refine Matrix.ext fun a b => ?_
  have e5 := congrFun (congrFun e4 a) b
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at e5
  exact sub_eq_zero.1 ((mem_nonZeroDivisors_iff.1 ht).1 _ e5)

end dat

end
end AdjointKroneckerProduct
end PeriodModule
end
section

open scoped TensorProduct Matrix Kronecker
open PadicHodge BreuilKisin Polynomial

namespace PeriodModule
namespace DualExponentialConjugation
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem dual_conj {R : Type} [CommRing R] {m : ℕ} (A Y : Matrix (Fin m) (Fin m) R) :
    (1 + (DualNumber.eps : DualNumber R) • A.map (TrivSqZeroExt.inlHom R R)) * Y.map (TrivSqZeroExt.inlHom R R) *
      (1 + (DualNumber.eps : DualNumber R) • (-A).map (TrivSqZeroExt.inlHom R R)) =
    Y.map (TrivSqZeroExt.inlHom R R) + (DualNumber.eps : DualNumber R) • (A * Y - Y * A).map (TrivSqZeroExt.inlHom R R) := by
  have e0 : (DualNumber.eps : DualNumber R) * DualNumber.eps = 0 := DualNumber.eps_mul_eps
  set D : DualNumber R := DualNumber.eps
  set f := TrivSqZeroExt.inlHom R R
  have hn : (-A).map f = -A.map f := Matrix.ext fun a b => by simp
  have key : ∀ (S : Type) [CommRing S] (d : S) (P Q : Matrix (Fin m) (Fin m) S), d * d = 0 →
      (1 + d • P) * Q * (1 + d • -P) = Q + d • (P * Q - Q * P) := by
    intro S _ d P Q h0
    have h1 : (1 + d • P) * Q = Q + d • (P * Q) := by
      rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]
    rw [h1, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_neg, Matrix.add_mul, Matrix.smul_mul,
      smul_neg, smul_add, smul_smul d d, h0, zero_smul, add_zero, smul_sub]
    abel
  rw [hn, Matrix.map_sub _ (map_sub f), Matrix.map_mul, Matrix.map_mul]
  exact key (DualNumber R) D (A.map f) (Y.map f) e0

section dat
variable {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {m : ℕ} {lam : Sg E → Fin m → ℕ}
  {δ : Dat lam (inc (le_refl E))} {N : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE E))} {H : Subgroup (Γ p)}
  {ρ₀ : Γ p → GL (Fin m) (OE E)}

omit [FiniteDimensional ℚ_[p] E] in
theorem ev_exp (hE : SemistableCompatibility.T.NilpotentExpLaws p) (hn : IsNilpotent N) (a : SemistableCompatibility.SemistablePeriodRing₂ p (OE E)) (c : DualNumber (BmaxPlusWithCoefficients p (OE E)))
    (hc : DualNumberEvaluation₂.evD _ a = c) (M : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE E))) (hM : c • N.map (TrivSqZeroExt.inlHom (BmaxPlusWithCoefficients p (OE E)) (BmaxPlusWithCoefficients p (OE E))) =
      (DualNumber.eps : DualNumber (BmaxPlusWithCoefficients p (OE E))) • M.map (TrivSqZeroExt.inlHom (BmaxPlusWithCoefficients p (OE E)) (BmaxPlusWithCoefficients p (OE E)))) :
    (SemistableCompatibility.nilpotentExp (a • N.map C)).map (DualNumberEvaluation₂.evD _) = 1 + (DualNumber.eps : DualNumber (BmaxPlusWithCoefficients p (OE E))) •
      M.map (TrivSqZeroExt.inlHom (BmaxPlusWithCoefficients p (OE E)) (BmaxPlusWithCoefficients p (OE E))) := by
  have nS : IsNilpotent (N.map (C : BmaxPlusWithCoefficients p (OE E) →+* SemistableCompatibility.SemistablePeriodRing₂ p (OE E))) := hn.map C.mapMatrix
  have e : N.map (⇑(DualNumberEvaluation₂.evD (BmaxPlusWithCoefficients p (OE E))) ∘ ⇑(C : BmaxPlusWithCoefficients p (OE E) →+* SemistableCompatibility.SemistablePeriodRing₂ p (OE E))) =
      N.map (TrivSqZeroExt.inlHom (BmaxPlusWithCoefficients p (OE E)) (BmaxPlusWithCoefficients p (OE E))) := by
    refine Matrix.ext fun a b => ?_; simp [DualNumberEvaluation₂.dualEval_C]
  rw [SemistableCompatibility.HodgeTateWeightsRealisation.nilpotentExp_smul_map hE _ (CompoundDualStructure.fS hE) nS, hc, Matrix.map_map, e, hM, DualNumberEvaluation₂.nexp_eps_smul_eq_one_add hE]

end dat

end
end DualExponentialConjugation
end PeriodModule
end
section

open scoped TensorProduct Matrix Kronecker
open PadicHodge BreuilKisin Polynomial

namespace PeriodModule
namespace AdjointTwistedInvariance
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section dat
variable {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {m : ℕ} {lam : Sg E → Fin m → ℕ}
  {δ : Dat lam (inc (le_refl E))} {N : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE E))} {H : Subgroup (Γ p)}
  {ρ₀ : Γ p → GL (Fin m) (OE E)}

omit [FiniteDimensional ℚ_[p] E] in
theorem cyclotomicTwist_adjoint_map (h : Γ p) :
    (cyclotomicTwist₂ 1 (adR ρ₀) h).map (BreuilKisin.aB (p := p) (OE E)) = W.zB p (OE E) (chi h) •
      ((ρ₀ h).val.map (BreuilKisin.aB (p := p) (OE E)) ⊗ₖ ((ρ₀ h)⁻¹.val.map (BreuilKisin.aB (p := p) (OE E)))ᵀ) := by
  unfold cyclotomicTwist₂ adR
  refine Matrix.ext fun a b => ?_
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, Matrix.kroneckerMap_apply,
    Matrix.transpose_apply, BreuilKisin.CoefficientPeriodRings.aB_alg, zpow_one]
  rfl

omit [FiniteDimensional ℚ_[p] E] in
theorem eigenvector_adj (g' : ℕ) (x : Fin m × Fin m → BmaxPlusWithCoefficients p (OE E)) (h : Γ p)
    (hx : (cyclotomicTwist₂ 1 (adR ρ₀) h).map (BreuilKisin.aB _) *ᵥ (fun s => BreuilKisin.gB _ h (x s)) = W.zB p (OE E) (chi h) ^ g' • x) :
    ((ρ₀ h).val.map (BreuilKisin.aB (p := p) (OE E)) ⊗ₖ ((ρ₀ h)⁻¹.val.map (BreuilKisin.aB (p := p) (OE E)))ᵀ) *ᵥ
      (fun s => BreuilKisin.gB _ h (tB p (OE E) * x s)) = W.zB p (OE E) (chi h) ^ g' • (fun s => tB p (OE E) * x s) := by
  rw [cyclotomicTwist_adjoint_map, Matrix.smul_mulVec] at hx
  have e1 : (fun s => BreuilKisin.gB _ h (tB p (OE E) * x s)) =
      (W.zB p (OE E) (chi h) * tB p (OE E)) • fun s => BreuilKisin.gB _ h (x s) := by
    funext s; rw [map_mul, Pi.smul_apply, smul_eq_mul]
    rw [show BreuilKisin.gB (p := p) (OE E) h (tB p (OE E)) = W.zB p (OE E) (chi h) * tB p (OE E) from W.σ_t h]
  rw [e1, Matrix.mulVec_smul, mul_comm, ← smul_smul, hx]
  funext s; simp only [Pi.smul_apply, smul_eq_mul]; ring

def yA (δ : Dat lam (inc (le_refl E))) (x : Fin m × Fin m → BmaxPlusWithCoefficients p (OE E)) : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE E)) :=
  δ.Q * AdjointKroneckerProduct.mat (fun s => tB p (OE E) * x s) * δ.P

theorem adj_y (hE : SemistableCompatibility.T.NilpotentExpLaws p) (hI : SemistableCompatibility.T.PeriodInvariants₂ p) (hN : SemistableCompatibility.GalN δ N H ρ₀) (g' : ℕ) (x : Fin m × Fin m → BmaxPlusWithCoefficients p (OE E))
    (hx : ∀ h ∈ H, (cyclotomicTwist₂ 1 (adR ρ₀) h).map (BreuilKisin.aB _) *ᵥ (fun s => BreuilKisin.gB _ h (x s)) = W.zB p (OE E) (chi h) ^ g' • x) :
    N * yA δ x = yA δ x * N ∧
      (∀ h ∈ H, ∀ a b, BreuilKisin.gB _ h (yA δ x a b) = W.zB p (OE E) (chi h) ^ (δ.c + g') * yA δ x a b) ∧
      ∀ a b, ∃ bb, yA δ x a b = tB p (OE E) ^ (δ.c + g') * bb := by
  obtain ⟨K, hK, hKH⟩ := SemistableCompatibility.RootsOfUnityResidueClasses.open_fix hN.op
  set pT := CompoundDualStructure.pT δ N
  set qT := CompoundDualStructure.qT δ N
  have hpq : pT * qT = SemistableCompatibility.tSp p (OE E) ^ δ.c • (1 : Matrix (Fin m) (Fin m) _) := CompoundDualStructure.periodMatrixMul_T hE hN.mon.nil
  set cP := pT ⊗ₖ qTᵀ with hcP
  set cQ := qT ⊗ₖ pTᵀ with hcQ
  have hPQ : cP * cQ = SemistableCompatibility.tSp p (OE E) ^ (2 * δ.c) • (1 : Matrix (Fin m × Fin m) (Fin m × Fin m) _) := by
    rw [hcP, hcQ, ← Matrix.mul_kronecker_mul, ← Matrix.transpose_mul, hpq, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.one_kronecker_one, smul_smul, ← pow_add, two_mul]
  set V : Γ p → Matrix (Fin m × Fin m) (Fin m × Fin m) (SemistableCompatibility.SemistablePeriodRing₂ p (OE E)) := fun g =>
    ((ρ₀ g).val.map (BreuilKisin.aB (p := p) (OE E)) ⊗ₖ ((ρ₀ g)⁻¹.val.map (BreuilKisin.aB (p := p) (OE E)))ᵀ).map C with hV
  have hInv := hI.ofN (OE E) H m m ρ₀ δ.P N hN.mon.nil hN.fixN hN.inv
  have hP : ∀ g ∈ H, V g * cP.map (SemistableCompatibility.galoisActionPolynomial _ g) = (C (W.zB p (OE E) (chi g)) ^ δ.c) • cP := fun g hg => by
    have e1 : (ρ₀ g).val.map (SemistableCompatibility.coeffToPolynomialPeriods p (OE E)) * pT.map (SemistableCompatibility.galoisActionPolynomial _ g) = pT := hInv g hg
    have e2 := AdjointKroneckerProduct.gq hE hI hN g hg
    have e3 : (ρ₀ g).val.map (SemistableCompatibility.coeffToPolynomialPeriods p (OE E)) * (ρ₀ g)⁻¹.val.map (SemistableCompatibility.coeffToPolynomialPeriods p (OE E)) = 1 := by
      rw [← Matrix.map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.map_one _ (map_zero _) (map_one _)]
    have e4 : qT.map (SemistableCompatibility.galoisActionPolynomial _ g) * (ρ₀ g)⁻¹.val.map (SemistableCompatibility.coeffToPolynomialPeriods p (OE E)) = (C (W.zB p (OE E) (chi g)) ^ δ.c) • qT := by
      rw [e2, Matrix.smul_mul, Matrix.mul_assoc, e3, Matrix.mul_one]
    have e5 : V g = (ρ₀ g).val.map (SemistableCompatibility.coeffToPolynomialPeriods p (OE E)) ⊗ₖ ((ρ₀ g)⁻¹.val.map (SemistableCompatibility.coeffToPolynomialPeriods p (OE E)))ᵀ := by
      rw [hV]; simp only; rw [AdjointKroneckerProduct.kron_map, Matrix.transpose_map, Matrix.map_map, Matrix.map_map]; rfl
    rw [e5, hcP, AdjointKroneckerProduct.kron_map, Matrix.transpose_map, ← Matrix.mul_kronecker_mul, ← Matrix.transpose_mul, e4, e1,
      Matrix.transpose_smul, Matrix.kronecker_smul]
  set v : Fin m × Fin m → SemistableCompatibility.SemistablePeriodRing₂ p (OE E) := fun s => C (tB p (OE E) * x s) with hv'
  have hv : ∀ g ∈ H, V g *ᵥ (fun s => SemistableCompatibility.galoisActionPolynomial _ g (v s)) = (C (W.zB p (OE E) (chi g)) ^ g') • v := fun g hg => by
    have e1 : (fun s => SemistableCompatibility.galoisActionPolynomial _ g (v s)) = fun s => C (BreuilKisin.gB _ g (tB p (OE E) * x s)) := by
      funext s; simp [hv', SemistableCompatibility.galoisActionPolynomial]
    rw [e1, hV]; simp only
    rw [CompoundDualStructure.map_C_mulVec_C, eigenvector_adj g' x g (hx g hg)]
    funext s; simp [hv', map_mul, map_pow]
  have hw := TwistedInvariantColumn.exists_column_eq_t_pow_mul hI hK cP cQ (2 * δ.c) g' δ.c (by omega) hPQ V (fun g hg => hP g (hKH hg)) v
    (fun g hg => hv g (hKH hg))
  have hgw := fun g hg => TwistedInvariantColumn.gSp_mulVec_eq_pow_add_sub_smul cP cQ (2 * δ.c) g' δ.c (by omega) hPQ (V g) g (hP g hg) v (hv g hg)
  have hexp : 2 * δ.c + g' - δ.c = δ.c + g' := by omega
  rw [hexp] at hw hgw
  have hmat : ∀ i j, (cQ *ᵥ v) (i, j) = (qT * AdjointKroneckerProduct.mat v * pT) i j := fun i j => AdjointKroneckerProduct.kron_mulVec qT pT v i j
  have hY : qT * AdjointKroneckerProduct.mat v * pT = SemistableCompatibility.nilpotentExp ((X : SemistableCompatibility.SemistablePeriodRing₂ p (OE E)) • N.map C) * (yA δ x).map C *
      SemistableCompatibility.nilpotentExp ((-X : SemistableCompatibility.SemistablePeriodRing₂ p (OE E)) • N.map C) := by
    have e1 : AdjointKroneckerProduct.mat v = (AdjointKroneckerProduct.mat (fun s => tB p (OE E) * x s)).map C := Matrix.ext fun a b => rfl
    simp only [qT, pT, CompoundDualStructure.qT, CompoundDualStructure.pT, yA, e1, Matrix.map_mul, neg_smul, Matrix.mul_assoc]
  have hn := hN.mon.nil
  have hev : (qT * AdjointKroneckerProduct.mat v * pT).map (DualNumberEvaluation₂.evD _) =
      (yA δ x).map (TrivSqZeroExt.inlHom (BmaxPlusWithCoefficients p (OE E)) (BmaxPlusWithCoefficients p (OE E))) +
        (DualNumber.eps : DualNumber (BmaxPlusWithCoefficients p (OE E))) • (N * yA δ x - yA δ x * N).map
          (TrivSqZeroExt.inlHom (BmaxPlusWithCoefficients p (OE E)) (BmaxPlusWithCoefficients p (OE E))) := by
    rw [hY, Matrix.map_mul, Matrix.map_mul, DualExponentialConjugation.ev_exp hE hn X _ DualNumberEvaluation₂.dualEval_X N rfl,
      DualExponentialConjugation.ev_exp hE hn (-X) (-DualNumber.eps) (by rw [map_neg, DualNumberEvaluation₂.dualEval_X]) (-N)
        (Matrix.ext fun a b => by simp), Matrix.map_map]
    have e2 : (yA δ x).map (⇑(DualNumberEvaluation₂.evD (BmaxPlusWithCoefficients p (OE E))) ∘ ⇑(C : BmaxPlusWithCoefficients p (OE E) →+* SemistableCompatibility.SemistablePeriodRing₂ p (OE E))) =
        (yA δ x).map (TrivSqZeroExt.inlHom (BmaxPlusWithCoefficients p (OE E)) (BmaxPlusWithCoefficients p (OE E))) :=
      Matrix.ext fun a b => by simp [DualNumberEvaluation₂.dualEval_C]
    rw [e2, DualExponentialConjugation.dual_conj]
  have key : ∀ i j, ∃ b, yA δ x i j = tB p (OE E) ^ (δ.c + g') * b ∧ (N * yA δ x - yA δ x * N) i j = 0 ∧
      (cQ *ᵥ v) (i, j) = C (yA δ x i j) := by
    intro i j
    obtain ⟨b, -, hb⟩ := hw (i, j)
    have e3 := congrArg (fun M => M i j) hev
    simp only [Matrix.map_apply] at e3
    rw [← hmat, hb, DualNumberEvaluation₂.dualEval_C] at e3
    have f1 := congrArg TrivSqZeroExt.fst e3
    have f2 := congrArg TrivSqZeroExt.snd e3
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, TrivSqZeroExt.fst_add,
      TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_mul, DualNumber.fst_eps, DualNumber.snd_eps,
      TrivSqZeroExt.inlHom_apply, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, zero_mul, add_zero, zero_add,
      smul_zero, smul_eq_mul, mul_one, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, one_mul] at f1 f2
    refine ⟨b, f1.symm, f2.symm, ?_⟩
    rw [hb, f1]
  refine ⟨?_, fun h hh a b => ?_, fun a b => ?_⟩
  · refine Matrix.ext fun i j => ?_
    obtain ⟨-, -, e, -⟩ := key i j
    exact sub_eq_zero.1 e
  · obtain ⟨-, -, -, e⟩ := key a b
    have e4 := congrFun (hgw h hh) (a, b)
    rw [Pi.smul_apply, smul_eq_mul, e] at e4
    simp only [SemistableCompatibility.galoisActionPolynomial, coe_eval₂RingHom, eval₂_C, RingHom.comp_apply] at e4
    rw [← C_pow, ← C_mul] at e4
    exact C_injective e4
  · obtain ⟨bb, e, -, -⟩ := key a b
    exact ⟨bb, e⟩

end dat

end
end AdjointTwistedInvariance
end PeriodModule
end
section

open scoped TensorProduct Matrix
open PadicHodge BreuilKisin

namespace PeriodModule
namespace PeriodQuotientInjectivity
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section dat
variable {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {m : ℕ} {lam : Sg E → Fin m → ℕ}
  {δ : Dat lam (inc (le_refl E))} {N : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE E))} {F : ℕ} [NeZero F]
  {ε : ZMod F → AinfWithCoefficients p (OE E)} {α : ZMod F → Fin m → OE E} {ν : ZMod F → Matrix (Fin m) (Fin m) (OE E)}
  {cs : Sg E → ∀ i : ℕ, i ≤ m → SemistableCompatibility.FinSubsetsOfCard m i}

abbrev IdempotentComplementIdeal (ε : ZMod F → AinfWithCoefficients p (OE E)) (j : ZMod F) : Ideal (BmaxPlusWithCoefficients p (OE E)) := Ideal.span {1 - rB p _ (ε j)}

omit [FiniteDimensional ℚ_[p] E] in
theorem q_self (j : ZMod F) : Ideal.Quotient.mk (IdempotentComplementIdeal ε j) (rB p _ (ε j)) = 1 := by
  rw [← map_one (Ideal.Quotient.mk (IdempotentComplementIdeal ε j)), Ideal.Quotient.eq]
  rw [show rB p _ (ε j) - 1 = -(1 - rB p _ (ε j)) by ring]
  exact neg_mem (Ideal.subset_span rfl)

theorem q_other (hG : SemistableCompatibility.GenericSemistableDatum lam δ N F ε α ν cs) (j k : ZMod F) (hk : k ≠ j) :
    Ideal.Quotient.mk (IdempotentComplementIdeal ε j) (rB p _ (ε k)) = 0 := by
  obtain ⟨ho, -, -⟩ := UnipotentCompoundMatrix.eps_o hG
  rw [← mul_one (Ideal.Quotient.mk (IdempotentComplementIdeal ε j) (rB p _ (ε k))), ← q_self j, ← map_mul, ho k j hk, map_zero]

theorem q_sum (hG : SemistableCompatibility.GenericSemistableDatum lam δ N F ε α ν cs) (j : ZMod F) (a : ZMod F → OE E) :
    Ideal.Quotient.mk (IdempotentComplementIdeal ε j) (∑ k, rB p _ (ε k) * BreuilKisin.aB (p := p) _ (a k)) =
      Ideal.Quotient.mk (IdempotentComplementIdeal ε j) (BreuilKisin.aB (p := p) _ (a j)) := by
  rw [map_sum, Finset.sum_eq_single j]
  · rw [map_mul, q_self, one_mul]
  · intro k _ hk; rw [map_mul, q_other hG j k hk, zero_mul]
  · intro h; exact absurd (Finset.mem_univ j) h

theorem q_inj (hG : SemistableCompatibility.GenericSemistableDatum lam δ N F ε α ν cs) (j : ZMod F) (u : OE E)
    (h : Ideal.Quotient.mk (IdempotentComplementIdeal ε j) (BreuilKisin.aB (p := p) _ u) = 0) : u = 0 := by
  obtain ⟨-, hid, -⟩ := UnipotentCompoundMatrix.eps_o hG
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton'] at h
  obtain ⟨c, hc⟩ := h
  have e1 : rB p _ (ε j) * BreuilKisin.aB (p := p) _ u = 0 := by
    rw [← hc, show rB p _ (ε j) * (c * (1 - rB p _ (ε j))) = c * (rB p _ (ε j) - rB p _ (ε j) * rB p _ (ε j)) by ring,
      hid, sub_self, mul_zero]
  have e2 : rB p _ (ε j * aR p _ u) = 0 := by rw [map_mul]; exact e1
  have e3 : ε j * aR p _ u = 0 := PadicHodge.completedAinf_to_bmaxPlus_injective (PadicHodge.integers_isCoefficientRing E) (by rw [e2, map_zero])
  exact hG.eps.ne j u e3

theorem q_aB_inj (hG : SemistableCompatibility.GenericSemistableDatum lam δ N F ε α ν cs) (j : ZMod F) (u v : OE E)
    (h : Ideal.Quotient.mk (IdempotentComplementIdeal ε j) (BreuilKisin.aB (p := p) _ u) = Ideal.Quotient.mk (IdempotentComplementIdeal ε j) (BreuilKisin.aB (p := p) _ v)) :
    u = v := by
  rw [← sub_eq_zero]
  apply q_inj hG j
  rw [map_sub, map_sub, h, sub_self]

end dat

end
end PeriodQuotientInjectivity
end PeriodModule
end
section

open scoped Matrix

namespace PeriodModule
namespace LeftInverseKernelTransfer
noncomputable section

theorem left_inv {D κ ι : Type} [CommRing D] [IsDomain D] [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    (T : Matrix κ ι D) (hT : ∀ v : ι → D, T *ᵥ v = 0 → v = 0) :
    ∃ (L : Matrix ι κ D) (d : D), d ≠ 0 ∧ L * T = d • (1 : Matrix ι ι D) := by
  classical
  set K := FractionRing D
  have hinj : Function.Injective (algebraMap D K) := IsFractionRing.injective D K
  have hK : Function.Injective (T.map (algebraMap D K)).mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    obtain ⟨⟨c, hc⟩, hcw⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors D)
      (Finset.univ.image w)
    choose v hv using fun j => hcw (w j) (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    have e1 : T *ᵥ v = 0 := by
      funext a
      apply hinj
      have := congrFun hw a
      simp only [Matrix.mulVecLin_apply, Pi.zero_apply] at this
      rw [Pi.zero_apply, map_zero, RingHom.map_mulVec]
      have e2 : (⇑(algebraMap D K) ∘ v) = (algebraMap D K c) • w := by
        funext j; rw [Function.comp_apply, hv j, Pi.smul_apply, smul_eq_mul]
        exact Algebra.smul_def _ _
      rw [e2, Matrix.mulVec_smul, Pi.smul_apply, this, smul_zero]
    have e3 := hT v e1
    funext j
    have e4 := hv j
    rw [e3, Pi.zero_apply, map_zero, Algebra.smul_def] at e4
    have hc0 : algebraMap D K c ≠ 0 := IsLocalization.to_map_ne_zero_of_mem_nonZeroDivisors K le_rfl hc
    exact (mul_eq_zero.1 e4.symm).resolve_left hc0
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.2 hK)
  set L0 := LinearMap.toMatrix' g
  have hL0 : L0 * T.map (algebraMap D K) = 1 := by
    rw [← LinearMap.toMatrix'_toLin' (T.map (algebraMap D K)), ← LinearMap.toMatrix'_comp]
    rw [show Matrix.toLin' (T.map (algebraMap D K)) = (T.map (algebraMap D K)).mulVecLin from rfl, hg]
    exact LinearMap.toMatrix'_id
  obtain ⟨⟨c, hc⟩, hcw⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors D)
    (Finset.univ.image fun ij : ι × κ => L0 ij.1 ij.2)
  choose L hL using fun (i : ι) (j : κ) => hcw (L0 i j) (Finset.mem_image_of_mem _ (Finset.mem_univ (i, j)))
  refine ⟨Matrix.of L, c, nonZeroDivisors.ne_zero hc, ?_⟩
  apply Matrix.map_injective hinj
  show (Matrix.of L * T).map (algebraMap D K) = (c • (1 : Matrix ι ι D)).map (algebraMap D K)
  rw [Matrix.map_mul, Matrix.map_smul' _ _ _ (map_mul _), Matrix.map_one _ (map_zero _) (map_one _)]
  have e : (Matrix.of L).map (algebraMap D K) = algebraMap D K c • L0 := by
    ext i j; rw [Matrix.map_apply, Matrix.of_apply, hL i j, Matrix.smul_apply, Algebra.smul_def]; rfl
  rw [e, Matrix.smul_mul, hL0]

theorem ker_tr {D R κ : Type} [CommRing D] [IsDomain D] [CommRing R] [Fintype κ] [DecidableEq κ] (f : D →+* R)
    (htf : ∀ (a : D) (r : R), a ≠ 0 → f a * r = 0 → r = 0) (T : Matrix κ κ D) (S : κ → Prop) (s₀ : κ)
    (hT0 : ∀ s, T s s₀ = 0)
    (hG : ∀ x : κ → D, (∀ s, x s ≠ 0 → S s) → T *ᵥ x = 0 → ∀ s, s ≠ s₀ → x s = 0)
    (y : κ → R) (hy : ∀ s, y s ≠ 0 → S s) (hTy : T.map f *ᵥ y = 0) : ∀ s, s ≠ s₀ → y s = 0 := by
  classical
  let P : κ → Prop := fun s => S s ∧ s ≠ s₀
  let T' : Matrix κ {s // P s} D := fun a j => T a j.1
  have split : ∀ {M : Type} [AddCommMonoid M] (g : κ → M), (∀ s, ¬ P s → g s = 0) →
      ∑ s, g s = ∑ j : {s // P s}, g j.1 := fun g hg => by
    rw [← Fintype.sum_subtype_add_sum_subtype P g, Fintype.sum_eq_zero (fun j : {s // ¬ P s} => g j.1)
      (fun j => hg j.1 j.2), add_zero]
  have hT' : ∀ v : {s // P s} → D, T' *ᵥ v = 0 → v = 0 := fun v hv => by
    let x : κ → D := fun s => if h : P s then v ⟨s, h⟩ else 0
    have hx : T *ᵥ x = 0 := by
      funext a
      have := congrFun hv a
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at this ⊢
      rw [split (fun s => T a s * x s) (fun s hs => by simp [x, hs])]
      rw [← this]; refine Finset.sum_congr rfl fun j _ => ?_
      simp [x, j.2, T']
    have h0 := hG x (fun s hs => by by_contra h; simp [x, P, h] at hs) hx
    funext j
    have := h0 j.1 j.2.2
    simpa [x, j.2] using this
  obtain ⟨L, d, hd, hL⟩ := left_inv T' hT'
  have hy' : T'.map f *ᵥ (fun j => y j.1) = 0 := by
    funext a
    have := congrFun hTy a
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Matrix.map_apply] at this ⊢
    rw [split (fun s => f (T a s) * y s) (fun s hs => by
      by_cases h1 : s = s₀
      · subst h1; rw [hT0, map_zero, zero_mul]
      · have : ¬ S s := fun h2 => hs ⟨h2, h1⟩
        have : y s = 0 := by by_contra h3; exact this (hy s h3)
        rw [this, mul_zero])] at this
    exact this
  have e1 : (L.map f * T'.map f) *ᵥ (fun j => y j.1) = 0 := by
    rw [← Matrix.mulVec_mulVec, hy', Matrix.mulVec_zero]
  rw [← Matrix.map_mul, hL, Matrix.map_smul' _ _ _ (map_mul _), Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.smul_mulVec, Matrix.one_mulVec] at e1
  intro s hs
  by_cases hS : S s
  · have := congrFun e1 ⟨s, hS, hs⟩
    rw [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    exact htf d _ hd this
  · by_contra h3; exact hS (hy s h3)

end
end LeftInverseKernelTransfer
end PeriodModule
end
section

open scoped TensorProduct Matrix
open PadicHodge BreuilKisin Polynomial

namespace PeriodModule
namespace CompoundMatrixDerivative
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem cmpDer_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {m : ℕ} (i : ℕ)
    (M : Matrix (Fin m) (Fin m) R) : SemistableCompatibility.cmpDer i (M.map f) = (SemistableCompatibility.cmpDer i M).map f := by
  unfold SemistableCompatibility.cmpDer
  have e : ((1 : Matrix (Fin m) (Fin m) S[X]) + (X : S[X]) • (M.map f).map C) =
      ((1 : Matrix (Fin m) (Fin m) R[X]) + (X : R[X]) • M.map C).map (mapRingHom f) := by
    rw [Matrix.map_add _ (map_add _), Matrix.map_one _ (map_zero _) (map_one _)]
    congr 1
    refine Matrix.ext fun a b => ?_
    simp [Matrix.map_apply]
  rw [e]
  change (cmp i _).map _ = ((cmp i _).map _).map f
  rw [compound_laws.map _ _ (mapRingHom f)]
  refine Matrix.ext fun a b => ?_
  simp [Matrix.map_apply, coeff_map]

theorem cmpDer_initialSegment_eq_zero {R : Type} [CommRing R] {m : ℕ} (M : Matrix (Fin m) (Fin m) R) (hM : UnipotentCompoundMatrix.SUp M)
    {i : ℕ} (hi : i ≤ m) (s : Sub m i) : SemistableCompatibility.cmpDer i M s (SemistableCompatibility.initialSegmentSubset m i hi) = 0 := by
  unfold SemistableCompatibility.cmpDer
  change ((cmp i _).map _) s (SemistableCompatibility.initialSegmentSubset m i hi) = 0
  have hbt : ((1 : Matrix (Fin m) (Fin m) R[X]) + (X : R[X]) • M.map C).BlockTriangular id := by
    intro a b hab
    have hne : a ≠ b := fun h => by subst h; exact lt_irrefl _ hab
    simp [Matrix.one_apply, hne, hM a b (le_of_lt hab)]
  rw [Matrix.map_apply, compound_laws.tri _ m i _ s (SemistableCompatibility.initialSegmentSubset m i hi) hbt fun a ha b hb => by
    rw [UnipotentCompoundMatrix.mem_initialSegmentSubset] at ha ⊢; omega]
  split_ifs
  · rw [Finset.prod_eq_one fun a _ => by
      rw [Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply, Matrix.map_apply, hM a a le_rfl, map_zero,
        smul_zero, add_zero]]
    show Polynomial.coeff (1 : R[X]) 1 = 0
    rw [Polynomial.coeff_one]; simp
  · simp

theorem exists_mul_eq_p_pow {E : PadicCoeffField p} (a : OE E) (ha : a ≠ 0) : ∃ (K : ℕ) (q : OE E), a * q = (p : OE E) ^ K := by
  have ha' : ((a : OE E) : Qp p) ≠ 0 := fun h => ha (Subtype.ext h)
  have hpos : 0 < ‖((a : OE E) : Qp p)‖ := norm_pos_iff.2 ha'
  have hp1 : ‖(p : Qp p)‖ < 1 := by
    have : (p : Qp p) = ((p : ℚ_[p]) : Qp p) := by simp
    rw [this, PadicAlgCl.norm_extends]; exact Padic.norm_p_lt_one
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hpos hp1
  have hm : (p : Qp p) ∈ E := by
    have := E.algebraMap_mem (p : ℚ_[p]); simpa using this
  refine ⟨K, ⟨⟨(p : Qp p) ^ K / (a : Qp p), E.div_mem (pow_mem hm K) a.2.1, ?_⟩, ?_⟩⟩
  · rw [norm_div, norm_pow, div_le_one hpos]; exact hK.le
  · apply Subtype.ext
    change (a : Qp p) * ((p : Qp p) ^ K / (a : Qp p)) = ((p : OE E) : Qp p) ^ K
    push_cast
    field_simp

end
end CompoundMatrixDerivative
end PeriodModule
end
section

open scoped TensorProduct Matrix
open PadicHodge BreuilKisin Polynomial

namespace PeriodModule
namespace InitialSubsetSupport
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section dat
variable {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {m : ℕ} {lam : Sg E → Fin m → ℕ}
  {δ : Dat lam (inc (le_refl E))} {N : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE E))} {F : ℕ} [NeZero F]
  {ε : ZMod F → AinfWithCoefficients p (OE E)} {α : ZMod F → Fin m → OE E} {ν : ZMod F → Matrix (Fin m) (Fin m) (OE E)}
  {cs : Sg E → ∀ i : ℕ, i ≤ m → SemistableCompatibility.FinSubsetsOfCard m i}

abbrev I0 (ε : ZMod F → AinfWithCoefficients p (OE E)) : Ideal (BmaxPlusWithCoefficients p (OE E)) := Ideal.span {1 - rB p _ (ε 0)}

theorem q_e0 (ε : ZMod F → AinfWithCoefficients p (OE E)) :
    Ideal.Quotient.mk (I0 ε) (rB p _ (ε 0)) = 1 := by
  rw [← map_one (Ideal.Quotient.mk (I0 ε)), Ideal.Quotient.eq]
  rw [show rB p _ (ε 0) - 1 = -(1 - rB p _ (ε 0)) by ring]
  exact neg_mem (Ideal.subset_span rfl)

theorem quotient_idempotent_eq_zero (hG : SemistableCompatibility.GenericSemistableDatum lam δ N F ε α ν cs) (j : ZMod F) (hj : j ≠ 0) :
    Ideal.Quotient.mk (I0 ε) (rB p _ (ε j)) = 0 := by
  obtain ⟨ho, -, -⟩ := UnipotentCompoundMatrix.eps_o hG
  rw [← mul_one (Ideal.Quotient.mk (I0 ε) (rB p _ (ε j))), ← q_e0 ε, ← map_mul, ho j 0 hj, map_zero]

theorem q_ker (hG : SemistableCompatibility.GenericSemistableDatum lam δ N F ε α ν cs) (b : BmaxPlusWithCoefficients p (OE E)) (h : Ideal.Quotient.mk (I0 ε) b = 0) :
    rB p _ (ε 0) * b = 0 := by
  obtain ⟨-, hid, -⟩ := UnipotentCompoundMatrix.eps_o hG
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton'] at h
  obtain ⟨c, rfl⟩ := h
  rw [show rB p _ (ε 0) * (c * (1 - rB p _ (ε 0))) = c * (rB p _ (ε 0) - rB p _ (ε 0) * rB p _ (ε 0)) by ring,
    hid, sub_self, mul_zero]

theorem n_q (hG : SemistableCompatibility.GenericSemistableDatum lam δ N F ε α ν cs) :
    N.map (Ideal.Quotient.mk (I0 ε)) = (ν 0).map ((Ideal.Quotient.mk (I0 ε)).comp (BreuilKisin.aB (p := p) _)) := by
  rw [hG.mon]
  refine Matrix.ext fun a b => ?_
  rw [Matrix.map_apply, Matrix.sum_apply, map_sum, Finset.sum_eq_single 0]
  · simp [q_e0 ε]
  · intro j _ hj; simp [quotient_idempotent_eq_zero hG j hj]
  · intro h; exact absurd (Finset.mem_univ 0) h

theorem quotient_torsionFree₂ (a : OE E) (ha : a ≠ 0) (r : BmaxPlusWithCoefficients p (OE E) ⧸ I0 ε)
    (h : ((Ideal.Quotient.mk (I0 ε)).comp (BreuilKisin.aB (p := p) _)) a * r = 0) : r = 0 := by
  obtain ⟨K, q, hq⟩ := CompoundMatrixDerivative.exists_mul_eq_p_pow a ha
  have hu : IsUnit ((Ideal.Quotient.mk (I0 ε)) ((p : BmaxPlusWithCoefficients p (OE E)) ^ K)) := (PadicHodge.isUnit_p_bmaxPlusWithCoefficients.pow K).map _
  have e : (Ideal.Quotient.mk (I0 ε)) ((p : BmaxPlusWithCoefficients p (OE E)) ^ K) * r = 0 := by
    rw [show ((p : BmaxPlusWithCoefficients p (OE E)) ^ K) = BreuilKisin.aB (p := p) _ q * BreuilKisin.aB (p := p) _ a by
      rw [← map_mul, mul_comm, hq, map_pow, map_natCast]]
    rw [map_mul, mul_assoc]
    have h' : (Ideal.Quotient.mk (I0 ε)) (BreuilKisin.aB (p := p) _ a) * r = 0 := h
    rw [h', mul_zero]
  exact (hu.mul_right_eq_zero).1 e

theorem phi_eps (hG : SemistableCompatibility.GenericSemistableDatum lam δ N F ε α ν cs) (k : ZMod F) :
    BreuilKisin.fB (p := p) _ (rB p _ (ε k)) = rB p _ (ε (k + 1)) := by
  rw [show BreuilKisin.fB (p := p) (OE E) = (mφ p (OE E)).B from rfl, Mor.morphism_map_toBmax, hG.eps.phi k]

theorem eq_zero_of_ne_initialSegmentSubset (hPE : PerChrE p) {H : Subgroup (Γ p)} (hB : Big H E) (hH : IsOpen (H : Set (Γ p)))
    (hR : RDx H F) (hεH : ∀ h ∈ H, ∀ j, (mσ _ h).R (ε j) = ε j) (hG : SemistableCompatibility.GenericSemistableDatum lam δ N F ε α ν cs)
    {η : Γ p → (OE E)ˣ} {ew : Γ p → ℤ} (i : ℕ) (hi : i ≤ m)
    (hη : CharacterGroupOperations.IsCrystallineCharacter₂ H F η ((WedgePeriodExistence.cI α i : OE E) : Qp p) ew) (d : ℕ) (y : Sub m i → BmaxPlusWithCoefficients p (OE E))
    (hD : SemistableCompatibility.cmpDer i N *ᵥ y = 0) (hI : ∀ s, IsTwistedInvariantPeriod p H η⁻¹ d (y s))
    (hφ : ∀ s, (∑ j, rB p _ (ε j) * BreuilKisin.aB _ (∏ l ∈ s.1, α j l)) * BreuilKisin.fB _ (y s) = (p : BmaxPlusWithCoefficients p (OE E)) ^ d * y s) :
    ∀ s, s ≠ SemistableCompatibility.initialSegmentSubset m i hi → y s = 0 := by
  have hη' := CharacterGroupOperations.isCrystallineCharacter_inv hη
  have hvan : ∀ s, ¬ (∏ j, ∏ l ∈ s.1, α j l = ∏ j, ∏ l ∈ (SemistableCompatibility.initialSegmentSubset m i hi).1, α j l) → y s = 0 := by
    intro s hs
    have hb0 : ∀ j, (∏ l ∈ s.1, α j l) ≠ 0 := fun j => Finset.prod_ne_zero_iff.2 fun l _ => FrobeniusEigenvalueNonzero.alpha_ne hG j l
    refine (hPE E H F d ε (fun j => ∏ l ∈ s.1, α j l) η⁻¹ ((WedgePeriodExistence.cI α i : OE E) : Qp p)⁻¹ (-ew) hB hH hR
      hG.eps hεH hb0 hη'.1 hη'.2.1 hη'.2.2).1 ?_ (y s) (hI s) (hφ s)
    intro h1
    apply hs
    have h2 : ((∏ j, ∏ l ∈ s.1, α j l : OE E) : Qp p) = ((WedgePeriodExistence.cI α i : OE E) : Qp p) := by
      have hc : ((WedgePeriodExistence.cI α i : OE E) : Qp p) ≠ 0 := fun h => WedgePeriodExistence.cI_ne hG i (Subtype.ext h)
      rw [inv_mul_eq_one₀ hc] at h1
      push_cast at h1 ⊢
      exact h1.symm
    rw [← WedgePeriodExistence.initialProduct_eq_prod_prod α i hi]
    exact Subtype.ext h2
  set π := Ideal.Quotient.mk (I0 ε) with hπ
  have h0 : ∀ s, s ≠ SemistableCompatibility.initialSegmentSubset m i hi → π (y s) = 0 := by
    refine LeftInverseKernelTransfer.ker_tr (π.comp (BreuilKisin.aB (p := p) _)) (fun a r ha h => quotient_torsionFree₂ a ha r h) (SemistableCompatibility.cmpDer i (ν 0))
      (fun s => ∏ j, ∏ l ∈ s.1, α j l = ∏ j, ∏ l ∈ (SemistableCompatibility.initialSegmentSubset m i hi).1, α j l) (SemistableCompatibility.initialSegmentSubset m i hi)
      (fun s => CompoundMatrixDerivative.cmpDer_initialSegment_eq_zero (ν 0) (fun a b hab => hG.upper 0 a b hab) hi s) (hG.g1 i hi) (fun s => π (y s))
      (fun s hs => by by_contra h; exact hs (by rw [hvan s h, map_zero])) ?_
    rw [← CompoundMatrixDerivative.cmpDer_map, ← n_q hG, CompoundMatrixDerivative.cmpDer_map]
    funext s
    have e := RingHom.map_mulVec π (SemistableCompatibility.cmpDer i N) y s
    rw [hD, Pi.zero_apply, map_zero] at e
    exact e.symm
  intro s hs
  have hk : ∀ k : ℕ, rB p _ (ε (k : ZMod F)) * y s = 0 := by
    intro k
    induction k with
    | zero => rw [Nat.cast_zero]; exact q_ker hG _ (h0 s hs)
    | succ k ih =>
      obtain ⟨ho, -, -⟩ := UnipotentCompoundMatrix.eps_o hG
      have e1 := congrArg (fun z => rB p _ (ε ((k : ZMod F) + 1)) * z) (hφ s)
      have e2 : rB p _ (ε ((k : ZMod F) + 1)) * ((∑ j, rB p _ (ε j) * BreuilKisin.aB _ (∏ l ∈ s.1, α j l)) *
          BreuilKisin.fB _ (y s)) = BreuilKisin.aB _ (∏ l ∈ s.1, α ((k : ZMod F) + 1) l) *
            BreuilKisin.fB _ (rB p _ (ε (k : ZMod F)) * y s) := by
        have e3 : BreuilKisin.fB (p := p) _ (rB p _ (ε (k : ZMod F)) * y s) = rB p _ (ε ((k : ZMod F) + 1)) * BreuilKisin.fB _ (y s) := by
          rw [map_mul, phi_eps hG]
        rw [e3, Finset.sum_mul, Finset.mul_sum, Finset.sum_eq_single ((k : ZMod F) + 1)]
        · obtain ⟨-, hid, -⟩ := UnipotentCompoundMatrix.eps_o hG
          rw [← mul_assoc, ← mul_assoc, hid]; ring
        · intro j _ hj
          rw [← mul_assoc, ← mul_assoc, ho _ j (Ne.symm hj), zero_mul, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [e2, ih, map_zero, mul_zero] at e1
      rw [Nat.cast_succ]
      have hu : IsUnit ((p : BmaxPlusWithCoefficients p (OE E)) ^ d) := PadicHodge.isUnit_p_bmaxPlusWithCoefficients.pow d
      rw [mul_left_comm] at e1
      exact (hu.mul_right_eq_zero).1 e1.symm
  obtain ⟨-, -, hs1⟩ := UnipotentCompoundMatrix.eps_o hG
  rw [← one_mul (y s), ← hs1, Finset.sum_mul]
  refine Finset.sum_eq_zero fun j _ => ?_
  have := hk j.val
  rwa [ZMod.natCast_zmod_val] at this

end dat

end
end InitialSubsetSupport
end PeriodModule
end
section

open scoped TensorProduct Matrix
open PadicHodge BreuilKisin

namespace PeriodModule
namespace CharacterUntwisting
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem finite_quotient_of_isOpen {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) : Finite (Γ p ⧸ H) :=
  Subgroup.quotient_finite_of_isOpen H hH

theorem deRhamBasis_char_weight_unique (hD : PhiModuleTheory.T.DeRhamBasisLaws p) {E : PadicCoeffField p} {H : Subgroup (Γ p)} {η : Γ p → (OE E)ˣ}
    (hc : IsRepL H (chL η)) {δ : Γ p} {w w' : ℤ} (h1 : PhiModuleTheory.T.DBs (chL η) δ ![w])
    (h2 : PhiModuleTheory.T.DBs (chL η) δ ![w']) : w = w' := by
  have a := PadicHodge.W.HasWeightEigenbasis₂.has (hD.hb _ _ δ _ h1) hc
  have b := PadicHodge.W.HasWeightEigenbasis₂.has (hD.hb _ _ δ _ h2) hc
  have := LinearWeightUniqueness.ht_uniq a b
  simpa using this

theorem exists_lower_bound_weight_of_dbs (hD : PhiModuleTheory.T.DeRhamBasisLaws p) {E : PadicCoeffField p} {H : Subgroup (Γ p)} {η : Γ p → (OE E)ˣ} {ew : Γ p → ℤ}
    (hH : IsOpen (H : Set (Γ p))) (hc : IsRepL H (chL η)) (hdb : ∀ δ, PhiModuleTheory.T.DBs (chL η) δ ![ew δ]) :
    ∃ C : ℕ, ∀ δ, -(C : ℤ) ≤ ew δ := by
  have := finite_quotient_of_isOpen hH
  let _ := Fintype.ofFinite (Γ p ⧸ H)
  refine ⟨∑ q : Γ p ⧸ H, (ew q.out).natAbs, fun δ => ?_⟩
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul H δ
  set q : Γ p ⧸ H := (δ : Γ p ⧸ H)
  have e1 : δ = q.out * (h : Γ p)⁻¹ := by rw [hh]; group
  have e2 : PhiModuleTheory.T.DBs (chL η) q.out ![ew δ] := by
    have := hdb δ
    rw [e1] at this
    exact (hD.dep _ H _ _ _ hc _ (H.inv_mem h.2)).1 (by rw [← e1]; exact hdb δ)
  have e3 : ew δ = ew q.out := deRhamBasis_char_weight_unique hD hc e2 (hdb q.out)
  rw [e3]
  have e4 : (ew q.out).natAbs ≤ ∑ q : Γ p ⧸ H, (ew q.out).natAbs :=
    Finset.single_le_sum (f := fun q : Γ p ⧸ H => (ew q.out).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ q)
  have e5 : -((ew q.out).natAbs : ℤ) ≤ ew q.out := by
    have := Int.natAbs_neg (ew q.out); omega
  have e6 : ((ew q.out).natAbs : ℤ) ≤ ((∑ q : Γ p ⧸ H, (ew q.out).natAbs : ℕ) : ℤ) := by exact_mod_cast e4
  linarith

theorem cyc_aB {E : PadicCoeffField p} (h : Γ p) :
    BreuilKisin.aB (p := p) (OE E) ((DiagonalSubsetCharacters.integralCyclotomicCharacter E h : (OE E)ˣ) : OE E) = W.zB p (OE E) (chi h) :=
  BreuilKisin.CoefficientPeriodRings.aB_alg _

theorem exists_untwisted_period (hPE : PerChrE p) (hD : PhiModuleTheory.T.DeRhamBasisLaws p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {m : ℕ}
    {lam : Sg E → Fin m → ℕ} {δ : Dat lam (inc (le_refl E))} {N : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE E))}
    {F : ℕ} [NeZero F] {ε : ZMod F → AinfWithCoefficients p (OE E)} {α : ZMod F → Fin m → OE E}
    {ν : ZMod F → Matrix (Fin m) (Fin m) (OE E)} {cs : Sg E → ∀ i : ℕ, i ≤ m → SemistableCompatibility.FinSubsetsOfCard m i}
    {H : Subgroup (Γ p)} (hB : Big H E) (hH : IsOpen (H : Set (Γ p))) (hR : RDx H F)
    (hεH : ∀ h ∈ H, ∀ j, (mσ _ h).R (ε j) = ε j) (hG : SemistableCompatibility.GenericSemistableDatum lam δ N F ε α ν cs)
    {η : Γ p → (OE E)ˣ} {ew : Γ p → ℤ} (i : ℕ)
    (hη : CharacterGroupOperations.IsCrystallineCharacter₂ H F η ((WedgePeriodExistence.cI α i : OE E) : Qp p) ew) :
    ∃ (u : BmaxPlusWithCoefficients p (OE E)) (K e : ℕ), u ∈ nonZeroDivisors (BmaxPlusWithCoefficients p (OE E)) ∧ K ≤ e ∧ ∀ h ∈ H,
      BreuilKisin.aB (p := p) _ ((η h : (OE E)ˣ) : OE E) * W.zB p (OE E) (chi h) ^ K * BreuilKisin.gB _ h u =
        W.zB p (OE E) (chi h) ^ e * u := by
  obtain ⟨K, q, hq⟩ := CompoundMatrixDerivative.exists_mul_eq_p_pow _ (WedgePeriodExistence.cI_ne hG i)
  obtain ⟨C, hC⟩ := exists_lower_bound_weight_of_dbs hD hH hη.1.1 hη.2.2
  have hcyc := CyclotomicCharacterFrobenius.cyc_chr hD E H F hH (PeriodModule.cyclotomicCrystallineFrobenius_holds p H F hH hR).2
  have hpow := CharacterGroupOperations.isCrystallineCharacter_prod H F hH (fun _ : ℕ => DiagonalSubsetCharacters.integralCyclotomicCharacter E) (fun _ => ((p : Qp p) ^ F)⁻¹)
    (fun _ => fun _ => (-1 : ℤ)) (fun _ => hcyc) (Finset.range K)
  have hψ := CharacterGroupOperations.isCrystallineCharacter_mul hη hpow
  set ψ := η * ∏ l ∈ Finset.range K, (fun _ : ℕ => DiagonalSubsetCharacters.integralCyclotomicCharacter E) l with hψdef
  set q' : OE E := q * (p : OE E) ^ (K * (F - 1)) with hq'
  have hcq : WedgePeriodExistence.cI α i * q' = (p : OE E) ^ (K * F) := by
    have hF1 : 1 ≤ F := Nat.one_le_iff_ne_zero.2 (NeZero.ne F)
    have hF2 : F - 1 + 1 = F := Nat.sub_add_cancel hF1
    rw [hq', ← mul_assoc, hq, ← pow_add]; congr 1
    rw [add_comm, ← Nat.mul_succ, Nat.succ_eq_add_one, hF2]
  set b : ZMod F → OE E := fun j => if j = 0 then q' else 1 with hb
  have hq0 : q' ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hcq
    exact pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero) hcq.symm
  have hb0 : ∀ j, b j ≠ 0 := fun j => by simp only [hb]; split_ifs; exacts [hq0, one_ne_zero]
  have hprod : ∏ j, b j = q' := by simp [hb, Finset.prod_ite_eq']
  have hβ : (((WedgePeriodExistence.cI α i : OE E) : Qp p) * ∏ l ∈ Finset.range K, ((p : Qp p) ^ F)⁻¹) *
      ∏ j, ((b j : OE E) : Qp p) = 1 := by
    have e1 : ∏ j, ((b j : OE E) : Qp p) = ((q' : OE E) : Qp p) := by
      rw [← hprod]; push_cast; rfl
    rw [e1, Finset.prod_const, Finset.card_range, mul_right_comm]
    have e2 : ((WedgePeriodExistence.cI α i : OE E) : Qp p) * ((q' : OE E) : Qp p) = (p : Qp p) ^ (K * F) := by
      have := congrArg (fun x : OE E => (x : Qp p)) hcq
      push_cast at this; exact this
    rw [e2, inv_pow, ← pow_mul, mul_comm F K, mul_inv_cancel₀]
    exact pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have hw : ∀ d, 0 ≤ ((K + C : ℕ) : ℤ) + (ew + ∑ l ∈ Finset.range K, fun _ : Γ p => (-1 : ℤ)) d := by
    intro d
    have := hC d
    have e3 : (∑ l ∈ Finset.range K, fun _ : Γ p => (-1 : ℤ)) d = -(K : ℤ) := by simp [Finset.sum_apply]
    rw [Pi.add_apply, e3]
    push_cast; linarith
  obtain ⟨hv, hnz, hl⟩ := hPE E H F (K + C) ε b ψ _ _ hB hH hR hG.eps hεH hb0 hψ.1 hψ.2.1 hψ.2.2
  obtain ⟨-, -, hex⟩ := hl hβ
  obtain ⟨u, hu0, huI, huφ⟩ := hex hw
  refine ⟨u, K, K + C, hnz u hu0 huI huφ, Nat.le_add_right K C, fun h hh => ?_⟩
  have e := huI h hh
  rw [← e, hψdef]
  simp only [Pi.mul_apply, Finset.prod_const, Finset.card_range, Pi.pow_apply, Units.val_mul,
    Units.val_pow_eq_pow_val, map_mul, map_pow, cyc_aB]

end
end CharacterUntwisting
end PeriodModule
end

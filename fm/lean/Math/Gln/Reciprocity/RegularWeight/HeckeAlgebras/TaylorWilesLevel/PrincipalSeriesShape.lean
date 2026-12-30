import Mathlib
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.FreeModule
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.CommonEigenvectors
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.IdempotentFactorisation
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.LocalFieldParahorics
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
section

open scoped Matrix
open Matrix Polynomial

noncomputable section
namespace FramedDeformation.DiagonalTriangularPowers

variable {a : ℕ} {K : Type} [Field K]

lemma diag_mul_tri {M N : Matrix (Fin a) (Fin a) K} (hM : M.BlockTriangular id) (hN : N.BlockTriangular id)
    (i : Fin a) : (M * N) i i = M i i * N i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with h | h
    · rw [hM (by simpa using h), zero_mul]
    · rw [hN (by simpa using h), mul_zero]
  · intro h; exact absurd (Finset.mem_univ i) h

lemma diag_pow_tri {M : Matrix (Fin a) (Fin a) K} (hM : M.BlockTriangular id) (i : Fin a) (j : ℕ) :
    (M ^ j) i i = M i i ^ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, diag_mul_tri (hM.pow j) hM, ih, pow_succ]

lemma conj_pow (X : GL (Fin a) K) (A : Matrix (Fin a) (Fin a) K) (j : ℕ) :
    (X.val * A * X⁻¹.val) ^ j = X.val * A ^ j * X⁻¹.val := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, ih, pow_succ]
    have h1 : X⁻¹.val * X.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    calc X.val * A ^ j * X⁻¹.val * (X.val * A * X⁻¹.val)
        = X.val * A ^ j * (X⁻¹.val * X.val) * A * X⁻¹.val := by simp only [Matrix.mul_assoc]
      _ = X.val * (A ^ j * A) * X⁻¹.val := by rw [h1, Matrix.mul_one]; simp only [Matrix.mul_assoc]

theorem conv (X : GL (Fin a) K) (A T : Matrix (Fin a) (Fin a) K) (d c : Fin a → K)
    (hT : X.val * T * X⁻¹.val = Matrix.diagonal d) (hA : (X.val * A * X⁻¹.val).BlockTriangular id)
    (hAd : ∀ i, (X.val * A * X⁻¹.val) i i = c i) :
    A.charpoly = ∏ s, (Polynomial.X - Polynomial.C (c s)) ∧
      ∀ j : ℕ, (T * A ^ j).trace = ∑ s, d s * c s ^ j := by
  have hinv : X⁻¹.val = (X.val)⁻¹ := Matrix.coe_units_inv X
  constructor
  · have h := Matrix.charpoly_units_conj X A
    rw [← hinv] at h
    rw [← h, Matrix.charpoly_of_isUpperTriangular _ hA]
    simp only [hAd]
  · intro j
    have h := Matrix.trace_units_conj X (T * A ^ j)
    rw [← h]
    have e : X.val * (T * A ^ j) * X⁻¹.val = (X.val * T * X⁻¹.val) * (X.val * A * X⁻¹.val) ^ j := by
      rw [conj_pow]
      have h1 : X⁻¹.val * X.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      calc X.val * (T * A ^ j) * X⁻¹.val = X.val * T * (X⁻¹.val * X.val) * A ^ j * X⁻¹.val := by
            rw [h1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = _ := by simp only [Matrix.mul_assoc]
    rw [e, hT, Matrix.trace]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Matrix.diag_apply, Matrix.diagonal_mul, diag_pow_tri hA, hAd]

end FramedDeformation.DiagonalTriangularPowers
end
end
section

open scoped Matrix Classical NumberField TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter IsDedekindDomain
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace FramedDeformation.UOperatorProductTameRelation
open FramedDeformation.DefiniteUnitaryForms FramedDeformation.AuxiliaryLevelStatements FramedDeformation.TameSemisimpleStatements FramedDeformation.IwahoriEigenformStatements

variable {l : ℕ} [Fact l.Prime] {E : Cf l} {I : Type} {q m : ℕ}

lemma uS_zero_eq_one (lam : DefiniteSystemTruncation.THk E I q m →ₐ[OE E] Ql l) (i : Fin q) : uS lam i 0 = 1 := by
  simp [uS]

lemma uS_succ_eq_uI (lam : DefiniteSystemTruncation.THk E I q m →ₐ[OE E] Ql l) (i : Fin q) (k : Fin m) :
    uS lam i (k.val + 1) = lam (DefiniteSystemTruncation.uI (i, k)) := by
  rw [uS, dif_pos ⟨by omega, k.2⟩]
  rfl

lemma uS_ne_zero (lam : DefiniteSystemTruncation.THk E I q m →ₐ[OE E] Ql l) (i : Fin q) (hU : ∀ k : Fin m, lam (DefiniteSystemTruncation.uI (i, k)) ≠ 0)
    (j : ℕ) : uS lam i j ≠ 0 := by
  unfold uS
  split_ifs with h
  · exact hU _
  · exact one_ne_zero

lemma uPrev_eq (lam : DefiniteSystemTruncation.THk E I q m →ₐ[OE E] Ql l) (i : Fin q) (s : Fin m) :
    lam (DefiniteSystemTruncation.uPrev i s) = uS lam i s.val := by
  unfold DefiniteSystemTruncation.uPrev uS
  by_cases h : s.val = 0
  · rw [dif_pos h, dif_neg (by omega), map_one]
  · rw [dif_neg h, dif_pos ⟨by omega, by omega⟩]

lemma xi_factor (lam : DefiniteSystemTruncation.THk E I q m →ₐ[OE E] Ql l) (i : Fin q) (N : ℕ)
    (hX : lam (DefiniteSystemTruncation.xiI N i) ≠ 0) (s s' : Fin m) (hss : s ≠ s') :
    (N : Ql l) ^ (s.val + 1) * uS lam i (s.val + 1) * uS lam i s'.val -
      (N : Ql l) ^ s'.val * uS lam i (s'.val + 1) * uS lam i s.val ≠ 0 := by
  unfold DefiniteSystemTruncation.xiI at hX
  rw [map_prod] at hX
  have h1 := (Finset.prod_ne_zero_iff.mp hX) s (Finset.mem_univ _)
  rw [map_prod] at h1
  have h2 := (Finset.prod_ne_zero_iff.mp h1) s' (Finset.mem_erase.mpr ⟨hss.symm, Finset.mem_univ _⟩)
  simpa [map_sub, map_mul, MvPolynomial.algHom_C, uPrev_eq, uS_succ_eq_uI] using h2

lemma link (lam : DefiniteSystemTruncation.THk E I q m →ₐ[OE E] Ql l) (i : Fin q) (N : ℕ) (hU : ∀ k : Fin m, lam (DefiniteSystemTruncation.uI (i, k)) ≠ 0)
    (hX : lam (DefiniteSystemTruncation.xiI N i) ≠ 0) (s s' : Fin m) (hss : s ≠ s') :
    (N : Ql l) * ((N : Ql l) ^ s.val * uS lam i (s.val + 1) / uS lam i s.val) ≠
      (N : Ql l) ^ s'.val * uS lam i (s'.val + 1) / uS lam i s'.val := by
  have hF := xi_factor lam i N hX s s' hss
  have ha := uS_ne_zero lam i hU s.val
  have hb := uS_ne_zero lam i hU s'.val
  intro h
  apply hF
  rw [← mul_div_assoc, div_eq_div_iff ha hb] at h
  rw [pow_succ]
  linear_combination h

lemma prod_ratio_telescope₂ (lam : DefiniteSystemTruncation.THk E I q m →ₐ[OE E] Ql l) (i : Fin q) (hU : ∀ k : Fin m, lam (DefiniteSystemTruncation.uI (i, k)) ≠ 0)
    (t : ℕ) : ∏ s ∈ Finset.range t, (uS lam i (s + 1) / uS lam i s) = uS lam i t := by
  induction t with
  | zero => simp [uS_zero_eq_one]
  | succ t ih => rw [Finset.prod_range_succ, ih, mul_div_cancel₀ _ (uS_ne_zero lam i hU t)]

lemma uprod (lam : DefiniteSystemTruncation.THk E I q m →ₐ[OE E] Ql l) (i : Fin q) (hU : ∀ k : Fin m, lam (DefiniteSystemTruncation.uI (i, k)) ≠ 0)
    (N : ℕ) (k : Fin m) : (N : Ql l) ^ (k.val * (k.val + 1) / 2) * lam (DefiniteSystemTruncation.uI (i, k)) =
      ∏ s ∈ Finset.univ.filter (· ≤ k), ((N : Ql l) ^ s.val * uS lam i (s.val + 1) / uS lam i s.val) := by
  have e : ∏ s ∈ Finset.univ.filter (· ≤ k), ((N : Ql l) ^ s.val * uS lam i (s.val + 1) / uS lam i s.val) =
      ∏ t ∈ Finset.range (k.val + 1), ((N : Ql l) ^ t * (uS lam i (t + 1) / uS lam i t)) := by
    refine Finset.prod_nbij (fun s : Fin m => s.val) ?_ ?_ ?_ ?_
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      simp only [Finset.mem_range]
      exact Nat.lt_succ_of_le (Fin.le_def.mp hs)
    · intro a _ b _ h
      exact Fin.ext h
    · intro t ht
      simp only [Finset.coe_range, Set.mem_Iio] at ht
      refine ⟨⟨t, by omega⟩, ?_, rfl⟩
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      exact Fin.le_def.mpr (by simp; omega)
    · intro s _
      rw [mul_div_assoc]
  rw [e, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, prod_ratio_telescope₂ lam i hU, Finset.sum_range_id, uS_succ_eq_uI,
    Nat.add_sub_cancel, mul_comm (k.val + 1)]

theorem tameR_of (hP : FramedDeformation.IwahoriEigenformStatements.T.Place) (hI : FramedDeformation.IwahoriEigenformStatements.T.IwahoriEigenformExists) : TameWithNonzeroUEigenvalues := by
  intro l _ E m D _ C iw ι wt R' q Q n 𝒜 hy act hr x hx lam i hU hw hXi
  obtain ⟨w, hw, hw0, hwe⟩ := hw
  obtain ⟨hOv, hGd, hN, hφ, hτ, hrτ, hrφ, hUn⟩ := hP l E m D C iw ι wt R' q Q n 𝒜 hy i
  obtain ⟨χ, hχ, hχu, hk0, hkI, hkU⟩ := hI l E m D C iw ι wt R' q Q n 𝒜 hy act hr x lam i w hw hw0 hwe
  have hps := 𝒜.A.ps x (taylorWilesPlace Q i) (Q.P i) (pQ Q i) χ (uS lam i) hx hGd hOv hUn hχ (kap 𝒜 Q n w) ⟨hw, hkI⟩ hk0
    (fun j hj => ⟨uS_ne_zero lam i hU j, hkU j hj⟩) (fun s s' hss => Or.inr (by
      rw [hN]; exact link lam i _ hU hXi s s' hss))
  obtain ⟨X, hin, hfr⟩ := hps
  obtain ⟨h1, h2, -⟩ := hfr _ hφ hrφ
  have hT := hin _ hτ
  refine ⟨fun s : Fin m => (DefiniteSystemTruncation.residueCardinality D.F (Q.P i) : Ql l) ^ s.val * uS lam i (s.val + 1) / uS lam i s.val, ?_⟩
  have key := FramedDeformation.DiagonalTriangularPowers.conv X (gen (𝒜.A.r x) (Q.φ i)⁻¹).val (gen (𝒜.A.r x) (Q.τ i)).val
    (fun s => lam (DefiniteSystemTruncation.dI (i, s)))
    (fun s : Fin m => (DefiniteSystemTruncation.residueCardinality D.F (Q.P i) : Ql l) ^ s.val * uS lam i (s.val + 1) / uS lam i s.val) ?_ ?_ ?_
  · exact ⟨key.1, key.2, fun k => uprod lam i hU _ k⟩
  · have e : X.val * (gen (𝒜.A.r x) (Q.τ i)).val * X⁻¹.val = (cj X (gen (𝒜.A.r x)) (Q.τ i)).val := by
      simp [cj, Units.val_mul]
    rw [e, hT, hrτ]
    congr 1
    funext s
    exact hχu s
  · have e : X.val * (gen (𝒜.A.r x) (Q.φ i)⁻¹).val * X⁻¹.val = (cj X (gen (𝒜.A.r x)) (Q.φ i)⁻¹).val := by
      simp [cj, Units.val_mul]
    rw [e]
    exact h1
  · intro s
    have e : X.val * (gen (𝒜.A.r x) (Q.φ i)⁻¹).val * X⁻¹.val = (cj X (gen (𝒜.A.r x)) (Q.φ i)⁻¹).val := by
      simp [cj, Units.val_mul]
    rw [e, h2 s, hN]

end FramedDeformation.UOperatorProductTameRelation
end
end
section

theorem FramedDeformation.TameSemisimpleStatements.tameR_holds (hP : FramedDeformation.IwahoriEigenformStatements.T.Place) (hI : FramedDeformation.IwahoriEigenformStatements.T.IwahoriEigenformExists) : FramedDeformation.IwahoriEigenformStatements.TameWithNonzeroUEigenvalues :=
  FramedDeformation.UOperatorProductTameRelation.tameR_of hP hI

theorem FramedDeformation.TameSemisimpleStatements.tame_holds (hP : FramedDeformation.IwahoriEigenformStatements.T.Place) (hI : FramedDeformation.IwahoriEigenformStatements.T.IwahoriEigenformExists) : FramedDeformation.TameSemisimpleStatements.T.Tame := by
  intro l _ E m D _ C iw ι wt R' q Q n 𝒜 hy act hr x hx lam i hw hXi hU
  exact FramedDeformation.TameSemisimpleStatements.tameR_holds hP hI l E m D C iw ι wt R' q Q n 𝒜 hy act hr x hx lam i hU hw hXi

end
section

open scoped Matrix Classical NumberField TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter IsDedekindDomain
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace FramedDeformation.TameHeckeElementStatements
open FramedDeformation.DefiniteUnitaryForms FramedDeformation.AuxiliaryLevelStatements FramedDeformation.TameSemisimpleStatements

def pS {l : ℕ} [Fact l.Prime] {m : ℕ} (E : Cf l) (F : Fld) (I : Type) {q : ℕ} (P : Fin q → Ideal Zb) :
    DefiniteSystemTruncation.THk E I q m :=
  ∏ i : Fin q, DefiniteSystemTruncation.xiI (DefiniteSystemTruncation.residueCardinality F (P i)) i * DefiniteSystemTruncation.clearedEigenvalueDiscriminant (DefiniteSystemTruncation.residueCardinality F (P i)) i * ∏ k : Fin m, DefiniteSystemTruncation.uI (i, k)

namespace T
def GenEig : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) [NumberField D.L] (C : LocalRepCondition l m)
  (iw : Prop) (ι : Ql l ≃+* ℂ) (wt : (D.L →+* ℂ) → Fin m → ℤ) (R' : Rep m (Ol l)) (q : ℕ) (Q : TaylorWilesPrimes q) (n : ℕ)
  (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R'), HeckeModuleLevelHypotheses 𝒜 Q n → ∀ act : DefiniteSystemTruncation.THk E (PlacesAwayFromTaylorWiles D Q) q m →ₐ[OE E] Module.End (OE E) (TaylorWilesIntegralForms 𝒜 Q n),
  Real 𝒜 Q n act → ∀ x, Irr (Gal D.L) (gen (𝒜.A.r x)) →
  ∀ (χ : PlacesAwayFromTaylorWiles D Q ⊕ (Fin q × Fin m) ⊕ (Fin q × Fin m) → Ql l), ∀ v ∈ ConstituentAtLevel 𝒜 Q n x,
  (∀ s, ∃ k : ℕ, (((act (MvPolynomial.X s)).baseChange (Ql l) - χ s • 1) ^ k) v = 0) →
  ∀ s, (act (MvPolynomial.X s)).baseChange (Ql l)
      ((act (pS (m := m) E D.F (PlacesAwayFromTaylorWiles D Q) Q.P ^ m.factorial)).baseChange (Ql l) v) =
    χ s • (act (pS (m := m) E D.F (PlacesAwayFromTaylorWiles D Q) Q.P ^ m.factorial)).baseChange (Ql l) v
end T
end FramedDeformation.TameHeckeElementStatements
end
end
section

open scoped Matrix Classical NumberField TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter IsDedekindDomain
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace FramedDeformation.SemisimpleOfGeneralizedEigenspace
open FramedDeformation.DefiniteUnitaryForms FramedDeformation.AuxiliaryLevelStatements FramedDeformation.TameSemisimpleStatements

theorem semi_of (hF : FramedDeformation.TameSemisimpleStatements.T.TaylorWilesFormsFiniteFree) (hS : FramedDeformation.TameSemisimpleStatements.T.Stab) (hG : FramedDeformation.TameHeckeElementStatements.T.GenEig) :
    FramedDeformation.TameSemisimpleStatements.T.Semi := by
  intro l _ E m D _ C iw ι wt R' q Q n 𝒜 hy act hR x hx v hv
  obtain ⟨hfree, hfin⟩ := hF l E m D C iw ι wt R' q Q n 𝒜 hy
  let bc : DefiniteSystemTruncation.THk E (PlacesAwayFromTaylorWiles D Q) q m → Module.End (Ql l) (Ql l ⊗[OE E] TaylorWilesIntegralForms 𝒜 Q n) :=
    fun p => (act p).baseChange (Ql l)
  have hmul : ∀ p p', bc (p * p') = bc p * bc p' := by
    intro p p'
    simp only [bc, map_mul, Module.End.mul_eq_comp, LinearMap.baseChange_comp]
  have eig : ∀ w (χ : PlacesAwayFromTaylorWiles D Q ⊕ (Fin q × Fin m) ⊕ (Fin q × Fin m) → Ql l),
      (∀ s, bc (MvPolynomial.X s) w = χ s • w) → ∀ p, bc p w = MvPolynomial.aeval χ p • w := by
    intro w χ hχ p
    induction p using MvPolynomial.induction_on with
    | C a =>
      have h1 : act (MvPolynomial.C a) = a • (1 : Module.End (OE E) (TaylorWilesIntegralForms 𝒜 Q n)) := by
        rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
      simp only [bc, h1, LinearMap.baseChange_smul, LinearMap.baseChange_one, MvPolynomial.aeval_C,
        algebraMap_smul, LinearMap.smul_apply, Module.End.one_apply]
    | add p p' hp hp' =>
      simp only [bc, map_add, LinearMap.baseChange_add, LinearMap.add_apply] at hp hp' ⊢
      rw [hp, hp', add_smul]
    | mul_X p s hp =>
      rw [hmul, Module.End.mul_apply, hχ s, map_smul, hp, smul_smul, map_mul, MvPolynomial.aeval_X, mul_comm]
  set S : Set (Ql l ⊗[OE E] TaylorWilesIntegralForms 𝒜 Q n) := {w | ∃ lam : DefiniteSystemTruncation.THk E (PlacesAwayFromTaylorWiles D Q) q m →ₐ[OE E] Ql l, w ∈ ConstituentAtLevel 𝒜 Q n x ∧
    ∀ p, (act p).baseChange (Ql l) w = lam p • w} with hSdef
  have key : ∀ v ∈ ConstituentAtLevel 𝒜 Q n x,
      bc (FramedDeformation.TameHeckeElementStatements.pS (m := m) E D.F (PlacesAwayFromTaylorWiles D Q) Q.P ^ m.factorial) v ∈ Submodule.span (Ql l) S := by
    intro v hv
    have h := FramedDeformation.RestrictPowEigenvectorSpan.span_of_gen (fun s => bc (MvPolynomial.X s))
      (fun s t => by rw [← hmul, ← hmul, mul_comm]) (ConstituentAtLevel 𝒜 Q n x)
      (fun s w hw => hS l E m D C iw ι wt R' q Q n 𝒜 hy act hR _ x w hw)
      (bc (FramedDeformation.TameHeckeElementStatements.pS (m := m) E D.F (PlacesAwayFromTaylorWiles D Q) Q.P ^ m.factorial))
      (fun χ v hv hk => ⟨hS l E m D C iw ι wt R' q Q n 𝒜 hy act hR _ x v hv,
        hG l E m D C iw ι wt R' q Q n 𝒜 hy act hR x hx χ v hv hk⟩) v hv
    refine Submodule.span_mono ?_ h
    rintro w ⟨hw, χ, hχ⟩
    exact ⟨MvPolynomial.aeval χ, hw, eig w χ hχ⟩
  have hspan : ∀ p, ∀ w ∈ Submodule.span (Ql l) S, bc p w ∈ Submodule.span (Ql l) S := by
    intro p w hw
    have hle : Submodule.span (Ql l) S ≤ (Submodule.span (Ql l) S).comap (bc p) := by
      rw [Submodule.span_le]
      rintro u ⟨lam, hu, hlam⟩
      rw [SetLike.mem_coe, Submodule.mem_comap]
      rw [show bc p u = lam p • u from hlam p]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨lam, hu, hlam⟩)
    exact hle hw
  change bc (FramedDeformation.TameHeckeElementStatements.pS (m := m) E D.F (PlacesAwayFromTaylorWiles D Q) Q.P ^ (q * m.factorial)) v ∈ _
  rcases Nat.eq_zero_or_pos q with hq | hq
  · subst hq
    have h := key v hv
    have hP : FramedDeformation.TameHeckeElementStatements.pS (m := m) E D.F (PlacesAwayFromTaylorWiles D Q) Q.P = 1 := by
      simp [FramedDeformation.TameHeckeElementStatements.pS]
    rw [hP, one_pow] at h
    rw [hP, one_pow]
    exact h
  · obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
    rw [add_mul, one_mul, pow_add, hmul, Module.End.mul_apply]
    exact hspan _ _ (key v hv)

end FramedDeformation.SemisimpleOfGeneralizedEigenspace
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace FramedDeformation.FormsPushforward
variable {l : ℕ} [Fact l.Prime]

def pushforwardForm {E : Cf l} {Γ ι : Type} (f : Γ → ι → OE E) : Γ → ι → Ql l :=
  fun x i => ((f x i : OE E) : Ql l)

namespace T
def MatrixUltralimitExists : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l), FiniteDimensional ℚ_[l] E → ∀ (U : Ultrafilter ℕ) (d : ℕ),
  ∃ Φ : (ℕ → Matrix (Fin d) (Fin d) (OE E)) →+* Matrix (Fin d) (Fin d) (OE E),
    (∀ A B, (∀ᶠ n in (U : Filter ℕ), A n = B) → Φ A = B) ∧
    ∀ A, Φ A = 0 ↔ ∀ k, ∀ᶠ n in (U : Filter ℕ), ∀ i j, A n i j ∈ maximalIdeal (OE E) ^ k
def SmulTop : Prop := ∀ (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] (d : ℕ) (e : Module.Basis (Fin d) R M)
  (J : Ideal R) (x : M), x ∈ J • (⊤ : Submodule R M) ↔ ∀ i, e.repr x i ∈ J
def FreeBC : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l), FiniteDimensional ℚ_[l] E → ∀ (Γ : Type) [Group Γ]
  (Δ U : Subgroup Γ) (ι : Type) [Fintype ι] [DecidableEq ι] (τ : Γ → Matrix ι ι (OE E)), TameTaylorWilesSystems.Small (OE E) Δ U → TameTaylorWilesSystems.RepOn U τ →
  ∃ (d : ℕ) (e : Module.Basis (Fin d) (OE E) (TameTaylorWilesSystems.AlgebraicForms₃ Δ U τ)),
    (∀ i, pushforwardForm (e i : Γ → ι → OE E) ∈ TameTaylorWilesSystems.AlgebraicForms₃ Δ U fun g => (τ g).map ((↑) : OE E → Ql l)) ∧
    LinearIndependent (Ql l) (fun i => pushforwardForm (e i : Γ → ι → OE E)) ∧
    TameTaylorWilesSystems.AlgebraicForms₃ Δ U (fun g => (τ g).map ((↑) : OE E → Ql l)) ≤
      Submodule.span (Ql l) (Set.range fun i => pushforwardForm (e i : Γ → ι → OE E))
def HeckeCommutesPushforward : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (Γ : Type) [Group Γ] (U : Subgroup Γ) (ι : Type) [Fintype ι]
  [DecidableEq ι] (τ : Γ → Matrix ι ι (OE E)) (g : Γ) (f : Γ → ι → OE E),
  TameTaylorWilesSystems.hk U U (fun h => (τ h).map ((↑) : OE E → Ql l)) g (pushforwardForm f) = pushforwardForm (TameTaylorWilesSystems.hk U U τ g f)
def SphericalHeckeFrobeniusTrace : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) [NumberField D.L] (C : LocalRepCondition l m)
  (iw : Prop) (ι : Ql l ≃+* ℂ) (wt : (D.L →+* ℂ) → Fin m → ℤ) (R' : Rep m (Ol l)) (𝒜 : FramedDeformation.DefiniteUnitaryForms.DefiniteAutomorphicForms E D C iw ι wt R'),
  D.Ok → ∀ (w : FramedDeformation.DefiniteUnitaryForms.I₀ D) (x : 𝒜.A.X) (f : 𝒜.Γ → 𝒜.ι₀ → Ql l),
    f ∈ 𝒜.A.V x ⊓ TameTaylorWilesSystems.AlgebraicForms₃ 𝒜.Δ 𝒜.U (fun g => (𝒜.τ g).map ((↑) : OE E → Ql l)) →
    TameTaylorWilesSystems.hk 𝒜.U 𝒜.U (fun g => (𝒜.τ g).map ((↑) : OE E → Ql l))
      (𝒜.Fc.i (FramedDeformation.DefiniteUnitaryForms.frobeniusPlace w) (TameTaylorWilesSystems.diagonalPowerOnSet (FramedDeformation.DefiniteUnitaryForms.uf 𝒜 (FramedDeformation.DefiniteUnitaryForms.frobeniusPlace w)) (TameTaylorWilesSystems.firstS m 1))) f =
      (gen (𝒜.A.r x) (FramedDeformation.DefiniteUnitaryForms.frb w)⁻¹).val.trace • f
def SphericalHeckeEigenvalue : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) [NumberField D.L] (C : LocalRepCondition l m)
  (iw : Prop) (ι : Ql l ≃+* ℂ) (wt : (D.L →+* ℂ) → Fin m → ℤ) (R' : Rep m (Ol l)) (𝒜 : FramedDeformation.DefiniteUnitaryForms.DefiniteAutomorphicForms E D C iw ι wt R'),
  D.Ok → ∀ (w : TameTaylorWilesSystems.Pl D.L) (P : Ideal Zb) (φ : G) (x : 𝒜.A.X) (k : ℕ) (f : 𝒜.Γ → 𝒜.ι₀ → Ql l),
    Irr (Gal D.L) (gen (𝒜.A.r x)) → TameTaylorWilesSystems.Gd D.F D.T w → TameTaylorWilesSystems.Ov w P → IsFrob D.L P φ → k ≤ m →
    f ∈ 𝒜.A.V x ⊓ TameTaylorWilesSystems.AlgebraicForms₃ 𝒜.Δ 𝒜.U (fun g => (𝒜.τ g).map ((↑) : OE E → Ql l)) →
    (Ideal.absNorm w.asIdeal : Ql l) ^ (k * (k - 1) / 2) • TameTaylorWilesSystems.hk 𝒜.U 𝒜.U (fun g => (𝒜.τ g).map ((↑) : OE E → Ql l))
      (𝒜.Fc.i w (TameTaylorWilesSystems.diagonalPowerOnSet (FramedDeformation.DefiniteUnitaryForms.uf 𝒜 w) (TameTaylorWilesSystems.firstS m k))) f =
      ((-1 : Ql l) ^ k * (gen (𝒜.A.r x) φ⁻¹).val.charpoly.coeff (m - k)) • f
def TaylorWilesPlacesGood : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) [NumberField D.L] (q : ℕ)
  (Q : ℕ → TaylorWilesPrimes q), D.Ok → (∀ n, (Q n).Ok l n D.F D.L D.T) → ∀ n (i : Fin q),
    TameTaylorWilesSystems.Gd D.F D.T (FramedDeformation.DefiniteUnitaryForms.taylorWilesPlace (D := D) (Q n) i) ∧ TameTaylorWilesSystems.Ov (FramedDeformation.DefiniteUnitaryForms.taylorWilesPlace (D := D) (Q n) i) ((Q n).P i) ∧
    IsFrob D.L ((Q n).P i) ((Q n).φ i) ∧ (Q n).φ i ∈ Gal D.L ∧
    ∀ (j : ℕ) (i' : ℕ → Fin q), Tendsto (fun n => (Ideal.absNorm (FramedDeformation.DefiniteUnitaryForms.taylorWilesPlace (D := D) (Q n) (i' n)).asIdeal : Ql l) ^ j)
      atTop (nhds 1)
def EigLim : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l), FiniteDimensional ℚ_[l] E → ∀ (U : Ultrafilter ℕ) (d : ℕ)
  (Φ : (ℕ → Matrix (Fin d) (Fin d) (OE E)) →+* Matrix (Fin d) (Fin d) (OE E)),
  (∀ A B, (∀ᶠ n in (U : Filter ℕ), A n = B) → Φ A = B) →
  (∀ A, Φ A = 0 ↔ ∀ k, ∀ᶠ n in (U : Filter ℕ), ∀ i j, A n i j ∈ maximalIdeal (OE E) ^ k) →
  ∀ (A : ℕ → Matrix (Fin d) (Fin d) (OE E)) (lam : ℕ → Ql l) (c : Fin d → Ql l), c ≠ 0 →
    (∀ᶠ n in (U : Filter ℕ), (A n).map ((↑) : OE E → Ql l) *ᵥ c = lam n • c) →
    ∃ μ, Tendsto lam (U : Filter ℕ) (nhds μ) ∧ (Φ A).map ((↑) : OE E → Ql l) *ᵥ c = μ • c
def IrrSeed : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) [NumberField D.L] (R' R₂ : Rep m (Ol l)),
  D.Ok → (∀ g ∈ Gal D.L, (D.R' g).toBlocks₁₁.map ((↑) : OE E → Ql l) = (gen R' g).val) →
  Iso (Gal D.L) (gen R') (gen R₂) → Irr (Gal D.L) (gen R₂)
def Decomp : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) [NumberField D.L] (C : LocalRepCondition l m)
  (iw : Prop) (ι : Ql l ≃+* ℂ) (wt : (D.L →+* ℂ) → Fin m → ℤ) (R' : Rep m (Ol l)) (𝒜 : FramedDeformation.DefiniteUnitaryForms.DefiniteAutomorphicForms E D C iw ι wt R'),
  D.Ok → ∀ (f : 𝒜.Γ → 𝒜.ι₀ → Ql l) (lam : FramedDeformation.DefiniteUnitaryForms.I₀ D → Ql l),
    f ∈ TameTaylorWilesSystems.AlgebraicForms₃ 𝒜.Δ 𝒜.U (fun g => (𝒜.τ g).map ((↑) : OE E → Ql l)) → f ≠ 0 →
    (∀ w : FramedDeformation.DefiniteUnitaryForms.I₀ D, TameTaylorWilesSystems.hk 𝒜.U 𝒜.U (fun g => (𝒜.τ g).map ((↑) : OE E → Ql l))
      (𝒜.Fc.i (FramedDeformation.DefiniteUnitaryForms.frobeniusPlace w) (TameTaylorWilesSystems.diagonalPowerOnSet (FramedDeformation.DefiniteUnitaryForms.uf 𝒜 (FramedDeformation.DefiniteUnitaryForms.frobeniusPlace w)) (TameTaylorWilesSystems.firstS m 1))) f = lam w • f) →
    ∃ x, 𝒜.A.V x ⊓ TameTaylorWilesSystems.AlgebraicForms₃ 𝒜.Δ 𝒜.U (fun g => (𝒜.τ g).map ((↑) : OE E → Ql l)) ≠ ⊥ ∧
      ∀ w : FramedDeformation.DefiniteUnitaryForms.I₀ D, lam w = (gen (𝒜.A.r x) (FramedDeformation.DefiniteUnitaryForms.frb w)⁻¹).val.trace
def TrDense : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (L : Fld) (S : Set G) (R₁ R₂ : Rep m (Ol l)),
  IsRep (Gal L) R₁ → IsRep (Gal L) R₂ → S ⊆ Gal L →
  (∀ g ∈ Gal L, ∀ N : Fld, FiniteDimensional ℚ N → ∃ s ∈ S, s⁻¹ * g⁻¹ ∈ Gal N) →
  (∀ s ∈ S, (gen R₁ s⁻¹).val.trace = (gen R₂ s⁻¹).val.trace) →
  ∀ g ∈ Gal L, (gen R₁ g).val.trace = (gen R₂ g).val.trace
def BrauerNesbittIrreducible₃ : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (H : Subgroup G) (R₁ R₂ : Rep m (Ol l)),
  IsRep H R₁ → IsRep H R₂ → Irr H (gen R₁) → (∀ g ∈ H, (gen R₁ g).val.trace = (gen R₂ g).val.trace) →
  Iso H (gen R₁) (gen R₂)
def CharOf : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (S : Type) [CommRing S] (d : ℕ)
  (ψ : S →+* Matrix (Fin d) (Fin d) K) (J : Type) (t : J → S) (lam : J → K) (v : Fin d → K), v ≠ 0 →
  (∀ j, ψ (t j) *ᵥ v = lam j • v) →
  ∃ χ : S →+* K, (∀ j, χ (t j) = lam j) ∧ ∀ s (a : K), ψ s = Matrix.scalar (Fin d) a → χ s = a
def EigOf : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l), FiniteDimensional ℚ_[l] E → ∀ (S : Type) [CommRing S] (d : ℕ)
  (ψ : S →+* Matrix (Fin d) (Fin d) (OE E)) (χ : S →+* Ql l), (∀ s, ψ s = 0 → χ s = 0) →
  (∀ a : OE E, ∃ s, ψ s = Matrix.scalar (Fin d) a ∧ χ s = a) →
  ∃ v : Fin d → Ql l, v ≠ 0 ∧ ∀ s, (ψ s).map ((↑) : OE E → Ql l) *ᵥ v = χ s • v
end T
end FramedDeformation.FormsPushforward
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace FramedDeformation.HeckeMatrixKernel
open FramedDeformation.FormsPushforward
variable {l : ℕ} [Fact l.Prime]

theorem pushforwardForm_sum₂ {E : Cf l} {Γ ι : Type} {d : ℕ} (a : Fin d → OE E) (v : Fin d → Γ → ι → OE E) :
    pushforwardForm (∑ j, a j • v j) = ∑ j, ((a j : OE E) : Ql l) • pushforwardForm (v j) := by
  funext x i
  simp [pushforwardForm, Finset.sum_apply]

theorem hecke_pushforwardForm_coord {E : Cf l} {Γ : Type} [Group Γ] {Δ U : Subgroup Γ} {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
    {τ : Γ → Matrix ι ι (OE E)} (hpf : T.HeckeCommutesPushforward) (e : Module.Basis (Fin d) (OE E) (TameTaylorWilesSystems.AlgebraicForms₃ Δ U τ))
    (g : Γ) (A : Module.End (OE E) (TameTaylorWilesSystems.AlgebraicForms₃ Δ U τ))
    (hA : ∀ v : TameTaylorWilesSystems.AlgebraicForms₃ Δ U τ, (A v : Γ → ι → OE E) = TameTaylorWilesSystems.hk U U τ g v) (c : Fin d → Ql l) :
    TameTaylorWilesSystems.hk U U (fun h => (τ h).map ((↑) : OE E → Ql l)) g (∑ i, c i • pushforwardForm (e i : Γ → ι → OE E)) =
      ∑ j, (((LinearMap.toMatrix e e A).map ((↑) : OE E → Ql l)) *ᵥ c) j • pushforwardForm (e j : Γ → ι → OE E) := by
  have h1 : ∀ i, TameTaylorWilesSystems.hk U U (fun h => (τ h).map ((↑) : OE E → Ql l)) g (pushforwardForm (e i : Γ → ι → OE E)) =
      ∑ j, ((LinearMap.toMatrix e e A j i : OE E) : Ql l) • pushforwardForm (e j : Γ → ι → OE E) := by
    intro i
    rw [hpf, ← hA, ← pushforwardForm_sum₂]
    congr 1
    simp only [LinearMap.toMatrix_apply]
    nth_rewrite 1 [← e.sum_repr (A (e i))]
    rw [Submodule.coe_sum]
    simp only [Submodule.coe_smul]
  simp only [map_sum, map_smul, h1, Finset.smul_sum, Matrix.mulVec, dotProduct, Finset.sum_smul, smul_smul,
    Matrix.map_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring_nf

theorem coord_eq {Γ ι : Type} {d : ℕ} {v : Fin d → Γ → ι → Ql l} (hli : LinearIndependent (Ql l) v)
    {a c : Fin d → Ql l} (h : ∑ j, a j • v j = ∑ j, c j • v j) : a = c := by
  have := Fintype.linearIndependent_iff.mp hli (a - c) (by simp [sub_smul, Finset.sum_sub_distrib, h])
  funext i; exact sub_eq_zero.mp (this i)

theorem mat_mem {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] {d : ℕ} (hsm : T.SmulTop)
    (e : Module.Basis (Fin d) R M) (J : Ideal R) (f : Module.End R M) :
    (∀ i j, LinearMap.toMatrix e e f i j ∈ J) ↔ ∀ v, f v ∈ J • (⊤ : Submodule R M) := by
  constructor
  · intro h v
    rw [hsm R M d e]
    intro i
    rw [← LinearMap.toMatrix_mulVec_repr e e f v]
    simp only [Matrix.mulVec, dotProduct]
    exact Ideal.sum_mem _ fun j _ => J.mul_mem_right _ (h i j)
  · intro h i j
    rw [LinearMap.toMatrix_apply]
    exact (hsm R M d e J _).1 (h (e j)) i

section asm
variable {E : Cf l} {m : ℕ} {D : GlobalLiftingData l E m} [NumberField D.L] {C : LocalRepCondition l m} {iw : Prop} {ι : Ql l ≃+* ℂ}
  {wt : (D.L →+* ℂ) → Fin m → ℤ} {R' : Rep m (Ol l)} {𝒜 : FramedDeformation.DefiniteUnitaryForms.DefiniteAutomorphicForms E D C iw ι wt R'} {q : ℕ}

def polynomialActionMatrix {d : ℕ} (e : Module.Basis (Fin d) (OE E) (FramedDeformation.DefiniteUnitaryForms.M0 𝒜)) {Q' : TaylorWilesPrimes q}
    (b : FramedDeformation.DefiniteUnitaryForms.BaseAct 𝒜 Q' (FramedDeformation.DefiniteUnitaryForms.PlacesAwayFromTaylorWiles D Q') Subtype.val) :
    NormFunctor.PPa E q m (FramedDeformation.DefiniteUnitaryForms.PlacesAwayFromTaylorWiles D Q') →+* Matrix (Fin d) (Fin d) (OE E) :=
  (LinearMap.toMatrixAlgEquiv e).toRingHom.comp (b.act.toRingHom.comp b.e)

theorem polynomialActionMatrix_apply {d : ℕ} (e : Module.Basis (Fin d) (OE E) (FramedDeformation.DefiniteUnitaryForms.M0 𝒜)) {Q' : TaylorWilesPrimes q}
    (b : FramedDeformation.DefiniteUnitaryForms.BaseAct 𝒜 Q' (FramedDeformation.DefiniteUnitaryForms.PlacesAwayFromTaylorWiles D Q') Subtype.val) (f : NormFunctor.PPa E q m (FramedDeformation.DefiniteUnitaryForms.PlacesAwayFromTaylorWiles D Q')) :
    polynomialActionMatrix e b f = LinearMap.toMatrix e e (b.act (b.e f)) := by
  simp [polynomialActionMatrix]
  rfl

theorem polynomialActionMatrix_mem_pow_iff {d : ℕ} (hsm : T.SmulTop) (e : Module.Basis (Fin d) (OE E) (FramedDeformation.DefiniteUnitaryForms.M0 𝒜)) {Q : ℕ → TaylorWilesPrimes q}
    (b : ∀ n, FramedDeformation.DefiniteUnitaryForms.BaseAct 𝒜 (Q n) (FramedDeformation.DefiniteUnitaryForms.PlacesAwayFromTaylorWiles D (Q n)) Subtype.val) (U : Ultrafilter ℕ)
    (s : ∀ n, NormFunctor.PPa E q m (FramedDeformation.DefiniteUnitaryForms.PlacesAwayFromTaylorWiles D (Q n))) :
    (∀ k, ∀ᶠ n in (U : Filter ℕ), ∀ i j, polynomialActionMatrix e (b n) (s n) i j ∈ maximalIdeal (OE E) ^ k) ↔
      ∀ r, ∀ᶠ n in (U : Filter ℕ), FramedDeformation.DefiniteUnitaryForms.K0 (b n) r 0 (s n) := by
  refine forall_congr' fun k => Filter.eventually_congr (Eventually.of_forall fun n => ?_)
  simp only [FramedDeformation.DefiniteUnitaryForms.K0, ne_eq, not_true_eq_false, false_or, polynomialActionMatrix_apply]
  exact mat_mem hsm e _ _
end asm

end FramedDeformation.HeckeMatrixKernel
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace FramedDeformation.ActionMatrixGenerators
open FramedDeformation.HeckeMatrixKernel
open FramedDeformation.FormsPushforward
variable {l : ℕ} [Fact l.Prime]

section asmB
variable {E : Cf l} {m : ℕ} {D : GlobalLiftingData l E m} [NumberField D.L] {C : LocalRepCondition l m} {iw : Prop} {ι : Ql l ≃+* ℂ}
  {wt : (D.L →+* ℂ) → Fin m → ℤ} {R' : Rep m (Ol l)} {𝒜 : FramedDeformation.DefiniteUnitaryForms.DefiniteAutomorphicForms E D C iw ι wt R'} {q : ℕ}

theorem polynomialActionMatrix_C {d : ℕ} (e : Module.Basis (Fin d) (OE E) (FramedDeformation.DefiniteUnitaryForms.M0 𝒜)) {Q' : TaylorWilesPrimes q}
    (b : FramedDeformation.DefiniteUnitaryForms.BaseAct 𝒜 Q' (FramedDeformation.DefiniteUnitaryForms.PlacesAwayFromTaylorWiles D Q') Subtype.val) (a : PS E (q * 1)) :
    polynomialActionMatrix e b (MvPolynomial.C a) = Matrix.scalar (Fin d) (MvPowerSeries.constantCoeff a) := by
  rw [polynomialActionMatrix_apply, b.eC, AlgHom.commutes]
  ext i j
  simp [LinearMap.toMatrix_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Module.Basis.repr_self,
    Finsupp.single_apply, Algebra.algebraMap_eq_smul_one, eq_comm]

theorem polynomialActionMatrix_X {d : ℕ} (e : Module.Basis (Fin d) (OE E) (FramedDeformation.DefiniteUnitaryForms.M0 𝒜)) {Q₁ Q₂ : TaylorWilesPrimes q}
    (b₁ : FramedDeformation.DefiniteUnitaryForms.BaseAct 𝒜 Q₁ (FramedDeformation.DefiniteUnitaryForms.PlacesAwayFromTaylorWiles D Q₁) Subtype.val) (b₂ : FramedDeformation.DefiniteUnitaryForms.BaseAct 𝒜 Q₂ (FramedDeformation.DefiniteUnitaryForms.PlacesAwayFromTaylorWiles D Q₂) Subtype.val)
    (i₁ : FramedDeformation.DefiniteUnitaryForms.PlacesAwayFromTaylorWiles D Q₁) (i₂ : FramedDeformation.DefiniteUnitaryForms.PlacesAwayFromTaylorWiles D Q₂) (h : i₁.1 = i₂.1) :
    polynomialActionMatrix e b₁ (X (Sum.inl i₁)) = polynomialActionMatrix e b₂ (X (Sum.inl i₂)) := by
  rw [polynomialActionMatrix_apply, polynomialActionMatrix_apply]
  congr 1
  refine LinearMap.ext fun v => Subtype.ext ?_
  rw [b₁.eX, b₂.eX, h]
end asmB

section asmB2
variable {E : Cf l} {m : ℕ} {D : GlobalLiftingData l E m} [NumberField D.L] {C : LocalRepCondition l m} {iw : Prop} {ι : Ql l ≃+* ℂ}
  {wt : (D.L →+* ℂ) → Fin m → ℤ} {R' : Rep m (Ol l)} {𝒜 : FramedDeformation.DefiniteUnitaryForms.DefiniteAutomorphicForms E D C iw ι wt R'} {q : ℕ}

theorem exists_iso_of_trace_frobenius (hIdx : FramedDeformation.DefiniteUnitaryForms.T.Idx) (hML : T.MatrixUltralimitExists) (hsm : T.SmulTop) (hPicZeroTorsionFree : T.FreeBC) (hpf : T.HeckeCommutesPushforward)
    (hDec : T.Decomp) (hTr : T.TrDense) (hBN : T.BrauerNesbittIrreducible₃) (hEig : T.EigOf) {Q : ℕ → TaylorWilesPrimes q}
    [IsLocalRing (PS E (q * 1))] (b : ∀ n, FramedDeformation.DefiniteUnitaryForms.BaseAct 𝒜 (Q n) (FramedDeformation.DefiniteUnitaryForms.PlacesAwayFromTaylorWiles D (Q n)) Subtype.val) (hD : D.Ok)
    (hQ : ∀ n, (Q n).Ok l n D.F D.L D.T) (U : Ultrafilter ℕ)
    (y : (∀ n, NormFunctor.PPa E q m (FramedDeformation.DefiniteUnitaryForms.PlacesAwayFromTaylorWiles D (Q n))) →+* Ql l) (R : Rep m (Ol l)) (hU : (U : Filter ℕ) ≤ atTop)
    (hAug : NormFunctor.AugPt (NormFunctor.constantPolyPiHom E q m fun n => FramedDeformation.DefiniteUnitaryForms.PlacesAwayFromTaylorWiles D (Q n)) y)
    (hOcc : NormFunctor.OccursAlongUltrafilter U (fun n => FramedDeformation.DefiniteUnitaryForms.K0 (b n)) y 0) (hR : IsRep (Gal D.L) R) (hIrr : Irr (Gal D.L) (gen R))
    (htr : ∀ (i : ∀ n, FramedDeformation.DefiniteUnitaryForms.PlacesAwayFromTaylorWiles D (Q n)) (i₀ : FramedDeformation.DefiniteUnitaryForms.I₀ D), (∀ᶠ n in (U : Filter ℕ), (i n).1 = i₀) →
      y (fun n => X (Sum.inl (i n))) = (gen R (FramedDeformation.DefiniteUnitaryForms.frb i₀)⁻¹).val.trace) :
    ∃ x, Iso (Gal D.L) (gen R) (gen (𝒜.A.r x)) ∧
      𝒜.A.V x ⊓ TameTaylorWilesSystems.AlgebraicForms₃ 𝒜.Δ 𝒜.U (fun g => (𝒜.τ g).map ((↑) : OE E → Ql l)) ≠ ⊥ := by
  obtain ⟨hev, hfrbL, hden⟩ := hIdx l E m D q Q hD hQ
  obtain ⟨d, e, hmem, hli, hspan⟩ := hPicZeroTorsionFree l E hD.fd 𝒜.Γ 𝒜.Δ 𝒜.U 𝒜.ι₀ 𝒜.τ 𝒜.A.small 𝒜.A.rep
  let e' : Module.Basis (Fin d) (OE E) (FramedDeformation.DefiniteUnitaryForms.M0 𝒜) := e
  obtain ⟨Φ, hΦc, hΦ0⟩ := hML l E hD.fd U d
  let ψ : (∀ n, NormFunctor.PPa E q m (FramedDeformation.DefiniteUnitaryForms.PlacesAwayFromTaylorWiles D (Q n))) →+* Matrix (Fin d) (Fin d) (OE E) :=
    Φ.comp (Pi.ringHom fun n => (polynomialActionMatrix e' (b n)).comp (Pi.evalRingHom _ n))
  have hψ : ∀ s, ψ s = Φ (fun n => polynomialActionMatrix e' (b n) (s n)) := fun s => rfl
  obtain ⟨v, hv0, hv⟩ := hEig l E hD.fd _ d ψ y
    (fun s hs => hOcc s ((polynomialActionMatrix_mem_pow_iff hsm e' b U s).1 ((hΦ0 _).1 (by rw [← hψ]; exact hs))))
    (fun a => ⟨NormFunctor.constantPolyPiHom E q m _ (MvPowerSeries.C a), by
      rw [hψ]
      exact hΦc _ _ (Eventually.of_forall fun n => by
        simp only [NormFunctor.constantPolyPiHom, Pi.ringHom_apply]
        rw [polynomialActionMatrix_C]; simp), by
      rw [hAug]; simp [DerivedPatching.cc]⟩)
  have hne : ∀ n, Nonempty (FramedDeformation.DefiniteUnitaryForms.PlacesAwayFromTaylorWiles D (Q n)) := fun n => by
    obtain ⟨w, -⟩ := hden n 1 (one_mem _) ⊥ inferInstance
    exact ⟨w⟩
  let jw : FramedDeformation.DefiniteUnitaryForms.I₀ D → ∀ n, FramedDeformation.DefiniteUnitaryForms.PlacesAwayFromTaylorWiles D (Q n) := fun w n =>
    if h : ∀ i P, TameTaylorWilesSystems.Ov (FramedDeformation.DefiniteUnitaryForms.frobeniusPlace w) P → ¬ Same D.F P ((Q n).P i) then ⟨w, h⟩ else Classical.choice (hne n)
  have hiw : ∀ w, ∀ᶠ n in (U : Filter ℕ), (jw w n).1 = w := fun w =>
    ((hev w).filter_mono hU).mono fun n hn => by simp only [jw, dif_pos hn]
  let f : 𝒜.Γ → 𝒜.ι₀ → Ql l := ∑ i, v i • pushforwardForm (e i : 𝒜.Γ → 𝒜.ι₀ → OE E)
  have hf : f ∈ TameTaylorWilesSystems.AlgebraicForms₃ 𝒜.Δ 𝒜.U (fun g => (𝒜.τ g).map ((↑) : OE E → Ql l)) :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hmem i)
  have hf0 : f ≠ 0 := fun h => hv0 (coord_eq hli (a := v) (c := 0) (by simpa using h))
  have heig : ∀ w : FramedDeformation.DefiniteUnitaryForms.I₀ D, TameTaylorWilesSystems.hk 𝒜.U 𝒜.U (fun g => (𝒜.τ g).map ((↑) : OE E → Ql l))
      (𝒜.Fc.i (FramedDeformation.DefiniteUnitaryForms.frobeniusPlace w) (TameTaylorWilesSystems.diagonalPowerOnSet (FramedDeformation.DefiniteUnitaryForms.uf 𝒜 (FramedDeformation.DefiniteUnitaryForms.frobeniusPlace w)) (TameTaylorWilesSystems.firstS m 1))) f =
      y (fun n => X (Sum.inl (jw w n))) • f := by
    intro w
    obtain ⟨n₁, hn₁⟩ := ((hev w).filter_mono hU).exists
    let A := (b n₁).act ((b n₁).e (X (Sum.inl (⟨w, hn₁⟩ : FramedDeformation.DefiniteUnitaryForms.PlacesAwayFromTaylorWiles D (Q n₁)))))
    have hA : ∀ u : TameTaylorWilesSystems.AlgebraicForms₃ 𝒜.Δ 𝒜.U 𝒜.τ, ((A u : FramedDeformation.DefiniteUnitaryForms.M0 𝒜) : 𝒜.Γ → 𝒜.ι₀ → OE E) =
        TameTaylorWilesSystems.hk 𝒜.U 𝒜.U 𝒜.τ (𝒜.Fc.i (FramedDeformation.DefiniteUnitaryForms.frobeniusPlace w) (TameTaylorWilesSystems.diagonalPowerOnSet (FramedDeformation.DefiniteUnitaryForms.uf 𝒜 (FramedDeformation.DefiniteUnitaryForms.frobeniusPlace w)) (TameTaylorWilesSystems.firstS m 1))) u :=
      fun u => (b n₁).eX _ u
    have hM : ψ (fun n => X (Sum.inl (jw w n))) = LinearMap.toMatrix e e A := by
      rw [hψ]
      refine hΦc _ _ ((hiw w).mono fun n hn => ?_)
      exact (polynomialActionMatrix_X e' (b n) (b n₁) _ _ hn).trans (polynomialActionMatrix_apply e' (b n₁) _)
    rw [hecke_pushforwardForm_coord hpf e _ A hA v, ← hM, hv, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Pi.smul_apply, smul_smul, smul_eq_mul]
  obtain ⟨x, hx, hlam⟩ := hDec l E m D C iw ι wt R' 𝒜 hD f _ hf hf0 heig
  refine ⟨x, hBN l m (Gal D.L) R (𝒜.A.r x) hR (𝒜.A.cont x) hIrr
    (hTr l m D.L (Set.range (FramedDeformation.DefiniteUnitaryForms.frb (D := D))) R (𝒜.A.r x) hR (𝒜.A.cont x) ?_ ?_ ?_), hx⟩
  · rintro _ ⟨w, rfl⟩; exact hfrbL w
  · intro g hg N hN
    obtain ⟨w, hw⟩ := hden 0 g hg N hN
    exact ⟨_, ⟨w.1, rfl⟩, hw⟩
  · rintro _ ⟨w, rfl⟩
    rw [← htr (jw w) w (hiw w), hlam w]
end asmB2

end FramedDeformation.ActionMatrixGenerators
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace FramedDeformation.TraceCharpolyConjugation
open FramedDeformation.HeckeMatrixKernel FramedDeformation.ActionMatrixGenerators
open FramedDeformation.FormsPushforward
variable {l : ℕ} [Fact l.Prime]

theorem tr_conj {m : ℕ} {K : Type} [CommRing K] (X : GL (Fin m) K) (A : Matrix (Fin m) (Fin m) K) :
    (X.val * A * X⁻¹.val).trace = A.trace := by
  rw [Matrix.trace_mul_cycle]; simp

theorem charpoly_conj_GL {m : ℕ} {K : Type} [CommRing K] (X : GL (Fin m) K) (A : Matrix (Fin m) (Fin m) K) :
    (X.val * A * X⁻¹.val).charpoly = A.charpoly :=
  by simpa [Matrix.coe_units_inv] using Matrix.charpoly_units_conj X A

theorem trace_coe {E : Cf l} {m : ℕ} (A : Matrix (Fin m) (Fin m) (OE E)) :
    ((A.trace : OE E) : Ql l) = (A.map ((↑) : OE E → Ql l)).trace := by
  simp [Matrix.trace]

theorem coeff_coe {E : Cf l} {m : ℕ} (A : Matrix (Fin m) (Fin m) (OE E)) (j : ℕ) :
    ((A.charpoly.coeff j : OE E) : Ql l) = (A.map ((↑) : OE E → Ql l)).charpoly.coeff j := by
  have := Matrix.charpoly_map A (OE E).subtype
  rw [show A.map ((↑) : OE E → Ql l) = A.map (OE E).subtype from rfl, this, Polynomial.coeff_map]
  rfl

section asmA
variable {E : Cf l} {m : ℕ} {D : GlobalLiftingData l E m} [NumberField D.L] {C : LocalRepCondition l m} {iw : Prop} {ι : Ql l ≃+* ℂ}
  {wt : (D.L →+* ℂ) → Fin m → ℤ} {R' : Rep m (Ol l)} {𝒜 : FramedDeformation.DefiniteUnitaryForms.DefiniteAutomorphicForms E D C iw ι wt R'} {q : ℕ}

theorem tr_seed (hR' : ∀ g ∈ Gal D.L, (D.R' g).toBlocks₁₁.map ((↑) : OE E → Ql l) = (gen R' g).val)
    {r : Rep m (Ol l)} (hiso : Iso (Gal D.L) (gen R') (gen r)) {g : G} (hg : g ∈ Gal D.L) :
    (((D.R' g).toBlocks₁₁.trace : OE E) : Ql l) = (gen r g).val.trace ∧
    ∀ j, (((D.R' g).toBlocks₁₁.charpoly.coeff j : OE E) : Ql l) = (gen r g).val.charpoly.coeff j := by
  obtain ⟨X, hX⟩ := hiso
  refine ⟨?_, fun j => ?_⟩
  · rw [trace_coe, hR' g hg, hX g hg, Units.val_mul, Units.val_mul, tr_conj]
  · rw [coeff_coe, hR' g hg, hX g hg, Units.val_mul, Units.val_mul, charpoly_conj_GL]

theorem tendsto_trace_frobenius (hIdx : FramedDeformation.DefiniteUnitaryForms.T.Idx) (hML : T.MatrixUltralimitExists) (hsm : T.SmulTop) (hPicZeroTorsionFree : T.FreeBC) (hpf : T.HeckeCommutesPushforward)
    (hSph : T.SphericalHeckeFrobeniusTrace) (hSphK : T.SphericalHeckeEigenvalue) (hTW : T.TaylorWilesPlacesGood) (hEL : T.EigLim) (hIS : T.IrrSeed) (hCh : T.CharOf)
    {Q : ℕ → TaylorWilesPrimes q} [IsLocalRing (PS E (q * 1))] (b : ∀ n, FramedDeformation.DefiniteUnitaryForms.BaseAct 𝒜 (Q n) (FramedDeformation.DefiniteUnitaryForms.PlacesAwayFromTaylorWiles D (Q n)) Subtype.val)
    (hD : D.Ok) (hR' : ∀ g ∈ Gal D.L, (D.R' g).toBlocks₁₁.map ((↑) : OE E → Ql l) = (gen R' g).val)
    (hQ : ∀ n, (Q n).Ok l n D.F D.L D.T) (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop) :
    ∃ y : (∀ n, NormFunctor.PPa E q m (FramedDeformation.DefiniteUnitaryForms.PlacesAwayFromTaylorWiles D (Q n))) →+* Ql l,
      NormFunctor.AugPt (NormFunctor.constantPolyPiHom E q m fun n => FramedDeformation.DefiniteUnitaryForms.PlacesAwayFromTaylorWiles D (Q n)) y ∧
      NormFunctor.OccursAlongUltrafilter U (fun n => FramedDeformation.DefiniteUnitaryForms.K0 (b n)) y 0 ∧
      (∀ i : ∀ n, FramedDeformation.DefiniteUnitaryForms.PlacesAwayFromTaylorWiles D (Q n), Tendsto (fun n => (((D.R' (FramedDeformation.DefiniteUnitaryForms.frb (i n).1)⁻¹).toBlocks₁₁.trace : OE E) : Ql l))
        (U : Filter ℕ) (nhds (y fun n => X (Sum.inl (i n))))) ∧
      ∀ s : Fin q × Fin m, Tendsto (fun n => (((-1 : OE E) ^ (s.2.val + 1) *
        (D.R' ((Q n).φ s.1)⁻¹).toBlocks₁₁.charpoly.coeff (m - 1 - s.2.val) : OE E) : Ql l))
        (U : Filter ℕ) (nhds (y fun n => X (Sum.inr s))) := by
  obtain ⟨hev, hfrbL, hden⟩ := hIdx l E m D q Q hD hQ
  obtain ⟨d, e, hmem, hli, hspan⟩ := hPicZeroTorsionFree l E hD.fd 𝒜.Γ 𝒜.Δ 𝒜.U 𝒜.ι₀ 𝒜.τ 𝒜.A.small 𝒜.A.rep
  let e' : Module.Basis (Fin d) (OE E) (FramedDeformation.DefiniteUnitaryForms.M0 𝒜) := e
  obtain ⟨Φ, hΦc, hΦ0⟩ := hML l E hD.fd U d
  let ψ : (∀ n, NormFunctor.PPa E q m (FramedDeformation.DefiniteUnitaryForms.PlacesAwayFromTaylorWiles D (Q n))) →+* Matrix (Fin d) (Fin d) (OE E) :=
    Φ.comp (Pi.ringHom fun n => (polynomialActionMatrix e' (b n)).comp (Pi.evalRingHom _ n))
  have hψ : ∀ s, ψ s = Φ (fun n => polynomialActionMatrix e' (b n) (s n)) := fun s => rfl
  obtain ⟨x0, hne0, hiso⟩ := 𝒜.seed
  obtain ⟨v0, hv0, hv00⟩ := (Submodule.ne_bot_iff _).1 hne0
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (Ql l)).1 (hspan hv0.2)
  have hc0 : c ≠ 0 := by rintro rfl; exact hv00 (by simpa using hc.symm)
  have hirr := hIS l E m D R' (𝒜.A.r x0) hD hR' hiso
  have key : ∀ (g : 𝒜.Γ) (A : Module.End (OE E) (TameTaylorWilesSystems.AlgebraicForms₃ 𝒜.Δ 𝒜.U 𝒜.τ)) (κ : Ql l),
      (∀ u : TameTaylorWilesSystems.AlgebraicForms₃ 𝒜.Δ 𝒜.U 𝒜.τ, ((A u : TameTaylorWilesSystems.AlgebraicForms₃ 𝒜.Δ 𝒜.U 𝒜.τ) : 𝒜.Γ → 𝒜.ι₀ → OE E) = TameTaylorWilesSystems.hk 𝒜.U 𝒜.U 𝒜.τ g u) →
      TameTaylorWilesSystems.hk 𝒜.U 𝒜.U (fun h => (𝒜.τ h).map ((↑) : OE E → Ql l)) g v0 = κ • v0 →
      (LinearMap.toMatrix e e A).map ((↑) : OE E → Ql l) *ᵥ c = κ • c := by
    intro g A κ hA hk
    apply coord_eq hli
    rw [← hecke_pushforwardForm_coord hpf e g A hA c, hc, hk, ← hc, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Pi.smul_apply, smul_smul, smul_eq_mul]
  have hinl : ∀ i : ∀ n, FramedDeformation.DefiniteUnitaryForms.PlacesAwayFromTaylorWiles D (Q n), ∃ μ, Tendsto (fun n => (gen (𝒜.A.r x0) (FramedDeformation.DefiniteUnitaryForms.frb (i n).1)⁻¹).val.trace)
      (U : Filter ℕ) (nhds μ) ∧ (ψ fun n => X (Sum.inl (i n))).map ((↑) : OE E → Ql l) *ᵥ c = μ • c := by
    intro i
    rw [hψ]
    refine hEL l E hD.fd U d Φ hΦc hΦ0 _ _ c hc0 (Eventually.of_forall fun n => ?_)
    rw [polynomialActionMatrix_apply]
    exact key _ _ _ (fun u => (b n).eX _ u) (hSph l E m D C iw ι wt R' 𝒜 hD (i n).1 x0 v0 hv0)
  choose μ₁ hμ₁ using hinl
  have hN : ∀ (w : TameTaylorWilesSystems.Pl D.L) (j : ℕ), (Ideal.absNorm w.asIdeal : Ql l) ^ j ≠ 0 := fun w j =>
    pow_ne_zero _ (Nat.cast_ne_zero.2 fun h => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 h))
  let κ : Fin q × Fin m → ℕ → Ql l := fun s n =>
    (-1 : Ql l) ^ (s.2.val + 1) * (gen (𝒜.A.r x0) ((Q n).φ s.1)⁻¹).val.charpoly.coeff (m - (s.2.val + 1))
  let Nn : Fin q × Fin m → ℕ → Ql l := fun s n =>
    (Ideal.absNorm (FramedDeformation.DefiniteUnitaryForms.taylorWilesPlace (D := D) (Q n) s.1).asIdeal : Ql l) ^ ((s.2.val + 1) * (s.2.val + 1 - 1) / 2)
  have hinr : ∀ s : Fin q × Fin m, ∃ μ, Tendsto (fun n => κ s n / Nn s n) (U : Filter ℕ) (nhds μ) ∧
      (ψ fun n => X (Sum.inr s)).map ((↑) : OE E → Ql l) *ᵥ c = μ • c := by
    intro s
    rw [hψ]
    refine hEL l E hD.fd U d Φ hΦc hΦ0 _ _ c hc0 (Eventually.of_forall fun n => ?_)
    rw [polynomialActionMatrix_apply]
    obtain ⟨hGd, hOv, hFr, -, -⟩ := hTW l E m D q Q hD hQ n s.1
    have h : Nn s n • TameTaylorWilesSystems.hk 𝒜.U 𝒜.U (fun g => (𝒜.τ g).map ((↑) : OE E → Ql l))
        (𝒜.Fc.i (FramedDeformation.DefiniteUnitaryForms.taylorWilesPlace (D := D) (Q n) s.1) (TameTaylorWilesSystems.diagonalPowerOnSet (FramedDeformation.DefiniteUnitaryForms.uf 𝒜 (FramedDeformation.DefiniteUnitaryForms.taylorWilesPlace (D := D) (Q n) s.1))
          (TameTaylorWilesSystems.firstS m (s.2.val + 1)))) v0 = κ s n • v0 :=
      hSphK l E m D C iw ι wt R' 𝒜 hD _ _ _ x0 (s.2.val + 1) v0 hirr hGd hOv hFr s.2.isLt hv0
    refine key _ _ _ (fun u => (b n).eE s u) ?_
    rw [div_eq_inv_mul, mul_smul, ← h, smul_smul, inv_mul_cancel₀ (hN _ _), one_smul]
  choose μ₂ hμ₂ using hinr
  obtain ⟨χ, hχt, hχs⟩ := hCh (Ql l) _ d ((RingHom.mapMatrix (OE E).subtype).comp ψ)
    ((∀ n, FramedDeformation.DefiniteUnitaryForms.PlacesAwayFromTaylorWiles D (Q n)) ⊕ (Fin q × Fin m))
    (Sum.elim (fun i => fun n => X (Sum.inl (i n))) (fun s => fun n => X (Sum.inr s))) (Sum.elim μ₁ μ₂) c hc0
    (by rintro (i | s); exacts [(hμ₁ i).2, (hμ₂ s).2])
  refine ⟨χ, fun a => ?_, fun f hf => ?_, fun i => ?_, fun s => ?_⟩
  · have h1 : ψ (NormFunctor.constantPolyPiHom E q m _ a) = Matrix.scalar (Fin d) (MvPowerSeries.constantCoeff a) := by
      rw [hψ]
      exact hΦc _ _ (Eventually.of_forall fun n => by
        simp only [NormFunctor.constantPolyPiHom, Pi.ringHom_apply]
        rw [polynomialActionMatrix_C])
    rw [hχs _ ((MvPowerSeries.constantCoeff a : OE E) : Ql l) (by
      rw [RingHom.comp_apply, h1]; ext i j; simp [Matrix.scalar_apply, Matrix.diagonal_apply]; split_ifs <;> simp)]
    rfl
  · have h0 : ψ f = 0 := by rw [hψ]; exact (hΦ0 _).2 ((polynomialActionMatrix_mem_pow_iff hsm e' b U f).2 hf)
    exact hχs f 0 (by simp [h0])
  · have h1 := hχt (Sum.inl i)
    simp only [Sum.elim_inl] at h1
    rw [h1]
    exact (hμ₁ i).1.congr fun n => ((tr_seed hR' hiso (inv_mem (hfrbL _))).1).symm
  · have h1 := hχt (Sum.inr s)
    simp only [Sum.elim_inr] at h1
    rw [h1]
    have hNt : Tendsto (Nn s) (U : Filter ℕ) (nhds 1) :=
      ((hTW l E m D q Q hD hQ 0 s.1).2.2.2.2 _ (fun _ => s.1)).mono_left hU
    have h2 := hNt.mul (hμ₂ s).1
    rw [one_mul] at h2
    refine h2.congr fun n => ?_
    rw [mul_div_cancel₀ _ (hN _ _)]
    have hφ := (hTW l E m D q Q hD hQ n s.1).2.2.2.1
    simp only [κ]
    push_cast
    rw [(tr_seed hR' hiso (inv_mem hφ)).2, show m - 1 - s.2.val = m - (s.2.val + 1) by omega]
end asmA

end FramedDeformation.TraceCharpolyConjugation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace FramedDeformation.InitialFormConclusion
open FramedDeformation.HeckeMatrixKernel FramedDeformation.ActionMatrixGenerators FramedDeformation.TraceCharpolyConjugation
open FramedDeformation.FormsPushforward
variable {l : ℕ} [Fact l.Prime]

theorem seedEnd_asm (hIdx : FramedDeformation.DefiniteUnitaryForms.T.Idx) (hML : T.MatrixUltralimitExists) (hsm : T.SmulTop) (hPicZeroTorsionFree : T.FreeBC) (hpf : T.HeckeCommutesPushforward)
    (hSph : T.SphericalHeckeFrobeniusTrace) (hSphK : T.SphericalHeckeEigenvalue) (hTW : T.TaylorWilesPlacesGood) (hEL : T.EigLim) (hIS : T.IrrSeed) (hCh : T.CharOf)
    (hDec : T.Decomp) (hTr : T.TrDense) (hBN : T.BrauerNesbittIrreducible₃) (hEig : T.EigOf) : FramedDeformation.DefiniteUnitaryForms.T.SeedEnd := by
  intro l _ E m D _ C iw ι wt R' q Q _ 𝒜 b hD hR' hQ
  exact ⟨fun U hU => tendsto_trace_frobenius hIdx hML hsm hPicZeroTorsionFree hpf hSph hSphK hTW hEL hIS hCh b hD hR' hQ U hU,
    fun U y R hU hAug hOcc hR hIrr htr =>
      exists_iso_of_trace_frobenius hIdx hML hsm hPicZeroTorsionFree hpf hDec hTr hBN hEig b hD hQ U y R hU hAug hOcc hR hIrr htr⟩

end FramedDeformation.InitialFormConclusion
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace FramedDeformation.InitialFormIrreducible
open FramedDeformation.FormsPushforward
variable {l : ℕ} [Fact l.Prime]

theorem all_mat {K : Type} [Field K] {m : ℕ} (V : Submodule K (Fin m → K))
    (h : ∀ N : Matrix (Fin m) (Fin m) K, ∀ v ∈ V, N *ᵥ v ∈ V) : V = ⊥ ∨ V = ⊤ := by
  by_cases hV : V = ⊥
  · exact Or.inl hV
  right
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff V).1 hV
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact hv0 (funext hc)
  refine eq_top_iff.2 fun u _ => ?_
  have : (Matrix.of fun a b => if b = i then u a / v i else 0) *ᵥ v = u := by
    funext a
    simp [Matrix.mulVec, dotProduct, ite_mul, Finset.sum_ite_eq', div_mul_cancel₀ _ hi]
  rw [← this]
  exact h _ v hv

theorem irrSeed_holds : T.IrrSeed := by
  intro l _ E m D _ R' R₂ hD hR' ⟨X, hX⟩ V hV
  apply all_mat
  let S : Submodule (Ql l) (Matrix (Fin m) (Fin m) (Ql l)) :=
    { carrier := {M | ∀ v ∈ V, (X.val * M * X⁻¹.val) *ᵥ v ∈ V}
      add_mem' := fun {M M'} hM hM' v hv => by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_mulVec]
        exact V.add_mem (hM v hv) (hM' v hv)
      zero_mem' := fun v _ => by simp
      smul_mem' := fun c M hM v hv => by
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mulVec]
        exact V.smul_mem c (hM v hv) }
  have hle : Submodule.span (Ql l) {Y | ∃ g ∈ Gal D.L, Y = (D.R' g).toBlocks₁₁.map ((↑) : OE E → Ql l)} ≤ S := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨g, hg, rfl⟩ v hv
    show (X.val * _ * X⁻¹.val) *ᵥ v ∈ V
    rw [hR' g hg, ← Units.val_mul, ← Units.val_mul, ← hX g hg]
    exact hV g hg v hv
  rw [hD.irr] at hle
  intro N v hv
  have h := hle (Submodule.mem_top : X⁻¹.val * N * X.val ∈ ⊤) v hv
  have e : X.val * (X⁻¹.val * N * X.val) * X⁻¹.val = N := by
    simp [← Matrix.mul_assoc, Matrix.mul_assoc _ X.val, ← Units.val_mul]
  rwa [e] at h

end FramedDeformation.InitialFormIrreducible
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace FramedDeformation.FormsFreeBaseChange

theorem freeBC_holds : FramedDeformation.FormsPushforward.T.FreeBC := by
  intro l _ E _ Γ _ Δ U ι _ _ τ hSm hRep
  obtain ⟨d, v, hv⟩ := TameTaylorWilesSystems.T.formsFreeBaseChange_holds Γ (OE E) ι Δ U τ hRep hSm
  obtain ⟨hli, hsp⟩ := hv (OE E) (RingHom.id _)
  obtain ⟨hliQ, hspQ⟩ := hv (Ql l) (OE E).subtype
  have hv1 : (fun i => TameTaylorWilesSystems.pf (RingHom.id (OE E)) (v i)) = v := rfl
  have hτ : (fun g => (τ g).map (RingHom.id (OE E))) = τ := by
    funext g; exact Matrix.map_id' _
  rw [hv1] at hli hsp
  rw [hτ] at hsp
  let e0 := Module.Basis.span hli
  let e : Module.Basis (Fin d) (OE E) (TameTaylorWilesSystems.AlgebraicForms₃ Δ U τ) := e0.map (LinearEquiv.ofEq _ _ hsp)
  have he : ∀ i, (e i : Γ → ι → OE E) = v i := fun i => by
    simp [e, e0, Module.Basis.span_apply]
  have hpf : ∀ i, FramedDeformation.FormsPushforward.pushforwardForm (e i : Γ → ι → OE E) = TameTaylorWilesSystems.pf (OE E).subtype (v i) := fun i => by
    rw [he]; rfl
  refine ⟨d, e, fun i => ?_, ?_, ?_⟩
  · rw [hpf]
    have h := Submodule.subset_span (R := Ql l) (Set.mem_range_self (f := fun i => TameTaylorWilesSystems.pf (OE E).subtype (v i)) i)
    rw [hspQ] at h
    exact h
  · simp_rw [hpf]; exact hliQ
  · simp_rw [hpf]; rw [hspQ]; exact le_of_eq (by rfl)

end FramedDeformation.FormsFreeBaseChange
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

set_option linter.unusedSectionVars false
noncomputable section
namespace FramedDeformation.HeckePushforwardCommute
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {Γ : Type} [Group Γ] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem sh_eq_zero {A : Type} [CommRing A] (τ : Γ → Matrix ι ι A) (u g : Γ) :
    TameTaylorWilesSystems.sh τ u g = 0 ↔ τ u = 0 := by
  constructor
  · intro h
    ext i j
    have h1 := congrFun (congrFun (LinearMap.congr_fun h (fun _ => Pi.single j (1 : A))) 1) i
    simpa [TameTaylorWilesSystems.sh, Matrix.mulVec, dotProduct, Pi.single_apply] using h1
  · intro h
    ext f x i
    simp [TameTaylorWilesSystems.sh, h]

theorem map_eq_zero (M : Matrix ι ι (OE E)) : M.map ((↑) : OE E → Ql l) = 0 ↔ M = 0 := by
  constructor
  · intro h; ext i j
    have := congrFun (congrFun h i) j
    simpa using this
  · intro h; subst h; ext i j; simp

theorem pushforwardForm_sum {α : Type} (s : Finset α) (F : α → Γ → ι → OE E) :
    FramedDeformation.FormsPushforward.pushforwardForm (∑ c ∈ s, F c) = ∑ c ∈ s, FramedDeformation.FormsPushforward.pushforwardForm (F c) := by
  funext x i
  simp [FramedDeformation.FormsPushforward.pushforwardForm, Finset.sum_apply]

theorem pushforwardForm_shift (τ : Γ → Matrix ι ι (OE E)) (u g : Γ) (f : Γ → ι → OE E) :
    FramedDeformation.FormsPushforward.pushforwardForm (TameTaylorWilesSystems.sh τ u g f) = TameTaylorWilesSystems.sh (fun h => (τ h).map ((↑) : OE E → Ql l)) u g (FramedDeformation.FormsPushforward.pushforwardForm f) := by
  funext x i
  simp [FramedDeformation.FormsPushforward.pushforwardForm, TameTaylorWilesSystems.sh, Matrix.mulVec, dotProduct]

theorem heckeCommutesPushforward_holds : FramedDeformation.FormsPushforward.T.HeckeCommutesPushforward := by
  intro l _ E Γ _ U ι _ _ τ g f
  unfold TameTaylorWilesSystems.hk
  set τ' : Γ → Matrix ι ι (Ql l) := fun h => (τ h).map ((↑) : OE E → Ql l)
  set S : U ⧸ TameTaylorWilesSystems.cap U U g → Module.End (OE E) (Γ → ι → OE E) := fun c => TameTaylorWilesSystems.sh τ (c.out : U) g
  set S' : U ⧸ TameTaylorWilesSystems.cap U U g → Module.End (Ql l) (Γ → ι → Ql l) := fun c => TameTaylorWilesSystems.sh τ' (c.out : U) g
  have hsupp : Function.support S' = Function.support S := by
    ext c
    simp only [Function.mem_support, ne_eq, S, S', sh_eq_zero, τ', map_eq_zero]
  by_cases h : (Function.support S).Finite
  · have h' : (Function.support S').Finite := hsupp ▸ h
    rw [finsum_eq_sum S h, finsum_eq_sum S' h']
    have hfs : h'.toFinset = h.toFinset := by simp [hsupp]
    rw [hfs, LinearMap.sum_apply, LinearMap.sum_apply, pushforwardForm_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [S, S', τ']
    rw [pushforwardForm_shift]
  · have h' : ¬ (Function.support S').Finite := hsupp ▸ h
    rw [finsum_of_infinite_support h, finsum_of_infinite_support h']
    funext x i
    simp [FramedDeformation.FormsPushforward.pushforwardForm]

end FramedDeformation.HeckePushforwardCommute
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField

set_option linter.unusedSectionVars false
noncomputable section
namespace FramedDeformation.SphericalCosetBijection
variable {F L : Fld} [NumberField L] {T : Finset (Ideal Zb)} {a : ℕ} {Γ : Type} [Group Γ] {U : Subgroup Γ}
  (D : TameTaylorWilesSystems.Fac F L T a Γ U) {w : TameTaylorWilesSystems.Pl L} {A : Type} [CommRing A] {ι : Type} [Fintype ι] [DecidableEq ι]
  {τ' : Γ → Matrix ι ι A}

theorem mem_cap {G : Type} [Group G] {V W : Subgroup G} {g : G} (x : V) :
    x ∈ TameTaylorWilesSystems.cap V W g ↔ g⁻¹ * (x : G) * g ∈ W := by
  simp only [TameTaylorWilesSystems.cap, Subgroup.mem_subgroupOf, Subgroup.mem_map]
  constructor
  · rintro ⟨y, hy, hxy⟩
    rw [← hxy]; simpa [MulAut.conj_apply, mul_assoc] using hy
  · intro hx
    exact ⟨_, hx, by simp [MulAut.conj_apply, mul_assoc]⟩

theorem tr_apply (g : TameTaylorWilesSystems.Gv w a) (f : Γ → ι → A) (x : Γ) : D.tr w A ι g f x = f (x * D.i w g) := rfl

theorem tau_i (hrep : TameTaylorWilesSystems.RepOn U τ') (hinv : ∀ g k, τ' (g * D.i w k) = τ' g) (k : TameTaylorWilesSystems.Gv w a) :
    τ' (D.i w k) = 1 := by
  have := hinv 1 k; rw [one_mul] at this; rw [this, hrep.1]

theorem p_dec (hw : TameTaylorWilesSystems.Gd F T w) {u : Γ} (hu : u ∈ U) :
    D.i w (D.p w u) ∈ U ∧ (D.i w (D.p w u))⁻¹ * u ∈ U ∧ D.p w ((D.i w (D.p w u))⁻¹ * u) = 1 := by
  have h1 := D.iU w hw _ (D.pU w hw u hu)
  refine ⟨h1, U.mul_mem (U.inv_mem h1) hu, ?_⟩
  rw [map_mul, map_inv, D.pi w hw, inv_mul_cancel]

theorem tr_K (hw : TameTaylorWilesSystems.Gd F T w) (hrep : TameTaylorWilesSystems.RepOn U τ') (hinv : ∀ g k, τ' (g * D.i w k) = τ' g)
    {Δ : Subgroup Γ} {f : Γ → ι → A} (hf : f ∈ TameTaylorWilesSystems.AlgebraicForms₃ Δ U τ') {k : TameTaylorWilesSystems.Gv w a} (hk : k ∈ TameTaylorWilesSystems.Kx w a) :
    D.tr w A ι k f = f := by
  funext x
  have := hf.2 _ (D.iU w hw k hk) x
  rwa [tau_i D hrep hinv, Matrix.one_mulVec] at this

theorem mem_iso (hw : TameTaylorWilesSystems.Gd F T w) (hrep : TameTaylorWilesSystems.RepOn U τ') (hinv : ∀ g k, τ' (g * D.i w k) = τ' g)
    {Δ : Subgroup Γ} {f : Γ → ι → A} (hf : f ∈ TameTaylorWilesSystems.AlgebraicForms₃ Δ U τ') : f ∈ TameTaylorWilesSystems.Iso (D.tr w A ι) (TameTaylorWilesSystems.Kx w a) 1 := by
  simp only [TameTaylorWilesSystems.Iso, Submodule.mem_iInf, LinearMap.mem_ker]
  intro u hu
  simp [tr_K D hw hrep hinv hf hu]

theorem translate_mul_maximalCompact (hw : TameTaylorWilesSystems.Gd F T w) (hrep : TameTaylorWilesSystems.RepOn U τ') (hinv : ∀ g k, τ' (g * D.i w k) = τ' g)
    {Δ : Subgroup Γ} {f : Γ → ι → A} (hf : f ∈ TameTaylorWilesSystems.AlgebraicForms₃ Δ U τ') (g : TameTaylorWilesSystems.Gv w a) {k : TameTaylorWilesSystems.Gv w a}
    (hk : k ∈ TameTaylorWilesSystems.Kx w a) : D.tr w A ι (g * k) f = D.tr w A ι g f := by
  rw [map_mul, Module.End.mul_apply, tr_K D hw hrep hinv hf hk]

theorem sh_eq (hw : TameTaylorWilesSystems.Gd F T w) (hrep : TameTaylorWilesSystems.RepOn U τ') (hinv : ∀ g k, τ' (g * D.i w k) = τ' g)
    {Δ : Subgroup Γ} {f : Γ → ι → A} (hf : f ∈ TameTaylorWilesSystems.AlgebraicForms₃ Δ U τ') {u : Γ} (hu : u ∈ U) (h : TameTaylorWilesSystems.Gv w a) :
    TameTaylorWilesSystems.sh τ' u (D.i w h) f = D.tr w A ι (D.p w u * h) f := by
  obtain ⟨_, hv, hpv⟩ := p_dec D hw hu
  set k := D.p w u
  set v := (D.i w k)⁻¹ * u with hvdef
  have huv : u = D.i w k * v := by simp [hvdef]
  have hc : ∀ h', Commute v (D.i w h') := fun h' => D.cm w hw v h' hpv
  have htu : τ' u = τ' v := by
    rw [huv, ← (hc k).eq, hinv]
  funext x
  have key := hf.2 v hv (x * D.i w k * D.i w h)
  have hx : x * u * D.i w h = x * D.i w k * D.i w h * v := by
    rw [huv]; simp only [mul_assoc, (hc h).eq]
  show τ' u *ᵥ f (x * u * D.i w h) = f (x * D.i w (k * h))
  rw [htu, hx, key, map_mul, mul_assoc]

theorem conj_mem (hw : TameTaylorWilesSystems.Gd F T w) {c : Γ} (hc : c ∈ U) (h : TameTaylorWilesSystems.Gv w a) :
    (D.i w h)⁻¹ * c * D.i w h ∈ U ↔ h⁻¹ * D.p w c * h ∈ TameTaylorWilesSystems.Kx w a := by
  constructor
  · intro hm
    have := D.pU w hw _ hm
    rwa [map_mul, map_mul, map_inv, D.pi w hw] at this
  · intro hm
    obtain ⟨_, hv, hpv⟩ := p_dec D hw hc
    set k := D.p w c
    set v := (D.i w k)⁻¹ * c with hvdef
    have hcv : c = D.i w k * v := by simp [hvdef]
    have hcm : Commute v (D.i w h) := D.cm w hw v h hpv
    have hE : (D.i w h)⁻¹ * c * D.i w h = D.i w (h⁻¹ * k * h) * v := by
      rw [hcv, map_mul, map_mul, map_inv]; simp only [mul_assoc, hcm.eq]
    rw [hE]
    exact U.mul_mem (D.iU w hw _ hm) hv

def phi (hw : TameTaylorWilesSystems.Gd F T w) : U →* TameTaylorWilesSystems.Kx w a :=
  MonoidHom.codRestrict ((D.p w).comp U.subtype) (TameTaylorWilesSystems.Kx w a) fun u => D.pU w hw u u.2

theorem phi_val (hw : TameTaylorWilesSystems.Gd F T w) (u : U) : (phi D hw u : TameTaylorWilesSystems.Gv w a) = D.p w u := rfl

theorem rel (hw : TameTaylorWilesSystems.Gd F T w) (h : TameTaylorWilesSystems.Gv w a) (x y : U) :
    x⁻¹ * y ∈ TameTaylorWilesSystems.cap U U (D.i w h) ↔ (phi D hw x)⁻¹ * phi D hw y ∈ TameTaylorWilesSystems.cap (TameTaylorWilesSystems.Kx w a) (TameTaylorWilesSystems.Kx w a) h := by
  rw [mem_cap, mem_cap]
  have := conj_mem D hw (U.mul_mem (U.inv_mem x.2) y.2) h
  simpa [phi_val, map_mul, map_inv] using this

def globalToLocalCosetMap (hw : TameTaylorWilesSystems.Gd F T w) (h : TameTaylorWilesSystems.Gv w a) :
    U ⧸ TameTaylorWilesSystems.cap U U (D.i w h) → TameTaylorWilesSystems.Kx w a ⧸ TameTaylorWilesSystems.cap (TameTaylorWilesSystems.Kx w a) (TameTaylorWilesSystems.Kx w a) h :=
  Quotient.lift (fun u => (QuotientGroup.mk (phi D hw u) : TameTaylorWilesSystems.Kx w a ⧸ TameTaylorWilesSystems.cap (TameTaylorWilesSystems.Kx w a) (TameTaylorWilesSystems.Kx w a) h))
    fun x y hxy => QuotientGroup.eq.mpr ((rel D hw h x y).1 (QuotientGroup.leftRel_apply.mp hxy))

theorem globalToLocalCosetMap_mk (hw : TameTaylorWilesSystems.Gd F T w) (h : TameTaylorWilesSystems.Gv w a) (u : U) :
    globalToLocalCosetMap D hw h (QuotientGroup.mk u) = QuotientGroup.mk (phi D hw u) := rfl

theorem qmap_bijective (hw : TameTaylorWilesSystems.Gd F T w) (h : TameTaylorWilesSystems.Gv w a) : Function.Bijective (globalToLocalCosetMap D hw h) := by
  constructor
  · intro c1 c2 he
    induction c1 using QuotientGroup.induction_on with | H x => ?_
    induction c2 using QuotientGroup.induction_on with | H y => ?_
    rw [globalToLocalCosetMap_mk, globalToLocalCosetMap_mk, QuotientGroup.eq] at he
    exact QuotientGroup.eq.mpr ((rel D hw h x y).2 he)
  · intro c
    induction c using QuotientGroup.induction_on with | H k => ?_
    refine ⟨QuotientGroup.mk ⟨D.i w k, D.iU w hw k k.2⟩, ?_⟩
    rw [globalToLocalCosetMap_mk]
    congr 1
    ext1
    rw [phi_val]
    exact D.pi w hw k

end FramedDeformation.SphericalCosetBijection
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField

set_option linter.unusedSectionVars false
noncomputable section
namespace FramedDeformation.SphericalHeckeEquality
open FramedDeformation.SphericalCosetBijection
variable {F L : Fld} [NumberField L] {T : Finset (Ideal Zb)} {a : ℕ} {Γ : Type} [Group Γ] {U : Subgroup Γ}
  (D : TameTaylorWilesSystems.Fac F L T a Γ U) {w : TameTaylorWilesSystems.Pl L} {A : Type} [CommRing A] {ι : Type} [Fintype ι] [DecidableEq ι]
  {τ' : Γ → Matrix ι ι A}

theorem hk_eq (hw : TameTaylorWilesSystems.Gd F T w) (hrep : TameTaylorWilesSystems.RepOn U τ') (hinv : ∀ g k, τ' (g * D.i w k) = τ' g)
    {Δ : Subgroup Γ} {f : Γ → ι → A} (hf : f ∈ TameTaylorWilesSystems.AlgebraicForms₃ Δ U τ') (h : TameTaylorWilesSystems.Gv w a) :
    TameTaylorWilesSystems.hk U U τ' (D.i w h) f = TameTaylorWilesSystems.hkR (D.tr w A ι) (TameTaylorWilesSystems.Kx w a) (TameTaylorWilesSystems.Kx w a) 1 h f := by
  have hfinK : Finite (TameTaylorWilesSystems.Kx w a ⧸ TameTaylorWilesSystems.cap (TameTaylorWilesSystems.Kx w a) (TameTaylorWilesSystems.Kx w a) h) :=
    (TameTaylorWilesSystems.finIdx _ w a (fun _ => 0) (fun _ => 0) h).1
  have hb := qmap_bijective D hw h
  have hfinU : Finite (U ⧸ TameTaylorWilesSystems.cap U U (D.i w h)) := Finite.of_injective _ hb.1
  haveI := Fintype.ofFinite (TameTaylorWilesSystems.Kx w a ⧸ TameTaylorWilesSystems.cap (TameTaylorWilesSystems.Kx w a) (TameTaylorWilesSystems.Kx w a) h)
  haveI := Fintype.ofFinite (U ⧸ TameTaylorWilesSystems.cap U U (D.i w h))
  unfold TameTaylorWilesSystems.hk TameTaylorWilesSystems.hkR
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, LinearMap.sum_apply, LinearMap.sum_apply]
  refine Fintype.sum_bijective _ hb _ _ fun c => ?_
  rw [LinearMap.smul_apply, Pi.one_apply, one_smul, sh_eq D hw hrep hinv hf (c.out).2]
  obtain ⟨k', hk'⟩ := QuotientGroup.mk_out_eq_mul (TameTaylorWilesSystems.cap (TameTaylorWilesSystems.Kx w a) (TameTaylorWilesSystems.Kx w a) h) (phi D hw c.out)
  have hec : globalToLocalCosetMap D hw h c = QuotientGroup.mk (phi D hw c.out) := by
    conv_lhs => rw [← QuotientGroup.out_eq' c]
    rfl
  rw [hec, hk']
  have hm := (mem_cap (k' : TameTaylorWilesSystems.Kx w a)).1 k'.2
  have hE : ((phi D hw c.out * (k' : TameTaylorWilesSystems.Kx w a) : TameTaylorWilesSystems.Kx w a) : TameTaylorWilesSystems.Gv w a) * h =
      (D.p w c.out * h) * (h⁻¹ * ((k' : TameTaylorWilesSystems.Kx w a) : TameTaylorWilesSystems.Gv w a) * h) := by
    rw [Subgroup.coe_mul, phi_val]; group
  rw [hE, translate_mul_maximalCompact D hw hrep hinv hf _ hm]

end FramedDeformation.SphericalHeckeEquality
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

set_option linter.unusedSectionVars false
noncomputable section
namespace FramedDeformation.SphericalHeckeAction₂
variable {l : ℕ} [Fact l.Prime] {m : ℕ} {E : Cf l} {D : GlobalLiftingData l E m} [NumberField D.L] {C : LocalRepCondition l m} {iw : Prop}
  {ι : Ql l ≃+* ℂ} {wt : (D.L →+* ℂ) → Fin m → ℤ} {R' : Rep m (Ol l)}

theorem rep' (𝒜 : FramedDeformation.DefiniteUnitaryForms.DefiniteAutomorphicForms E D C iw ι wt R') :
    TameTaylorWilesSystems.RepOn 𝒜.U (fun g => (𝒜.τ g).map ((↑) : OE E → Ql l)) := by
  refine ⟨?_, fun a ha b hb => ?_⟩
  · dsimp only; rw [𝒜.A.rep.1]; exact Matrix.map_one _ (by simp) (by simp)
  · dsimp only; rw [𝒜.A.rep.2 a ha b hb]; exact Matrix.map_mul (f := (OE E).subtype)

theorem inv' (𝒜 : FramedDeformation.DefiniteUnitaryForms.DefiniteAutomorphicForms E D C iw ι wt R') {w : TameTaylorWilesSystems.Pl D.L} (hw : TameTaylorWilesSystems.Gd D.F D.T w) (g : 𝒜.Γ) (h : TameTaylorWilesSystems.Gv w m) :
    (𝒜.τ (g * 𝒜.Fc.i w h)).map ((↑) : OE E → Ql l) = (𝒜.τ g).map ((↑) : OE E → Ql l) := by
  rw [𝒜.A.inv w hw g h]

theorem unif (𝒜 : FramedDeformation.DefiniteUnitaryForms.DefiniteAutomorphicForms E D C iw ι wt R') (w : TameTaylorWilesSystems.Pl D.L) : TameTaylorWilesSystems.Unif (FramedDeformation.DefiniteUnitaryForms.uf 𝒜 w) :=
  Classical.choose_spec (𝒜.uni w)

theorem hkSph_holds : FramedDeformation.FormsPushforward.T.SphericalHeckeFrobeniusTrace := by
  intro l _ E m D _ C iw ι wt R' 𝒜 _ w x f hf
  obtain ⟨P, hgood, hov, hfrob⟩ := Classical.choose_spec w.2
  have hw : TameTaylorWilesSystems.Gd D.F D.T (FramedDeformation.DefiniteUnitaryForms.frobeniusPlace w) := hgood.1
  rw [FramedDeformation.SphericalHeckeEquality.hk_eq 𝒜.Fc hw (rep' 𝒜) (inv' 𝒜 hw) hf.2]
  by_cases h0 : f = 0
  · subst h0; simp
  have hiso := FramedDeformation.SphericalCosetBijection.mem_iso 𝒜.Fc hw (rep' 𝒜) (inv' 𝒜 hw) hf.2
  have hne : 𝒜.A.V x ⊓ TameTaylorWilesSystems.Iso (𝒜.Fc.tr (FramedDeformation.DefiniteUnitaryForms.frobeniusPlace w) (Ql l) 𝒜.ι₀) (TameTaylorWilesSystems.Kx (FramedDeformation.DefiniteUnitaryForms.frobeniusPlace w) m) 1 ≠ ⊥ := by
    intro hb
    have : f ∈ (⊥ : Submodule (Ql l) (𝒜.Γ → 𝒜.ι₀ → Ql l)) := hb ▸ ⟨hf.1, hiso⟩
    exact h0 ((Submodule.mem_bot _).1 this)
  exact (𝒜.A.sph x _ P hw hov hne).2 _ _ (unif 𝒜 _) hfrob f ⟨hf.1, hiso⟩

theorem sphericalHeckeEigenvalue_holds : FramedDeformation.FormsPushforward.T.SphericalHeckeEigenvalue := by
  intro l _ E m D _ C iw ι wt R' 𝒜 _ w P φ x k f hirr hw hov hfrob hk hf
  rw [FramedDeformation.SphericalHeckeEquality.hk_eq 𝒜.Fc hw (rep' 𝒜) (inv' 𝒜 hw) hf.2]
  by_cases h0 : f = 0
  · subst h0; simp
  have hiso := FramedDeformation.SphericalCosetBijection.mem_iso 𝒜.Fc hw (rep' 𝒜) (inv' 𝒜 hw) hf.2
  have hne : 𝒜.A.V x ⊓ TameTaylorWilesSystems.Iso (𝒜.Fc.tr w (Ql l) 𝒜.ι₀) (TameTaylorWilesSystems.Kx w m) 1 ≠ ⊥ := by
    intro hb
    have : f ∈ (⊥ : Submodule (Ql l) (𝒜.Γ → 𝒜.ι₀ → Ql l)) := hb ▸ ⟨hf.1, hiso⟩
    exact h0 ((Submodule.mem_bot _).1 this)
  exact 𝒜.A.sphK x w P hirr hw hov hne _ φ (unif 𝒜 w) hfrob k hk f ⟨hf.1, hiso⟩

end FramedDeformation.SphericalHeckeAction₂
end
end
section

namespace FramedDeformation.HeckeBaseChangeStatements

theorem freeBC_holds : FramedDeformation.FormsPushforward.T.FreeBC := FramedDeformation.FormsFreeBaseChange.freeBC_holds
theorem heckeCommutesPushforward_holds : FramedDeformation.FormsPushforward.T.HeckeCommutesPushforward := FramedDeformation.HeckePushforwardCommute.heckeCommutesPushforward_holds
theorem hkSph_holds : FramedDeformation.FormsPushforward.T.SphericalHeckeFrobeniusTrace := FramedDeformation.SphericalHeckeAction₂.hkSph_holds
theorem sphericalHeckeEigenvalue_holds : FramedDeformation.FormsPushforward.T.SphericalHeckeEigenvalue := FramedDeformation.SphericalHeckeAction₂.sphericalHeckeEigenvalue_holds

end FramedDeformation.HeckeBaseChangeStatements

end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement Topology

noncomputable section
namespace FramedDeformation.FrobeniusTraceDensity₂

theorem trDense_main : FramedDeformation.FormsPushforward.T.TrDense := by
  intro l _ m L S R₁ R₂ h₁ h₂ hS hden htr g hg
  set φ : G → Ql l := fun x => (gen R₁ x).val.trace - (gen R₂ x).val.trace with hφ
  have hct : Continuous (fun M : Matrix (Fin m) (Fin m) (Ql l) => M.trace) := continuous_id.matrix_trace
  have hc : ContinuousOn φ (Gal L) := (hct.comp_continuousOn h₁.2).sub (hct.comp_continuousOn h₂.2)
  have hfr : ∃ᶠ x in 𝓝[Gal L] g, φ x = 0 := by
    rw [Filter.frequently_iff]
    intro U hU
    obtain ⟨t, ht, htU⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hU
    have h1 : (fun x => x * g) ⁻¹' t ∈ 𝓝 (1 : G) :=
      (continuous_mul_const g).tendsto' 1 g (one_mul g) ht
    obtain ⟨N, hN, hsub⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb _).1 h1
    obtain ⟨s, hs, hsN⟩ := hden g hg N hN
    refine ⟨s⁻¹, htU ⟨?_, (Gal L).inv_mem (hS hs)⟩, ?_⟩
    · have := hsub hsN
      simpa [mul_assoc] using this
    · simp [φ, htr s hs]
  by_contra hne
  have hne' : φ g ≠ 0 := sub_ne_zero.mpr hne
  have hev : ∀ᶠ x in 𝓝[Gal L] g, φ x ≠ 0 := (hc g hg).eventually_ne hne'
  obtain ⟨x, hx1, hx2⟩ := (hfr.and_eventually hev).exists
  exact hx2 hx1

end FramedDeformation.FrobeniusTraceDensity₂
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace FramedDeformation.EigenspaceDecomposition

lemma sum_eig_zero {K V J ι : Type} [Field K] [AddCommGroup V] [Module K V] (T : J → V →ₗ[K] V)
    (t : ι → J → K) (lam : J → K) (F : Finset ι) : ∀ f : ι → V, (∀ x w, T w (f x) = t x w • f x) →
    (∀ x ∈ F, t x ≠ lam) → (∀ w, T w (∑ x ∈ F, f x) = lam w • ∑ x ∈ F, f x) → ∑ x ∈ F, f x = 0 := by
  classical
  induction F using Finset.induction_on with
  | empty => intros; simp
  | insert y F0 hy ih =>
    intro f hf hne hsum
    obtain ⟨w0, hw0⟩ := Function.ne_iff.1 (hne y (Finset.mem_insert_self y F0))
    set h := ∑ x ∈ insert y F0, f x with hh
    have key : ∑ x ∈ F0, (t x w0 - t y w0) • f x = (lam w0 - t y w0) • h := by
      have e1 : (lam w0 - t y w0) • h = T w0 h - t y w0 • h := by rw [sub_smul, hsum]
      rw [e1, hh, map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.sum_insert hy, hf y w0, sub_self,
        zero_add]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hf x w0, sub_smul]
    have h0 := ih (fun x => (t x w0 - t y w0) • f x) (fun x w => by rw [map_smul, hf x w, smul_comm])
      (fun x hx => hne x (Finset.mem_insert_of_mem hx)) (fun w => by
        show T w (∑ x ∈ F0, (t x w0 - t y w0) • f x) = lam w • ∑ x ∈ F0, (t x w0 - t y w0) • f x
        rw [key, map_smul, hsum, smul_comm])
    have h0' : ∑ x ∈ F0, (t x w0 - t y w0) • f x = 0 := h0
    rw [key] at h0'
    exact (smul_eq_zero.1 h0').resolve_left (sub_ne_zero.2 hw0.symm)

theorem decomp_main (hS : FramedDeformation.FormsPushforward.T.SphericalHeckeFrobeniusTrace) : FramedDeformation.FormsPushforward.T.Decomp := by
  classical
  intro l _ E m D _ C iw ι wt R' 𝒜 hD f lam hf hf0 heig
  set τ' := (fun g => (𝒜.τ g).map ((↑) : OE E → Ql l)) with hτ
  have hspan := 𝒜.A.span ∅ (fun _ _ => 0) (fun _ _ _ => 1) ⟨by simp, by simp⟩
  have hS0 : 𝒜.Fc.S 𝒜.Δ τ' ∅ (fun _ _ => 0) (fun _ _ _ => 1) = TameTaylorWilesSystems.AlgebraicForms₃ 𝒜.Δ 𝒜.U τ' := by
    simp [TameTaylorWilesSystems.Fac.S, TameTaylorWilesSystems.Fac.lev]
  rw [hS0] at hspan
  obtain ⟨g, hgmem, hgsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 (hspan hf)
  set T : FramedDeformation.DefiniteUnitaryForms.I₀ D → Module.End (Ql l) (𝒜.Γ → 𝒜.ι₀ → Ql l) := fun w => TameTaylorWilesSystems.hk 𝒜.U 𝒜.U τ'
    (𝒜.Fc.i (FramedDeformation.DefiniteUnitaryForms.frobeniusPlace w) (TameTaylorWilesSystems.diagonalPowerOnSet (FramedDeformation.DefiniteUnitaryForms.uf 𝒜 (FramedDeformation.DefiniteUnitaryForms.frobeniusPlace w)) (TameTaylorWilesSystems.firstS m 1))) with hT
  set t : 𝒜.A.X → FramedDeformation.DefiniteUnitaryForms.I₀ D → Ql l := fun x w => (gen (𝒜.A.r x) (FramedDeformation.DefiniteUnitaryForms.frb w)⁻¹).val.trace with ht
  have hex : ∀ x w, T w (g x) = t x w • g x := fun x w => hS l E m D C iw ι wt R' 𝒜 hD w x (g x) (hgmem x)
  have hfs : f = ∑ x ∈ g.support, g x := by rw [← hgsum]; rfl
  set P := g.support.filter (fun x => t x = lam) with hP
  set N := g.support.filter (fun x => ¬ t x = lam) with hN
  have hsplit : ∑ x ∈ P, g x + ∑ x ∈ N, g x = f := by
    rw [hfs]; exact Finset.sum_filter_add_sum_filter_not _ _ _
  have heP : ∀ w, T w (∑ x ∈ P, g x) = lam w • ∑ x ∈ P, g x := by
    intro w
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [hex x w, (Finset.mem_filter.1 hx).2]
  have heN : ∀ w, T w (∑ x ∈ N, g x) = lam w • ∑ x ∈ N, g x := by
    intro w
    have e : ∑ x ∈ N, g x = f - ∑ x ∈ P, g x := by rw [← hsplit]; abel
    rw [e, map_sub, smul_sub, heP w, heig w]
  have hN0 : ∑ x ∈ N, g x = 0 :=
    sum_eig_zero T t lam N g hex (fun x hx => (Finset.mem_filter.1 hx).2) heN
  rw [hN0, add_zero] at hsplit
  obtain ⟨x, hxP, hx0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsplit ▸ hf0 : ∑ x ∈ P, g x ≠ 0)
  refine ⟨x, (Submodule.ne_bot_iff _).2 ⟨g x, hgmem x, hx0⟩, fun w => ?_⟩
  exact (congrFun (Finset.mem_filter.1 hxP).2 w).symm

end FramedDeformation.EigenspaceDecomposition
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace FramedDeformation.IntegralCharacterRelations
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {S : Type} [CommRing S] {d : ℕ}

lemma character_sum_eq_zero_of_integral_relation (ψ : S →+* Matrix (Fin d) (Fin d) (OE E)) (χ : S →+* Ql l) (h0 : ∀ s, ψ s = 0 → χ s = 0)
    (hsc : ∀ a : OE E, ∃ s, ψ s = Matrix.scalar (Fin d) a ∧ χ s = a) (F : Finset S) (o : S → OE E)
    (h : ∑ s ∈ F, o s • ψ s = 0) : ∑ s ∈ F, (o s : Ql l) * χ s = 0 := by
  choose sc hsc1 hsc2 using hsc
  have hm : ∀ (a : OE E) (M : Matrix (Fin d) (Fin d) (OE E)), Matrix.scalar (Fin d) a * M = a • M := by
    intro a M
    ext i j
    simp [Matrix.scalar_apply, Matrix.diagonal_mul]
  have hz : ψ (∑ s ∈ F, sc (o s) * s) = 0 := by
    rw [map_sum]
    simp_rw [map_mul, hsc1, hm]
    exact h
  have := h0 _ hz
  rw [map_sum] at this
  simp_rw [map_mul, hsc2] at this
  exact this

lemma exists_pow {T : Type} (F : Finset T) (e : T → Ql l) : ∃ k : ℕ, ∀ s ∈ F, ‖(l : Ql l) ^ k * e s‖ ≤ 1 := by
  have hl := LocalLiftingRing.norm_l (l := l)
  have ht : ∀ s, Filter.Tendsto (fun k : ℕ => ‖(l : Ql l)‖ ^ k * ‖e s‖) Filter.atTop (nhds 0) := by
    intro s
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hl).mul_const ‖e s‖
    simpa using this
  have hev : ∀ᶠ k in Filter.atTop, ∀ s ∈ F, ‖(l : Ql l)‖ ^ k * ‖e s‖ ≤ 1 :=
    (Filter.eventually_all_finset F).2 fun s _ => (ht s).eventually (ge_mem_nhds (by norm_num))
  obtain ⟨k, hk⟩ := hev.exists
  exact ⟨k, fun s hs => by rw [norm_mul, norm_pow]; exact hk s hs⟩

lemma character_satisfies_linear_relation (ψ : S →+* Matrix (Fin d) (Fin d) (OE E)) (χ : S →+* Ql l) (h0 : ∀ s, ψ s = 0 → χ s = 0)
    (hsc : ∀ a : OE E, ∃ s, ψ s = Matrix.scalar (Fin d) a ∧ χ s = a) (F : Finset S) (e : S → Ql l)
    (he : ∀ s, e s ∈ E) (h : ∀ a b, ∑ s ∈ F, e s * (ψ s a b : Ql l) = 0) : ∑ s ∈ F, e s * χ s = 0 := by
  classical
  obtain ⟨k, hk⟩ := exists_pow F e
  have hmem : ∀ s ∈ F, (l : Ql l) ^ k * e s ∈ OE E := fun s hs =>
    (LocalLiftingRing.mem_coefficientRing_iff (E := E)).2 ⟨mul_mem (pow_mem (natCast_mem E l) k) (he s), hk s hs⟩
  let o : S → OE E := fun s => if hs : s ∈ F then ⟨_, hmem s hs⟩ else 0
  have ho : ∀ s ∈ F, (o s : Ql l) = (l : Ql l) ^ k * e s := fun s hs => by simp [o, hs]
  have hrel : ∑ s ∈ F, o s • ψ s = 0 := by
    ext a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
    push_cast
    rw [Finset.sum_congr rfl fun s hs => by rw [ho s hs]]
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, h a b, mul_zero]
  have h1 := character_sum_eq_zero_of_integral_relation ψ χ h0 hsc F o hrel
  rw [Finset.sum_congr rfl fun s hs => by rw [ho s hs]] at h1
  simp_rw [mul_assoc] at h1
  rw [← Finset.mul_sum] at h1
  have hl0 : (l : Ql l) ^ k ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)
  exact (mul_eq_zero.1 h1).resolve_left hl0

end FramedDeformation.IntegralCharacterRelations
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace FramedDeformation.ClosureCharacterRelations
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {S : Type} [CommRing S] {d : ℕ}

lemma character_sum_eq_zero_of_closure_relation (ψ : S →+* Matrix (Fin d) (Fin d) (OE E)) (χ : S →+* Ql l) (h0 : ∀ s, ψ s = 0 → χ s = 0)
    (hsc : ∀ a : OE E, ∃ s, ψ s = Matrix.scalar (Fin d) a ∧ χ s = a) (F : Finset S) (c : S → Ql l)
    (h : ∀ a b, ∑ s ∈ F, c s * (ψ s a b : Ql l) = 0) : ∑ s ∈ F, c s * χ s = 0 := by
  classical
  let bE := Module.Basis.ofVectorSpace E (Ql l)
  let r : S → _ → Ql l := fun s i => ((bE.repr (c s) i : E) : Ql l)
  let I0 := F.biUnion fun s => (bE.repr (c s)).support
  have hsm : ∀ (e : E) (x : Ql l), e • x = (e : Ql l) * x := fun e x => rfl
  have hc : ∀ s ∈ F, ∑ i ∈ I0, r s i * bE i = c s := by
    intro s hs
    have hsub : (bE.repr (c s)).support ⊆ I0 := Finset.subset_biUnion_of_mem (fun s => (bE.repr (c s)).support) hs
    rw [← Finset.sum_subset hsub fun i _ hi => by simp [r, Finsupp.notMem_support_iff.1 hi]]
    conv_rhs => rw [← bE.linearCombination_repr (c s)]
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    exact Finset.sum_congr rfl fun i _ => (hsm _ _).symm
  have hOE : ∀ o : OE E, (o : Ql l) ∈ E := fun o => ((LocalLiftingRing.mem_coefficientRing_iff (E := E)).1 o.2).1
  have hi : ∀ i ∈ I0, ∀ a b, ∑ s ∈ F, r s i * (ψ s a b : Ql l) = 0 := by
    intro i hi a b
    let y : _ → E := fun j => ∑ s ∈ F, bE.repr (c s) j * ⟨(ψ s a b : Ql l), hOE _⟩
    have hy : ∀ j, (y j : Ql l) = ∑ s ∈ F, r s j * (ψ s a b : Ql l) := fun j => by simp [y, r]
    have hsum : ∑ j ∈ I0, y j • bE j = 0 := by
      simp_rw [hsm, hy, Finset.sum_mul]
      rw [Finset.sum_comm, ← h a b]
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [← hc s hs, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    have := linearIndependent_iff'.1 bE.linearIndependent I0 y hsum i hi
    rw [← hy, this]
    rfl
  calc ∑ s ∈ F, c s * χ s = ∑ s ∈ F, (∑ i ∈ I0, r s i * bE i) * χ s :=
        Finset.sum_congr rfl fun s hs => by rw [hc s hs]
    _ = ∑ i ∈ I0, bE i * ∑ s ∈ F, r s i * χ s := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ => by ring
    _ = 0 := Finset.sum_eq_zero fun i hi' => by
        rw [FramedDeformation.IntegralCharacterRelations.character_satisfies_linear_relation ψ χ h0 hsc F (fun s => r s i) (fun s => (bE.repr (c s) i).2) (hi i hi'), mul_zero]

end FramedDeformation.ClosureCharacterRelations
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace FramedDeformation.CharacterExtensionExists
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {S : Type} [CommRing S] {d : ℕ}

lemma exists_theta (ψ : S →+* Matrix (Fin d) (Fin d) (OE E)) (χ : S →+* Ql l) (h0 : ∀ s, ψ s = 0 → χ s = 0)
    (hsc : ∀ a : OE E, ∃ s, ψ s = Matrix.scalar (Fin d) a ∧ χ s = a) :
    ∃ θ : Matrix (Fin d) (Fin d) (Ql l) →ₗ[Ql l] Ql l, ∀ s, θ ((ψ s).map ((↑) : OE E → Ql l)) = χ s := by
  classical
  let Φ : S → Matrix (Fin d) (Fin d) (Ql l) := fun s => (ψ s).map ((↑) : OE E → Ql l)
  let L1 := Finsupp.linearCombination (Ql l) Φ
  let L2 := Finsupp.linearCombination (Ql l) (fun s => χ s)
  have hker : LinearMap.ker L1 ≤ LinearMap.ker L2 := by
    intro c hc
    rw [LinearMap.mem_ker] at hc ⊢
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at hc ⊢
    simp only [smul_eq_mul]
    apply FramedDeformation.ClosureCharacterRelations.character_sum_eq_zero_of_closure_relation ψ χ h0 hsc c.support c
    intro a b
    have := congrFun (congrFun hc a) b
    simpa [Matrix.sum_apply, Φ] using this
  let f : LinearMap.range L1 →ₗ[Ql l] Ql l :=
    ((LinearMap.ker L1).liftQ L2 hker).comp L1.quotKerEquivRange.symm.toLinearMap
  obtain ⟨θ, hθ⟩ := LinearMap.exists_extend f
  refine ⟨θ, fun s => ?_⟩
  have h1 : Φ s = L1 (Finsupp.single s 1) := by simp [L1]
  have h2 := LinearMap.congr_fun hθ ⟨L1 (Finsupp.single s 1), LinearMap.mem_range_self _ _⟩
  simp only [LinearMap.comp_apply, Submodule.coe_subtype] at h2
  show θ (Φ s) = χ s
  rw [h1, h2]
  simp [f, L2]

end FramedDeformation.CharacterExtensionExists
end
end

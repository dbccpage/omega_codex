import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CrystallinePotentialAutomorphy.IntegralCharacterWeights
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.SymmetricPowerProducts.FreePermutationCycles
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Nonpolarised.ClebschGordan
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Nonpolarised.LatticeSplitting
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.SymmetricPowerProducts.InertialBlockPurity
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.SymmetricPowerProducts.GaloisPurity
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamCase.InductionLemmas
section

open scoped Matrix Kronecker
open AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.N
namespace PureKroneckerTensor
open DeRhamReciprocity.F.GaloisPurity DeRhamReciprocity.F.GaloisPurity.PurityReindex
variable {p : ℕ} [Fact p.Prime] {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']

theorem pure_of_pure_reindex (ι : Ql p ≃+* ℂ) (q c : ℝ) {m : Type} [Fintype m] [DecidableEq m] (e : n ≃ m)
    {Φ Nm : Matrix n n (Ql p)} (h : IsMonodromyPureFintype ι q c (Matrix.reindex e e Φ) (Matrix.reindex e e Nm)) :
    IsMonodromyPureFintype ι q c Φ Nm := by
  have := isMonodromyPureFintype_reindex ι q c e.symm h
  simpa [Matrix.reindex_apply, Matrix.submatrix_submatrix] using this

theorem unit_re {m : Type} [Fintype m] [DecidableEq m] (e : n ≃ m) {Φ : Matrix n n (Ql p)} (h : IsUnit Φ) :
    IsUnit (Matrix.reindex e e Φ) := by
  simpa using h.map (Matrix.reindexAlgEquiv (Ql p) (Ql p) e)

theorem rel_re {m : Type} [Fintype m] [DecidableEq m] (e : n ≃ m) {Φ Nm : Matrix n n (Ql p)} {x : Ql p}
    (h : Φ * Nm = x • (Nm * Φ)) :
    Matrix.reindex e e Φ * Matrix.reindex e e Nm = x • (Matrix.reindex e e Nm * Matrix.reindex e e Φ) := by
  have := congrArg (Matrix.reindexAlgEquiv (Ql p) (Ql p) e) h
  rw [map_mul, map_smul, map_mul] at this
  simpa using this

theorem kronecker_reindex_eq (e : n ≃ Fin (Fintype.card n)) (e' : n' ≃ Fin (Fintype.card n')) (A : Matrix n n (Ql p))
    (B : Matrix n' n' (Ql p)) :
    PureGradingSl2Type.kr (Matrix.reindex e e A) (Matrix.reindex e' e' B) =
      Matrix.reindex ((e.prodCongr e').trans finProdFinEquiv) ((e.prodCongr e').trans finProdFinEquiv) (A ⊗ₖ B) := by
  ext i j
  simp [PureGradingSl2Type.kr, Matrix.reindex_apply, Matrix.kroneckerMap_apply]

theorem kroneckerSum_reindex_eq (e : n ≃ Fin (Fintype.card n)) (e' : n' ≃ Fin (Fintype.card n')) (A : Matrix n n (Ql p))
    (B : Matrix n' n' (Ql p)) :
    PureGradingSl2Type.ks (Matrix.reindex e e A) (Matrix.reindex e' e' B) =
      Matrix.reindex ((e.prodCongr e').trans finProdFinEquiv) ((e.prodCongr e').trans finProdFinEquiv)
        (A ⊗ₖ (1 : Matrix n' n' (Ql p)) + (1 : Matrix n n (Ql p)) ⊗ₖ B) := by
  ext i j
  simp [PureGradingSl2Type.ks, PureGradingSl2Type.kr, Matrix.reindex_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]

theorem pureT_kronecker (hT : TensorProductPure) (ι : Ql p ≃+* ℂ) {q : ℕ} {c c' : ℝ} (hq : 1 < q)
    {Φ Nm : Matrix n n (Ql p)} {Φ' Nm' : Matrix n' n' (Ql p)} (hΦ : IsUnit Φ) (hΦ' : IsUnit Φ')
    (h1 : Φ * Nm = (q : Ql p) • (Nm * Φ)) (h2 : Φ' * Nm' = (q : Ql p) • (Nm' * Φ'))
    (hP : IsMonodromyPureFintype ι q c Φ Nm) (hP' : IsMonodromyPureFintype ι q c' Φ' Nm') :
    IsMonodromyPureFintype ι q (c + c') (Φ ⊗ₖ Φ') (Nm ⊗ₖ (1 : Matrix n' n' (Ql p)) + (1 : Matrix n n (Ql p)) ⊗ₖ Nm') := by
  have key := hT p ι q c c' _ _ (Matrix.reindex (Fintype.equivFin n) (Fintype.equivFin n) Φ)
    (Matrix.reindex (Fintype.equivFin n) (Fintype.equivFin n) Nm)
    (Matrix.reindex (Fintype.equivFin n') (Fintype.equivFin n') Φ')
    (Matrix.reindex (Fintype.equivFin n') (Fintype.equivFin n') Nm') hq (unit_re _ hΦ) (unit_re _ hΦ')
    (rel_re _ h1) (rel_re _ h2) (isMonodromyPureFintype_reindex ι q c _ hP) (isMonodromyPureFintype_reindex ι q c' _ hP')
  rw [kronecker_reindex_eq, kroneckerSum_reindex_eq] at key
  exact pure_of_pure_reindex ι q (c + c') _ key

end PureKroneckerTensor
end DeRhamReciprocity.N
end
end
section

open scoped Matrix Kronecker
open AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.N
namespace TameMonodromyBlock
open DeRhamReciprocity.F DeRhamReciprocity.F.GaloisPurity DeRhamReciprocity.F.GaloisPurity.TruncatedLogBlockDiagonal DeRhamReciprocity.F.GaloisPurity.PurityReindex DeRhamReciprocity.F.GaloisPurity.TensorBlockMatrix
  DeRhamReciprocity.F.GaloisPurity.ScalarKroneckerWeights
variable {p : ℕ} [Fact p.Prime]

theorem tensorSymMatrix_eq {s : ℕ} (k : Fin s → ℕ) (y : Fin s → Matrix (Fin 2) (Fin 2) (Ql p)) :
    GenericityFromMonodromy.Tmb k y = Tm k y := rfl

theorem tensorSymMatrix_pow {s : ℕ} (k : Fin s → ℕ) (y : Fin s → Matrix (Fin 2) (Fin 2) (Ql p)) (j : ℕ) :
    GenericityFromMonodromy.Tmb k (y ^ j) = GenericityFromMonodromy.Tmb k y ^ j := by
  induction j with
  | zero => rw [pow_zero, pow_zero, tensorSymMatrix_eq, symPowerTensor_one]
  | succ j ih => rw [pow_succ, pow_succ, ← ih, tensorSymMatrix_eq, tensorSymMatrix_eq, tensorSymMatrix_eq, symPowerTensor_mul]

theorem sym_pow (k : ℕ) (y : Matrix (Fin 2) (Fin 2) (Ql p)) (j : ℕ) : symMat k (y ^ j) = symMat k y ^ j := by
  induction j with
  | zero => rw [pow_zero, pow_zero, PhiModuleTheory.G.SymmetricPowerMatrixProperties.symMat_one]
  | succ j ih => rw [pow_succ, pow_succ, ← ih, PhiModuleTheory.G.SymmetricPowerMatrixProperties.symMat_mul]

theorem isUnit_tensorSymMatrix {s : ℕ} (k : Fin s → ℕ) {y : Fin s → Matrix (Fin 2) (Fin 2) (Ql p)} (h : ∀ t, IsUnit (y t)) :
    IsUnit (GenericityFromMonodromy.Tmb k y) := by
  refine ⟨⟨GenericityFromMonodromy.Tmb k y, GenericityFromMonodromy.Tmb k (fun t => (↑((h t).unit⁻¹) : Matrix (Fin 2) (Fin 2) (Ql p))), ?_, ?_⟩, rfl⟩
  · rw [tensorSymMatrix_eq, tensorSymMatrix_eq, symPowerTensor_mul, ← symPowerTensor_one k]; congr 1; funext t
    rw [Pi.mul_apply, Pi.one_apply]; exact (h t).mul_val_inv
  · rw [tensorSymMatrix_eq, tensorSymMatrix_eq, symPowerTensor_mul, ← symPowerTensor_one k]; congr 1; funext t
    rw [Pi.mul_apply, Pi.one_apply]; exact (h t).val_inv_mul

theorem unit_sym (k : ℕ) {y : Matrix (Fin 2) (Fin 2) (Ql p)} (h : IsUnit y) : IsUnit (symMat k y) := by
  refine ⟨⟨symMat k y, symMat k (↑(h.unit⁻¹) : Matrix (Fin 2) (Fin 2) (Ql p)), ?_, ?_⟩, rfl⟩
  · rw [← PhiModuleTheory.G.SymmetricPowerMatrixProperties.symMat_mul, h.mul_val_inv, PhiModuleTheory.G.SymmetricPowerMatrixProperties.symMat_one]
  · rw [← PhiModuleTheory.G.SymmetricPowerMatrixProperties.symMat_mul, h.val_inv_mul, PhiModuleTheory.G.SymmetricPowerMatrixProperties.symMat_one]

theorem tensorSymMatrix_mul_eq_pow_mul {s : ℕ} (k : Fin s → ℕ) {Φ U : Fin s → Matrix (Fin 2) (Fin 2) (Ql p)} {q : ℕ}
    (h : ∀ t, Φ t * U t = U t ^ q * Φ t) :
    GenericityFromMonodromy.Tmb k Φ * GenericityFromMonodromy.Tmb k U = GenericityFromMonodromy.Tmb k U ^ q * GenericityFromMonodromy.Tmb k Φ := by
  rw [← tensorSymMatrix_pow, tensorSymMatrix_eq, tensorSymMatrix_eq, tensorSymMatrix_eq, symPowerTensor_mul, symPowerTensor_mul]
  congr 1; funext t; exact h t

theorem rel_sym (k : ℕ) {Φ U : Matrix (Fin 2) (Fin 2) (Ql p)} {q : ℕ} (h : Φ * U = U ^ q * Φ) :
    symMat k Φ * symMat k U = symMat k U ^ q * symMat k Φ := by
  rw [← sym_pow, ← PhiModuleTheory.G.SymmetricPowerMatrixProperties.symMat_mul, ← PhiModuleTheory.G.SymmetricPowerMatrixProperties.symMat_mul, h]

def sp {s : ℕ} (k : Fin (s + 1) → ℕ) : (∀ t, Fin (k t + 1)) ≃ Fin (k 0 + 1) × ∀ t : Fin s, Fin (k t.succ + 1) where
  toFun u := (u 0, fun t => u t.succ)
  invFun v := Fin.cons v.1 v.2
  left_inv u := Fin.cons_self_tail u
  right_inv v := by simp

theorem tensorSymMatrix_succ {s : ℕ} (k : Fin (s + 1) → ℕ) (y : Fin (s + 1) → Matrix (Fin 2) (Fin 2) (Ql p)) :
    GenericityFromMonodromy.Tmb k y = Matrix.reindex (sp k).symm (sp k).symm
      (symMat (k 0) (y 0) ⊗ₖ GenericityFromMonodromy.Tmb (fun t => k t.succ) (fun t => y t.succ)) := by
  ext u u'
  simp [GenericityFromMonodromy.Tmb, Matrix.reindex_apply, Matrix.kroneckerMap_apply, Fin.prod_univ_succ, sp]
  rfl

end TameMonodromyBlock
end DeRhamReciprocity.N
end
end
section

open scoped Matrix Kronecker
open AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.N
namespace NilpotentKroneckerInduction
open DeRhamReciprocity.F DeRhamReciprocity.F.GaloisPurity DeRhamReciprocity.F.GaloisPurity.TruncatedLogBlockDiagonal DeRhamReciprocity.F.GaloisPurity.PurityReindex DeRhamReciprocity.F.GaloisPurity.TensorBlockMatrix
  DeRhamReciprocity.F.GaloisPurity.ScalarKroneckerWeights UnipotentLogKronecker PureKroneckerTensor TameMonodromyBlock
variable {p : ℕ} [Fact p.Prime] {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']

theorem nil_kron {U : Matrix n n (Ql p)} {U' : Matrix n' n' (Ql p)} (hU : IsNilpotent (U - 1))
    (hU' : IsNilpotent (U' - 1)) : IsNilpotent (U ⊗ₖ U' - 1) := by
  have h1 : IsNilpotent (U ⊗ₖ (1 : Matrix n' n' (Ql p)) - 1) := by
    obtain ⟨m, hm⟩ := hU
    refine ⟨m, ?_⟩
    rw [show U ⊗ₖ (1 : Matrix n' n' (Ql p)) - 1 = (U - 1) ⊗ₖ (1 : Matrix n' n' (Ql p)) by
      ext ⟨a, c⟩ ⟨b, d⟩
      simp only [Matrix.sub_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
      split_ifs <;> simp_all, pow_kron_one, hm, Matrix.zero_kronecker]
  have h2 : IsNilpotent ((1 : Matrix n n (Ql p)) ⊗ₖ U' - 1) := by
    obtain ⟨m, hm⟩ := hU'
    refine ⟨m, ?_⟩
    rw [show (1 : Matrix n n (Ql p)) ⊗ₖ U' - 1 = (1 : Matrix n n (Ql p)) ⊗ₖ (U' - 1) by
      ext ⟨a, c⟩ ⟨b, d⟩
      simp only [Matrix.sub_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
      split_ifs <;> simp_all, pow_one_kron, hm, Matrix.kronecker_zero]
  have hab : U ⊗ₖ U' = (U ⊗ₖ (1 : Matrix n' n' (Ql p))) * ((1 : Matrix n n (Ql p)) ⊗ₖ U') := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have hc : Commute (U ⊗ₖ (1 : Matrix n' n' (Ql p))) ((1 : Matrix n n (Ql p)) ⊗ₖ U') := by
    unfold Commute SemiconjBy
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_one, Matrix.one_mul]
  generalize U ⊗ₖ (1 : Matrix n' n' (Ql p)) = a at h1 hab hc
  generalize (1 : Matrix n n (Ql p)) ⊗ₖ U' = b at h2 hab hc
  rw [hab, show a * b - 1 = (a - 1) * b + (b - 1) by noncomm_ring]
  have hc1 : Commute (a - 1) b := hc.sub_left (Commute.one_left b)
  refine Commute.isNilpotent_add ?_ (hc1.isNilpotent_mul_right h1) h2
  exact Commute.mul_left (hc1.sub_right (Commute.one_right _)) ((Commute.refl b).sub_right (Commute.one_right b))

theorem blk_ind (hT : TensorProductPure) (hN : SymPowerUnipotent) (ι : Ql p ≃+* ℂ) {q : ℕ} (hq : 1 < q) : ∀ (s : ℕ) (k : Fin s → ℕ)
    (Φ U : Fin s → Matrix (Fin 2) (Fin 2) (Ql p)), (∀ t, IsUnit (Φ t)) → (∀ t, IsNilpotent (U t - 1)) →
    (∀ t, Φ t * U t = U t ^ q * Φ t) →
    (∀ t, IsMonodromyPureFintype ι q 0 (symMat (k t) (Φ t)) (lgT (symMat (k t) (U t)))) →
    IsNilpotent (GenericityFromMonodromy.Tmb k U - 1) ∧ IsMonodromyPureFintype ι q 0 (GenericityFromMonodromy.Tmb k Φ) (lgT (GenericityFromMonodromy.Tmb k U)) := by
  intro s
  induction s with
  | zero =>
    intro k Φ U _ _ _ _
    have e1 : Φ = 1 := funext fun t => Fin.elim0 t
    have e2 : U = 1 := funext fun t => Fin.elim0 t
    subst e1 e2
    rw [tensorSymMatrix_eq, symPowerTensor_one, lgT_one]
    exact ⟨by simp, isMonodromyPureFintype_one ι (by exact_mod_cast hq)⟩
  | succ s ih =>
    intro k Φ U hΦ hU hr hP
    obtain ⟨hn, hp⟩ := ih (fun t => k t.succ) (fun t => Φ t.succ) (fun t => U t.succ) (fun t => hΦ _)
      (fun t => hU _) (fun t => hr _) (fun t => hP _)
    have hn0 : IsNilpotent (symMat (k 0) (U 0) - 1) := hN p (k 0) _ (hU 0)
    have key := pureT_kronecker hT ι hq (unit_sym (k 0) (hΦ 0)) (isUnit_tensorSymMatrix _ fun t => hΦ t.succ)
      (mul_log_eq_smul_log_mul_of_relation (unit_sym (k 0) (hΦ 0)) hn0 (rel_sym (k 0) (hr 0)))
      (mul_log_eq_smul_log_mul_of_relation (isUnit_tensorSymMatrix _ fun t => hΦ t.succ) hn (tensorSymMatrix_mul_eq_pow_mul _ fun t => hr t.succ)) (hP 0) hp
    rw [← log_kronecker_of_unipotent hn0 hn, add_zero] at key
    refine ⟨?_, ?_⟩
    · rw [tensorSymMatrix_succ]; exact nil_reindex _ (nil_kron hn0 hn)
    · rw [tensorSymMatrix_succ k Φ, tensorSymMatrix_succ k U, lgT_reindex]; exact isMonodromyPureFintype_reindex ι q 0 _ key

end NilpotentKroneckerInduction
end DeRhamReciprocity.N
end
end
section

open scoped Matrix Kronecker
open AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.N
namespace TameMonodromyAssembly
open DeRhamReciprocity.F DeRhamReciprocity.F.GaloisPurity DeRhamReciprocity.F.GaloisPurity.TruncatedLogBlockDiagonal DeRhamReciprocity.F.GaloisPurity.ScalarKroneckerWeights DeRhamReciprocity.F.GaloisPurity.RamifiedBlockWeight NilpotentKroneckerInduction
variable {p : ℕ} [Fact p.Prime]

theorem det_ne (ι : Ql p ≃+* ℂ) {q : ℕ} (hq : 1 < q) {Φ : Matrix (Fin 2) (Fin 2) (Ql p)}
    (h : ∀ α, Φ.charpoly.IsRoot α → ∃ x : ℝ, ‖ι α‖ ^ 2 = (q : ℝ) ^ x) : Φ.det ≠ 0 := by
  intro h0
  have hr : Φ.charpoly.IsRoot 0 := by
    rw [Polynomial.IsRoot, ← Polynomial.coeff_zero_eq_eval_zero]
    have := Matrix.det_eq_sign_charpoly_coeff Φ
    rw [h0] at this
    simpa using this.symm
  obtain ⟨x, hx⟩ := h 0 hr
  rw [map_zero, norm_zero, zero_pow two_ne_zero] at hx
  have : (0 : ℝ) < (q : ℝ) ^ x := Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < q)) x
  linarith

theorem unit_smul {z : Ql p} (hz : z ≠ 0) {Φ : Matrix (Fin 2) (Fin 2) (Ql p)} (h : Φ.det ≠ 0) :
    IsUnit (z • Φ) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_smul, isUnit_iff_ne_zero]
  exact mul_ne_zero (pow_ne_zero _ hz) h

theorem upm_zeta_pow_smul_one (ι : Ql p ≃+* ℂ) (q k : ℕ) (w : ℤ) :
    IsPureOfWeight ι q ((k : ℝ) * (w : ℝ)) ((zeta ι q w) ^ k • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) (Ql p))) := by
  refine isPureOfWeight_smul_one ι q _ _ ?_
  rw [map_pow, norm_pow, ← pow_mul, mul_comm k 2, pow_mul, norm_zeta, ← Real.rpow_natCast,
    ← Real.rpow_mul (Nat.cast_nonneg q)]
  congr 1; ring

theorem comm_z (k : ℕ) (z : Ql p) (y : Matrix (Fin 2) (Fin 2) (Ql p)) :
    symMat k y * (z ^ k • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) (Ql p))) =
      (z ^ k • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) (Ql p))) * symMat k y := by
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]

theorem fac_nz (hC : CommutingGradingShift) (hSC : SymPowerMonodromyPure) (ι : Ql p ≃+* ℂ) {q : ℕ} (hq : 1 < q) (k : ℕ) (w : ℤ)
    {yφ yτ : Matrix (Fin 2) (Fin 2) (Ql p)} (h0 : yτ ≠ 1) (hn : IsNilpotent (yτ - 1)) (hr : yφ * yτ = yτ ^ q * yφ)
    (hw : ∀ α, yφ.charpoly.IsRoot α → ∃ j : ℤ, |j| ≤ 1 ∧ ‖ι α‖ ^ 2 = (q : ℝ) ^ ((j - w : ℤ) : ℝ)) :
    IsMonodromyPureFintype ι q 0 (symMat k (zeta ι q w • yφ)) (lgT (symMat k yτ)) := by
  rw [symMat_smul]
  have hSym := hSC p ι q k (-(w : ℝ)) yφ yτ hq h0 hn hr (fun α hα => by
      obtain ⟨j, hj, hn⟩ := hw α hα
      refine ⟨j, hj, ?_⟩
      rw [hn]; congr 1; push_cast; ring)
  have := isMonodromyPureFintype_shift ι q _ _ (hC p ι _ q _ _ _ (by exact_mod_cast hq) (comm_z k _ yφ) (upm_zeta_pow_smul_one ι q k w)) hSym
  rwa [show ((k : ℕ) : ℝ) * (-(w : ℝ)) + (k : ℝ) * (w : ℝ) = 0 by ring] at this

theorem fac_one (hC : CommutingGradingShift) (hU : PureWeightMul) (hSU : SymPowerPureWeight₃) (ι : Ql p ≃+* ℂ) {q : ℕ} (hq : 1 < q) (k : ℕ) (w : ℤ)
    {yφ : Matrix (Fin 2) (Fin 2) (Ql p)} (hw : ∀ α, yφ.charpoly.IsRoot α → ‖ι α‖ ^ 2 = (q : ℝ) ^ (-(w : ℝ))) :
    IsMonodromyPureFintype ι q 0 (symMat k (zeta ι q w • yφ)) (lgT (symMat k (1 : Matrix (Fin 2) (Fin 2) (Ql p)))) := by
  rw [PhiModuleTheory.G.SymmetricPowerMatrixProperties.symMat_one, lgT_one, symMat_smul]
  have hS := hSU p ι q k (-(w : ℝ)) yφ hq hw
  have hu := hU p ι _ q _ _ _ _ (by exact_mod_cast hq) (comm_z k (zeta ι q w) yφ) hS (upm_zeta_pow_smul_one ι q k w)
  rw [show (k : ℝ) * (-(w : ℝ)) + (k : ℝ) * (w : ℝ) = 0 by ring] at hu
  have hs : ∀ r, grT ι q (symMat k yφ * ((zeta ι q w) ^ k • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) (Ql p))))
      (r + 0) = grT ι q (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) (Ql p)) r := by
    intro r
    have := hC p ι _ q 0 1 _ (by exact_mod_cast hq) (Commute.one_left _).eq hu r
    rwa [Matrix.one_mul] at this
  have := isMonodromyPureFintype_shift ι q 0 0 hs (isMonodromyPureFintype_one ι (by exact_mod_cast hq))
  rwa [add_zero] at this

theorem tensorSymMatrix_pure_of_components (hC : CommutingGradingShift) (hU : PureWeightMul) (hSC : SymPowerMonodromyPure) (hSU : SymPowerPureWeight₃) (hN : SymPowerUnipotent) (hT : TensorProductPure) : GenericityFromMonodromy.TmN := by
  intro p _ ι q s k w yφ yτ hq hy
  have hdet : ∀ t, (yφ t).det ≠ 0 := fun t => det_ne ι hq fun α hα => by
    obtain ⟨j, -, hj, -⟩ := (hy t).2.2 α hα
    exact ⟨_, hj⟩
  refine blk_ind hT hN ι hq s k _ yτ (fun t => unit_smul (zeta_ne ι hq _) (hdet t)) (fun t => (hy t).1)
    (fun t => by rw [Matrix.smul_mul, (hy t).2.1, Matrix.mul_smul]) (fun t => ?_)
  by_cases h0 : yτ t = 1
  · rw [h0]
    exact fac_one hC hU hSU ι hq (k t) (w t) fun α hα => by
      obtain ⟨j, -, hj, hj0⟩ := (hy t).2.2 α hα
      rw [hj, hj0 h0]; congr 1; push_cast; ring
  · exact fac_nz hC hSC ι hq (k t) (w t) h0 (hy t).1 (hy t).2.1 fun α hα => by
      obtain ⟨j, hj1, hj, -⟩ := (hy t).2.2 α hα
      exact ⟨j, hj1, hj⟩

end TameMonodromyAssembly
end DeRhamReciprocity.N
end
end
section

namespace DeRhamReciprocity.N
namespace GenericityFromMonodromy

theorem tensorSymMatrix_pure_of_tensorProductPure (hT : TensorProductPure) : TmN :=
  TameMonodromyAssembly.tensorSymMatrix_pure_of_components DeRhamReciprocity.F.GaloisPurity.commutingGradingShift_holds DeRhamReciprocity.F.GaloisPurity.pureWeightMul_holds DeRhamReciprocity.F.GaloisPurity.symPowerMonodromyPure_holds
    DeRhamReciprocity.F.GaloisPurity.symPowerPureWeight_holds DeRhamReciprocity.F.GaloisPurity.symPowerUnipotent_holds hT

end GenericityFromMonodromy
end DeRhamReciprocity.N

end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.N
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F
open RegularReciprocity (W0)

namespace InducedPairSetup

structure CrystallineInductionData (p n : ℕ) [Fact p.Prime] (D : CrystallineFrameParameters p) where
  L₁ : Fld
  σ₁ : Fin D.c → G
  L₂ : Fld
  σ₂ : Fin D.c → G
  d : ℕ
  X₀ : Rep d (Ol p)
  u₀ : ℤ
  ν₀ : HodgeTateWeightFamily p
  κ₁ : ℤ
  m : ℕ
  A : Rep m (Ol p)
  νA : HodgeTateWeightFamily p
  κ₂ : ℤ
  Yp : Fld
  Mr : Fld
  eZ : Fin (n * d) ≃ ∀ t, Fin (kb n D.s t + 1)
  eN : Fin (D.c * (n * d)) ≃ Fin D.c × Fin (n * d)
  ρ₀ : Rep (D.c * (n * d)) (Ol p)
  Z₀ : Rep (n * d) (Ol p)
  B₀ : Rep (D.c * (n * d)) (Ol p)

variable {p n : ℕ} [Fact p.Prime] {D : CrystallineFrameParameters p}

def xTw (Q : CrystallineInductionData p n D) (k : ℕ) : Rep Q.d (Ol p) := TensorProductLifting.tw Q.X₀ (D.φ k)
def nuTw (Q : CrystallineInductionData p n D) (k : ℕ) : HodgeTateWeightFamily p := fun j => (Q.ν₀ j).map (· + (k * D.t : ℤ) * D.b j)
def muRho (μ : HodgeTateWeightFamily p) (Q : CrystallineInductionData p n D) (k : ℕ) : HodgeTateWeightFamily p := inducedWeights Q.σ₂ fun j => multisetSumset (μ j) (nuTw Q k j)
def muZ (Q : CrystallineInductionData p n D) (k : ℕ) : HodgeTateWeightFamily p :=
  symPowerProductWeights₂ (fun j => (k * D.t : ℤ) * D.b j) (fun t _ => D.ab t) (fun t _ => D.bb t) (kb n D.s)
def crystallineBlockWeights (Q : CrystallineInductionData p n D) (k : ℕ) : HodgeTateWeightFamily p := inducedWeights Q.σ₂ (muZ Q k)
def crystallineExponentSum (n : ℕ) (D : CrystallineFrameParameters p) : ℤ := ∑ t, (kb n D.s t : ℤ)
def UntwistedWeightBound (μ : HodgeTateWeightFamily p) (Q : CrystallineInductionData p n D) (C : ℤ) : Prop := 0 ≤ C ∧ ∀ j : Qb →+* Ql p,
  (∀ x ∈ multisetSumset (μ j) (Q.ν₀ j), |x| ≤ C) ∧ (∀ x ∈ muZ Q 0 j, |x| ≤ C) ∧ ∀ x ∈ Q.νA j, |x| ≤ C

structure CrystallineInductionFacts (ι : Ql p ≃+* ℂ) (K Y Y' : Fld) (μ : HodgeTateWeightFamily p) (r : Rep n (Ol p)) (L M : Fld) [NumberField M]
    (σ : Fin D.c → G) (κ : ℤ) {J : Type} {e : J → ℕ} (τ : ∀ l, Rep (e l) (Ol p)) (Q : CrystallineInductionData p n D)
    [NumberField (M ⊔ Q.L₁ : Fld)] [NumberField Q.L₂] [NumberField (M ⊔ Q.L₂ : Fld)] : Prop where
  inn : In
  fu : FrUp
  hr : IrreducibleRepHypotheses K Y μ r
  fr : Frame ι K Y r D L M σ
  av : IsAvoidField L Y'
  ht : ∀ l, IsRep (Gal M) (τ l) ∧ AutomorphyLifting.UnrAe M (τ l)
  e₁ : Ext L Q.L₁ Y'
  s₁ : ∀ i, (σ i)⁻¹ * Q.σ₁ i ∈ Gal M
  fr₁ : Frame ι K Y r D Q.L₁ (M ⊔ Q.L₁) Q.σ₁
  dX : Q.d = ∏ t, (kw D.s t + 1)
  xp : PolarisedFactorWithMonodromy ι (M ⊔ Q.L₁) Q.X₀ Q.u₀ Q.ν₀ (wz D.Uw (kw D.s)) Q.κ₁ τ
  repX : IsRep (Gal (M ⊔ Q.L₁)) Q.X₀
  rX : DworkFamily.IsRegularHodgeTate Q.d Q.ν₀
  freeR : TensorPreservesIrreducible (M ⊔ Q.L₁) Q.X₀ r
  κ₁ : κ ≤ Q.κ₁ ∧ ∀ j, ∀ x ∈ μ j, ∀ y ∈ μ j, |x - y| ≤ Q.κ₁
  ρ₀ : IsInducedInBasis Q.L₁ (M ⊔ Q.L₁) Q.σ₁ Q.eN (tn r Q.X₀) Q.ρ₀ ∧ IsRep (Gal Q.L₁) Q.ρ₀
  Z₀ : IsPrd (Gal (M ⊔ Q.L₁)) (D.φ 0) D.Yb (kb n D.s) Q.eZ Q.Z₀ ∧ IsRep (Gal (M ⊔ Q.L₁)) Q.Z₀
  B₀ : IsInducedInBasis Q.L₁ (M ⊔ Q.L₁) Q.σ₁ Q.eN Q.Z₀ Q.B₀ ∧ IsRep (Gal Q.L₁) Q.B₀
  mr : IsAvoidField Q.L₁ Q.Mr ∧ ∀ g ∈ Gal Q.Mr, red Q.ρ₀ g = 1 ∧ red Q.B₀ g = 1
  e₂ : Ext L Q.L₂ Y'
  le₂ : Q.L₁ ≤ Q.L₂
  fd₂ : FiniteDimensional ℚ Q.L₂
  s₂ : ∀ i, (Q.σ₁ i)⁻¹ * Q.σ₂ i ∈ Gal (M ⊔ Q.L₁)
  fr₂ : Frame ι K Y r D Q.L₂ (M ⊔ Q.L₂) Q.σ₂
  mb : 2 * (D.c * (n * Q.d)) + 1 < Q.m ∧ n * Q.d + 1 < Q.m ∧ Q.d + 1 < Q.m ∧ ∀ l, e l * Q.d + 1 < Q.m
  sd : ∃ α : Cusp Q.L₂ (Fin Q.m), IsInitialAutomorphicRep True Q.L₂ ι (AutomorphyLifting.E.hf (D.c * (n * Q.d) * Q.m) - crystallineExponentSum n D) Q.νA Q.A α
  gA : Gap Q.κ₂ Q.νA
  rA : ∀ j, (Q.νA j).Nodup
  κ₂ : ∀ j, (∀ x ∈ Q.ν₀ j, ∀ y ∈ Q.ν₀ j, |x - y| + |κ| < Q.κ₂) ∧
    (∀ x ∈ multisetSumset (μ j) (Q.ν₀ j), ∀ y ∈ multisetSumset (μ j) (Q.ν₀ j), |x - y| + |κ| < Q.κ₂) ∧
    ∀ x ∈ muZ Q 0 j, ∀ y ∈ muZ Q 0 j, |x - y| + |κ| < Q.κ₂
  ab : AbsorbsResidualReps Q.L₁ Q.Mr Q.L₂ Q.A
  yp : IsAvoidField Q.L₂ Q.Yp ∧ Y' ≤ Q.Yp

def CrystallineInducedPair (r : Rep n (Ol p)) (M : Fld) (Q : CrystallineInductionData p n D) (k : ℕ) (ρ : Rep (D.c * (n * Q.d)) (Ol p))
    (Z : Rep (n * Q.d) (Ol p)) (B : Rep (D.c * (n * Q.d)) (Ol p)) : Prop :=
  IsInducedInBasis Q.L₂ (M ⊔ Q.L₂) Q.σ₂ Q.eN (tn r (xTw Q k)) ρ ∧ IsRep (Gal Q.L₂) ρ ∧
  IsPrd (Gal (M ⊔ Q.L₂)) (D.φ k) D.Yb (kb n D.s) Q.eZ Z ∧ IsRep (Gal (M ⊔ Q.L₂)) Z ∧
  IsInducedInBasis Q.L₂ (M ⊔ Q.L₂) Q.σ₂ Q.eN Z B ∧ IsRep (Gal Q.L₂) B

end InducedPairSetup
open InducedPairSetup

def InducedPairFieldsExist : Prop := In → FrUp → CrystallineAuxiliaryInduction → ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y Y' : Fld) (μ : HodgeTateWeightFamily p)
  (r : Rep n (Ol p)) (D : CrystallineFrameParameters p) (L M : Fld) [NumberField M] (σ : Fin D.c → G) (κ : ℤ) (J : Type) [Fintype J] (e : J → ℕ)
  (τ : ∀ l, Rep (e l) (Ol p)), IrreducibleRepHypotheses K Y μ r → Frame ι K Y r D L M σ → IsAvoidField L Y' →
  (∀ l, IsRep (Gal M) (τ l) ∧ AutomorphyLifting.UnrAe M (τ l)) →
  ∃ (Q : CrystallineInductionData p n D) (_ : NumberField (M ⊔ Q.L₁ : Fld)) (_ : NumberField Q.L₂) (_ : NumberField (M ⊔ Q.L₂ : Fld)),
    CrystallineInductionFacts ι K Y Y' μ r L M σ κ τ Q ∧ InducedPairPreparation.UpTo ι K Y r D M Q.L₂ Q.Yp Q.σ₂
def InducedPairWeightsBounded : Prop := ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y Y' : Fld) (μ : HodgeTateWeightFamily p) (r : Rep n (Ol p)) (D : CrystallineFrameParameters p)
  (L M : Fld) [NumberField M] (σ : Fin D.c → G) (κ : ℤ) (J : Type) [Fintype J] (e : J → ℕ) (τ : ∀ l, Rep (e l) (Ol p))
  (Q : CrystallineInductionData p n D) [NumberField (M ⊔ Q.L₁ : Fld)] [NumberField Q.L₂] [NumberField (M ⊔ Q.L₂ : Fld)],
  CrystallineInductionFacts ι K Y Y' μ r L M σ κ τ Q → ∃ C : ℤ, UntwistedWeightBound μ Q C
def CrystallineInducedRep : Prop := ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y Y' : Fld) (μ : HodgeTateWeightFamily p) (r : Rep n (Ol p)) (D : CrystallineFrameParameters p)
  (L M : Fld) [NumberField M] (σ : Fin D.c → G) (κ : ℤ) (J : Type) [Fintype J] (e : J → ℕ) (τ : ∀ l, Rep (e l) (Ol p))
  (Q : CrystallineInductionData p n D) [NumberField (M ⊔ Q.L₁ : Fld)] [NumberField Q.L₂] [NumberField (M ⊔ Q.L₂ : Fld)] (k : ℕ) (C : ℤ),
  CrystallineInductionFacts ι K Y Y' μ r L M σ κ τ Q → UntwistedWeightBound μ Q C → 4 * C < (k * D.t : ℤ) →
  ∃ ρ : Rep (D.c * (n * Q.d)) (Ol p), IsInducedInBasis Q.L₂ (M ⊔ Q.L₂) Q.σ₂ Q.eN (tn r (xTw Q k)) ρ ∧ IsRep (Gal Q.L₂) ρ ∧
    AutomorphyLifting.UnrAe Q.L₂ ρ ∧ IsPotCrystallineWithWeights Q.L₂ (muRho μ Q k) ρ ∧ IsIrreducibleOnCyclotomicTower Q.L₂ ρ ∧ IsRep (Gal (M ⊔ Q.L₂)) (xTw Q k) ∧
    (∃ α : Cusp (M ⊔ Q.L₂ : Fld) (Fin Q.d), Aut (M ⊔ Q.L₂) ι Q.u₀ (nuTw Q k) (xTw Q k) α ∧ IsSphericalOverP p α) ∧
    IsPotCrystallineWithWeights (M ⊔ Q.L₂) (nuTw Q k) (xTw Q k) ∧ IsStronglyCyclotomicIrreducible (M ⊔ Q.L₂) (xTw Q k) ∧ TensorPreservesIrreducible (M ⊔ Q.L₂) (xTw Q k) r ∧
    ∀ l, TensorPreservesIrreducible (M ⊔ Q.L₂) (xTw Q k) (τ l)
def CrystallineInducedBlock : Prop := ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y Y' : Fld) (μ : HodgeTateWeightFamily p) (r : Rep n (Ol p)) (D : CrystallineFrameParameters p)
  (L M : Fld) [NumberField M] (σ : Fin D.c → G) (κ : ℤ) (J : Type) [Fintype J] (e : J → ℕ) (τ : ∀ l, Rep (e l) (Ol p))
  (Q : CrystallineInductionData p n D) [NumberField (M ⊔ Q.L₁ : Fld)] [NumberField Q.L₂] [NumberField (M ⊔ Q.L₂ : Fld)] (k : ℕ) (C : ℤ),
  CrystallineInductionFacts ι K Y Y' μ r L M σ κ τ Q → UntwistedWeightBound μ Q C → 4 * C < (k * D.t : ℤ) →
  ∃ (Z : Rep (n * Q.d) (Ol p)) (B : Rep (D.c * (n * Q.d)) (Ol p)),
    IsPrd (Gal (M ⊔ Q.L₂)) (D.φ k) D.Yb (kb n D.s) Q.eZ Z ∧ IsRep (Gal (M ⊔ Q.L₂)) Z ∧
    IsInducedInBasis Q.L₂ (M ⊔ Q.L₂) Q.σ₂ Q.eN Z B ∧ IsRep (Gal Q.L₂) B ∧ IsPotCrystallineWithWeights (M ⊔ Q.L₂) (muZ Q k) Z ∧
    (∃ π : Cusp Q.L₂ (Fin (D.c * (n * Q.d))), IsAttachedToUnitaryCuspForm False Q.L₂ ι (crystallineExponentSum n D) (crystallineBlockWeights Q k) B π ∧ IsSphericalOverP p π) ∧
    IsPotCrystallineWithWeights Q.L₂ (crystallineBlockWeights Q k) B ∧ RegularElementsDense Q.L₂ B ∧ IsIrreducibleOnCyclotomicTower Q.L₂ B ∧ (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → IsGenericAfterTensoring ι Q.L₂ P B) ∧
    IsPureOverPOpen ι (crystallineExponentSum n D) B
def CrystallineInducedMonodromy : Prop := ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y Y' : Fld) (μ : HodgeTateWeightFamily p) (r : Rep n (Ol p)) (D : CrystallineFrameParameters p)
  (L M : Fld) [NumberField M] (σ : Fin D.c → G) (κ : ℤ) (J : Type) [Fintype J] (e : J → ℕ) (τ : ∀ l, Rep (e l) (Ol p))
  (Q : CrystallineInductionData p n D) [NumberField (M ⊔ Q.L₁ : Fld)] [NumberField Q.L₂] [NumberField (M ⊔ Q.L₂ : Fld)] (k : ℕ) (ρ : Rep (D.c * (n * Q.d)) (Ol p)) (Z : Rep (n * Q.d) (Ol p))
  (B : Rep (D.c * (n * Q.d)) (Ol p)), CrystallineInductionFacts ι K Y Y' μ r L M σ κ τ Q → CrystallineInducedPair r M Q k ρ Z B →
  ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → MonEq Q.L₂ P ρ B
def CrystallineInducedCongruence : Prop := ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y Y' : Fld) (μ : HodgeTateWeightFamily p) (r : Rep n (Ol p)) (D : CrystallineFrameParameters p)
  (L M : Fld) [NumberField M] (σ : Fin D.c → G) (κ : ℤ) (J : Type) [Fintype J] (e : J → ℕ) (τ : ∀ l, Rep (e l) (Ol p))
  (Q : CrystallineInductionData p n D) [NumberField (M ⊔ Q.L₁ : Fld)] [NumberField Q.L₂] [NumberField (M ⊔ Q.L₂ : Fld)] (k : ℕ) (ρ : Rep (D.c * (n * Q.d)) (Ol p)) (Z : Rep (n * Q.d) (Ol p))
  (B : Rep (D.c * (n * Q.d)) (Ol p)), CrystallineInductionFacts ι K Y Y' μ r L M σ κ τ Q → CrystallineInducedPair r M Q k ρ Z B →
  Cong Q.L₂ (tn ρ Q.A) (tn B Q.A)
def CrystallineInducedWeights : Prop := ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y Y' : Fld) (μ : HodgeTateWeightFamily p) (r : Rep n (Ol p)) (D : CrystallineFrameParameters p)
  (L M : Fld) [NumberField M] (σ : Fin D.c → G) (κ : ℤ) (J : Type) [Fintype J] (e : J → ℕ) (τ : ∀ l, Rep (e l) (Ol p))
  (Q : CrystallineInductionData p n D) [NumberField (M ⊔ Q.L₁ : Fld)] [NumberField Q.L₂] [NumberField (M ⊔ Q.L₂ : Fld)] (k : ℕ) (C : ℤ),
  CrystallineInductionFacts ι K Y Y' μ r L M σ κ τ Q → UntwistedWeightBound μ Q C → 4 * C < (k * D.t : ℤ) →
  1 < D.c * (n * Q.d) ∧ (∀ j, (muRho μ Q k j).card = D.c * (n * Q.d)) ∧
  (∀ j, (multisetSumset (muRho μ Q k j) (Q.νA j)).Nodup ∧ (multisetSumset (crystallineBlockWeights Q k j) (Q.νA j)).Nodup) ∧
  (∀ j, (multisetSumset (nuTw Q k j) (Q.νA j)).Nodup) ∧ Gap κ fun j => multisetSumset (nuTw Q k j) (Q.νA j)
def InducedPairBreak : Prop := ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y Y' : Fld) (μ : HodgeTateWeightFamily p) (r : Rep n (Ol p)) (D : CrystallineFrameParameters p)
  (L M : Fld) [NumberField M] (σ : Fin D.c → G) (κ : ℤ) (J : Type) [Fintype J] (e : J → ℕ) (τ : ∀ l, Rep (e l) (Ol p))
  (Q : CrystallineInductionData p n D) [NumberField (M ⊔ Q.L₁ : Fld)] [NumberField Q.L₂] [NumberField (M ⊔ Q.L₂ : Fld)] (k : ℕ) (C : ℤ) (ρ : Rep (D.c * (n * Q.d)) (Ol p)) (Z : Rep (n * Q.d) (Ol p))
  (B : Rep (D.c * (n * Q.d)) (Ol p)), CrystallineInductionFacts ι K Y Y' μ r L M σ κ τ Q → UntwistedWeightBound μ Q C → 4 * C < (k * D.t : ℤ) →
  CrystallineInducedPair r M Q k ρ Z B → IsRep (Gal (M ⊔ Q.L₂)) (xTw Q k) → IsPotCrystallineWithWeights (M ⊔ Q.L₂) (nuTw Q k) (xTw Q k) →
  IsPotCrystallineWithWeights (M ⊔ Q.L₂) (muZ Q k) Z → IsBreakFreeDiagonalisable (tn ρ Q.A) ∧ IsBreakFreeDiagonalisable (tn B Q.A)

end DeRhamReciprocity.N
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.N
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F
open RegularReciprocity (W0)

namespace InducedPairAssembly
open InducedPairSetup

theorem k_big {C : ℤ} {t : ℕ} (ht : 0 < t) : 4 * C < ((((4 * C).toNat + 1 : ℕ) * t : ℕ) : ℤ) := by
  have h1 : 4 * C ≤ ((4 * C).toNat : ℤ) := Int.self_le_toNat _
  have h2 : (1 : ℤ) ≤ t := by exact_mod_cast ht
  push_cast
  nlinarith

theorem oneFillerPreparation_of (hf : InducedPairFieldsExist) (hb : InducedPairWeightsBounded) (hR : CrystallineInducedRep) (hB : CrystallineInducedBlock) (hm : CrystallineInducedMonodromy) (hc : CrystallineInducedCongruence) (hw : CrystallineInducedWeights) (hk : InducedPairBreak) :
    InducedPairPreparation.OneFillerPreparation := by
  intro hin fu xl p n _ ι K Y Y' μ r D L M _ σ κ J _ e τ hr fr av ht
  obtain ⟨Q, _, _, _, S, up⟩ := hf hin fu xl p n ι K Y Y' μ r D L M σ κ J e τ hr fr av ht
  obtain ⟨C, hC⟩ := hb p n ι K Y Y' μ r D L M σ κ J e τ Q S
  have kb' := k_big (C := C) S.fr₂.chf.pos
  set k := (4 * C).toNat + 1 with hkdef
  have hk4 : 4 * C < (k * D.t : ℤ) := by exact_mod_cast kb'
  obtain ⟨ρ, hi, hrep, hunr, hpcr, hirr, hrX, haX, hpX, hsX, hfr, hfX⟩ := hR p n ι K Y Y' μ r D L M σ κ J e τ Q k C S hC hk4
  obtain ⟨Z, B, hZ, hZr, hBi, hBr, hpZ, haB, hpB, hreg, hirB, hgn, hpur⟩ := hB p n ι K Y Y' μ r D L M σ κ J e τ Q k C S hC hk4
  have pr : CrystallineInducedPair r M Q k ρ Z B := ⟨hi, hrep, hZ, hZr, hBi, hBr⟩
  have mo := hm p n ι K Y Y' μ r D L M σ κ J e τ Q k ρ Z B S pr
  have co := hc p n ι K Y Y' μ r D L M σ κ J e τ Q k ρ Z B S pr
  obtain ⟨n1, card, nod, nodup_weights_tensor, gap⟩ := hw p n ι K Y Y' μ r D L M σ κ J e τ Q k C S hC hk4
  obtain ⟨brk, noBreak_tensor⟩ := hk p n ι K Y Y' μ r D L M σ κ J e τ Q k C ρ Z B S hC hk4 pr hrX hpX hpZ
  let P : InducedPairPreparation.InducedTensorData₂ p n D.c := ⟨D.c * (n * Q.d), Q.m, Q.d, ρ, B, Q.A, xTw Q k, Q.eN, muRho μ Q k, crystallineBlockWeights Q k,
    Q.νA, nuTw Q k, crystallineExponentSum n D, Q.u₀, Q.Yp⟩
  refine ⟨Q.L₂, inferInstance, inferInstance, Q.σ₂, P, S.e₂, fun i => ?_, S.fr₂, ?_, up⟩
  · have h := mul_mem (S.s₁ i) (CharactersWithLocalConditions.Gal_anti le_sup_left (S.s₂ i))
    simpa [mul_assoc] using h
  · exact {
      n1 := n1, m2 := S.mb.1, mr := S.mb.2.1, mτ := S.mb.2.2.2, av := S.yp.1, yle := S.yp.2, rep := hrep, unr := hunr,
      pcr := hpcr, card := card, autB := haB, potCrystalline_B := hpB,
      span := hin.spanD p _ Q.L₂ ρ B S.fd₂ hrep hBr hreg hirr hirB,
      mon := fun P' h1 h2 => ⟨mo P' h1 h2, hgn P' h1 h2⟩, sd := S.sd, cong := co, nod := nod, isBreakFreeDiagonalisable₂ := brk,
      noBreak_tensor := noBreak_tensor, repX := hrX, ind := hi, wρ := rfl, autX := haX, potCrystalline_X := hpX, strX := hsX, freeXr := hfr,
      freeX := hfX, nodup_weights_tensor := nodup_weights_tensor, gap := gap, secondBlockPure := hpur }

end InducedPairAssembly
end DeRhamReciprocity.N
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.N
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F
open RegularReciprocity (W0)

namespace MultisetSumMembership

theorem mem_sumset_iff {s t : Multiset ℤ} {x : ℤ} : x ∈ multisetSumset s t ↔ ∃ a ∈ s, ∃ b ∈ t, x = a + b := by
  unfold multisetSumset
  simp only [Multiset.mem_bind, Multiset.mem_map]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩

theorem card_sumset (s t : Multiset ℤ) : (multisetSumset s t).card = s.card * t.card := by
  unfold multisetSumset
  rw [Multiset.card_bind]
  simp [Multiset.map_const', Multiset.sum_replicate]

theorem nodup_sumset_of_injective {s t : Multiset ℤ} (hs : s.Nodup) (ht : t.Nodup)
    (h : ∀ a ∈ s, ∀ a' ∈ s, ∀ b ∈ t, ∀ b' ∈ t, a + b = a' + b' → a = a') : (multisetSumset s t).Nodup := by
  unfold multisetSumset
  rw [Multiset.nodup_bind]
  refine ⟨fun a _ => ht.map (add_right_injective a), ?_⟩
  refine hs.pairwise fun a ha a' ha' hne => ?_
  show Disjoint _ _
  rw [Multiset.disjoint_left]
  intro x hx hx'
  obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hx
  obtain ⟨b', hb', he⟩ := Multiset.mem_map.1 hx'
  exact hne (h a ha a' ha' b hb b' hb' he.symm)

theorem nodup_finset_sum_of_disjoint {ι : Type} [DecidableEq ι] (S : Finset ι) (f : ι → Multiset ℤ) (h1 : ∀ i, (f i).Nodup)
    (h2 : ∀ i i', i ≠ i' → ∀ x ∈ f i, x ∉ f i') : (∑ i ∈ S, f i).Nodup := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Multiset.nodup_add]
    refine ⟨h1 a, ih, ?_⟩
    rw [Multiset.disjoint_left]
    intro x hx hx'
    obtain ⟨i, hi, hxi⟩ := Multiset.mem_sum.1 hx'
    exact h2 a i (fun e => ha (e ▸ hi)) x hx hxi

theorem mem_finset_sum_multiset {ι : Type} (S : Finset ι) (f : ι → Multiset ℤ) {x : ℤ} : x ∈ ∑ i ∈ S, f i ↔ ∃ i ∈ S, x ∈ f i :=
  Multiset.mem_sum

theorem multiset_card_finset_sum {ι : Type} (S : Finset ι) (f : ι → Multiset ℤ) : (∑ i ∈ S, f i).card = ∑ i ∈ S, (f i).card :=
  by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.card_add, ih]

end MultisetSumMembership
end DeRhamReciprocity.N
end
end

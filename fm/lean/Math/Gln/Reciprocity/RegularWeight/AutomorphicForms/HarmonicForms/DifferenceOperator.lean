import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.GroupCohomology.PolynomialResolution
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.Defs
section
noncomputable section
namespace AutomorphicCohomology
namespace PolynomialDifferenceOperator
open Polynomial
variable {A : Type} [CommRing A]
def sh : A[X] →ₐ[A] A[X] := Polynomial.aeval (X - 1)
def dif : A[X] →ₗ[A] A[X] := (sh (A := A)).toLinearMap - LinearMap.id
theorem dif_apply (P : A[X]) : dif P = sh P - P := rfl
theorem sh_eq_comp (P : A[X]) : sh P = P.comp (X - 1) := by
  simp [sh, Polynomial.comp, Polynomial.aeval_def, Polynomial.algebraMap_eq]
theorem expand (k : ℕ) : dif (X ^ (k + 1) : A[X]) = (-((k : A) + 1)) • (X ^ k : A[X]) +
    ∑ m ∈ Finset.range k, (((-1) ^ (k + 1 - m) * ((k + 1).choose m : A)) : A) • (X ^ m : A[X]) := by
  rw [dif_apply, sh, map_pow, Polynomial.aeval_X, sub_eq_add_neg (X : A[X]) 1, add_pow,
    Finset.sum_range_succ, Finset.sum_range_succ]
  simp only [Nat.choose_self, Nat.sub_self, pow_zero, mul_one, Nat.cast_one, Nat.choose_succ_self_right,
    Nat.add_sub_cancel_left, pow_one, Nat.cast_add, Polynomial.smul_eq_C_mul, map_mul, map_pow, map_neg, map_one,
    map_add, map_natCast]
  rw [add_sub_cancel_right, add_comm]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun m _ => ?_
    ring
theorem pow_mem (inv : ℕ → A) (hinv : ∀ k : ℕ, ((k : A) + 1) * inv k = 1) (k : ℕ) :
    (X ^ k : A[X]) ∈ LinearMap.range (dif (A := A)) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have h1 : dif (X ^ (k + 1) : A[X]) ∈ LinearMap.range (dif (A := A)) := ⟨_, rfl⟩
    rw [expand] at h1
    have h2 : ∑ m ∈ Finset.range k, (((-1) ^ (k + 1 - m) * ((k + 1).choose m : A)) : A) • (X ^ m : A[X]) ∈
        LinearMap.range (dif (A := A)) :=
      Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ _ (ih m (Finset.mem_range.mp hm))
    have h3 := (Submodule.add_mem_iff_left _ h2).mp h1
    have h4 := Submodule.smul_mem _ (-(inv k)) h3
    rwa [smul_smul, neg_mul_neg, mul_comm, hinv, one_smul] at h4
theorem dif_surj (inv : ℕ → A) (hinv : ∀ k : ℕ, ((k : A) + 1) * inv k = 1) (P : A[X]) : ∃ Q, sh Q - Q = P := by
  have : P ∈ LinearMap.range (dif (A := A)) := by
    induction P using Polynomial.induction_on' with
    | add p q hp hq => exact Submodule.add_mem _ hp hq
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.smul_eq_C_mul]
      exact Submodule.smul_mem _ _ (pow_mem inv hinv n)
  exact this
theorem ker_const [IsDomain A] [CharZero A] (P : A[X]) (h : sh P = P) : P = C (P.coeff 0) := by
  have hQ : ∀ a, (P - C (P.coeff 0)).eval (a - 1) = (P - C (P.coeff 0)).eval a := by
    intro a
    have := congrArg (Polynomial.eval a) h
    rw [sh_eq_comp, Polynomial.eval_comp] at this
    simpa using this
  have h0 : ∀ n : ℕ, (P - C (P.coeff 0)).eval (-(n : A)) = 0 := by
    intro n
    induction n with
    | zero => simp [Polynomial.coeff_zero_eq_eval_zero]
    | succ n ih =>
      have h1 := hQ (-(n : A))
      rw [ih] at h1
      have e : -((n + 1 : ℕ) : A) = -(n : A) - 1 := by push_cast; ring
      rw [e, h1]
  have hz : P - C (P.coeff 0) = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot _ ?_
    refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => -(n : A)) ?_ h0
    exact neg_injective.comp Nat.cast_injective
  exact sub_eq_zero.mp hz
end PolynomialDifferenceOperator
end AutomorphicCohomology
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace PolynomialTranslationAction
open MvPolynomial AutomorphicCohomology.LatticeIsomorphismStatements AutomorphicCohomology.IntegerLatticeInduction AutomorphicCohomology.PolynomialDifferenceOperator
theorem polyTranslation_X {κ : Type} (n : Multiplicative (κ → ℤ)) (i : κ) :
    translatePolynomial n (X i) = X i - C ((Multiplicative.toAdd n i : ℤ) : ℂ) := by simp [translatePolynomial]
theorem polyTranslation_C {κ : Type} (n : Multiplicative (κ → ℤ)) (c : ℂ) : translatePolynomial n (C c) = C c := by simp [translatePolynomial]
theorem translation_algHom_one {κ : Type} : translatePolynomial (1 : Multiplicative (κ → ℤ)) = AlgHom.id ℂ _ := by
  apply MvPolynomial.algHom_ext
  intro i
  simp [polyTranslation_X]
theorem translation_algHom_mul {κ : Type} (m n : Multiplicative (κ → ℤ)) : translatePolynomial (m * n) = (translatePolynomial m).comp (translatePolynomial n) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgHom.comp_apply, polyTranslation_X, map_sub, polyTranslation_C, toAdd_mul, Pi.add_apply, Int.cast_add, map_add]
  ring
def rep (κ E : Type) : Representation ℂ (Multiplicative (κ → ℤ)) (E → MvPolynomial κ ℂ) where
  toFun n := { toFun := fun φ e => translatePolynomial n (φ e)
               map_add' := fun φ ψ => funext fun e => map_add _ _ _
               map_smul' := fun c φ => funext fun e => by simp }
  map_one' := LinearMap.ext fun φ => funext fun e => by simp [translation_algHom_one]
  map_mul' m n := LinearMap.ext fun φ => funext fun e => by simp [translation_algHom_mul]
def translationReindexEquiv {κ μ : Type} (σ : κ ≃ μ) : Multiplicative (κ → ℤ) ≃* Multiplicative (μ → ℤ) where
  toFun n := Multiplicative.ofAdd fun i => Multiplicative.toAdd n (σ.symm i)
  invFun m := Multiplicative.ofAdd fun k => Multiplicative.toAdd m (σ k)
  left_inv n := by simp
  right_inv m := by simp
  map_mul' m n := rfl
theorem rename_trf_eq_trf_renE {κ μ : Type} (σ : κ ≃ μ) (n : Multiplicative (κ → ℤ)) (p : MvPolynomial κ ℂ) :
    rename σ (translatePolynomial n p) = translatePolynomial (translationReindexEquiv σ n) (rename σ p) := by
  have : (rename σ).comp (translatePolynomial n) = (translatePolynomial (translationReindexEquiv σ n)).comp (rename (R := ℂ) σ) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [polyTranslation_X, translationReindexEquiv]
  exact DFunLike.congr_fun this p
def cut (r : ℕ) : MvPolynomial (Fin (r + 1)) ℂ ≃ₐ[ℂ] Polynomial (MvPolynomial (Fin r) ℂ) :=
  (renameEquiv ℂ finSuccEquivLast).trans (optionEquivLeft ℂ (Fin r))
theorem cut_cast (r : ℕ) (i : Fin r) : cut r (X i.castSucc) = Polynomial.C (X i) := by
  simp [cut, optionEquivLeft_X_some]
theorem cut_last (r : ℕ) : cut r (X (Fin.last r)) = Polynomial.X := by
  simp [cut, optionEquivLeft_X_none]
def inc (r : ℕ) : MvPolynomial (Fin r) ℂ →ₐ[ℂ] MvPolynomial (Fin (r + 1)) ℂ := rename Fin.castSucc
theorem inc_inj (r : ℕ) : Function.Injective (inc r) := rename_injective _ (Fin.castSucc_injective r)
theorem cut_inc (r : ℕ) (a : MvPolynomial (Fin r) ℂ) : cut r (inc r a) = Polynomial.C a := by
  have : (cut r).toAlgHom.comp (inc r) = Polynomial.CAlgHom := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [inc, cut_cast]
  exact DFunLike.congr_fun this a
abbrev lastFactorGenerator (r : ℕ) : Multiplicative (Fin (r + 1) → ℤ) := eIso r (1, Multiplicative.ofAdd 1)
theorem eIso_cast (r : ℕ) (x) (i : Fin r) : Multiplicative.toAdd (eIso r x) i.castSucc = Multiplicative.toAdd x.1 i :=
  Fin.snoc_castSucc (α := fun _ => ℤ) _ _ _
theorem eIso_last (r : ℕ) (x) : Multiplicative.toAdd (eIso r x) (Fin.last r) = Multiplicative.toAdd x.2 :=
  Fin.snoc_last (α := fun _ => ℤ) _ _
theorem cut_trf_lastN (r : ℕ) (p : MvPolynomial (Fin (r + 1)) ℂ) : cut r (translatePolynomial (lastFactorGenerator r) p) = sh (cut r p) := by
  have : (cut r).toAlgHom.comp (translatePolynomial (lastFactorGenerator r)) =
      ((sh (A := MvPolynomial (Fin r) ℂ)).restrictScalars ℂ).comp (cut r).toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp [polyTranslation_X, eIso_last, cut_last, sh, map_sub]
    · simp [polyTranslation_X, eIso_cast, cut_cast, sh]
  exact DFunLike.congr_fun this p
theorem trf_eIso_inc (r : ℕ) (g : Multiplicative (Fin r → ℤ)) (a : MvPolynomial (Fin r) ℂ) :
    translatePolynomial (eIso r (g, 1)) (inc r a) = inc r (translatePolynomial g a) := by
  have : (translatePolynomial (eIso r (g, 1))).comp (inc r) = (inc r).comp (translatePolynomial g) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [inc, polyTranslation_X, eIso_cast]
  exact DFunLike.congr_fun this a
theorem fix_iff (r : ℕ) (p : MvPolynomial (Fin (r + 1)) ℂ) : translatePolynomial (lastFactorGenerator r) p = p ↔ ∃ a, inc r a = p := by
  constructor
  · intro h
    have h1 : sh (cut r p) = cut r p := by rw [← cut_trf_lastN, h]
    refine ⟨(cut r p).coeff 0, (cut r).injective ?_⟩
    rw [cut_inc]
    exact (ker_const _ h1).symm
  · rintro ⟨a, rfl⟩
    apply (cut r).injective
    rw [cut_trf_lastN, cut_inc]
    simp [sh]
theorem last_surj (r : ℕ) (p : MvPolynomial (Fin (r + 1)) ℂ) : ∃ q, translatePolynomial (lastFactorGenerator r) q - q = p := by
  obtain ⟨Q, hQ⟩ := dif_surj (A := MvPolynomial (Fin r) ℂ) (fun k => C (((k : ℂ) + 1)⁻¹)) (fun k => by
    have e : ((k : MvPolynomial (Fin r) ℂ) + 1) = C ((k : ℂ) + 1) := by simp
    rw [e, ← C_mul, mul_inv_cancel₀ (by exact_mod_cast Nat.succ_ne_zero k), C_1]) (cut r p)
  refine ⟨(cut r).symm Q, (cut r).injective ?_⟩
  rw [map_sub, cut_trf_lastN, AlgEquiv.apply_symm_apply, hQ]
end PolynomialTranslationAction
namespace PolynomialTranslationRep
open MvPolynomial AutomorphicCohomology.LatticeIsomorphismStatements AutomorphicCohomology.IntegerLatticeInduction AutomorphicCohomology.PolynomialDifferenceOperator AutomorphicCohomology.PolynomialTranslationAction
theorem zRep_holds : TranslationRepExists := fun κ E _ _ => ⟨rep κ E, fun n φ e => rfl⟩
theorem latticeVariableRenaming_holds : LatticeVariableRenaming := by
  intro κ E _ _ ρ ρ' h h'
  refine ⟨translationReindexEquiv (Fintype.equivFin κ), LinearEquiv.piCongrRight fun _ : E => (renameEquiv ℂ (Fintype.equivFin κ)).toLinearEquiv, ?_⟩
  intro n x
  funext e
  rw [h']
  simp [h, rename_trf_eq_trf_renE]
theorem zLast_holds : FinalTranslationSurjective := by
  intro r E _ ρ ρr h hr
  have hk : ∀ x, x ∈ LinearMap.ker (ρ (lastFactorGenerator r) - (1 : Module.End ℂ (E → MvPolynomial (Fin (r + 1)) ℂ))) ↔
      ∀ e, translatePolynomial (lastFactorGenerator r) (x e) = x e := by
    intro x
    rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero]
    exact ⟨fun hx e => by rw [← h, hx], fun hx => funext fun e => by rw [h, hx]⟩
  refine ⟨fun y => ?_, fun hinv => ?_⟩
  · choose q hq using fun e => last_surj r (y e)
    refine ⟨q, funext fun e => ?_⟩
    rw [LinearMap.sub_apply, Module.End.one_apply, Pi.sub_apply, h, hq]
  · let ψ' : (E → MvPolynomial (Fin r) ℂ) →ₗ[ℂ]
        LinearMap.ker (ρ (lastFactorGenerator r) - (1 : Module.End ℂ (E → MvPolynomial (Fin (r + 1)) ℂ))) :=
      LinearMap.codRestrict _ ((inc r).toLinearMap.compLeft E)
        (fun y => (hk _).2 fun e => (fix_iff r _).2 ⟨y e, rfl⟩)
    have hinj : Function.Injective ψ' := fun y y' hy => funext fun e =>
      inc_inj r (congrFun (congrArg Subtype.val hy) e)
    have hsur : Function.Surjective ψ' := by
      rintro ⟨x, hx⟩
      choose a ha using fun e => (fix_iff r (x e)).1 ((hk x).1 hx e)
      exact ⟨a, Subtype.ext (funext ha)⟩
    refine ⟨(LinearEquiv.ofBijective ψ' ⟨hinj, hsur⟩).symm, fun n x => ?_⟩
    obtain ⟨y, rfl⟩ := hsur x
    rw [LinearEquiv.symm_apply_eq]
    have e1 : (LinearEquiv.ofBijective ψ' ⟨hinj, hsur⟩).symm (ψ' y) = y :=
      (LinearEquiv.symm_apply_eq _).2 rfl
    rw [e1]
    refine Subtype.ext (funext fun e => ?_)
    show ρ (eIso r (n, 1)) (fun e => inc r (y e)) e = inc r (ρr n y e)
    rw [h, trf_eIso_inc, hr]
end PolynomialTranslationRep
end AutomorphicCohomology
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace RenameVariablesLattice
variable {κ δ : Type} [Fintype κ] [LinearOrder κ] [Fintype δ] [DecidableEq δ]
def rv (y : κ → ℝ) : MvPolynomial κ ℂ →+* ℂ := MvPolynomial.eval fun i => ((y i : ℝ) : ℂ)
theorem rv_X_eq_ofReal (y : κ → ℝ) (i : κ) : rv y (MvPolynomial.X i) = ((y i : ℝ) : ℂ) := MvPolynomial.eval_X _
theorem rv_C_eq_self (y : κ → ℝ) (c : ℂ) : rv y (MvPolynomial.C c) = c := MvPolynomial.eval_C _
theorem realEval_smul (y : κ → ℝ) (c : ℂ) (P : MvPolynomial κ ℂ) : rv y (c • P) = c * rv y P := by
  rw [MvPolynomial.smul_eq_C_mul, map_mul, rv_C_eq_self]
theorem eq_of_realEval_eq {P Q : MvPolynomial κ ℂ} (h : ∀ y, rv y P = rv y Q) : P = Q := by
  refine MvPolynomial.funext_set (fun _ => Set.range Complex.ofReal)
    (fun _ => Set.infinite_range_of_injective Complex.ofReal_injective) ?_
  intro x hx
  have h' : ∀ i, ∃ r : ℝ, (r : ℂ) = x i := fun i => hx i (Set.mem_univ i)
  choose y hy using h'
  have e : (fun i => ((y i : ℝ) : ℂ)) = x := funext hy
  have := h y
  simpa only [rv, e] using this
theorem rv_aeval_of_rv_eq (f : κ → MvPolynomial κ ℂ) (y y' : κ → ℝ) (h : ∀ i, rv y (f i) = ((y' i : ℝ) : ℂ))
    (P : MvPolynomial κ ℂ) : rv y (MvPolynomial.aeval f P) = rv y' P := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [MvPolynomial.aeval_C, rv_C_eq_self]; exact rv_C_eq_self y c
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, map_mul, hp, MvPolynomial.aeval_X, h, rv_X_eq_ofReal]
def lin (C : Matrix κ κ ℝ) : MvPolynomial κ ℂ →ₐ[ℂ] MvPolynomial κ ℂ :=
  MvPolynomial.aeval fun i => ∑ l, ((C i l : ℝ) : ℂ) • MvPolynomial.X l
theorem rv_lin_eq_rv_mulVec (C : Matrix κ κ ℝ) (y : κ → ℝ) (P : MvPolynomial κ ℂ) : rv y (lin C P) = rv (C.mulVec y) P := by
  refine rv_aeval_of_rv_eq _ _ _ (fun i => ?_) P
  simp only [map_sum, realEval_smul, rv_X_eq_ofReal, Matrix.mulVec, dotProduct]
  push_cast
  rfl
theorem rv_aff_eq_rv_mulVec_sub (A : Matrix κ κ ℝ) (v y : κ → ℝ) (P : MvPolynomial κ ℂ) :
    rv y (PolynomialFormStatements.aff A v P) = rv (A.mulVec (y - v)) P := by
  refine rv_aeval_of_rv_eq _ _ _ (fun i => ?_) P
  simp only [map_sum, realEval_smul, map_sub, rv_X_eq_ofReal, rv_C_eq_self, Matrix.mulVec, dotProduct, Pi.sub_apply]
  push_cast
  rfl
theorem rv_trf_eq_rv_sub (n : Multiplicative (κ → ℤ)) (z : κ → ℝ) (P : MvPolynomial κ ℂ) :
    rv z (LatticeIsomorphismStatements.translatePolynomial n P) = rv (z - fun i => ((Multiplicative.toAdd n i : ℤ) : ℝ)) P := by
  refine rv_aeval_of_rv_eq _ _ _ (fun i => ?_) P
  simp only [map_sub, rv_X_eq_ofReal, rv_C_eq_self, Pi.sub_apply]
  push_cast
  rfl
theorem mat_sum (X Y : Matrix δ δ ℂ) (f : δ → ℂ) (a : δ) :
    ∑ b, X a b * ∑ c, Y b c * f c = ∑ c, (X * Y) a c * f c := by
  simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => (mul_assoc _ _ _).symm
theorem one_sum (f : δ → ℂ) (a : δ) : ∑ c, (1 : Matrix δ δ ℂ) a c * f c = f a := by
  simp [Matrix.one_apply]
section
variable {E : Type} (P : δ → δ → MvPolynomial κ ℂ) (B Bi : Matrix κ κ ℝ)
def fwd : (E × δ → MvPolynomial κ ℂ) →ₗ[ℂ] (E × δ → MvPolynomial κ ℂ) where
  toFun Φ := fun q => lin B (∑ b, lin (-1) (P q.2 b) * Φ (q.1, b))
  map_add' Φ Ψ := funext fun q => by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, map_add]
  map_smul' c Φ := funext fun q => by
    simp only [Pi.smul_apply, mul_smul_comm, ← Finset.smul_sum, map_smul, RingHom.id_apply]
def bwd : (E × δ → MvPolynomial κ ℂ) →ₗ[ℂ] (E × δ → MvPolynomial κ ℂ) where
  toFun Ψ := fun q => ∑ b, P q.2 b * lin Bi (Ψ (q.1, b))
  map_add' Φ Ψ := funext fun q => by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, map_add]
  map_smul' c Φ := funext fun q => by
    simp only [Pi.smul_apply, mul_smul_comm, ← Finset.smul_sum, map_smul, RingHom.id_apply]
variable (U : (κ → ℝ) → Matrix δ δ ℂ) (hP : ∀ y a b, U y a b = rv y (P a b))
include hP
theorem rv_fwd_eq_sum (Φ : E × δ → MvPolynomial κ ℂ) (z : κ → ℝ) (q : E × δ) :
    rv z (fwd P B Φ q) = ∑ b, U (-(B.mulVec z)) q.2 b * rv (B.mulVec z) (Φ (q.1, b)) := by
  change rv z (lin B _) = _
  rw [rv_lin_eq_rv_mulVec, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_mul, rv_lin_eq_rv_mulVec, hP, Matrix.neg_mulVec, Matrix.one_mulVec]
theorem rv_bwd_eq_sum (Ψ : E × δ → MvPolynomial κ ℂ) (y : κ → ℝ) (q : E × δ) :
    rv y (bwd P Bi Ψ q) = ∑ b, U y q.2 b * rv (Bi.mulVec y) (Ψ (q.1, b)) := by
  change rv y (∑ b, _) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_mul, rv_lin_eq_rv_mulVec, hP]
theorem exists_eqv (hom : ∀ y y', U (y + y') = U y * U y') (h0 : U 0 = 1) (h1 : B * Bi = 1) (h2 : Bi * B = 1) :
    ∃ φ : (E × δ → MvPolynomial κ ℂ) ≃ₗ[ℂ] (E × δ → MvPolynomial κ ℂ), ∀ x z q,
      rv z (φ x q) = ∑ b, U (-(B.mulVec z)) q.2 b * rv (B.mulVec z) (x (q.1, b)) := by
  have hm : ∀ y, U (-y) * U y = 1 := fun y => by rw [← hom, neg_add_cancel, h0]
  have hm' : ∀ y, U y * U (-y) = 1 := fun y => by rw [← hom, add_neg_cancel, h0]
  refine ⟨LinearEquiv.ofLinearMap (fwd P B) (bwd P Bi) ?_ ?_, fun x z q => rv_fwd_eq_sum P B U hP x z q⟩
  · refine LinearMap.ext fun Ψ => funext fun q => eq_of_realEval_eq fun z => ?_
    change rv z (fwd P B (bwd P Bi Ψ) q) = rv z (Ψ q)
    rw [rv_fwd_eq_sum P B U hP]
    simp only [rv_bwd_eq_sum P Bi U hP, Matrix.mulVec_mulVec, h2, Matrix.one_mulVec]
    rw [mat_sum (U (-(B.mulVec z))) (U (B.mulVec z)) (fun c => rv z (Ψ (q.1, c))), hm, one_sum]
  · refine LinearMap.ext fun Φ => funext fun q => eq_of_realEval_eq fun y => ?_
    change rv y (bwd P Bi (fwd P B Φ) q) = rv y (Φ q)
    rw [rv_bwd_eq_sum P Bi U hP]
    simp only [rv_fwd_eq_sum P B U hP, Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
    rw [mat_sum (U y) (U (-y)) (fun c => rv y (Φ (q.1, c))), hm', one_sum]
end
theorem exists_lat {G : Type} [Group G] (w : G → κ → ℝ) (add : ∀ x y, w (x * y) = w x + w y) (inj : Function.Injective w)
    (b : Module.Basis κ ℝ (κ → ℝ)) (hb : ∀ y, y ∈ Submodule.span ℤ (Set.range b) ↔ ∃ n, w n = y) :
    ∃ e : G ≃* Multiplicative (κ → ℤ), ∀ n i, b.repr (w n) i = ((Multiplicative.toAdd (e n) i : ℤ) : ℝ) := by
  have h1 : ∀ n i, ∃ c : ℤ, (c : ℝ) = b.repr (w n) i := fun n i => by
    obtain ⟨c, hc⟩ := (Module.Basis.mem_span_iff_repr_mem ℤ b (w n)).1 ((hb _).2 ⟨n, rfl⟩) i
    exact ⟨c, by simpa using hc⟩
  choose c hc using h1
  let f : G →* Multiplicative (κ → ℤ) :=
    { toFun := fun n => Multiplicative.ofAdd (c n)
      map_one' := by
        have hw : w 1 = 0 := by
          have := add 1 1
          rw [mul_one] at this
          simpa using this
        refine congrArg Multiplicative.ofAdd (funext fun i => ?_)
        have := hc 1 i
        rw [hw] at this
        have h0 : ((c 1 i : ℤ) : ℝ) = 0 := by rw [this]; simp
        show c 1 i = 0
        exact_mod_cast h0
      map_mul' := fun x y => by
        rw [← ofAdd_add]
        refine congrArg Multiplicative.ofAdd (funext fun i => ?_)
        have := hc (x * y) i
        rw [add, map_add, Finsupp.add_apply, ← hc x i, ← hc y i] at this
        simpa using (by exact_mod_cast this : c (x * y) i = c x i + c y i) }
  have hf : ∀ n i, b.repr (w n) i = ((Multiplicative.toAdd (f n) i : ℤ) : ℝ) := fun n i => (hc n i).symm
  refine ⟨MulEquiv.ofBijective f ⟨fun x y h => inj ?_, fun k => ?_⟩, hf⟩
  · refine b.repr.injective (Finsupp.ext fun i => ?_)
    rw [hf, hf, h]
  · have hm : (∑ i, (Multiplicative.toAdd k i : ℝ) • b i) ∈ Submodule.span ℤ (Set.range b) := by
      refine Submodule.sum_mem _ fun i _ => ?_
      have : ((Multiplicative.toAdd k i : ℤ) : ℝ) • b i = (Multiplicative.toAdd k i : ℤ) • b i :=
        Int.cast_smul_eq_zsmul ℝ _ _
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    obtain ⟨n, hn⟩ := (hb _).1 hm
    refine ⟨n, ?_⟩
    refine Multiplicative.toAdd.injective (funext fun i => ?_)
    have := hf n i
    rw [hn] at this
    have h3 : b.repr (∑ i, ((Multiplicative.toAdd k i : ℤ) : ℝ) • b i) i = ((Multiplicative.toAdd k i : ℤ) : ℝ) := by
      simp [Finsupp.single_apply]
    rw [h3] at this
    exact_mod_cast this.symm
end RenameVariablesLattice
end AutomorphicCohomology
end
end
section
open ArithmeticGroupCohomology (Level LocalisationVanishes)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace RenameVariablesAction
open RenameVariablesLattice
variable {κ δ : Type} [Fintype κ] [LinearOrder κ] [Fintype δ] [DecidableEq δ]
theorem rv_action_eq_sum (y z : κ → ℝ) (Wg : Matrix δ δ ℂ) (j : ℕ) (x : PolynomialFormStatements.PolynomialForms κ δ j)
    (q : {s : Finset κ // s.card = j} × δ) :
    rv z (PolynomialFormStatements.act (1 : Matrix κ κ ℝ) y Wg j x q) = ∑ c, Wg q.2 c * rv (z - y) (x (q.1, c)) := by
  change rv z (∑ P', _) = _
  rw [map_sum, Fintype.sum_prod_type, Finset.sum_eq_single q.1]
  · refine Finset.sum_congr rfl fun c _ => ?_
    rw [realEval_smul, rv_aff_eq_rv_mulVec_sub, Matrix.one_mulVec, Matrix.transpose_one, UnitaryBaseChange.Lam_one]
    simp
  · intro s _ hs
    refine Finset.sum_eq_zero fun c _ => ?_
    have hs' : q.1.1 ≠ s.1 := fun h => hs (Subtype.ext h.symm)
    rw [realEval_smul, Matrix.transpose_one, UnitaryBaseChange.Lam_one]
    simp [hs']
  · intro h
    exact absurd (Finset.mem_univ _) h
end RenameVariablesAction
namespace LatticeIsomorphism
open RenameVariablesLattice RenameVariablesAction
theorem latIso_holds : LatticeIsomorphismStatements.LatIso := by
  intro T Q M 𝒬 ℳ κ δ _ _ _ _ _ _ _ _ _ _ ι ι' π σ p K W ad u U v W' a a' hP hv hW' ha j ρ hρ g ρ' hρ'
  obtain ⟨b, hb⟩ := hP.lat g
  have hu1 : u 1 = 0 := by
    have := hP.add 1 1
    rw [mul_one] at this
    simpa using this
  have h0 : U 0 = 1 := by
    have := hP.act 1
    rw [hu1] at this
    rw [← this]
    simp
  choose Pl hPl using hP.pol
  have hPl' : ∀ y a b, U y a b = rv y (Pl a b) := fun y a b => hPl a b y
  let B : Matrix κ κ ℝ := (Pi.basisFun ℝ κ).toMatrix b
  let Bi : Matrix κ κ ℝ := b.toMatrix (Pi.basisFun ℝ κ)
  have h1 : B * Bi = 1 := Module.Basis.toMatrix_mul_toMatrix_flip _ _
  have h2 : Bi * B = 1 := Module.Basis.toMatrix_mul_toMatrix_flip _ _
  have hB : ∀ k : κ → ℝ, B.mulVec k = ∑ i, k i • b i := fun k => by
    funext l
    simp [B, Matrix.mulVec, dotProduct, Module.Basis.toMatrix_apply, mul_comm]
  obtain ⟨φ, hφ⟩ := exists_eqv (E := {s : Finset κ // s.card = j}) Pl B Bi U hPl' hP.hom h0 h1 h2
  obtain ⟨e, he⟩ := exists_lat (G := OrbitShapiroStatements.stab (ι.comp π.ker.subtype) K g) (fun n => u n.1)
    (fun x y => hP.add x.1 y.1) (fun x y h => Subtype.ext (hP.inj h)) b (fun y => by
      rw [hb]
      constructor
      · rintro ⟨n, hn, hk⟩
        refine ⟨⟨n, ?_⟩, hn⟩
        change g⁻¹ * ι n.1 * g⁻¹⁻¹ ∈ K
        simpa using hk
      · rintro ⟨n, hn⟩
        refine ⟨n.1, hn, ?_⟩
        have : g⁻¹ * ι n.1.1 * g⁻¹⁻¹ ∈ K := n.2
        simpa using this)
  refine ⟨e, φ, fun n x => funext fun q => eq_of_realEval_eq fun z => ?_⟩
  have hπ : π n.1.1 = 1 := n.1.2
  obtain ⟨n', hn', hvn⟩ := hv n.1.1
  have hnn : n' = n.1 := Subtype.ext (by rw [hn', hπ]; simp)
  rw [hnn] at hvn
  have hy : B.mulVec (fun i => ((Multiplicative.toAdd (e n) i : ℤ) : ℝ)) = u n.1 := by
    rw [hB]
    have := b.sum_repr (u n.1)
    rw [← this]
    exact Finset.sum_congr rfl fun i _ => by rw [he n i]
  have hact : ρ n.1.1 = PolynomialFormStatements.act (1 : Matrix κ κ ℝ) (u n.1) (U (u n.1)) j := by
    rw [hρ, hπ, ← hvn, hP.act]
    simp
  rw [hρ', rv_trf_eq_rv_sub, hφ, hφ, hact]
  simp only [rv_action_eq_sum, Matrix.mulVec_sub, hy]
  rw [mat_sum (U (-(B.mulVec z))) (U (u n.1)) (fun c => rv (B.mulVec z - u n.1) (x (q.1, c))), ← hP.hom]
  have : -(B.mulVec z) + u n.1 = -(B.mulVec z - u n.1) := by abel
  rw [this]
end LatticeIsomorphism
end AutomorphicCohomology
end
end
section
open scoped Matrix Topology Classical ComplexConjugate Kronecker
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (complexify₂)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.SmoothingKernelForm
theorem sq_ent {H P : Type} [Fintype P] [MeasurableSpace H] {μ : Measure H} {f : H → P → ℂ}
    (hm : ∀ p, AEStronglyMeasurable (fun a => f a p) μ) (h : MemLp f 2 μ) :
    Integrable (fun a => ∑ p, ‖f a p‖ ^ 2) μ :=
  integrable_finset_sum _ fun p _ => (memLp_two_iff_integrable_sq_norm (hm p)).1
    (h.of_le (hm p) (.of_forall fun a => norm_le_pi_norm (f a) p))
section
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] {S : Sym G A ι κ} (w : S.CoefficientSystem δ)
theorem cont_frm {V : Type} [TopologicalSpace V] {f : G × Gf → V} (hs : ∀ y, Continuous fun x => f (x, y)) {J : Set Gf}
    (Jo : IsOpen J) (J1 : (1 : Gf) ∈ J) (hi : ∀ x y, ∀ u ∈ J, f (x, y * u) = f (x, y)) : Continuous f := by
  refine continuous_iff_continuousAt.2 fun ⟨x0, y0⟩ => ?_
  have hJ : ∀ᶠ z : G × Gf in 𝓝 (x0, y0), y0⁻¹ * z.2 ∈ J := by
    have c : Continuous fun z : G × Gf => y0⁻¹ * z.2 := continuous_const.mul continuous_snd
    exact c.continuousAt.eventually_mem (Jo.mem_nhds (by simpa using J1))
  refine (((hs y0).comp continuous_fst).continuousAt).congr ?_
  filter_upwards [hJ] with z hz
  have := hi z.1 y0 _ hz
  rw [mul_inv_cancel_left] at this
  exact this.symm
def kroneckerKernelEntry (Φ : G → Matrix (Finset ι) (Finset ι) ℝ) (p q : Finset ι × δ) (z : G) : ℂ := (complexify₂ (Φ z) ⊗ₖ w.W z) p q
variable {μ : Measure G} {Φ : G → Matrix (Finset ι) (Finset ι) ℝ}
theorem kroneckerKernelEntry_eq (p q : Finset ι × δ) (z : G) : kroneckerKernelEntry w Φ p q z = (Φ z p.1 q.1 : ℂ) * w.W z p.2 q.2 := rfl
theorem W_cont (a b : δ) : Continuous fun y => w.W y a b := UnitaryBaseChange.IsLocallySmoothRestriction.cont (L := S.toLG) (fun x => w.sm a b x)
theorem continuous_kroneckerKernelEntry (h : EulerPoincareKernel S μ Φ) (p q : Finset ι × δ) : Continuous (kroneckerKernelEntry w Φ p q) :=
  (Complex.continuous_ofReal.comp (h.cont p.1 q.1)).mul (W_cont w p.2 q.2)
theorem hasCompactSupport_kroneckerKernelEntry (h : EulerPoincareKernel S μ Φ) (p q : Finset ι × δ) : HasCompactSupport (kroneckerKernelEntry w Φ p q) :=
  ((h.cs p.1 q.1).comp_left (g := fun r : ℝ => (r : ℂ)) (by simp)).mul_right
theorem exists_contDiff_kroneckerKernelEntry_eq (h : EulerPoincareKernel S μ Φ) (p q : Finset ι × δ) (x : G) :
    ∃ F : A → ℂ, ContDiff ℝ (⊤ : ℕ∞) F ∧ ∀ᶠ y in 𝓝 x, kroneckerKernelEntry w Φ p q y = F (S.r y) := by
  obtain ⟨F1, c1, e1⟩ := h.sm p.1 q.1 x
  obtain ⟨F2, c2, e2⟩ := w.sm p.2 q.2 x
  refine ⟨fun m => (F1 m : ℂ) * F2 m, (Complex.ofRealCLM.contDiff.comp c1).mul c2, ?_⟩
  filter_upwards [e1, e2] with y a b
  rw [kroneckerKernelEntry_eq, a, b]
theorem smoo_apply_eq_sum_integral [IsFiniteMeasureOnCompacts μ] (h : EulerPoincareKernel S μ Φ) {c : Frm G Gf ι δ} (hc : ∀ y, Continuous fun x => c (x, y))
    (x : G × Gf) (p : Finset ι × δ) :
    formSmoothing w μ Φ c x p = ∑ q, ∫ z, kroneckerKernelEntry w Φ p q z * c (x.1 * z, x.2) q ∂μ := by
  have ci : ∀ p' q, Integrable (fun z => kroneckerKernelEntry w Φ p' q z * c (x.1 * z, x.2) q) μ := fun p' q =>
    Continuous.integrable_of_hasCompactSupport ((continuous_kroneckerKernelEntry w h p' q).mul
      ((continuous_apply q).comp ((hc x.2).comp (continuous_const.mul continuous_id)))) (hasCompactSupport_kroneckerKernelEntry w h p' q).mul_right
  have ev : ∀ p', Integrable (fun z => ((complexify₂ (Φ z) ⊗ₖ w.W z) *ᵥ c (x.1 * z, x.2)) p') μ := fun p' =>
    integrable_finset_sum _ fun q _ => ci p' q
  unfold formSmoothing
  rw [eval_integral ev p]
  exact integral_finset_sum _ fun q _ => ci p q
end
end AutomorphicCohomology.SmoothingKernelForm
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace CohomologyPullbackLevel
open ArithmeticGroupCohomology (Level)
variable {T 𝒢 𝒢' Γ Γ' N : Type} [CommRing T] [Algebra ℂ T] [Group 𝒢] [Group 𝒢'] [Group Γ] [Group Γ']
  [AddCommGroup N] [Module ℂ N]
abbrev phi (e : 𝒢' ≃* 𝒢) : MonoidAlgebra ℂ 𝒢 ≃ₐ[ℂ] MonoidAlgebra ℂ 𝒢' := MonoidAlgebra.domCongr ℂ ℂ e.symm
abbrev pullbackLevelEquiv (e : 𝒢' ≃* 𝒢) (L : Level ℂ 𝒢) : Level ℂ 𝒢' := LocallySymmetricDeRham.pullLev e.toMonoidHom L
theorem phi_ideal (e : 𝒢' ≃* 𝒢) (L : Level ℂ 𝒢) {x : MonoidAlgebra ℂ 𝒢} (hx : x ∈ L.ideal) : phi e x ∈ (pullbackLevelEquiv e L).ideal := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    refine Ideal.subset_span ⟨⟨e.symm k.1, show e (e.symm k.1) ∈ L.K by simpa using k.2⟩, ?_⟩
    have hk : (pullbackLevelEquiv e L).χ ⟨e.symm k.1, show e (e.symm k.1) ∈ L.K by simpa using k.2⟩ = L.χ k := by
      show L.χ ⟨e (e.symm k.1), _⟩ = L.χ k
      congr 1
      exact Subtype.ext (by simp)
    simp only [hk, map_sub, MonoidAlgebra.domCongr_single, map_one]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx => rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ hx
theorem phi_ideal' (e : 𝒢' ≃* 𝒢) (L : Level ℂ 𝒢) {y : MonoidAlgebra ℂ 𝒢'} (hy : y ∈ (pullbackLevelEquiv e L).ideal) : (phi e).symm y ∈ L.ideal := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    refine Ideal.subset_span ⟨⟨e k.1, k.2⟩, ?_⟩
    have : (phi e).symm (MonoidAlgebra.single k.1 (1 : ℂ) - MonoidAlgebra.single 1 ((pullbackLevelEquiv e L).χ k).val) =
        MonoidAlgebra.single (e k.1) (1 : ℂ) - MonoidAlgebra.single (e 1) ((pullbackLevelEquiv e L).χ k).val := by
      rw [map_sub, MonoidAlgebra.domCongr_symm, MonoidAlgebra.domCongr_single, MonoidAlgebra.domCongr_single]; rfl
    rw [this, map_one]; rfl
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx => rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ hx
def pullbackLevelAction (e : 𝒢' ≃* 𝒢) {L : Level ℂ 𝒢} (a : L.Act T) : (pullbackLevelEquiv e L).Act T where
  op t := phi e (a.op t)
  mem t x hx := by
    have h2 := phi_ideal e L (a.mem t _ (phi_ideal' e L hx))
    rwa [map_mul, AlgEquiv.apply_symm_apply] at h2
  add s t := by simpa only [map_add, map_sub] using phi_ideal e L (a.add s t)
  mul s t := by simpa only [map_mul, map_sub] using phi_ideal e L (a.mul s t)
  alg s := by simpa only [map_sub, AlgEquiv.commutes] using phi_ideal e L (a.alg s)
theorem pullbackLevelAction_coeff (e : 𝒢' ≃* 𝒢) {L : Level ℂ 𝒢} (a : L.Act T) (t : T) (g : 𝒢') : ((pullbackLevelAction e a).op t).coeff g = (a.op t).coeff (e g) := by
  show (phi e (a.op t)).coeff g = _
  rw [MonoidAlgebra.coeff_domCongr]; rfl
theorem transl_phi (e : 𝒢' ≃* 𝒢) (x : MonoidAlgebra ℂ 𝒢) (f : 𝒢 → N) (g : 𝒢') :
    ArithmeticGroupCohomology.transl N (phi e x) (fun y => f (e y)) g = ArithmeticGroupCohomology.transl N x f (e g) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add s t hs ht => simp [hs, ht]
  | single h c => simp [ArithmeticGroupCohomology.transl_single, MonoidAlgebra.domCongr_single]
def fnE (e : 𝒢' ≃* 𝒢) {L : Level ℂ 𝒢} (a : L.Act T) : ArithmeticGroupCohomology.Fn (pullbackLevelAction e a) N ≃ₗ[T] ArithmeticGroupCohomology.Fn a N where
  toFun F := ⟨fun g => F.val (e.symm g), fun k g => by
    have := F.2 ⟨e.symm k.1, show e (e.symm k.1) ∈ L.K by simpa using k.2⟩ (e.symm g)
    have hk : (pullbackLevelEquiv e L).χ ⟨e.symm k.1, show e (e.symm k.1) ∈ L.K by simpa using k.2⟩ = L.χ k := by
      show L.χ ⟨e (e.symm k.1), _⟩ = L.χ k
      congr 1
      exact Subtype.ext (by simp)
    rw [hk] at this
    show F.val (e.symm (g * k.1)) = _
    rw [map_mul]; exact this⟩
  invFun f := ⟨fun g => f.val (e g), fun k g => by
    have := f.2 ⟨e k.1, k.2⟩ (e g)
    show f.val (e (g * k.1)) = _
    rw [map_mul]; exact this⟩
  left_inv F := ArithmeticGroupCohomology.Fn.ext fun g => by show F.val (e.symm (e g)) = _; simp
  right_inv f := ArithmeticGroupCohomology.Fn.ext fun g => by show f.val (e (e.symm g)) = _; simp
  map_add' _ _ := ArithmeticGroupCohomology.Fn.ext fun g => rfl
  map_smul' t F := ArithmeticGroupCohomology.Fn.ext fun g => by
    show ArithmeticGroupCohomology.transl N (phi e (a.op t)) F.val (e.symm g) = ArithmeticGroupCohomology.transl N (a.op t) (fun y => F.val (e.symm y)) g
    have := transl_phi e (a.op t) (fun y => F.val (e.symm y)) (e.symm g)
    simpa using this
theorem coh_pull (hI : CohIso) (e : 𝒢' ≃* 𝒢) {L : Level ℂ 𝒢} (a : L.Act T) (ρ' : Representation ℂ Γ' N) (ι' : Γ' →* 𝒢')
    (ρ : Representation ℂ Γ N) (ι : Γ →* 𝒢) (p : Γ' ≃* Γ × Multiplicative ℤ) (h1 : ∀ x, e (ι' x) = ι (p x).1)
    (h2 : ∀ x v, ρ' x v = ρ (p x).1 v) (k : ℕ) :
    Nonempty (coefficientCohomology (pullbackLevelAction e a) ρ' ι' k ≃ₗ[T] groupCohomology (Rep.res (MonoidHom.fst Γ (Multiplicative ℤ)) (coefficientModule a ρ ι)) k) := by
  refine hI.1 T Γ' (Γ × Multiplicative ℤ) p (coefficientModule (pullbackLevelAction e a) ρ' ι') (Rep.res (MonoidHom.fst Γ (Multiplicative ℤ)) (coefficientModule a ρ ι))
    (fnE e a) (fun x F => ?_) k
  refine ArithmeticGroupCohomology.Fn.ext (a := a) (N := N) fun g => ?_
  let F' : ArithmeticGroupCohomology.Fn (pullbackLevelAction e a) N := F
  show ρ' x (F'.val ((ι' x)⁻¹ * e.symm g)) = ρ (p x).1 (F'.val (e.symm ((ι (p x).1)⁻¹ * g)))
  rw [h2, map_mul, map_inv, ← h1]; simp
end CohomologyPullbackLevel
end AutomorphicCohomology
end
end
section
open scoped Matrix Topology Classical ComplexConjugate Kronecker
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (complexify₂ contr ParabolicData Cusps latticeImage Repr OpenLev IsIsotypicVector IsStarShapedChart Disc)
open ArithmeticGroupCohomology (Level)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.HeckeLevelKilling
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] {S : Sym G A ι κ} (w : S.CoefficientSystem δ)
theorem heckeActionForm_sub_left (t t' : MonoidAlgebra ℂ Gf) (c : Frm G Gf ι δ) : heckeActionForm (t - t') c = heckeActionForm t c - heckeActionForm t' c := by
  funext x
  simp [heckeActionForm, map_sub]
theorem heckeActionForm_smul_left₂ (s : ℂ) (t : MonoidAlgebra ℂ Gf) (c : Frm G Gf ι δ) : heckeActionForm (s • t) c = s • heckeActionForm t c := by
  funext x
  simp [heckeActionForm, map_smul]
theorem heckeActionForm_zero_right (t : MonoidAlgebra ℂ Gf) : heckeActionForm t (0 : Frm G Gf ι δ) = 0 := by
  funext x
  show ArithmeticGroupCohomology.transl _ t (fun y => (0 : Frm G Gf ι δ) (x.1, y)) x.2 = 0
  have : (fun y : Gf => (0 : Frm G Gf ι δ) (x.1, y)) = 0 := rfl
  rw [this, map_zero]; rfl
theorem transl_ev {J : Type} (t : MonoidAlgebra ℂ Gf) (f : Gf → J → ℂ) (p : J) (g : Gf) (hf : ∀ y, f y p = 0) :
    ArithmeticGroupCohomology.transl _ t f g p = 0 := by
  induction t using MonoidAlgebra.induction_linear with
  | zero => simp
  | add s t hs ht => simp [map_add, hs, ht]
  | single h c => rw [ArithmeticGroupCohomology.transl_single]; simp [hf]
theorem phiModuleDegree_heck {k : ℕ} {c : Frm G Gf ι δ} (h : HasFormDegree k c) (t : MonoidAlgebra ℂ Gf) : HasFormDegree k (heckeActionForm t c) := fun x p hp => by
  exact transl_ev t (fun y => c (x.1, y)) p x.2 fun y => h _ p hp
theorem repr_zero {g : Glob G Gf} {v : g.π.E} {f : G × Gf → ℂ} (h : Repr g v f) (h0 : ∀ x, f x = 0) : v = 0 := by
  obtain ⟨φ, rfl, e⟩ := h
  have : φ = 0 := Subtype.ext (funext fun x => (e x).trans (h0 _))
  rw [this, map_zero]
theorem repr_ev {g : Glob G Gf} {f : G × Gf → ℂ} (h : Repr g 0 f) (x : G × Gf) : f x = 0 := by
  obtain ⟨φ, e1, e2⟩ := h
  have : φ = 0 := EisensteinContinuation.N.hilbertEmbedding_injective (cuspidalL2Space_closed_invariant g.hD) g.hD (by rw [e1, map_zero])
  have e3 := e2 (g.e.symm x)
  rw [this] at e3
  simpa using e3.symm
theorem lvl_kill (lg : HasCompactOpenSubgroupBasis Gf) (hCalc : Calc) (hF : Flat) (hD : DeRhamIsomorphism) (star : IsStarShapedChart S) {Δ : Subgroup (G × Gf)} (disc : Disc Δ)
    {L L' : Level ℂ Gf} (oL : OpenLev L) (oL' : OpenLev L') (cK : IsCompact (L.K : Set Gf)) (cK' : IsCompact (L'.K : Set Gf))
    (hle : L'.K ≤ L.K) (hχ : ∀ u : L'.K, L'.χ u = L.χ ⟨u, hle u.2⟩) {T T' : Type} [CommRing T] [Algebra ℂ T] [CommRing T'] [Algebra ℂ T']
    (a : L.Act T) (b : L'.Act T') (τ : T) (t : T') (k : ℕ) (hab : a.op τ - b.op t ∈ L.ideal)
    (hk : ∀ x : latticeCoefficientCohomology w Δ b k, t • x = 0) (x : latticeCoefficientCohomology w Δ a k) : τ • x = 0 := by
  obtain ⟨cl, hcl⟩ := hD hF hCalc G A ι κ Gf δ S w lg star Δ T L a disc oL cK k
  obtain ⟨cl', hcl'⟩ := hD hF hCalc G A ι κ Gf δ S w lg star Δ T' L' b disc oL' cK' k
  obtain ⟨c, f, d, e0, rfl⟩ := hcl.surj x
  rw [← hcl.hk c τ f d e0]
  obtain ⟨-, c2, -, c4, -⟩ := hCalc G A ι κ Gf δ S w lg Δ L
  obtain ⟨-, c2', -, -, -⟩ := hCalc G A ι κ Gf δ S w lg Δ L'
  obtain ⟨-, -, -, -, -, -, -, hh, hid⟩ := c2 c f
  obtain ⟨f1, f2, -, -⟩ := hh _ (a.mem τ)
  have lv := c4 L' oL oL' cK hle hχ
  have fc' := (lv c f).1
  obtain ⟨-, -, -, -, -, -, -, hh', -⟩ := c2' c fc'
  obtain ⟨g1, g2, -, -⟩ := hh' _ (b.mem t)
  have e1 : heckeActionForm (a.op τ) c = heckeActionForm (b.op t) c := by
    have := hid.1 _ hab
    rwa [heckeActionForm_sub_left, sub_eq_zero] at this
  have d1 : dExt w (heckeActionForm (a.op τ) c) = 0 := by rw [f2, e0, heckeActionForm_zero_right]
  have d2 : dExt w (heckeActionForm (b.op t) c) = 0 := by rw [g2, e0, heckeActionForm_zero_right]
  have z1 : cl' (heckeActionForm (b.op t) c) = 0 := by
    rw [hcl'.hk c t fc' d e0]; exact hk _
  have x1 := (hcl'.ker _ g1 (phiModuleDegree_heck d _) d2).1 z1
  rw [← e1] at x1
  exact (hcl.ker _ f1 (phiModuleDegree_heck d _) d1).2 ((lv _ f1).2 x1)
end AutomorphicCohomology.HeckeLevelKilling
end
end

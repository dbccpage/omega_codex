import Gln.Results.Clauses.AutomorphicForms.Functoriality.Steps
import Gln.Results.Clauses.LieTheory.MaximalCompactSubgroups.ZariskiClosure

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Complex
open scoped Classical ComplexConjugate Pointwise

noncomputable section
namespace MainClauses.ArithmeticGeometry.FunctorialOperations
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (Isob dualI twI satI)
open BaseChangeAndInduction (pE)
namespace Std

theorem continuous_of_val {X : Type} [TopologicalSpace X] {n : ℕ} {f : X → GL (Fin n) ℂ} (h : Continuous fun x => (f x).val) : Continuous f := by
  refine Units.continuous_iff.2 ⟨h, continuous_iff_continuousAt.2 fun x => ?_⟩
  simp only [Matrix.coe_units_inv]
  exact ContinuousAt.comp (f := fun x => (f x).val) (continuousAt_matrix_inv _ (NormedRing.inverse_continuousAt (GeneralLinearGroup.det (f x)))) h.continuousAt

variable {k : Fld} {s N m : ℕ} {E : Fin s → Fld} {n : Fin s → ℕ} (x : Fin s → ℝ)

theorem central_add (z w : ℂ) : (central x (z + w) : ComplexLGroup k E n) = central x z * central x w :=
  SemidirectProduct.ext (funext₂ fun i t => Units.ext (by
    show algebraMap ℂ _ (exp ((z + w) * x i)) = algebraMap ℂ _ (exp (z * x i)) * algebraMap ℂ _ (exp (w * x i))
    rw [add_mul, exp_add, map_mul])) (mul_one _).symm

theorem central_zero : (central x 0 : ComplexLGroup k E n) = 1 := by
  have := central_add (k := k) (E := E) (n := n) x 0 0
  rwa [add_zero, left_eq_mul] at this

theorem central_comm (z : ℂ) (a : ComplexLGroup k E n) : central x z * a = a * central x z :=
  SemidirectProduct.ext (funext₂ fun i t => Units.ext (by
    show algebraMap ℂ _ (exp (z * x i)) * (a.left i ((1 : Gal k)⁻¹ • t)).val = (a.left i t).val * algebraMap ℂ _ (exp (z * x i))
    rw [inv_one, one_smul, Algebra.commutes])) ((one_mul _).trans (mul_one _).symm)

def twist {G : Type} [Group G] (l : G →* LGroup k E n) (ν : G → ℂ) (h : ∀ a b, ν (a * b) = ν a + ν b) : G →* ComplexLGroup k E n :=
  MonoidHom.mk' (fun g => compact (l g) * central x (ν g)) fun a b => by
    rw [map_mul, map_mul, h, central_add, mul_assoc, mul_assoc, ← mul_assoc (central x _), central_comm x (ν a) (compact _), mul_assoc]

instance instSubsingletonEmb : Subsingleton (Emb k k) := ⟨fun a b => Quotient.inductionOn₂' a b fun x y => QuotientGroup.eq.2 (x⁻¹ * y).2⟩

theorem exists_standard (h : ∑ i, n i = N) : ∃ β : ComplexLGroup k (fun _ => k) n →* GL (Fin N) ℂ, IsStandard β := by
  let e : (Σ i, Fin (n i)) ≃ Fin N := finSigmaFinEquiv.trans (finCongr h)
  let M : ComplexLGroup k (fun _ => k) n →* LocalLanglandsTheory.Mat N :=
    { toFun a := reindex e e (blockDiagonal' fun i => (a.left i (1 : Gal k)).val)
      map_one' := (congrArg _ blockDiagonal'_one).trans (submatrix_one_equiv _)
      map_mul' a b := by
        rw [reindex_apply, reindex_apply, reindex_apply, submatrix_mul_equiv, ← blockDiagonal'_mul]
        refine congrArg (fun Z => (blockDiagonal' Z).submatrix _ _) (funext fun i => ?_)
        exact congrArg (fun t => (a.left i (1 : Gal k)).val * (b.left i t).val) (Subsingleton.elim _ _) }
  exact ⟨M.toHomUnits, e, fun _ => rfl⟩

variable {β : ComplexLGroup k (fun _ => k) n →* GL (Fin N) ℂ} (h : IsStandard β)
include h

theorem trace_standard (a) : (β a).val.trace = ∑ i, (a.left i (1 : Gal k)).val.trace := by
  obtain ⟨e, h⟩ := h
  rw [h, ← trace_blockDiagonal']
  exact Equiv.sum_comp e.symm fun j => blockDiagonal' (fun i => (a.left i (1 : Gal k)).val) j j

theorem standard_central (y : ℝ) (z : ℂ) : (β (central (fun _ => y) z)).val = exp (z * y) • 1 := by
  obtain ⟨e, h⟩ := h
  have : (fun i => ((central (fun _ => y) z : ComplexLGroup k (fun _ => k) n).left i (1 : Gal k)).val) = exp (z * y) • 1 :=
    funext fun i => Algebra.algebraMap_eq_smul_one _
  rw [h, this, blockDiagonal'_smul, blockDiagonal'_one, reindex_apply, submatrix_smul]
  exact congrArg (fun M : LocalLanglandsTheory.Mat N => exp (z * y) • M) (submatrix_one_equiv e.symm)

theorem holomorphic {r : GL (Fin N) ℂ →* GL (Fin m) ℂ} (alg : IsAlgebraic r) : IsHolomorphic (r.comp β) := by
  obtain ⟨e, h⟩ := h
  constructor
  · refine (continuous_of_val (continuous_matrix fun p q => SatoTateMaximalCompact.ZariskiClosure.continuous _ (alg p q))).comp (continuous_of_val ?_)
    simp only [h]
    exact (Continuous.matrix_blockDiagonal' (continuous_pi fun i => Units.continuous_val.comp (by fun_prop))).matrix_reindex _ _
  intro p q
  let _ : Fintype (Emb k k) := Fintype.ofFinite _
  let B (M : ∀ i, Emb k k → Fin (n i) → Fin (n i) → ℂ) : LocalLanglandsTheory.Mat N := reindex e e (blockDiagonal' fun i => Matrix.of (M i (1 : Gal k)))
  have d (P : MvPolynomial (Fin N × Fin N) ℂ) : Differentiable ℂ fun M => P.eval fun q => B M q.1 q.2 := by
    induction P using MvPolynomial.induction_on with
    | C c => simp
    | add P Q a b => simp only [map_add]; exact a.add b
    | mul_X P j a =>
      simp only [map_mul, MvPolynomial.eval_X]
      refine a.mul ?_
      simp only [B, reindex_apply, submatrix_apply, blockDiagonal'_apply, of_apply]
      split_ifs <;> fun_prop
  obtain ⟨c, P, hP⟩ := SatoTateMaximalCompact.ZariskiClosure.clear _ (alg p q)
  refine ⟨fun M => P.eval (fun q => B M q.1 q.2) / (B M).det ^ c, fun a => ?_⟩
  have eq : (B fun i t => (a i t).val) = (β ⟨a, 1⟩).val := (h ⟨a, 1⟩).symm
  have ne : (β ⟨a, 1⟩).val.det ^ c ≠ 0 := pow_ne_zero _ (GeneralLinearGroup.det_ne_zero _)
  constructor
  · have := d (mvPolynomialX (Fin N) (Fin N) ℂ).det
    simp only [SatoTateMaximalCompact.ZariskiClosure.eval_det] at this
    simp only [div_eq_mul_inv]
    exact (d P _).mul (((this _).fun_pow c).fun_inv (eq ▸ ne))
  · beta_reduce
    rw [eq, ← hP, mul_div_cancel_left₀ _ ne]
    rfl

end Std
end MainClauses.ArithmeticGeometry.FunctorialOperations

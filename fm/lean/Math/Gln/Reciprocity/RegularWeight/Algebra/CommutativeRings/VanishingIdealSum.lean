import Gln.Reciprocity.RegularWeight.Statements.LocalGlobalCompatibility.HeckeRingsGaloisPoints
open MvPolynomial
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open scoped TensorProduct Classical
noncomputable section
namespace WeightedShifting
namespace BezoutPairVanishingKernel
variable {R : Type} [CommRing R] [IsDomain R]
def vn {I J : Type} (b : J → I → R) : Ideal (MvPolynomial I R) := ⨅ j, RingHom.ker (MvPolynomial.eval (b j))
def vanishingQuotientEval {I J : Type} (b : J → I → R) : (MvPolynomial I R ⧸ vn b) →ₐ[R] (J → R) :=
  Ideal.Quotient.liftₐ (vn b) (AlgHom.pi fun j => aeval (b j)) fun a ha => by
    funext j
    have := Ideal.mem_iInf.1 ha j
    simpa [coe_aeval_eq_eval] using this

theorem vanishingQuotientEval_mk {I J : Type} (b : J → I → R) (a : MvPolynomial I R) (j : J) :
    vanishingQuotientEval b (Ideal.Quotient.mk _ a) j = MvPolynomial.eval (b j) a := by
  simp only [vanishingQuotientEval, Ideal.Quotient.liftₐ_apply, Ideal.Quotient.lift_mk]
  rfl

theorem vanishingQuotientEval_injective {I J : Type} (b : J → I → R) : Function.Injective (vanishingQuotientEval b) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [Ideal.Quotient.eq_zero_iff_mem]
  refine Ideal.mem_iInf.2 fun j => ?_
  have := congrFun hx j
  rw [vanishingQuotientEval_mk] at this
  exact this

theorem flat_q [IsBezout R] {I J : Type} (b : J → I → R) : Module.Flat R (MvPolynomial I R ⧸ vn b) := by
  rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout]
  refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
  obtain ⟨r, hr⟩ := (Submodule.mem_torsion_iff x).1 hx
  apply vanishingQuotientEval_injective b
  rw [map_zero]
  have h0 : vanishingQuotientEval b ((r : R) • x) = 0 := by rw [← Submonoid.smul_def, hr, map_zero]
  rw [map_smul] at h0
  funext j
  have h1 := congrFun h0 j
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
  rcases mul_eq_zero.1 h1 with h | h
  · exact absurd h (nonZeroDivisors.coe_ne_zero r)
  · exact h
end BezoutPairVanishingKernel
end WeightedShifting

namespace WeightedShifting
namespace BezoutPairVanishingKernel
variable {R : Type} [CommRing R] [IsDomain R]
variable {I₁ I₂ J₁ J₂ : Type} (b₁ : J₁ → I₁ → R) (b₂ : J₂ → I₂ → R)
def sm : Ideal (MvPolynomial (I₁ ⊕ I₂) R) := (vn b₁).map (rename Sum.inl) ⊔ (vn b₂).map (rename Sum.inr)
def psi : MvPolynomial (I₁ ⊕ I₂) R →ₐ[R] (MvPolynomial I₁ R ⧸ vn b₁) ⊗[R] (MvPolynomial I₂ R ⧸ vn b₂) :=
  aeval (Sum.elim (fun i => Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := MvPolynomial I₁ R ⧸ vn b₁)
      (B := MvPolynomial I₂ R ⧸ vn b₂) (Ideal.Quotient.mk (vn b₁) (X i)))
    fun i => Algebra.TensorProduct.includeRight (R := R) (A := MvPolynomial I₁ R ⧸ vn b₁)
      (B := MvPolynomial I₂ R ⧸ vn b₂) (Ideal.Quotient.mk (vn b₂) (X i)))
def phi : (MvPolynomial I₁ R ⧸ vn b₁) ⊗[R] (MvPolynomial I₂ R ⧸ vn b₂) →ₐ[R] MvPolynomial (I₁ ⊕ I₂) R ⧸ sm b₁ b₂ :=
  Algebra.TensorProduct.lift
    (Ideal.Quotient.liftₐ (vn b₁) ((Ideal.Quotient.mkₐ R (sm b₁ b₂)).comp (rename Sum.inl)) fun a ha => by
      simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ ha))
    (Ideal.Quotient.liftₐ (vn b₂) ((Ideal.Quotient.mkₐ R (sm b₁ b₂)).comp (rename Sum.inr)) fun a ha => by
      simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_sup_right (Ideal.mem_map_of_mem _ ha))
    fun _ _ => Commute.all _ _

theorem quotient_liftAlgHom_mk {A B : Type} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B] (I : Ideal A) (f : A →ₐ[R] B)
    (h : ∀ a ∈ I, f a = 0) (a : A) : Ideal.Quotient.liftₐ I f h (Ideal.Quotient.mk I a) = f a := rfl

theorem phi_psi : (phi b₁ b₂).comp (psi b₁ b₂) = Ideal.Quotient.mkₐ R (sm b₁ b₂) := by
  refine MvPolynomial.algHom_ext fun i => ?_
  rcases i with i | i
  · simp only [phi, psi, AlgHom.comp_apply, aeval_X, Sum.elim_inl, Algebra.TensorProduct.includeLeft_apply,
      Algebra.TensorProduct.lift_tmul, map_one, mul_one, quotient_liftAlgHom_mk, rename_X, Ideal.Quotient.mkₐ_eq_mk]
  · simp only [phi, psi, AlgHom.comp_apply, aeval_X, Sum.elim_inr, Algebra.TensorProduct.includeRight_apply,
      Algebra.TensorProduct.lift_tmul, map_one, one_mul, quotient_liftAlgHom_mk, rename_X, Ideal.Quotient.mkₐ_eq_mk]

theorem mem_of_psi (Q : MvPolynomial (I₁ ⊕ I₂) R) (h : psi b₁ b₂ Q = 0) : Q ∈ sm b₁ b₂ := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk R, ← phi_psi, AlgHom.comp_apply, h, map_zero]

def theta [Fintype J₂] : ((MvPolynomial I₁ R ⧸ vn b₁) ⊗[R] (MvPolynomial I₂ R ⧸ vn b₂)) →ₐ[R] (J₂ → (J₁ → R)) :=
  (Algebra.TensorProduct.piScalarRight R R (J₁ → R) J₂).toAlgHom.comp (Algebra.TensorProduct.map (vanishingQuotientEval b₁) (vanishingQuotientEval b₂))

theorem theta_inj [IsBezout R] [Finite J₁] [Fintype J₂] : Function.Injective (theta b₁ b₂) := by
  have hm : Function.Injective (Algebra.TensorProduct.map (vanishingQuotientEval b₁) (vanishingQuotientEval b₂)) := by
    show Function.Injective (TensorProduct.map (vanishingQuotientEval b₁).toLinearMap (vanishingQuotientEval b₂).toLinearMap)
    rw [← LinearMap.lTensor_comp_rTensor, LinearMap.coe_comp]
    have := flat_q b₂
    exact (Module.Flat.lTensor_preserves_injective_linearMap (M := J₁ → R) (vanishingQuotientEval b₂).toLinearMap (vanishingQuotientEval_injective b₂)).comp
      (Module.Flat.rTensor_preserves_injective_linearMap (M := MvPolynomial I₂ R ⧸ vn b₂) (vanishingQuotientEval b₁).toLinearMap
        (vanishingQuotientEval_injective b₁))
  exact (Algebra.TensorProduct.piScalarRight R R (J₁ → R) J₂).injective.comp hm

theorem mem_sm_of_eval_pairs_eq_zero [IsBezout R] [Finite J₁] [Fintype J₂] (Q : MvPolynomial (I₁ ⊕ I₂) R)
    (hQ : ∀ j k, MvPolynomial.eval (Sum.elim (b₁ j) (b₂ k)) Q = 0) : Q ∈ sm b₁ b₂ := by
  apply mem_of_psi
  apply theta_inj b₁ b₂
  rw [map_zero]
  have e : (theta b₁ b₂).comp (psi b₁ b₂) =
      AlgHom.pi fun k => AlgHom.pi fun j => aeval (Sum.elim (b₁ j) (b₂ k)) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    rcases i with i | i <;> (funext k j; simp [theta, psi, vanishingQuotientEval_mk])
  rw [← AlgHom.comp_apply, e]
  funext k j
  simpa [coe_aeval_eq_eval] using hQ j k

theorem pairVanishingIdealSum_holds : PairVanishingIdealSum := fun p _ _ _ _ _ _ _ b₁ b₂ Q hQ => mem_sm_of_eval_pairs_eq_zero b₁ b₂ Q hQ
end BezoutPairVanishingKernel
end WeightedShifting

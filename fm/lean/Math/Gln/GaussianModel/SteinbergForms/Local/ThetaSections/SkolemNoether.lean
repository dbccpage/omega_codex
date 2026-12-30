import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.ReducedNorm

namespace SteinbergForms.Local.LocalThetaSections
open Module

theorem exists_conj [Base] {B K : Type} [DivisionRing B] [Algebra F B] [Cyclic B] [Field K] (e : F →+* K) (ρ ρ' : B →+* Mat K)
    (h : ∀ a, ρ (algebraMap F B a) = algebraMap K _ (e a)) (h' : ∀ a, ρ' (algebraMap F B a) = algebraMap K _ (e a)) : ∃ Z : GL (Fin n) K, ∀ d, ρ d * Z.1 = Z.1 * ρ' d := by
  let _ := e.toAlgebra
  have k (ρ : B →+* Mat K) (h : ∀ a, ρ (algebraMap F B a) = algebraMap K _ (e a)) : ∃ f : Alg B K ≃ₐ[K] End K (Fin n → K), ∀ d, f (Alg.of K d) = (ρ d).toLin' :=
    let f : Alg B K →ₐ[K] Mat K := ⟨Alg.lift (.id K) ρ h, Alg.lift_algebraMap (.id K) ρ h⟩
    have i := Alg.injective f.toRingHom (.id K) f.commutes Function.injective_id
    ⟨(AlgEquiv.ofBijective f ⟨i, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f.toLinearMap)
      (by simp [finrank_eq_card_basis (Alg.basis B K), finrank_matrix, sq])).1 i⟩).trans Matrix.toLinAlgEquiv', fun d => congrArg Matrix.toLin' (Alg.lift_of (.id K) ρ h d)⟩
  obtain ⟨f, a⟩ := k ρ h
  obtain ⟨f', b⟩ := k ρ' h'
  obtain ⟨T, t⟩ := (f'.symm.trans f).eq_linearEquivConjAlgEquiv
  refine ⟨(((End.isUnit_iff T.toLinearMap).2 T.bijective).map LinearMap.toMatrixAlgEquiv').unit, fun d => Matrix.toLin'.injective (LinearMap.ext fun x => ?_)⟩
  have := congr($t (f' (Alg.of K d)) (T x))
  rw [AlgEquiv.trans_apply, f'.symm_apply_apply, a, b] at this
  change (ρ d * T.toMatrix').toLin' x = (T.toMatrix' * ρ' d).toLin' x
  simpa using this

end SteinbergForms.Local.LocalThetaSections

import Gln.Functoriality.SmallRank.PadicHodgeTheory.AinfModules.RamifiedTowerTraces
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.WittIdempotents
open scoped TensorProduct
open Polynomial PadicHodge PadicHodge.W PadicHodge.Z
noncomputable section
namespace RegularReciprocity.SemistablePeriodInvariants
variable {p : ℕ} [Fact p.Prime] {U : Subgroup (Γ p)}

theorem psi_inj : Function.Injective (ΨX (p := p)) := by
  let F : (TT p)[X] →+* Qp p ⊗[ℤ_[p]] (B1 p)[X] :=
    eval₂RingHom (coeffTensorMap (Qp p) (CAlgHom : B1 p →ₐ[ℤ_[p]] (B1 p)[X])).toRingHom (1 ⊗ₜ X)
  have h1 : ∀ x, F (ΨX x) = coeffTensorMap (Qp p) (mapAlgHom (βT ℤ_[p])) x := fun x => by
    have h2 : ∀ b : Bst p, F (ΨX (1 ⊗ₜ b)) = coeffTensorMap (Qp p) (mapAlgHom (βT ℤ_[p])) (1 ⊗ₜ b) := fun b =>
      RingHom.congr_fun (Polynomial.ringHom_ext
        (f := F.comp (ΨX.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom))
        (g := (coeffTensorMap (Qp p) (mapAlgHom (βT ℤ_[p]))).toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom)
        (fun a => by simp [F, ΨX_one, coeffTensorMap]) (by simp [F, ΨX_one, coeffTensorMap])) b
    induction x with
    | zero => simp
    | add a b h h' => simp only [map_add, h, h']
    | tmul a b =>
      have e : a ⊗ₜ[ℤ_[p]] b = algebraMap (Qp p) _ a * 1 ⊗ₜ b := by simp
      rw [e, map_mul, map_mul, map_mul, h2, AlgHom.commutes, AlgHom.commutes]
      congr 1
      simp [F, coeffTensorMap, Polynomial.algebraMap_apply]
  have h3 : Function.Injective (coeffTensorMap (Qp p) (mapAlgHom (βT (p := p) ℤ_[p]))) :=
    coeffTensorMap_injective (Polynomial.map_injective _ PeriodModulesAndTowers.PeriodRingRegularity.βT_inj)
  exact fun x y h => h3 (by rw [← h1, ← h1, h])

theorem inv_int_S (hU : IsOpen (U : Set (Γ p))) (x : Qp p ⊗[ℤ_[p]] Bst p) (h : ∀ g ∈ U, algClosureTensorMap (σS g) x = x) :
    IsIntegral (Qp p) x := by
  have h1 : ∀ g ∈ U, σX g (ΨX x) = ΨX x := fun g hg => by rw [← ΨX_σ, h g hg]
  have h2 := X_inv hU h1
  obtain ⟨κ, k1, k2, -⟩ := PeriodModulesAndTowers.PeriodRingRegularity.ex_κM (p := p)
  have h3 : IsIntegral (Qp p) ((ΨX x).coeff 0) := (isIntegral_algHom_iff (coeffTensorMap _ κ) (coeffTensorMap_injective k1)).1
    (inv_int hU _ fun g hg => by
      have := h1 g hg
      rw [h2, σX_C, C_inj] at this
      rw [← cmap_tmap_eq_tmap_cmap (k2 g)]
      exact congrArg _ this)
  refine (isIntegral_algHom_iff ΨX psi_inj).1 ?_
  rw [h2]
  exact h3.map (CAlgHom : TT p →ₐ[Qp p] (TT p)[X])
end RegularReciprocity.SemistablePeriodInvariants
end

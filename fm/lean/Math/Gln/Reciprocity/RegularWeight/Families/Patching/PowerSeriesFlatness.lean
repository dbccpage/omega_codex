import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.Algebra.FiveLemma
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.Flat.Tensor

noncomputable section
namespace ChangeOfWeight
namespace PowerSeriesQuotientDimension

open TensorProduct

section
variable (R : Type) [CommRing R] (ι : Type)

theorem etaFree (n : ℕ) : Function.Bijective (piScalarRightHom R R (Fin n → R) ι) := by
  let sw : (Fin n → ι → R) ≃ₗ[R] (ι → Fin n → R) :=
    { Equiv.piComm (fun (_ : Fin n) (_ : ι) => R) with
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let e : (Fin n → R) ⊗[R] (ι → R) ≃ₗ[R] (ι → Fin n → R) :=
    (TensorProduct.piLeft .. : (Fin n → R) ⊗[R] (ι → R) ≃ₗ[R] (Fin n → R ⊗[R] (ι → R))) ≪≫ₗ
      LinearEquiv.piCongrRight (fun _ => TensorProduct.lid R (ι → R)) ≪≫ₗ sw
  have h : ∀ x, piScalarRightHom R R (Fin n → R) ι x = e x := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul m f =>
      funext i k
      simp [e, sw, Equiv.piComm, mul_comm]
      simp [Function.swap, LinearEquiv.piCongrRight_apply]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  have : (piScalarRightHom R R (Fin n → R) ι : _ → _) = e := funext h
  rw [this]
  exact e.bijective

theorem exact_compLeft {M N P : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup P] [Module R P] (f : M →ₗ[R] N) (g : N →ₗ[R] P) (h : Function.Exact f g) :
    Function.Exact (f.compLeft ι) (g.compLeft ι) := by
  intro y
  constructor
  · intro hy
    have : ∀ i, ∃ x, f x = y i := fun i => (h (y i)).1 (congrFun hy i)
    choose x hx using this
    exact ⟨x, funext hx⟩
  · rintro ⟨x, rfl⟩
    funext i
    exact (h (f (x i))).2 ⟨x i, rfl⟩

theorem eta_nat {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) :
    (f.compLeft ι).comp (piScalarRightHom R R M ι) =
      (piScalarRightHom R R N ι).comp (f.rTensor (ι → R)) := by
  ext m g i
  simp

theorem piScalarRightHom_bijective_of_finitePresentation (M : Type) [AddCommGroup M] [Module R M] [Module.FinitePresentation R M] :
    Function.Bijective (piScalarRightHom R R M ι) := by
  obtain ⟨n, m, f, g, hf, hgf⟩ := Module.FinitePresentation.exists_fin' R M
  exact LinearMap.bijective_of_surjective_of_bijective_of_right_exact
    (g.rTensor (ι → R)) (f.rTensor (ι → R)) (g.compLeft ι) (f.compLeft ι)
    (piScalarRightHom R R (Fin m → R) ι) (piScalarRightHom R R (Fin n → R) ι)
    (piScalarRightHom R R M ι) (eta_nat R ι g) (eta_nat R ι f)
    (rTensor_exact (ι → R) hgf hf) (exact_compLeft R ι g f hgf)
    (etaFree R ι m).2 (etaFree R ι n) (LinearMap.rTensor_surjective _ hf)
    (fun y => ⟨fun i => (hf (y i)).choose, funext fun i => (hf (y i)).choose_spec⟩)

def etaEquiv [IsNoetherianRing R] (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    M ⊗[R] (ι → R) ≃ₗ[R] (ι → M) :=
  haveI := Module.finitePresentation_of_finite R M
  LinearEquiv.ofBijective (piScalarRightHom R R M ι) (piScalarRightHom_bijective_of_finitePresentation R ι M)

theorem etaEquiv_tmul [IsNoetherianRing R] (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M]
    (x : M) (f : ι → R) : etaEquiv R ι M (x ⊗ₜ f) = fun j => f j • x := by
  simp [etaEquiv]

def psCoeff : PowerSeries R ≃ₗ[R] (ℕ → R) where
  toFun f n := PowerSeries.coeff n f
  invFun g := PowerSeries.mk g
  map_add' f g := funext fun n => by simp
  map_smul' c f := funext fun n => by simp
  left_inv f := by ext n; simp
  right_inv g := funext fun n => by simp

def psTens [IsNoetherianRing R] (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    M ⊗[R] PowerSeries R ≃ₗ[R] (ℕ → M) :=
  TensorProduct.congr (LinearEquiv.refl R M) (psCoeff R) ≪≫ₗ etaEquiv R ℕ M

theorem psTens_tmul [IsNoetherianRing R] (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M]
    (x : M) (f : PowerSeries R) (m : ℕ) : psTens R M (x ⊗ₜ f) m = PowerSeries.coeff m f • x := by
  simp [psTens, etaEquiv_tmul, psCoeff]

theorem piFlat [IsNoetherianRing R] : Module.Flat R (ι → R) := by
  rw [Module.Flat.iff_rTensor_injective']
  intro I x y hxy
  have : Module.FinitePresentation R I := Module.finitePresentation_of_finite R I
  have h := eta_nat R ι I.subtype
  have e1 := congrArg (piScalarRightHom R R R ι) hxy
  have e2 : (I.subtype.compLeft ι) (piScalarRightHom R R I ι x) =
      (I.subtype.compLeft ι) (piScalarRightHom R R I ι y) := by
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, h]
    exact e1
  exact (piScalarRightHom_bijective_of_finitePresentation R ι I).1 (funext fun i => Subtype.ext (congrFun e2 i))

theorem psFlatR [IsNoetherianRing R] : Module.Flat R (PowerSeries R) :=
  have := piFlat R ℕ
  Module.Flat.of_linearEquiv (psCoeff R)

end
end PowerSeriesQuotientDimension
end ChangeOfWeight

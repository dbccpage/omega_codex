import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.KernelMapStatements
import Gln.Reciprocity.RegularWeight.ClassFieldTheory.RayClassCharacters.Statements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TorsionLimits.CentralCharacter
section

open ChangeOfWeight CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace NearbyCycles
namespace AdjoinedKernelOperators
open Classicality
section
variable {A R T Γ 𝒢 σ ι : Type} [CommRing A] [CommRing R] [CommRing T] [Group Γ] [Group 𝒢]
  (P : HeckeMonoidDatum Γ 𝒢 σ) (Fn : ModuleCat.{0} A ⥤ Rep.{0} R Γ) (M : FiniteCoefficientModule A P.Δ) (τ : T →+* R)
  (β : ι → (indRep P Fn M ⟶ indRep P Fn M)) (hu : ∀ a b, β a ≫ β b = β b ≫ β a)

def adjSc : MvPolynomial ι T →+* Module.End (MvPolynomial σ R) (indRep P Fn M).V :=
  (AdjoinedEvaluationRep.ev (indRep P Fn M) β hu).toRingHom.comp (MvPolynomial.map ((MvPolynomial.C).comp τ))
def adjoinedInducedCarrier (τ' : T →+* R) (β' : ι → (indRep P Fn M ⟶ indRep P Fn M)) (hu' : ∀ a b, β' a ≫ β' b = β' b ≫ β' a) : Type := (indRep P Fn M).V
instance : AddCommGroup (adjoinedInducedCarrier P Fn M τ β hu) := inferInstanceAs (AddCommGroup (indRep P Fn M).V)
instance : Module (MvPolynomial ι T) (adjoinedInducedCarrier P Fn M τ β hu) := Module.compHom (indRep P Fn M).V (adjSc P Fn M τ β hu)
def wLin (γ : Γ) : adjoinedInducedCarrier P Fn M τ β hu →ₗ[MvPolynomial ι T] adjoinedInducedCarrier P Fn M τ β hu where
  toFun v := ((indRep P Fn M).ρ γ : (indRep P Fn M).V → (indRep P Fn M).V) v
  map_add' v w := map_add ((indRep P Fn M).ρ γ) v w
  map_smul' p v := AdjoinedEvaluationRep.ev_rho (indRep P Fn M) β hu γ _ v
def wRho : Representation (MvPolynomial ι T) Γ (adjoinedInducedCarrier P Fn M τ β hu) where
  toFun γ := wLin P Fn M τ β hu γ
  map_one' := LinearMap.ext fun v => by simp [wLin]; rfl
  map_mul' γ δ := LinearMap.ext fun v => by simp [wLin]; rfl
abbrev wRep : Rep.{0} (MvPolynomial ι T) Γ := Rep.of (wRho P Fn M τ β hu)
def adjoinedInducedEquiv : (wRep P Fn M τ β hu).V ≃+ IndS P Fn M where
  toFun x := (x : IndS P Fn M)
  invFun x := (x : adjoinedInducedCarrier P Fn M τ β hu)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
theorem adjoinedInducedEquiv_action (γ : Γ) (x : (wRep P Fn M τ β hu).V) :
    adjoinedInducedEquiv P Fn M τ β hu ((wRep P Fn M τ β hu).ρ γ x) = (show IndS P Fn M from (indRep P Fn M).ρ γ (adjoinedInducedEquiv P Fn M τ β hu x)) := rfl
theorem adjoinedInducedEquiv_C_smul (t : T) (x : (wRep P Fn M τ β hu).V) :
    adjoinedInducedEquiv P Fn M τ β hu ((MvPolynomial.C t : MvPolynomial ι T) • x) = τ t • adjoinedInducedEquiv P Fn M τ β hu x := by
  have h := AdjoinedEvaluationRep.evalCommuting_C (AdjoinedEvaluationRep.uE (indRep P Fn M) β) (AdjoinedEvaluationRep.commute_uE _ _ hu) (MvPolynomial.C (τ t))
    (show (indRep P Fn M).V from adjoinedInducedEquiv P Fn M τ β hu x)
  have h2 : (MvPolynomial.C (τ t) : MvPolynomial σ R) • (show (indRep P Fn M).V from adjoinedInducedEquiv P Fn M τ β hu x) =
      τ t • adjoinedInducedEquiv P Fn M τ β hu x := by
    show indA P Fn M (MvPolynomial.C (τ t)) (adjoinedInducedEquiv P Fn M τ β hu x) = _
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]; rfl
  refine Eq.trans ?_ (h.trans h2)
  show AdjoinedEvaluationRep.ev (indRep P Fn M) β hu (MvPolynomial.map ((MvPolynomial.C).comp τ) (MvPolynomial.C t)) _ = _
  rw [MvPolynomial.map_C]; rfl
theorem adjoinedInducedEquiv_X_smul (k : ι) (x : (wRep P Fn M τ β hu).V) :
    adjoinedInducedEquiv P Fn M τ β hu ((MvPolynomial.X k : MvPolynomial ι T) • x) = (β k).hom (adjoinedInducedEquiv P Fn M τ β hu x) := by
  show AdjoinedEvaluationRep.ev (indRep P Fn M) β hu (MvPolynomial.map ((MvPolynomial.C).comp τ) (MvPolynomial.X k)) x = _
  rw [MvPolynomial.map_X]
  unfold AdjoinedEvaluationRep.ev
  rw [evalCommuting_X]; rfl
end
end AdjoinedKernelOperators
end NearbyCycles
end
end
section

open ChangeOfWeight CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace NearbyCycles
namespace RestrictedKernelMap
open Classicality
section
variable {O B Γ 𝒢 σ : Type} [CommRing O] [CommRing B] [Group Γ] [Group 𝒢] (P : HeckeMonoidDatum Γ 𝒢 σ) (f : O →+* B) (a : FiniteCoefficientModule B P.Δ)

def endRestrictScalarsRingHom : Module.End B a.X →+* Module.End O (restrictScalarsModule₃ f a).X where
  toFun φ := resE f a φ
  map_one' := LinearMap.ext fun _ => rfl
  map_mul' _ _ := LinearMap.ext fun _ => rfl
  map_zero' := LinearMap.ext fun _ => rfl
  map_add' _ _ := LinearMap.ext fun _ => rfl
theorem endRestrictScalarsRingHom_inj {φ ψ : Module.End B a.X} (h : endRestrictScalarsRingHom P f a φ = endRestrictScalarsRingHom P f a ψ) : φ = ψ :=
  LinearMap.ext fun v => LinearMap.congr_fun h v
def kernelRestrictScalars (K : 𝒢 →₀ Module.End B a.X) : 𝒢 →₀ Module.End O (restrictScalarsModule₃ f a).X := K.mapRange (endRestrictScalarsRingHom P f a) (map_zero _)
theorem cosetSum_kernelRestrictScalars (K : 𝒢 →₀ Module.End B a.X) (c : 𝒢 ⧸ P.K) : cosetKernelSum P (restrictScalarsModule₃ f a) (kernelRestrictScalars P f a K) c = endRestrictScalarsRingHom P f a (cosetKernelSum P a K c) := by
  unfold cosetKernelSum kernelRestrictScalars
  rw [Finsupp.sum_mapRange_index (fun x => by split_ifs <;> simp), map_finsuppSum]
  refine Finsupp.sum_congr fun x _ => ?_
  split_ifs with h
  · rw [map_mul]; rfl
  · exact (map_zero _).symm
theorem kernelRestrictScalars_congr {K K' : 𝒢 →₀ Module.End B a.X} (h : KerEq P a K K') : KerEq P (restrictScalarsModule₃ f a) (kernelRestrictScalars P f a K) (kernelRestrictScalars P f a K') := fun c => by
  rw [cosetSum_kernelRestrictScalars, cosetSum_kernelRestrictScalars, h c]
theorem kernelRestrictScalars_single (x : 𝒢) (φ : Module.End B a.X) : kernelRestrictScalars P f a (Finsupp.single x φ) = Finsupp.single x (endRestrictScalarsRingHom P f a φ) := by
  unfold kernelRestrictScalars; exact Finsupp.mapRange_single
theorem kernelRestrictScalars_add (K K' : 𝒢 →₀ Module.End B a.X) : kernelRestrictScalars P f a (K + K') = kernelRestrictScalars P f a K + kernelRestrictScalars P f a K' := by
  unfold kernelRestrictScalars; exact Finsupp.mapRange_add (map_add _) K K'
def kernelRestrictScalarsAddHom : (𝒢 →₀ Module.End B a.X) →+ (𝒢 →₀ Module.End O (restrictScalarsModule₃ f a).X) where
  toFun := kernelRestrictScalars P f a
  map_zero' := by unfold kernelRestrictScalars; exact Finsupp.mapRange_zero
  map_add' := kernelRestrictScalars_add P f a
theorem kernelRestrictScalars_endConvolution (K K' : 𝒢 →₀ Module.End B a.X) : kernelRestrictScalars P f a (endConvolution P a K K') = endConvolution P (restrictScalarsModule₃ f a) (kernelRestrictScalars P f a K) (kernelRestrictScalars P f a K') := by
  show kernelRestrictScalarsAddHom P f a (endConvolution P a K K') = _
  unfold endConvolution
  rw [map_finsuppSum]
  conv_rhs => rw [kernelRestrictScalars, Finsupp.sum_mapRange_index (fun x => by simp)]
  refine Finsupp.sum_congr fun x _ => ?_
  rw [map_finsuppSum]
  conv_rhs => rw [kernelRestrictScalars, Finsupp.sum_mapRange_index (fun y => by simp)]
  refine Finsupp.sum_congr fun y _ => ?_
  show kernelRestrictScalars P f a _ = _
  rw [kernelRestrictScalars_single, map_mul]
theorem kernelU_restrictScalars (s : σ) : uOperatorKernel P (restrictScalarsModule₃ f a) s = kernelRestrictScalars P f a (uOperatorKernel P a s) := by
  show _ = kernelRestrictScalarsAddHom P f a _
  unfold uOperatorKernel
  rw [map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  show _ = kernelRestrictScalars P f a _
  rw [kernelRestrictScalars_single]; rfl
theorem isHk_kernelRestrictScalars {K : 𝒢 →₀ Module.End B a.X} (h : IsCommutingHeckeKernel P a K) : IsCommutingHeckeKernel P (restrictScalarsModule₃ f a) (kernelRestrictScalars P f a K) := by
  refine ⟨fun k hk => ?_, fun s => ?_⟩
  · have e : Finsupp.single k ((restrictScalarsModule₃ f a).act ⟨k, P.le k hk⟩) = kernelRestrictScalars P f a (Finsupp.single k (a.act ⟨k, P.le k hk⟩)) := by
      rw [kernelRestrictScalars_single]; rfl
    rw [e, ← kernelRestrictScalars_endConvolution]; exact kernelRestrictScalars_congr P f a (h.1 k hk)
  · rw [kernelU_restrictScalars, ← kernelRestrictScalars_endConvolution, ← kernelRestrictScalars_endConvolution]; exact kernelRestrictScalars_congr P f a (h.2 s)
end
end RestrictedKernelMap
end NearbyCycles
end
end
section

open ChangeOfWeight CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace NearbyCycles
namespace AdjoinedInducedModule
open Classicality
theorem adj (hK : T.KerLaw) {A R T' Γ 𝒢 σ ι : Type} [CommRing A] [CommRing R] [CommRing T'] [Group Γ] [Group 𝒢]
    (P : HeckeMonoidDatum Γ 𝒢 σ) (Fn : ModuleCat.{0} A ⥤ Rep.{0} R Γ) [Fn.Additive] (M : FiniteCoefficientModule A P.Δ) (τ : T' →+* R)
    (Zk : ι → 𝒢 →₀ Module.End A M.X) (hH : ∀ x, IsCommutingHeckeKernel P M (Zk x))
    (hC : ∀ x x', KerEq P M (endConvolution P M (Zk x) (Zk x')) (endConvolution P M (Zk x') (Zk x))) :
    ∃ (𝓜 : Rep.{0} (MvPolynomial ι T') Γ) (e : 𝓜.V ≃+ IndS P Fn M),
      (∀ γ x, e (𝓜.ρ γ x) = (show IndS P Fn M from (indRep P Fn M).ρ γ (e x))) ∧
      (∀ t x, e ((MvPolynomial.C t : MvPolynomial ι T') • x) = τ t • e x) ∧
      ∀ k x, (e ((MvPolynomial.X k : MvPolynomial ι T') • x)).1 = kernelConvolution P Fn M (Zk k) (e x).1 := by
  have H := hK A R Γ 𝒢 σ P Fn M
  choose β hβ using fun x => H.1 (Zk x) (hH x)
  have hu : ∀ a b, β a ≫ β b = β b ≫ β a := fun a b => by
    have h1 := (H.2.1 (Zk b) (Zk a) (β b) (β a) (hβ b) (hβ a)).2.1
    have h2 := (H.2.1 (Zk a) (Zk b) (β a) (β b) (hβ a) (hβ b)).2.1
    exact (H.2.1 _ _ _ _ h1 h2).1 (hC b a)
  refine ⟨AdjoinedKernelOperators.wRep P Fn M τ β hu, AdjoinedKernelOperators.adjoinedInducedEquiv P Fn M τ β hu, AdjoinedKernelOperators.adjoinedInducedEquiv_action P Fn M τ β hu, AdjoinedKernelOperators.adjoinedInducedEquiv_C_smul P Fn M τ β hu,
    fun k x => ?_⟩
  rw [AdjoinedKernelOperators.adjoinedInducedEquiv_X_smul]
  exact hβ k _
end AdjoinedInducedModule

theorem kernelModuleExists_holds : Classicality.InteriorCohomologyKernel.KernelModuleExists := by
  unfold Classicality.InteriorCohomologyKernel.KernelModuleExists Classicality.T.ForallBoundedGaloisData Classicality.T.AllF
  intro hK _ l _ E L _ _ q U _ _ F Z _ _ _ 𝒢 _ D n i K hH hE
  have := Z.Pkt.𝒞.add n
  obtain ⟨𝓜, e, h1, h2, h3⟩ := AdjoinedInducedModule.adj hK F.Pt (Z.Pkt.𝒞.F n) (Classicality.InteriorCohomologyKernel.aO D i)
    (algebraMap (F.𝒬t.T F.I n) (F.𝒬t.R F.I n)) (fun x => RestrictedKernelMap.kernelRestrictScalars F.Pt (algebraMap (LocalLiftingRing.OE E) (PolarisedDeformation.PS E 2)) (D.V.q i) (K x))
    (fun x => RestrictedKernelMap.isHk_kernelRestrictScalars _ _ _ (hH x))
    (fun x x' => by rw [← RestrictedKernelMap.kernelRestrictScalars_endConvolution, ← RestrictedKernelMap.kernelRestrictScalars_endConvolution]; exact RestrictedKernelMap.kernelRestrictScalars_congr _ _ _ (hE x x'))
  exact ⟨𝓜, e, ⟨h1, h2, h3⟩⟩
end NearbyCycles
end
end

import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.CohomologyBounds.ProductRetract
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.EquivariantCochains.GeometricDatumPullback
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.IntegralDuality.LevelChangeMap
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryLevels.AnnihilatedModules
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.EquivariantCochains.BijectivityViaCocycles
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Annihilators.TorsionCoefficients
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.EquivariantCochains.PrismHomotopy
section

noncomputable section
namespace IntegralDuality

theorem valuationKernelBounds_of_indBd_packG (hI : IndBd) (hPk : GLLevelSPartGeometry) : Classicality.T.KernelCharacterBounds :=
  UnitLevelBound.valuationKernelBounds_of_pullG_cmp_unitLev hI hPk geometricDatum_pullback_holds cmp UnitLevelBound.unitLev

end IntegralDuality

end
end
section

open CategoryTheory ChangeOfWeight
open scoped Classical

noncomputable section
namespace IntegralDuality
namespace UnipotentCohomologyComparison
section
variable {T Γ Γ' : Type} [CommRing T] [Group Γ] [Group Γ'] (π : Γ →* Γ')

def mA : Mor (InvariantDownwardFamily.all : InvariantDownwardFamily π.ker Unit).fr (InvariantDownwardFamily.emp : InvariantDownwardFamily π.ker Unit).fr (InvariantDownwardFamily.all : InvariantDownwardFamily π.ker π.ker) InvariantDownwardFamily.emp where
  φ := MonoidHom.id _
  ψ := Prod.fst
  eqv _ _ := rfl
  hA _ _ := trivial
  hB _ _ h := h.elim
def mB : Mor (InvariantDownwardFamily.all : InvariantDownwardFamily π.ker π.ker) InvariantDownwardFamily.emp (InvariantDownwardFamily.all : InvariantDownwardFamily π.ker Unit).fr (InvariantDownwardFamily.emp : InvariantDownwardFamily π.ker Unit).fr where
  φ := MonoidHom.id _
  ψ g := (g, ())
  eqv _ _ := rfl
  hA _ _ := trivial
  hB _ _ h := h.elim

def idR (N : Rep.{0} T Γ) : Rep.res (MonoidHom.id π.ker) (Rep.res π.ker.subtype N) ⟶ Rep.res π.ker.subtype N :=
  Rep.ofHom ⟨LinearMap.id, fun _ => rfl⟩
def cA (N : Rep.{0} T Γ) : NonnegCochainMap (Classicality.uC π N) (Classicality.cyC (InvariantDownwardFamily.all : InvariantDownwardFamily π.ker Unit) InvariantDownwardFamily.emp (Rep.res π.ker.subtype N)) where
  f j := (mA π).pull (idR π N) j
  comm j v := ((mA π).pull_d (idR π N) j v).symm
def cB (N : Rep.{0} T Γ) : NonnegCochainMap (Classicality.cyC (InvariantDownwardFamily.all : InvariantDownwardFamily π.ker Unit) InvariantDownwardFamily.emp (Rep.res π.ker.subtype N)) (Classicality.uC π N) where
  f j := (mB π).pull (idR π N) j
  comm j v := ((mB π).pull_d (idR π N) j v).symm

theorem cochainComparison_val (N : Rep.{0} T Γ) (j : ℕ) (v : (Classicality.uC π N).X j) (y) : ((cA π N).f j v).1 y = v.1 fun i => (y i).1 := by
  show (if _ then _ else _) = _
  exact if_pos trivial
theorem cB_f_apply (N : Rep.{0} T Γ) (j : ℕ) (v : (Classicality.cyC (InvariantDownwardFamily.all : InvariantDownwardFamily π.ker Unit) InvariantDownwardFamily.emp (Rep.res π.ker.subtype N)).X j) (y) :
    ((cB π N).f j v).1 y = v.1 fun i => (y i, ()) := by
  show (if _ then _ else _) = _
  exact if_pos trivial

theorem inducedCohomologyMap_iff {N N' : Rep.{0} T Γ} (f : N ⟶ N') (b : ℕ) : Function.Bijective (Classicality.hm (Classicality.uM π f 1) b) ↔
    Function.Bijective (Classicality.hm (Classicality.coefficientChangeMap (InvariantDownwardFamily.all : InvariantDownwardFamily π.ker Unit) InvariantDownwardFamily.emp ((Rep.resFunctor π.ker.subtype).map f)) b) :=
  CocycleBijectivityCriterion.transfer _ _ (cA π N) (cB π N) (cA π N') (cB π N') b
    (fun v => Subtype.ext (funext fun y => (cB_f_apply π N b _ y).trans (cochainComparison_val π N b v _)))
    (fun v => Subtype.ext (funext fun y => (cochainComparison_val π N b _ y).trans ((cB_f_apply π N b v _).trans
      (congrArg v.1 (funext fun i => Prod.ext rfl (Subsingleton.elim _ _))))))
    (fun v => Subtype.ext (funext fun y => (cB_f_apply π N' b _ y).trans (cochainComparison_val π N' b v _)))
    (fun v => Subtype.ext (funext fun y => (cochainComparison_val π N' b _ y).trans ((cB_f_apply π N' b v _).trans
      (congrArg v.1 (funext fun i => Prod.ext rfl (Subsingleton.elim _ _))))))
    (fun v => Subtype.ext (funext fun y => (KernelQuasiIsoReduction.coefficientChangeMap_val₂ _ _ _ b _ y).trans ((congrArg f.hom (cochainComparison_val π N b v y)).trans
      ((KernelQuasiIsoReduction.uM_one_f_apply π f b v _).symm.trans (cochainComparison_val π N' b _ y).symm))))

theorem gc_iff {K : Type} [Group K] {M M' : Rep.{0} T K} (u : M ⟶ M') (n : ℕ) :
    Function.Bijective ((groupCohomology.functor T K n).map u).hom ↔
      Function.Bijective (coefMap (InvariantDownwardFamily.all : InvariantDownwardFamily K Unit) InvariantDownwardFamily.emp u n) := by
  have sq : coefMap (InvariantDownwardFamily.all : InvariantDownwardFamily K Unit) InvariantDownwardFamily.emp u n ∘ toBd (Y := Unit) InvariantDownwardFamily.all M n =
      toBd (Y := Unit) InvariantDownwardFamily.all M' n ∘ ((groupCohomology.functor T K n).map u).hom := funext fun x =>
    mapLaw.2.2 K K Unit Unit T InvariantDownwardFamily.all InvariantDownwardFamily.all M M' (Mor.ofLe (fun _ h => h) fun _ _ h => h) u n x
  have t1 := cmp_of elem K Unit T InvariantDownwardFamily.all InvariantDownwardFamily.all M ⟨()⟩ n
  have t2 := cmp_of elem K Unit T InvariantDownwardFamily.all InvariantDownwardFamily.all M' ⟨()⟩ n
  refine (Function.Bijective.of_comp_iff' t2 _).symm.trans ?_
  rw [← sq]
  exact Function.Bijective.of_comp_iff _ t1
end

theorem uCmp : KilledModuleQuasiIsoStatements.KernelCochainComparison := by
  intro T Γ Γ' _ _ _ π N N' f b
  exact (gc_iff _ b).trans ((CocycleBijectivityCriterion.bijective_coefficientChangeMap_iff_coefMap _ _ elem _ b).symm.trans (inducedCohomologyMap_iff π f b).symm)
end UnipotentCohomologyComparison
end IntegralDuality
end
end
section

open ChangeOfWeight CategoryTheory
open IwahoriModel (Rank)
open IwahoriModel.VH (siegel)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace UnipotentQuasiIso
section
variable {A Γ 𝒢 σ : Type} [CommRing A] [Group Γ] [Group 𝒢] {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ n, CommRing (R n)]
  {𝒳 𝒴 : Classicality.PrimeToPFunctor A Γ U R}
theorem ind_inj (τ' : ∀ n X, ((𝒳.F n).obj X).V →+ ((𝒴.F n).obj X).V) (P : Classicality.HeckeMonoidDatum Γ 𝒢 σ) (n : ℕ) (a : FiniteCoefficientModule A P.Δ)
    (f : Classicality.indRep P (𝒳.F n) a ⟶ Classicality.indRep P (𝒴.F n) a) (hi : Function.Injective (τ' n (ModuleCat.of A a.X)))
    (hv : ∀ (v : Classicality.IndS P (𝒳.F n) a) g, (show Classicality.IndS P (𝒴.F n) a from f.hom v).1 g = τ' n _ (v.1 g)) :
    Function.Injective f.hom := by
  intro v w e
  refine Subtype.ext (funext fun g => hi ?_)
  have h1 := hv v g
  have h2 := hv w g
  rw [e] at h1
  exact h1.symm.trans h2
end

theorem unipotentQuasiIsoKilled_of (hK : KilledModuleQuasiIsoStatements.BijectiveOnAnnihilatedModules) : Classicality.UnipotentQuasiIsoStatements.UnipotentQuasiIsoKilled := by
  intro _ L _ _ l q _ U Λ Λ₂ S Jl Jt 𝒬t 𝒬₂ twistedPlaceIndex ix₂ O E _ _ _ _ Lc pv κ 𝒢 h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
    O' A Z₁ σ _ _ _ _ _ b J h η c Pk₁ Pk₀ τC τ P hZ hη hl hKM hU hr
  have hk := hK L l q U Λ Λ₂ S Jl Jt 𝒬t 𝒬₂ twistedPlaceIndex ix₂ O E Lc pv κ 𝒢 h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ O' A Z₁ σ b J h η c Pk₁ Pk₀ τC τ P
    hZ hη hl hKM hU hr
  have hI : Pk₁.𝒟.I = J := by rw [Pk₁.hD.I, Pk₁.hE.I, Pk₁.hC.I]
  have hτ : ∀ n (X : ModuleCat.{0} A), Finite X → (Pk₁.𝒟.I • ⊤ : Submodule A X) = ⊥ → Function.Injective (τ n X) := by
    intro n X hX hJ x y hxy
    have hηX : ∀ i (v : X), η i • v = 0 := fun i v => by
      have : η i • v ∈ (Pk₁.𝒟.I • ⊤ : Submodule A X) := Submodule.smul_mem_smul (by rw [hI]; exact hη i) Submodule.mem_top
      rw [hJ] at this
      exact (Submodule.mem_bot A).1 this
    refine (Pk₁.g_inj n X hX hηX).1 (funext fun z₁ => ?_)
    obtain ⟨z, rfl⟩ := hZ.sur z₁
    have e := congrFun ((hKM.lev n X hX hηX x).symm.trans ((congrArg (Pk₀.g n X) hxy).trans (hKM.lev n X hX hηX y))) z
    simpa [Classicality.kernelSum] using e
  refine ⟨fun n a f ha hv j => ?_, fun n a f ha hv j => ?_⟩
  · exact KernelQuasiIsoReduction.quasiIsoOfKernelBijective_of_uCmp UnipotentCohomologyComparison.uCmp _ _ _ _ _ 𝒢.π 𝒢.s _ _ _ _ _ _ f (InflatedFamilies.inflation_proper_subspaces 𝒢)
      (ind_inj τ _ n a f (hτ n _ a.fin ha) hv) (hk n a f ha hv) j
  · exact KernelQuasiIsoReduction.quasiIsoOfKernelBijective_of_uCmp UnipotentCohomologyComparison.uCmp _ _ _ _ _ 𝒢.π 𝒢.s _ _ _ _ _ _ f (InflatedFamilies.inflation_no_boundary 𝒢)
      (ind_inj τ _ n a f (hτ n _ a.fin ha) hv) (hk n a f ha hv) j
end UnipotentQuasiIso
end IntegralDuality
end
end
section

namespace IntegralDuality
theorem unipotentQuasiIsoKilled_of (hK : KilledModuleQuasiIsoStatements.BijectiveOnAnnihilatedModules) : Classicality.UnipotentQuasiIsoStatements.UnipotentQuasiIsoKilled := UnipotentQuasiIso.unipotentQuasiIsoKilled_of hK
end IntegralDuality

end

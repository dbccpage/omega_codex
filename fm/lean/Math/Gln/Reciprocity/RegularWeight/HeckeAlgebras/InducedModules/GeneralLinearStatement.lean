import Gln.Reciprocity.RegularWeight.AutomorphicForms.BoundaryCohomology.InducedPolynomialModule
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.InducedModules.LevelChangedAtSplitPlaces

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl transl)
open NormFunctor (LvJ IwahoriPowerSubgroupPi)
open Classicality Classicality.T
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace GeneralLinearInducedInput
def InducedModuleLevel {L : Fld} [NumberField L] {l q m : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U} (𝒬 : GlobalLevelData Λ m (GLa L m)) {𝒢 σ : Type}
    [Group 𝒢] (P : HeckeMonoidDatum (GLq L m) 𝒢 σ) (jp : GLa L m →* 𝒢) (n : ℕ) : Subgroup (GLa L m) :=
  (𝒬.D n).lev (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)) ⊓ P.K.comap jp

theorem jp_mem_of_mem_kg {L : Fld} [NumberField L] {l q m : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U} (𝒬 : GlobalLevelData Λ m (GLa L m)) {𝒢 σ : Type}
    [Group 𝒢] (P : HeckeMonoidDatum (GLq L m) 𝒢 σ) (jp : GLa L m →* 𝒢) (n : ℕ) : ∀ k ∈ InducedModuleLevel 𝒬 P jp n, jp k ∈ P.K := fun _ hk => hk.2
end GeneralLinearInducedInput

def GeneralLinearInducedModule : Prop := ForallGLData fun L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp =>
  ∀ a : FiniteCoefficientModule A P.Δ, ∃ (k₀ : ℕ) (mm₀ : Pl L → ℕ), ∀ n, (J ^ Λ.κ n • ⊤ : Submodule A a.X) = ⊥ →
    (∀ v : a.X, (l : A) ^ k₀ • v = 0) ∧
    ∃ ev : (indRep P (Pk.𝒞.F n) a).V →+ (GLa L m → a.X),
      AutomorphicCohomology.IsInducedFunctionModule (rationalToAdelicGL₅ L m) (GeneralLinearInducedInput.InducedModuleLevel 𝒬 P jp n) (IntegralDuality.FunctionModelKernelOperator.kap P a jp _ (GeneralLinearInducedInput.jp_mem_of_mem_kg 𝒬 P jp n)) (indRep P (Pk.𝒞.F n) a) ev ∧
      (∀ (i : 𝒬.I n) x g, ev ((C (𝒬.op J n i) : MvPolynomial σ (𝒬.R J n)) • x) g =
        transl a.X (dbl ℤ (localToAdelicGL (ix n i).1) (SymplecticTransfer.IntegralGLSubgroup (ix n i).1 (Fin m))
          (if (ix n i).2.2 then UnitaryTraceFormula.tk (ix n i).1 m (ix n i).2.1 else (UnitaryTraceFormula.tk (ix n i).1 m (ix n i).2.1)⁻¹)) (ev x) g) ∧
      ∀ (Sn : Finset (Pl L)) (mm : Pl L → ℕ), S ⊆ Sn → (∀ i, Λ.w n i ∈ Sn) → (∀ w ∈ S, mm₀ w ≤ mm w) →
        (∀ i, 1 ≤ mm (Λ.w n i)) →
        AutomorphicCohomology.LevelAnnihilationClasses.kmm m Sn mm ≤ GeneralLinearInducedInput.InducedModuleLevel 𝒬 P jp n ∧
        ((AutomorphicCohomology.LevelAnnihilationClasses.kmm m Sn mm).subgroupOf (GeneralLinearInducedInput.InducedModuleLevel 𝒬 P jp n)).Normal ∧
        ∀ k : GeneralLinearInducedInput.InducedModuleLevel 𝒬 P jp n, k.1 ∈ AutomorphicCohomology.LevelAnnihilationClasses.kmm m Sn mm → IntegralDuality.FunctionModelKernelOperator.kap P a jp _ (GeneralLinearInducedInput.jp_mem_of_mem_kg 𝒬 P jp n) k = 1
end IntegralDuality

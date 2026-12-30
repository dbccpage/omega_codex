import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryLevels.VanishingForNorms
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriHecke.BruhatDecomposition
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.CohomologyBounds.ProductRetract
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryCuspForms.RestrictionAndNorms
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.TranslationRepresentation
import Mathlib.Tactic.Group
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryLevels.ExactQuotient
section

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
open ChangeOfWeight Classicality
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq localToAdelicGL rationalToAdelicGL₅)
open NormFunctor (LvJ levelAwayFromPrime IwahoriPowerSubgroupPi piQ permElementPi diamondElementPi)
open scoped Classical

namespace IntegralDuality
namespace CharacterTwistAssembly
open VariableScaling TwistOnInvariants TwistMapsInverse
variable {L : Fld} [NumberField L] {m l q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U} {𝒬 : GlobalLevelData Λ m (GLa L m)}
  {Jl : LvJ L m} {ix : ∀ n, 𝒬.I n → Pl L × ℕ × Bool} {O : Type} [CommRing O] (χ : GLa L m →* Oˣ)
  (hd : GeneralLinearGlobalData 𝒬 Jl ix) (hχ : ∀ g ∈ levelAwayFromPrime l Jl, χ g = 1)
include hd hχ
theorem chi_K {g : GLa L m} (hg : g ∈ 𝒬.K) : χ g = 1 := hχ g (hd.K ▸ hg)
theorem character_eq_one_of_mem_KQ (n : ℕ) {h} (hh : h ∈ NormFunctor.MaximalCompactAtQ (Λ.w n) m) : χ ((𝒬.D n).j h) = 1 := chi_K χ hd hχ ((𝒬.D n).jK h hh)
theorem character_eq_on_doubleCoset (n : ℕ) {g} {Y : Multiset (GLa L m)} (hY : (𝒬.D n).IsDoubleCosetList (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)) g Y) :
    ∀ h ∈ Y, χ h = χ ((𝒬.D n).j g) := by
  obtain ⟨Zs, rfl, hZ1, -⟩ := hY
  intro h hh
  obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hh
  obtain ⟨c, hc, c', hc', rfl⟩ := hZ1 z hz
  have k1 : IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n) ≤ NormFunctor.MaximalCompactAtQ (Λ.w n) m := (NormFunctor.PermutationDoubleCosets.iwahoriPowerSubgroupPi_le_iwahoriPi _).trans NormFunctor.PermutationDoubleCosets.iwahoriPi_le_maximalCompactAtQ
  rw [map_mul, map_mul, map_mul, map_mul, character_eq_one_of_mem_KQ χ hd hχ n (k1 hc), character_eq_one_of_mem_KQ χ hd hχ n (k1 hc'), one_mul, mul_one]
theorem twH {A : Type} [CommRing A] [Algebra O A] (J : Ideal A) (d : ∀ n, 𝒬.I n → Oˣ) (x : ℕ → Fin q → Oˣ)
    (hOp : ∀ n i, ∀ h ∈ 𝒬.X n i, χ h = (d n i)⁻¹)
    (hUp : ∀ n (i : Fin q) (S : Finset (Fin m)) (Y : Multiset (GLa L m)), (𝒬.D n).IsDoubleCosetList (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)) (piQ (Λ.π n) i S) Y →
      ∀ h ∈ Y, χ h = x n i ^ S.card) :
    TwistHypotheses 𝒬 J (fun z : AdelicGLBiSet L m => χ z) (fun n => rhoH 𝒬 J n (d n) (x n)) d x (fun γ => (χ (rationalToAdelicGL₅ L m γ))⁻¹) where
  k n k hk z := by
    show χ ((show GLa L m from z) * (MonoidHom.id _ k)⁻¹) = χ z
    rw [map_mul, map_inv, MonoidHom.id_apply, chi_K χ hd hχ (Subgroup.mem_inf.1 hk).1, inv_one, mul_one]
  op n i h hh z := by
    show χ ((show GLa L m from z) * (MonoidHom.id _ h⁻¹)⁻¹) = (d n i)⁻¹ * χ z
    rw [MonoidHom.id_apply, inv_inv, map_mul, hOp n i h hh, mul_comm]
  diamondInvariant n y z := by
    show χ ((show GLa L m from z) * (MonoidHom.id _ ((𝒬.D n).j (diamondElementPi (Λ.u n) y))⁻¹)⁻¹) = χ z
    rw [MonoidHom.id_apply, inv_inv, map_mul, character_eq_one_of_mem_KQ χ hd hχ n (NormFunctor.PermutationDoubleCosets.iwahoriPi_le_maximalCompactAtQ (NormFunctor.AntitoneHeckeRelation.diamondElementPi_mem_iwahoriPi (fun i => (Λ.tw n i).unit) y)),
      mul_one]
  upOperator n y Y hY h hh z := by
    show χ ((show GLa L m from z) * (MonoidHom.id _ h⁻¹)⁻¹) = _
    rw [MonoidHom.id_apply, inv_inv, map_mul, hUp n y.1 _ Y hY h hh, mul_comm]
  weylOperator₃ n σ Y hY h hh z := by
    show χ ((show GLa L m from z) * (MonoidHom.id _ h⁻¹)⁻¹) = χ z
    rw [MonoidHom.id_apply, inv_inv, map_mul, character_eq_on_doubleCoset χ hd hχ n hY h hh, character_eq_one_of_mem_KQ χ hd hχ n (NormFunctor.PermutationDoubleCosets.permElementPi_mem σ), mul_one]
  gam γ z := by
    show χ (rationalToAdelicGL₅ L m γ⁻¹ * (show GLa L m from z)) = (χ (rationalToAdelicGL₅ L m γ))⁻¹ * χ z
    rw [map_mul, map_inv, map_inv]
  ro n a := rho_o 𝒬 J n (d n) (x n) a
  rd n y := rho_del 𝒬 J n (d n) (x n) y
  rt n y := rho_t 𝒬 J n (d n) (x n) y
  rp n i := rho_op 𝒬 J n (d n) (x n) i
  rw n w r := rho_w 𝒬 J n (d n) (x n) w r
end CharacterTwistAssembly
end IntegralDuality

open ChangeOfWeight Classicality MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq localToAdelicGL rationalToAdelicGL₅)
open NormFunctor (LvJ levelAwayFromPrime IwahoriPowerSubgroupPi piQ permElementPi diamondElementPi)
open scoped Classical

namespace IntegralDuality
namespace CharacterTwistAssembly
open VariableScaling TwistOnInvariants TwistMapsInverse TwistMapsInverse ConeAnnihilationTwist CharacterTwistAssembly
theorem twist_of (hOp : CharacterOnCosets.ChiOp) (hUp : CharacterOnCosets.CharacterCosetProduct) : T.Twist := by
  intro L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp hm hd hJ hA hη hl χ χp c' Pk' x hχ hγ hx hc
  let d : ∀ n, 𝒬.I n → Oˣ := fun n i => (χ (localToAdelicGL (ix n i).1 (if (ix n i).2.2 then UnitaryTraceFormula.tk (ix n i).1 m (ix n i).2.1
    else (UnitaryTraceFormula.tk (ix n i).1 m (ix n i).2.1)⁻¹)))⁻¹
  have hOp1 : ∀ (χ' : GLa L m →* Oˣ), (∀ g ∈ levelAwayFromPrime l Jl, χ' g = 1) → ∀ n i, ∀ g ∈ 𝒬.X n i, χ' g = χ' (localToAdelicGL (ix n i).1
      (if (ix n i).2.2 then UnitaryTraceFormula.tk (ix n i).1 m (ix n i).2.1 else (UnitaryTraceFormula.tk (ix n i).1 m (ix n i).2.1)⁻¹)) :=
    fun χ' h' => hOp L m l q U Λ 𝒬 Jl ix O χ' hm hd h'
  have hχ' : ∀ g ∈ levelAwayFromPrime l Jl, χ⁻¹ g = 1 := fun g hg => by rw [MonoidHom.inv_apply, hχ g hg, inv_one]
  have H := twH χ hd hχ J d x (fun n i g hg => by rw [inv_inv]; exact hOp1 χ hχ n i g hg)
    (fun n i S Y hY g hg => by rw [hUp L m l q U Λ 𝒬 Jl ix O χ hm hd hχ n i S Y hY g hg]; simp [hx])
  have H' := twH χ⁻¹ hd hχ' J (fun n i => (d n i)⁻¹) (fun n i => (x n i)⁻¹)
    (fun n i g hg => by rw [inv_inv, hOp1 χ⁻¹ hχ' n i g hg, MonoidHom.inv_apply])
    (fun n i S Y hY g hg => by
      rw [hUp L m l q U Λ 𝒬 Jl ix O χ⁻¹ hm hd hχ' n i S Y hY g hg]; simp [hx])
  have hP : ∀ n z, rhoH 𝒬 J n (d n) (x n) (𝒬.P J η c n z) = 𝒬.P J η c' n z :=
    fun n z => rho_fam 𝒬 J n (d n) (x n) η c c' (fun z a => hc n z a) z
  have hP' : ∀ n z, rhoH 𝒬 J n (fun i => (d n i)⁻¹) (fun i => (x n i)⁻¹) (𝒬.P J η c' n z) = 𝒬.P J η c n z :=
    fun n z => by rw [← hP]; exact (twistRingEquiv₃ 𝒬 J n (d n) (x n)).symm_apply_apply _
  have hψ : ∀ z : GLa L m, (χ⁻¹ : GLa L m →* Oˣ) z * χ z = 1 := fun z => by rw [MonoidHom.inv_apply, inv_mul_cancel]
  have hψ' : ∀ z : GLa L m, χ z * (χ⁻¹ : GLa L m →* Oˣ) z = 1 := fun z => by rw [MonoidHom.inv_apply, mul_inv_cancel]
  let κ : 𝒢 →* Aˣ := (Units.map (algebraMap O A : O →* A)).comp χp
  have hκι : ∀ γ, χ (rationalToAdelicGL₅ L m γ) = (χp (P.ι γ))⁻¹ := fun γ => eq_inv_of_mul_eq_one_left (hγ γ)
  refine ⟨fun n => twistRingEquiv₃ 𝒬 J n (d n) (x n), fun n => twistInvariantsEquiv 𝒬 J n (d n) (x n), fun n r => rfl,
    fun n a => rho_o 𝒬 J n (d n) (x n) a, fun n z => ⟨rho_del 𝒬 J n (d n) (x n) z, rho_t 𝒬 J n (d n) (x n) z⟩,
    fun n i => rho_op 𝒬 J n (d n) (x n) i, ?_⟩
  intro Y _ 𝒜 ℬ M θ j b
  let χΔ : P.Δ →* A := (algebraMap O A : O →* A).comp ((Units.coeHom O).comp (χp⁻¹.comp P.Δ.subtype))
  have hL : ∀ i δ v, ((twP χΔ M).q i).act δ ((LinearMap.id : (M.q i).X →ₗ[A] ((twP χΔ M).q i).X) v) =
      (((κ (δ : 𝒢))⁻¹ : Aˣ) : A) • (LinearMap.id : (M.q i).X →ₗ[A] ((twP χΔ M).q i).X) ((M.q i).act δ v) := fun i δ v => by
    induction v using Submodule.Quotient.induction_on with
    | H w =>
      have hc : χΔ δ = (((κ (δ : 𝒢))⁻¹ : Aˣ) : A) := by simp [χΔ, κ]
      exact congrArg (fun a : A => (Submodule.Quotient.mk (a • M.act δ w) : M.X ⧸ M.F i)) hc
  have hL' : ∀ i δ v, (M.q i).act δ ((LinearMap.id : ((twP χΔ M).q i).X →ₗ[A] (M.q i).X) v) =
      ((((κ⁻¹ : 𝒢 →* Aˣ) (δ : 𝒢))⁻¹ : Aˣ) : A) • (LinearMap.id : ((twP χΔ M).q i).X →ₗ[A] (M.q i).X) (((twP χΔ M).q i).act δ v) :=
    fun i δ v => by
    induction v using Submodule.Quotient.induction_on with
    | H w =>
      have hc : ((((κ⁻¹ : 𝒢 →* Aˣ) (δ : 𝒢))⁻¹ : Aˣ) : A) * χΔ δ = 1 := by
        simp [χΔ, κ]; rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
      have e : M.act δ w = ((((κ⁻¹ : 𝒢 →* Aˣ) (δ : 𝒢))⁻¹ : Aˣ) : A) • χΔ δ • M.act δ w := by rw [smul_smul, hc, one_smul]
      exact congrArg (fun v => (Submodule.Quotient.mk v : M.X ⧸ M.F i)) e
  let ρF : ∀ n, 𝒬.WeylInvariantLevelRing J n →+* 𝒬.WeylInvariantLevelRing J n := fun n => (twistInvariantsEquiv 𝒬 J n (d n) (x n) : 𝒬.WeylInvariantLevelRing J n →+* 𝒬.WeylInvariantLevelRing J n)
  let ρB : ∀ n, 𝒬.WeylInvariantLevelRing J n →+* 𝒬.WeylInvariantLevelRing J n := fun n => (twistInvariantsEquiv 𝒬 J n (fun i => (d n i)⁻¹) (fun i => (x n i)⁻¹) : 𝒬.WeylInvariantLevelRing J n →+* 𝒬.WeylInvariantLevelRing J n)
  have hBF : ∀ n, (ρB n).comp (ρF n) = RingHom.id _ := fun n =>
    RingHom.ext fun r => Subtype.ext ((twistRingEquiv₃ 𝒬 J n (d n) (x n)).symm_apply_apply r.1)
  have hFB : ∀ n, (ρF n).comp (ρB n) = RingHom.id _ := fun n =>
    RingHom.ext fun r => Subtype.ext ((twistRingEquiv₃ 𝒬 J n (d n) (x n)).apply_symm_apply r.1)
  have hnF : ∀ n {X Y : ModuleCat.{0} A} (f : X ⟶ Y) v, tD Pk Pk' H hP n Y (((Pk.𝒟.F n).map f).hom v) =
      ((Pk'.𝒟.F n).map f).hom (tD Pk Pk' H hP n X v) := fun n X Y f v => tD_naturality Pk Pk' H hP n f v
  have hnB : ∀ n {X Y : ModuleCat.{0} A} (f : X ⟶ Y) v, tD Pk' Pk H' hP' n Y (((Pk'.𝒟.F n).map f).hom v) =
      ((Pk.𝒟.F n).map f).hom (tD Pk' Pk H' hP' n X v) := fun n X Y f v => tD_naturality Pk' Pk H' hP' n f v
  have hsF : ∀ n X (r : 𝒬.WeylInvariantLevelRing J n) v, tD Pk Pk' H hP n X (r • v) = ρF n r • tD Pk Pk' H hP n X v :=
    fun n X r v => tD_smul Pk Pk' H hP n X r _ rfl v
  have hsB : ∀ n X (r : 𝒬.WeylInvariantLevelRing J n) v, tD Pk' Pk H' hP' n X (r • v) = ρB n r • tD Pk' Pk H' hP' n X v :=
    fun n X r v => tD_smul Pk' Pk H' hP' n X r _ rfl v
  have hrF : ∀ n X γ v, tD Pk Pk' H hP n X (((Pk.𝒟.F n).obj X).ρ γ v) = fm (Pk'.𝒟.F n)
      ((((κ (P.ι γ))⁻¹ : Aˣ) : A) • (LinearMap.id : X →ₗ[A] X)) (((Pk'.𝒟.F n).obj X).ρ γ (tD Pk Pk' H hP n X v)) := by
    intro n X γ v
    rw [tD_rho_eq_smul_rho, Pk'.𝒟.smul]
    congr 2
    simp [κ, hκι]
  have hrB : ∀ n X γ v, tD Pk' Pk H' hP' n X (((Pk'.𝒟.F n).obj X).ρ γ v) = fm (Pk.𝒟.F n)
      (((((κ⁻¹ : 𝒢 →* Aˣ) (P.ι γ))⁻¹ : Aˣ) : A) • (LinearMap.id : X →ₗ[A] X)) (((Pk.𝒟.F n).obj X).ρ γ (tD Pk' Pk H' hP' n X v)) := by
    intro n X γ v
    rw [tD_rho_eq_smul_rho, Pk.𝒟.smul]
    congr 2
    simp [κ, hκι]
  have huu : ∀ n X v, tD Pk' Pk H' hP' n X (tD Pk Pk' H hP n X v) = v := fun n X v => tD_left_inverse Pk Pk' H hP H' hP' (fun z => hψ z) n X v
  have huu' : ∀ n X v, tD Pk Pk' H hP n X (tD Pk' Pk H' hP' n X v) = v := fun n X v => tD_left_inverse Pk' Pk H' hP' H hP (fun z => hψ' z) n X v
  have hκ1 : ∀ g, (((κ⁻¹ : 𝒢 →* Aˣ) g : Aˣ) : A) * κ g = 1 := fun g => by rw [MonoidHom.inv_apply, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hκ2 : ∀ g, ((κ g : Aˣ) : A) * (κ⁻¹ : 𝒢 →* Aˣ) g = 1 := fun g => by rw [MonoidHom.inv_apply, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  let LF : ∀ i, (M.q i).X →ₗ[A] ((twP χΔ M).q i).X := fun i => LinearMap.id
  let LB : ∀ i, ((twP χΔ M).q i).X →ₗ[A] (M.q i).X := fun i => LinearMap.id
  let TF := twistedTowerMap P 𝒜 ℬ ρF (tD Pk Pk' H hP) hnF hsF κ hrF LF hL
  let TB := twistedTowerMap P 𝒜 ℬ ρB (tD Pk' Pk H' hP') hnB hsB κ⁻¹ hrB LB hL'
  have hGF : ∀ n i j v, TB.f n i j (TF.f n i j v) = v :=
    fun n i j v => twistedTowerMap_left_inverse P 𝒜 ℬ ρF _ hnF hsF κ hrF LF hL ρB _ hnB κ⁻¹ LB hL' huu hκ1 (fun i v => rfl) hsB hrB n i j v
  have hFG : ∀ n i j v, TF.f n i j (TB.f n i j v) = v :=
    fun n i j v => twistedTowerMap_left_inverse P 𝒜 ℬ ρB _ hnB hsB κ⁻¹ hrB LB hL' ρF _ hnF κ LF hL huu' hκ2 (fun i v => rfl) hsF hrF n i j v
  refine kil_cone_iff_of_semilinear_inverse TF TB hGF hFG
    θ _ (fun n => rfl) (fun n => ?_) b _ (fun n => rfl) (fun n => ?_) j
  · show θ n = MvPolynomial.map (ρB n) (MvPolynomial.map (ρF n) (θ n))
    rw [MvPolynomial.map_map, hBF, MvPolynomial.map_id]
  · show b n = MvPolynomial.map (ρB n) (MvPolynomial.map (ρF n) (b n))
    rw [MvPolynomial.map_map, hBF, MvPolynomial.map_id]
end CharacterTwistAssembly
end IntegralDuality
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa siegel)
open NormFunctor (IwahoriPowerSubgroupPi permElementPi)
open Classicality Classicality.T Classicality.SectionRestrictionMapDefs
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace ClassSurjectivity

theorem surjective_cast_comp {α β γ : Type} (e : α = β) (f : γ → α) (hf : Function.Surjective f) :
    Function.Surjective fun x => cast e (f x) := by
  subst e; exact hf

theorem clsE_surjective {F : Type} [Field F] [NumberField F] {l q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {m : ℕ}
    {ℋ : Type} [Group ℋ] {𝒬 : GlobalLevelData Λ m ℋ} {A : Type} [CommRing A] {J : Ideal A} {Γ : Type} [Group Γ]
    {𝒞 ℰ : PrimeToPFunctor A Γ U (𝒬.R J)} {M : ℕ → ℕ} {P : ∀ n, PlaceRankIndex q m → 𝒬.R J n} (h : IsElim 𝒞 ℰ M (𝒬.δ J) P) (n : ℕ)
    (X : ModuleCat.{0} A) : Function.Surjective (eliminationClass h n X) :=
  surjective_cast_comp _ _ (Submodule.Quotient.mk_surjective _)

theorem heq_sum {A : Type} [CommRing A] {J : Ideal A} {X : ModuleCat.{0} A} {k₁ k₂ : ℕ} (hk : k₁ = k₂) {ι : Type}
    (s : Multiset ι) (f : ι → (Classicality.moduleReductionFunctor (J ^ k₁)).obj X) (f' : ι → (Classicality.moduleReductionFunctor (J ^ k₂)).obj X) (hf : ∀ i, HEq (f i) (f' i)) :
    HEq (s.map f).sum (s.map f').sum := by
  subst hk; rw [show f = f' from funext fun i => eq_of_heq (hf i)]

section
variable [Rank] {L : Fld} [NumberField L] [IsCMField L] {l q : ℕ} [Fact l.Prime] {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U}
  {Λ₂ : AuxiliaryLocalData L l (q + q) U} {S : Finset (Pl L)} {Jt : AutomorphicCohomology.LocalLevelFamily L}
  {𝒬t : GlobalLevelData Λ (2 * Rank.r) (hU l S Jt)} {𝒬₂ : GlobalLevelData Λ₂ Rank.r (GLa L Rank.r)} {O' A Z₁ : Type} [CommRing O'] [CommRing A] [Algebra O' A]
  [MulAction (hU l S Jt) Z₁] [MulAction (siegel L) Z₁] {J : Ideal A} {h h₂ : ℕ} {η : Fin h → A} {η₂ : Fin h₂ → A}
  {c : ℕ → PlaceRankIndex q (2 * Rank.r) → Fin h → LaurentRingAtQ O' q (2 * Rank.r)} {c₂ : ℕ → PlaceRankIndex (q + q) Rank.r → Fin h₂ → LaurentRingAtQ O' (q + q) Rank.r}

theorem sectionPoint_mul_fst (sA : GLa L Rank.r →* siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L)) (g y : GLa L Rank.r) :
    (siegelSectionPoint sA (hU l S Jt) (g * y)).1 = (sA g).1 * (sA y).1 := by
  simp [siegelSectionPoint]

set_option maxHeartbeats 2000000 in
theorem key (Pk₁ : CochainPackage 𝒬t J (siegel L) Z₁ η c) (Pk₂ : CochainPackage 𝒬₂ J (GLq L Rank.r) (AdelicGLBiSet L Rank.r) η₂ c₂) (π : siegel L →* GLq L Rank.r)
    (sA : GLa L Rank.r →* siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L)) (prA : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L) →* GLa L Rank.r) (b : OpenSiegelOrbit (hU l S Jt) → Z₁)
    (ρ : ∀ n, 𝒬t.R J n →+* 𝒬₂.R J n) (rC : ∀ n X, ((Pk₁.𝒞.F n).obj X).V →+ (((Pk₂.𝒞.inf π).F n).obj X).V)
    (hZ : IsUnipotentQuotient _ prA Z₁ b) (hRC : IsSectionRestrictionMap Pk₁ Pk₂ π sA b ρ rC) (hκ : Λ₂.κ = Λ.κ) (n : ℕ)
    (Y₂ : Multiset (GLa L Rank.r)) (Y₁ : Multiset (hU l S Jt))
    (hY : Y₁.map Subtype.val = Y₂.map fun y => (sA y).1) (X : ModuleCat.{0} A) (x x₁ : ((Pk₁.𝒞.F n).obj X).V)
    (x₂ : ((Pk₂.𝒞.F n).obj X).V) (v₁ : ∀ z, Pk₁.e n X x₁ z = (Y₁.map fun h => Pk₁.e n X x (h⁻¹ • z)).sum)
    (v₂ : ∀ z, Pk₂.e n X x₂ z = (Y₂.map fun h => Pk₂.e n X (rC n X x) (h⁻¹ • z)).sum) : rC n X x₁ = x₂ := by
  apply Pk₂.hC.inj n X
  refine funext fun (g : GLa L Rank.r) => ?_
  apply eq_of_heq
  refine (hRC.val n X x₁ g).trans ((heq_of_eq (v₁ _)).trans ?_)
  refine HEq.trans ?_ (heq_of_eq (v₂ g).symm)
  obtain ⟨F, hFd⟩ : ∃ F : UUa L → CoefficientReduction Λ J n X, ∀ u, F u =
      if hu : ∃ x' : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L), x'.1⁻¹ * ((sA g).1 * u) ∈ hU l S Jt then Pk₁.e n X x (b ⟨(sA g).1 * u, hu⟩) else 0 :=
    ⟨_, fun u => rfl⟩
  have hF : ∀ y, F (sA y).1 = Pk₁.e n X x (b (siegelSectionPoint sA (hU l S Jt) (g * y))) := fun y => by
    have hm := sectionPoint_mul_fst (S := S) (Jt := Jt) (l := l) sA g y
    have hmem := (siegelSectionPoint sA (hU l S Jt) (g * y)).2
    rw [hm] at hmem
    have hz : (⟨(sA g).1 * (sA y).1, hmem⟩ : OpenSiegelOrbit (hU l S Jt)) = siegelSectionPoint sA _ (g * y) := Subtype.ext hm.symm
    rw [hFd, dif_pos hmem, hz]
  have hF1 : ∀ k : hU l S Jt, Pk₁.e n X x (k⁻¹ • b (siegelSectionPoint sA (hU l S Jt) g)) = F k.1 := fun k => by
    have hmem := (k⁻¹ • siegelSectionPoint sA (hU l S Jt) g).2
    have hm : (k⁻¹ • siegelSectionPoint sA (hU l S Jt) g).1 = (sA g).1 * k.1 := by
      show (sA g).1 * (k⁻¹ : hU l S Jt).1⁻¹ = _; simp
    rw [hm] at hmem
    have hz : (⟨(sA g).1 * k.1, hmem⟩ : OpenSiegelOrbit (hU l S Jt)) = k⁻¹ • siegelSectionPoint sA _ g := Subtype.ext hm.symm
    refine (congrArg (Pk₁.e n X x) (hZ.right k⁻¹ _).symm).trans ?_
    refine (congrArg (fun z => Pk₁.e n X x (b z)) hz.symm).trans ?_
    rw [hFd, dif_pos hmem]
  have e1 : (Y₁.map fun k => Pk₁.e n X x (k⁻¹ • b (siegelSectionPoint sA (hU l S Jt) g))).sum =
      (Y₂.map fun y => Pk₁.e n X x (b (siegelSectionPoint sA (hU l S Jt) (g * y)))).sum := by
    have e1a : Y₁.map (fun k => F k.1) = (Y₁.map Subtype.val).map F := (Multiset.map_map F Subtype.val Y₁).symm
    have e1b : (Y₂.map fun y => (sA y).1).map F = Y₂.map (fun y => F (sA y).1) := Multiset.map_map F _ Y₂
    have m1 : Y₁.map (fun k => Pk₁.e n X x (k⁻¹ • b (siegelSectionPoint sA (hU l S Jt) g))) = Y₁.map (fun k => F k.1) :=
      Multiset.map_congr rfl fun k _ => hF1 k
    have m2 : Y₂.map (fun y => Pk₁.e n X x (b (siegelSectionPoint sA (hU l S Jt) (g * y)))) = Y₂.map (fun y => F (sA y).1) :=
      Multiset.map_congr rfl fun y _ => (hF y).symm
    rw [m1, m2, e1a, hY, e1b]
  rw [e1]
  refine (heq_sum (congrFun hκ n) Y₂ _ _ fun y => ?_).symm
  have hs : (y⁻¹ • (show AdelicGLBiSet L Rank.r from g)) = (show AdelicGLBiSet L Rank.r from g * y) := by
    show (g : GLa L Rank.r) * (MonoidHom.id _ y⁻¹)⁻¹ = g * y; simp
  rw [hs]
  exact hRC.val n X x (g * y)

theorem comm (Pk₁ : CochainPackage 𝒬t J (siegel L) Z₁ η c) (Pk₂ : CochainPackage 𝒬₂ J (GLq L Rank.r) (AdelicGLBiSet L Rank.r) η₂ c₂) (π : siegel L →* GLq L Rank.r)
    (sA : GLa L Rank.r →* siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L)) (prA : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L) →* GLa L Rank.r) (b : OpenSiegelOrbit (hU l S Jt) → Z₁)
    (ρ : ∀ n, 𝒬t.R J n →+* 𝒬₂.R J n) (rC : ∀ n X, ((Pk₁.𝒞.F n).obj X).V →+ (((Pk₂.𝒞.inf π).F n).obj X).V)
    (τE : ∀ n X, ((Pk₁.ℰ.F n).obj X).V →+ (((Pk₂.ℰ.inf π).F n).obj X).V)
    (hZ : IsUnipotentQuotient _ prA Z₁ b) (hRC : IsSectionRestrictionMap Pk₁ Pk₂ π sA b ρ rC) (hRE : IsRestrictionDescent Pk₁ Pk₂ π ρ rC τE) (hκ : Λ₂.κ = Λ.κ)
    (hg₁ : Classicality.HeckeValueSums.Good 𝒬t J) (hg₂ : Classicality.HeckeValueSums.Good 𝒬₂ J) (n : ℕ) (σ₂ : NormFunctor.WQ (q + q) Rank.r) (σ₁ : NormFunctor.WQ q (2 * Rank.r))
    (Y₂ : Multiset (GLa L Rank.r)) (Y₁ : Multiset (hU l S Jt))
    (hY₂ : (𝒬₂.D n).IsDoubleCosetList (IwahoriPowerSubgroupPi (Λ₂.w n) Rank.r (l ^ n)) (permElementPi σ₂) Y₂)
    (hY₁ : (𝒬t.D n).IsDoubleCosetList (IwahoriPowerSubgroupPi (Λ.w n) (2 * Rank.r) (l ^ n)) (permElementPi σ₁) Y₁)
    (hY : Y₁.map Subtype.val = Y₂.map fun y => (sA y).1) (X : ModuleCat.{0} A) (y : ((Pk₁.ℰ.F n).obj X).V) :
    τE n X (Pk₁.s n σ₁ X y) = Pk₂.s n σ₂ X (τE n X y) := by
  have hs : Function.Surjective (eliminationClass Pk₁.hE n X) := clsE_surjective _ n X
  revert y
  refine hs.forall.2 fun x => ?_
  have v₁ := Classicality.WeylValueOnFunctions.wey_apply_eq_sum_translates Pk₁.hC n X hg₁ σ₁ Y₁ hY₁ x
  have v₂ := Classicality.WeylValueOnFunctions.wey_apply_eq_sum_translates Pk₂.hC n X hg₂ σ₂ Y₂ hY₂ (rC n X x)
  have w1 := Pk₁.weylOperator₃ n σ₁ X x _ Y₁ hY₁ v₁
  have w2 := Pk₂.weylOperator₃ n σ₂ X (rC n X x) _ Y₂ hY₂ v₂
  have k := key Pk₁ Pk₂ π sA prA b ρ rC hZ hRC hκ n Y₂ Y₁ hY X x _ _ v₁ v₂
  refine (congrArg (τE n X) w1).trans ((hRE.cls n X _).trans ?_)
  refine (congrArg (eliminationClass Pk₂.hE n X) k).trans (w2.symm.trans ?_)
  exact congrArg (Pk₂.s n σ₂ X) (hRE.cls n X x).symm
end
end ClassSurjectivity
end IntegralDuality
end
end
section

open Matrix NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa localComponentGL)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa unitaryLocalComponent siegel)
open NormFunctor.MonomialFactorization (IwahoriPowerDiagonalSubgroup)
open Classicality (posB)
open scoped Classical

noncomputable section
namespace IntegralDuality
namespace UnitaryBlockComponents

def eB (m : ℕ) : Fin m ⊕ Fin m ≃ Fin (2 * m) := finSumFinEquiv.trans (finCongr (two_mul m).symm)

section loc
variable {F : Type} [Field F] {m : ℕ}

def blockDiagonalGL₂ : GL (Fin m) F × GL (Fin m) F →* GL (Fin m ⊕ Fin m) F where
  toFun p := ⟨fromBlocks p.1.val 0 0 p.2.val, fromBlocks p.1⁻¹.val 0 0 p.2⁻¹.val, by simp [fromBlocks_multiply],
    by simp [fromBlocks_multiply]⟩
  map_one' := by ext i j; simp [fromBlocks_one]
  map_mul' p p' := by ext i j; simp [fromBlocks_multiply]
def blk : GL (Fin m) F × GL (Fin m) F →* GL (Fin (2 * m)) F :=
  (Units.map (reindexAlgEquiv F F (eB m)).toMonoidHom).comp blockDiagonalGL₂
theorem blk_val (p : GL (Fin m) F × GL (Fin m) F) : (blk p).val = reindex (eB m) (eB m) (fromBlocks p.1.val 0 0 p.2.val) := rfl

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
def LowerBlockUnipotentMaximalIdeal (v : Valuation F Γ) (m : ℕ) : Set (GL (Fin (2 * m)) F) :=
  {g | ∃ C : Matrix (Fin m) (Fin m) F, (∀ i j, v (C i j) < 1) ∧ g.val = reindex (eB m) (eB m) (fromBlocks 1 0 C 1)}
def Nup (v : Valuation F Γ) (m : ℕ) : Set (GL (Fin (2 * m)) F) :=
  {g | ∃ B : Matrix (Fin m) (Fin m) F, (∀ i j, v (B i j) ≤ 1) ∧ g.val = reindex (eB m) (eB m) (fromBlocks 1 B 0 1)}
end loc

def thM {F F' : Type} [Field F] [Field F'] (c : F →+* F') {m : ℕ} (y : GL (Fin m) F) : Matrix (Fin m) (Fin m) F' :=
  Matrix.of fun a b => c (y⁻¹.val b.rev a.rev)

def BlkMem : Prop := ∀ (F Γ : Type) [Field F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ) (m M : ℕ)
  (x y : GL (Fin m) F), blk (x, y) ∈ IwahoriPowerDiagonalSubgroup v (2 * m) M ↔ x ∈ IwahoriPowerDiagonalSubgroup v m M ∧ y ∈ IwahoriPowerDiagonalSubgroup v m M
def ThMem : Prop := ∀ (F F' Γ : Type) [Field F] [Field F'] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ)
  (v' : Valuation F' Γ) (c : F ≃+* F'), (∀ x, v' (c x) = v x) → ∀ (m M : ℕ) (y : GL (Fin m) F) (y' : GL (Fin m) F'),
  y'.val = thM (c : F →+* F') y → (y' ∈ IwahoriPowerDiagonalSubgroup v' m M ↔ y ∈ IwahoriPowerDiagonalSubgroup v m M)
def IwahoriBlockFactorisation : Prop := ∀ (F Γ : Type) [Field F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ) (m M : ℕ),
  ∀ k ∈ IwahoriPowerDiagonalSubgroup v (2 * m) M, ∃ n₁ ∈ LowerBlockUnipotentMaximalIdeal v m, ∃ x ∈ IwahoriPowerDiagonalSubgroup v m M, ∃ y ∈ IwahoriPowerDiagonalSubgroup v m M, ∃ n₂ ∈ Nup v m, k = n₁ * blk (x, y) * n₂
def UnipotentBlocksNormalised : Prop := ∀ (F Γ : Type) [Field F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ) (m M : ℕ),
  (∀ n ∈ LowerBlockUnipotentMaximalIdeal v m, n ∈ IwahoriPowerDiagonalSubgroup v (2 * m) M) ∧ (∀ n ∈ Nup v m, n ∈ IwahoriPowerDiagonalSubgroup v (2 * m) M) ∧
  ∀ x ∈ TameTaylorWilesSystems.ParahoricHeckeTheory.ParahoricUnitGroup v (fun _ : Fin m => 0), ∀ y ∈ TameTaylorWilesSystems.ParahoricHeckeTheory.ParahoricUnitGroup v (fun _ : Fin m => 0),
    (∀ n ∈ LowerBlockUnipotentMaximalIdeal v m, (blk (x, y))⁻¹ * n * blk (x, y) ∈ LowerBlockUnipotentMaximalIdeal v m) ∧ (∀ n ∈ Nup v m, (blk (x, y))⁻¹ * n * blk (x, y) ∈ Nup v m)

def UnitaryComponentConjPlace : Prop := ∀ [Rank] (L : Fld) [NumberField L] [IsCMField L] (x : UUa L) (w u : Pl L) (h : cP u = w) (i j : Fin (2 * Rank.r)),
  (unitaryLocalComponent w x).val i j = UnitaryLift.cL h ((unitaryLocalComponent u x⁻¹).val j.rev i.rev)
def UnitaryAdelicExt : Prop := ∀ [Rank] (L : Fld) [NumberField L] [IsCMField L] (x y : UUa L), (∀ w, unitaryLocalComponent w x = unitaryLocalComponent w y) → x = y
def SaCmp : Prop := ∀ [Rank] (L : Fld) [NumberField L] [IsCMField L] (prA : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L) →* GLa L Rank.r)
  (sA : GLa L Rank.r →* siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L)), WeightedShifting.IsSiegelProjection prA → (∀ g, prA (sA g) = g ∧ (UnitaryLift.mat (sA g).1).toBlocks₁₂ = 0) →
  ∀ (w : Pl L) (g : GLa L Rank.r) (a b : Fin Rank.r),
    (unitaryLocalComponent w (sA g).1).val (posB _ false a) (posB _ false b) = (localComponentGL w g).val a b ∧
    (unitaryLocalComponent w (sA g).1).val (posB _ false a) (posB _ true b) = 0 ∧ (unitaryLocalComponent w (sA g).1).val (posB _ true a) (posB _ false b) = 0
end UnitaryBlockComponents
end IntegralDuality
end
end
section

open Matrix NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa localComponentGL)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa unitaryLocalComponent siegel)
open NormFunctor (GQ IwahoriPowerSubgroupPi permElementPi LvJ)
open Classicality (AuxiliaryLocalData GlobalLevelData IsDbl UnitaryGlobalData GeneralLinearGlobalData hU)
open IntegralDuality.UnitaryBlockComponents (eB blk thM)
open scoped Classical

noncomputable section
namespace IntegralDuality
namespace PlaceTransportTheta

def trP {L : Fld} [NumberField L] {u w : Pl L} (h : u = w) (m : ℕ) : GL (Fin m) (Fv L u) →* GL (Fin m) (Fv L w) := by
  subst h; exact MonoidHom.id _

theorem thM_mul {F F' : Type} [Field F] [Field F'] (c : F →+* F') {m : ℕ} (x y : GL (Fin m) F) :
    thM c x * thM c y = thM c (x * y) := by
  ext a b
  simp only [thM, Matrix.mul_apply, Matrix.of_apply]
  rw [← Fintype.sum_equiv Fin.revPerm _ _ (fun k => rfl)]
  simp only [Fin.revPerm_apply, Fin.rev_rev]
  rw [_root_.mul_inv_rev, Units.val_mul, Matrix.mul_apply, map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [map_mul, mul_comm]

theorem thM_one {F F' : Type} [Field F] [Field F'] (c : F →+* F') {m : ℕ} : thM c (1 : GL (Fin m) F) = 1 := by
  ext a b
  simp only [thM, Matrix.of_apply, inv_one, Units.val_one, Matrix.one_apply, Fin.rev_inj]
  split_ifs with h1 h2 h2 <;> simp_all [eq_comm]

def thH {F F' : Type} [Field F] [Field F'] (c : F →+* F') (m : ℕ) : GL (Fin m) F →* GL (Fin m) F' where
  toFun y := ⟨thM c y, thM c y⁻¹, by rw [thM_mul, mul_inv_cancel, thM_one], by rw [thM_mul, inv_mul_cancel, thM_one]⟩
  map_one' := Units.ext (thM_one c)
  map_mul' x y := Units.ext (thM_mul c x y).symm

section
variable [Rank] {L : Fld} [NumberField L] [IsCMField L] {l q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U}
  {Λ₂ : AuxiliaryLocalData L l (q + q) U}

theorem cPc (hd : IsDbl Λ Λ₂) (n : ℕ) (i : Fin q) : cP (Λ₂.w n (Fin.natAdd q i)) = Λ.w n i := by
  rw [← (hd.snd n i).fst, UnitaryLift.conjPlace_conjPlace₆]

def leviEmbedding (hd : IsDbl Λ Λ₂) (n : ℕ) : GQ (Λ₂.w n) Rank.r →* GQ (Λ.w n) (2 * Rank.r) :=
  MonoidHom.pi fun i => blk.comp (MonoidHom.prod ((trP (hd.fst n i).fst.symm Rank.r).comp (Pi.evalMonoidHom _ (Fin.castAdd q i)))
    ((thH (UnitaryLift.cL (cPc hd n i)) Rank.r).comp (Pi.evalMonoidHom _ (Fin.natAdd q i))))
end

def leviWeylEmbedding (q m : ℕ) : NormFunctor.WQ (q + q) m →* NormFunctor.WQ q (2 * m) where
  toFun σ i := (eB m).symm.trans ((Equiv.sumCongr (σ (Fin.castAdd q i)) (Fin.revPerm.trans ((σ (Fin.natAdd q i)).trans Fin.revPerm))).trans (eB m))
  map_one' := by
    funext i; apply Equiv.ext; intro x
    obtain ⟨y, rfl⟩ := (eB m).surjective x
    rcases y with a | a <;> simp
  map_mul' σ τ := by
    funext i; apply Equiv.ext; intro x
    obtain ⟨y, rfl⟩ := (eB m).surjective x
    rcases y with a | a <;> simp [Equiv.Perm.mul_apply]

def SaJ : Prop := ∀ [Rank] (L : Fld) [NumberField L] [IsCMField L] (l q : ℕ) [Fact l.Prime] (U : Ultrafilter ℕ) (Λ : AuxiliaryLocalData L l q U)
  (Λ₂ : AuxiliaryLocalData L l (q + q) U) (S : Finset (Pl L)) (Jl : LvJ L Rank.r) (Jt : AutomorphicCohomology.LocalLevelFamily L) (𝒬t : GlobalLevelData Λ (2 * Rank.r) (hU l S Jt))
  (𝒬₂ : GlobalLevelData Λ₂ Rank.r (GLa L Rank.r)) (twistedPlaceIndex : ∀ n, 𝒬t.I n → Pl L × ℕ) (ix₂ : ∀ n, 𝒬₂.I n → Pl L × ℕ × Bool)
  (prA : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L) →* GLa L Rank.r) (sA : GLa L Rank.r →* siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L)),
  WeightedShifting.IsSiegelProjection prA → (∀ g, prA (sA g) = g ∧ (UnitaryLift.mat (sA g).1).toBlocks₁₂ = 0) → ∀ hd : IsDbl Λ Λ₂, UnitaryGlobalData 𝒬t twistedPlaceIndex → GeneralLinearGlobalData 𝒬₂ Jl ix₂ →
  ∀ n (y : GQ (Λ₂.w n) Rank.r), (sA ((𝒬₂.D n).j y)).1 = ((𝒬t.D n).j (leviEmbedding hd n y)).1
def DcL : Prop := ∀ [Rank] (L : Fld) [NumberField L] [IsCMField L] (l q : ℕ) [Fact l.Prime] (U : Ultrafilter ℕ) (Λ : AuxiliaryLocalData L l q U)
  (Λ₂ : AuxiliaryLocalData L l (q + q) U) (S : Finset (Pl L)) (Jl : LvJ L Rank.r) (Jt : AutomorphicCohomology.LocalLevelFamily L) (𝒬t : GlobalLevelData Λ (2 * Rank.r) (hU l S Jt))
  (𝒬₂ : GlobalLevelData Λ₂ Rank.r (GLa L Rank.r)) (twistedPlaceIndex : ∀ n, 𝒬t.I n → Pl L × ℕ) (ix₂ : ∀ n, 𝒬₂.I n → Pl L × ℕ × Bool)
  (prA : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L) →* GLa L Rank.r) (sA : GLa L Rank.r →* siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L)),
  WeightedShifting.IsSiegelProjection prA → (∀ g, prA (sA g) = g ∧ (UnitaryLift.mat (sA g).1).toBlocks₁₂ = 0) → IsDbl Λ Λ₂ → UnitaryGlobalData 𝒬t twistedPlaceIndex → GeneralLinearGlobalData 𝒬₂ Jl ix₂ →
  ∀ n (σ : NormFunctor.WQ (q + q) Rank.r) (Y₂ : Multiset (GLa L Rank.r)), (𝒬₂.D n).IsDoubleCosetList (IwahoriPowerSubgroupPi (Λ₂.w n) Rank.r (l ^ n)) (permElementPi σ) Y₂ →
    ∃ Y₁ : Multiset (hU l S Jt), (𝒬t.D n).IsDoubleCosetList (IwahoriPowerSubgroupPi (Λ.w n) (2 * Rank.r) (l ^ n)) (permElementPi (leviWeylEmbedding q Rank.r σ)) Y₁ ∧
      Y₁.map Subtype.val = Y₂.map fun y => (sA y).1
end PlaceTransportTheta
end IntegralDuality
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa siegel)
open NormFunctor (IwahoriPowerSubgroupPi permElementPi)
open Classicality Classicality.T Classicality.SectionRestrictionMapDefs
open IntegralDuality.UnitaryBlockComponents (eB)
open IntegralDuality.PlaceTransportTheta (leviWeylEmbedding)
open scoped Classical
set_option linter.unusedSectionVars false

noncomputable section
namespace IntegralDuality
namespace SplitPlaceCosetSums

theorem bij_split {W₁ W₂ : Type} [Group W₁] [Group W₂] (ι : W₂ →* W₁) (hι : Function.Injective ι) :
    Function.Bijective fun p : (W₁ ⧸ ι.range) × W₂ => ι p.2 * (Quotient.out p.1)⁻¹ := by
  constructor
  · rintro ⟨c, σ⟩ ⟨c', σ'⟩ h
    simp only at h
    have hc : c = c' := by
      have h2 := congrArg (fun x => x⁻¹) h
      simp only [mul_inv_rev, inv_inv] at h2
      have h3 : (QuotientGroup.mk (Quotient.out c * (ι σ)⁻¹) : W₁ ⧸ ι.range) = c := by
        rw [QuotientGroup.mk_mul_of_mem _ (inv_mem (MonoidHom.mem_range.2 ⟨σ, rfl⟩))]; exact Quotient.out_eq c
      have h4 : (QuotientGroup.mk (Quotient.out c' * (ι σ')⁻¹) : W₁ ⧸ ι.range) = c' := by
        rw [QuotientGroup.mk_mul_of_mem _ (inv_mem (MonoidHom.mem_range.2 ⟨σ', rfl⟩))]; exact Quotient.out_eq c'
      rw [← h3, ← h4, h2]
    subst hc
    exact Prod.ext rfl (hι (mul_right_cancel h))
  · intro w
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul ι.range w⁻¹
    obtain ⟨σ, hσ⟩ := h.2
    refine ⟨(QuotientGroup.mk w⁻¹, σ), ?_⟩
    show ι σ * (Quotient.out (QuotientGroup.mk w⁻¹ : W₁ ⧸ ι.range))⁻¹ = w
    have : Quotient.out (QuotientGroup.mk w⁻¹ : W₁ ⧸ ι.range) = w⁻¹ * h := hh
    rw [this, hσ]; group

theorem sum_split {W₁ W₂ M : Type} [Group W₁] [Fintype W₁] [Group W₂] [Fintype W₂] [AddCommMonoid M]
    (ι : W₂ →* W₁) (hι : Function.Injective ι) (s : W₁ → M →+ M) (hmul : ∀ w w' v, s w (s w' v) = s (w * w') v) (v : M) :
    ∃ u, ∑ w, s w v = ∑ σ, s (ι σ) u := by
  have := Fintype.ofFinite (W₁ ⧸ ι.range)
  refine ⟨∑ c : W₁ ⧸ ι.range, s (Quotient.out c)⁻¹ v, ?_⟩
  rw [← (bij_split ι hι).sum_comp (fun w => s w v), Fintype.sum_prod_type, Finset.sum_comm]
  simp only [map_sum, hmul]

theorem leviWeylEmbedding_inl {q m : ℕ} (σ : NormFunctor.WQ (q + q) m) (i : Fin q) (a : Fin m) :
    leviWeylEmbedding q m σ i (eB m (Sum.inl a)) = eB m (Sum.inl (σ (Fin.castAdd q i) a)) := by
  simp [leviWeylEmbedding]
theorem leviWeylEmbedding_inr {q m : ℕ} (σ : NormFunctor.WQ (q + q) m) (i : Fin q) (a : Fin m) :
    leviWeylEmbedding q m σ i (eB m (Sum.inr a)) = eB m (Sum.inr (σ (Fin.natAdd q i) a.rev).rev) := by
  simp [leviWeylEmbedding]

theorem leviWeylEmbedding_injective (q m : ℕ) : Function.Injective (leviWeylEmbedding q m) := by
  intro σ τ h
  funext k
  refine Fin.addCases (fun i => ?_) (fun i => ?_) k
  · ext a
    have e := congrArg (fun ρ => ρ i (eB m (Sum.inl a))) h
    simp only [leviWeylEmbedding_inl, (eB m).injective.eq_iff, Sum.inl.injEq] at e
    rw [e]
  · ext a
    have e := congrArg (fun ρ => ρ i (eB m (Sum.inr a.rev))) h
    simp only [leviWeylEmbedding_inr, (eB m).injective.eq_iff, Sum.inr.injEq, Fin.rev_inj, Fin.rev_rev] at e
    rw [e]

theorem good_of {F : Type} [Field F] [NumberField F] {l q m : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {ℋ : Type} [Group ℋ]
    (𝒬 : GlobalLevelData Λ m ℋ) {A : Type} [CommRing A] (J : Ideal A) (hm : 0 < m) (hκ : ∀ n, Λ.κ n = 0 ∨ (l : A) ^ n ∈ J ^ Λ.κ n) :
    Classicality.HeckeValueSums.Good 𝒬 J := by
  refine ⟨hm, fun n => ?_⟩
  have e : ((l ^ n : ℕ) : A ⧸ J ^ Λ.κ n) = 0 := by
    rcases hκ n with h | h
    · have : Subsingleton (A ⧸ J ^ Λ.κ n) := by
        rw [h, pow_zero, Ideal.one_eq_top]; infer_instance
      exact Subsingleton.elim _ _
    · rw [Nat.cast_pow, ← map_natCast (Ideal.Quotient.mk (J ^ Λ.κ n)), ← map_pow]
      exact Ideal.Quotient.eq_zero_iff_mem.2 h
  show ((l ^ n : ℕ) : MvPolynomial (𝒬.I n) (A ⧸ J ^ Λ.κ n)) = 0
  rw [← map_natCast (MvPolynomial.C (σ := 𝒬.I n)), e, map_zero]

end SplitPlaceCosetSums

set_option maxHeartbeats 1000000 in
theorem rmN_of_dcL (hD : PlaceTransportTheta.DcL) : Classicality.SectionRestrictionMapDefs.RmN := by
  intro _ L _ _ l q _ U Λ Λ₂ S Jl Jt 𝒬t 𝒬₂ twistedPlaceIndex ix₂ O E _ _ _ _ Lc pv κ 𝒢 hr hunr hloc hdbl huud hgld hlevc hix O' A Z₁ _ _ _ _ _ b
    J h h₂ η η₂ c c₂ Pk₁ Pk₂ ρ ρW hz1 hη hη₂ hl hκ hrho hrhoW hP rC τE hRC hRE n X v
  have hg₁ : Classicality.HeckeValueSums.Good 𝒬t J := SplitPlaceCosetSums.good_of 𝒬t J (by omega) hκ
  have hg₂ : Classicality.HeckeValueSums.Good 𝒬₂ J := SplitPlaceCosetSums.good_of 𝒬₂ J hr (by rw [hdbl.κ]; exact hκ)
  have hcomm : ∀ σ y, τE n X (Pk₁.s n (leviWeylEmbedding q Rank.r σ) X y) = Pk₂.s n σ X (τE n X y) := fun σ y => by
    obtain ⟨Y₂, hY₂⟩ := NormFunctor.SphericalDoubleCosets₂.exists_doubleCoset_reps_of_finite (𝒬₂.D n) _ _ (Classicality.WeylValueOnFunctions.finite_iwahoriPower_quotient_cap n hg₂ (permElementPi σ))
    obtain ⟨Y₁, hY₁, hY⟩ := hD L l q U Λ Λ₂ S Jl Jt 𝒬t 𝒬₂ twistedPlaceIndex ix₂ 𝒢.prA 𝒢.sA 𝒢.isSiegelProjectionA (fun g => 𝒢.hsA g) hdbl huud hgld n σ Y₂ hY₂
    exact ClassSurjectivity.comm Pk₁ Pk₂ 𝒢.π 𝒢.sA 𝒢.prA b ρ rC τE hz1 hRC hRE hdbl.κ hg₁ hg₂ n σ _ Y₂ Y₁ hY₂ hY₁ hY X y
  obtain ⟨u, hu⟩ := SplitPlaceCosetSums.sum_split (leviWeylEmbedding q Rank.r) (SplitPlaceCosetSums.leviWeylEmbedding_injective q Rank.r) (fun w => Pk₁.s n w X)
    (fun w w' x => Pk₁.hD.s_mul n w w' X x) v
  refine ⟨τE n X u, ?_⟩
  rw [hu, map_sum]
  exact Finset.sum_congr rfl fun σ _ => hcomm σ u
end IntegralDuality
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl IsLev)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ siegel)
open Classicality Classicality.SectionRestrictionMapDefs Classicality.T
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
def SiegelRestrictionAgreement : Prop := ForallSiegelData fun {_} L _ _ l q _ U Λ Λ₂ S Jl Jt 𝒬t 𝒬₂ twistedPlaceIndex ix₂ O E _ _ _ _ Lc pv κ 𝒢 =>
  ∀ (O' A Z₁ : Type) [CommRing O'] [CommRing A] [Algebra O' A] [MulAction (hU l S Jt) Z₁] [MulAction (siegel L) Z₁] (b : OpenSiegelOrbit (hU l S Jt) → Z₁)
    (J : Ideal A) (h h₂ : ℕ) (η : Fin h → A) (η₂ : Fin h₂ → A) (c : ℕ → PlaceRankIndex q (2 * Rank.r) → Fin h → LaurentRingAtQ O' q (2 * Rank.r))
    (c₂ : ℕ → PlaceRankIndex (q + q) Rank.r → Fin h₂ → LaurentRingAtQ O' (q + q) Rank.r) (Pk₁ : CochainPackage 𝒬t J (siegel L) Z₁ η c)
    (Pk₂ : CochainPackage 𝒬₂ J (GLq L Rank.r) (AdelicGLBiSet L Rank.r) η₂ c₂) ρ ρW, IsUnipotentQuotient _ 𝒢.prA Z₁ b → (∀ a, η a ∈ J) → (∀ a, η₂ a ∈ J) → (l : A) ∈ J →
    (∀ n, Λ.κ n = 0 ∨ (l : A) ^ n ∈ J ^ Λ.κ n) → IsRho 𝒬t 𝒬₂ twistedPlaceIndex ix₂ J ρ → IsRhoW 𝒬t 𝒬₂ J ρ ρW → IsImageFamily 𝒬t 𝒬₂ J ρ (𝒬t.P J η c) (𝒬₂.P J η₂ c₂) →
    ∀ rC τE τD, IsSectionRestrictionMap Pk₁ Pk₂ 𝒢.π 𝒢.sA b ρ rC → IsRestrictionDescent Pk₁ Pk₂ 𝒢.π ρ rC τE →
    SemilinearNatMap Pk₁.𝒟 (Pk₂.𝒟.inf 𝒢.π) (fun n x y => y = ρW n x) τD → (∀ n X v, Pk₂.i n X (τD n X v) = τE n X (Pk₁.i n X v)) →
    ∀ n (X : ModuleCat.{0} A), Finite X → (J ^ Λ.κ n • ⊤ : Submodule A X) = ⊥ → (∀ a (v : X), η a • v = 0) → (∀ a (v : X), η₂ a • v = 0) →
    ∀ v (g : GLa L Rank.r), HEq (Pk₂.g n X (τD n X v) g) (Pk₁.g n X v (b (siegelSectionPoint 𝒢.sA _ g)))
def LeviRestrictionBijective : Prop := ForallSiegelData fun {_} L _ _ l q _ U Λ Λ₂ S Jl Jt 𝒬t 𝒬₂ twistedPlaceIndex ix₂ O E _ _ _ _ Lc pv κ 𝒢 =>
  ∀ (Z₁ : Type) [MulAction (hU l S Jt) Z₁] [MulAction (siegel L) Z₁] (b : OpenSiegelOrbit (hU l S Jt) → Z₁) (V : Type), IsUnipotentQuotient _ 𝒢.prA Z₁ b →
    (∀ f f' : Z₁ → V, (∀ k ∈ 𝒬t.K, ∀ z, f (k • z) = f z) → (∀ k ∈ 𝒬t.K, ∀ z, f' (k • z) = f' z) →
      (∀ g, f (b (siegelSectionPoint 𝒢.sA _ g)) = f' (b (siegelSectionPoint 𝒢.sA _ g))) → f = f') ∧
    ∀ φ : AdelicGLBiSet L Rank.r → V, (∀ k ∈ 𝒬₂.K, ∀ z, φ (k • z) = φ z) ↔
      ∃ f : Z₁ → V, (∀ k ∈ 𝒬t.K, ∀ z, f (k • z) = f z) ∧ ∀ g, φ g = f (b (siegelSectionPoint 𝒢.sA _ g))
end IntegralDuality
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl IsLev)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ siegel)
open NormFunctor (LvJ levelAwayFromPrime)
open Classicality Classicality.SectionRestrictionMapDefs Classicality.T
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
def SiegelIwasawaDecomposition : Prop := ForallSiegelData fun {_} L _ _ l q _ U Λ Λ₂ S Jl Jt 𝒬t 𝒬₂ twistedPlaceIndex ix₂ O E _ _ _ _ Lc pv κ 𝒢 =>
  ∀ h ∈ hU l S Jt, ∃ p : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L), p.1 ∈ hU l S Jt ∧ p.1⁻¹ * h ∈ levelFullAtPrime l Jt
def LeviSectionRespectsLevel : Prop := ForallSiegelData fun {_} L _ _ l q _ U Λ Λ₂ S Jl Jt 𝒬t 𝒬₂ twistedPlaceIndex ix₂ O E _ _ _ _ Lc pv κ 𝒢 =>
  ∀ k ∈ levelAwayFromPrime l Jl, (𝒢.sA k).1 ∈ levelFullAtPrime l Jt ∧ (𝒢.sA k).1 ∈ hU l S Jt
def LeviProjectionRespectsLevel : Prop := ForallSiegelData fun {_} L _ _ l q _ U Λ Λ₂ S Jl Jt 𝒬t 𝒬₂ twistedPlaceIndex ix₂ O E _ _ _ _ Lc pv κ 𝒢 =>
  ∀ p : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L), p.1 ∈ levelFullAtPrime l Jt → p.1 ∈ hU l S Jt → 𝒢.prA p ∈ levelAwayFromPrime l Jl
namespace IwasawaRestrictionImage
section
variable [Rank] {L : Fld} [NumberField L] [IsCMField L] {H : Subgroup (UUa L)} (prA : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L) →* GLa L Rank.r)
  (sA : GLa L Rank.r →* siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L)) (hsA : ∀ g, prA (sA g) = g) (Kt : Subgroup H) (K₂ : Subgroup (GLa L Rank.r))
  {Z₁ : Type} [MulAction H Z₁] [MulAction (siegel L) Z₁] (b : OpenSiegelOrbit H → Z₁) (hb : IsUnipotentQuotient H prA Z₁ b)

theorem zpt_fst_eq (g : GLa L Rank.r) : (siegelSectionPoint sA H g).1 = (sA g).1 := rfl

include hsA hb in
theorem dec (hIw : ∀ h ∈ H, ∃ p : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L), p.1 ∈ H ∧ ∃ k ∈ Kt, (k : UUa L) = p.1⁻¹ * h) (z₁ : Z₁) :
    ∃ g, ∃ k ∈ Kt, z₁ = k • b (siegelSectionPoint sA H g) := by
  obtain ⟨z, rfl⟩ := hb.sur z₁
  obtain ⟨x, hx⟩ := z.2
  obtain ⟨p, hp, k, hk, hkv⟩ := hIw _ hx
  refine ⟨prA (x * p), k⁻¹, Kt.inv_mem hk, ?_⟩
  let u : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L) := x * p * (sA (prA (x * p)))⁻¹
  have hu : prA u = 1 := by simp only [u, map_mul, map_inv, hsA, mul_inv_cancel]
  have e1 : b (siegelSectionPoint sA H (prA (x * p))) = b (u • siegelSectionPoint sA H (prA (x * p))) := (hb.rel _ _).2 ⟨u, hu, rfl⟩
  rw [e1, ← hb.right]
  congr 1
  apply Subtype.ext
  show z.1 = u.1 * (sA (prA (x * p))).1 * (k⁻¹ : H).1⁻¹
  simp only [u, Subgroup.coe_mul, Subgroup.coe_inv, inv_inv, hkv]
  group

include hsA hb in
theorem wd (hPr : ∀ p : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L), ∀ k ∈ Kt, (k : UUa L) = p.1 → prA p ∈ K₂) (V : Type) (φ : AdelicGLBiSet L Rank.r → V)
    (hφ : ∀ k ∈ K₂, ∀ z, φ (k • z) = φ z) (g g' : GLa L Rank.r) (k k' : H) (hk : k ∈ Kt) (hk' : k' ∈ Kt)
    (he : k • b (siegelSectionPoint sA H g) = k' • b (siegelSectionPoint sA H g')) : φ g = φ g' := by
  rw [← hb.right, ← hb.right] at he
  obtain ⟨x, hx, hxe⟩ := (hb.rel _ _).1 he
  have e2 : (k' : UUa L) * (sA g').1⁻¹ * x.1 * (sA g).1 * (k : UUa L)⁻¹ = 1 := by
    have := congrArg Subtype.val hxe
    change (sA g').1 * (k' : UUa L)⁻¹ = x.1 * ((sA g).1 * (k : UUa L)⁻¹) at this
    rw [← mul_assoc] at this
    calc (k' : UUa L) * (sA g').1⁻¹ * x.1 * (sA g).1 * (k : UUa L)⁻¹ = (k' : UUa L) * (sA g').1⁻¹ * (x.1 * (sA g).1 * (k : UUa L)⁻¹) := by group
      _ = 1 := by rw [← this]; group
  let q : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L) := (sA g')⁻¹ * x * sA g
  have e3 : (sA g').1⁻¹ * x.1 * (sA g).1 = (k' : UUa L)⁻¹ * (k : UUa L) := by
    calc (sA g').1⁻¹ * x.1 * (sA g).1
        = (k' : UUa L)⁻¹ * ((k' : UUa L) * (sA g').1⁻¹ * x.1 * (sA g).1 * (k : UUa L)⁻¹) * (k : UUa L) := by group
      _ = (k' : UUa L)⁻¹ * (k : UUa L) := by rw [e2]; group
  have hq : ((k'⁻¹ * k : H) : UUa L) = q.1 := by
    simp only [q, Subgroup.coe_mul, Subgroup.coe_inv]
    exact e3.symm
  have hm := hPr q _ (Kt.mul_mem (Kt.inv_mem hk') hk) hq
  have hpq : prA q = g'⁻¹ * g := by simp only [q, map_mul, map_inv, hsA, hx, mul_one]
  rw [hpq] at hm
  have := hφ _ (K₂.inv_mem hm) g'
  rw [← this]
  congr 1
  show g = g' * (g'⁻¹ * g)⁻¹⁻¹
  group

include hsA hb in
theorem main (hIw : ∀ h ∈ H, ∃ p : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L), p.1 ∈ H ∧ ∃ k ∈ Kt, (k : UUa L) = p.1⁻¹ * h)
    (hSec : ∀ k ∈ K₂, ∃ k' ∈ Kt, (k' : UUa L) = (sA k).1)
    (hPr : ∀ p : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L), ∀ k ∈ Kt, (k : UUa L) = p.1 → prA p ∈ K₂) (V : Type) :
    (∀ f f' : Z₁ → V, (∀ k ∈ Kt, ∀ z, f (k • z) = f z) → (∀ k ∈ Kt, ∀ z, f' (k • z) = f' z) →
      (∀ g, f (b (siegelSectionPoint sA H g)) = f' (b (siegelSectionPoint sA H g))) → f = f') ∧
    ∀ φ : AdelicGLBiSet L Rank.r → V, (∀ k ∈ K₂, ∀ z, φ (k • z) = φ z) ↔
      ∃ f : Z₁ → V, (∀ k ∈ Kt, ∀ z, f (k • z) = f z) ∧ ∀ g, φ g = f (b (siegelSectionPoint sA H g)) := by
  have D := dec prA sA hsA Kt b hb hIw
  refine ⟨fun f f' hf hf' hff => funext fun z₁ => ?_, fun φ => ⟨fun hφ => ?_, fun ⟨f, hf, hφf⟩ k hk z => ?_⟩⟩
  · obtain ⟨g, k, hk, rfl⟩ := D z₁
    rw [hf k hk, hf' k hk, hff]
  · refine ⟨fun z₁ => φ (Classical.choose (D z₁)), fun k hk z₁ => ?_, fun g => ?_⟩
    · obtain ⟨k₁, hk₁, e₁⟩ := Classical.choose_spec (D (k • z₁))
      obtain ⟨k₂, hk₂, e₂⟩ := Classical.choose_spec (D z₁)
      apply wd prA sA hsA Kt K₂ b hb hPr V φ hφ _ _ k₁ (k * k₂) hk₁ (Kt.mul_mem hk hk₂)
      exact e₁.symm.trans ((congrArg (k • ·) e₂).trans (mul_smul k k₂ _).symm)
    · obtain ⟨k₀, hk₀, e₀⟩ := Classical.choose_spec (D (b (siegelSectionPoint sA H g)))
      exact wd prA sA hsA Kt K₂ b hb hPr V φ hφ _ _ 1 k₀ Kt.one_mem hk₀ (by rw [one_smul]; exact e₀)
  · obtain ⟨k', hk', hk'e⟩ := hSec k hk
    rw [hφf, hφf]
    have : siegelSectionPoint sA H (show GLa L Rank.r from k • z) = k' • siegelSectionPoint sA H (show GLa L Rank.r from z) := by
      apply Subtype.ext
      show (sA ((show GLa L Rank.r from z) * k⁻¹)).1 = (sA (show GLa L Rank.r from z)).1 * (k' : UUa L)⁻¹
      rw [map_mul, map_inv, hk'e]; rfl
    rw [this, hb.right, hf k' hk']
end
end IwasawaRestrictionImage
theorem leviRestrictionBijective_of (hIw : SiegelIwasawaDecomposition) (hSec : LeviSectionRespectsLevel) (hPr : LeviProjectionRespectsLevel) : LeviRestrictionBijective := by
  intro _ L _ _ l q _ U Λ Λ₂ S Jl Jt 𝒬t 𝒬₂ twistedPlaceIndex ix₂ O E _ _ _ _ Lc pv κ 𝒢 h1 h2 h3 h4 h5 h6 h7 h8 Z₁ _ _ b V hb
  have iw := hIw L l q U Λ Λ₂ S Jl Jt 𝒬t 𝒬₂ twistedPlaceIndex ix₂ O E Lc pv κ 𝒢 h1 h2 h3 h4 h5 h6 h7 h8
  have sc := hSec L l q U Λ Λ₂ S Jl Jt 𝒬t 𝒬₂ twistedPlaceIndex ix₂ O E Lc pv κ 𝒢 h1 h2 h3 h4 h5 h6 h7 h8
  have pr := hPr L l q U Λ Λ₂ S Jl Jt 𝒬t 𝒬₂ twistedPlaceIndex ix₂ O E Lc pv κ 𝒢 h1 h2 h3 h4 h5 h6 h7 h8
  refine IwasawaRestrictionImage.main 𝒢.prA 𝒢.sA (fun g => (𝒢.hsA g).1) 𝒬t.K 𝒬₂.K b hb ?_ ?_ ?_ V
  · intro h hh
    obtain ⟨p, hp, hph⟩ := iw h hh
    refine ⟨p, hp, ⟨p.1⁻¹ * h, (hU l S Jt).mul_mem ((hU l S Jt).inv_mem hp) hh⟩, ?_, rfl⟩
    rw [h5.K, Subgroup.mem_subgroupOf]; exact hph
  · intro k hk
    rw [h6.K] at hk
    obtain ⟨s1, s2⟩ := sc k hk
    refine ⟨⟨(𝒢.sA k).1, s2⟩, ?_, rfl⟩
    rw [h5.K, Subgroup.mem_subgroupOf]; exact s1
  · intro p k hk hkp
    rw [h6.K]
    rw [h5.K, Subgroup.mem_subgroupOf] at hk
    exact pr p (hkp ▸ hk) (hkp ▸ k.2)
end IntegralDuality
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl IsLev)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ siegel)
open Classicality Classicality.SectionRestrictionMapDefs Classicality.T
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace CosetBijection
theorem bij_gen {D₁ D₂ Z G T T₂ : Type} (τ : D₁ → D₂) (g₁ : D₁ → Z → T) (g₂ : D₂ → G → T₂) (p : G → Z) (e : T₂ = T)
    (P₁ : (Z → T) → Prop) (P₂ : (G → T₂) → Prop) (P₂' : (G → T) → Prop) (gi1 : Function.Injective g₁) (gr1 : ∀ f, f ∈ Set.range g₁ ↔ P₁ f)
    (gi2 : Function.Injective g₂) (gr2 : ∀ f, f ∈ Set.range g₂ ↔ P₂ f) (hP : ∀ f, P₂ f → P₂' fun z => cast e (f z))
    (T2i : ∀ f f', P₁ f → P₁ f' → (∀ g, f (p g) = f' (p g)) → f = f') (T2s : ∀ φ, P₂' φ → ∃ f, P₁ f ∧ ∀ g, φ g = f (p g))
    (key : ∀ v g, HEq (g₂ (τ v) g) (g₁ v (p g))) : Function.Bijective τ := by
  have key' : ∀ v g, cast e (g₂ (τ v) g) = g₁ v (p g) := fun v g => (cast_eq_iff_heq).2 (key v g)
  constructor
  · intro v v' hv
    apply gi1
    apply T2i _ _ ((gr1 _).1 ⟨v, rfl⟩) ((gr1 _).1 ⟨v', rfl⟩)
    intro g
    rw [← key', ← key', hv]
  · intro w
    obtain ⟨f, hf, hφ⟩ := T2s _ (hP _ ((gr2 (g₂ w)).1 ⟨w, rfl⟩))
    obtain ⟨v, rfl⟩ := (gr1 f).2 hf
    refine ⟨v, gi2 (funext fun g => (cast_inj e).1 ?_)⟩
    rw [key']; exact (hφ g).symm
end CosetBijection
set_option maxHeartbeats 1000000 in
theorem rmB_of_siegelAgreement_of_leviBijective (hT1 : SiegelRestrictionAgreement) (hT2 : LeviRestrictionBijective) : RmB := by
  intro h5 _ L _ _ l q _ U Λ Λ₂ S Jl Jt 𝒬t 𝒬₂ twistedPlaceIndex ix₂ O E _ _ _ _ Lc pv κ 𝒢 h1 h2 h3 h4 h5' h6 h7 h8
    O' A Z₁ _ _ _ _ _ b J h h₂ η η₂ c c₂ Pk₁ Pk₂ ρ ρW k1 k2 k3 k4 k5 k6 k7 k8 rC τE τD hrC hτE hτD hi
  have T1 := hT1 L l q U Λ Λ₂ S Jl Jt 𝒬t 𝒬₂ twistedPlaceIndex ix₂ O E Lc pv κ 𝒢 h1 h2 h3 h4 h5' h6 h7 h8
    O' A Z₁ b J h h₂ η η₂ c c₂ Pk₁ Pk₂ ρ ρW k1 k2 k3 k4 k5 k6 k7 k8 rC τE τD hrC hτE hτD hi
  have hI1 : Pk₁.𝒟.I = J := Pk₁.hD.I.trans (Pk₁.hE.I.trans Pk₁.hC.I)
  have hκ1 : Pk₁.𝒟.κ = Λ.κ := Pk₁.hD.κ.trans (Pk₁.hE.κ.trans Pk₁.hC.κ)
  have hI2 : (Pk₂.𝒟.inf 𝒢.π).I = J := Pk₂.hD.I.trans (Pk₂.hE.I.trans Pk₂.hC.I)
  have hκ2 : (Pk₂.𝒟.inf 𝒢.π).κ = Λ.κ := Pk₂.hD.κ.trans (Pk₂.hE.κ.trans (Pk₂.hC.κ.trans h4.κ))
  let 𝔞 : Ideal A := Ideal.span (Set.range η ∪ Set.range η₂)
  have h𝔞 : 𝔞 ≤ J := Ideal.span_le.2 (Set.union_subset (Set.range_subset_iff.2 k2) (Set.range_subset_iff.2 k3))
  intro n X hX hX0
  have tors : ∀ X : ModuleCat.{0} A, Finite X → (∀ a ∈ Pk₁.𝒟.I ^ Pk₁.𝒟.κ n, ∀ v : X, a • v = 0) → (∀ a ∈ 𝔞, ∀ v : X, a • v = 0) →
      Function.Bijective (τD n X) := by
    intro X hX hI ha
    have hJ : (J ^ Λ.κ n • ⊤ : Submodule A X) = ⊥ := by
      rw [KilledModuleDevissage.kill_iff]; rw [hI1, hκ1] at hI; exact hI
    have hη : ∀ a (v : X), η a • v = 0 := fun a v => ha _ (Ideal.subset_span (Or.inl ⟨a, rfl⟩)) v
    have hη₂ : ∀ a (v : X), η₂ a • v = 0 := fun a v => ha _ (Ideal.subset_span (Or.inr ⟨a, rfl⟩)) v
    obtain ⟨gi1, gr1⟩ := Pk₁.g_inj n X hX hη
    obtain ⟨gi2, gr2⟩ := Pk₂.g_inj n X hX hη₂
    have e : CoefficientReduction Λ₂ J n X = CoefficientReduction Λ J n X := by unfold CoefficientReduction; rw [h4.κ]
    obtain ⟨T2i, T2s⟩ := hT2 L l q U Λ Λ₂ S Jl Jt 𝒬t 𝒬₂ twistedPlaceIndex ix₂ O E Lc pv κ 𝒢 h1 h2 h3 h4 h5' h6 h7 h8 Z₁ b (CoefficientReduction Λ J n X) k1
    exact CosetBijection.bij_gen (τD n X) (Pk₁.g n X) (Pk₂.g n X) (fun g : GLa L Rank.r => b (siegelSectionPoint 𝒢.sA _ g)) e _ _
      (fun φ => ∀ k ∈ 𝒬₂.K, ∀ z, φ (k • z) = φ z) gi1 gr1 gi2 gr2
      (fun f hf k hk z => by simp only [hf k hk z]) T2i (fun φ hφ => (T2s φ).1 hφ) (T1 n X hX hJ hη hη₂)
  refine KilledModuleDevissage.devis (I := Pk₁.𝒟.I ^ Pk₁.𝒟.κ n) (𝔞 := 𝔞)
    (fun M N L _ _ _ _ _ _ φ ψ hN hk hi hs he => Pk₁.𝒟.exact n M N L φ ψ hN hk hi hs he)
    (fun M N L _ _ _ _ _ _ φ ψ hN hk hi hs he => (Pk₂.𝒟.inf 𝒢.π).exact n M N L φ ψ hN
      (by rw [hI2, hκ2]; rw [hI1, hκ1] at hk; exact hk) hi hs he)
    (τD n) (fun f v => hτD.nat n f v) (Λ.κ n) ?_ tors X hX ((KilledModuleDevissage.kill_iff _ _).1 hX0)
  rw [hI1, hκ1]; exact Ideal.pow_right_mono h𝔞 _
end IntegralDuality
end
end

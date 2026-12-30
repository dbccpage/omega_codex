import Gln.Reciprocity.RegularWeight.Families.UnitTorsion.MonomialModuleExistence
import Gln.Reciprocity.RegularWeight.LinearAlgebra.Matrices.TriangularModMaximalIdeal
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TorsionLimits.CentralCharacter
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SiegelParabolic.IwahoriCompletion
import Gln.Reciprocity.RegularWeight.PadicGroups.Iwahori.LocalDatum
section

open ChangeOfWeight Filter NumberField
open CharactersWithLocalConditions (Fld)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open ArithmeticGroupCohomology (rationalToAdelicGL₅ prodGL localComponentGL)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace PhiModuleTheory
namespace DeepUnitScalarComparison
theorem cmp_scal {L : Fld} [NumberField L] (m : ℕ) (w : AdelicSymplecticBasics.Pl L) (e : Lˣ) :
    localComponentGL w (rationalToAdelicGL₅ L m (Matrix.GeneralLinearGroup.scalar (Fin m) e)) =
      TameTaylorWilesSystems.uniformiserDiagonal₂ (v := w) (Units.map (algebraMap L (AdelicSymplecticBasics.Fv L w)).toMonoidHom e) (fun _ => 1) := by
  apply Units.ext
  rw [DiagonalTwistFactorisation.diagonalPow_val]
  ext i j
  by_cases h : i = j
  · subst h; simp [ArithmeticGroupCohomology.localComponentGL, ArithmeticGroupCohomology.rationalToAdelicGL₅, Matrix.GeneralLinearGroup.scalar, AutomorphicRepresentationsGL.ev_alg, AdelicSymplecticBasics.toV]
  · simp [ArithmeticGroupCohomology.localComponentGL, ArithmeticGroupCohomology.rationalToAdelicGL₅, Matrix.GeneralLinearGroup.scalar, Matrix.diagonal_apply_ne _ h]
end DeepUnitScalarComparison
end PhiModuleTheory

namespace Classicality
open T UnitTorsionStatements CentralUnitDefs RealUnitChoiceDefs
theorem realLevelUnitIsDeep_holds : RealLevelUnitIsDeep := by
  intro _ l _ E L _ _ q U _ _ F Z hF hZ hZb 𝒢 h𝒢 e he
  refine ⟨he.1, fun n => ?_⟩
  have key := fun i => PhiModuleTheory.DiagonalTwistFactorisation.tw_fac (F.Λ₂.tw n i)
    (Units.map (algebraMap L (AdelicSymplecticBasics.Fv L (F.Λ₂.w n i))).toMonoidHom e) (he.2.2.1 (F.Λ₂.w n i))
  choose a ha using key
  refine ⟨fun i => (a i : ℤ), ?_, ?_⟩
  · show _ ∈ F.𝒬₂.K
    refine mul_mem ?_ (inv_mem ((F.𝒬₂.D n).jK _ ?_))
    · rw [hF.generalLinearData.K]
      have hx := he.2.1
      simp only [ArithmeticGroupCohomology.prodGL, NormFunctor.levelAwayFromPrime, Subgroup.mem_iInf, Subgroup.mem_comap] at hx ⊢
      intro w
      split_ifs
      · exact Subgroup.mem_top _
      · exact hx w
    · intro i _
      show TameTaylorWilesSystems.diagonalPowerOnSet _ Finset.univ ∈ TameTaylorWilesSystems.Kx (F.Λ₂.w n i) Rank.r
      rw [PhiModuleTheory.DiagonalTwistFactorisation.diagonalPowerOnSet_univ]
      exact PhiModuleTheory.DiagonalTwistFactorisation.dia_unit_mem_Par _ _ (PhiModuleTheory.DiagonalTwistFactorisation.val_zpow_one _ (F.Λ₂.tw n i).unit _)
  · show _ ∈ Subgroup.comap _ _
    rw [Subgroup.mem_comap, map_mul, map_inv, (F.𝒬₂.D n).pj]
    intro i _
    rw [Pi.mul_apply, Pi.inv_apply, hF.generalLinearData.proj, show scE e = Matrix.GeneralLinearGroup.scalar (Fin Rank.r) e from rfl,
      PhiModuleTheory.DeepUnitScalarComparison.cmp_scal, PhiModuleTheory.DiagonalTwistFactorisation.diagonalPowerOnSet_univ, PhiModuleTheory.DiagonalTwistFactorisation.diagonalPower_one_mul_inv]
    exact PhiModuleTheory.DiagonalTwistFactorisation.dia_mem_iwahoriPowerSubgroup _ _ (ha i).1 (ha i).2
end Classicality
end
end
section

open Matrix NumberField
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open CharactersWithLocalConditions (Fld)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open scoped Classical

noncomputable section
namespace PhiModuleTheory.LocalFactorProjections
open Classicality

section pj
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E]
  (Lc : LocalDataAtPrime p O E) (v₀ : Lc.V) (N : ℕ)

def pjZ : Lc.G N →* Lc.G N := (MonoidHom.mulSingle _ v₀).comp (Pi.evalMonoidHom _ v₀)
def pjR : Lc.G N →* Lc.G N where
  toFun g := Function.update g v₀ 1
  map_one' := by
    funext v; by_cases h : v = v₀
    · subst h; simp
    · simp [Function.update_of_ne h]
  map_mul' g h := by
    funext v; by_cases e : v = v₀
    · subst e; simp
    · simp [Function.update_of_ne e]

variable {Lc v₀ N}
@[simp] theorem projAtPlace_apply_self (g : Lc.G N) : pjZ Lc v₀ N g v₀ = g v₀ := by simp [pjZ]
@[simp] theorem projAwayPlace_apply_self (g : Lc.G N) : pjR Lc v₀ N g v₀ = 1 := by simp [pjR]
theorem projAtPlace_apply_of_ne (g : Lc.G N) {w : Lc.V} (hw : w ≠ v₀) : pjZ Lc v₀ N g w = 1 := by
  simp [pjZ, Pi.mulSingle_eq_of_ne hw]
theorem projAwayPlace_apply_of_ne (g : Lc.G N) {w : Lc.V} (hw : w ≠ v₀) : pjR Lc v₀ N g w = g w := by
  simp [pjR, Function.update_of_ne hw]
theorem projAtPlace_mul_projAwayPlace (g : Lc.G N) : pjZ Lc v₀ N g * pjR Lc v₀ N g = g := by
  funext v; by_cases h : v = v₀
  · subst h; simp
  · simp [projAtPlace_apply_of_ne g h, projAwayPlace_apply_of_ne g h]
theorem projAtPlace_mul_projAwayPlace_comm (g h : Lc.G N) : pjZ Lc v₀ N g * pjR Lc v₀ N h = pjR Lc v₀ N h * pjZ Lc v₀ N g := by
  funext v; by_cases e : v = v₀
  · subst e; simp
  · simp [projAtPlace_apply_of_ne g e, projAwayPlace_apply_of_ne h e]
theorem projAtPlace_projAwayPlace (g : Lc.G N) : pjZ Lc v₀ N (pjR Lc v₀ N g) = 1 := by
  funext v; by_cases e : v = v₀
  · subst e; simp
  · simp [projAtPlace_apply_of_ne _ e]
theorem projAwayPlace_projAtPlace (g : Lc.G N) : pjR Lc v₀ N (pjZ Lc v₀ N g) = 1 := by
  funext v; by_cases e : v = v₀
  · subst e; simp
  · simp [projAwayPlace_apply_of_ne _ e, projAtPlace_apply_of_ne _ e]
theorem projAtPlace_idem (g : Lc.G N) : pjZ Lc v₀ N (pjZ Lc v₀ N g) = pjZ Lc v₀ N g := by
  funext v; by_cases e : v = v₀
  · subst e; simp
  · simp [projAtPlace_apply_of_ne _ e]
theorem projAwayPlace_idem (g : Lc.G N) : pjR Lc v₀ N (pjR Lc v₀ N g) = pjR Lc v₀ N g := by
  funext v; by_cases e : v = v₀
  · subst e; simp
  · simp [projAwayPlace_apply_of_ne _ e]
theorem comm_of (g h : Lc.G N) (hg : pjR Lc v₀ N g = 1) (hh : pjZ Lc v₀ N h = 1) : g * h = h * g := by
  have e1 : g = pjZ Lc v₀ N g := by
    conv_lhs => rw [← projAtPlace_mul_projAwayPlace (v₀ := v₀) g]
    rw [hg, mul_one]
  have e2 : h = pjR Lc v₀ N h := by
    conv_lhs => rw [← projAtPlace_mul_projAwayPlace (v₀ := v₀) h]
    rw [hh, one_mul]
  rw [e1, e2]; exact projAtPlace_mul_projAwayPlace_comm _ _

theorem mem_iwahori_iff_proj_mem (g : Lc.G N) : g ∈ Lc.SemilocalIwahoriSubgroup N ↔ pjZ Lc v₀ N g ∈ Lc.SemilocalIwahoriSubgroup N ∧ pjR Lc v₀ N g ∈ Lc.SemilocalIwahoriSubgroup N := by
  simp only [UnitaryCusps.IwahoriCompletionComparison.mem_iwahori_pi_iff]
  constructor
  · intro h
    refine ⟨fun v => ?_, fun v => ?_⟩ <;> by_cases e : v = v₀
    · subst e; simpa using h _
    · rw [projAtPlace_apply_of_ne _ e]; exact one_mem _
    · subst e; rw [projAwayPlace_apply_self]; exact one_mem _
    · rw [projAwayPlace_apply_of_ne _ e]; exact h v
  · rintro ⟨h0, h1⟩ v
    by_cases e : v = v₀
    · subst e; simpa using h0 v
    · simpa [projAwayPlace_apply_of_ne _ e] using h1 v
theorem projAtPlace_mem_iwahori {g : Lc.G N} (h : g ∈ Lc.SemilocalIwahoriSubgroup N) : pjZ Lc v₀ N g ∈ Lc.SemilocalIwahoriSubgroup N := ((mem_iwahori_iff_proj_mem g).1 h).1
theorem projAwayPlace_mem_iwahori {g : Lc.G N} (h : g ∈ Lc.SemilocalIwahoriSubgroup N) : pjR Lc v₀ N g ∈ Lc.SemilocalIwahoriSubgroup N := ((mem_iwahori_iff_proj_mem g).1 h).2

theorem tor_one (a : Lc.V → Fin N → ℤ) (v : Lc.V) (h : ∀ i, a v i = 0) : Lc.tor a v = 1 := by
  apply Units.ext
  rw [PhiModuleTheory.IwahoriTorusMembership.tor_val]
  simp [h, Matrix.diagonal_one]
theorem projAtPlace_torus (a : Lc.V → Fin N → ℤ) :
    pjZ Lc v₀ N (Lc.tor a) = Lc.tor (Function.update 0 v₀ (a v₀)) := by
  funext v; by_cases e : v = v₀
  · subst e; apply Units.ext; rw [projAtPlace_apply_self, PhiModuleTheory.IwahoriTorusMembership.tor_val, PhiModuleTheory.IwahoriTorusMembership.tor_val]; simp
  · rw [projAtPlace_apply_of_ne _ e]; exact (tor_one _ v fun i => by simp [Function.update_of_ne e]).symm
theorem projAwayPlace_torus (a : Lc.V → Fin N → ℤ) :
    pjR Lc v₀ N (Lc.tor a) = Lc.tor (Function.update a v₀ 0) := by
  funext v; by_cases e : v = v₀
  · subst e; rw [projAwayPlace_apply_self]; exact (tor_one _ _ fun i => by simp).symm
  · apply Units.ext; rw [projAwayPlace_apply_of_ne _ e, PhiModuleTheory.IwahoriTorusMembership.tor_val, PhiModuleTheory.IwahoriTorusMembership.tor_val]; simp [Function.update_of_ne e]

theorem pjZ_pjR_mem_Dl {g : Lc.G N} (h : g ∈ Lc.IwahoriDominantMonoid N) : pjZ Lc v₀ N g ∈ Lc.IwahoriDominantMonoid N ∧ pjR Lc v₀ N g ∈ Lc.IwahoriDominantMonoid N := by
  have key : ∀ φ : Lc.G N →* Lc.G N, (∀ x ∈ Lc.SemilocalIwahoriSubgroup N, φ x ∈ Lc.SemilocalIwahoriSubgroup N) →
      (∀ a : Lc.V → Fin N → ℤ, (∀ v, Antitone (a v)) → φ (Lc.tor a) ∈ Lc.Tp N) → ∀ g ∈ Lc.IwahoriDominantMonoid N, φ g ∈ Lc.IwahoriDominantMonoid N := by
    intro φ hI hT
    have : Lc.IwahoriDominantMonoid N ≤ (Lc.IwahoriDominantMonoid N).comap φ := by
      refine sup_le (fun x hx => ?_) ?_
      · exact (le_sup_left : (Lc.SemilocalIwahoriSubgroup N).toSubmonoid ≤ Lc.IwahoriDominantMonoid N) (hI x hx)
      · refine (Submonoid.closure_le).2 ?_
        rintro _ ⟨a, ha, rfl⟩
        exact (le_sup_right : Lc.Tp N ≤ Lc.IwahoriDominantMonoid N) (hT a ha)
    exact fun g hg => this hg
  refine ⟨key _ (fun x hx => projAtPlace_mem_iwahori hx) (fun a ha => ?_) g h, key _ (fun x hx => projAwayPlace_mem_iwahori hx) (fun a ha => ?_) g h⟩
  · rw [projAtPlace_torus]
    refine Submonoid.subset_closure ⟨_, fun v => ?_, rfl⟩
    by_cases e : v = v₀
    · subst e; simpa using ha v
    · simp only [Function.update_of_ne e]; exact fun _ _ _ => le_rfl
  · rw [projAwayPlace_torus]
    refine Submonoid.subset_closure ⟨_, fun v => ?_, rfl⟩
    by_cases e : v = v₀
    · subst e; simp only [Function.update_self]; exact fun _ _ _ => le_rfl
    · simp only [Function.update_of_ne e]; exact ha v
end pj

section gv
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  (F : UnitaryHeckeFrame l E L q U)
def prV : F.Lc.G (2 * Rank.r) →* GLv (Fin (2 * Rank.r)) (F.pv F.v₀) :=
  (Matrix.GeneralLinearGroup.map (F.κ F.v₀).toRingHom).comp (Pi.evalMonoidHom _ F.v₀)
variable {F} {inV : InteriorCohomologyKernel.LocalGeneralLinearGroup₂ F →* F.Lc.G (2 * Rank.r)} (hI : InteriorCohomologyKernel.IsIn F inV)
include hI
theorem localInclusion_apply_self (u : InteriorCohomologyKernel.LocalGeneralLinearGroup₂ F) : inV u F.v₀ = (Matrix.GeneralLinearGroup.map (F.κ F.v₀).symm.toRingHom) u := by
  apply Units.ext; ext i j
  apply (F.κ F.v₀).injective
  rw [(hI u).1 i j]; simp
theorem localProjection_localInclusion (u : InteriorCohomologyKernel.LocalGeneralLinearGroup₂ F) : prV F (inV u) = u := by
  apply Units.ext; ext i j
  simp [prV, (hI u).1 i j]
theorem localInclusion_localProjection (g : F.Lc.G (2 * Rank.r)) : inV (prV F g) = pjZ F.Lc F.v₀ _ g := by
  funext w; by_cases e : w = F.v₀
  · subst e; apply Units.ext; ext i j
    apply (F.κ _).injective
    rw [(hI _).1 i j]; simp [prV]
  · rw [(hI _).2 w e, projAtPlace_apply_of_ne _ e]
theorem projAwayPlace_localInclusion (u : InteriorCohomologyKernel.LocalGeneralLinearGroup₂ F) : pjR F.Lc F.v₀ _ (inV u) = 1 := by
  funext w; by_cases e : w = F.v₀
  · subst e; simp
  · rw [projAwayPlace_apply_of_ne _ e, (hI _).2 w e]; rfl
theorem projAtPlace_localInclusion (u : InteriorCohomologyKernel.LocalGeneralLinearGroup₂ F) : pjZ F.Lc F.v₀ _ (inV u) = inV u := by
  conv_rhs => rw [← projAtPlace_mul_projAwayPlace (v₀ := F.v₀) (inV u), projAwayPlace_localInclusion hI, mul_one]
theorem localInclusion_injective₂ : Function.Injective inV := fun u u' e => by
  rw [← localProjection_localInclusion hI u, ← localProjection_localInclusion hI u', e]
variable (hL : IsLoc F.Lc F.pv F.κ)
include hL
theorem localProjection_mem_iwahori {g : F.Lc.G (2 * Rank.r)} (hg : g ∈ F.Lc.SemilocalIwahoriSubgroup _) : prV F g ∈ AutomorphicRepresentationsGL.Iw (F.pv F.v₀) (2 * Rank.r) :=
  (UnitaryCusps.IwahoriCompletionComparison.mem_closure_iwahoriGenerators_iff_map_mem (F.κ F.v₀) (hL.int F.v₀) (UnitaryCusps.IwahoriCompletionComparison.norm_ϖ hL F.v₀) (g F.v₀)).1 ((UnitaryCusps.IwahoriCompletionComparison.mem_iwahori_pi_iff _ _ g).1 hg F.v₀)
theorem localInclusion_mem_iwahori_iff (u : InteriorCohomologyKernel.LocalGeneralLinearGroup₂ F) : inV u ∈ F.Lc.SemilocalIwahoriSubgroup _ ↔ u ∈ AutomorphicRepresentationsGL.Iw (F.pv F.v₀) (2 * Rank.r) := by
  refine ⟨fun h => localProjection_localInclusion hI u ▸ localProjection_mem_iwahori hI hL h, fun h => ?_⟩
  rw [UnitaryCusps.IwahoriCompletionComparison.mem_iwahori_pi_iff]
  intro w; by_cases e : w = F.v₀
  · subst e
    refine (UnitaryCusps.IwahoriCompletionComparison.mem_closure_iwahoriGenerators_iff_map_mem (F.κ _) (hL.int _) (UnitaryCusps.IwahoriCompletionComparison.norm_ϖ hL _) _).2 ?_
    have : Matrix.GeneralLinearGroup.map (F.κ F.v₀).toRingHom (inV u F.v₀) = u := localProjection_localInclusion hI u
    rw [this]; exact h
  · rw [(hI u).2 w e]; exact one_mem _
end gv
end PhiModuleTheory.LocalFactorProjections
end
end
section

open scoped Classical

noncomputable section
namespace PhiModuleTheory.RightInvariantOperatorEquivalence

section gen
variable {S 𝒢 : Type} [Field S] [Group 𝒢] (K : Subgroup 𝒢)
def IsRightInvariantFunction (F : 𝒢 → S) : Prop := ∀ g, ∀ k ∈ K, F (g * k) = F g
def Eqv (y y' : MonoidAlgebra S 𝒢) : Prop := ∀ F, IsRightInvariantFunction K F → ArithmeticGroupCohomology.transl S y F = ArithmeticGroupCohomology.transl S y' F
def Pres (y : MonoidAlgebra S 𝒢) : Prop := ∀ F, IsRightInvariantFunction K F → IsRightInvariantFunction K (ArithmeticGroupCohomology.transl S y F)
variable {K}
theorem eqv_refl (y : MonoidAlgebra S 𝒢) : Eqv K y y := fun _ _ => rfl
theorem eqv_symm {y y' : MonoidAlgebra S 𝒢} (h : Eqv K y y') : Eqv K y' y := fun F hF => (h F hF).symm
theorem eqv_trans {y y' y'' : MonoidAlgebra S 𝒢} (h : Eqv K y y') (h' : Eqv K y' y'') : Eqv K y y'' :=
  fun F hF => (h F hF).trans (h' F hF)
theorem eqv_add {y₁ y₂ y₁' y₂' : MonoidAlgebra S 𝒢} (h : Eqv K y₁ y₂) (h' : Eqv K y₁' y₂') : Eqv K (y₁ + y₁') (y₂ + y₂') :=
  fun F hF => by rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, h F hF, h' F hF]
theorem eqv_sub {y₁ y₂ y₁' y₂' : MonoidAlgebra S 𝒢} (h : Eqv K y₁ y₂) (h' : Eqv K y₁' y₂') : Eqv K (y₁ - y₁') (y₂ - y₂') :=
  fun F hF => by rw [map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply, h F hF, h' F hF]
theorem eqv_smul (c : S) {y y' : MonoidAlgebra S 𝒢} (h : Eqv K y y') : Eqv K (c • y) (c • y') :=
  fun F hF => by rw [map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, h F hF]
theorem eqv_mul {y₁ y₂ y₁' y₂' : MonoidAlgebra S 𝒢} (h : Eqv K y₁ y₂) (h' : Eqv K y₁' y₂') (hp : Pres K y₂') :
    Eqv K (y₁ * y₁') (y₂ * y₂') := fun F hF => by
  rw [map_mul, map_mul, Module.End.mul_eq_comp, Module.End.mul_eq_comp, LinearMap.comp_apply, LinearMap.comp_apply,
    h' F hF, h _ (hp F hF)]
theorem eqv_sum {ι : Type} (s : Finset ι) {y y' : ι → MonoidAlgebra S 𝒢} (h : ∀ i ∈ s, Eqv K (y i) (y' i)) :
    Eqv K (∑ i ∈ s, y i) (∑ i ∈ s, y' i) := by
  induction s using Finset.induction_on with
  | empty => simpa using eqv_refl 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact eqv_add (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
theorem pres_of_eqv {y y' : MonoidAlgebra S 𝒢} (h : Eqv K y y') (hp : Pres K y') : Pres K y :=
  fun F hF => by rw [h F hF]; exact hp F hF
theorem pres_add {y y' : MonoidAlgebra S 𝒢} (h : Pres K y) (h' : Pres K y') : Pres K (y + y') := fun F hF g k hk => by
  rw [map_add, LinearMap.add_apply, Pi.add_apply, Pi.add_apply, h F hF g k hk, h' F hF g k hk]
theorem pres_smul (c : S) {y : MonoidAlgebra S 𝒢} (h : Pres K y) : Pres K (c • y) := fun F hF g k hk => by
  rw [map_smul, LinearMap.smul_apply, Pi.smul_apply, Pi.smul_apply, h F hF g k hk]
theorem pres_mul {y y' : MonoidAlgebra S 𝒢} (h : Pres K y) (h' : Pres K y') : Pres K (y * y') := fun F hF => by
  rw [map_mul, Module.End.mul_eq_comp, LinearMap.comp_apply]; exact h _ (h' F hF)
theorem pres_one : Pres K (1 : MonoidAlgebra S 𝒢) := fun F hF => by rw [map_one]; exact hF
theorem pres_zero : Pres K (0 : MonoidAlgebra S 𝒢) := fun F hF g k hk => by simp
theorem pres_sum {ι : Type} (s : Finset ι) {y : ι → MonoidAlgebra S 𝒢} (h : ∀ i ∈ s, Pres K (y i)) :
    Pres K (∑ i ∈ s, y i) := by
  induction s using Finset.induction_on with
  | empty => simpa using pres_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact pres_add (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
theorem eqv_single_mul {k : 𝒢} (hk : k ∈ K) {y : MonoidAlgebra S 𝒢} (hp : Pres K y) :
    Eqv K (MonoidAlgebra.single k 1 * y) y := fun F hF => by
  funext g
  rw [map_mul, Module.End.mul_apply, ArithmeticGroupCohomology.transl_single, one_smul, hp F hF g k hk]

def leftCosetIndicator₂ (c : 𝒢 ⧸ K) (g : 𝒢) : S := if g⁻¹ * c.out ∈ K then 1 else 0
theorem leftCosetIndicator_rightInvariant (c : 𝒢 ⧸ K) : IsRightInvariantFunction K (leftCosetIndicator₂ (S := S) c) := fun g k hk => by
  unfold leftCosetIndicator₂
  rw [mul_inv_rev, mul_assoc]
  congr 1
  exact propext (Subgroup.mul_mem_cancel_left _ (inv_mem hk))
def cosetTotalWeight (c : 𝒢 ⧸ K) (y : MonoidAlgebra S 𝒢) : S := ArithmeticGroupCohomology.transl S y (leftCosetIndicator₂ c) 1
theorem cosetTotalWeight_eq_of_equiv {c : 𝒢 ⧸ K} {y y' : MonoidAlgebra S 𝒢} (h : Eqv K y y') : cosetTotalWeight c y = cosetTotalWeight c y' := by
  unfold cosetTotalWeight; rw [h _ (leftCosetIndicator_rightInvariant (S := S) c)]
theorem transl_apply (y : MonoidAlgebra S 𝒢) (F : 𝒢 → S) (g : 𝒢) :
    ArithmeticGroupCohomology.transl S y F g = y.coeff.sum fun h a => a * F (g * h) := by
  induction y using MonoidAlgebra.induction_linear with
  | zero => simp
  | add y y' hy hy' =>
    rw [map_add, LinearMap.add_apply, Pi.add_apply, hy, hy', MonoidAlgebra.coeff_add]
    exact (Finsupp.sum_add_index' (fun _ => by simp) fun _ _ _ => add_mul _ _ _).symm
  | single h a => simp [ArithmeticGroupCohomology.transl_single]
theorem cosetTotalWeight_apply (c : 𝒢 ⧸ K) (y : MonoidAlgebra S 𝒢) :
    cosetTotalWeight c y = y.coeff.sum fun h a => if h⁻¹ * c.out ∈ K then a else 0 := by
  unfold cosetTotalWeight; rw [transl_apply]
  congr 1; funext h a; unfold leftCosetIndicator₂; rw [one_mul]; split_ifs <;> simp
end gen

section loc
variable {S 𝒢 H : Type} [Field S] [CharZero S] [Group 𝒢] [Group H] (ι' : H →* 𝒢)
def localGroupAlgebraMap : MonoidAlgebra ℚ H →+* MonoidAlgebra S 𝒢 :=
  (MonoidAlgebra.mapDomainRingHom S ι').comp (MonoidAlgebra.mapRingHom H (algebraMap ℚ S))
theorem localGroupAlgebraMap_single (u : H) (c : ℚ) : localGroupAlgebraMap (S := S) ι' (MonoidAlgebra.single u c) = MonoidAlgebra.single (ι' u) (c : S) := by
  simp [localGroupAlgebraMap, MonoidAlgebra.mapRingHom, MonoidAlgebra.map_single, MonoidAlgebra.mapDomain_single]
theorem transl_localGroupAlgebraMap (z : MonoidAlgebra ℚ H) (F : 𝒢 → S) (g : 𝒢) :
    ArithmeticGroupCohomology.transl S (localGroupAlgebraMap (S := S) ι' z) F g = ArithmeticGroupCohomology.transl S z (fun u => F (g * ι' u)) 1 := by
  induction z using MonoidAlgebra.induction_linear with
  | zero => simp
  | add y y' hy hy' => simp only [map_add, LinearMap.add_apply, Pi.add_apply, hy, hy']
  | single u c => rw [localGroupAlgebraMap_single, ArithmeticGroupCohomology.transl_single, ArithmeticGroupCohomology.transl_single, one_mul, Rat.smul_def, smul_eq_mul]
variable {ι'} (Iw : Subgroup H)
theorem transl_congr {z z' : MonoidAlgebra ℚ H} (hz : z - z' ∈ (ArithmeticGroupCohomology.Level.triv ℚ Iw).ideal) (F : 𝒢 → S)
    (hF : ∀ g, ∀ k ∈ Iw, F (g * ι' k) = F g) : ArithmeticGroupCohomology.transl S (localGroupAlgebraMap (S := S) ι' z) F = ArithmeticGroupCohomology.transl S (localGroupAlgebraMap (S := S) ι' z') F := by
  funext g
  rw [transl_localGroupAlgebraMap, transl_localGroupAlgebraMap]
  have hf : (fun u => F (g * ι' u)) ∈ (ArithmeticGroupCohomology.Level.triv ℚ Iw).sub S := fun k u => by
    have e : F (g * (ι' u * ι' k)) = F (g * ι' u) := by rw [← mul_assoc, hF _ _ k.2]
    simp only [ArithmeticGroupCohomology.Level.triv, map_mul, e]; exact (one_smul ℚ _).symm
  exact congrFun (ArithmeticGroupCohomology.Level.Act.congr S hz hf) 1
end loc
end PhiModuleTheory.RightInvariantOperatorEquivalence
end
end
section

open scoped Classical

noncomputable section
namespace PhiModuleTheory.GroupSplittingDoubleCoset
open Classicality PhiModuleTheory.RightInvariantOperatorEquivalence

section dcp
variable {𝒢 H : Type} [Group 𝒢] [Group H]
structure CommutingFactorDecomposition (K : Subgroup 𝒢) (Iw : Subgroup H) (ι' : H →* 𝒢) (pr : 𝒢 →* H) (pR : 𝒢 →* 𝒢) : Prop where
  split : ∀ g, ι' (pr g) * pR g = g
  comm : ∀ u g, ι' u * pR g = pR g * ι' u
  memK : ∀ g, g ∈ K ↔ pr g ∈ Iw ∧ pR g ∈ K
  prI : ∀ u, pr (ι' u) = u
  pRI : ∀ u, pR (ι' u) = 1
  prR : ∀ g, pr (pR g) = 1
  pRR : ∀ g, pR (pR g) = pR g
variable {K : Subgroup 𝒢} {Iw : Subgroup H} {ι' : H →* 𝒢} {pr : 𝒢 →* H} {pR : 𝒢 →* 𝒢} (hD : CommutingFactorDecomposition K Iw ι' pr pR)
include hD
theorem memI (u : H) : ι' u ∈ K ↔ u ∈ Iw := by
  rw [hD.memK, hD.prI, hD.pRI]; simp [one_mem]
theorem mem_of {g : 𝒢} (h1 : pr g ∈ Iw) (h2 : pR g ∈ K) : g ∈ K := (hD.memK g).2 ⟨h1, h2⟩
theorem proj_mem₂ {g : 𝒢} (h : g ∈ K) : pr g ∈ Iw := ((hD.memK g).1 h).1
theorem pR_mem_of_mem {g : 𝒢} (h : g ∈ K) : pR g ∈ K := ((hD.memK g).1 h).2
theorem sub_of {S : Type} [Field S] [CharZero S] {F : 𝒢 → S} (hF : IsRightInvariantFunction K F) (g : 𝒢) :
    (fun u => F (g * ι' u)) ∈ (ArithmeticGroupCohomology.Level.triv ℚ Iw).sub S := fun k u => by
  have e : F (g * ι' (u * k)) = F (g * ι' u) := by rw [map_mul, ← mul_assoc, hF _ _ ((memI hD _).2 k.2)]
  simp only [ArithmeticGroupCohomology.Level.triv, e]; exact (one_smul ℚ _).symm
theorem pres_localGroupAlgebraMap {S : Type} [Field S] [CharZero S] {z : MonoidAlgebra ℚ H} (hz : z ∈ (ArithmeticGroupCohomology.Level.triv ℚ Iw).hecke) :
    Pres K (localGroupAlgebraMap (S := S) ι' z) := fun F hF g k hk => by
  rw [transl_localGroupAlgebraMap, transl_localGroupAlgebraMap]
  have hk0 := proj_mem₂ hD hk
  have e : (fun u => F (g * k * ι' u)) = fun u => (fun u' => F (g * ι' u')) (pr k * u) := by
    funext u
    have : g * k * ι' u = g * ι' (pr k * u) * pR k := by
      conv_lhs => rw [← hD.split k]
      rw [map_mul, mul_assoc, mul_assoc, mul_assoc, mul_assoc, hD.comm u k]
    rw [this, hF _ _ (pR_mem_of_mem hD hk)]
  rw [e]
  refine (ArithmeticGroupCohomology.transl_left S z (fun u' => F (g * ι' u')) (pr k) 1).trans ?_
  rw [mul_one]
  have hI : MonoidAlgebra.single (pr k) (1 : ℚ) * z - z ∈ (ArithmeticGroupCohomology.Level.triv ℚ Iw).ideal := by
    have g0 : MonoidAlgebra.single (pr k) (1 : ℚ) - 1 ∈ (ArithmeticGroupCohomology.Level.triv ℚ Iw).ideal := by
      have h := Ideal.subset_span (α := MonoidAlgebra ℚ H) (s := Set.range fun k : (ArithmeticGroupCohomology.Level.triv ℚ Iw).K =>
        MonoidAlgebra.single k.1 (1 : ℚ) - MonoidAlgebra.single 1 ((ArithmeticGroupCohomology.Level.triv ℚ Iw).χ k).val) ⟨⟨pr k, hk0⟩, rfl⟩
      simp only [ArithmeticGroupCohomology.Level.triv, MonoidHom.one_apply, Units.val_one, ← MonoidAlgebra.one_def] at h
      exact h
    have := hz _ g0
    rwa [sub_mul, one_mul] at this
  have := congrFun (ArithmeticGroupCohomology.Level.Act.congr S hI (sub_of hD hF g)) 1
  rw [map_mul, Module.End.mul_apply, ArithmeticGroupCohomology.transl_single, one_smul, one_mul] at this
  exact this
end dcp

section cs
variable {S 𝒢 : Type} [Field S] [Group 𝒢] {K : Subgroup 𝒢}
theorem sum_cos {α β : Type} (s : Finset α) (s' : Finset β) (e : α → 𝒢) (e' : β → 𝒢) {F : 𝒢 → S} (hF : IsRightInvariantFunction K F)
    (inj : ∀ a ∈ s, ∀ a' ∈ s, (e a)⁻¹ * e a' ∈ K → a = a') (inj' : ∀ b ∈ s', ∀ b' ∈ s', (e' b)⁻¹ * e' b' ∈ K → b = b')
    (hto : ∀ a ∈ s, ∃ b ∈ s', (e a)⁻¹ * e' b ∈ K) (hfro : ∀ b ∈ s', ∃ a ∈ s, (e a)⁻¹ * e' b ∈ K) :
    ∑ a ∈ s, F (e a) = ∑ b ∈ s', F (e' b) := by
  choose i hi hie using hto
  refine Finset.sum_bij (fun a ha => i a ha) (fun a ha => hi a ha) (fun a ha a' ha' h => ?_) (fun b hb => ?_) (fun a ha => ?_)
  · refine inj a ha a' ha' ?_
    have h1 := hie a ha; have h2 := hie a' ha'
    rw [h] at h1
    have := mul_mem h1 (inv_mem h2)
    simpa [mul_assoc] using this
  · obtain ⟨a, ha, hab⟩ := hfro b hb
    refine ⟨a, ha, inj' _ (hi a ha) _ hb ?_⟩
    have := mul_mem (inv_mem (hie a ha)) hab
    rwa [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at this
  · have := hF (e a) _ (hie a ha)
    rw [mul_inv_cancel_left] at this
    exact this.symm
end cs

section rep
variable {S 𝒢 H Γ σ : Type} [Field S] [CharZero S] [Group 𝒢] [Group H] [Group Γ] {Iw : Subgroup H} {ι' : H →* 𝒢}
  {pr : 𝒢 →* H} {pR : 𝒢 →* 𝒢} (P : HeckeMonoidDatum Γ 𝒢 σ) (hD : CommutingFactorDecomposition P.K Iw ι' pr pR) (a : σ)

theorem rep_inj {x : P.Δ} (hx : x ∈ P.rep a) {x' : P.Δ} (hx' : x' ∈ P.rep a) (h : (x : 𝒢)⁻¹ * x' ∈ P.K) : x = x' := by
  obtain ⟨k, hk, k', hk', e⟩ := P.dc a x hx
  refine (P.uniq a k hk).unique ⟨hx, ?_⟩ ⟨hx', ?_⟩
  · rw [e, show (k * P.t a * k' : 𝒢)⁻¹ * (k * P.t a) = k'⁻¹ by group]; exact inv_mem hk'
  · have h2 : (x : 𝒢)⁻¹ * (k * P.t a) ∈ P.K := by
      rw [e, show (k * P.t a * k' : 𝒢)⁻¹ * (k * P.t a) = k'⁻¹ by group]; exact inv_mem hk'
    have := mul_mem (inv_mem h) h2
    rwa [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at this
theorem rep_ex {k k' : 𝒢} (hk : k ∈ P.K) (hk' : k' ∈ P.K) : ∃ x ∈ P.rep a, (x : 𝒢)⁻¹ * (k * P.t a * k') ∈ P.K := by
  obtain ⟨x, ⟨hx, h⟩, -⟩ := P.uniq a k hk
  exact ⟨x, hx, by rw [← mul_assoc]; exact mul_mem h hk'⟩

abbrev orb (pr : 𝒢 →* H) (Iw : Subgroup H) : Set (H ⧸ Iw) := MulAction.orbit Iw ((pr (P.t a : 𝒢) : H) : H ⧸ Iw)
theorem orb_mk {k : H} (hk : k ∈ Iw) (g : H) : ((k * g : H) : H ⧸ Iw) ∈ MulAction.orbit Iw ((g : H) : H ⧸ Iw) :=
  ⟨⟨k, hk⟩, rfl⟩
theorem orb_out {g : H} {h : H ⧸ Iw} (hh : h ∈ MulAction.orbit Iw ((g : H) : H ⧸ Iw)) : ∃ k ∈ Iw, ∃ j ∈ Iw, h.out = k * g * j := by
  obtain ⟨⟨k, hk⟩, hh⟩ := hh
  have e0 : h = ((k * g : H) : H ⧸ Iw) := hh.symm
  subst e0
  have e := QuotientGroup.eq.1 (QuotientGroup.out_eq' ((k * g : H) : H ⧸ Iw)).symm
  exact ⟨k, hk, _, e, by group⟩
include hD
theorem out_mul_mem_doubleCoset {h : H ⧸ Iw} (hh : h ∈ orb P a pr Iw) {y : 𝒢} (hy : ∃ k₁ ∈ P.K, ∃ k₁' ∈ P.K, y = k₁ * P.t a * k₁') :
    ∃ k ∈ P.K, ∃ k' ∈ P.K, ι' h.out * pR y = k * P.t a * k' := by
  obtain ⟨k₀, hk₀, j, hj, e⟩ := orb_out hh
  obtain ⟨k₁, hk₁, k₁', hk₁', rfl⟩ := hy
  refine ⟨ι' k₀ * pR k₁, mem_of hD ?_ ?_, ι' j * pR k₁', mem_of hD ?_ ?_, ?_⟩
  · simpa [hD.prI, hD.prR] using hk₀
  · simpa [hD.pRI, hD.pRR] using pR_mem_of_mem hD hk₁
  · simpa [hD.prI, hD.prR] using hj
  · simpa [hD.pRI, hD.pRR] using pR_mem_of_mem hD hk₁'
  · conv_rhs => rw [← hD.split (P.t a : 𝒢)]
    rw [e, map_mul, map_mul, map_mul, map_mul]
    have c1 := hD.comm j k₁; have c2 := hD.comm j (P.t a); have c3 := hD.comm (pr (P.t a)) k₁
    calc ι' k₀ * ι' (pr ↑(P.t a)) * ι' j * (pR k₁ * pR ↑(P.t a) * pR k₁')
        = ι' k₀ * (ι' (pr ↑(P.t a)) * pR k₁) * pR ↑(P.t a) * (ι' j * pR k₁') := by
          rw [show ι' k₀ * ι' (pr ↑(P.t a)) * ι' j * (pR k₁ * pR ↑(P.t a) * pR k₁') =
            ι' k₀ * ι' (pr ↑(P.t a)) * (ι' j * pR k₁) * pR ↑(P.t a) * pR k₁' by group, c1,
            show ι' k₀ * ι' (pr ↑(P.t a)) * (pR k₁ * ι' j) * pR ↑(P.t a) * pR k₁' =
            ι' k₀ * ι' (pr ↑(P.t a)) * pR k₁ * (ι' j * pR ↑(P.t a)) * pR k₁' by group, c2]
          group
      _ = ι' k₀ * pR k₁ * (ι' (pr ↑(P.t a)) * pR ↑(P.t a)) * (ι' j * pR k₁') := by rw [c3]; group
theorem orb_fin : (orb P a pr Iw).Finite := by
  refine (Finset.finite_toSet ((P.rep a).image fun x : P.Δ => ((pr (x : 𝒢) : H) : H ⧸ Iw))).subset fun h hh => ?_
  obtain ⟨k, hk, k', hk', e⟩ := out_mul_mem_doubleCoset P hD a hh (y := P.t a) ⟨1, one_mem _, 1, one_mem _, by group⟩
  obtain ⟨x, hx, hxk⟩ := rep_ex P a hk hk'
  rw [← e] at hxk
  have := proj_mem₂ hD hxk
  simp only [map_mul, map_inv, hD.prI, hD.prR, mul_one] at this
  rw [Finset.coe_image]
  exact ⟨x, hx, (QuotientGroup.eq.2 this).trans (QuotientGroup.out_eq' h)⟩
end rep
end PhiModuleTheory.GroupSplittingDoubleCoset
end
end
section

open scoped Classical

noncomputable section
namespace PhiModuleTheory.RepresentativeSumTranslation
open Classicality PhiModuleTheory.RightInvariantOperatorEquivalence PhiModuleTheory.GroupSplittingDoubleCoset

section
variable {S 𝒢 H Γ σ : Type} [Field S] [CharZero S] [Group 𝒢] [Group H] [Group Γ] {Iw : Subgroup H} {ι' : H →* 𝒢}
  {pr : 𝒢 →* H} {pR : 𝒢 →* 𝒢} (P : HeckeMonoidDatum Γ 𝒢 σ) (a : σ)
def representativeSum : MonoidAlgebra S 𝒢 := ∑ x ∈ P.rep a, MonoidAlgebra.single (x : 𝒢) 1
theorem translate_representativeSum (F : 𝒢 → S) (g : 𝒢) : ArithmeticGroupCohomology.transl S (representativeSum (S := S) P a) F g = ∑ x ∈ P.rep a, F (g * x) := by
  simp [representativeSum, map_sum, ArithmeticGroupCohomology.transl_single]
theorem transl_dbl (hfin : (orb P a pr Iw).Finite) (F : 𝒢 → S) (g : 𝒢) :
    ArithmeticGroupCohomology.transl S (localGroupAlgebraMap (S := S) ι' (ArithmeticGroupCohomology.dbl ℚ (MonoidHom.id H) Iw (pr (P.t a : 𝒢)))) F g =
      ∑ h ∈ hfin.toFinset, F (g * ι' h.out) := by
  unfold ArithmeticGroupCohomology.dbl
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  simp [map_sum, localGroupAlgebraMap_single, ArithmeticGroupCohomology.transl_single]
def representativesInIwahoriCoset : Finset P.Δ := (P.rep a).filter fun y => (pr (y : 𝒢))⁻¹ * pr (P.t a : 𝒢) ∈ Iw

variable (hD : CommutingFactorDecomposition P.K Iw ι' pr pR)
include hD
theorem inj_out {h h' : H ⧸ Iw} (e : (ι' h.out)⁻¹ * ι' h'.out ∈ P.K) : h = h' := by
  rw [← map_inv, ← map_mul, memI hD] at e
  rw [← QuotientGroup.out_eq' h, ← QuotientGroup.out_eq' h']
  exact QuotientGroup.eq.2 e
theorem pr_mem_orb {x : P.Δ} (hx : x ∈ P.rep a) : ((pr (x : 𝒢) : H) : H ⧸ Iw) ∈ orb P a pr Iw := by
  obtain ⟨k, hk, k', hk', e⟩ := P.dc a x hx
  have : ((pr (x : 𝒢) : H) : H ⧸ Iw) = ((pr k * pr (P.t a : 𝒢) : H) : H ⧸ Iw) := by
    refine QuotientGroup.eq.2 ?_
    rw [e, map_mul, map_mul]
    simpa [mul_assoc] using inv_mem (proj_mem₂ hD hk')
  rw [this]; exact orb_mk (proj_mem₂ hD hk) _
theorem proj_inv_mul_out_mem_iwahori {x : P.Δ} : (pr (x : 𝒢))⁻¹ * (((pr (x : 𝒢) : H) : H ⧸ Iw).out) ∈ Iw :=
  QuotientGroup.eq.1 (QuotientGroup.out_eq' ((pr (x : 𝒢) : H) : H ⧸ Iw)).symm

theorem eqv_U (hpR : pR (P.t a : 𝒢) = 1) :
    Eqv P.K (representativeSum (S := S) P a) (localGroupAlgebraMap (S := S) ι' (ArithmeticGroupCohomology.dbl ℚ (MonoidHom.id H) Iw (pr (P.t a : 𝒢)))) := fun F hF => by
  have hfin := orb_fin P hD a
  funext g
  rw [translate_representativeSum, transl_dbl P a hfin]
  have hF' : IsRightInvariantFunction P.K fun y => F (g * y) := fun y k hk => by show F (g * (y * k)) = F (g * y); rw [← mul_assoc, hF _ _ hk]
  refine sum_cos (P.rep a) hfin.toFinset (fun x => (x : 𝒢)) (fun h => ι' h.out) hF'
    (fun x hx x' hx' e => rep_inj P a hx hx' e) (fun h _ h' _ e => inj_out P hD e) (fun x hx => ?_) (fun h hh => ?_)
  · refine ⟨_, hfin.mem_toFinset.2 (pr_mem_orb P a hD hx), mem_of hD ?_ ?_⟩
    · simpa [hD.prI] using proj_inv_mul_out_mem_iwahori P hD
    · obtain ⟨k, hk, k', hk', e⟩ := P.dc a x hx
      simp only [map_mul, map_inv, hD.pRI, mul_one, e, hpR]
      exact inv_mem (mul_mem (pR_mem_of_mem hD hk) (pR_mem_of_mem hD hk'))
  · obtain ⟨k, hk, k', hk', e⟩ := out_mul_mem_doubleCoset P hD a (hfin.mem_toFinset.1 hh) (y := P.t a) ⟨1, one_mem _, 1, one_mem _, by group⟩
    rw [hpR, mul_one] at e
    obtain ⟨x, hx, hxk⟩ := rep_ex P a hk hk'
    exact ⟨x, hx, e ▸ hxk⟩

theorem slice (hfin : (orb P a pr Iw).Finite) {F : 𝒢 → S} (hF : IsRightInvariantFunction P.K F) (g : 𝒢) :
    ∑ x ∈ P.rep a, F (g * x) = ∑ p ∈ (hfin.toFinset ×ˢ representativesInIwahoriCoset (pr := pr) (Iw := Iw) P a : Finset ((H ⧸ Iw) × P.Δ)), F (g * (ι' p.1.out * pR p.2)) := by
  have hF' : IsRightInvariantFunction P.K fun y => F (g * y) := fun y k hk => by show F (g * (y * k)) = F (g * y); rw [← mul_assoc, hF _ _ hk]
  refine sum_cos (P.rep a) _ (fun x => (x : 𝒢)) (fun p : (H ⧸ Iw) × P.Δ => ι' p.1.out * pR p.2) hF'
    (fun x hx x' hx' e => rep_inj P a hx hx' e) (fun p hp p' hp' e => ?_) (fun x hx => ?_) (fun p hp => ?_)
  · obtain ⟨hp1, hp2⟩ := Finset.mem_product.1 hp
    obtain ⟨hp1', hp2'⟩ := Finset.mem_product.1 hp'
    have e1 := proj_mem₂ hD e
    have e2 := pR_mem_of_mem hD e
    simp only [mul_inv_rev, map_mul, map_inv, hD.prI, hD.prR, hD.pRI, hD.pRR, mul_one, one_mul, inv_one] at e1 e2
    have h1 : p.1 = p'.1 := inj_out P hD (by rw [← map_inv, ← map_mul]; exact (memI hD _).2 (by simpa using e1))
    have y1 := (Finset.mem_filter.1 hp2).2
    have y2 := (Finset.mem_filter.1 hp2').2
    have h2 : p.2 = p'.2 := by
      refine rep_inj P a (Finset.mem_filter.1 hp2).1 (Finset.mem_filter.1 hp2').1 (mem_of hD ?_ ?_)
      · have := mul_mem y1 (inv_mem y2)
        simpa [mul_assoc] using this
      · simpa using e2
    exact Prod.ext h1 h2
  · obtain ⟨k, hk, k', hk', e⟩ := P.dc a x hx
    obtain ⟨y, hy, hyk⟩ := rep_ex P a (pR_mem_of_mem hD hk) (one_mem _)
    rw [mul_one] at hyk
    refine ⟨(((pr (x : 𝒢) : H) : H ⧸ Iw), y), Finset.mem_product.2 ⟨hfin.mem_toFinset.2 (pr_mem_orb P a hD hx),
      Finset.mem_filter.2 ⟨hy, ?_⟩⟩, mem_of hD ?_ ?_⟩
    · simpa [hD.prR] using proj_mem₂ hD hyk
    · simpa [hD.prI, hD.prR, mul_assoc] using proj_inv_mul_out_mem_iwahori P hD
    · have h2 := pR_mem_of_mem hD hyk
      simp only [map_mul, map_inv, hD.pRR] at h2
      simp only [map_mul, map_inv, hD.pRI, one_mul, hD.pRR, e]
      have := mul_mem (inv_mem (pR_mem_of_mem hD hk')) (inv_mem h2)
      simpa [mul_assoc] using this
  · obtain ⟨hp1, hp2⟩ := Finset.mem_product.1 hp
    obtain ⟨k, hk, k', hk', e⟩ := out_mul_mem_doubleCoset P hD a (hfin.mem_toFinset.1 hp1) (P.dc a p.2 (Finset.mem_filter.1 hp2).1)
    obtain ⟨x, hx, hxk⟩ := rep_ex P a hk hk'
    exact ⟨x, hx, e ▸ hxk⟩
end

section comm
variable {S 𝒢 H Γ σ : Type} [Field S] [CharZero S] [Group 𝒢] [Group H] [Group Γ] {Iw : Subgroup H} {ι' : H →* 𝒢}
  {pr : 𝒢 →* H} {pR : 𝒢 →* 𝒢} (P : HeckeMonoidDatum Γ 𝒢 σ) (a : σ) (hD : CommutingFactorDecomposition P.K Iw ι' pr pR)
include hD
theorem eqv_comm {z : MonoidAlgebra ℚ H} (hz : z ∈ (ArithmeticGroupCohomology.Level.triv ℚ Iw).hecke)
    (hc : ArithmeticGroupCohomology.dbl ℚ (MonoidHom.id H) Iw (pr (P.t a : 𝒢)) * z - z * ArithmeticGroupCohomology.dbl ℚ (MonoidHom.id H) Iw (pr (P.t a : 𝒢)) ∈
      (ArithmeticGroupCohomology.Level.triv ℚ Iw).ideal) :
    Eqv P.K (representativeSum (S := S) P a * localGroupAlgebraMap (S := S) ι' z) (localGroupAlgebraMap ι' z * representativeSum P a) := fun F hF => by
  have hfin := orb_fin P hD a
  set Dd := ArithmeticGroupCohomology.dbl ℚ (MonoidHom.id H) Iw (pr (P.t a : 𝒢))
  funext g
  have hG : IsRightInvariantFunction P.K (ArithmeticGroupCohomology.transl S (localGroupAlgebraMap (S := S) ι' z) F) := pres_localGroupAlgebraMap hD hz F hF
  rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, translate_representativeSum, slice P a hD hfin hG g,
    Finset.sum_product_right, transl_localGroupAlgebraMap]
  have e1 : (fun u => ArithmeticGroupCohomology.transl S (representativeSum (S := S) P a) F (g * ι' u)) =
      ∑ y ∈ representativesInIwahoriCoset (pr := pr) (Iw := Iw) P a, fun u => ∑ h ∈ hfin.toFinset, F (g * ι' u * (ι' h.out * pR y)) := by
    funext u
    rw [translate_representativeSum, slice P a hD hfin hF, Finset.sum_product_right, Finset.sum_apply]
  rw [e1, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  set Fy : 𝒢 → S := fun g' => F (g' * pR y)
  have hFy : ∀ g', ∀ k ∈ Iw, Fy (g' * ι' k) = Fy g' := fun g' k hk => by
    show F (g' * ι' k * pR y) = F (g' * pR y)
    rw [mul_assoc, hD.comm, ← mul_assoc, hF _ _ ((memI hD k).2 hk)]
  have l1 : ∀ h : H ⧸ Iw, ArithmeticGroupCohomology.transl S (localGroupAlgebraMap (S := S) ι' z) F (g * (ι' h.out * pR y)) =
      ArithmeticGroupCohomology.transl S (localGroupAlgebraMap (S := S) ι' z) Fy (g * ι' h.out) := fun h => by
    rw [transl_localGroupAlgebraMap, transl_localGroupAlgebraMap]
    refine congrArg (fun f => (ArithmeticGroupCohomology.transl S z) f 1) (funext fun u => ?_)
    show F (g * (ι' h.out * pR y) * ι' u) = F (g * ι' h.out * ι' u * pR y)
    simp only [mul_assoc]; rw [hD.comm u (y : 𝒢)]
  have l2 : (fun u => ∑ h ∈ hfin.toFinset, F (g * ι' u * (ι' h.out * pR y))) =
      fun u => ArithmeticGroupCohomology.transl S (localGroupAlgebraMap (S := S) ι' Dd) Fy (g * ι' u) := by
    funext u
    rw [transl_dbl P a hfin]
    refine Finset.sum_congr rfl fun h _ => ?_
    show F (g * ι' u * (ι' h.out * pR y)) = F (g * ι' u * ι' h.out * pR y)
    rw [← mul_assoc]
  simp_rw [l1]
  rw [l2, ← transl_dbl P a hfin (ArithmeticGroupCohomology.transl S (localGroupAlgebraMap (S := S) ι' z) Fy) g, ← Module.End.mul_apply, ← map_mul,
    ← transl_localGroupAlgebraMap ι' z (ArithmeticGroupCohomology.transl S (localGroupAlgebraMap (S := S) ι' Dd) Fy) g, ← Module.End.mul_apply, ← map_mul, ← map_mul, ← map_mul]
  exact congrFun (transl_congr Iw hc Fy hFy) g
end comm
end PhiModuleTheory.RepresentativeSumTranslation
end
end
section

open scoped Classical

noncomputable section
namespace PhiModuleTheory.GroupAlgebraOperator
open PhiModuleTheory.RightInvariantOperatorEquivalence PhiModuleTheory.GroupSplittingDoubleCoset

section
variable {S 𝒢 H : Type} [Field S] [CharZero S] [Group 𝒢] [Group H] {K : Subgroup 𝒢} {Iw : Subgroup H} {ι' : H →* 𝒢}
  {pr : 𝒢 →* H} {pR : 𝒢 →* 𝒢} {σ : Type} (a : (ArithmeticGroupCohomology.Level.triv ℚ Iw).Act (MvPolynomial σ ℚ))

def opA (ι' : H →* 𝒢) (P : MvPolynomial σ S) : MonoidAlgebra S 𝒢 :=
  (AddMonoidAlgebra.coeff P).sum fun m c => c • localGroupAlgebraMap (S := S) ι' (a.op (MvPolynomial.monomial m 1))
theorem polynomialOperator_add (P Q : MvPolynomial σ S) : opA a ι' (P + Q) = opA a ι' P + opA a ι' Q := by
  unfold opA; rw [AddMonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (fun _ => zero_smul _ _) fun _ _ _ => add_smul _ _ _
theorem polynomialOperator_zero : opA a ι' (0 : MvPolynomial σ S) = 0 := by
  unfold opA; rw [AddMonoidAlgebra.coeff_zero]; exact Finsupp.sum_zero_index
theorem polynomialOperator_monomial (m : σ →₀ ℕ) (c : S) :
    opA a ι' (MvPolynomial.monomial m c) = c • localGroupAlgebraMap (S := S) ι' (a.op (MvPolynomial.monomial m 1)) := by
  unfold opA; rw [← MvPolynomial.single_eq_monomial, AddMonoidAlgebra.coeff_single]
  exact Finsupp.sum_single_index (zero_smul _ _)
theorem polynomialOperator_smul (c : S) (P : MvPolynomial σ S) : opA a ι' (c • P) = c • opA a ι' P := by
  induction P using MvPolynomial.induction_on' with
  | monomial m d => rw [MvPolynomial.smul_monomial, polynomialOperator_monomial, polynomialOperator_monomial, smul_eq_mul, mul_smul]
  | add P Q hP hQ => rw [smul_add, polynomialOperator_add, polynomialOperator_add, hP, hQ, smul_add]

variable (hD : CommutingFactorDecomposition K Iw ι' pr pR)
include hD
theorem eqv_of_ideal {z z' : MonoidAlgebra ℚ H} (h : z - z' ∈ (ArithmeticGroupCohomology.Level.triv ℚ Iw).ideal) :
    Eqv K (localGroupAlgebraMap (S := S) ι' z) (localGroupAlgebraMap ι' z') := fun F hF =>
  transl_congr Iw h F fun g k hk => hF _ _ ((memI hD k).2 hk)
theorem pres_op (t : MvPolynomial σ ℚ) : Pres K (localGroupAlgebraMap (S := S) ι' (a.op t)) := pres_localGroupAlgebraMap hD (a.mem t)
theorem polynomialOperator_preserves (P : MvPolynomial σ S) : Pres K (opA a ι' P) := by
  induction P using MvPolynomial.induction_on' with
  | monomial m d => rw [polynomialOperator_monomial]; exact pres_smul _ (pres_op a hD _)
  | add P Q hP hQ => rw [polynomialOperator_add]; exact pres_add hP hQ
theorem eqv_op_add (t t' : MvPolynomial σ ℚ) :
    Eqv K (localGroupAlgebraMap (S := S) ι' (a.op (t + t'))) (localGroupAlgebraMap ι' (a.op t) + localGroupAlgebraMap ι' (a.op t')) := by
  rw [← map_add]; exact eqv_of_ideal hD (a.add t t')
theorem eqv_op_mul (t t' : MvPolynomial σ ℚ) :
    Eqv K (localGroupAlgebraMap (S := S) ι' (a.op (t * t'))) (localGroupAlgebraMap ι' (a.op t) * localGroupAlgebraMap ι' (a.op t')) := by
  rw [← map_mul]; exact eqv_of_ideal hD (a.mul t t')
theorem eqv_op_C (q : ℚ) (t : MvPolynomial σ ℚ) :
    Eqv K (localGroupAlgebraMap (S := S) ι' (a.op (MvPolynomial.C q * t))) ((q : S) • localGroupAlgebraMap ι' (a.op t)) := by
  refine eqv_trans (eqv_op_mul a hD _ _) ?_
  have h1 : Eqv K (localGroupAlgebraMap (S := S) ι' (a.op (MvPolynomial.C q))) (localGroupAlgebraMap ι' (algebraMap ℚ (MonoidAlgebra ℚ H) q)) :=
    eqv_of_ideal hD (by simpa [MvPolynomial.algebraMap_eq] using a.alg q)
  refine eqv_trans (eqv_mul h1 (eqv_refl _) (pres_op a hD t)) ?_
  have e : localGroupAlgebraMap (S := S) ι' (algebraMap ℚ (MonoidAlgebra ℚ H) q) = MonoidAlgebra.single 1 (q : S) := by
    rw [MonoidAlgebra.coe_algebraMap, Function.comp_apply, localGroupAlgebraMap_single, map_one, Algebra.algebraMap_self, RingHom.id_apply]
  rw [e]
  intro F hF; funext g
  rw [map_mul, map_smul, Module.End.mul_apply, LinearMap.smul_apply, Pi.smul_apply, ArithmeticGroupCohomology.transl_single, mul_one]
theorem equiv_polynomialOperator_map (Q : MvPolynomial σ ℚ) :
    Eqv K (opA a ι' (MvPolynomial.map (algebraMap ℚ S) Q)) (localGroupAlgebraMap ι' (a.op Q)) := by
  induction Q using MvPolynomial.induction_on' with
  | monomial m q =>
    rw [MvPolynomial.map_monomial, polynomialOperator_monomial]
    have : MvPolynomial.monomial m q = MvPolynomial.C q * MvPolynomial.monomial m (1 : ℚ) := by
      rw [MvPolynomial.C_mul_monomial, mul_one]
    rw [this]
    exact eqv_symm (eqv_op_C a hD q _)
  | add P Q hP hQ =>
    rw [map_add, polynomialOperator_add]
    exact eqv_trans (eqv_add hP hQ) (eqv_symm (eqv_op_add a hD P Q))
theorem equiv_polynomialOperator_mul (P Q : MvPolynomial σ S) : Eqv K (opA a ι' P * opA a ι' Q) (opA a ι' (P * Q)) := by
  induction P using MvPolynomial.induction_on' with
  | monomial m c =>
    induction Q using MvPolynomial.induction_on' with
    | monomial m' c' =>
      rw [polynomialOperator_monomial, polynomialOperator_monomial, MvPolynomial.monomial_mul, polynomialOperator_monomial, smul_mul_smul_comm]
      refine eqv_smul _ (eqv_symm ?_)
      have := eqv_op_mul a hD (S := S) (MvPolynomial.monomial m 1) (MvPolynomial.monomial m' 1)
      rwa [MvPolynomial.monomial_mul, mul_one] at this
    | add Q Q' hQ hQ' =>
      rw [polynomialOperator_add, mul_add, mul_add, polynomialOperator_add]
      exact eqv_add hQ hQ'
  | add P P' hP hP' =>
    rw [polynomialOperator_add, add_mul, add_mul, polynomialOperator_add]
    exact eqv_add hP hP'
end
end PhiModuleTheory.GroupAlgebraOperator
end
end
section

open NumberField
open AutomorphicComparison (GLv)
open CharactersWithLocalConditions (Fld)
open LocalLiftingRing (Cf OE)
open IwahoriModel (Rank)
open scoped Classical

noncomputable section
namespace PhiModuleTheory.HeckeIdealizerStatements
open Classicality
def HeckeDoubleCosetInIdealizer : Prop := ∀ (H : Type) [Group H] (Iw : Subgroup H) (δ : H),
  ArithmeticGroupCohomology.dbl ℚ (MonoidHom.id H) Iw δ ∈ (ArithmeticGroupCohomology.Level.triv ℚ Iw).hecke
def IdealizerCommutation : Prop := ∀ (H : Type) [Group H] (Iw : Subgroup H) (N : ℕ) (q : ℚ) (e : ℕ)
  (a : (ArithmeticGroupCohomology.Level.triv ℚ Iw).Act (MvPolynomial (Fin N ⊕ Fin N) ℚ)),
  (∀ i ≤ N, ∀ y ∈ (ArithmeticGroupCohomology.Level.triv ℚ Iw).hecke,
    a.op (MvPolynomial.rename Sum.inl (MvPolynomial.esymm (Fin N) ℚ i)) * y -
      y * a.op (MvPolynomial.rename Sum.inl (MvPolynomial.esymm (Fin N) ℚ i)) ∈ (ArithmeticGroupCohomology.Level.triv ℚ Iw).ideal) →
  ∀ y ∈ (ArithmeticGroupCohomology.Level.triv ℚ Iw).hecke, a.op (offDiagonalThetaProduct N q ^ e) * y - y * a.op (offDiagonalThetaProduct N q ^ e) ∈ (ArithmeticGroupCohomology.Level.triv ℚ Iw).ideal
def TorusElementSameCoset : Prop := ∀ [Rank] (l : ℕ) [Fact l.Prime] (E : Cf l) (L : Fld) [NumberField L] [IsCMField L] (q : ℕ) (U : Ultrafilter ℕ)
  (F : UnitaryHeckeFrame l E L q U), IsLoc F.Lc F.pv F.κ → ∀ k : Fin (2 * Rank.r + 1),
  (UnitaryTraceFormula.tk (F.pv F.v₀) (2 * Rank.r) k.val)⁻¹ * PhiModuleTheory.LocalFactorProjections.prV F (F.Lc.tor (exU F.v₀ (Sum.inr k : IxU Rank.r))) ∈
    AutomorphicRepresentationsGL.Iw (F.pv F.v₀) (2 * Rank.r)
end PhiModuleTheory.HeckeIdealizerStatements
end
end
section

open NumberField CategoryTheory
open AutomorphicComparison (GLv)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ql)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false

noncomputable section
namespace PhiModuleTheory.WeightedKernelStatements
open Classicality Classicality.InteriorCohomologyKernel

section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {F : UnitaryHeckeFrame l E L q U} (D : ClassicalWeightData F)
def matL (B : Matrix (Fin D.d) (Fin D.d) (OE E)) (r : F.Pt.Δ) : (Fin D.d → D.M'.X) →ₗ[PS E 2] (Fin D.d → D.M'.X) :=
  LinearMap.pi fun a => ∑ b, algebraMap (OE E) (PS E 2) (B a b) • (D.M'.act r ∘ₗ LinearMap.proj b)
theorem matL_apply_eq_sum (B : Matrix (Fin D.d) (Fin D.d) (OE E)) (r : F.Pt.Δ) (x : Fin D.d → D.M'.X) (a : Fin D.d) :
    matL D B r x a = ∑ b, algebraMap (OE E) (PS E 2) (B a b) • D.M'.act r (x b) := by
  simp [matL]
def opK (i : ℕ) (B : Matrix (Fin D.d) (Fin D.d) (OE E)) (r : F.Pt.Δ) : Module.End (PS E 2) (D.V.q i).X :=
  Submodule.mapQ (D.V.F i) (D.V.F i) (matL D B r) fun (x : Fin D.d → D.M'.X) hx a _ => by
    show matL D B r x a ∈ D.M'.F i
    rw [matL_apply_eq_sum]
    exact Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (D.M'.stab i r _ (hx b trivial))
def IsKernelOfWeight (i : ℕ) (w : MonoidAlgebra (Ql l) (F.Lc.G (2 * Rank.r))) (Z : F.Lc.G (2 * Rank.r) →₀ Module.End (PS E 2) (D.V.q i).X) :
    Prop :=
  ∀ g, (Z g = 0 ∧ w.coeff g = 0) ∨ ∃ (B : Matrix (Fin D.d) (Fin D.d) (OE E)) (r : F.Pt.Δ),
    PhiModuleTheory.LocalFactorProjections.pjR F.Lc F.v₀ _ (r : F.Lc.G (2 * Rank.r)) = PhiModuleTheory.LocalFactorProjections.pjR F.Lc F.v₀ _ g ∧
    B.map (fun o => (o : Ql l)) = w.coeff g • D.LocalWeightRep (PhiModuleTheory.LocalFactorProjections.prV F g) ∧ Z g = opK D i B r
end

def ForAllAdmissibleData₂ (P : ∀ [Rank] (l : ℕ) [Fact l.Prime] (E : Cf l) (L : Fld) [NumberField L] [IsCMField L] (q : ℕ) (U : Ultrafilter ℕ)
    [IsLocalRing (PS E 2)] (F : UnitaryHeckeFrame l E L q U), ClassicalWeightData F → (F.Lc.Emb → Fin (2 * Rank.r) → ℤ) → Prop) : Prop :=
  ∀ [Rank] (l : ℕ) [Fact l.Prime] (E : Cf l) (L : Fld) [NumberField L] [IsCMField L] (q : ℕ) (U : Ultrafilter ℕ)
    [IsDiscreteValuationRing (OE E)] [IsLocalRing (PS E 2)] (F : UnitaryHeckeFrame l E L q U) (D : ClassicalWeightData F) μ, F.Ok → D.Ok μ → P l E L q U F D μ
def KernelWeightCosetInvariance : Prop := ForAllAdmissibleData₂ fun l _ E L _ _ q U _ F D μ => ∀ i w w' Z Z', IsKernelOfWeight D i w Z → IsKernelOfWeight D i w' Z' →
  (∀ C : F.Lc.G (2 * Rank.r) ⧸ F.Lc.SemilocalIwahoriSubgroup (2 * Rank.r), PhiModuleTheory.RightInvariantOperatorEquivalence.cosetTotalWeight C w = PhiModuleTheory.RightInvariantOperatorEquivalence.cosetTotalWeight C w') → KerEq F.Pt (D.V.q i) Z Z'
def KernelWeightConvolution : Prop := ForAllAdmissibleData₂ fun l _ E L _ _ q U _ F D μ => ∀ i w w' Z Z', IsKernelOfWeight D i w Z → IsKernelOfWeight D i w' Z' →
  IsKernelOfWeight D i (w * w') (endConvolution F.Pt (D.V.q i) Z Z')
def KernelWeightAdd : Prop := ForAllAdmissibleData₂ fun l _ E L _ _ q U _ F D μ => ∀ i w w' Z Z', IsKernelOfWeight D i w Z → IsKernelOfWeight D i w' Z' →
  IsKernelOfWeight D i (w + w') (Z + Z')
def WkU : Prop := ForAllAdmissibleData₂ fun l _ E L _ _ q U _ F D μ => ∀ i (a : IxU Rank.r),
  IsKernelOfWeight D i ((∏ e ∈ Finset.univ.filter (F.Lc.pl · = F.v₀), piE F.Lc e ^ ∑ j, μ e j * exU F.v₀ a F.v₀ j)⁻¹ •
    ∑ x ∈ F.Pt.rep a, MonoidAlgebra.single (x : F.Lc.G (2 * Rank.r)) 1) (uOperatorKernel F.Pt (D.V.q i) a)
def WkZ : Prop := ForAllAdmissibleData₂ fun l _ E L _ _ q U _ F D μ => ∀ i (c : Ql l) z Z, IsKernelOfTensorOperator D c z i Z →
  IsKernelOfWeight D i (c • PhiModuleTheory.RightInvariantOperatorEquivalence.localGroupAlgebraMap (S := Ql l) D.inV z) Z
def KernelWeightSingle : Prop := ForAllAdmissibleData₂ fun l _ E L _ _ q U _ F D μ => ∀ i k (hk : k ∈ F.Pt.K),
  IsKernelOfWeight D i (MonoidAlgebra.single k 1) (Finsupp.single k ((D.V.q i).act ⟨k, F.Pt.le k hk⟩))
def WkC : Prop := ForAllAdmissibleData₂ fun l _ E L _ _ q U _ F D μ => ∀ i (o : OE E),
  IsKernelOfWeight D i (MonoidAlgebra.single 1 (o : Ql l)) (Finsupp.single 1 (algebraMap (OE E) (PS E 2) o • LinearMap.id))
def TensorKernelTransition : Prop := ForAllAdmissibleData₂ fun l _ E L _ _ q U _ F D μ => ∀ (Z : TwistedFamilyData F) (o : F.Lc.V → Bool) (Φ : PowerSeriesCellFamily Z o) (c : Ql l) z i i'
  (hi : i ≤ i') K K' n (β : (ClassicalModuleTower D Φ).N n i ⟶ (ClassicalModuleTower D Φ).N n i) (β' : (ClassicalModuleTower D Φ).N n i' ⟶ (ClassicalModuleTower D Φ).N n i'),
  IsKernelOfTensorOperator D c z i K → IsKernelOfTensorOperator D c z i' K' → IsKer F.Pt (Φ.𝒳t.F n) (D.V.q i) K β → IsKer F.Pt (Φ.𝒳t.F n) (D.V.q i') K' β' →
  β' ≫ (ClassicalModuleTower D Φ).tr n hi = (ClassicalModuleTower D Φ).tr n hi ≫ β
def HeckeUZeroIsIdentity : Prop := ForAllAdmissibleData₂ fun l _ E L _ _ q U _ F D μ => ∀ (Z : TwistedFamilyData F) (o : F.Lc.V → Bool) (Φ : PowerSeriesCellFamily Z o) n i
  (f : ((ClassicalModuleTower D Φ).N n i).V), heckePolynomialElement Φ (MvPolynomial.X 0) n • f = f
end PhiModuleTheory.WeightedKernelStatements
end
end

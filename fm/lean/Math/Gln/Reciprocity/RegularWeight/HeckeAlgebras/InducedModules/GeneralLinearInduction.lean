import Gln.Reciprocity.RegularWeight.HeckeAlgebras.InducedModules.GeneralLinearStatement
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Annihilators.LevelAnnihilation
import Gln.Reciprocity.RegularWeight.AutomorphicForms.CohomologyVanishing.FiniteEndomorphismPolynomial
import Gln.Reciprocity.RegularWeight.PadicGroups.SupercuspidalTypes.Statements
import Gln.Reciprocity.RegularWeight.AutomorphicForms.TaylorWilesLevel.VanishingDegree
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.LevelIdeal
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.Defs
import Gln.Reciprocity.RegularWeight.Families.CoefficientRings.MatrixDivisibility
section

open ChangeOfWeight NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl transl)
open NormFunctor (LvJ IwahoriPowerSubgroupPi GQ IsHyperspecialOutsideLevel)
open Classicality Classicality.T
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.InducedDoubleCosetOperators

def dblX {L : Fld} [NumberField L] (m : ℕ) (w : Pl L) (δ : GL (Fin m) (Fv L w)) : Multiset (GLa L m) :=
  if h : (MulAction.orbit (SymplecticTransfer.IntegralGLSubgroup w (Fin m)) (δ : GL (Fin m) (Fv L w) ⧸ SymplecticTransfer.IntegralGLSubgroup w (Fin m))).Finite then
    h.toFinset.val.map fun c => localToAdelicGL w c.out else 0

theorem operator_eq_doubleCoset {L : Fld} [NumberField L] (m : ℕ) (w : Pl L) (δ : GL (Fin m) (Fv L w)) :
    NormFunctor.opS ℤ (dblX m w δ) = dbl ℤ (localToAdelicGL w) (SymplecticTransfer.IntegralGLSubgroup w (Fin m)) δ := by
  unfold dblX
  split_ifs with hf
  · rw [dbl, finsum_mem_eq_finite_toFinset_sum _ hf, NormFunctor.opS, Multiset.map_map]
    rfl
  · rw [dbl, finsum_mem_eq_zero_of_infinite]
    · simp [NormFunctor.opS]
    · refine Set.Infinite.mono (fun x hx => ⟨hx, ?_⟩) hf
      simp

theorem mem_dblX {L : Fld} [NumberField L] {m : ℕ} {w : Pl L} {δ : GL (Fin m) (Fv L w)} {h : GLa L m}
    (hh : h ∈ dblX m w δ) : ∃ c, h = localToAdelicGL w c := by
  unfold dblX at hh
  split_ifs at hh with hf
  · obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 hh
    exact ⟨_, rfl⟩
  · simp at hh

variable {L : Fld} [NumberField L] [IsCMField L] {m l q h : ℕ} [Fact l.Prime] {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U}
  {𝒬 : GlobalLevelData Λ m (GLa L m)} {Jl : LvJ L m} {S : Finset (Pl L)} {ix : ∀ n, 𝒬.I n → Pl L × ℕ × Bool} {O A 𝒢 σ : Type}
  [CommRing O] [CommRing A] [Algebra O A] [Group 𝒢] {J : Ideal A} {η : Fin h → A} {c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m}

theorem indOp (Pk : CochainPackage 𝒬 J (GLq L m) (AdelicGLBiSet L m) η c) (P : HeckeMonoidDatum (GLq L m) 𝒢 σ) (jp : GLa L m →* 𝒢) (hm : 0 < m)
    (hG : GeneralLinearGlobalData 𝒬 Jl ix) (hJ : IsHyperspecialOutsideLevel l Jl S) (hA : GeneralLinearAtP l jp Jl P) (n : ℕ) (a : FiniteCoefficientModule A P.Δ)
    (hI : (J ^ Λ.κ n • ⊤ : Submodule A a.X) = ⊥) :
    ∃ ev : (indRep P (Pk.𝒞.F n) a).V →+ (GLa L m → a.X),
      AutomorphicCohomology.IsInducedFunctionModule (rationalToAdelicGL₅ L m) (GeneralLinearInducedInput.InducedModuleLevel 𝒬 P jp n) (IntegralDuality.FunctionModelKernelOperator.kap P a jp _ (GeneralLinearInducedInput.jp_mem_of_mem_kg 𝒬 P jp n)) (indRep P (Pk.𝒞.F n) a) ev ∧
      (∀ (i : 𝒬.I n) x g, ev ((C (𝒬.op J n i) : MvPolynomial σ (𝒬.R J n)) • x) g =
        transl a.X (dbl ℤ (localToAdelicGL (ix n i).1) (SymplecticTransfer.IntegralGLSubgroup (ix n i).1 (Fin m))
          (if (ix n i).2.2 then UnitaryTraceFormula.tk (ix n i).1 m (ix n i).2.1 else (UnitaryTraceFormula.tk (ix n i).1 m (ix n i).2.1)⁻¹)) (ev x) g) := by
  obtain ⟨pr, hpr, -, -, -⟩ := IntegralDuality.packG L m l Jl S hm hJ
  obtain ⟨sp, hs⟩ := IntegralDuality.FunctionModelSection.exists_commutingSection_GL 𝒬 P jp hA hG pr hpr n
  have he := IntegralDuality.FunctionModelSection.fnId 𝒬 J P Pk.𝒞 Pk.e Pk.hC n a hI
  refine ⟨IntegralDuality.FunctionModelKernelOperator.ev P (Pk.𝒞.F n) a (IntegralDuality.TaylorWilesOperatorEvaluation.eQ 𝒬 J P Pk.𝒞 Pk.e n a hI) jp,
    IntegralDuality.InducedRestrictionGL.indRep_induced_GL 𝒬 J P Pk.𝒞 Pk.e Pk.hC n a hI sp jp hs (fun _ => rfl), fun i x g => ?_⟩
  have hops := (hG.ops n i).2.2.2.2
  rw [← operator_eq_doubleCoset] at hops
  have hX : ∀ x z, IntegralDuality.TaylorWilesOperatorEvaluation.eQ 𝒬 J P Pk.𝒞 Pk.e n a hI (𝒬.op J n i • x) z =
      ((dblX m (ix n i).1 (if (ix n i).2.2 then UnitaryTraceFormula.tk (ix n i).1 m (ix n i).2.1 else (UnitaryTraceFormula.tk (ix n i).1 m (ix n i).2.1)⁻¹)).map
        fun h => IntegralDuality.TaylorWilesOperatorEvaluation.eQ 𝒬 J P Pk.𝒞 Pk.e n a hI x (z * h)).sum := fun x z => by
    rw [IntegralDuality.TaylorWilesOperatorEvaluation.eQ_tr 𝒬 J P Pk.𝒞 Pk.e n a hI _ (𝒬.X n i) (fun x z => Pk.hC.operatorDatum n _ i x z)]
    refine IntegralDuality.TranslationHeckeCompatibility.sum_congr _ _ hops _ (fun k' hk' g => ?_) z
    refine (he.rng _).1 ⟨x, rfl⟩ k' ⟨hk'.1, ?_⟩ g
    show (𝒬.D n).p k' ∈ IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)
    have : (𝒬.D n).p k' ∈ (⊥ : Subgroup (GQ (Λ.w n) m)) := hk'.2
    rw [Subgroup.mem_bot.1 this]; exact one_mem _
  have hk := IntegralDuality.FunctionModelKernelOperator.kerOp_one he hs (𝒬.op J n i) _ (fun h hh => by
    obtain ⟨c, rfl⟩ := mem_dblX hh
    exact (IntegralDuality.PrimeToLProjectionTrivial.triv_loc pr hpr hA (hG.ops n i).1 c).1) hX x g
  rw [hk, ← operator_eq_doubleCoset, IntegralDuality.TranslationHeckeCompatibility.transl_eq_multiset_sum]
  exact IntegralDuality.FunctionModelKernelOperator.multiset_sum_single_one_apply (fun h => h) _ _

end IntegralDuality.InducedDoubleCosetOperators
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl transl)
open NormFunctor (LvJ IwahoriPowerSubgroupPi)
open Classicality Classicality.T
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality.GeneralLinearInducedLevel
def GeneralLinearLevelClauses : Prop := ForallGLData fun L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp =>
    ∀ a : FiniteCoefficientModule A P.Δ, ∃ (k₀ : ℕ) (mm₀ : Pl L → ℕ), ∀ n, (J ^ Λ.κ n • ⊤ : Submodule A a.X) = ⊥ →
      (∀ v : a.X, (l : A) ^ k₀ • v = 0) ∧
      ∀ (Sn : Finset (Pl L)) (mm : Pl L → ℕ), S ⊆ Sn → (∀ i, Λ.w n i ∈ Sn) → (∀ w ∈ S, mm₀ w ≤ mm w) →
        (∀ i, 1 ≤ mm (Λ.w n i)) →
        AutomorphicCohomology.LevelAnnihilationClasses.kmm m Sn mm ≤ GeneralLinearInducedInput.InducedModuleLevel 𝒬 P jp n ∧
        ((AutomorphicCohomology.LevelAnnihilationClasses.kmm m Sn mm).subgroupOf (GeneralLinearInducedInput.InducedModuleLevel 𝒬 P jp n)).Normal ∧
        ∀ k : GeneralLinearInducedInput.InducedModuleLevel 𝒬 P jp n, k.1 ∈ AutomorphicCohomology.LevelAnnihilationClasses.kmm m Sn mm → IntegralDuality.FunctionModelKernelOperator.kap P a jp _ (GeneralLinearInducedInput.jp_mem_of_mem_kg 𝒬 P jp n) k = 1

theorem generalLinearInducedModule_of_level (hL : GeneralLinearLevelClauses) : IntegralDuality.GeneralLinearInducedModule := by
  intro L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp hm hG hJ hA hη hl a
  obtain ⟨k₀, mm₀, hk⟩ := hL L m l q h U Λ 𝒬 Jl S ix O A 𝒢 σ J η c Pk P jp hm hG hJ hA hη hl a
  refine ⟨k₀, mm₀, fun n hI => ?_⟩
  obtain ⟨h1, h4⟩ := hk n hI
  obtain ⟨ev, hev, hop⟩ := IntegralDuality.InducedDoubleCosetOperators.indOp Pk P jp hm hG hJ hA n a hI
  exact ⟨h1, ev, hev, hop, h4⟩
end IntegralDuality.GeneralLinearInducedLevel
end
end
section

open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa localToAdelicGL localComponentGL prodGL)
open ChangeOfWeight Classicality
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality
namespace CongruenceKernelFiniteIndex
section loc
variable {L : Fld} [NumberField L] {w : Pl L} {d : ℕ}

theorem congruence_subgroup_antitone {a b : ℕ} (h : b ≤ a) : UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w d a ≤ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w d b := by
  rw [UnitaryTraceFormula.UltrametricIntegralMatrices.Km_eq_principalCongruenceSubgroupGL, UnitaryTraceFormula.UltrametricIntegralMatrices.Km_eq_principalCongruenceSubgroupGL]; exact SymplecticTransfer.principalCongruenceSubgroupGL_anti h

theorem congruence_subgroup_le_integralGL (a : ℕ) : UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w d a ≤ SymplecticTransfer.IntegralGLSubgroup w (Fin d) := by
  rw [UnitaryTraceFormula.UltrametricIntegralMatrices.Km_eq_principalCongruenceSubgroupGL]; exact SymplecticTransfer.principalCongruenceSubgroupGL_le₄ a

theorem deep_sub (sm : Classicality.T.SmFin) {l : ℕ} (hl : l.Prime) (hw : (l : 𝓞 L) ∈ w.asIdeal)
    (B : Subgroup (GL (Fin d) (Fv L w))) (hBK : B.relIndex (SymplecticTransfer.IntegralGLSubgroup w (Fin d)) ≠ 0) : ∃ M, UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w d M ≤ B := by
  have hrg : (CompletedIntegersAdicComplete.integralGLInclusion w d).range ≤ SymplecticTransfer.IntegralGLSubgroup w (Fin d) := by
    rintro _ ⟨g, rfl⟩; exact CompletedIntegersAdicComplete.integralGLInclusion_mem_integralGL g
  have hH : (B.comap (CompletedIntegersAdicComplete.integralGLInclusion w d)).relIndex ⊤ ≠ 0 := by
    rw [Subgroup.relIndex_top_right, Subgroup.index_comap]
    exact fun h => hBK (Subgroup.relIndex_eq_zero_of_le_right hrg h)
  have hl0 : (l : Fv L w) ≠ 0 := by exact_mod_cast hl.ne_zero
  obtain ⟨m, hm⟩ := sm (w.adicCompletionIntegers L) (Fin d) l ⊤ (B.comap (CompletedIntegersAdicComplete.integralGLInclusion w d)) hl
    (CompletedIntegersAdicComplete.isAdicComplete_adicCompletionIntegers₂ w l hw hl.ne_zero) (fun _ _ => trivial) hH
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (pow_pos (norm_pos_iff.2 hl0) m) (inv_lt_one_of_one_lt₀ (SymplecticTransfer.one_lt_residueCard₇ w))
  refine ⟨M, fun x hxM => ?_⟩
  rw [UnitaryTraceFormula.UltrametricIntegralMatrices.Km_eq_principalCongruenceSubgroupGL, SymplecticTransfer.mem_principalCongruenceSubgroupGL_iff] at hxM
  obtain ⟨g, rfl⟩ := CompletedIntegersAdicComplete.exists_integralGLInclusion_eq hxM.1
  have hc := hxM.2
  exact hm g fun i k => DeepCongruenceKernel.dvd_of_nrm hl0 m _
    (by rw [← DeepCongruenceKernel.integralGLInclusion_sub_one_apply]; exact (hc i k).trans hM.le)
end loc

section ker
variable {A Γ 𝒢 σ : Type} [CommRing A] [Group Γ] [Group 𝒢] (P : HeckeMonoidDatum Γ 𝒢 σ) (a : FiniteCoefficientModule A P.Δ)

def actionKernelSubgroup : Subgroup 𝒢 where
  carrier := {y | ∃ h : y ∈ P.K, a.act ⟨y, P.le _ h⟩ = 1}
  mul_mem' := by
    rintro x y ⟨hx, ex⟩ ⟨hy, ey⟩
    refine ⟨mul_mem hx hy, ?_⟩
    have : (⟨x * y, P.le _ (mul_mem hx hy)⟩ : P.Δ) = ⟨x, P.le _ hx⟩ * ⟨y, P.le _ hy⟩ := rfl
    rw [this, map_mul, ex, ey, one_mul]
  one_mem' := ⟨one_mem _, by
    have : (⟨1, P.le _ (one_mem _)⟩ : P.Δ) = 1 := rfl
    rw [this, map_one]⟩
  inv_mem' := by
    rintro x ⟨hx, ex⟩
    refine ⟨inv_mem hx, ?_⟩
    have h1 : a.act ⟨x⁻¹, P.le _ (inv_mem hx)⟩ * a.act ⟨x, P.le _ hx⟩ = 1 := by
      rw [← map_mul]; exact (congrArg a.act (Subtype.ext (inv_mul_cancel x))).trans (map_one _)
    rwa [ex, mul_one] at h1

theorem mem_actionKernelSubgroup {y : 𝒢} (h : y ∈ P.K) : y ∈ actionKernelSubgroup P a ↔ a.act ⟨y, P.le _ h⟩ = 1 :=
  ⟨fun ⟨_, e⟩ => e, fun e => ⟨h, e⟩⟩

theorem end_fin : Finite (Module.End A a.X) := by
  haveI := a.fin
  exact Finite.of_injective (fun f : Module.End A a.X => (f : a.X → a.X)) DFunLike.coe_injective

theorem relIndex_comap_actionKernelSubgroup_ne_zero {G₀ : Type} [Group G₀] (f : G₀ →* 𝒢) (H₀ : Subgroup G₀) (hK : ∀ x ∈ H₀, f x ∈ P.K) :
    ((actionKernelSubgroup P a).comap f).relIndex H₀ ≠ 0 := by
  haveI := end_fin P a
  let ψ : H₀ →* Module.End A a.X :=
    { toFun := fun x => a.act ⟨f x.1, P.le _ (hK _ x.2)⟩
      map_one' := by
        have : (⟨f (1 : H₀).1, P.le _ (hK _ (1 : H₀).2)⟩ : P.Δ) = 1 := Subtype.ext (map_one f)
        rw [this, map_one]
      map_mul' := fun x y => by
        have : (⟨f (x * y).1, P.le _ (hK _ (x * y).2)⟩ : P.Δ) = ⟨f x.1, P.le _ (hK _ x.2)⟩ * ⟨f y.1, P.le _ (hK _ y.2)⟩ :=
          Subtype.ext (map_mul f _ _)
        rw [this, map_mul] }
  let χ := ψ.toHomUnits
  have hle : χ.ker ≤ ((actionKernelSubgroup P a).comap f).subgroupOf H₀ := fun x hx => by
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_comap]
    refine ⟨hK _ x.2, ?_⟩
    have := congrArg Units.val (MonoidHom.mem_ker.1 hx)
    exact this
  haveI : Finite (Module.End A a.X)ˣ := Finite.of_injective _ Units.val_injective
  haveI : χ.ker.FiniteIndex := inferInstance
  haveI := Subgroup.finiteIndex_of_le hle
  exact Subgroup.FiniteIndex.index_ne_zero
end ker

section ind
variable {L : Fld} [NumberField L] {m : ℕ}

theorem ind_mem (N : Subgroup (GLa L m)) (V : Set (Pl L)) (K : ∀ w, Subgroup (GL (Fin m) (Fv L w)))
    (hker : ∀ g, (∀ w ∈ V, localComponentGL w g = 1) → g ∈ N) (hloc : ∀ w ∈ V, ∀ x ∈ K w, localToAdelicGL w x ∈ N) (T : Finset (Pl L)) :
    ∀ g, (∀ w ∈ V, w ∉ T → localComponentGL w g = 1) → (∀ w ∈ T, w ∈ V ∧ localComponentGL w g ∈ K w) → g ∈ N := by
  induction T using Finset.induction_on with
  | empty => exact fun g h1 _ => hker g fun w hw => h1 w hw (Finset.notMem_empty w)
  | insert w T hwT ih =>
    intro g h1 h2
    obtain ⟨hw, hgw⟩ := h2 w (Finset.mem_insert_self w T)
    have ha := hloc w hw _ hgw
    have hca : ∀ v, v ≠ w → localComponentGL v ((localToAdelicGL w (localComponentGL w g))⁻¹ * g) = localComponentGL v g := fun v hv => by
      simp [NormFunctor.LocalComponentCommutation.cmp_loc_ne hv]
    have hcw : localComponentGL w ((localToAdelicGL w (localComponentGL w g))⁻¹ * g) = 1 := by simp [NormFunctor.LocalComponentCommutation.cmp_loc]
    have hr := ih ((localToAdelicGL w (localComponentGL w g))⁻¹ * g) (fun v hv hvT => by
        by_cases e : v = w
        · subst e; exact hcw
        · rw [hca v e]; exact h1 v hv fun h => (Finset.mem_insert.1 h).elim e hvT)
      (fun v hv => by
        have hvw : v ≠ w := fun e => hwT (e ▸ hv)
        rw [hca v hvw]; exact h2 v (Finset.mem_insert_of_mem hv))
    have := mul_mem ha hr
    rwa [mul_inv_cancel_left] at this
end ind
end CongruenceKernelFiniteIndex
end IntegralDuality
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL)
open NormFunctor (LvJ IwahoriPowerSubgroupPi levelAwayFromPrime IsHyperspecialOutsideLevel)
open Classicality Classicality.T
open CategoryTheory
open ArithmeticGroupCohomology (Level dbl transl)
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality
namespace DeepCongruenceTriviality
variable {L : Fld} [NumberField L] {m l : ℕ} {Jl : LvJ L m} {S : Finset (Pl L)}

theorem component_mem_congruence_of_mem {Sn : Finset (Pl L)} {mm : Pl L → ℕ} {g : GLa L m} (hg : g ∈ AutomorphicCohomology.LevelAnnihilationClasses.kmm m Sn mm) {w : Pl L}
    (hw : w ∈ Sn) : localComponentGL w g ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w m (mm w) := by
  have h := NormFunctor.LocalComponentCommutation.mem_prod.1 (show g ∈ prodGL _ from hg) w
  simp only [if_pos hw] at h
  exact h

theorem component_mem_integralGL_of_notMem {Sn : Finset (Pl L)} {mm : Pl L → ℕ} {g : GLa L m} (hg : g ∈ AutomorphicCohomology.LevelAnnihilationClasses.kmm m Sn mm) {w : Pl L}
    (hw : w ∉ Sn) : localComponentGL w g ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin m) := by
  have h := NormFunctor.LocalComponentCommutation.mem_prod.1 (show g ∈ prodGL _ from hg) w
  simp only [if_neg hw] at h
  exact h

theorem level_subgroup_le_prodGL (hJ : IsHyperspecialOutsideLevel l Jl S) {mm₀ : Pl L → ℕ} (hM : ∀ w, UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w m (mm₀ w) ≤ Jl w) {Sn : Finset (Pl L)}
    {mm : Pl L → ℕ} (hS : S ⊆ Sn) (hmm : ∀ w ∈ S, mm₀ w ≤ mm w) : AutomorphicCohomology.LevelAnnihilationClasses.kmm m Sn mm ≤ prodGL Jl := fun g hg =>
  NormFunctor.LocalComponentCommutation.mem_prod.2 fun w => by
    by_cases hwS : w ∈ S
    · exact hM w (CongruenceKernelFiniteIndex.congruence_subgroup_antitone (hmm w hwS) (component_mem_congruence_of_mem hg (hS hwS)))
    · rw [hJ.off w hwS]
      by_cases hwn : w ∈ Sn
      · exact CongruenceKernelFiniteIndex.congruence_subgroup_le_integralGL _ (component_mem_congruence_of_mem hg hwn)
      · exact component_mem_integralGL_of_notMem hg hwn
section main
variable {q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U} {𝒬 : GlobalLevelData Λ m (GLa L m)} {ix : ∀ n, 𝒬.I n → Pl L × ℕ × Bool}
  {𝒢 σ A : Type} [Group 𝒢] [CommRing A] {P : HeckeMonoidDatum (GLq L m) 𝒢 σ} {jp : GLa L m →* 𝒢}

theorem mem_prodGL_of_mem_level (hG : GeneralLinearGlobalData 𝒬 Jl ix) (hA : GeneralLinearAtP l jp Jl P) (n : ℕ) {x : GLa L m} (hx : x ∈ GeneralLinearInducedInput.InducedModuleLevel 𝒬 P jp n) :
    x ∈ prodGL Jl := by
  have h1 : x ∈ 𝒬.K := hx.1.1
  rw [hG.K] at h1
  exact (hA.lev x).2 ⟨h1, hx.2⟩

theorem kmm_le_kg_of_one_le (hG : GeneralLinearGlobalData 𝒬 Jl ix) (hA : GeneralLinearAtP l jp Jl P) (n : ℕ) {Sn : Finset (Pl L)} {mm : Pl L → ℕ}
    (hle : AutomorphicCohomology.LevelAnnihilationClasses.kmm m Sn mm ≤ prodGL Jl) (hw : ∀ i, Λ.w n i ∈ Sn) (h1 : ∀ i, 1 ≤ mm (Λ.w n i)) :
    AutomorphicCohomology.LevelAnnihilationClasses.kmm m Sn mm ≤ GeneralLinearInducedInput.InducedModuleLevel 𝒬 P jp n := fun g hg => by
  have hp := (hA.lev g).1 (hle hg)
  have hK : g ∈ 𝒬.K := by rw [hG.K]; exact hp.1
  refine ⟨⟨hK, Subgroup.mem_comap.2 ((Subgroup.mem_pi _).2 fun i _ => ?_)⟩, hp.2⟩
  rw [hG.proj]
  exact TaylorWilesLevelVanishing.mem_iwahoriPowerSubgroup_of_mem_Km_one _ (CongruenceKernelFiniteIndex.congruence_subgroup_antitone (h1 i) (component_mem_congruence_of_mem hg (hw i)))

theorem level_subgroupOf_normal (hJ : IsHyperspecialOutsideLevel l Jl S) (hG : GeneralLinearGlobalData 𝒬 Jl ix) (hA : GeneralLinearAtP l jp Jl P) (n : ℕ) {Sn : Finset (Pl L)}
    {mm : Pl L → ℕ} : ((AutomorphicCohomology.LevelAnnihilationClasses.kmm m Sn mm).subgroupOf (GeneralLinearInducedInput.InducedModuleLevel 𝒬 P jp n)).Normal := ⟨fun x hx g => by
  rw [Subgroup.mem_subgroupOf] at hx ⊢
  have hg := NormFunctor.LocalComponentCommutation.mem_prod.1 (mem_prodGL_of_mem_level hG hA n g.2)
  show (g : GLa L m) * x * (g : GLa L m)⁻¹ ∈ prodGL _
  refine NormFunctor.LocalComponentCommutation.mem_prod.2 fun w => ?_
  have hgw : localComponentGL w (g : GLa L m) ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin m) := (hJ.lev.1 w).2 (hg w)
  rw [map_mul, map_mul, map_inv]
  by_cases hwn : w ∈ Sn
  · rw [if_pos hwn]
    have h2 := component_mem_congruence_of_mem hx hwn
    rw [UnitaryTraceFormula.UltrametricIntegralMatrices.Km_eq_principalCongruenceSubgroupGL] at h2 ⊢
    exact SymplecticTransfer.principalCongruenceSubgroupGL_conj hgw h2
  · rw [if_neg hwn]
    exact mul_mem (mul_mem hgw (component_mem_integralGL_of_notMem hx hwn)) (inv_mem hgw)⟩

theorem kap_triv (hJ : IsHyperspecialOutsideLevel l Jl S) (hA : GeneralLinearAtP l jp Jl P) (n : ℕ) (a : FiniteCoefficientModule A P.Δ) {mm₀ : Pl L → ℕ}
    (hdeep : ∀ w ∈ UnitaryTraceFormula.ovP L l, ∀ x ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w m (mm₀ w), jp (localToAdelicGL w x) ∈ CongruenceKernelFiniteIndex.actionKernelSubgroup P a) {Sn : Finset (Pl L)}
    {mm : Pl L → ℕ} (hS : S ⊆ Sn) (hmm : ∀ w ∈ S, mm₀ w ≤ mm w) (k : GeneralLinearInducedInput.InducedModuleLevel 𝒬 P jp n)
    (hk : k.1 ∈ AutomorphicCohomology.LevelAnnihilationClasses.kmm m Sn mm) : IntegralDuality.FunctionModelKernelOperator.kap P a jp _ (GeneralLinearInducedInput.jp_mem_of_mem_kg 𝒬 P jp n) k = 1 := by
  have hN : k.1 ∈ (CongruenceKernelFiniteIndex.actionKernelSubgroup P a).comap jp := CongruenceKernelFiniteIndex.ind_mem _ (UnitaryTraceFormula.ovP L l) (fun w => UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w m (mm w))
    (fun g hg => by
      have h1 : jp g = 1 := (hA.ker g).2 hg
      rw [Subgroup.mem_comap, h1]; exact one_mem _)
    (fun w hw x hx => hdeep w hw x (CongruenceKernelFiniteIndex.congruence_subgroup_antitone (hmm w (hJ.ell w hw)) hx))
    (S.filter (· ∈ UnitaryTraceFormula.ovP L l)) k.1
    (fun w hw hwT => absurd (Finset.mem_filter.2 ⟨hJ.ell w hw, hw⟩) hwT)
    (fun w hw => ⟨(Finset.mem_filter.1 hw).2, component_mem_congruence_of_mem hk (hS (Finset.mem_filter.1 hw).1)⟩)
  obtain ⟨_, e⟩ := hN
  exact e

theorem deep_all [Fact l.Prime] (hJ : IsHyperspecialOutsideLevel l Jl S) (hA : GeneralLinearAtP l jp Jl P) (a : FiniteCoefficientModule A P.Δ) (w : Pl L) :
    ∃ M, UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w m M ≤ Jl w ∧ (w ∈ UnitaryTraceFormula.ovP L l → ∀ x ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w m M, jp (localToAdelicGL w x) ∈ CongruenceKernelFiniteIndex.actionKernelSubgroup P a) := by
  have h0 := AutomorphicCohomology.PrincipalCongruenceIndex.exists_congruenceSubgroup_le_of_isOpen (Jl w) (hJ.lev.1 w).1
  obtain ⟨M1, hM1⟩ := h0
  by_cases hw : w ∈ UnitaryTraceFormula.ovP L l
  · have hBA := CongruenceKernelFiniteIndex.relIndex_comap_actionKernelSubgroup_ne_zero P a (jp.comp (localToAdelicGL w)) (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w m M1) fun x hx =>
      ((hA.lev _).1 (NormFunctor.LocalComponentCommutation.loc_mem (hM1 hx))).2
    have hAK : (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w m M1).relIndex (SymplecticTransfer.IntegralGLSubgroup w (Fin m)) ≠ 0 := by
      rw [UnitaryTraceFormula.UltrametricIntegralMatrices.Km_eq_principalCongruenceSubgroupGL]; exact Subgroup.FiniteIndex.index_ne_zero
    have h2 := CongruenceKernelFiniteIndex.deep_sub Classicality.smFin_holds (Fact.out : l.Prime) hw _ (Subgroup.relIndex_ne_zero_trans hBA hAK)
    obtain ⟨M2, hM2⟩ := h2
    exact ⟨max M1 M2, (CongruenceKernelFiniteIndex.congruence_subgroup_antitone (le_max_left _ _)).trans hM1,
      fun _ x hx => hM2 (CongruenceKernelFiniteIndex.congruence_subgroup_antitone (le_max_right _ _) hx)⟩
  · exact ⟨M1, hM1, fun h => absurd h hw⟩
end main
end DeepCongruenceTriviality

theorem generalLinear_level_acts_trivially : ForallGLData fun L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp =>
    ∀ a : FiniteCoefficientModule A P.Δ, ∃ (k₀ : ℕ) (mm₀ : Pl L → ℕ), ∀ n, (J ^ Λ.κ n • ⊤ : Submodule A a.X) = ⊥ →
      (∀ v : a.X, (l : A) ^ k₀ • v = 0) ∧
      ∀ (Sn : Finset (Pl L)) (mm : Pl L → ℕ), S ⊆ Sn → (∀ i, Λ.w n i ∈ Sn) → (∀ w ∈ S, mm₀ w ≤ mm w) →
        (∀ i, 1 ≤ mm (Λ.w n i)) →
        AutomorphicCohomology.LevelAnnihilationClasses.kmm m Sn mm ≤ GeneralLinearInducedInput.InducedModuleLevel 𝒬 P jp n ∧
        ((AutomorphicCohomology.LevelAnnihilationClasses.kmm m Sn mm).subgroupOf (GeneralLinearInducedInput.InducedModuleLevel 𝒬 P jp n)).Normal ∧
        ∀ k : GeneralLinearInducedInput.InducedModuleLevel 𝒬 P jp n, k.1 ∈ AutomorphicCohomology.LevelAnnihilationClasses.kmm m Sn mm → IntegralDuality.FunctionModelKernelOperator.kap P a jp _ (GeneralLinearInducedInput.jp_mem_of_mem_kg 𝒬 P jp n) k = 1 := by
  intro L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp hm hG hJ hA hη hl a
  have hex : ∃ k₀ : ℕ, ∀ n, (J ^ Λ.κ n • ⊤ : Submodule A a.X) = ⊥ → ∀ v : a.X, (l : A) ^ k₀ • v = 0 := by
    by_cases h0 : ∃ n, (J ^ Λ.κ n • ⊤ : Submodule A a.X) = ⊥
    · obtain ⟨n₀, hn₀⟩ := h0
      refine ⟨Λ.κ n₀, fun _ _ v => ?_⟩
      have hv : (l : A) ^ Λ.κ n₀ • v ∈ (J ^ Λ.κ n₀ • ⊤ : Submodule A a.X) :=
        Submodule.smul_mem_smul (Ideal.pow_mem_pow hl _) Submodule.mem_top
      rw [hn₀] at hv
      exact (Submodule.mem_bot A).1 hv
    · exact ⟨0, fun n hn => absurd ⟨n, hn⟩ h0⟩
  obtain ⟨k₀, hk₀⟩ := hex
  have hd := fun w => DeepCongruenceTriviality.deep_all hJ hA a w
  choose mm₀ hmm₀ using hd
  refine ⟨k₀, mm₀, fun n hn => ⟨hk₀ n hn, fun Sn mm hS hw hmm h1 => ?_⟩⟩
  have hle := DeepCongruenceTriviality.level_subgroup_le_prodGL hJ (fun w => (hmm₀ w).1) hS hmm
  exact ⟨DeepCongruenceTriviality.kmm_le_kg_of_one_le hG hA n hle hw h1, DeepCongruenceTriviality.level_subgroupOf_normal hJ hG hA n,
    fun k hk => DeepCongruenceTriviality.kap_triv hJ hA n a (fun w hw => (hmm₀ w).2 hw) hS hmm k hk⟩
end IntegralDuality

end
end
section

namespace IntegralDuality
theorem generalLinearInducedModule_holds : IntegralDuality.GeneralLinearInducedModule := IntegralDuality.GeneralLinearInducedLevel.generalLinearInducedModule_of_level IntegralDuality.generalLinear_level_acts_trivially
end IntegralDuality
end

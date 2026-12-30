import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.TraceCharacterisation
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriBruhat.RightTranslationCongruences
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriHecke.BruhatDecomposition
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.LevelCochains.FunctionSpaces
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.ConjugatePlacesInclusion
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.LevelIdeal
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq)
open NormFunctor (LvJ IsHyperspecialOutsideLevel MaximalCompactAtQ IwahoriPowerSubgroupPi GQ)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace HeckeProductPreservesTrace
open T
def UOperatorsPreserveTrace : Prop := ForallGLData fun L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp => ∀ (Λ₂ : AuxiliaryLocalData L l (q + q) U)
  (𝒬₂ : GlobalLevelData Λ₂ m (GLa L m)) ix₂ (c₂ : ℕ → PlaceRankIndex (q + q) m → Fin h → LaurentRingAtQ O (q + q) m) (Pk₂ : CochainPackage 𝒬₂ J (GLq L m) (AdelicGLBiSet L m) η c₂) (hD : IsDbl Λ Λ₂),
  GeneralLinearGlobalData 𝒬₂ Jl ix₂ → (∀ n, Λ.κ n = 0 ∨ (l : A) ^ n ∈ J ^ Λ.κ n) → (∀ n j, ∃ i, ix n i = ix₂ n j) →
  (∀ n i, (∀ k ≤ m, 0 < k → ∃ j, ix n j = (cP (Λ.w n i), k, true)) ∧ ∃ j, ix n j = (cP (Λ.w n i), m, false)) →
  (∀ n i b a, c₂ n (Fin.castAdd q i, b) a = extendLaurent (c n (i, b) a) ∧ c₂ n (Fin.natAdd q i, b) a = 0) →
 ∀ n (z : PlaceRankIndex q m), TracePreservingOperators.Pres hD Pk Pk₂ n (∏ i ∈ TameTaylorWilesSystems.firstS m (z.2.val + 1), (𝒬.t J n (z.1, i) : 𝒬.R J n))
    (∏ i ∈ TameTaylorWilesSystems.firstS m (z.2.val + 1), (𝒬₂.t J n (Fin.castAdd q z.1, i) : 𝒬₂.R J n))
end HeckeProductPreservesTrace
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq)
open NormFunctor (LvJ IsHyperspecialOutsideLevel MaximalCompactAtQ IwahoriPowerSubgroupPi GQ)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace PrefixProductPreservesTrace
open T TracePreservingOperators TracePreservingUnits
section
variable {L : Fld} [NumberField L] [IsCMField L] {m l q h : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U} {Λ₂ : AuxiliaryLocalData L l (q + q) U}
  {𝒬 : GlobalLevelData Λ m (GLa L m)} {𝒬₂ : GlobalLevelData Λ₂ m (GLa L m)} {O A : Type} [CommRing O] [CommRing A] [Algebra O A] {J : Ideal A}
  {η : Fin h → A} {c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m} {c₂ : ℕ → PlaceRankIndex (q + q) m → Fin h → LaurentRingAtQ O (q + q) m}
  {hD : IsDbl Λ Λ₂} {Pk : CochainPackage 𝒬 J (GLq L m) (AdelicGLBiSet L m) η c} {Pk₂ : CochainPackage 𝒬₂ J (GLq L m) (AdelicGLBiSet L m) η c₂} {n : ℕ}
  {τ : ∀ n X, ((Pk.𝒟.F n).obj X).V →+ ((Pk₂.𝒟.F n).obj X).V} {τ' : ∀ n X, ((Pk₂.𝒟.F n).obj X).V →+ ((Pk.𝒟.F n).obj X).V}

theorem unitsPreserveTrace_of_prefix_prod (hT : TraceMapCharacterisation.IsTr hD Pk Pk₂ τ τ') (f : Fin m → (𝒬.R J n)ˣ) (g : Fin m → (𝒬₂.R J n)ˣ)
    (hfg : ∀ k : Fin m, UnitsPreserveTrace hD Pk Pk₂ n (∏ j ∈ TameTaylorWilesSystems.firstS m (k.val + 1), f j) (∏ j ∈ TameTaylorWilesSystems.firstS m (k.val + 1), g j)) (k : Fin m) :
    UnitsPreserveTrace hD Pk Pk₂ n (f k) (g k) := by
  obtain ⟨kv, hk⟩ := k
  cases kv with
  | zero =>
    have hs : TameTaylorWilesSystems.firstS m (0 + 1) = {⟨0, hk⟩} := by
      ext j; simp only [TameTaylorWilesSystems.firstS, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]; omega
    have h1 := hfg ⟨0, hk⟩
    change UnitsPreserveTrace hD Pk Pk₂ n (∏ j ∈ TameTaylorWilesSystems.firstS m (0 + 1), f j) (∏ j ∈ TameTaylorWilesSystems.firstS m (0 + 1), g j) at h1
    rw [hs, Finset.prod_singleton, Finset.prod_singleton] at h1
    exact h1
  | succ k' =>
    have hk' : k' < m := by omega
    have hs : TameTaylorWilesSystems.firstS m (k' + 1 + 1) = insert ⟨k' + 1, hk⟩ (TameTaylorWilesSystems.firstS m (k' + 1)) := by
      ext j; simp only [TameTaylorWilesSystems.firstS, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
    have hn : (⟨k' + 1, hk⟩ : Fin m) ∉ TameTaylorWilesSystems.firstS m (k' + 1) := by
      simp only [TameTaylorWilesSystems.firstS, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have h1 := hfg ⟨k' + 1, hk⟩
    have h0 := hfg ⟨k', hk'⟩
    change UnitsPreserveTrace hD Pk Pk₂ n (∏ j ∈ TameTaylorWilesSystems.firstS m (k' + 1 + 1), f j) (∏ j ∈ TameTaylorWilesSystems.firstS m (k' + 1 + 1), g j) at h1
    change UnitsPreserveTrace hD Pk Pk₂ n (∏ j ∈ TameTaylorWilesSystems.firstS m (k' + 1), f j) (∏ j ∈ TameTaylorWilesSystems.firstS m (k' + 1), g j) at h0
    rw [hs, Finset.prod_insert hn, Finset.prod_insert hn] at h1
    have h2 := unitsPreserveTrace_mul h1 (TraceIntertwiningNorm.pres_inv hT h0)
    rwa [mul_assoc, mul_assoc, mul_inv_cancel, mul_inv_cancel, mul_one, mul_one] at h2
end
theorem trCorQ_of (hO : ScalarsPreserveTrace) (hDl : DiamondsPreserveTrace) (hU : HeckeProductPreservesTrace.UOperatorsPreserveTrace) (hOp : GenOp) : TraceMapCharacterisation.TrCorQ := by
  intro L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp hm hG hJ hA hη hl Λ₂ 𝒬₂ ix₂ c₂ Pk₂ hD hG₂ hκ hix hcp hc τ τ' hT
  have hO' := hO L m l q h U Λ 𝒬 Jl S ix O A 𝒢 σ J η c Pk P jp hm hG hJ hA hη hl Λ₂ 𝒬₂ ix₂ c₂ Pk₂ hD hG₂ hκ hix hcp hc
  have hD' := hDl L m l q h U Λ 𝒬 Jl S ix O A 𝒢 σ J η c Pk P jp hm hG hJ hA hη hl Λ₂ 𝒬₂ ix₂ c₂ Pk₂ hD hG₂ hκ hix hcp hc
  have hU' := hU L m l q h U Λ 𝒬 Jl S ix O A 𝒢 σ J η c Pk P jp hm hG hJ hA hη hl Λ₂ 𝒬₂ ix₂ c₂ Pk₂ hD hG₂ hκ hix hcp hc
  have hP' := hOp L m l q h U Λ 𝒬 Jl S ix O A 𝒢 σ J η c Pk P jp hm hG hJ hA hη hl Λ₂ 𝒬₂ ix₂ c₂ Pk₂ hD hG₂ hκ hix hcp hc
  have hT' : ∀ n (z : PlaceRankIndex q m), UnitsPreserveTrace hD Pk Pk₂ n (𝒬.t J n z) (𝒬₂.t J n (Fin.castAdd q z.1, z.2)) := fun n z =>
    unitsPreserveTrace_of_prefix_prod hT (fun j => 𝒬.t J n (z.1, j)) (fun j => 𝒬₂.t J n (Fin.castAdd q z.1, j)) (fun k => by
      have h1 := hU' n (z.1, k)
      unfold UnitsPreserveTrace; rw [Units.coe_prod, Units.coe_prod]; exact h1) z.2
  refine ⟨fun n x => ?_, fun n i j hij => ?_, fun n x r r' h1 h2 => ?_, fun n p r r' h1 h2 => ?_⟩
  · apply TraceIntertwiningNorm.corOf hT
    have e1 : InvariantRing.val _ _ (Pk.𝒟.s n x) = 𝒬.o J n x := by rw [Pk.hD.hs, Pk.hE.s, Pk.hC.s]
    have e2 : InvariantRing.val _ _ (Pk₂.𝒟.s n x) = 𝒬₂.o J n x := by rw [Pk₂.hD.hs, Pk₂.hE.s, Pk₂.hC.s]
    rw [e1, e2]; exact hO' n x
  · exact TraceIntertwiningNorm.corOf hT _ _ (hP' n i j hij)
  · exact TraceIntertwiningNorm.corOf hT r r' (by rw [h1, h2]; exact preserves_trace_laurent hT (hO' n) (fun z => hT' n z) x)
  · exact TraceIntertwiningNorm.corOf hT r r' (by rw [h1, h2]; exact presEv hT (hO' n) (fun z => hD' n z) (fun z => hT' n z) p)
end PrefixProductPreservesTrace
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq)
open NormFunctor (LvJ IsHyperspecialOutsideLevel MaximalCompactAtQ IwahoriPowerSubgroupPi GQ)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace CoefficientCastHom
open T
section
variable {L : Fld} [NumberField L] {m : ℕ}

def toZ (g : GLa L m) : AdelicGLBiSet L m := g

def ofZ (z : AdelicGLBiSet L m) : GLa L m := z

theorem toZ_ofZ (z : AdelicGLBiSet L m) : toZ (ofZ z) = z := rfl

theorem smul_toZ (h g : GLa L m) : h⁻¹ • toZ g = toZ (g * h) := by
  show g * ((MonoidHom.id _) h⁻¹)⁻¹ = g * h
  rw [MonoidHom.id_apply, inv_inv]

end
section
variable {A : Type} [CommRing A] (J : Ideal A) (X : ModuleCat.{0} A)

theorem cast_add_gen {k k' : ℕ} (h : k = k') (a b : (moduleReductionFunctor (J ^ k)).obj X) :
    cast (congrArg (fun k => ((moduleReductionFunctor (J ^ k)).obj X : Type)) h) (a + b) =
      cast (congrArg (fun k => ((moduleReductionFunctor (J ^ k)).obj X : Type)) h) a + cast (congrArg (fun k => ((moduleReductionFunctor (J ^ k)).obj X : Type)) h) b := by
  subst h; rfl

end
section
variable {L : Fld} [NumberField L] [IsCMField L] {m l q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U} {Λ₂ : AuxiliaryLocalData L l (q + q) U}
  {A : Type} [CommRing A]

def coefficientComparisonHom (hD : IsDbl Λ Λ₂) (J : Ideal A) (n : ℕ) (X : ModuleCat.{0} A) : CoefficientReduction Λ₂ J n X →+ CoefficientReduction Λ J n X where
  toFun := TraceMapCharacterisation.xc hD J n X
  map_zero' := by
    have := cast_add_gen J X (congrFun hD.κ n) 0 0
    rw [add_zero] at this
    have h2 : TraceMapCharacterisation.xc hD J n X 0 + TraceMapCharacterisation.xc hD J n X 0 = TraceMapCharacterisation.xc hD J n X 0 + 0 := by rw [add_zero]; exact this.symm
    exact add_left_cancel h2
  map_add' a b := cast_add_gen J X (congrFun hD.κ n) a b

theorem coefficientComparisonHom_apply (hD : IsDbl Λ Λ₂) (J : Ideal A) (n : ℕ) (X : ModuleCat.{0} A) (a : CoefficientReduction Λ₂ J n X) :
    coefficientComparisonHom hD J n X a = TraceMapCharacterisation.xc hD J n X a := rfl

theorem coefficientComparison_injective (hD : IsDbl Λ Λ₂) (J : Ideal A) (n : ℕ) (X : ModuleCat.{0} A) : Function.Injective (TraceMapCharacterisation.xc hD J n X) :=
  fun a b h => (cast_inj _).1 h

end
end CoefficientCastHom
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory IsDedekindDomain
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq)
open NormFunctor (LvJ IsHyperspecialOutsideLevel MaximalCompactAtQ IwahoriPowerSubgroupPi GQ HyperspecialFactorData)
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace BottomLevelComparison
open T CoefficientCastHom
section
variable {F : Type} [Field F] [NumberField F] {q m : ℕ} {w : Fin q → HeightOneSpectrum (𝓞 F)} {𝒢 : Type} [Group 𝒢]
  {K : Subgroup 𝒢}

theorem lev_bot_le (D : HyperspecialFactorData w m 𝒢 K) (J' : Subgroup (GQ w m)) : D.lev ⊥ ≤ D.lev J' :=
  inf_le_inf_left _ (Subgroup.comap_mono bot_le)

theorem p_of_bot (D : HyperspecialFactorData w m 𝒢 K) {k : 𝒢} (hk : k ∈ D.lev ⊥) : D.p k = 1 :=
  Subgroup.mem_bot.1 (Subgroup.mem_comap.1 (Subgroup.mem_inf.1 hk).2)

end
section
variable {L : Fld} [NumberField L] [IsCMField L] {m l q h : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U} {Λ₂ : AuxiliaryLocalData L l (q + q) U}
  {𝒬 : GlobalLevelData Λ m (GLa L m)} {𝒬₂ : GlobalLevelData Λ₂ m (GLa L m)} {O A : Type} [CommRing O] [CommRing A] [Algebra O A] {J : Ideal A}
  {η : Fin h → A} {c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m} {c₂ : ℕ → PlaceRankIndex (q + q) m → Fin h → LaurentRingAtQ O (q + q) m}

def trF (Pk₂ : CochainPackage 𝒬₂ J (GLq L m) (AdelicGLBiSet L m) η c₂) (n : ℕ) (X : ModuleCat.{0} A) (Y : Finset (GQ (Λ₂.w n) m))
    (x₂ : ((Pk₂.𝒞.F n).obj X).V) : GLa L m → CoefficientReduction Λ₂ J n X :=
  fun g => TraceMapCharacterisation.trZ 𝒬₂ n Y (Pk₂.e n X x₂) (toZ g)

theorem inv1 (hD : IsDbl Λ Λ₂) (Pk : CochainPackage 𝒬 J (GLq L m) (AdelicGLBiSet L m) η c) (Pk₂ : CochainPackage 𝒬₂ J (GLq L m) (AdelicGLBiSet L m) η c₂) (n : ℕ)
    (X : ModuleCat.{0} A) (Y : Finset (GQ (Λ₂.w n) m)) (x : ((Pk.𝒞.F n).obj X).V) (x₂ : ((Pk₂.𝒞.F n).obj X).V)
    (hR : TracePreservingOperators.Rel hD Pk Pk₂ n X Y x x₂) : ∀ k ∈ (𝒬.D n).lev ⊥, ∀ g, trF Pk₂ n X Y x₂ (g * k) = trF Pk₂ n X Y x₂ g := by
  intro k hk g
  apply coefficientComparison_injective hD J n X
  have e1 := hR (toZ (g * k))
  have e2 := hR (toZ g)
  have e3 := (Pk.hC.rng n X (Pk.e n X x)).1 ⟨x, rfl⟩ k⁻¹ (lev_bot_le _ _ (inv_mem hk)) (toZ g)
  rw [smul_toZ] at e3
  unfold trF
  rw [← e1, ← e2]
  exact e3

theorem inv2 (Pk₂ : CochainPackage 𝒬₂ J (GLq L m) (AdelicGLBiSet L m) η c₂) (n : ℕ)
    (X : ModuleCat.{0} A) (Y : Finset (GQ (Λ₂.w n) m)) (x₂ : ((Pk₂.𝒞.F n).obj X).V) :
    ∀ k ∈ (𝒬₂.D n).lev ⊥, ∀ g, trF Pk₂ n X Y x₂ (g * k) = trF Pk₂ n X Y x₂ g := by
  intro k hk g
  unfold trF TraceMapCharacterisation.trZ
  apply Finset.sum_congr rfl
  intro y _
  rw [smul_toZ, smul_toZ]
  have hc : Commute k ((𝒬₂.D n).j y) := (𝒬₂.D n).cm k y (p_of_bot _ hk)
  have e3 := (Pk₂.hC.rng n X (Pk₂.e n X x₂)).1 ⟨x₂, rfl⟩ k⁻¹ (lev_bot_le _ _ (inv_mem hk)) (toZ (g * (𝒬₂.D n).j y))
  rw [smul_toZ] at e3
  rw [mul_assoc, hc.eq, ← mul_assoc]
  exact e3

theorem sum_swap {ι κ V : Type} [AddCommMonoid V] (M : Multiset ι) (s : Finset κ) (f : ι → κ → V) :
    (M.map fun a => ∑ b ∈ s, f a b).sum = ∑ b ∈ s, (M.map fun a => f a b).sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih => simp [ih, Finset.sum_add_distrib]

theorem lhs (hD : IsDbl Λ Λ₂) (Pk : CochainPackage 𝒬 J (GLq L m) (AdelicGLBiSet L m) η c) (Pk₂ : CochainPackage 𝒬₂ J (GLq L m) (AdelicGLBiSet L m) η c₂) (n : ℕ)
    (X : ModuleCat.{0} A) (Y : Finset (GQ (Λ₂.w n) m)) (x : ((Pk.𝒞.F n).obj X).V) (x₂ : ((Pk₂.𝒞.F n).obj X).V)
    (hR : TracePreservingOperators.Rel hD Pk Pk₂ n X Y x x₂) (i : 𝒬.I n) (g : GLa L m) :
    Pk.e n X (𝒬.op J n i • x) (toZ g) =
      TraceMapCharacterisation.xc hD J n X (ArithmeticGroupCohomology.transl (CoefficientReduction Λ₂ J n X) (NormFunctor.opS ℤ (𝒬.X n i)) (trF Pk₂ n X Y x₂) g) := by
  rw [Pk.hC.operatorDatum, IntegralDuality.TranslationPushforwardHecke.transl_multisetSum_apply, ← coefficientComparisonHom_apply, map_multiset_sum, Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro k _
  simp only [Function.comp_apply, coefficientComparisonHom_apply]
  rw [smul_toZ]
  exact hR _

theorem rhs (hD : IsDbl Λ Λ₂) (Pk₂ : CochainPackage 𝒬₂ J (GLq L m) (AdelicGLBiSet L m) η c₂) (n : ℕ)
    (X : ModuleCat.{0} A) (Y : Finset (GQ (Λ₂.w n) m)) (x₂ : ((Pk₂.𝒞.F n).obj X).V) (j : 𝒬₂.I n) (g : GLa L m) :
    TraceMapCharacterisation.trZ 𝒬₂ n Y (Pk₂.e n X (𝒬₂.op J n j • x₂)) (toZ g) =
      ArithmeticGroupCohomology.transl (CoefficientReduction Λ₂ J n X) (NormFunctor.opS ℤ (𝒬₂.X n j)) (trF Pk₂ n X Y x₂) g := by
  rw [IntegralDuality.TranslationPushforwardHecke.transl_multisetSum_apply]
  unfold trF TraceMapCharacterisation.trZ
  simp_rw [Pk₂.hC.operatorDatum]
  rw [sum_swap]
  apply Finset.sum_congr rfl
  intro y _
  apply congrArg
  apply Multiset.map_congr rfl
  intro k hk
  have hc : Commute k ((𝒬₂.D n).j y) := (𝒬₂.D n).cm k y (𝒬₂.away n j k hk)
  rw [smul_toZ, smul_toZ, smul_toZ, mul_assoc, ← hc.eq, ← mul_assoc]

end
end BottomLevelComparison
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq)
open NormFunctor (LvJ IsHyperspecialOutsideLevel MaximalCompactAtQ IwahoriPowerSubgroupPi GQ)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace GlobalOperatorPreservesTrace
open T CoefficientCastHom BottomLevelComparison

theorem genOp : TracePreservingOperators.GenOp := by
  intro L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp hm hG hJ hA hη hl Λ₂ 𝒬₂ ix₂ c₂ Pk₂ hD hG₂ hκ hix hcp hc
    n i j hij X Y hY x x₂ hR z
  rw [← toZ_ofZ z, lhs hD Pk Pk₂ n X Y x x₂ hR, rhs hD Pk₂ n X Y x₂]
  congr 1
  have h1 := (hG.ops n i).2.2.2.2
  have h2 := (hG₂.ops n j).2.2.2.2
  rw [hij] at h1
  rw [IntegralDuality.TranslationPushforwardHecke.transl_congr h1 (inv1 hD Pk Pk₂ n X Y x x₂ hR), IntegralDuality.TranslationPushforwardHecke.transl_congr h2 (inv2 Pk₂ n X Y x₂)]

end GlobalOperatorPreservesTrace
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory IsDedekindDomain
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq localComponentGL)
open NormFunctor (LvJ IsHyperspecialOutsideLevel MaximalCompactAtQ IwahoriPowerSubgroupPi GQ diamondElementPi diagonalUnitAt)
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace DiamondPreservesTrace
open T CoefficientCastHom BottomLevelComparison
section
variable {L : Fld} [NumberField L] {m l q h : ℕ} {U : Ultrafilter ℕ}

theorem diamondElementPi_mem_maximalCompact {q' : ℕ} (Λ' : AuxiliaryLocalData L l q' U) (n : ℕ) (z : Fin q' × Fin m) : diamondElementPi (Λ'.u n) z ∈ MaximalCompactAtQ (Λ'.w n) m :=
  NormFunctor.PermutationDoubleCosets.iwahoriPi_le_maximalCompactAtQ (NormFunctor.AntitoneHeckeRelation.diamondElementPi_mem_iwahoriPi (fun i => (Λ'.tw n i).unit) z)

theorem comm_y {q' : ℕ} (Λ' : AuxiliaryLocalData L l (q' + q') U) (n : ℕ) (y : GQ (Λ'.w n) m) (hy : ∀ i, y (Fin.castAdd q' i) = 1)
    (z : Fin q' × Fin m) : Commute y (diamondElementPi (Λ'.u n) (Fin.castAdd q' z.1, z.2)) := by
  show y * _ = _ * y
  funext k
  show y k * _ = _ * y k
  unfold diamondElementPi
  by_cases hk : k = Fin.castAdd q' z.1
  · subst hk; rw [hy]; simp
  · simp [Pi.mulSingle_eq_of_ne hk]

end
section
variable {L : Fld} [NumberField L] [IsCMField L] {m l q h : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U} {Λ₂ : AuxiliaryLocalData L l (q + q) U}
  {𝒬 : GlobalLevelData Λ m (GLa L m)} {𝒬₂ : GlobalLevelData Λ₂ m (GLa L m)} {Jl : LvJ L m}
  {ix : ∀ n, 𝒬.I n → AdelicSymplecticBasics.Pl L × ℕ × Bool} {ix₂ : ∀ n, 𝒬₂.I n → AdelicSymplecticBasics.Pl L × ℕ × Bool}

theorem cmp_one {w₁ w₂ : AdelicSymplecticBasics.Pl L} (hw : w₁ = w₂) (g : GLa L m) (e2 : 1 = localComponentGL w₂ g) : localComponentGL w₁ g = 1 := by
  subst hw; exact e2.symm

theorem proj_eq (hG : GeneralLinearGlobalData 𝒬 Jl ix) (hG₂ : GeneralLinearGlobalData 𝒬₂ Jl ix₂) (hD : IsDbl Λ Λ₂) (n : ℕ) (z : Fin q × Fin m) :
    (𝒬.D n).p ((𝒬₂.D n).j (diamondElementPi (Λ₂.u n) (Fin.castAdd q z.1, z.2))) = diamondElementPi (Λ.u n) z := by
  funext i
  rw [hG.proj]
  obtain ⟨hw, -, hu⟩ := hD.fst n i
  have e2 := hG₂.proj n ((𝒬₂.D n).j (diamondElementPi (Λ₂.u n) (Fin.castAdd q z.1, z.2))) (Fin.castAdd q i)
  rw [(𝒬₂.D n).pj] at e2
  obtain ⟨z1, z2⟩ := z
  unfold diamondElementPi at e2 ⊢
  by_cases hi : i = z1
  · subst hi
    simp only [Pi.mulSingle_eq_same] at e2 ⊢
    have key : ∀ (w₂ : AdelicSymplecticBasics.Pl L) (hw : Λ.w n i = w₂) (u₂ : (TameTaylorWilesSystems.Fv w₂)ˣ) (hu : u₂ = hw ▸ Λ.u n i)
        (e2 : diagonalUnitAt u₂ z2 = localComponentGL w₂ ((𝒬₂.D n).j (Pi.mulSingle (Fin.castAdd q i) (diagonalUnitAt (Λ₂.u n (Fin.castAdd q i)) z2)))),
        localComponentGL (Λ.w n i) ((𝒬₂.D n).j (Pi.mulSingle (Fin.castAdd q i) (diagonalUnitAt (Λ₂.u n (Fin.castAdd q i)) z2))) = diagonalUnitAt (Λ.u n i) z2 := by
      rintro _ rfl _ rfl e2; exact e2.symm
    exact key _ hw _ hu e2
  · have hi' : Fin.castAdd q i ≠ Fin.castAdd q z1 := fun h' => hi (Fin.castAdd_injective _ _ h')
    simp only [Pi.mulSingle_eq_of_ne hi, Pi.mulSingle_eq_of_ne hi'] at e2 ⊢
    exact cmp_one hw _ e2

theorem u_mem (hG : GeneralLinearGlobalData 𝒬 Jl ix) (hG₂ : GeneralLinearGlobalData 𝒬₂ Jl ix₂) (hD : IsDbl Λ Λ₂) (n : ℕ) (z : Fin q × Fin m) :
    ((𝒬.D n).j (diamondElementPi (Λ.u n) z))⁻¹ * (𝒬₂.D n).j (diamondElementPi (Λ₂.u n) (Fin.castAdd q z.1, z.2)) ∈ (𝒬.D n).lev ⊥ := by
  refine Subgroup.mem_inf.2 ⟨?_, ?_⟩
  · refine mul_mem (inv_mem ((𝒬.D n).jK _ (diamondElementPi_mem_maximalCompact Λ n z))) ?_
    rw [hG.K, ← hG₂.K]
    exact (𝒬₂.D n).jK _ (diamondElementPi_mem_maximalCompact Λ₂ n _)
  · rw [Subgroup.mem_comap, map_mul, map_inv, (𝒬.D n).pj, proj_eq hG hG₂ hD n z, inv_mul_cancel]
    exact Subgroup.one_mem _

end
theorem diamondsPreserveTrace₂ : TracePreservingOperators.DiamondsPreserveTrace := by
  intro L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp hm hG hJ hA hη hl Λ₂ 𝒬₂ ix₂ c₂ Pk₂ hD hG₂ hκ hix hcp hc
    n z X Y hY x x₂ hR g0
  rw [← toZ_ofZ g0]
  generalize ofZ g0 = g
  rw [Pk.hC.dia, smul_toZ, hR]
  congr 1
  have hu := u_mem hG hG₂ hD n z
  have e1 := inv1 hD Pk Pk₂ n X Y x x₂ hR _ (inv_mem hu) (g * (𝒬₂.D n).j (diamondElementPi (Λ₂.u n) (Fin.castAdd q z.1, z.2)))
  have e0 : ∀ a b : GLa L m, g * b * (a⁻¹ * b)⁻¹ = g * a := fun a b => by group
  rw [e0] at e1
  change trF Pk₂ n X Y x₂ (g * (𝒬.D n).j (diamondElementPi (Λ.u n) z)) = _
  rw [e1]
  unfold trF TraceMapCharacterisation.trZ
  apply Finset.sum_congr rfl
  intro y hy
  rw [smul_toZ, smul_toZ, Pk₂.hC.dia, smul_toZ, mul_assoc, mul_assoc, ← map_mul, ← map_mul,
    (comm_y Λ₂ n y (hY.1 y hy).2 z).eq]

end DiamondPreservesTrace
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory IsDedekindDomain
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq localComponentGL)
open NormFunctor (LvJ IsHyperspecialOutsideLevel MaximalCompactAtQ IwahoriPowerSubgroupPi GQ)

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace LocalComponentTraceComparison
open T LocalGroupInclusion
section
variable {L : Fld} [NumberField L] [IsCMField L] {m l q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U} {Λ₂ : AuxiliaryLocalData L l (q + q) U}
  {𝒬 : GlobalLevelData Λ m (GLa L m)} {𝒬₂ : GlobalLevelData Λ₂ m (GLa L m)} {Jl : LvJ L m}
  {ix : ∀ n, 𝒬.I n → AdelicSymplecticBasics.Pl L × ℕ × Bool} {ix₂ : ∀ n, 𝒬₂.I n → AdelicSymplecticBasics.Pl L × ℕ × Bool}

theorem cmp_tr {v v' : AdelicSymplecticBasics.Pl L} (h : v = v') (g : GLa L m) (a : TameTaylorWilesSystems.Gv v m) (e2 : transportAlongPlaceEq h a = localComponentGL v' g) :
    localComponentGL v g = a := by
  subst h; exact e2.symm

theorem cmp_j2 (hG₂ : GeneralLinearGlobalData 𝒬₂ Jl ix₂) (n : ℕ) (hw : ∀ i, Λ.w n i = Λ₂.w n (Fin.castAdd q i)) (z : GQ (Λ.w n) m) (i : Fin q) :
    localComponentGL (Λ.w n i) ((𝒬₂.D n).j (placesInclusionHom hw z)) = z i := by
  have e2 := hG₂.proj n ((𝒬₂.D n).j (placesInclusionHom hw z)) (Fin.castAdd q i)
  rw [(𝒬₂.D n).pj, placesInclusionHom_apply, iota_cast] at e2
  exact cmp_tr (hw i) _ _ e2

theorem p_j2 (hG : GeneralLinearGlobalData 𝒬 Jl ix) (hG₂ : GeneralLinearGlobalData 𝒬₂ Jl ix₂) (n : ℕ) (hw : ∀ i, Λ.w n i = Λ₂.w n (Fin.castAdd q i))
    (z : GQ (Λ.w n) m) : (𝒬.D n).p ((𝒬₂.D n).j (placesInclusionHom hw z)) = z := by
  funext i
  rw [hG.proj]
  exact cmp_j2 hG₂ n hw z i

theorem cmp_eq (hG : GeneralLinearGlobalData 𝒬 Jl ix) (hG₂ : GeneralLinearGlobalData 𝒬₂ Jl ix₂) (n : ℕ) (hw : ∀ i, Λ.w n i = Λ₂.w n (Fin.castAdd q i))
    (z : GQ (Λ.w n) m) (v : AdelicSymplecticBasics.Pl L) : localComponentGL v ((𝒬.D n).j z) = localComponentGL v ((𝒬₂.D n).j (placesInclusionHom hw z)) := by
  by_cases hA : ∃ i, v = Λ.w n i
  · obtain ⟨i, rfl⟩ := hA
    rw [cmp_j2 hG₂ n hw z i, ← hG.proj, (𝒬.D n).pj]
  · simp only [not_exists] at hA
    rw [hG.emb n z v hA]
    by_cases hB : ∃ k, v = Λ₂.w n k
    · obtain ⟨k, rfl⟩ := hB
      induction k using Fin.addCases with
      | left i => exact absurd (hw i).symm (hA i)
      | right i => rw [← hG₂.proj, (𝒬₂.D n).pj, placesInclusionHom_apply, iota_nat]
    · simp only [not_exists] at hB
      rw [hG₂.emb n _ v hB]

theorem u_mem (hG : GeneralLinearGlobalData 𝒬 Jl ix) (hG₂ : GeneralLinearGlobalData 𝒬₂ Jl ix₂) (n : ℕ) (hw : ∀ i, Λ.w n i = Λ₂.w n (Fin.castAdd q i))
    (z : GQ (Λ.w n) m) : ((𝒬.D n).j z)⁻¹ * (𝒬₂.D n).j (placesInclusionHom hw z) ∈ (𝒬.D n).lev ⊥ := by
  refine Subgroup.mem_inf.2 ⟨?_, ?_⟩
  · have hK : ∀ g, g ∈ NormFunctor.levelAwayFromPrime l Jl → g ∈ 𝒬.K := by intro g hg; rw [hG.K]; exact hg
    refine hK _ ?_
    unfold NormFunctor.levelAwayFromPrime ArithmeticGroupCohomology.prodGL
    refine Subgroup.mem_iInf.2 fun v => Subgroup.mem_comap.2 ?_
    rw [map_mul, map_inv, cmp_eq hG hG₂ n hw z v, inv_mul_cancel]
    exact Subgroup.one_mem _
  · rw [Subgroup.mem_comap, map_mul, map_inv, (𝒬.D n).pj, p_j2 hG hG₂ n hw z, inv_mul_cancel]
    exact Subgroup.one_mem _

end
end LocalComponentTraceComparison
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory IsDedekindDomain
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq)
open NormFunctor (LvJ IsHyperspecialOutsideLevel MaximalCompactAtQ IwahoriPowerSubgroupPi GQ piQ)
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace HeckeProductTraceSums
open T CoefficientCastHom BottomLevelComparison LocalGroupInclusion
section
variable {L : Fld} [NumberField L] [IsCMField L] {m l q h : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U} {Λ₂ : AuxiliaryLocalData L l (q + q) U}
  {𝒬 : GlobalLevelData Λ m (GLa L m)} {𝒬₂ : GlobalLevelData Λ₂ m (GLa L m)} {O A : Type} [CommRing O] [CommRing A] [Algebra O A] {J : Ideal A}
  {η : Fin h → A} {c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m} {c₂ : ℕ → PlaceRankIndex (q + q) m → Fin h → LaurentRingAtQ O (q + q) m}

theorem trace_prod_hecke_smul_eq_cast_sum (hD : IsDbl Λ Λ₂) (Pk : CochainPackage 𝒬 J (GLq L m) (AdelicGLBiSet L m) η c) (Pk₂ : CochainPackage 𝒬₂ J (GLq L m) (AdelicGLBiSet L m) η c₂) (n : ℕ)
    (X : ModuleCat.{0} A) (Y : Finset (GQ (Λ₂.w n) m)) (x : ((Pk.𝒞.F n).obj X).V) (x₂ : ((Pk₂.𝒞.F n).obj X).V)
    (hR : TracePreservingOperators.Rel hD Pk Pk₂ n X Y x x₂) (z : PlaceRankIndex q m) (Z : Finset (GQ (Λ.w n) m))
    (hDc : (𝒬.D n).IsDoubleCosetList (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)) (piQ (Λ.π n) z.1 (TameTaylorWilesSystems.firstS m (z.2.val + 1))) (Z.val.map (𝒬.D n).j))
    (g : GLa L m) :
    Pk.e n X ((∏ i ∈ TameTaylorWilesSystems.firstS m (z.2.val + 1), (𝒬.t J n (z.1, i) : 𝒬.R J n)) • x) (toZ g) =
      TraceMapCharacterisation.xc hD J n X ((Z.val.map fun a => trF Pk₂ n X Y x₂ (g * (𝒬.D n).j a)).sum) := by
  rw [Pk.hC.upOperator n X z x _ _ hDc, Multiset.map_map, ← coefficientComparisonHom_apply, map_multiset_sum, Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro a _
  simp only [Function.comp_apply, coefficientComparisonHom_apply]
  rw [smul_toZ]
  exact hR _

theorem trace_prod_hecke_castAdd_smul_eq_sum (Pk₂ : CochainPackage 𝒬₂ J (GLq L m) (AdelicGLBiSet L m) η c₂) (n : ℕ) (hw : ∀ i, Λ.w n i = Λ₂.w n (Fin.castAdd q i))
    (X : ModuleCat.{0} A) (Y : Finset (GQ (Λ₂.w n) m)) (hY : TraceMapCharacterisation.IsRep Λ₂ m n Y) (x₂ : ((Pk₂.𝒞.F n).obj X).V)
    (z : PlaceRankIndex q m) (Z : Finset (GQ (Λ.w n) m))
    (hDc : (𝒬₂.D n).IsDoubleCosetList (IwahoriPowerSubgroupPi (Λ₂.w n) m (l ^ n)) (piQ (Λ₂.π n) (Fin.castAdd q z.1) (TameTaylorWilesSystems.firstS m (z.2.val + 1)))
      ((Z.val.map (placesInclusionHom hw)).map (𝒬₂.D n).j)) (g : GLa L m) :
    TraceMapCharacterisation.trZ 𝒬₂ n Y (Pk₂.e n X ((∏ i ∈ TameTaylorWilesSystems.firstS m (z.2.val + 1), (𝒬₂.t J n (Fin.castAdd q z.1, i) : 𝒬₂.R J n)) • x₂))
      (toZ g) = (Z.val.map fun a => trF Pk₂ n X Y x₂ (g * (𝒬₂.D n).j (placesInclusionHom hw a))).sum := by
  have hu := fun z' => Pk₂.hC.upOperator n X (Fin.castAdd q z.1, z.2) x₂ z' _ hDc
  dsimp only at hu
  unfold TraceMapCharacterisation.trZ trF TraceMapCharacterisation.trZ
  rw [sum_swap]
  apply Finset.sum_congr rfl
  intro y hy
  rw [hu, Multiset.map_map, Multiset.map_map]
  apply congrArg
  apply Multiset.map_congr rfl
  intro a _
  simp only [Function.comp_apply]
  rw [smul_toZ, smul_toZ, smul_toZ, mul_assoc, mul_assoc, ← map_mul, ← map_mul,
    (InclusionDoubleCoset.comm_iota hw y (hY.1 y hy).2 a).eq]

end

theorem uPres : HeckeProductPreservesTrace.UOperatorsPreserveTrace := by
  intro L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp hm hG hJ hA hη hl Λ₂ 𝒬₂ ix₂ c₂ Pk₂ hD hG₂ hκ hix hcp hc
    n z X Y hY x x₂ hR g0
  have hw : ∀ i, Λ.w n i = Λ₂.w n (Fin.castAdd q i) := fun i => (hD.fst n i).1
  have hπ : ∀ i, Λ₂.π n (Fin.castAdd q i) = hw i ▸ Λ.π n i := fun i => (hD.fst n i).2.1
  obtain ⟨Xs, Z, rfl, h1, h2⟩ := NormFunctor.SphericalDoubleCosets₂.exists_doubleCoset_reps_of_finite (𝒬.D n) (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n))
    (piQ (Λ.π n) z.1 (TameTaylorWilesSystems.firstS m (z.2.val + 1))) (NormFunctor.AntitoneHeckeRelation.finite_heckeQuotient_iwahoriPowerSubgroupPi _)
  have hDc₂ := InclusionDoubleCoset.doubleCosetSystem_placesInclusionHom hw (𝒬₂.D n) _ Z h1 h2
  rw [InclusionDoubleCoset.placesInclusionHom_uniformizerDiagonal hw (Λ.π n) (Λ₂.π n) hπ] at hDc₂
  rw [← toZ_ofZ g0]
  generalize ofZ g0 = g
  rw [trace_prod_hecke_smul_eq_cast_sum hD Pk Pk₂ n X Y x x₂ hR z Z ⟨Z, rfl, h1, h2⟩, trace_prod_hecke_castAdd_smul_eq_sum Pk₂ n hw X Y hY x₂ z Z hDc₂]
  congr 1
  apply congrArg
  apply Multiset.map_congr rfl
  intro a _
  have hu := LocalComponentTraceComparison.u_mem hG hG₂ n hw a
  have e1 := inv1 hD Pk Pk₂ n X Y x x₂ hR _ (inv_mem hu) (g * (𝒬₂.D n).j (placesInclusionHom hw a))
  have e0 : ∀ a b : GLa L m, g * b * (a⁻¹ * b)⁻¹ = g * a := fun a b => by group
  rw [e0] at e1
  exact e1

end HeckeProductTraceSums
end Classicality
end
end

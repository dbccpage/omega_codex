import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.TraceWeylLift
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.PatchedPoints.Annihilation
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryCuspForms.RestrictionAndNorms
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.TraceCharacterisation
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq localComponentGL)
open NormFunctor (LvJ IsHyperspecialOutsideLevel MaximalCompactAtQ IwahoriPowerSubgroupPi GQ)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace LevelGroupRepresentatives
open T
theorem transport_component_of_eq {α : Type} {β : α → Type} (Pr : ∀ a, β a → Prop) (f : ∀ a, β a) {a a' : α} (h : a = a') :
    Pr a' (f a') → Pr a (f a) := by subst h; exact id
theorem free {L : Fld} [NumberField L] {m : ℕ} (a b : GLa L m) (z : AdelicGLBiSet L m) (h : a • z = b • z) : a = b := by
  have h' : (show GLa L m from z) * a⁻¹ = (show GLa L m from z) * b⁻¹ := h
  exact inv_injective (mul_left_cancel h')
theorem mem_lev {F : Type} [Field F] [NumberField F] {q m : ℕ} {w : Fin q → IsDedekindDomain.HeightOneSpectrum (𝓞 F)} {𝒢 : Type} [Group 𝒢]
    {K : Subgroup 𝒢} (D : NormFunctor.HyperspecialFactorData w m 𝒢 K) (M : ℕ) (g : 𝒢) :
    g ∈ D.lev (IwahoriPowerSubgroupPi w m M) ↔ g ∈ K ∧ ∀ i, D.p g i ∈ NormFunctor.IwahoriPowerSubgroup (w i) m M := by
  show g ∈ K ⊓ (IwahoriPowerSubgroupPi w m M).comap D.p ↔ _
  simp [Subgroup.mem_pi]
end LevelGroupRepresentatives
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq localComponentGL)
open NormFunctor (LvJ IsHyperspecialOutsideLevel MaximalCompactAtQ IwahoriPowerSubgroupPi GQ)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace TraceSurjective
open T LevelGroupRepresentatives
theorem main : TraceRepresentativeProperties.TrOnto := by
  intro L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp hm hG hJ hA hη hl Λ₂ 𝒬₂ ix₂ c₂ Pk₂ hD hG₂ hκ hix hcp hc
    n X Y hY x
  have hK : 𝒬₂.K = 𝒬.K := hG₂.K.trans hG.K.symm
  have eK : ∀ u, u ∈ 𝒬₂.K ↔ u ∈ 𝒬.K := fun u => by rw [hK]
  have tQ : ∀ (g : GLa L m) (i : Fin q), (𝒬.D n).p g i ∈ NormFunctor.IwahoriPowerSubgroup (Λ.w n i) m (l ^ n) ↔
      (𝒬₂.D n).p g (Fin.castAdd q i) ∈ NormFunctor.IwahoriPowerSubgroup (Λ₂.w n (Fin.castAdd q i)) m (l ^ n) := by
    intro g i
    obtain ⟨hw, -⟩ := hD.fst n i
    rw [hG.proj, hG₂.proj]
    exact ⟨transport_component_of_eq (β := fun w => TameTaylorWilesSystems.Gv w m) (fun w x => x ∈ NormFunctor.IwahoriPowerSubgroup w m (l ^ n)) (fun w => localComponentGL w g) hw.symm,
      transport_component_of_eq (β := fun w => TameTaylorWilesSystems.Gv w m) (fun w x => x ∈ NormFunctor.IwahoriPowerSubgroup w m (l ^ n)) (fun w => localComponentGL w g) hw⟩
  have hle : (𝒬₂.D n).lev (IwahoriPowerSubgroupPi (Λ₂.w n) m (l ^ n)) ≤ (𝒬.D n).lev (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)) := by
    intro g hg
    rw [mem_lev] at hg ⊢
    exact ⟨hK ▸ hg.1, fun i => (tQ g i).2 (hg.2 _)⟩
  have hjy : ∀ y ∈ Y, (𝒬₂.D n).j y ∈ (𝒬.D n).lev (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)) := by
    intro y hy
    rw [mem_lev]
    refine ⟨hK ▸ (𝒬₂.D n).jK y (hY.1 y hy).1, fun i => (tQ _ i).2 ?_⟩
    rw [(𝒬₂.D n).pj, (hY.1 y hy).2 i]
    exact one_mem _
  have hrep : ∀ g ∈ (𝒬.D n).lev (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)),
      ∃! y, y ∈ Y ∧ g * (𝒬₂.D n).j y ∈ (𝒬₂.D n).lev (IwahoriPowerSubgroupPi (Λ₂.w n) m (l ^ n)) := by
    intro g hg
    have hgi := ((mem_lev _ _ _).1 (Subgroup.inv_mem _ hg))
    have hg' := (mem_lev _ _ _).1 hg
    let k : GQ (Λ₂.w n) m := fun i => if i.val < q then 1 else (𝒬₂.D n).p g⁻¹ i
    have hk : k ∈ MaximalCompactAtQ (Λ₂.w n) m := by
      rw [Subgroup.mem_pi]; intro i _
      by_cases hi : i.val < q
      · simp only [k, if_pos hi]; exact one_mem _
      · simp only [k, if_neg hi]
        exact (Subgroup.mem_pi _).1 ((𝒬₂.D n).pK _ ((eK _).2 hgi.1)) i (Set.mem_univ _)
    have hk1 : ∀ i, k (Fin.castAdd q i) = 1 := fun i => by simp [k]
    have hiff : ∀ y ∈ Y, (g * (𝒬₂.D n).j y ∈ (𝒬₂.D n).lev (IwahoriPowerSubgroupPi (Λ₂.w n) m (l ^ n)) ↔
        y⁻¹ * k ∈ IwahoriPowerSubgroupPi (Λ₂.w n) m (l ^ n)) := by
      intro y hy
      have hKm : g * (𝒬₂.D n).j y ∈ 𝒬₂.K := by
        exact (eK _).2 (𝒬.K.mul_mem hg'.1 ((eK _).1 ((𝒬₂.D n).jK y (hY.1 y hy).1)))
      have per : ∀ i, ((𝒬₂.D n).p g i * y i ∈ NormFunctor.IwahoriPowerSubgroup (Λ₂.w n i) m (l ^ n) ↔
          (y⁻¹ * k) i ∈ NormFunctor.IwahoriPowerSubgroup (Λ₂.w n i) m (l ^ n)) := by
        intro i
        induction i using Fin.addCases with
        | left j =>
          simp only [Pi.mul_apply, Pi.inv_apply, (hY.1 y hy).2 j, hk1 j, mul_one, inv_one]
          exact iff_of_true ((tQ g j).1 (hg'.2 j)) (one_mem _)
        | right j =>
          have hkj : k (Fin.natAdd q j) = (𝒬₂.D n).p g⁻¹ (Fin.natAdd q j) := by simp [k]
          rw [Pi.mul_apply, Pi.inv_apply, hkj, map_inv, Pi.inv_apply, ← mul_inv_rev, Subgroup.inv_mem_iff]
      rw [mem_lev, map_mul, (𝒬₂.D n).pj]
      simp only [Subgroup.mem_pi, Set.mem_univ, true_implies]
      exact ⟨fun h i => (per i).1 (h.2 i), fun h => ⟨hKm, fun i => (per i).2 (h i)⟩⟩
    obtain ⟨y₀, ⟨hy₀, h₀⟩, hu⟩ := hY.2 k hk hk1
    exact ⟨y₀, ⟨hy₀, (hiff y₀ hy₀).2 h₀⟩, fun y ⟨hy, h'⟩ => hu y ⟨hy, (hiff y hy).1 h'⟩⟩
  have hfe : ∀ k ∈ (𝒬.D n).lev (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)), ∀ z, Pk.e n X x (k • z) = Pk.e n X x z :=
    (Pk.hC.rng n X (Pk.e n X x)).1 ⟨x, rfl⟩
  let cb : CoefficientReduction Λ J n X → CoefficientReduction Λ₂ J n X := cast (congrArg (fun k => ((moduleReductionFunctor (J ^ k)).obj X : Type)) (congrFun hD.κ n)).symm
  obtain ⟨f₂, hf₂, htr⟩ := FreeActionTraceOnto.onto _ _ hle free Y (fun y => (𝒬₂.D n).j y) hjy hrep (fun z => cb (Pk.e n X x z))
    (fun k hk z => by simp only [hfe k hk z])
  obtain ⟨x₂, hx₂⟩ := (Pk₂.hC.rng n X f₂).2 hf₂
  refine ⟨x₂, fun z => ?_⟩
  simp only [TraceMapCharacterisation.trZ, hx₂, ← htr z]
  simp [TraceMapCharacterisation.xc, cb]
end TraceSurjective
end Classicality
end
end
section

namespace Classicality
namespace TraceRepresentativeProperties
theorem trOnto_holds : TrOnto := TraceSurjective.main
end TraceRepresentativeProperties
end Classicality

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
namespace TraceRelations
open T
section
variable {L : Fld} [NumberField L] [IsCMField L] {m l q h : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U} {Λ₂ : AuxiliaryLocalData L l (q + q) U}
  {𝒬 : GlobalLevelData Λ m (GLa L m)} {𝒬₂ : GlobalLevelData Λ₂ m (GLa L m)} {O A : Type} [CommRing O] [CommRing A] [Algebra O A] {J : Ideal A}
  {η : Fin h → A} {c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m} {c₂ : ℕ → PlaceRankIndex (q + q) m → Fin h → LaurentRingAtQ O (q + q) m}
def IsTraceOverRepresentatives (hD : IsDbl Λ Λ₂) (Pk : CochainPackage 𝒬 J (GLq L m) (AdelicGLBiSet L m) η c) (Pk₂ : CochainPackage 𝒬₂ J (GLq L m) (AdelicGLBiSet L m) η c₂) (n : ℕ)
    (X : ModuleCat.{0} A) (Y : Finset (GQ (Λ₂.w n) m)) (x : ((Pk.𝒞.F n).obj X).V) (x₂ : ((Pk₂.𝒞.F n).obj X).V) : Prop :=
  ∀ z, Pk.e n X x z = TraceMapCharacterisation.xc hD J n X (TraceMapCharacterisation.trZ 𝒬₂ n Y (Pk₂.e n X x₂) z)
end
def weylEmbedLeft {q m : ℕ} (σ : NormFunctor.WQ q m) : NormFunctor.WQ (q + q) m := Fin.append σ 1
def TrGenQ : Prop := ForallGLData fun L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp => ∀ (Λ₂ : AuxiliaryLocalData L l (q + q) U)
  (𝒬₂ : GlobalLevelData Λ₂ m (GLa L m)) ix₂ (c₂ : ℕ → PlaceRankIndex (q + q) m → Fin h → LaurentRingAtQ O (q + q) m) (Pk₂ : CochainPackage 𝒬₂ J (GLq L m) (AdelicGLBiSet L m) η c₂) (hD : IsDbl Λ Λ₂),
  GeneralLinearGlobalData 𝒬₂ Jl ix₂ → (∀ n, Λ.κ n = 0 ∨ (l : A) ^ n ∈ J ^ Λ.κ n) → (∀ n j, ∃ i, ix n i = ix₂ n j) →
  (∀ n i, (∀ k ≤ m, 0 < k → ∃ j, ix n j = (cP (Λ.w n i), k, true)) ∧ ∃ j, ix n j = (cP (Λ.w n i), m, false)) →
  (∀ n i b a, c₂ n (Fin.castAdd q i, b) a = extendLaurent (c n (i, b) a) ∧ c₂ n (Fin.natAdd q i, b) a = 0) →
  ∀ n X Y, TraceMapCharacterisation.IsRep Λ₂ m n Y → ∀ (i : Fin q) (b : Fin m) x x₂, IsTraceOverRepresentatives hD Pk Pk₂ n X Y x x₂ →
    IsTraceOverRepresentatives hD Pk Pk₂ n X Y ((((𝒬.δ J n (i, b) : 𝒬.R J n) - 1 - 𝒬.P J η c n (i, b)) • x))
      ((((𝒬₂.δ J n (Fin.castAdd q i, b) : 𝒬₂.R J n) - 1 - 𝒬₂.P J η c₂ n (Fin.castAdd q i, b)) • x₂))
def TrGenC : Prop := ForallGLData fun L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp => ∀ (Λ₂ : AuxiliaryLocalData L l (q + q) U)
  (𝒬₂ : GlobalLevelData Λ₂ m (GLa L m)) ix₂ (c₂ : ℕ → PlaceRankIndex (q + q) m → Fin h → LaurentRingAtQ O (q + q) m) (Pk₂ : CochainPackage 𝒬₂ J (GLq L m) (AdelicGLBiSet L m) η c₂) (hD : IsDbl Λ Λ₂),
  GeneralLinearGlobalData 𝒬₂ Jl ix₂ → (∀ n, Λ.κ n = 0 ∨ (l : A) ^ n ∈ J ^ Λ.κ n) → (∀ n j, ∃ i, ix n i = ix₂ n j) →
  (∀ n i, (∀ k ≤ m, 0 < k → ∃ j, ix n j = (cP (Λ.w n i), k, true)) ∧ ∃ j, ix n j = (cP (Λ.w n i), m, false)) →
  (∀ n i b a, c₂ n (Fin.castAdd q i, b) a = extendLaurent (c n (i, b) a) ∧ c₂ n (Fin.natAdd q i, b) a = 0) →
  ∀ n X Y, TraceMapCharacterisation.IsRep Λ₂ m n Y → ∀ (i : Fin q) (b : Fin m) x₂ z,
    TraceMapCharacterisation.trZ 𝒬₂ n Y (Pk₂.e n X ((𝒬₂.δ J n (Fin.natAdd q i, b) : 𝒬₂.R J n) • x₂)) z = TraceMapCharacterisation.trZ 𝒬₂ n Y (Pk₂.e n X x₂) z
def WeylOperatorsCommuteTrace : Prop := ForallGLData fun L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp => ∀ (Λ₂ : AuxiliaryLocalData L l (q + q) U)
  (𝒬₂ : GlobalLevelData Λ₂ m (GLa L m)) ix₂ (c₂ : ℕ → PlaceRankIndex (q + q) m → Fin h → LaurentRingAtQ O (q + q) m) (Pk₂ : CochainPackage 𝒬₂ J (GLq L m) (AdelicGLBiSet L m) η c₂) (hD : IsDbl Λ Λ₂),
  GeneralLinearGlobalData 𝒬₂ Jl ix₂ → (∀ n, Λ.κ n = 0 ∨ (l : A) ^ n ∈ J ^ Λ.κ n) → (∀ n j, ∃ i, ix n i = ix₂ n j) →
  (∀ n i, (∀ k ≤ m, 0 < k → ∃ j, ix n j = (cP (Λ.w n i), k, true)) ∧ ∃ j, ix n j = (cP (Λ.w n i), m, false)) →
  (∀ n i b a, c₂ n (Fin.castAdd q i, b) a = extendLaurent (c n (i, b) a) ∧ c₂ n (Fin.natAdd q i, b) a = 0) →
  ∀ n X Y, TraceMapCharacterisation.IsRep Λ₂ m n Y → ∀ (σ : NormFunctor.WQ q m) x x₂ x' x₂', IsTraceOverRepresentatives hD Pk Pk₂ n X Y x x₂ → IsTraceOverRepresentatives hD Pk Pk₂ n X Y x' x₂' →
    Pk₂.s n (weylEmbedLeft σ) X (eliminationClass Pk₂.hE n X x₂) = eliminationClass Pk₂.hE n X x₂' → Pk.s n σ X (eliminationClass Pk.hE n X x) = eliminationClass Pk.hE n X x'
end TraceRelations
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq)
open NormFunctor (LvJ IsHyperspecialOutsideLevel MaximalCompactAtQ IwahoriPowerSubgroupPi GQ diamondEliminationIdeal)
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace TraceKernel
open T TraceRelations
section
variable {L : Fld} [NumberField L] [IsCMField L] {m l q h : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U} {Λ₂ : AuxiliaryLocalData L l (q + q) U}
  {𝒬 : GlobalLevelData Λ m (GLa L m)} {𝒬₂ : GlobalLevelData Λ₂ m (GLa L m)} {O A : Type} [CommRing O] [CommRing A] [Algebra O A] {J : Ideal A}
  {η : Fin h → A} {c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m} {c₂ : ℕ → PlaceRankIndex (q + q) m → Fin h → LaurentRingAtQ O (q + q) m}
  {hD : IsDbl Λ Λ₂} {Pk : CochainPackage 𝒬 J (GLq L m) (AdelicGLBiSet L m) η c} {Pk₂ : CochainPackage 𝒬₂ J (GLq L m) (AdelicGLBiSet L m) η c₂}

theorem cast_sub (X : ModuleCat.{0} A) : ∀ (k k' : ℕ) (e : k = k') (a b : (moduleReductionFunctor (J ^ k)).obj X),
    cast (congrArg (fun k => ((moduleReductionFunctor (J ^ k)).obj X : Type)) e) (a - b) =
      cast (congrArg (fun k => ((moduleReductionFunctor (J ^ k)).obj X : Type)) e) a - cast (congrArg (fun k => ((moduleReductionFunctor (J ^ k)).obj X : Type)) e) b := by
  rintro k _ rfl a b; rfl
theorem coeffReductionMap_sub (n : ℕ) (X : ModuleCat.{0} A) (a b : CoefficientReduction Λ₂ J n X) :
    TraceMapCharacterisation.xc hD J n X (a - b) = TraceMapCharacterisation.xc hD J n X a - TraceMapCharacterisation.xc hD J n X b := by
  unfold TraceMapCharacterisation.xc; exact cast_sub X _ _ (congrFun hD.κ n) a b
theorem cast_zero (X : ModuleCat.{0} A) : ∀ (k k' : ℕ) (e : k = k'),
    cast (congrArg (fun k => ((moduleReductionFunctor (J ^ k)).obj X : Type)) e) 0 = 0 := by
  rintro k _ rfl; rfl
theorem coeffReductionMap_zero (n : ℕ) (X : ModuleCat.{0} A) : TraceMapCharacterisation.xc hD J n X 0 = 0 := by
  unfold TraceMapCharacterisation.xc; exact cast_zero X _ _ (congrFun hD.κ n)
theorem traceSum_sub (n : ℕ) (X : ModuleCat.{0} A) (Y : Finset (GQ (Λ₂.w n) m)) (a b : ((Pk₂.𝒞.F n).obj X).V) (z : AdelicGLBiSet L m) :
    TraceMapCharacterisation.trZ 𝒬₂ n Y (Pk₂.e n X (a - b)) z = TraceMapCharacterisation.trZ 𝒬₂ n Y (Pk₂.e n X a) z - TraceMapCharacterisation.trZ 𝒬₂ n Y (Pk₂.e n X b) z := by
  simp only [TraceMapCharacterisation.trZ, map_sub, Pi.sub_apply, Finset.sum_sub_distrib]
theorem traceSum_zero (n : ℕ) (X : ModuleCat.{0} A) (Y : Finset (GQ (Λ₂.w n) m)) (z : AdelicGLBiSet L m) :
    TraceMapCharacterisation.trZ 𝒬₂ n Y (Pk₂.e n X 0) z = 0 := by
  simp only [TraceMapCharacterisation.trZ, map_zero, Pi.zero_apply, Finset.sum_const_zero]
theorem traceRelation_sub {n : ℕ} {X : ModuleCat.{0} A} {Y} {x x' x₂ x₂'} (h₁ : IsTraceOverRepresentatives hD Pk Pk₂ n X Y x x₂) (h₂ : IsTraceOverRepresentatives hD Pk Pk₂ n X Y x' x₂') :
    IsTraceOverRepresentatives hD Pk Pk₂ n X Y (x - x') (x₂ - x₂') := by
  intro z
  rw [map_sub, Pi.sub_apply, h₁ z, h₂ z, ← coeffReductionMap_sub, traceSum_sub]
theorem traceRelation_zero {n : ℕ} {X : ModuleCat.{0} A} {Y} : IsTraceOverRepresentatives hD Pk Pk₂ n X Y 0 0 := by
  intro z; rw [map_zero, Pi.zero_apply, traceSum_zero, coeffReductionMap_zero]
theorem traceRelation_unique {n : ℕ} {X : ModuleCat.{0} A} {Y} {x x' x₂} (h₁ : IsTraceOverRepresentatives hD Pk Pk₂ n X Y x x₂) (h₂ : IsTraceOverRepresentatives hD Pk Pk₂ n X Y x' x₂) :
    x = x' :=
by
  apply Pk.hC.inj n X
  funext z
  rw [h₁ z, h₂ z]
theorem traceRelation_congr {n : ℕ} {X : ModuleCat.{0} A} {Y} {x x₂ x₂'} (hE : ∀ z, TraceMapCharacterisation.trZ 𝒬₂ n Y (Pk₂.e n X x₂) z =
    TraceMapCharacterisation.trZ 𝒬₂ n Y (Pk₂.e n X x₂') z) (h : IsTraceOverRepresentatives hD Pk Pk₂ n X Y x x₂) : IsTraceOverRepresentatives hD Pk Pk₂ n X Y x x₂' :=
  fun z => (h z).trans (by rw [hE z])
variable {n : ℕ} {X : ModuleCat.{0} A} {Y : Finset (GQ (Λ₂.w n) m)}
theorem gen (In : ∀ x₂, ∃ x, IsTraceOverRepresentatives hD Pk Pk₂ n X Y x x₂)
    (GQ : ∀ (i : Fin q) (b : Fin m) x x₂, IsTraceOverRepresentatives hD Pk Pk₂ n X Y x x₂ →
      IsTraceOverRepresentatives hD Pk Pk₂ n X Y ((((𝒬.δ J n (i, b) : 𝒬.R J n) - 1 - 𝒬.P J η c n (i, b)) • x))
        ((((𝒬₂.δ J n (Fin.castAdd q i, b) : 𝒬₂.R J n) - 1 - 𝒬₂.P J η c₂ n (Fin.castAdd q i, b)) • x₂)))
    (GC : ∀ (i : Fin q) (b : Fin m) x₂ z, TraceMapCharacterisation.trZ 𝒬₂ n Y (Pk₂.e n X ((𝒬₂.δ J n (Fin.natAdd q i, b) : 𝒬₂.R J n) • x₂)) z =
      TraceMapCharacterisation.trZ 𝒬₂ n Y (Pk₂.e n X x₂) z)
    (hP : ∀ (i : Fin q) (b : Fin m), 𝒬₂.P J η c₂ n (Fin.natAdd q i, b) = 0)
    (k : PlaceRankIndex (q + q) m) (y : ((Pk₂.𝒞.F n).obj X).V) (x : ((Pk.𝒞.F n).obj X).V)
    (hx : IsTraceOverRepresentatives hD Pk Pk₂ n X Y x ((((𝒬₂.δ J n k : 𝒬₂.R J n) - 1 - 𝒬₂.P J η c₂ n k) • y))) :
    x ∈ (diamondEliminationIdeal (𝒬.δ J n) (𝒬.P J η c n) • ⊤ : Submodule (𝒬.R J n) ((Pk.𝒞.F n).obj X).V) := by
  obtain ⟨j, b⟩ := k
  induction j using Fin.addCases with
  | left i =>
    obtain ⟨x', hx'⟩ := In y
    rw [traceRelation_unique hx (GQ i b x' y hx')]
    exact Submodule.smul_mem_smul (Ideal.subset_span ⟨(i, b), rfl⟩) Submodule.mem_top
  | right i =>
    have h0 : IsTraceOverRepresentatives hD Pk Pk₂ n X Y x 0 := by
      refine traceRelation_congr (fun z => ?_) hx
      rw [hP i b, sub_zero, sub_smul, one_smul, traceSum_sub, GC i b y z, sub_self, traceSum_zero]
    rw [traceRelation_unique h0 traceRelation_zero]; exact Submodule.zero_mem _
theorem ker_mem (In : ∀ x₂, ∃ x, IsTraceOverRepresentatives hD Pk Pk₂ n X Y x x₂)
    (GQ : ∀ (i : Fin q) (b : Fin m) x x₂, IsTraceOverRepresentatives hD Pk Pk₂ n X Y x x₂ →
      IsTraceOverRepresentatives hD Pk Pk₂ n X Y ((((𝒬.δ J n (i, b) : 𝒬.R J n) - 1 - 𝒬.P J η c n (i, b)) • x))
        ((((𝒬₂.δ J n (Fin.castAdd q i, b) : 𝒬₂.R J n) - 1 - 𝒬₂.P J η c₂ n (Fin.castAdd q i, b)) • x₂)))
    (GC : ∀ (i : Fin q) (b : Fin m) x₂ z, TraceMapCharacterisation.trZ 𝒬₂ n Y (Pk₂.e n X ((𝒬₂.δ J n (Fin.natAdd q i, b) : 𝒬₂.R J n) • x₂)) z =
      TraceMapCharacterisation.trZ 𝒬₂ n Y (Pk₂.e n X x₂) z)
    (hP : ∀ (i : Fin q) (b : Fin m), 𝒬₂.P J η c₂ n (Fin.natAdd q i, b) = 0) (x₂ : ((Pk₂.𝒞.F n).obj X).V)
    (hx₂ : x₂ ∈ (diamondEliminationIdeal (𝒬₂.δ J n) (𝒬₂.P J η c₂ n) • ⊤ : Submodule (𝒬₂.R J n) ((Pk₂.𝒞.F n).obj X).V))
    (x : ((Pk.𝒞.F n).obj X).V) (hx : IsTraceOverRepresentatives hD Pk Pk₂ n X Y x x₂) :
    x ∈ (diamondEliminationIdeal (𝒬.δ J n) (𝒬.P J η c n) • ⊤ : Submodule (𝒬.R J n) ((Pk.𝒞.F n).obj X).V) := by
  revert x
  refine Submodule.smul_induction_on hx₂ (fun r hr y _ => ?_) (fun a b iha ihb => ?_)
  · intro x hx
    induction hr using Submodule.span_induction generalizing y x with
    | mem g hg =>
      obtain ⟨k, rfl⟩ := hg
      exact gen In GQ GC hP k y x hx
    | zero =>
      rw [zero_smul] at hx
      rw [traceRelation_unique hx traceRelation_zero]; exact Submodule.zero_mem _
    | add r r' _ _ ih ih' =>
      obtain ⟨xa, hxa⟩ := In (r • y)
      have hb := traceRelation_sub hx hxa
      rw [add_smul, add_sub_cancel_left] at hb
      have e : x = xa + (x - xa) := by abel
      rw [e]
      exact Submodule.add_mem _ (ih y Submodule.mem_top xa hxa) (ih' y Submodule.mem_top _ hb)
    | smul a r _ ih =>
      rw [smul_eq_mul, mul_comm, mul_smul] at hx
      exact ih (a • y) Submodule.mem_top x hx
  · intro x hx
    obtain ⟨xa, hxa⟩ := In a
    have hb := traceRelation_sub hx hxa
    rw [add_sub_cancel_left] at hb
    have e : x = xa + (x - xa) := by abel
    rw [e]
    exact Submodule.add_mem _ (iha xa hxa) (ihb _ hb)
end
end TraceKernel
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq)
open NormFunctor (LvJ IsHyperspecialOutsideLevel MaximalCompactAtQ IwahoriPowerSubgroupPi GQ diamondEliminationIdeal)
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace TraceRelationDescent
open T TraceRelations TraceKernel
def weylEmbedRight {q m : ℕ} (τ : NormFunctor.WQ q m) : NormFunctor.WQ (q + q) m := Fin.append 1 τ
theorem mul_emb {q m : ℕ} (σ τ : NormFunctor.WQ q m) : weylEmbedLeft σ * weylEmbedRight τ = Fin.append σ τ := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;>
    simp only [weylEmbedLeft, weylEmbedRight, Pi.mul_apply, Fin.append_left, Fin.append_right, Pi.one_apply, mul_one, one_mul]
def eqv (q m : ℕ) : NormFunctor.WQ q m × NormFunctor.WQ q m ≃ NormFunctor.WQ (q + q) m where
  toFun p := Fin.append p.1 p.2
  invFun f := (fun i => f (Fin.castAdd q i), fun i => f (Fin.natAdd q i))
  left_inv p := by ext i : 2 <;> simp only [Fin.append_left, Fin.append_right]
  right_inv f := Fin.append_castAdd_natAdd
theorem sum_split {q m : ℕ} {M : Type} [AddCommMonoid M] (f : NormFunctor.WQ (q + q) m → M) :
    ∑ w, f w = ∑ σ, ∑ τ, f (Fin.append σ τ) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (eqv q m) (fun p => f (Fin.append p.1 p.2)) f (fun _ => rfl)).symm
section
variable {L : Fld} [NumberField L] [IsCMField L] {m l q h : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U} {Λ₂ : AuxiliaryLocalData L l (q + q) U}
  {𝒬 : GlobalLevelData Λ m (GLa L m)} {𝒬₂ : GlobalLevelData Λ₂ m (GLa L m)} {O A : Type} [CommRing O] [CommRing A] [Algebra O A] {J : Ideal A}
  {η : Fin h → A} {c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m} {c₂ : ℕ → PlaceRankIndex (q + q) m → Fin h → LaurentRingAtQ O (q + q) m}
  {hD : IsDbl Λ Λ₂} {Pk : CochainPackage 𝒬 J (GLq L m) (AdelicGLBiSet L m) η c} {Pk₂ : CochainPackage 𝒬₂ J (GLq L m) (AdelicGLBiSet L m) η c₂}
theorem cast_add (X : ModuleCat.{0} A) : ∀ (k k' : ℕ) (e : k = k') (a b : (moduleReductionFunctor (J ^ k)).obj X),
    cast (congrArg (fun k => ((moduleReductionFunctor (J ^ k)).obj X : Type)) e) (a + b) =
      cast (congrArg (fun k => ((moduleReductionFunctor (J ^ k)).obj X : Type)) e) a + cast (congrArg (fun k => ((moduleReductionFunctor (J ^ k)).obj X : Type)) e) b := by
  rintro k _ rfl a b; rfl
theorem coeffReductionMap_add (n : ℕ) (X : ModuleCat.{0} A) (a b : CoefficientReduction Λ₂ J n X) :
    TraceMapCharacterisation.xc hD J n X (a + b) = TraceMapCharacterisation.xc hD J n X a + TraceMapCharacterisation.xc hD J n X b := by
  unfold TraceMapCharacterisation.xc; exact cast_add X _ _ (congrFun hD.κ n) a b
theorem traceRelation_add {n : ℕ} {X : ModuleCat.{0} A} {Y} {x x' x₂ x₂'} (h₁ : IsTraceOverRepresentatives hD Pk Pk₂ n X Y x x₂) (h₂ : IsTraceOverRepresentatives hD Pk Pk₂ n X Y x' x₂') :
    IsTraceOverRepresentatives hD Pk Pk₂ n X Y (x + x') (x₂ + x₂') := by
  intro z
  rw [map_add, Pi.add_apply, h₁ z, h₂ z, ← coeffReductionMap_add]
  congr 1
  simp only [TraceMapCharacterisation.trZ, map_add, Pi.add_apply, Finset.sum_add_distrib]
theorem traceRelation_sum {n : ℕ} {X : ModuleCat.{0} A} {Y} {ι : Type} (S : Finset ι) (f : ι → ((Pk.𝒞.F n).obj X).V)
    (g : ι → ((Pk₂.𝒞.F n).obj X).V) (hfg : ∀ i, IsTraceOverRepresentatives hD Pk Pk₂ n X Y (f i) (g i)) :
    IsTraceOverRepresentatives hD Pk Pk₂ n X Y (∑ i ∈ S, f i) (∑ i ∈ S, g i) := by
  refine Finset.induction_on S ?_ ?_
  · simp only [Finset.sum_empty]; exact traceRelation_zero
  · intro a S ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact traceRelation_add (hfg a) ih
variable {n : ℕ} {X : ModuleCat.{0} A} {Y : Finset (GQ (Λ₂.w n) m)}
theorem dn (In : ∀ x₂, ∃ x, IsTraceOverRepresentatives hD Pk Pk₂ n X Y x x₂)
    (Ke : ∀ x₂ x, eliminationClass Pk₂.hE n X x₂ = 0 → IsTraceOverRepresentatives hD Pk Pk₂ n X Y x x₂ → eliminationClass Pk.hE n X x = 0)
    (Wy : ∀ (σ : NormFunctor.WQ q m) x x₂ x' x₂', IsTraceOverRepresentatives hD Pk Pk₂ n X Y x x₂ → IsTraceOverRepresentatives hD Pk Pk₂ n X Y x' x₂' →
      Pk₂.s n (weylEmbedLeft σ) X (eliminationClass Pk₂.hE n X x₂) = eliminationClass Pk₂.hE n X x₂' → Pk.s n σ X (eliminationClass Pk.hE n X x) = eliminationClass Pk.hE n X x')
    (x₂ : ((Pk₂.𝒞.F n).obj X).V) (x : ((Pk.𝒞.F n).obj X).V) (hv : ∃ v₂, Pk₂.i n X v₂ = eliminationClass Pk₂.hE n X x₂)
    (hx : IsTraceOverRepresentatives hD Pk Pk₂ n X Y x x₂) : ∃ v, Pk.i n X v = eliminationClass Pk.hE n X x := by
  obtain ⟨u, hu⟩ := (Pk₂.hD.rng n X _).1 hv
  obtain ⟨y', hy'⟩ := QuotientClassAdditivity.cls_surj Pk₂.hE n X (∑ τ, Pk₂.s n (weylEmbedRight τ) X u)
  choose ya hya using fun σ : NormFunctor.WQ q m => QuotientClassAdditivity.cls_surj Pk₂.hE n X (Pk₂.s n (weylEmbedLeft σ) X (eliminationClass Pk₂.hE n X y'))
  choose xa hxa using fun σ => In (ya σ)
  obtain ⟨x', hx'⟩ := In y'
  have hW : ∀ σ, Pk.s n σ X (eliminationClass Pk.hE n X x') = eliminationClass Pk.hE n X (xa σ) := fun σ =>
    Wy σ x' y' (xa σ) (ya σ) hx' (hxa σ) (hya σ).symm
  have hsum : eliminationClass Pk₂.hE n X x₂ = eliminationClass Pk₂.hE n X (∑ σ, ya σ) := by
    rw [← hu, sum_split]
    rw [show eliminationClass Pk₂.hE n X (∑ σ, ya σ) = ∑ σ, eliminationClass Pk₂.hE n X (ya σ) from map_sum (QuotientClassAdditivity.classAddHom Pk₂.hE n X) _ _]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [hya σ, hy', map_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Pk₂.hD.s_mul, mul_emb]
  have hR : IsTraceOverRepresentatives hD Pk Pk₂ n X Y (∑ σ, xa σ) (∑ σ, ya σ) := traceRelation_sum _ _ _ hxa
  have hk := Ke _ _ (by
    rw [show eliminationClass Pk₂.hE n X (x₂ - ∑ σ, ya σ) = eliminationClass Pk₂.hE n X x₂ - eliminationClass Pk₂.hE n X (∑ σ, ya σ) from
      map_sub (QuotientClassAdditivity.classAddHom Pk₂.hE n X) _ _, hsum, sub_self]) (traceRelation_sub hx hR)
  rw [show eliminationClass Pk.hE n X (x - ∑ σ, xa σ) = eliminationClass Pk.hE n X x - eliminationClass Pk.hE n X (∑ σ, xa σ) from
    map_sub (QuotientClassAdditivity.classAddHom Pk.hE n X) _ _, sub_eq_zero] at hk
  have e1 : ∑ σ, Pk.s n σ X (eliminationClass Pk.hE n X x') = eliminationClass Pk.hE n X x := by
    rw [hk, show eliminationClass Pk.hE n X (∑ σ, xa σ) = ∑ σ, eliminationClass Pk.hE n X (xa σ) from map_sum (QuotientClassAdditivity.classAddHom Pk.hE n X) _ _]
    exact Finset.sum_congr rfl fun σ _ => hW σ
  exact (Pk.hD.rng n X _).2 ⟨_, e1⟩
end
end TraceRelationDescent
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq)
open NormFunctor (LvJ IsHyperspecialOutsideLevel MaximalCompactAtQ IwahoriPowerSubgroupPi GQ diamondEliminationIdeal)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace TraceRepresentativeProperties
open T
theorem trKer_holds (hIn : TrIn) (hQ : TraceRelations.TrGenQ) (hC : TraceRelations.TrGenC) : TrKer := by
  intro L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp hm hG hJ hA hη hl Λ₂ 𝒬₂ ix₂ c₂ Pk₂ hD hG₂ hκ hix hcp hc n X Y hY x₂ x h0 hx
  have hP : ∀ (i : Fin q) (b : Fin m), 𝒬₂.P J η c₂ n (Fin.natAdd q i, b) = 0 := fun i b => by
    have hz : ∀ a, c₂ n (Fin.natAdd q i, b) a = 0 := fun a => (hc n i b a).2
    simp only [GlobalLevelData.P, hz, map_zero, mul_zero, Finset.sum_const_zero]
  rw [QuotientClassAdditivity.cls_eq_zero] at h0 ⊢
  exact TraceKernel.ker_mem (fun x₂ => hIn L m l q h U Λ 𝒬 Jl S ix O A 𝒢 σ J η c Pk P jp hm hG hJ hA hη hl Λ₂ 𝒬₂ ix₂ c₂ Pk₂ hD hG₂ hκ hix hcp hc n X Y hY x₂)
    (hQ L m l q h U Λ 𝒬 Jl S ix O A 𝒢 σ J η c Pk P jp hm hG hJ hA hη hl Λ₂ 𝒬₂ ix₂ c₂ Pk₂ hD hG₂ hκ hix hcp hc n X Y hY) (hC L m l q h U Λ 𝒬 Jl S ix O A 𝒢 σ J η c Pk P jp hm hG hJ hA hη hl Λ₂ 𝒬₂ ix₂ c₂ Pk₂ hD hG₂ hκ hix hcp hc n X Y hY) hP x₂ h0 x hx
theorem trDn_holds (hIn : TrIn) (hK : TrKer) (hW : TraceRelations.WeylOperatorsCommuteTrace) : TrDn := by
  intro L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp hm hG hJ hA hη hl Λ₂ 𝒬₂ ix₂ c₂ Pk₂ hD hG₂ hκ hix hcp hc n X Y hY x₂ x hv hx
  exact TraceRelationDescent.dn (fun x₂ => hIn L m l q h U Λ 𝒬 Jl S ix O A 𝒢 σ J η c Pk P jp hm hG hJ hA hη hl Λ₂ 𝒬₂ ix₂ c₂ Pk₂ hD hG₂ hκ hix hcp hc n X Y hY x₂) (hK L m l q h U Λ 𝒬 Jl S ix O A 𝒢 σ J η c Pk P jp hm hG hJ hA hη hl Λ₂ 𝒬₂ ix₂ c₂ Pk₂ hD hG₂ hκ hix hcp hc n X Y hY)
    (hW L m l q h U Λ 𝒬 Jl S ix O A 𝒢 σ J η c Pk P jp hm hG hJ hA hη hl Λ₂ 𝒬₂ ix₂ c₂ Pk₂ hD hG₂ hκ hix hcp hc n X Y hY) x₂ x hv hx
theorem trDn_of (hIn : TrIn) (hQ : TraceRelations.TrGenQ) (hC : TraceRelations.TrGenC) (hW : TraceRelations.WeylOperatorsCommuteTrace) : TrDn :=
  trDn_holds hIn (trKer_holds hIn hQ hC) hW
end TraceRepresentativeProperties
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq)
open NormFunctor (LvJ IsHyperspecialOutsideLevel MaximalCompactAtQ IwahoriPowerSubgroupPi GQ IwQ)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace IwahoriTrace
open T
section
variable {L : Fld} [NumberField L] {l q : ℕ} {U : Ultrafilter ℕ}
def IsRepI (Λ₂ : AuxiliaryLocalData L l (q + q) U) (m n : ℕ) (Y : Finset (GQ (Λ₂.w n) m)) : Prop :=
  (∀ y ∈ Y, y ∈ IwQ (Λ₂.w n) m ∧ ∀ i, y (Fin.castAdd q i) = 1) ∧
  ∀ k ∈ IwQ (Λ₂.w n) m, (∀ i, k (Fin.castAdd q i) = 1) → ∃! y, y ∈ Y ∧ y⁻¹ * k ∈ IwahoriPowerSubgroupPi (Λ₂.w n) m (l ^ n)
end
def WeylIwahoriTraceOfNormLift : Prop := ForallGLData fun L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp => ∀ (Λ₂ : AuxiliaryLocalData L l (q + q) U)
  (𝒬₂ : GlobalLevelData Λ₂ m (GLa L m)) ix₂ (c₂ : ℕ → PlaceRankIndex (q + q) m → Fin h → LaurentRingAtQ O (q + q) m) (Pk₂ : CochainPackage 𝒬₂ J (GLq L m) (AdelicGLBiSet L m) η c₂) (hD : IsDbl Λ Λ₂),
  GeneralLinearGlobalData 𝒬₂ Jl ix₂ → (∀ n, Λ.κ n = 0 ∨ (l : A) ^ n ∈ J ^ Λ.κ n) → (∀ n j, ∃ i, ix n i = ix₂ n j) →
  (∀ n i, (∀ k ≤ m, 0 < k → ∃ j, ix n j = (cP (Λ.w n i), k, true)) ∧ ∃ j, ix n j = (cP (Λ.w n i), m, false)) →
  (∀ n i b a, c₂ n (Fin.castAdd q i, b) a = extendLaurent (c n (i, b) a) ∧ c₂ n (Fin.natAdd q i, b) a = 0) →
  ∀ n, ∃ Y', IsRepI Λ₂ m n Y' ∧ ∀ X Y, TraceMapCharacterisation.IsRep Λ₂ m n Y → ∀ x x₂, TracePreservingOperators.Rel hD Pk Pk₂ n X Y x x₂ → ∃ y₂ x',
    eliminationClass Pk₂.hE n X y₂ = ∑ w, Pk₂.s n w X (eliminationClass Pk₂.hE n X x₂) ∧ eliminationClass Pk.hE n X x' = ∑ w, Pk.s n w X (eliminationClass Pk.hE n X x) ∧
    TracePreservingOperators.Rel hD Pk Pk₂ n X Y' x' y₂
def IwahoriTraceClassInjective : Prop := ForallGLData fun L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp => ∀ (Λ₂ : AuxiliaryLocalData L l (q + q) U)
  (𝒬₂ : GlobalLevelData Λ₂ m (GLa L m)) ix₂ (c₂ : ℕ → PlaceRankIndex (q + q) m → Fin h → LaurentRingAtQ O (q + q) m) (Pk₂ : CochainPackage 𝒬₂ J (GLq L m) (AdelicGLBiSet L m) η c₂) (hD : IsDbl Λ Λ₂),
  GeneralLinearGlobalData 𝒬₂ Jl ix₂ → (∀ n, Λ.κ n = 0 ∨ (l : A) ^ n ∈ J ^ Λ.κ n) → (∀ n j, ∃ i, ix n i = ix₂ n j) →
  (∀ n i, (∀ k ≤ m, 0 < k → ∃ j, ix n j = (cP (Λ.w n i), k, true)) ∧ ∃ j, ix n j = (cP (Λ.w n i), m, false)) →
  (∀ n i b a, c₂ n (Fin.castAdd q i, b) a = extendLaurent (c n (i, b) a) ∧ c₂ n (Fin.natAdd q i, b) a = 0) →
  ∀ n X Y', IsRepI Λ₂ m n Y' → ∀ y₂ x', TracePreservingOperators.Rel hD Pk Pk₂ n X Y' x' y₂ → eliminationClass Pk.hE n X x' = 0 → eliminationClass Pk₂.hE n X y₂ = 0
theorem asm (hW : WeylIwahoriTraceOfNormLift) (hI : IwahoriTraceClassInjective) : TraceRepresentativeProperties.TrUp := by
  intro L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp hm hG hJ hA hη hl Λ₂ 𝒬₂ ix₂ c₂ Pk₂ hD hG₂ hκ hix hcp hc
    n X Y hY x x₂ hN hx
  obtain ⟨Y', hY', hW'⟩ := hW L m l q h U Λ 𝒬 Jl S ix O A 𝒢 σ J η c Pk P jp hm hG hJ hA hη hl Λ₂ 𝒬₂ ix₂ c₂ Pk₂
    hD hG₂ hκ hix hcp hc n
  obtain ⟨y₂, x', h₁, h₂, h₃⟩ := hW' X Y hY x x₂ hx
  rw [hN] at h₂
  rw [← h₁]
  exact hI L m l q h U Λ 𝒬 Jl S ix O A 𝒢 σ J η c Pk P jp hm hG hJ hA hη hl Λ₂ 𝒬₂ ix₂ c₂ Pk₂
    hD hG₂ hκ hix hcp hc n X Y' hY' y₂ x' h₃ h₂
section
variable {L : Fld} [NumberField L] [IsCMField L] {m l q h : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U} {Λ₂ : AuxiliaryLocalData L l (q + q) U}
  {𝒬 : GlobalLevelData Λ m (GLa L m)} {𝒬₂ : GlobalLevelData Λ₂ m (GLa L m)} {O A : Type} [CommRing O] [CommRing A] [Algebra O A] {J : Ideal A}
  {η : Fin h → A} {c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m} {c₂ : ℕ → PlaceRankIndex (q + q) m → Fin h → LaurentRingAtQ O (q + q) m}
def PreservesIwahoriTraceRelation (hD : IsDbl Λ Λ₂) (Pk : CochainPackage 𝒬 J (GLq L m) (AdelicGLBiSet L m) η c) (Pk₂ : CochainPackage 𝒬₂ J (GLq L m) (AdelicGLBiSet L m) η c₂) (n : ℕ)
    (a : 𝒬.R J n) (a' : 𝒬₂.R J n) : Prop :=
  ∀ X Y, IsRepI Λ₂ m n Y → ∀ x x₂, TracePreservingOperators.Rel hD Pk Pk₂ n X Y x x₂ → TracePreservingOperators.Rel hD Pk Pk₂ n X Y (a • x) (a' • x₂)
end
def IwahoriTraceSurjective : Prop := ForallGLData fun L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp => ∀ (Λ₂ : AuxiliaryLocalData L l (q + q) U)
  (𝒬₂ : GlobalLevelData Λ₂ m (GLa L m)) ix₂ (c₂ : ℕ → PlaceRankIndex (q + q) m → Fin h → LaurentRingAtQ O (q + q) m) (Pk₂ : CochainPackage 𝒬₂ J (GLq L m) (AdelicGLBiSet L m) η c₂) (hD : IsDbl Λ Λ₂),
  GeneralLinearGlobalData 𝒬₂ Jl ix₂ → (∀ n, Λ.κ n = 0 ∨ (l : A) ^ n ∈ J ^ Λ.κ n) → (∀ n j, ∃ i, ix n i = ix₂ n j) →
  (∀ n i, (∀ k ≤ m, 0 < k → ∃ j, ix n j = (cP (Λ.w n i), k, true)) ∧ ∃ j, ix n j = (cP (Λ.w n i), m, false)) →
  (∀ n i b a, c₂ n (Fin.castAdd q i, b) a = extendLaurent (c n (i, b) a) ∧ c₂ n (Fin.natAdd q i, b) a = 0) →
  ∀ n X Y, IsRepI Λ₂ m n Y → ∀ x, ∃ x₂, TracePreservingOperators.Rel hD Pk Pk₂ n X Y x x₂
def IwahoriTraceKernelSpan : Prop := ForallGLData fun L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp => ∀ (Λ₂ : AuxiliaryLocalData L l (q + q) U)
  (𝒬₂ : GlobalLevelData Λ₂ m (GLa L m)) ix₂ (c₂ : ℕ → PlaceRankIndex (q + q) m → Fin h → LaurentRingAtQ O (q + q) m) (Pk₂ : CochainPackage 𝒬₂ J (GLq L m) (AdelicGLBiSet L m) η c₂) (hD : IsDbl Λ Λ₂),
  GeneralLinearGlobalData 𝒬₂ Jl ix₂ → (∀ n, Λ.κ n = 0 ∨ (l : A) ^ n ∈ J ^ Λ.κ n) → (∀ n j, ∃ i, ix n i = ix₂ n j) →
  (∀ n i, (∀ k ≤ m, 0 < k → ∃ j, ix n j = (cP (Λ.w n i), k, true)) ∧ ∃ j, ix n j = (cP (Λ.w n i), m, false)) →
  (∀ n i b a, c₂ n (Fin.castAdd q i, b) a = extendLaurent (c n (i, b) a) ∧ c₂ n (Fin.natAdd q i, b) a = 0) →
  ∀ n X Y, IsRepI Λ₂ m n Y → ∀ x₂, TracePreservingOperators.Rel hD Pk Pk₂ n X Y 0 x₂ →
    x₂ ∈ (Ideal.span (Set.range fun z : PlaceRankIndex q m => ((𝒬₂.δ J n (Fin.natAdd q z.1, z.2) : (𝒬₂.R J n)ˣ) : 𝒬₂.R J n) - 1) • ⊤ :
      Submodule (𝒬₂.R J n) ((Pk₂.𝒞.F n).obj X).V)
def RelationsCommuteWithIwahoriTrace : Prop := ForallGLData fun L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp => ∀ (Λ₂ : AuxiliaryLocalData L l (q + q) U)
  (𝒬₂ : GlobalLevelData Λ₂ m (GLa L m)) ix₂ (c₂ : ℕ → PlaceRankIndex (q + q) m → Fin h → LaurentRingAtQ O (q + q) m) (Pk₂ : CochainPackage 𝒬₂ J (GLq L m) (AdelicGLBiSet L m) η c₂) (hD : IsDbl Λ Λ₂),
  GeneralLinearGlobalData 𝒬₂ Jl ix₂ → (∀ n, Λ.κ n = 0 ∨ (l : A) ^ n ∈ J ^ Λ.κ n) → (∀ n j, ∃ i, ix n i = ix₂ n j) →
  (∀ n i, (∀ k ≤ m, 0 < k → ∃ j, ix n j = (cP (Λ.w n i), k, true)) ∧ ∃ j, ix n j = (cP (Λ.w n i), m, false)) →
  (∀ n i b a, c₂ n (Fin.castAdd q i, b) a = extendLaurent (c n (i, b) a) ∧ c₂ n (Fin.natAdd q i, b) a = 0) →
  ∀ n (z : PlaceRankIndex q m), PreservesIwahoriTraceRelation hD Pk Pk₂ n ((𝒬.δ J n z : 𝒬.R J n) - 1 - 𝒬.P J η c n z)
    ((𝒬₂.δ J n (Fin.castAdd q z.1, z.2) : 𝒬₂.R J n) - 1 - 𝒬₂.P J η c₂ n (Fin.castAdd q z.1, z.2))
end IwahoriTrace
end Classicality
end
end

import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TraceRelations.TraceSurjective
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriHecke.BruhatDecomposition
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.PatchedPoints.Annihilation
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.TraceWeylLift
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.QuotientMaps
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.TraceCharacterisation
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.UProductsTraceRelation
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
def IwahoriTraceRelationsExist : Prop := ForallGLData fun L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp => ∀ (Λ₂ : AuxiliaryLocalData L l (q + q) U)
  (𝒬₂ : GlobalLevelData Λ₂ m (GLa L m)) ix₂ (c₂ : ℕ → PlaceRankIndex (q + q) m → Fin h → LaurentRingAtQ O (q + q) m) (Pk₂ : CochainPackage 𝒬₂ J (GLq L m) (AdelicGLBiSet L m) η c₂) (hD : IsDbl Λ Λ₂),
  GeneralLinearGlobalData 𝒬₂ Jl ix₂ → (∀ n, Λ.κ n = 0 ∨ (l : A) ^ n ∈ J ^ Λ.κ n) → (∀ n j, ∃ i, ix n i = ix₂ n j) →
  (∀ n i, (∀ k ≤ m, 0 < k → ∃ j, ix n j = (cP (Λ.w n i), k, true)) ∧ ∃ j, ix n j = (cP (Λ.w n i), m, false)) →
  (∀ n i b a, c₂ n (Fin.castAdd q i, b) a = extendLaurent (c n (i, b) a) ∧ c₂ n (Fin.natAdd q i, b) a = 0) →
  ∀ n (z : PlaceRankIndex q m) X Y, IwahoriTrace.IsRepI Λ₂ m n Y → ∀ x, ∃ x₂, TracePreservingOperators.Rel hD Pk Pk₂ n X Y
    (((𝒬.δ J n z : 𝒬.R J n) - 1 - 𝒬.P J η c n z) • x)
    (((𝒬₂.δ J n (Fin.castAdd q z.1, z.2) : 𝒬₂.R J n) - 1 - 𝒬₂.P J η c₂ n (Fin.castAdd q z.1, z.2)) • x₂)
end IwahoriTrace
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq)
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace IwahoriClassInjectivity
open T
section
variable {F : Type} [Field F] [NumberField F] {A Γ Z ℋ : Type} [CommRing A] [Group Γ] [Group ℋ]
  [MulAction ℋ Z] [MulAction Γ Z] {l q m : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {𝒬 : GlobalLevelData Λ m ℋ} {J : Ideal A}
  {𝒞 ℰ : PrimeToPFunctor A Γ U (𝒬.R J)} {M : ℕ → ℕ} {P : ∀ n, PlaceRankIndex q m → 𝒬.R J n}

theorem cls_zero (h : IsElim 𝒞 ℰ M (𝒬.δ J) P) (n : ℕ) (X : ModuleCat.{0} A) (x : ((𝒞.F n).obj X).V) :
    eliminationClass h n X x = 0 ↔ x ∈ (NormFunctor.diamondEliminationIdeal (𝒬.δ J n) (P n) • ⊤ : Submodule (𝒬.R J n) ((𝒞.F n).obj X).V) := by
  have key : ∀ (G : ModuleCat.{0} A ⥤ Rep.{0} (𝒬.R J n) Γ) (hG : G = 𝒞.F n ⋙ idealQuotientRepFunctor (NormFunctor.diamondEliminationIdeal (𝒬.δ J n) (P n)))
      (hT : (((𝒞.F n).obj X).V ⧸ (NormFunctor.diamondEliminationIdeal (𝒬.δ J n) (P n) • ⊤ : Submodule (𝒬.R J n) ((𝒞.F n).obj X).V)) = (G.obj X).V),
      cast hT (Submodule.Quotient.mk x) = 0 ↔ x ∈ (NormFunctor.diamondEliminationIdeal (𝒬.δ J n) (P n) • ⊤ : Submodule (𝒬.R J n) ((𝒞.F n).obj X).V) := by
    rintro G rfl hT
    exact Submodule.Quotient.mk_eq_zero _
  exact key _ (h.F n) _
end
section
variable {L : Fld} [NumberField L] [IsCMField L] {m l q h : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U} {Λ₂ : AuxiliaryLocalData L l (q + q) U}
  {𝒬 : GlobalLevelData Λ m (GLa L m)} {𝒬₂ : GlobalLevelData Λ₂ m (GLa L m)} {O A : Type} [CommRing O] [CommRing A] [Algebra O A] {J : Ideal A}
  {η : Fin h → A} {c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m} {c₂ : ℕ → PlaceRankIndex (q + q) m → Fin h → LaurentRingAtQ O (q + q) m}
  (hD : IsDbl Λ Λ₂) (Pk : CochainPackage 𝒬 J (GLq L m) (AdelicGLBiSet L m) η c) (Pk₂ : CochainPackage 𝒬₂ J (GLq L m) (AdelicGLBiSet L m) η c₂)

theorem cast_sub (X : ModuleCat.{0} A) : ∀ (k k' : ℕ) (e : k = k') (a b : (moduleReductionFunctor (J ^ k)).obj X),
    cast (congrArg (fun k => ((moduleReductionFunctor (J ^ k)).obj X : Type)) e) (a - b) =
      cast (congrArg (fun k => ((moduleReductionFunctor (J ^ k)).obj X : Type)) e) a - cast (congrArg (fun k => ((moduleReductionFunctor (J ^ k)).obj X : Type)) e) b := by
  rintro k _ rfl a b; rfl
theorem coeffReductionMap_map_sub (n : ℕ) (X : ModuleCat.{0} A) (a b : CoefficientReduction Λ₂ J n X) :
    TraceMapCharacterisation.xc hD J n X (a - b) = TraceMapCharacterisation.xc hD J n X a - TraceMapCharacterisation.xc hD J n X b := by
  unfold TraceMapCharacterisation.xc; exact cast_sub X _ _ (congrFun hD.κ n) a b
theorem rel_sub {n : ℕ} {X : ModuleCat.{0} A} {Y} {x x' x₂ x₂'} (h₁ : TracePreservingOperators.Rel hD Pk Pk₂ n X Y x x₂)
    (h₂ : TracePreservingOperators.Rel hD Pk Pk₂ n X Y x' x₂') : TracePreservingOperators.Rel hD Pk Pk₂ n X Y (x - x') (x₂ - x₂') := by
  intro z
  rw [map_sub, Pi.sub_apply, h₁ z, h₂ z, ← coeffReductionMap_map_sub]
  congr 1
  unfold TraceMapCharacterisation.trZ
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [map_sub, Pi.sub_apply]
end

theorem trIwKer (hO : IwahoriTrace.IwahoriTraceSurjective) (hK : IwahoriTrace.IwahoriTraceKernelSpan) (hN : IwahoriTrace.RelationsCommuteWithIwahoriTrace) : IwahoriTrace.IwahoriTraceClassInjective := by
  intro L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp hm hG hJ hA hη hl Λ₂ 𝒬₂ ix₂ c₂ Pk₂ hD hG₂ hκ hix hcp hc
    n X Y' hY' y₂ x' hR h0
  have onto := hO L m l q h U Λ 𝒬 Jl S ix O A 𝒢 σ J η c Pk P jp hm hG hJ hA hη hl Λ₂ 𝒬₂ ix₂ c₂ Pk₂ hD hG₂ hκ hix hcp hc n X Y' hY'
  have ker := hK L m l q h U Λ 𝒬 Jl S ix O A 𝒢 σ J η c Pk P jp hm hG hJ hA hη hl Λ₂ 𝒬₂ ix₂ c₂ Pk₂ hD hG₂ hκ hix hcp hc n X Y' hY'
  have gen := fun z => hN L m l q h U Λ 𝒬 Jl S ix O A 𝒢 σ J η c Pk P jp hm hG hJ hA hη hl Λ₂ 𝒬₂ ix₂ c₂ Pk₂ hD hG₂ hκ hix hcp hc n z X Y' hY'
  have hP0 : ∀ z : PlaceRankIndex q m, 𝒬₂.P J η c₂ n (Fin.natAdd q z.1, z.2) = 0 := by
    intro z
    unfold GlobalLevelData.P
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [(hc n z.1 z.2 a).2, map_zero, mul_zero]
  have K0 : ∀ y, TracePreservingOperators.Rel hD Pk Pk₂ n X Y' 0 y →
      y ∈ (NormFunctor.diamondEliminationIdeal (𝒬₂.δ J n) (𝒬₂.P J η c₂ n) • ⊤ : Submodule (𝒬₂.R J n) ((Pk₂.𝒞.F n).obj X).V) := by
    intro y hy
    refine Submodule.smul_mono_left ?_ (ker y hy)
    refine Ideal.span_le.2 ?_
    rintro _ ⟨z, rfl⟩
    refine Ideal.subset_span ⟨(Fin.natAdd q z.1, z.2), ?_⟩
    simp only [hP0 z, sub_zero]
  have padd : ∀ u v, (∀ y, TracePreservingOperators.Rel hD Pk Pk₂ n X Y' u y →
        y ∈ (NormFunctor.diamondEliminationIdeal (𝒬₂.δ J n) (𝒬₂.P J η c₂ n) • ⊤ : Submodule (𝒬₂.R J n) ((Pk₂.𝒞.F n).obj X).V)) →
      (∀ y, TracePreservingOperators.Rel hD Pk Pk₂ n X Y' v y →
        y ∈ (NormFunctor.diamondEliminationIdeal (𝒬₂.δ J n) (𝒬₂.P J η c₂ n) • ⊤ : Submodule (𝒬₂.R J n) ((Pk₂.𝒞.F n).obj X).V)) →
      ∀ y, TracePreservingOperators.Rel hD Pk Pk₂ n X Y' (u + v) y →
        y ∈ (NormFunctor.diamondEliminationIdeal (𝒬₂.δ J n) (𝒬₂.P J η c₂ n) • ⊤ : Submodule (𝒬₂.R J n) ((Pk₂.𝒞.F n).obj X).V) := by
    intro u v hu hv y hy
    obtain ⟨b, hb⟩ := onto u
    have h1 := rel_sub hD Pk Pk₂ hy hb
    have e1 : u + v - u = v := by abel
    rw [e1] at h1
    have e2 : y = b + (y - b) := by abel
    rw [e2]
    exact Submodule.add_mem _ (hu b hb) (hv _ h1)
  have pgen : ∀ (z : PlaceRankIndex q m) a y, TracePreservingOperators.Rel hD Pk Pk₂ n X Y' (((𝒬.δ J n z : 𝒬.R J n) - 1 - 𝒬.P J η c n z) • a) y →
      y ∈ (NormFunctor.diamondEliminationIdeal (𝒬₂.δ J n) (𝒬₂.P J η c₂ n) • ⊤ : Submodule (𝒬₂.R J n) ((Pk₂.𝒞.F n).obj X).V) := by
    intro z a y hy
    obtain ⟨b, hb⟩ := onto a
    have hg := gen z a b hb
    have h1 := rel_sub hD Pk Pk₂ hy hg
    rw [sub_self] at h1
    have hm : ((𝒬₂.δ J n (Fin.castAdd q z.1, z.2) : 𝒬₂.R J n) - 1 - 𝒬₂.P J η c₂ n (Fin.castAdd q z.1, z.2)) • b ∈
        (NormFunctor.diamondEliminationIdeal (𝒬₂.δ J n) (𝒬₂.P J η c₂ n) • ⊤ : Submodule (𝒬₂.R J n) ((Pk₂.𝒞.F n).obj X).V) :=
      Submodule.smul_mem_smul (Ideal.subset_span ⟨(Fin.castAdd q z.1, z.2), rfl⟩) Submodule.mem_top
    have e2 : y = ((𝒬₂.δ J n (Fin.castAdd q z.1, z.2) : 𝒬₂.R J n) - 1 - 𝒬₂.P J η c₂ n (Fin.castAdd q z.1, z.2)) • b +
        (y - ((𝒬₂.δ J n (Fin.castAdd q z.1, z.2) : 𝒬₂.R J n) - 1 - 𝒬₂.P J η c₂ n (Fin.castAdd q z.1, z.2)) • b) := by abel
    rw [e2]
    exact Submodule.add_mem _ hm (K0 _ h1)
  have hx' := (cls_zero Pk.hE n X x').1 h0
  refine (cls_zero Pk₂.hE n X y₂).2 ?_
  refine Submodule.smul_induction_on (p := fun x => ∀ y, TracePreservingOperators.Rel hD Pk Pk₂ n X Y' x y →
      y ∈ (NormFunctor.diamondEliminationIdeal (𝒬₂.δ J n) (𝒬₂.P J η c₂ n) • ⊤ : Submodule (𝒬₂.R J n) ((Pk₂.𝒞.F n).obj X).V)) hx' ?_ padd y₂ hR
  intro r hr a _
  refine Submodule.span_induction (p := fun r _ => ∀ a, ∀ y, TracePreservingOperators.Rel hD Pk Pk₂ n X Y' (r • a) y →
      y ∈ (NormFunctor.diamondEliminationIdeal (𝒬₂.δ J n) (𝒬₂.P J η c₂ n) • ⊤ : Submodule (𝒬₂.R J n) ((Pk₂.𝒞.F n).obj X).V)) ?_ ?_ ?_ ?_ hr a
  · rintro _ ⟨z, rfl⟩ a
    exact pgen z a
  · intro a y hy
    rw [zero_smul] at hy
    exact K0 y hy
  · intro r s _ _ hr hs a y hy
    rw [add_smul] at hy
    exact padd _ _ (hr a) (hs a) y hy
  · intro c r _ hr a y hy
    rw [smul_eq_mul, mul_comm, mul_smul] at hy
    exact hr (c • a) y hy
theorem iwahoriTraceClassInjective_of_relationsExist (hO : IwahoriTrace.IwahoriTraceSurjective) (hK : IwahoriTrace.IwahoriTraceKernelSpan) (hN : IwahoriTrace.IwahoriTraceRelationsExist) : IwahoriTrace.IwahoriTraceClassInjective := by
  intro L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp hm hG hJ hA hη hl Λ₂ 𝒬₂ ix₂ c₂ Pk₂ hD hG₂ hκ hix hcp hc
    n X Y' hY' y₂ x' hR h0
  have onto := hO L m l q h U Λ 𝒬 Jl S ix O A 𝒢 σ J η c Pk P jp hm hG hJ hA hη hl Λ₂ 𝒬₂ ix₂ c₂ Pk₂ hD hG₂ hκ hix hcp hc n X Y' hY'
  have ker := hK L m l q h U Λ 𝒬 Jl S ix O A 𝒢 σ J η c Pk P jp hm hG hJ hA hη hl Λ₂ 𝒬₂ ix₂ c₂ Pk₂ hD hG₂ hκ hix hcp hc n X Y' hY'
  have gen := fun z => hN L m l q h U Λ 𝒬 Jl S ix O A 𝒢 σ J η c Pk P jp hm hG hJ hA hη hl Λ₂ 𝒬₂ ix₂ c₂ Pk₂ hD hG₂ hκ hix hcp hc n z X Y' hY'
  have hP0 : ∀ z : PlaceRankIndex q m, 𝒬₂.P J η c₂ n (Fin.natAdd q z.1, z.2) = 0 := by
    intro z
    unfold GlobalLevelData.P
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [(hc n z.1 z.2 a).2, map_zero, mul_zero]
  have K0 : ∀ y, TracePreservingOperators.Rel hD Pk Pk₂ n X Y' 0 y →
      y ∈ (NormFunctor.diamondEliminationIdeal (𝒬₂.δ J n) (𝒬₂.P J η c₂ n) • ⊤ : Submodule (𝒬₂.R J n) ((Pk₂.𝒞.F n).obj X).V) := by
    intro y hy
    refine Submodule.smul_mono_left ?_ (ker y hy)
    refine Ideal.span_le.2 ?_
    rintro _ ⟨z, rfl⟩
    refine Ideal.subset_span ⟨(Fin.natAdd q z.1, z.2), ?_⟩
    simp only [hP0 z, sub_zero]
  have padd : ∀ u v, (∀ y, TracePreservingOperators.Rel hD Pk Pk₂ n X Y' u y →
        y ∈ (NormFunctor.diamondEliminationIdeal (𝒬₂.δ J n) (𝒬₂.P J η c₂ n) • ⊤ : Submodule (𝒬₂.R J n) ((Pk₂.𝒞.F n).obj X).V)) →
      (∀ y, TracePreservingOperators.Rel hD Pk Pk₂ n X Y' v y →
        y ∈ (NormFunctor.diamondEliminationIdeal (𝒬₂.δ J n) (𝒬₂.P J η c₂ n) • ⊤ : Submodule (𝒬₂.R J n) ((Pk₂.𝒞.F n).obj X).V)) →
      ∀ y, TracePreservingOperators.Rel hD Pk Pk₂ n X Y' (u + v) y →
        y ∈ (NormFunctor.diamondEliminationIdeal (𝒬₂.δ J n) (𝒬₂.P J η c₂ n) • ⊤ : Submodule (𝒬₂.R J n) ((Pk₂.𝒞.F n).obj X).V) := by
    intro u v hu hv y hy
    obtain ⟨b, hb⟩ := onto u
    have h1 := rel_sub hD Pk Pk₂ hy hb
    have e1 : u + v - u = v := by abel
    rw [e1] at h1
    have e2 : y = b + (y - b) := by abel
    rw [e2]
    exact Submodule.add_mem _ (hu b hb) (hv _ h1)
  have pgen : ∀ (z : PlaceRankIndex q m) a y, TracePreservingOperators.Rel hD Pk Pk₂ n X Y' (((𝒬.δ J n z : 𝒬.R J n) - 1 - 𝒬.P J η c n z) • a) y →
      y ∈ (NormFunctor.diamondEliminationIdeal (𝒬₂.δ J n) (𝒬₂.P J η c₂ n) • ⊤ : Submodule (𝒬₂.R J n) ((Pk₂.𝒞.F n).obj X).V) := by
    intro z a y hy
    obtain ⟨b, hg⟩ := gen z a
    have h1 := rel_sub hD Pk Pk₂ hy hg
    rw [sub_self] at h1
    have hm : ((𝒬₂.δ J n (Fin.castAdd q z.1, z.2) : 𝒬₂.R J n) - 1 - 𝒬₂.P J η c₂ n (Fin.castAdd q z.1, z.2)) • b ∈
        (NormFunctor.diamondEliminationIdeal (𝒬₂.δ J n) (𝒬₂.P J η c₂ n) • ⊤ : Submodule (𝒬₂.R J n) ((Pk₂.𝒞.F n).obj X).V) :=
      Submodule.smul_mem_smul (Ideal.subset_span ⟨(Fin.castAdd q z.1, z.2), rfl⟩) Submodule.mem_top
    have e2 : y = ((𝒬₂.δ J n (Fin.castAdd q z.1, z.2) : 𝒬₂.R J n) - 1 - 𝒬₂.P J η c₂ n (Fin.castAdd q z.1, z.2)) • b +
        (y - ((𝒬₂.δ J n (Fin.castAdd q z.1, z.2) : 𝒬₂.R J n) - 1 - 𝒬₂.P J η c₂ n (Fin.castAdd q z.1, z.2)) • b) := by abel
    rw [e2]
    exact Submodule.add_mem _ hm (K0 _ h1)
  have hx' := (cls_zero Pk.hE n X x').1 h0
  refine (cls_zero Pk₂.hE n X y₂).2 ?_
  refine Submodule.smul_induction_on (p := fun x => ∀ y, TracePreservingOperators.Rel hD Pk Pk₂ n X Y' x y →
      y ∈ (NormFunctor.diamondEliminationIdeal (𝒬₂.δ J n) (𝒬₂.P J η c₂ n) • ⊤ : Submodule (𝒬₂.R J n) ((Pk₂.𝒞.F n).obj X).V)) hx' ?_ padd y₂ hR
  intro r hr a _
  refine Submodule.span_induction (p := fun r _ => ∀ a, ∀ y, TracePreservingOperators.Rel hD Pk Pk₂ n X Y' (r • a) y →
      y ∈ (NormFunctor.diamondEliminationIdeal (𝒬₂.δ J n) (𝒬₂.P J η c₂ n) • ⊤ : Submodule (𝒬₂.R J n) ((Pk₂.𝒞.F n).obj X).V)) ?_ ?_ ?_ ?_ hr a
  · rintro _ ⟨z, rfl⟩ a
    exact pgen z a
  · intro a y hy
    rw [zero_smul] at hy
    exact K0 y hy
  · intro r s _ _ hr hs a y hy
    rw [add_smul] at hy
    exact padd _ _ (hr a) (hs a) y hy
  · intro c r _ hr a y hy
    rw [smul_eq_mul, mul_comm, mul_smul] at hy
    exact hr (c • a) y hy
end IwahoriClassInjectivity
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq localComponentGL)
open NormFunctor (LvJ IsHyperspecialOutsideLevel MaximalCompactAtQ IwahoriPowerSubgroupPi GQ IwQ)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace IwahoriTraceOnto
open T LevelGroupRepresentatives
theorem iwOnto : IwahoriTrace.IwahoriTraceSurjective := by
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
  have hle0 : (𝒬₂.D n).lev (IwahoriPowerSubgroupPi (Λ₂.w n) m (l ^ n)) ≤ (𝒬.D n).lev (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)) := by
    intro g hg
    rw [mem_lev] at hg ⊢
    exact ⟨hK ▸ hg.1, fun i => (tQ g i).2 (hg.2 _)⟩
  let G' : Subgroup (GLa L m) := (𝒬.D n).lev (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)) ⊓ (IwQ (Λ₂.w n) m).comap (𝒬₂.D n).p
  have hle : (𝒬₂.D n).lev (IwahoriPowerSubgroupPi (Λ₂.w n) m (l ^ n)) ≤ G' := fun g hg =>
    Subgroup.mem_inf.2 ⟨hle0 hg, Subgroup.mem_comap.2 (NormFunctor.PermutationDoubleCosets.iwahoriPowerSubgroupPi_le_iwahoriPi _
      (show g ∈ 𝒬₂.K ⊓ (IwahoriPowerSubgroupPi (Λ₂.w n) m (l ^ n)).comap (𝒬₂.D n).p from hg).2)⟩
  have hjy : ∀ y ∈ Y, (𝒬₂.D n).j y ∈ G' := by
    intro y hy
    refine Subgroup.mem_inf.2 ⟨?_, ?_⟩
    · rw [mem_lev]
      refine ⟨hK ▸ (𝒬₂.D n).jK y (NormFunctor.PermutationDoubleCosets.iwahoriPi_le_maximalCompactAtQ (hY.1 y hy).1), fun i => (tQ _ i).2 ?_⟩
      rw [(𝒬₂.D n).pj, (hY.1 y hy).2 i]
      exact one_mem _
    · rw [Subgroup.mem_comap, (𝒬₂.D n).pj]
      exact (hY.1 y hy).1
  have hrep : ∀ g ∈ G', ∃! y, y ∈ Y ∧ g * (𝒬₂.D n).j y ∈ (𝒬₂.D n).lev (IwahoriPowerSubgroupPi (Λ₂.w n) m (l ^ n)) := by
    intro g hg
    have hgG := (Subgroup.mem_inf.1 hg).1
    have hgI : (𝒬₂.D n).p g⁻¹ ∈ IwQ (Λ₂.w n) m := Subgroup.mem_comap.1 (Subgroup.mem_inf.1 (G'.inv_mem hg)).2
    have hg' := (mem_lev _ _ _).1 hgG
    let k : GQ (Λ₂.w n) m := fun i => if i.val < q then 1 else (𝒬₂.D n).p g⁻¹ i
    have hk : k ∈ IwQ (Λ₂.w n) m := by
      rw [Subgroup.mem_pi]; intro i _
      by_cases hi : i.val < q
      · simp only [k, if_pos hi]; exact one_mem _
      · simp only [k, if_neg hi]
        exact (Subgroup.mem_pi _).1 hgI i (Set.mem_univ _)
    have hk1 : ∀ i, k (Fin.castAdd q i) = 1 := fun i => by simp [k]
    have hiff : ∀ y ∈ Y, (g * (𝒬₂.D n).j y ∈ (𝒬₂.D n).lev (IwahoriPowerSubgroupPi (Λ₂.w n) m (l ^ n)) ↔
        y⁻¹ * k ∈ IwahoriPowerSubgroupPi (Λ₂.w n) m (l ^ n)) := by
      intro y hy
      have hKm : g * (𝒬₂.D n).j y ∈ 𝒬₂.K := by
        exact (eK _).2 (𝒬.K.mul_mem hg'.1 ((eK _).1 ((𝒬₂.D n).jK y (NormFunctor.PermutationDoubleCosets.iwahoriPi_le_maximalCompactAtQ (hY.1 y hy).1))))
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
    (fun k hk z => by simp only [hfe k (Subgroup.mem_inf.1 hk).1 z])
  obtain ⟨x₂, hx₂⟩ := (Pk₂.hC.rng n X f₂).2 hf₂
  refine ⟨x₂, fun z => ?_⟩
  simp only [TraceMapCharacterisation.trZ, hx₂, ← htr z]
  simp [TraceMapCharacterisation.xc, cb]
end IwahoriTraceOnto
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq localComponentGL)
open NormFunctor (LvJ IsHyperspecialOutsideLevel MaximalCompactAtQ IwahoriPowerSubgroupPi GQ IwQ diamondElementPi)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace IwahoriTraceKernel
open T LevelGroupRepresentatives

theorem cast_zero {A : Type} [CommRing A] {J : Ideal A} (X : ModuleCat.{0} A) : ∀ (k k' : ℕ) (e : k = k') (a : (moduleReductionFunctor (J ^ k)).obj X),
    cast (congrArg (fun k => ((moduleReductionFunctor (J ^ k)).obj X : Type)) e) a = 0 → a = 0 := by
  rintro k _ rfl a h; exact h

theorem iwKer : IwahoriTrace.IwahoriTraceKernelSpan := by
  intro L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp hm hG hJ hA hη hl Λ₂ 𝒬₂ ix₂ c₂ Pk₂ hD hG₂ hκ hix hcp hc
    n X Y hY x₂ hR
  have hK : 𝒬₂.K = 𝒬.K := hG₂.K.trans hG.K.symm
  have eK : ∀ u, u ∈ 𝒬₂.K ↔ u ∈ 𝒬.K := fun u => by rw [hK]
  have tQ : ∀ (g : GLa L m) (i : Fin q), (𝒬.D n).p g i ∈ NormFunctor.IwahoriPowerSubgroup (Λ.w n i) m (l ^ n) ↔
      (𝒬₂.D n).p g (Fin.castAdd q i) ∈ NormFunctor.IwahoriPowerSubgroup (Λ₂.w n (Fin.castAdd q i)) m (l ^ n) := by
    intro g i
    obtain ⟨hw, -⟩ := hD.fst n i
    rw [hG.proj, hG₂.proj]
    exact ⟨transport_component_of_eq (β := fun w => TameTaylorWilesSystems.Gv w m) (fun w x => x ∈ NormFunctor.IwahoriPowerSubgroup w m (l ^ n)) (fun w => localComponentGL w g) hw.symm,
      transport_component_of_eq (β := fun w => TameTaylorWilesSystems.Gv w m) (fun w x => x ∈ NormFunctor.IwahoriPowerSubgroup w m (l ^ n)) (fun w => localComponentGL w g) hw⟩
  have hle0 : (𝒬₂.D n).lev (IwahoriPowerSubgroupPi (Λ₂.w n) m (l ^ n)) ≤ (𝒬.D n).lev (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)) := by
    intro g hg
    rw [mem_lev] at hg ⊢
    exact ⟨hK ▸ hg.1, fun i => (tQ g i).2 (hg.2 _)⟩
  let G' : Subgroup (GLa L m) := (𝒬.D n).lev (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)) ⊓ (IwQ (Λ₂.w n) m).comap (𝒬₂.D n).p
  have hle : (𝒬₂.D n).lev (IwahoriPowerSubgroupPi (Λ₂.w n) m (l ^ n)) ≤ G' := fun g hg =>
    Subgroup.mem_inf.2 ⟨hle0 hg, Subgroup.mem_comap.2 (NormFunctor.PermutationDoubleCosets.iwahoriPowerSubgroupPi_le_iwahoriPi _
      (show g ∈ 𝒬₂.K ⊓ (IwahoriPowerSubgroupPi (Λ₂.w n) m (l ^ n)).comap (𝒬₂.D n).p from hg).2)⟩
  have hjy : ∀ y ∈ Y, (𝒬₂.D n).j y ∈ G' := by
    intro y hy
    refine Subgroup.mem_inf.2 ⟨?_, ?_⟩
    · rw [mem_lev]
      refine ⟨hK ▸ (𝒬₂.D n).jK y (NormFunctor.PermutationDoubleCosets.iwahoriPi_le_maximalCompactAtQ (hY.1 y hy).1), fun i => (tQ _ i).2 ?_⟩
      rw [(𝒬₂.D n).pj, (hY.1 y hy).2 i]
      exact one_mem _
    · rw [Subgroup.mem_comap, (𝒬₂.D n).pj]
      exact (hY.1 y hy).1
  have hrep : ∀ g ∈ G', ∃! y, y ∈ Y ∧ g * (𝒬₂.D n).j y ∈ (𝒬₂.D n).lev (IwahoriPowerSubgroupPi (Λ₂.w n) m (l ^ n)) := by
    intro g hg
    have hgG := (Subgroup.mem_inf.1 hg).1
    have hgI : (𝒬₂.D n).p g⁻¹ ∈ IwQ (Λ₂.w n) m := Subgroup.mem_comap.1 (Subgroup.mem_inf.1 (G'.inv_mem hg)).2
    have hg' := (mem_lev _ _ _).1 hgG
    let k : GQ (Λ₂.w n) m := fun i => if i.val < q then 1 else (𝒬₂.D n).p g⁻¹ i
    have hk : k ∈ IwQ (Λ₂.w n) m := by
      rw [Subgroup.mem_pi]; intro i _
      by_cases hi : i.val < q
      · simp only [k, if_pos hi]; exact one_mem _
      · simp only [k, if_neg hi]
        exact (Subgroup.mem_pi _).1 hgI i (Set.mem_univ _)
    have hk1 : ∀ i, k (Fin.castAdd q i) = 1 := fun i => by simp [k]
    have hiff : ∀ y ∈ Y, (g * (𝒬₂.D n).j y ∈ (𝒬₂.D n).lev (IwahoriPowerSubgroupPi (Λ₂.w n) m (l ^ n)) ↔
        y⁻¹ * k ∈ IwahoriPowerSubgroupPi (Λ₂.w n) m (l ^ n)) := by
      intro y hy
      have hKm : g * (𝒬₂.D n).j y ∈ 𝒬₂.K := by
        exact (eK _).2 (𝒬.K.mul_mem hg'.1 ((eK _).1 ((𝒬₂.D n).jK y (NormFunctor.PermutationDoubleCosets.iwahoriPi_le_maximalCompactAtQ (hY.1 y hy).1))))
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
  have hl0 : 0 < l ^ n := pow_pos (Fact.out : l.Prime).pos n
  have hjy' : ∀ y : GQ (Λ₂.w n) m, y ∈ IwQ (Λ₂.w n) m → (∀ i, y (Fin.castAdd q i) = 1) → (𝒬₂.D n).j y ∈ G' := by
    intro y hy hy1
    refine Subgroup.mem_inf.2 ⟨?_, ?_⟩
    · rw [mem_lev]
      refine ⟨hK ▸ (𝒬₂.D n).jK y (NormFunctor.PermutationDoubleCosets.iwahoriPi_le_maximalCompactAtQ hy), fun i => (tQ _ i).2 ?_⟩
      rw [(𝒬₂.D n).pj, hy1 i]
      exact one_mem _
    · rw [Subgroup.mem_comap, (𝒬₂.D n).pj]
      exact hy
  have hn : ∀ g ∈ G', ∀ k, g⁻¹ * k * g ∈ (𝒬₂.D n).lev (IwahoriPowerSubgroupPi (Λ₂.w n) m (l ^ n)) ↔
      k ∈ (𝒬₂.D n).lev (IwahoriPowerSubgroupPi (Λ₂.w n) m (l ^ n)) := by
    intro g hg k
    have hgK : g ∈ 𝒬₂.K := (eK g).2 ((mem_lev _ _ _).1 (Subgroup.mem_inf.1 hg).1).1
    have hNz := NormFunctor.AntitoneHeckeRelation.iwahori_normalizes_powerSubgroup (M := l ^ n) (Subgroup.mem_comap.1 (Subgroup.mem_inf.1 hg).2)
    show g⁻¹ * k * g ∈ 𝒬₂.K ⊓ (IwahoriPowerSubgroupPi (Λ₂.w n) m (l ^ n)).comap (𝒬₂.D n).p ↔
      k ∈ 𝒬₂.K ⊓ (IwahoriPowerSubgroupPi (Λ₂.w n) m (l ^ n)).comap (𝒬₂.D n).p
    simp only [Subgroup.mem_inf, Subgroup.mem_comap, map_mul, map_inv]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · have e := 𝒬₂.K.mul_mem (𝒬₂.K.mul_mem hgK h1) (𝒬₂.K.inv_mem hgK)
        rwa [show g * (g⁻¹ * k * g) * g⁻¹ = k by group] at e
      · have e := hNz.r _ h2
        rwa [show (𝒬₂.D n).p g * (((𝒬₂.D n).p g)⁻¹ * (𝒬₂.D n).p k * (𝒬₂.D n).p g) * ((𝒬₂.D n).p g)⁻¹ =
          (𝒬₂.D n).p k by group] at e
    · rintro ⟨h1, h2⟩
      exact ⟨𝒬₂.K.mul_mem (𝒬₂.K.mul_mem (𝒬₂.K.inv_mem hgK) h1) hgK, hNz.l _ h2⟩
  let d : PlaceRankIndex q m → GLa L m := fun z => (𝒬₂.D n).j (diamondElementPi (Λ₂.u n) (Fin.natAdd q z.1, z.2))
  have hdi : ∀ z : PlaceRankIndex q m, diamondElementPi (Λ₂.u n) (Fin.natAdd q z.1, z.2) ∈ IwQ (Λ₂.w n) m :=
    fun z => NormFunctor.AntitoneHeckeRelation.diamondElementPi_mem_iwahoriPi (fun i => (Λ₂.tw n i).unit) _
  have hd : ∀ z, d z ∈ G' := by
    intro z
    refine hjy' _ (hdi z) fun i => ?_
    have hne : Fin.castAdd q i ≠ Fin.natAdd q z.1 := by
      intro e; have := congrArg Fin.val e; simp at this; omega
    simp [diamondElementPi, Pi.mulSingle_eq_of_ne hne]
  have hgen : ∀ y ∈ Y, ∃ t ∈ Submonoid.closure (Set.range d),
      ∃ k ∈ (𝒬₂.D n).lev (IwahoriPowerSubgroupPi (Λ₂.w n) m (l ^ n)), (𝒬₂.D n).j y = t * k := by
    intro y hy
    obtain ⟨hyI, hy1⟩ := hY.1 y hy
    obtain ⟨t, ht, k, hk, e⟩ := CharacterPowerGenerators.gen (fun i => Λ₂.tw n i) hl0 (fun z => q ≤ z.1.val) hyI (fun z => by
      obtain ⟨⟨v, hv⟩, k⟩ := z
      by_cases hz : q ≤ v
      · exact Or.inl hz
      · right
        have e1 : y ⟨v, hv⟩ = 1 := hy1 ⟨v, by omega⟩
        show NormFunctor.IwahoriCosetClasses.diagonalExponents₂ (l ^ n) ((Λ₂.u n ⟨v, hv⟩ : _)) (y ⟨v, hv⟩) k = 0
        rw [e1]
        exact congrFun (NormFunctor.IwahoriCosetClasses.diagonalExponents_one (m := m) (Λ₂.tw n ⟨v, hv⟩)) k)
    refine ⟨(𝒬₂.D n).j t, ?_, (𝒬₂.D n).j k, ?_, by rw [e, map_mul]⟩
    · have hmap := MonoidHom.map_mclosure (𝒬₂.D n).j (diamondElementPi (Λ₂.u n) '' {z | q ≤ z.1.val})
      have hm : (𝒬₂.D n).j t ∈ Submonoid.map (𝒬₂.D n).j (Submonoid.closure (diamondElementPi (Λ₂.u n) '' {z | q ≤ z.1.val})) :=
        Submonoid.mem_map_of_mem _ ht
      rw [hmap] at hm
      refine Submonoid.closure_mono ?_ hm
      rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      have hz' : q ≤ z.1.val := hz
      refine ⟨(⟨z.1.val - q, by omega⟩, z.2), ?_⟩
      show (𝒬₂.D n).j (diamondElementPi (Λ₂.u n) (Fin.natAdd q ⟨z.1.val - q, _⟩, z.2)) = (𝒬₂.D n).j (diamondElementPi (Λ₂.u n) z)
      congr 2
      exact Prod.ext (Fin.ext (by simp; omega)) rfl
    · show (𝒬₂.D n).j k ∈ 𝒬₂.K ⊓ (IwahoriPowerSubgroupPi (Λ₂.w n) m (l ^ n)).comap (𝒬₂.D n).p
      refine ⟨(𝒬₂.D n).jK k (NormFunctor.PermutationDoubleCosets.iwahoriPi_le_maximalCompactAtQ (NormFunctor.PermutationDoubleCosets.iwahoriPowerSubgroupPi_le_iwahoriPi _ hk)), ?_⟩
      show (𝒬₂.D n).p ((𝒬₂.D n).j k) ∈ IwahoriPowerSubgroupPi (Λ₂.w n) m (l ^ n)
      rw [(𝒬₂.D n).pj]; exact hk
  have hf : FreeActionTraceKernel.Inv ((𝒬₂.D n).lev (IwahoriPowerSubgroupPi (Λ₂.w n) m (l ^ n))) (Pk₂.e n X x₂) :=
    (Pk₂.hC.rng n X (Pk₂.e n X x₂)).1 ⟨x₂, rfl⟩
  have h0 : ∀ z, ∑ y ∈ Y, Pk₂.e n X x₂ (((𝒬₂.D n).j y)⁻¹ • z) = 0 := by
    intro z
    have e := hR z
    rw [map_zero, Pi.zero_apply] at e
    unfold TraceMapCharacterisation.xc at e
    exact cast_zero (J := J) X _ _ (congrFun hD.κ n) _ e.symm
  have hker := FreeActionTraceKernel.ker hle free hn Y (fun y => (𝒬₂.D n).j y) hjy hrep d hd hgen _ hf h0
  have hle2 : FreeActionTraceKernel.Dif ((𝒬₂.D n).lev (IwahoriPowerSubgroupPi (Λ₂.w n) m (l ^ n))) d ≤
      AddSubgroup.map (Pk₂.e n X) (Ideal.span (Set.range fun z : PlaceRankIndex q m =>
        ((𝒬₂.δ J n (Fin.natAdd q z.1, z.2) : (𝒬₂.R J n)ˣ) : 𝒬₂.R J n) - 1) • ⊤ :
          Submodule (𝒬₂.R J n) ((Pk₂.𝒞.F n).obj X).V).toAddSubgroup := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨i, g, hg, rfl⟩
    obtain ⟨g₀, rfl⟩ := (Pk₂.hC.rng n X g).2 hg
    refine ⟨((𝒬₂.δ J n (Fin.natAdd q i.1, i.2) : 𝒬₂.R J n) - 1) • g₀,
      Submodule.smul_mem_smul (Ideal.subset_span ⟨i, rfl⟩) Submodule.mem_top, ?_⟩
    funext z
    rw [sub_smul, one_smul, map_sub, Pi.sub_apply, Pk₂.hC.dia]
  obtain ⟨x, hx, e⟩ := hle2 hker
  rw [Pk₂.hC.inj n X e] at hx
  exact hx
end IwahoriTraceKernel
end Classicality
end
end
section

namespace Classicality
namespace TraceRepresentativeProperties
theorem trUp_holds (hW : IwahoriTrace.WeylIwahoriTraceOfNormLift) (hE : IwahoriTrace.IwahoriTraceRelationsExist) : TrUp :=
  IwahoriTrace.asm hW (IwahoriClassInjectivity.iwahoriTraceClassInjective_of_relationsExist IwahoriTraceOnto.iwOnto IwahoriTraceKernel.iwKer hE)
end TraceRepresentativeProperties
end Classicality
end
section

namespace Classicality
namespace WeylTraceFromKernel
def WeylCommuteOfTraceKernel : Prop := TraceRepresentativeProperties.TrKer → TraceRelations.WeylOperatorsCommuteTrace
end WeylTraceFromKernel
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
namespace WeylTraceCommutation
open T
theorem weylOperatorsCommuteTrace_of_ker (hK : TraceRepresentativeProperties.TrKer) : TraceRelations.WeylOperatorsCommuteTrace := by
  intro L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp hm hG hJ hA hη hl Λ₂ 𝒬₂ ix₂ c₂ Pk₂ hD hG₂ hκ hix hcp hc
    n X Y hY w x x₂ x' x₂' hR hR' hs
  obtain ⟨e, hj, hnat, hsur, hkone, hprm⟩ := DoubleCosetSystemLemmas.ext_holds L m l q U Λ Λ₂ 𝒬 𝒬₂ Jl ix ix₂ hG hG₂ hD n (l ^ n)
  have einj : Function.Injective e := fun a b hab => by
    have h1 := congrArg (𝒬₂.D n).j hab
    rw [hj, hj] at h1
    rw [← (𝒬.D n).pj a, ← (𝒬.D n).pj b, h1]
  obtain ⟨Y₁, hY₁⟩ := DoubleCosetTranslateSum.exists_doubleCosetSystem_permElementPi (𝒬 := 𝒬) n w
  have hY₁' := hY₁
  obtain ⟨Zs, hZe, hZ1, hZ2⟩ := hY₁'
  have hY₂ : (Zs.map ⟨e, einj⟩).val.map (𝒬₂.D n).j = Y₁ := by
    rw [hZe, Finset.map_val, Multiset.map_map]
    exact Multiset.map_congr rfl fun z _ => hj z
  have hDc₂ : (𝒬₂.D n).IsDoubleCosetList (IwahoriPowerSubgroupPi (Λ₂.w n) m (l ^ n)) (NormFunctor.permElementPi (TraceRelations.weylEmbedLeft w)) Y₁ := by
    have h1 := CommutingDoubleCosets.dc2 e hnat hsur hkone einj (𝒬₂.D n) (NormFunctor.permElementPi w) Zs hZ1 hZ2
    rw [hprm, hY₂] at h1
    exact h1
  obtain ⟨x₃, hx₃⟩ := DoubleCosetTranslateLift.weyLift 𝒬 J η c Pk n w Y₁ hY₁ X x
  obtain ⟨x₄, hx₄⟩ := DoubleCosetTranslateLift.weyLift 𝒬₂ J η c₂ Pk₂ n (TraceRelations.weylEmbedLeft w) Y₁ hDc₂ X x₂
  have hs₃ := Pk.weylOperator₃ n w X x x₃ Y₁ hY₁ hx₃
  have hs₄ := Pk₂.weylOperator₃ n (TraceRelations.weylEmbedLeft w) X x₂ x₄ Y₁ hDc₂ hx₄
  rw [hs₄] at hs
  have hcm : ∀ y ∈ Y, ∀ u ∈ Zs, ∀ z : AdelicGLBiSet L m,
      ((𝒬.D n).j u)⁻¹ • ((𝒬₂.D n).j y)⁻¹ • z = ((𝒬₂.D n).j y)⁻¹ • ((𝒬.D n).j u)⁻¹ • z := by
    intro y hy u hu z
    have h1 : Commute y (e u) := CommutingDoubleCosets.commute_of_disjoint_blocks (hY.1 y hy).2 (hnat u)
    have h2 := (h1.map (𝒬₂.D n).j).inv_inv
    rw [hj] at h2
    rw [← mul_smul, ← mul_smul, h2.eq]
  have hR₃ : ∀ z, Pk.e n X x₃ z = TraceMapCharacterisation.xc hD J n X (TraceMapCharacterisation.trZ 𝒬₂ n Y (Pk₂.e n X x₄) z) := by
    intro z
    rw [hx₃]
    have hsw := BottomLevelComparison.sum_swap Y₁ Y (fun g y => Pk₂.e n X x₂ (g⁻¹ • ((𝒬₂.D n).j y)⁻¹ • z))
    unfold TraceMapCharacterisation.trZ
    simp only [hx₄]
    rw [← hsw, ← CoefficientCastHom.coefficientComparisonHom_apply, map_multiset_sum, Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro g hg
    rw [hZe] at hg
    obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.1 hg
    rw [Function.comp_apply, CoefficientCastHom.coefficientComparisonHom_apply, hR]
    unfold TraceMapCharacterisation.trZ
    congr 1
    exact Finset.sum_congr rfl fun y hy => by rw [hcm y hy u hu]
  have hR₅ : ∀ z, Pk.e n X (x' - x₃) z = TraceMapCharacterisation.xc hD J n X (TraceMapCharacterisation.trZ 𝒬₂ n Y (Pk₂.e n X (x₂' - x₄)) z) := by
    intro z
    have a1 := hR' z
    have b1 := hR₃ z
    unfold TraceMapCharacterisation.trZ at a1 b1 ⊢
    simp only [map_sub, Pi.sub_apply, Finset.sum_sub_distrib]
    rw [← CoefficientCastHom.coefficientComparisonHom_apply, map_sub, CoefficientCastHom.coefficientComparisonHom_apply, CoefficientCastHom.coefficientComparisonHom_apply, ← a1, ← b1]
  have h0 : eliminationClass Pk₂.hE n X (x₂' - x₄) = 0 := by
    change TraceHeckeCompatibility.eliminationClassHom Pk₂.hE n X (x₂' - x₄) = 0
    rw [map_sub]
    exact sub_eq_zero.2 hs.symm
  have h1 := hK L m l q h U Λ 𝒬 Jl S ix O A 𝒢 σ J η c Pk P jp hm hG hJ hA hη hl Λ₂ 𝒬₂ ix₂ c₂ Pk₂ hD hG₂ hκ hix hcp hc
    n X Y hY (x₂' - x₄) (x' - x₃) h0 hR₅
  change TraceHeckeCompatibility.eliminationClassHom Pk.hE n X (x' - x₃) = 0 at h1
  rw [map_sub, sub_eq_zero] at h1
  rw [hs₃]
  exact h1.symm
end WeylTraceCommutation
end Classicality
end
end
section

namespace Classicality
namespace WeylTraceFromKernel
theorem weylCommuteOfTraceKernel_holds : WeylCommuteOfTraceKernel := WeylTraceCommutation.weylOperatorsCommuteTrace_of_ker
theorem weylOperatorsCommuteTrace_of_ker (hK : TraceRepresentativeProperties.TrKer) : TraceRelations.WeylOperatorsCommuteTrace := WeylTraceCommutation.weylOperatorsCommuteTrace_of_ker hK
end WeylTraceFromKernel
end Classicality
end

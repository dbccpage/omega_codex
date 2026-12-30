import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.CochainTowers.Devissage
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.FunctionSpaces
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.CochainTowers.RegularElements
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.GlobalData
import Gln.Reciprocity.RegularWeight.Families.UnitTorsion.NoCompanionPoint
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.CochainTowers.FreeModelComplexes
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.CochainTowers.TripleExactSequence
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.CochainTowers.ChainMapsAndCones
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.CochainTowers.PiecesAtDepth
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.CochainTowers.ScalarComposite
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.LevelwiseMaps
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.NormFunctor.TranslationAction
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.NormFunctor.CohomologicalTriviality
section

open Filter Polynomial

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace SwapToOccurrence
variable {R : ℕ → Type} [∀ n, CommRing (R n)] {U : Ultrafilter ℕ}
theorem kos_append (T : ComplexTower₂ R) (θ : ∀ n, R n) (l : List (∀ n, R n)) : T.kos (l ++ [θ]) = (T.cone θ).kos l := by
  induction l with
  | nil => rfl
  | cons y l ih => show (T.kos (l ++ [θ])).cone y = ((T.cone θ).kos l).cone y; rw [ih]
theorem occurs_of_koszul_occurs (T : ComplexTower₂ R) (l : List (∀ n, R n)) (z : Ideal (∀ n, R n)) (hz : z.IsPrime) (h : (T.kos l).OccursInCohomology U z) :
    T.OccursInCohomology U z := by
  intro b hb
  obtain ⟨e, he⟩ := KoszulNakayamaNullhomotopy.exists_kills_koszul_pow T l b hb
  exact hz.mem_of_pow_mem _ (h _ he)
theorem factor {O : Type} [CommRing O] [IsDomain O] (α : O →+* ∀ n, R n) (z : Ideal (∀ n, R n)) (hz : z.IsPrime)
    (hα : z.comap α = ⊥) (x : ∀ n, R n) (a : O) (hx : x - α a ∈ z) (Φ : Polynomial O) (hΦ : Φ ≠ 0) :
    ∃ b ∉ z, ∃ e : ℕ, Φ.eval₂ α x = b * (x - α a) ^ e := by
  obtain ⟨q, hq, hd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd Φ hΦ a
  refine ⟨q.eval₂ α x, ?_, Φ.rootMultiplicity a, ?_⟩
  · intro hb
    have h1 : Ideal.Quotient.mk z (q.eval₂ α x) = Ideal.Quotient.mk z (α (q.eval a)) := by
      rw [Polynomial.hom_eval₂, ← Polynomial.eval₂_at_apply, Polynomial.hom_eval₂]
      congr 1
      rw [Ideal.Quotient.eq.mpr hx]
    have h2 : α (q.eval a) ∈ z := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, ← h1, Ideal.Quotient.eq_zero_iff_mem]; exact hb
    have h3 : q.eval a ∈ z.comap α := h2
    rw [hα, Ideal.mem_bot] at h3
    exact hd (Polynomial.dvd_iff_isRoot.mpr h3)
  · conv_lhs => rw [hq]
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]
    ring
end SwapToOccurrence
theorem SwapToOccurrence.kE2 : T.OccurrenceOfSwap := by
  intro hN R _ U O _ _ α T T' θ r x a z hz hα hx hΦ ⟨e, c₀, hc₀, he⟩ hocc
  have hy : ∀ y ∈ List.ofFn (fun i => x i - α (a i)), ∃ b ∉ z, ∃ e : ℕ, ∀ j, (T.cone θ).KillsCohomology₂ U j (b * y ^ e) := by
    intro y hy
    rw [List.mem_ofFn] at hy
    obtain ⟨i, rfl⟩ := hy
    obtain ⟨Φ, hΦ0, hk⟩ := hΦ i
    obtain ⟨b, hb, e', he'⟩ := SwapToOccurrence.factor α z hz hα (x i) (a i) (hx i) Φ hΦ0
    exact ⟨b, hb, e', fun j => he' ▸ hk j⟩
  have h1 := (hN R U (T.cone θ) _ z hz hy).mp hocc
  refine SwapToOccurrence.occurs_of_koszul_occurs (T'.cone θ) (List.ofFn fun i => x i - α (a i)) z hz ?_
  intro b hb
  rw [← SwapToOccurrence.kos_append] at hb
  have := he b hb
  rw [SwapToOccurrence.kos_append] at this
  have h2 := hz.mem_of_pow_mem _ (h1 _ this)
  refine (hz.mem_or_mem h2).resolve_left fun h3 => hc₀ ?_
  have h4 : c₀ ∈ z.comap α := h3
  rwa [hα, Ideal.mem_bot] at h4
end Classicality
end
end
section

namespace Classicality
theorem desc_holds : T.Desc := IntertwinerDescent.desc
theorem occRel_holds : T.OccurrenceTransferCorrespondence := OccurrenceTransfer.occRel
theorem kE2_holds : T.OccurrenceOfSwap := SwapToOccurrence.kE2
end Classicality

end
section

open ChangeOfWeight CategoryTheory

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace QuasiIsoBaseExtensionDefs
open BaseChangeLevel

def QuasiIsoExtendsBase : Prop := ∀ (O A Γ 𝒢 σ Y : Type) [CommRing O] [CommRing A] [Algebra O A] [Group Γ] [Group 𝒢] [MulAction Γ Y]
  (U : Ultrafilter ℕ) (R : ℕ → Type) [∀ n, CommRing (R n)] [∀ n, Algebra O (R n)] (𝒳₁ 𝒳₀ : PrimeToPFunctor O Γ U R) (I : Ideal A)
  (h1 : ∀ n, 𝒳₁.s n = algebraMap O (R n)) (h0 : ∀ n, 𝒳₀.s n = algebraMap O (R n)) (hI1 : 𝒳₁.I.map (algebraMap O A) ≤ I)
  (hI0 : 𝒳₀.I.map (algebraMap O A) ≤ I) (ι : ∀ n X, ((𝒳₁.F n).obj X).V →+ ((𝒳₀.F n).obj X).V) (P : HeckeMonoidDatum Γ 𝒢 σ)
  (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y), SemilinearNatMap 𝒳₁ 𝒳₀ (fun _ => Eq) ι → IsQuasiIsoOnFiniteModules ι P 𝒜 ℬ →
  IsQuasiIsoOnFiniteModules (𝒳 := levelBaseExtension 𝒳₁ I h1 hI1) (𝒴 := levelBaseExtension 𝒳₀ I h0 hI0) (fun n M => ι n ((underlyingModuleFunctor O).obj M)) P 𝒜 ℬ
end QuasiIsoBaseExtensionDefs
end Classicality
end
end
section

open ChangeOfWeight CategoryTheory
open scoped TensorProduct

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace BaseExtensionTensorMaps
open BaseChangeAction BaseChangeLevel

theorem tensorRightMap_tmul {O A R₁ R₂ : Type} [CommRing O] [CommRing A] [Algebra O A] [CommRing R₁] [Algebra O R₁] [CommRing R₂]
    [Algebra O R₂] (g : R₁ →ₐ[O] R₂) (x : R₁) (a : A) :
    TensorExtensionRing.tensorRightMap A g (show TensorExtensionRing O A R₁ from x ⊗ₜ a) = (show TensorExtensionRing O A R₂ from g x ⊗ₜ a) := rfl

theorem tensorRightMap_inr {O A R₁ R₂ : Type} [CommRing O] [CommRing A] [Algebra O A] [CommRing R₁] [Algebra O R₁] [CommRing R₂]
    [Algebra O R₂] (g : R₁ →ₐ[O] R₂) (a : A) : TensorExtensionRing.tensorRightMap A g (TensorExtensionRing.inr O A R₁ a) = TensorExtensionRing.inr O A R₂ a := by
  show TensorExtensionRing.tensorRightMap A g (show TensorExtensionRing O A R₁ from 1 ⊗ₜ a) = (show TensorExtensionRing O A R₂ from 1 ⊗ₜ a)
  rw [tensorRightMap_tmul, map_one]

theorem tensorRightMap_id {O A R₁ : Type} [CommRing O] [CommRing A] [Algebra O A] [CommRing R₁] [Algebra O R₁] (c : TensorExtensionRing O A R₁) :
    TensorExtensionRing.tensorRightMap A (AlgHom.id O R₁) c = c := by
  show Algebra.TensorProduct.map (AlgHom.id O R₁) (AlgHom.id O A) c = c
  rw [Algebra.TensorProduct.map_id]; rfl

section
variable {O A Γ Γ₂ : Type} [CommRing O] [CommRing A] [Algebra O A] [Group Γ] [Group Γ₂] {R₁ R₂ : Type} [CommRing R₁]
  [Algebra O R₁] [CommRing R₂] [Algebra O R₂]

theorem actLin (F₁ : ModuleCat.{0} O ⥤ Rep.{0} R₁ Γ) [F₁.Additive] (F₂ : ModuleCat.{0} O ⥤ Rep.{0} R₂ Γ₂) [F₂.Additive]
    (hs₁ : SmulHyp (A := A) F₁) (hs₂ : SmulHyp (A := A) F₂) (g : R₁ →ₐ[O] R₂) (M : ModuleCat.{0} A)
    (T : (F₁.obj ((underlyingModuleFunctor O).obj M)).V →+ (F₂.obj ((underlyingModuleFunctor O).obj M)).V) (hn : ∀ a w, T (functorialScalarAction F₁ M a w) = functorialScalarAction F₂ M a (T w))
    (hl : ∀ (x : R₁) w, T (x • w) = g x • T w) (c : TensorExtensionRing O A R₁) (w) :
    T (tensorScalarAction F₁ hs₁ M c w) = tensorScalarAction F₂ hs₂ M (TensorExtensionRing.tensorRightMap A g c) (T w) := by
  induction c using TensorProduct.induction_on with
  | zero =>
    show T (tensorScalarAction F₁ hs₁ M (0 : TensorExtensionRing O A R₁) w) = tensorScalarAction F₂ hs₂ M (TensorExtensionRing.tensorRightMap A g (0 : TensorExtensionRing O A R₁)) (T w)
    simp only [map_zero, LinearMap.zero_apply]
  | tmul x a =>
    show T (tensorScalarAction F₁ hs₁ M (x ⊗ₜ a) w) = tensorScalarAction F₂ hs₂ M (TensorExtensionRing.tensorRightMap A g (show TensorExtensionRing O A R₁ from x ⊗ₜ a)) (T w)
    rw [tensorRightMap_tmul]
    show T (tensorScalarAction F₁ hs₁ M (x ⊗ₜ a) w) = tensorScalarAction F₂ hs₂ M (g x ⊗ₜ a) (T w)
    rw [tensorScalarAction_tmul, tensorScalarAction_tmul, hl, hn]
  | add r r' h h' =>
    have hM := congrArg (fun f => f w) (map_add (tensorScalarAction F₁ hs₁ M) r r')
    have hN := congrArg (fun f => f (T w)) (map_add (tensorScalarAction F₂ hs₂ M) (TensorExtensionRing.tensorRightMap A g r) (TensorExtensionRing.tensorRightMap A g r'))
    simp only [LinearMap.add_apply] at hM hN
    exact (congrArg T hM).trans ((map_add T _ _).trans ((congrArg₂ (· + ·) h h').trans
      (hN.symm.trans (congrArg (fun c => tensorScalarAction F₂ hs₂ M c (T w)) (map_add (TensorExtensionRing.tensorRightMap A g) r r').symm))))
end

section
variable {O A Γ : Type} [CommRing O] [CommRing A] [Algebra O A] [Group Γ] {U : Ultrafilter ℕ} {R₀ : ℕ → Type}
  [∀ n, CommRing (R₀ n)] [∀ n, Algebra O (R₀ n)]

theorem ofHom_smul (M : ModuleCat.{0} A) (a : A) :
    (ModuleCat.ofHom (a • LinearMap.id : M →ₗ[A] M) : ModuleCat.of A M ⟶ ModuleCat.of A M) = a • 𝟙 M := by
  ext; rfl

theorem eLin {𝒳₀ : PrimeToPFunctor O Γ U R₀} {𝒳 : PrimeToPFunctor A Γ U fun n => TensorExtensionRing O A (R₀ n)} {e} (hX : IsExt 𝒳₀ 𝒳 e) (n : ℕ) (M : ModuleCat.{0} A)
    (c : TensorExtensionRing O A (R₀ n)) (v) : haveI := 𝒳₀.add n; e n M (c • v) = tensorScalarAction (𝒳₀.F n) (smulHyp_of_s_eq_algebraMap 𝒳₀ hX.s₀ n) M c (e n M v) := by
  have := 𝒳₀.add n
  induction c using TensorProduct.induction_on with
  | zero =>
    show e n M ((0 : TensorExtensionRing O A (R₀ n)) • v) = tensorScalarAction (𝒳₀.F n) (smulHyp_of_s_eq_algebraMap 𝒳₀ hX.s₀ n) M (0 : TensorExtensionRing O A (R₀ n)) (e n M v)
    rw [zero_smul, map_zero, map_zero, LinearMap.zero_apply]
  | tmul x a =>
    have h1 : (show TensorExtensionRing O A (R₀ n) from x ⊗ₜ a) = TensorExtensionRing.inl O A (R₀ n) x * 𝒳.s n a := by
      rw [hX.s₁]
      have h0 : ((x ⊗ₜ[O] (1 : A)) * ((1 : R₀ n) ⊗ₜ[O] a) : R₀ n ⊗[O] A) = x ⊗ₜ[O] a := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      exact h0.symm
    have h2 : 𝒳.s n a • v = ((𝒳.F n).map (a • 𝟙 M)).hom v := by
      rw [← ofHom_smul]; exact (𝒳.smul n M a v).symm
    show e n M ((show TensorExtensionRing O A (R₀ n) from x ⊗ₜ a) • v) = tensorScalarAction (𝒳₀.F n) (smulHyp_of_s_eq_algebraMap 𝒳₀ hX.s₀ n) M (x ⊗ₜ a) (e n M v)
    rw [h1, mul_smul, hX.lin, h2, hX.nat, tensorScalarAction_tmul]
    rfl
  | add r r' h h' =>
    have hM := congrArg (fun f => f (e n M v)) (map_add (tensorScalarAction (𝒳₀.F n) (smulHyp_of_s_eq_algebraMap 𝒳₀ hX.s₀ n) M) r r')
    simp only [LinearMap.add_apply] at hM
    exact (congrArg (e n M) (add_smul (show TensorExtensionRing O A (R₀ n) from r) r' v)).trans ((map_add _ _ _).trans
      ((congrArg₂ (· + ·) h h').trans hM.symm))
end
end BaseExtensionTensorMaps
end Classicality

namespace Classicality
namespace BaseExtensionTensorMaps
open BaseChangeAction BaseChangeLevel

theorem assemble (hq : QuasiIsoBaseExtensionDefs.QuasiIsoExtendsBase) : T.ZigzagExtendsBase := by
  intro hE O A Γ Γ' 𝒢 σ Y' _ _ _ _ _ _ _ U R R' _ _ _ _ φ 𝒳 𝒴 ρ P ℬ' 𝒳A 𝒴A e e' hX hY hbe hbe' hI hZ
  obtain ⟨𝒳₀, 𝒳₁, τ, τ', ι, r, ⟨h0s, h0I, h0k⟩, ⟨h1s, h1I, h1k⟩, ⟨hyI, hyk, hys⟩, hτ, hτ', hττ, hι, hq1, hq2, hr, hbr⟩ := hZ
  have s0 : ∀ n, 𝒳₀.s n = algebraMap O (R n) := fun n => (congrFun h0s n).trans (hX.s₀ n)
  have s1 : ∀ n, 𝒳₁.s n = algebraMap O (R n) := fun n => (congrFun h1s n).trans (hX.s₀ n)
  have i0 : 𝒳₀.I.map (algebraMap O A) ≤ 𝒳A.I := h0I ▸ hX.le
  have i1 : 𝒳₁.I.map (algebraMap O A) ≤ 𝒳A.I := h1I ▸ hX.le
  let eI : ∀ n M, ((underlyingModuleFunctor O ⋙ 𝒳.F n).obj M).V →+ ((𝒳A.F n).obj M).V := fun n M =>
    ((AddEquiv.ofBijective (e n M) (hbe n M)).symm : _ →+ _)
  let eI' : ∀ n M, ((underlyingModuleFunctor O ⋙ 𝒴.F n).obj M).V →+ ((𝒴A.F n).obj M).V := fun n M =>
    ((AddEquiv.ofBijective (e' n M) (hbe' n M)).symm : _ →+ _)
  have heI : ∀ n M w, e n M (eI n M w) = w := fun n M w => (AddEquiv.ofBijective (e n M) (hbe n M)).apply_symm_apply w
  have heI' : ∀ n M w, e' n M (eI' n M w) = w := fun n M w => (AddEquiv.ofBijective (e' n M) (hbe' n M)).apply_symm_apply w
  refine ⟨levelBaseExtension 𝒳₀ 𝒳A.I s0 i0, levelBaseExtension 𝒳₁ 𝒳A.I s1 i1, fun n M => (τ n ((underlyingModuleFunctor O).obj M)).comp (e n M),
    fun n M => (eI n M).comp (τ' n ((underlyingModuleFunctor O).obj M)), fun n M => ι n ((underlyingModuleFunctor O).obj M),
    fun n M => (eI' n M).comp (r n ((underlyingModuleFunctor O).obj M)), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨funext fun n => (hX.s₁ n).symm, rfl, h0k.trans hX.kap.symm⟩
  · exact ⟨funext fun n => (hX.s₁ n).symm, rfl, h1k.trans hX.kap.symm⟩
  · refine ⟨hI, hY.kap.trans (hyk.trans hX.kap.symm), fun n a => ?_⟩
    rw [hY.s₁, hX.s₁, tensorRightMap_inr]
  · refine ⟨fun n X Y f v => ?_, fun n X γ v => ?_, fun n X c c' v hc => ?_⟩
    · show τ n _ (e n Y (((𝒳A.F n).map f).hom v)) = ((𝒳₀.F n).map ((underlyingModuleFunctor O).map f)).hom (τ n _ (e n X v))
      exact (congrArg (τ n _) (hX.nat n f v)).trans (hτ.nat n ((underlyingModuleFunctor O).map f) _)
    · show τ n _ (e n X (((𝒳A.F n).obj X).ρ (φ γ) v)) = ((𝒳₀.F n).obj ((underlyingModuleFunctor O).obj X)).ρ γ (τ n _ (e n X v))
      exact (congrArg (τ n _) (hX.act n X (φ γ) v)).trans (hτ.rho n _ γ _)
    · subst hc
      have := 𝒳₀.add n
      have := 𝒳.add n
      show τ n _ (e n X (c • v)) = tensorScalarAction (𝒳₀.F n) (smulHyp_of_s_eq_algebraMap 𝒳₀ s0 n) X c (τ n _ (e n X v))
      have h := actLin (𝒳.F n) (𝒳₀.F n) (smulHyp_of_s_eq_algebraMap 𝒳 hX.s₀ n) (smulHyp_of_s_eq_algebraMap 𝒳₀ s0 n) (AlgHom.id O (R n)) X (τ n _)
        (fun a w => hτ.nat n _ w) (fun x w => hτ.lin n _ x x w rfl) c (e n X v)
      rw [tensorRightMap_id] at h
      exact (congrArg (τ n _) (eLin hX n X c v)).trans h
  · refine ⟨fun n X Y f w => ?_, fun n X γ w => ?_, fun n X c c' w hc => ?_⟩
    · show eI n Y (τ' n _ (((𝒳₀.F n).map ((underlyingModuleFunctor O).map f)).hom w)) = ((𝒳A.F n).map f).hom (eI n X (τ' n _ w))
      apply (hbe n Y).1
      exact (heI n Y _).trans ((hτ'.nat n _ w).trans ((congrArg (((underlyingModuleFunctor O ⋙ 𝒳.F n).map f).hom) (heI n X _)).symm.trans
        (hX.nat n f _).symm))
    · show eI n X (τ' n _ (((𝒳₀.F n).obj _).ρ γ w)) = ((𝒳A.F n).obj X).ρ (φ γ) (eI n X (τ' n _ w))
      apply (hbe n X).1
      exact (heI n X _).trans ((hτ'.rho n _ γ w).trans ((congrArg (((underlyingModuleFunctor O ⋙ 𝒳.F n).obj X).ρ (φ γ)) (heI n X _)).symm.trans
        (hX.act n X (φ γ) _).symm))
    · subst hc
      have := 𝒳₀.add n
      have := 𝒳.add n
      show eI n X (τ' n _ (tensorScalarAction (𝒳₀.F n) (smulHyp_of_s_eq_algebraMap 𝒳₀ s0 n) X c w)) = c • eI n X (τ' n _ w)
      apply (hbe n X).1
      have h := actLin (𝒳₀.F n) (𝒳.F n) (smulHyp_of_s_eq_algebraMap 𝒳₀ s0 n) (smulHyp_of_s_eq_algebraMap 𝒳 hX.s₀ n) (AlgHom.id O (R n)) X (τ' n _)
        (fun a w => hτ'.nat n _ w) (fun x w => hτ'.lin n _ x x w rfl) c w
      rw [tensorRightMap_id] at h
      exact (heI n X _).trans (h.trans ((congrArg (tensorScalarAction (𝒳.F n) (smulHyp_of_s_eq_algebraMap 𝒳 hX.s₀ n) X c) (heI n X _)).symm.trans
        (eLin hX n X c _).symm))
  · intro n X v
    show τ n _ (e n X (eI n X (τ' n _ v))) = v
    exact (congrArg (τ n _) (heI n X _)).trans (hττ n _ v)
  · refine ⟨fun n X Y f v => hι.nat n _ v, fun n X γ v => hι.rho n _ γ v, fun n X c c' v hc => ?_⟩
    subst hc
    have := 𝒳₀.add n
    have := 𝒳₁.add n
    have h := actLin (𝒳₁.F n) (𝒳₀.F n) (smulHyp_of_s_eq_algebraMap 𝒳₁ s1 n) (smulHyp_of_s_eq_algebraMap 𝒳₀ s0 n) (AlgHom.id O (R n)) X (ι n _)
      (fun a w => hι.nat n _ w) (fun x w => hι.lin n _ x x w rfl) c v
    rw [tensorRightMap_id] at h; exact h
  · exact hq O A Γ' 𝒢 σ Y' U R 𝒳₁ 𝒳₀ 𝒳A.I s1 s0 i1 i0 ι (P.comapGlobalGroup φ) IntegralDuality.InvariantDownwardFamily.all ℬ' hι hq1
  · exact hq O A Γ' 𝒢 σ Y' U R 𝒳₁ 𝒳₀ 𝒳A.I s1 s0 i1 i0 ι (P.comapGlobalGroup φ) IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp hι hq2
  · refine ⟨fun n X Y f v => ?_, fun n X γ v => ?_, fun n X c c' v hc => ?_⟩
    · show eI' n Y (r n _ (((𝒳₁.F n).map ((underlyingModuleFunctor O).map f)).hom v)) = ((𝒴A.F n).map f).hom (eI' n X (r n _ v))
      apply (hbe' n Y).1
      exact (heI' n Y _).trans ((hr.nat n _ v).trans ((congrArg (((underlyingModuleFunctor O ⋙ 𝒴.F n).map f).hom) (heI' n X _)).symm.trans
        (hY.nat n f _).symm))
    · show eI' n X (r n _ (((𝒳₁.F n).obj _).ρ γ v)) = ((𝒴A.F n).obj X).ρ γ (eI' n X (r n _ v))
      apply (hbe' n X).1
      exact (heI' n X _).trans ((hr.rho n _ γ v).trans ((congrArg (((underlyingModuleFunctor O ⋙ 𝒴.F n).obj X).ρ γ) (heI' n X _)).symm.trans
        (hY.act n X γ _).symm))
    · subst hc
      have := 𝒳₁.add n
      have := 𝒴.add n
      show eI' n X (r n _ (tensorScalarAction (𝒳₁.F n) (smulHyp_of_s_eq_algebraMap 𝒳₁ s1 n) X c v)) = TensorExtensionRing.tensorRightMap A (ρ n) c • eI' n X (r n _ v)
      apply (hbe' n X).1
      have h := actLin (𝒳₁.F n) (𝒴.F n) (smulHyp_of_s_eq_algebraMap 𝒳₁ s1 n) (smulHyp_of_s_eq_algebraMap 𝒴 hY.s₀ n) (ρ n) X (r n _)
        (fun a w => hr.nat n _ w) (fun x w => hr.lin n _ x (ρ n x) w rfl) c v
      exact (heI' n X _).trans (h.trans ((congrArg (tensorScalarAction (𝒴.F n) (smulHyp_of_s_eq_algebraMap 𝒴 hY.s₀ n) X (TensorExtensionRing.tensorRightMap A (ρ n) c)) (heI' n X _)).symm.trans
        (eLin hY n X _ _).symm))
  · intro n X hfin hk
    exact (AddEquiv.ofBijective (e' n X) (hbe' n X)).symm.bijective.comp
      (hbr n ((underlyingModuleFunctor O).obj X) hfin (kill 𝒳₁.I 𝒳A.I i1 (𝒳₁.κ n) hk))
end BaseExtensionTensorMaps
end Classicality
end
end
section

open ChangeOfWeight CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace QuasiIsoBaseExtension

section
variable {S : Type} [CommRing S] {C D : NonnegCochainComplex S}

theorem hmap_mk₂ (f : NonnegCochainMap C D) (j : ℕ) (z : LinearMap.ker (C.d j)) :
    f.hmap j (Submodule.Quotient.mk z) = Submodule.Quotient.mk (f.cocycleMap₃ j z) := rfl

theorem mk_eq_zero_iff_mem_coboundaries (j : ℕ) (z : LinearMap.ker (C.d j)) :
    (Submodule.Quotient.mk z : C.H j) = 0 ↔ (z : C.X j) ∈ C.B j := by
  rw [Submodule.Quotient.mk_eq_zero]; rfl

theorem inj_iff (f : NonnegCochainMap C D) (j : ℕ) : Function.Injective (f.hmap j) ↔
    ∀ z : C.X j, C.d j z = 0 → f.f j z ∈ D.B j → z ∈ C.B j := by
  rw [injective_iff_map_eq_zero]
  constructor
  · intro h z hz hf
    have := h (Submodule.Quotient.mk ⟨z, LinearMap.mem_ker.2 hz⟩) (by rw [hmap_mk₂, mk_eq_zero_iff_mem_coboundaries]; exact hf)
    exact (mk_eq_zero_iff_mem_coboundaries j ⟨z, LinearMap.mem_ker.2 hz⟩).1 this
  · intro h x hx
    induction x using Submodule.Quotient.induction_on with
    | H z =>
      rw [hmap_mk₂, mk_eq_zero_iff_mem_coboundaries] at hx
      exact (mk_eq_zero_iff_mem_coboundaries j z).2 (h z.1 (LinearMap.mem_ker.1 z.2) hx)

theorem surj_iff (f : NonnegCochainMap C D) (j : ℕ) : Function.Surjective (f.hmap j) ↔
    ∀ z' : D.X j, D.d j z' = 0 → ∃ z : C.X j, C.d j z = 0 ∧ z' - f.f j z ∈ D.B j := by
  constructor
  · intro h z' hz'
    obtain ⟨x, hx⟩ := h (Submodule.Quotient.mk ⟨z', LinearMap.mem_ker.2 hz'⟩)
    induction x using Submodule.Quotient.induction_on with
    | H z =>
      rw [hmap_mk₂, Submodule.Quotient.eq] at hx
      exact ⟨z.1, LinearMap.mem_ker.1 z.2, by
        have := (Submodule.neg_mem _ hx)
        rw [neg_sub] at this
        exact this⟩
  · intro h y
    induction y using Submodule.Quotient.induction_on with
    | H z' =>
      obtain ⟨z, hz, hb⟩ := h z'.1 (LinearMap.mem_ker.1 z'.2)
      refine ⟨Submodule.Quotient.mk ⟨z, LinearMap.mem_ker.2 hz⟩, ?_⟩
      rw [hmap_mk₂, Submodule.Quotient.eq]
      have := Submodule.neg_mem _ hb
      rw [neg_sub] at this
      exact this
end

section
variable {S S' : Type} [CommRing S] [CommRing S'] {C : NonnegCochainComplex S} {C' : NonnegCochainComplex S'}

theorem mem_coboundaries_iff_addEquiv (u : ∀ j, C.X j ≃+ C'.X j) (hu : ∀ j v, u (j + 1) (C.d j v) = C'.d j (u j v)) (j : ℕ) (z : C.X j) :
    z ∈ C.B j ↔ u j z ∈ C'.B j := by
  cases j with
  | zero =>
    show z ∈ (⊥ : Submodule S (C.X 0)) ↔ u 0 z ∈ (⊥ : Submodule S' (C'.X 0))
    rw [Submodule.mem_bot, Submodule.mem_bot]
    exact (AddEquivClass.map_eq_zero_iff (f := u 0)).symm
  | succ j =>
    show z ∈ LinearMap.range (C.d j) ↔ u (j + 1) z ∈ LinearMap.range (C'.d j)
    constructor
    · rintro ⟨y, rfl⟩; exact ⟨u j y, (hu j y).symm⟩
    · rintro ⟨y', hy'⟩
      refine ⟨(u j).symm y', (u (j + 1)).injective ?_⟩
      rw [hu, AddEquiv.apply_symm_apply, hy']
end

section
variable {S S' : Type} [CommRing S] [CommRing S'] {C D : NonnegCochainComplex S} {C' D' : NonnegCochainComplex S'}

theorem bijective_cohomologyMap_transfer (f : NonnegCochainMap C D) (f' : NonnegCochainMap C' D') (u : ∀ j, C.X j ≃+ C'.X j) (w : ∀ j, D.X j ≃+ D'.X j)
    (hu : ∀ j v, u (j + 1) (C.d j v) = C'.d j (u j v)) (hw : ∀ j v, w (j + 1) (D.d j v) = D'.d j (w j v))
    (hf : ∀ j v, w j (f.f j v) = f'.f j (u j v)) (j : ℕ) (h : Function.Bijective (hm f j)) :
    Function.Bijective (hm f' j) := by
  replace h : Function.Bijective (f.hmap j) := h
  show Function.Bijective (f'.hmap j)
  have kC : ∀ z, C.d j z = 0 ↔ C'.d j (u j z) = 0 := fun z => by
    rw [← hu]; exact (AddEquivClass.map_eq_zero_iff (f := u (j + 1))).symm
  have kD : ∀ z, D.d j z = 0 ↔ D'.d j (w j z) = 0 := fun z => by
    rw [← hw]; exact (AddEquivClass.map_eq_zero_iff (f := w (j + 1))).symm
  refine ⟨(inj_iff f' j).2 fun z' hz' hb => ?_, (surj_iff f' j).2 fun y' hy' => ?_⟩
  · obtain ⟨z, rfl⟩ := (u j).surjective z'
    rw [← mem_coboundaries_iff_addEquiv u hu]
    refine (inj_iff f j).1 h.1 z ((kC z).2 hz') ?_
    rw [mem_coboundaries_iff_addEquiv w hw, hf]; exact hb
  · obtain ⟨y, rfl⟩ := (w j).surjective y'
    obtain ⟨z, hz, hb⟩ := (surj_iff f j).1 h.2 y ((kD y).2 hy')
    refine ⟨u j z, (kC z).1 hz, ?_⟩
    rw [← hf, ← map_sub, ← mem_coboundaries_iff_addEquiv w hw]; exact hb
end
end QuasiIsoBaseExtension
end Classicality

namespace Classicality
namespace QuasiIsoBaseExtension
open BaseChangeAction BaseChangeLevel

section
variable {O A : Type} [CommRing O] [CommRing A] [Algebra O A] {Δ : Type} [Monoid Δ]
def restrictScalarsFiniteModule (a : FiniteCoefficientModule A Δ) : FiniteCoefficientModule O Δ :=
  letI := Module.compHom a.X (algebraMap O A)
  { X := a.X
    fin := a.fin
    act := { toFun := fun δ => restrictScalarsLinearMap₂ (a.act δ)
             map_one' := LinearMap.ext fun v => LinearMap.congr_fun (map_one a.act) v
             map_mul' := fun x y => LinearMap.ext fun v => LinearMap.congr_fun (map_mul a.act x y) v } }
end

theorem holds : QuasiIsoBaseExtensionDefs.QuasiIsoExtendsBase := by
  intro O A Γ 𝒢 σ Y _ _ _ _ _ _ U R _ _ 𝒳₁ 𝒳₀ I h1 h0 hI1 hI0 ι P 𝒜 ℬ hι hq n a f hk hf j
  let aO : FiniteCoefficientModule O P.bare.Δ := restrictScalarsFiniteModule a
  let ιR : (𝒳₁.F n).obj (ModuleCat.of O aO.X) ⟶ (𝒳₀.F n).obj (ModuleCat.of O aO.X) :=
    Rep.ofHom ⟨{ toFun := ι n _, map_add' := map_add _, map_smul' := fun r v => hι.lin n _ r r v rfl },
      fun γ => LinearMap.ext fun v => hι.rho n _ γ v⟩
  have hn : VanishingShiftDefs.NatAt ιR := fun g v => hι.nat n g v
  let g := InductionExactness.inducedRepHom₂ (P := P.bare) (M := aO) hn
  have hO := hq n aO g (kill (N := a.X) 𝒳₁.I I hI1 (𝒳₁.κ n) hk) (fun v x => rfl) j
  refine bijective_cohomologyMap_transfer (coefficientChangeMap 𝒜 ℬ g) (coefficientChangeMap 𝒜 ℬ f)
    (fun j =>
      { toFun := fun v => ⟨v.1, v.2⟩
        invFun := fun v => ⟨v.1, v.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl })
    (fun j =>
      { toFun := fun v => ⟨v.1, v.2⟩
        invFun := fun v => ⟨v.1, v.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl })
    (fun j v => rfl) (fun j v => rfl) (fun j v => ?_) j hO
  refine Subtype.ext (funext fun y => ?_)
  show (if 𝒜.fr.mem (Set.range y) then g.hom (v.1 fun i => y i) else 0) =
    (if 𝒜.fr.mem (Set.range y) then f.hom (v.1 fun i => y i) else 0)
  split_ifs
  · exact Subtype.ext (funext fun x => (hf _ x).symm)
  · rfl
end QuasiIsoBaseExtension
end Classicality
end
end
section

namespace Classicality

theorem zigzagExtendsBase_holds : T.ZigzagExtendsBase := BaseExtensionTensorMaps.assemble QuasiIsoBaseExtension.holds

end Classicality

end
section

namespace Classicality
namespace SiegelCochainTowers
theorem cEx : T.CEx := NormFunctor.C.cEx_holds
theorem eEx : T.EEx := NormFunctor.C.zEExM
theorem dSwap : T.InvariantFamilyChange := dSwap_holds eEx
theorem baseCh : T.BaseCh := baseChange_of_levelwise_maps LevelwiseBaseChange.baseChangeLevelMap_holds
end SiegelCochainTowers
end Classicality
end

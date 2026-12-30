import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TraceRelations.DoubleCosetSystems
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.TraceWeylLift
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.DoubleCosets.ProductSystems
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.TorusGenerators
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.UProductsTraceRelation
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.NormFunctor.Invariants
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.TraceCharacterisation
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TraceRelations.IwahoriTrace
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TraceRelations.Preservation
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.IwahoriTraceDiamonds
section

namespace Classicality
theorem DoubleCosetSystemLemmas.cnt_holds : DoubleCosetSystemLemmas.Cnt := fun F _ _ q m M w π u hT s Zs h =>
  TraceIdentityFromHecke.doubleCosetCardCongruentOne_holds F q m M w π u hT s Zs h.1 h.2
theorem TraceHeckeCompatibility.traceHeckeIdentity_holds : TraceHeckeCompatibility.TraceHeckeIdentity :=
  TraceHeckeAssembly.asm DoubleCosetSystemLemmas.ext_holds DoubleCosetSystemLemmas.prod_holds DoubleCosetSystemLemmas.traceAbsorbsTransversal_holds DoubleCosetSystemLemmas.trim_holds DoubleCosetSystemLemmas.cnt_holds
end Classicality

end
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq localToAdelicGL localComponentGL)
open AdelicSymplecticBasics (Pl)
open NormFunctor (LvJ IsHyperspecialOutsideLevel MaximalCompactAtQ IwahoriPowerSubgroupPi GQ)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace CentralTranslationTrace
open T
def TrInv : Prop := ∀ (L : Fld) [NumberField L] [IsCMField L] (m l q : ℕ) (U : Ultrafilter ℕ) (Λ : AuxiliaryLocalData L l q U)
  (Λ₂ : AuxiliaryLocalData L l (q + q) U) (𝒬 : GlobalLevelData Λ m (GLa L m)) (𝒬₂ : GlobalLevelData Λ₂ m (GLa L m)) (Jl : LvJ L m)
  (ix : ∀ n, 𝒬.I n → Pl L × ℕ × Bool) (ix₂ : ∀ n, 𝒬₂.I n → Pl L × ℕ × Bool),
  GeneralLinearGlobalData 𝒬 Jl ix → GeneralLinearGlobalData 𝒬₂ Jl ix₂ → IsDbl Λ Λ₂ → ∀ (V : Type) [AddCommMonoid V] (n : ℕ) (Y : Finset (GQ (Λ₂.w n) m))
  (f : AdelicGLBiSet L m → V), TraceMapCharacterisation.IsRep Λ₂ m n Y → (∀ k ∈ (𝒬₂.D n).lev (IwahoriPowerSubgroupPi (Λ₂.w n) m (l ^ n)), ∀ z, f (k • z) = f z) →
  ∀ k ∈ (𝒬.D n).lev ⊥, ∀ g, TraceMapCharacterisation.trZ 𝒬₂ n Y f (CoefficientCastHom.toZ (g * k)) = TraceMapCharacterisation.trZ 𝒬₂ n Y f (CoefficientCastHom.toZ g)
def ElementarySymmetricIsCentral : Prop := ∀ (F : Type) [Field F] [NumberField F] (l q m : ℕ) (U : Ultrafilter ℕ) (Λ : AuxiliaryLocalData F l q U)
  (ℋ : Type) [Group ℋ] (𝒬 : GlobalLevelData Λ m ℋ) (O A : Type) [CommRing O] [CommRing A] [Algebra O A] (J : Ideal A)
  (Γ Z : Type) [Group Γ] [MulAction ℋ Z] [MulAction Γ Z] (h : ℕ) (η : Fin h → A) (c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m)
  (Pk : CochainPackage 𝒬 J Γ Z η c), 0 < m → ∀ n i e, 𝒬.IsElementarySymmetricInvariant J n i m e → ∀ X x z,
    Pk.e n X (InvariantRing.val _ _ e • x) z = Pk.e n X x (((𝒬.D n).j (NormFunctor.piQ (Λ.π n) i Finset.univ))⁻¹ • z)
def Scal : Prop := ∀ (L : Fld) [NumberField L] [IsCMField L] (m l q : ℕ) (U : Ultrafilter ℕ) (Λ : AuxiliaryLocalData L l q U)
  (Λ₂ : AuxiliaryLocalData L l (q + q) U) (𝒬 : GlobalLevelData Λ m (GLa L m)) (𝒬₂ : GlobalLevelData Λ₂ m (GLa L m)) (Jl : LvJ L m)
  (ix : ∀ n, 𝒬.I n → Pl L × ℕ × Bool) (ix₂ : ∀ n, 𝒬₂.I n → Pl L × ℕ × Bool),
  GeneralLinearGlobalData 𝒬 Jl ix → GeneralLinearGlobalData 𝒬₂ Jl ix₂ → IsDbl Λ Λ₂ → ∀ n i,
  localToAdelicGL (cP (Λ.w n i)) (UnitaryTraceFormula.tk (cP (Λ.w n i)) m m) * ((𝒬₂.D n).j (NormFunctor.piQ (Λ₂.π n) (Fin.natAdd q i) Finset.univ))⁻¹ ∈ (𝒬.D n).lev ⊥
end CentralTranslationTrace
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq localToAdelicGL localComponentGL prodGL dbl Level transl)
open AdelicSymplecticBasics (Pl)
open NormFunctor (LvJ IsHyperspecialOutsideLevel MaximalCompactAtQ IwahoriPowerSubgroupPi GQ levelAwayFromPrime opS)
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace DoubledPlacesCentralElements
open T

section grp
variable {G H : Type} [Group G] [Group H]

theorem dbl_cen (φ : H →* G) (K : Subgroup H) (K₂ : Subgroup G) (δ : H) (hδ : ∀ h, Commute δ h)
    (hK : ∀ k ∈ K, φ k ∈ K₂) : dbl ℤ φ K δ - MonoidAlgebra.single (φ δ) (1 : ℤ) ∈ (Level.triv ℤ K₂).ideal := by
  have ho : MulAction.orbit K ((δ : H) : H ⧸ K) = {((δ : H) : H ⧸ K)} := by
    ext x
    simp only [MulAction.mem_orbit_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨k, rfl⟩
      show ((k.1 * δ : H) : H ⧸ K) = _
      rw [(hδ k.1).eq.symm]
      exact QuotientGroup.eq.2 (by simp [k.2])
    · rintro rfl; exact ⟨1, one_smul _ _⟩
  unfold ArithmeticGroupCohomology.dbl
  rw [ho, finsum_mem_singleton]
  set o := ((δ : H) : H ⧸ K).out
  have hout : o⁻¹ * δ ∈ K := QuotientGroup.eq.1 (Quotient.out_eq' ((δ : H) : H ⧸ K))
  have e : MonoidAlgebra.single (φ o) (1 : ℤ) - MonoidAlgebra.single (φ δ) 1 =
      -(MonoidAlgebra.single (φ o) 1 * (MonoidAlgebra.single (φ (o⁻¹ * δ)) 1 - 1)) := by
    rw [mul_sub, MonoidAlgebra.single_mul_single, mul_one, ← map_mul, mul_inv_cancel_left, mul_one]
    abel
  rw [e]
  exact neg_mem (Ideal.mul_mem_left _ _ (IntegralDuality.TranslationPushforwardHecke.gen_mem (hK _ hout)))

end grp

section loc
variable {L : Fld} [NumberField L] {m : ℕ}

theorem cmp_loc (w : Pl L) (x : GL (Fin m) (AdelicSymplecticBasics.Fv L w)) : localComponentGL w (localToAdelicGL w x) = x :=
  Units.ext (Matrix.ext fun _ _ => AutomorphicRepresentationsGL.ev_update_self _ _ _)

theorem cmp_loc_ne {w w' : Pl L} (h : w' ≠ w) (x : GL (Fin m) (AdelicSymplecticBasics.Fv L w)) : localComponentGL w' (localToAdelicGL w x) = 1 :=
  Units.ext (Matrix.ext fun a b => (AutomorphicRepresentationsGL.ev_update_ne h _ _).trans (by
    simp [Matrix.one_apply, apply_ite (AutomorphicRepresentationsGL.ev w')]))

theorem gl_ext {g g' : GLa L m} (h : ∀ w, localComponentGL w g = localComponentGL w g') : g = g' :=
  Units.ext (Matrix.ext fun a b => AutomorphicRepresentationsGL.ext_ev fun w =>
    congrArg (fun x : GL (Fin m) (AdelicSymplecticBasics.Fv L w) => x.val a b) (h w))

theorem mem_prod {J : ∀ w : Pl L, Subgroup (GL (Fin m) (AdelicSymplecticBasics.Fv L w))} {g : GLa L m} :
    g ∈ prodGL J ↔ ∀ w, localComponentGL w g ∈ J w := by
  simp [prodGL, Subgroup.mem_iInf]

theorem commute_tk_top (v : Pl L) (g : GL (Fin m) (AdelicSymplecticBasics.Fv L v)) : Commute (UnitaryTraceFormula.tk v m m) g := by
  have e : UnitaryTraceFormula.tk v m m = SymplecticTransfer.tμ m v (fun _ => 1) := by
    unfold UnitaryTraceFormula.tk; congr 1; funext a; simp [a.isLt]
  rw [e]
  exact (SymplecticTransfer.tμ_const_comm 1 g).symm

theorem commute_tk_top_inv (v : Pl L) (g : GL (Fin m) (AdelicSymplecticBasics.Fv L v)) : Commute (UnitaryTraceFormula.tk v m m)⁻¹ g :=
  (commute_tk_top v g).inv_left

variable {l q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U} {𝒬 : GlobalLevelData Λ m (GLa L m)} {Jl : LvJ L m}
  {ix : ∀ n, 𝒬.I n → Pl L × ℕ × Bool}

theorem loc_mem (hG : GeneralLinearGlobalData 𝒬 Jl ix) (n : ℕ) {v : Pl L} (hv : v ∉ UnitaryTraceFormula.ovP L l) (hJ : Jl v = SymplecticTransfer.IntegralGLSubgroup v (Fin m))
    (hw : ∀ a, v ≠ Λ.w n a) : ∀ κ ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin m), localToAdelicGL v κ ∈ (𝒬.D n).lev ⊥ := by
  intro κ hκ
  refine Subgroup.mem_inf.2 ⟨?_, ?_⟩
  · rw [hG.K]
    show localToAdelicGL v κ ∈ prodGL _
    refine mem_prod.2 fun w => ?_
    by_cases h : w = v
    · subst h
      rw [cmp_loc, if_neg hv, hJ]
      exact hκ
    · rw [cmp_loc_ne h]
      exact one_mem _
  · refine Subgroup.mem_comap.2 (Subgroup.mem_bot.2 (funext fun a => ?_))
    rw [hG.proj]
    exact cmp_loc_ne (fun h => hw a h.symm) κ

end loc

section cen
variable {F : Type} [Field F] [NumberField F] {q m : ℕ} {w : Fin q → IsDedekindDomain.HeightOneSpectrum (𝓞 F)}

theorem commute_diagonalPowerOnSet_univ {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)} (ϖ : (TameTaylorWilesSystems.Fv v)ˣ) (g : TameTaylorWilesSystems.Gv v m) :
    Commute (TameTaylorWilesSystems.diagonalPowerOnSet ϖ Finset.univ) g := by
  apply Units.ext
  show (TameTaylorWilesSystems.diagonalPowerOnSet ϖ Finset.univ).val * g.val = g.val * (TameTaylorWilesSystems.diagonalPowerOnSet ϖ Finset.univ).val
  ext a b
  simp [TameTaylorWilesSystems.diagonalPowerOnSet, TameTaylorWilesSystems.uniformiserDiagonal₂, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]

theorem commute_uniformizerDiagonal_univ (ϖ : ∀ i, (TameTaylorWilesSystems.Fv (w i))ˣ) (i : Fin q) (y : GQ w m) : Commute (NormFunctor.piQ ϖ i Finset.univ) y := by
  funext a
  show NormFunctor.piQ ϖ i Finset.univ a * y a = y a * NormFunctor.piQ ϖ i Finset.univ a
  unfold NormFunctor.piQ
  by_cases h : a = i
  · subst h; rw [Pi.mulSingle_eq_same]; exact commute_diagonalPowerOnSet_univ _ _
  · rw [Pi.mulSingle_eq_of_ne h, one_mul, mul_one]

end cen
end DoubledPlacesCentralElements
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq localToAdelicGL localComponentGL prodGL dbl Level transl)
open AdelicSymplecticBasics (Pl)
open NormFunctor (LvJ IsHyperspecialOutsideLevel MaximalCompactAtQ IwahoriPowerSubgroupPi GQ levelAwayFromPrime opS)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace TraceIdentityFullDegree
open T

theorem keyF_of (hI : CentralTranslationTrace.TrInv) (hU : CentralTranslationTrace.ElementarySymmetricIsCentral) (hS : CentralTranslationTrace.Scal) : TraceCorestrictionIdentities.KeyF := by
  intro L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp hm hG hJ hA hη hl Λ₂ 𝒬₂ ix₂ c₂ Pk₂ hD hG₂ hκ hix hcp hc
    n i j e u hj hE hu X Y hY x₂ z
  have hup := hU L l (q + q) m U Λ₂ (GLa L m) 𝒬₂ O A J (GLq L m) (AdelicGLBiSet L m) h η c₂ Pk₂ hm n (Fin.natAdd q i) e hE
  have hv : InvariantRing.val _ _ e * InvariantRing.val _ _ u = 1 := by rw [← map_mul, mul_comm, hu, map_one]
  have hA' : ∀ w, Pk₂.e n X (InvariantRing.val _ _ u • x₂) w =
      Pk₂.e n X x₂ ((𝒬₂.D n).j (NormFunctor.piQ (Λ₂.π n) (Fin.natAdd q i) Finset.univ) • w) := by
    intro w
    have := hup X (InvariantRing.val _ _ u • x₂) ((𝒬₂.D n).j (NormFunctor.piQ (Λ₂.π n) (Fin.natAdd q i) Finset.univ) • w)
    rw [smul_smul, hv, one_smul, inv_smul_smul] at this
    exact this.symm
  have hc0 : ∀ y, Commute ((𝒬₂.D n).j (NormFunctor.piQ (Λ₂.π n) (Fin.natAdd q i) Finset.univ)) ((𝒬₂.D n).j y) :=
    fun y => (DoubledPlacesCentralElements.commute_uniformizerDiagonal_univ _ _ y).map _
  have hL : TraceMapCharacterisation.trZ 𝒬₂ n Y (Pk₂.e n X (InvariantRing.val _ _ u • x₂)) z =
      TraceMapCharacterisation.trZ 𝒬₂ n Y (Pk₂.e n X x₂) ((𝒬₂.D n).j (NormFunctor.piQ (Λ₂.π n) (Fin.natAdd q i) Finset.univ) • z) := by
    unfold TraceMapCharacterisation.trZ
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hA', smul_smul, smul_smul, ((hc0 y).inv_right).eq]
  have hfi : ∀ k ∈ (𝒬₂.D n).lev (IwahoriPowerSubgroupPi (Λ₂.w n) m (l ^ n)), ∀ z, Pk₂.e n X x₂ (k • z) = Pk₂.e n X x₂ z :=
    (Pk₂.hC.rng n X (Pk₂.e n X x₂)).1 ⟨x₂, rfl⟩
  have hFi := hI L m l q U Λ Λ₂ 𝒬 𝒬₂ Jl ix ix₂ hG hG₂ hD _ n Y (Pk₂.e n X x₂) hY hfi
  rw [← CoefficientCastHom.toZ_ofZ z] at hL ⊢
  generalize CoefficientCastHom.ofZ z = g0 at hL ⊢
  have hR : ((𝒬.X n j).map fun g => TraceMapCharacterisation.trZ 𝒬₂ n Y (Pk₂.e n X x₂) (g⁻¹ • CoefficientCastHom.toZ g0)).sum =
      transl _ (opS ℤ (𝒬.X n j)) (fun g => TraceMapCharacterisation.trZ 𝒬₂ n Y (Pk₂.e n X x₂) (CoefficientCastHom.toZ g)) g0 := by
    rw [IntegralDuality.TranslationPushforwardHecke.transl_multisetSum_apply]
    congr 1
  obtain ⟨hv1, hv2, hv3, _, h1⟩ := hG.ops n j
  rw [hj] at hv1 hv2 hv3 h1
  have h1' : opS ℤ (𝒬.X n j) - dbl ℤ (localToAdelicGL (cP (Λ.w n i))) (SymplecticTransfer.IntegralGLSubgroup (cP (Λ.w n i)) (Fin m)) (UnitaryTraceFormula.tk (cP (Λ.w n i)) m m)⁻¹ ∈
      (Level.triv ℤ ((𝒬.D n).lev ⊥)).ideal := h1
  have hlm := DoubledPlacesCentralElements.loc_mem hG n hv1 hv2 hv3
  have hdb := DoubledPlacesCentralElements.dbl_cen (localToAdelicGL (cP (Λ.w n i))) (SymplecticTransfer.IntegralGLSubgroup (cP (Λ.w n i)) (Fin m)) ((𝒬.D n).lev ⊥)
    (UnitaryTraceFormula.tk (cP (Λ.w n i)) m m)⁻¹ (DoubledPlacesCentralElements.commute_tk_top_inv _) hlm
  rw [hR, IntegralDuality.TranslationPushforwardHecke.transl_congr (F := fun g => TraceMapCharacterisation.trZ 𝒬₂ n Y (Pk₂.e n X x₂) (CoefficientCastHom.toZ g)) h1' hFi,
    IntegralDuality.TranslationPushforwardHecke.transl_congr (F := fun g => TraceMapCharacterisation.trZ 𝒬₂ n Y (Pk₂.e n X x₂) (CoefficientCastHom.toZ g)) hdb hFi, ArithmeticGroupCohomology.transl_single, one_smul, hL]
  have e1 : (𝒬₂.D n).j (NormFunctor.piQ (Λ₂.π n) (Fin.natAdd q i) Finset.univ) • CoefficientCastHom.toZ g0 =
      CoefficientCastHom.toZ (g0 * ((𝒬₂.D n).j (NormFunctor.piQ (Λ₂.π n) (Fin.natAdd q i) Finset.univ))⁻¹) := by
    rw [← CoefficientCastHom.smul_toZ, inv_inv]
  have hd := hS L m l q U Λ Λ₂ 𝒬 𝒬₂ Jl ix ix₂ hG hG₂ hD n i
  have e2 : g0 * ((𝒬₂.D n).j (NormFunctor.piQ (Λ₂.π n) (Fin.natAdd q i) Finset.univ))⁻¹ =
      g0 * localToAdelicGL (cP (Λ.w n i)) (UnitaryTraceFormula.tk (cP (Λ.w n i)) m m)⁻¹ *
        (localToAdelicGL (cP (Λ.w n i)) (UnitaryTraceFormula.tk (cP (Λ.w n i)) m m) * ((𝒬₂.D n).j (NormFunctor.piQ (Λ₂.π n) (Fin.natAdd q i) Finset.univ))⁻¹) := by
    rw [map_inv]; group
  rw [e1, e2]
  exact hFi _ hd _

end TraceIdentityFullDegree
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory
open NormFunctor (IwahoriPowerSubgroupPi GQ)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace TopSymmetricCentralTranslation
open T

theorem firstS_all (m' : ℕ) : TameTaylorWilesSystems.firstS (m' + 1) ((Fin.last m').val + 1) = Finset.univ := by
  ext a; simp [TameTaylorWilesSystems.firstS, Fin.val_last]; omega

theorem esymm_top_eq_prod {R : Type} [CommRing R] (m' : ℕ) (t : Fin (m' + 1) → R) : NormFunctor.elementarySymmetricValue t (m' + 1) = ∏ a, t a := by
  unfold NormFunctor.elementarySymmetricValue
  have h2 : (Finset.univ : Finset (Fin (m' + 1))).powersetCard (m' + 1) = {Finset.univ} := by
    have := Finset.powersetCard_self (Finset.univ : Finset (Fin (m' + 1)))
    simpa using this
  rw [h2, Finset.sum_singleton]

theorem central_translation_trace_holds : CentralTranslationTrace.ElementarySymmetricIsCentral := by
  intro F _ _ l q m U Λ ℋ _ 𝒬 O A _ _ _ J Γ Z _ _ _ h η c Pk hm n i e hE X x z
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hdc : (𝒬.D n).IsDoubleCosetList (IwahoriPowerSubgroupPi (Λ.w n) (m' + 1) (l ^ n)) (NormFunctor.piQ (Λ.π n) i Finset.univ)
      {(𝒬.D n).j (NormFunctor.piQ (Λ.π n) i Finset.univ)} := by
    refine ⟨{NormFunctor.piQ (Λ.π n) i Finset.univ}, by simp, ?_, ?_⟩
    · intro y hy
      rw [Finset.mem_singleton] at hy
      subst hy
      exact ⟨1, one_mem _, 1, one_mem _, by simp⟩
    · intro k hk
      refine ⟨NormFunctor.piQ (Λ.π n) i Finset.univ, ⟨Finset.mem_singleton_self _, ?_⟩, fun y hy => Finset.mem_singleton.1 hy.1⟩
      rw [← (DoubledPlacesCentralElements.commute_uniformizerDiagonal_univ _ _ k).eq, inv_mul_cancel_left]
      exact hk
  have hu := Pk.hC.upOperator n X (i, Fin.last m') x z {(𝒬.D n).j (NormFunctor.piQ (Λ.π n) i Finset.univ)}
    (by rw [firstS_all]; exact hdc)
  rw [firstS_all] at hu
  rw [hE, esymm_top_eq_prod]
  simpa using hu

end TopSymmetricCentralTranslation
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq localToAdelicGL localComponentGL prodGL)
open AdelicSymplecticBasics (Pl)
open NormFunctor (LvJ GQ levelAwayFromPrime)
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace ScalarElementComponents
open T

theorem sc_mem {L : Fld} [NumberField L] {m : ℕ} (v : Pl L) (π : (TameTaylorWilesSystems.Fv v)ˣ) (hπ : TameTaylorWilesSystems.Unif π) :
    UnitaryTraceFormula.tk v m m * (TameTaylorWilesSystems.diagonalPowerOnSet π Finset.univ)⁻¹ ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin m) := by
  have e : UnitaryTraceFormula.tk v m m * (TameTaylorWilesSystems.diagonalPowerOnSet π Finset.univ)⁻¹ = SymplecticTransfer.dg (fun _ => SymplecticTransfer.unif v * π⁻¹) := by
    rw [mul_inv_eq_iff_eq_mul]
    apply Units.ext
    ext a b
    simp [UnitaryTraceFormula.tk, SymplecticTransfer.tμ, SymplecticTransfer.diagonalGL_val, TameTaylorWilesSystems.diagonalPowerOnSet, TameTaylorWilesSystems.uniformiserDiagonal₂, Matrix.diagonal_apply]
  rw [e]
  refine SymplecticTransfer.diagonal_mem_integralGL_iff.2 fun _ => ?_
  have h1 := SymplecticTransfer.norm_of_val v hπ
  rw [Units.val_mul, norm_mul, SymplecticTransfer.norm_unif, Units.val_inv_eq_inv_val, norm_inv, h1, zpow_neg_one, inv_inv]
  exact inv_mul_cancel₀ (SymplecticTransfer.residueCard_ne_zero₄ v)


section
variable {L : Fld} [NumberField L] [IsCMField L] {m l q : ℕ} {U : Ultrafilter ℕ} {Λ₂ : AuxiliaryLocalData L l (q + q) U}
  {𝒬₂ : GlobalLevelData Λ₂ m (GLa L m)} {Jl : LvJ L m} {ix₂ : ∀ n, 𝒬₂.I n → Pl L × ℕ × Bool}

theorem component_localEmbedding (hG₂ : GeneralLinearGlobalData 𝒬₂ Jl ix₂) (n : ℕ) (y : GQ (Λ₂.w n) m) (a : Fin (q + q)) :
    localComponentGL (Λ₂.w n a) ((𝒬₂.D n).j y) = y a := by
  rw [← hG₂.proj, (𝒬₂.D n).pj]

theorem component_central_uniformizer_eq_one_of_ne (hG₂ : GeneralLinearGlobalData 𝒬₂ Jl ix₂) (n : ℕ) (a₀ : Fin (q + q)) {w : Pl L} (hw : w ≠ Λ₂.w n a₀) :
    localComponentGL w ((𝒬₂.D n).j (NormFunctor.piQ (Λ₂.π n) a₀ Finset.univ)) = 1 := by
  by_cases h : ∃ a, Λ₂.w n a = w
  · obtain ⟨a, rfl⟩ := h
    rw [component_localEmbedding hG₂]
    unfold NormFunctor.piQ
    exact Pi.mulSingle_eq_of_ne (fun e => hw (by rw [e])) _
  · exact hG₂.emb n _ w fun a e => h ⟨a, e.symm⟩

end

theorem scal : CentralTranslationTrace.Scal := by
  intro L _ _ m l q U Λ Λ₂ 𝒬 𝒬₂ Jl ix ix₂ hG hG₂ hD n i
  obtain ⟨hv, -, -⟩ := hD.snd n i
  have hsep : ∀ a, cP (Λ.w n i) ≠ Λ.w n a := hD.sep n i
  rw [hv] at hsep ⊢
  have jumpPattern_of_ne : ∀ w, w ≠ Λ₂.w n (Fin.natAdd q i) → localComponentGL w (localToAdelicGL (Λ₂.w n (Fin.natAdd q i)) (UnitaryTraceFormula.tk _ m m) *
      ((𝒬₂.D n).j (NormFunctor.piQ (Λ₂.π n) (Fin.natAdd q i) Finset.univ))⁻¹) = 1 := by
    intro w hw
    rw [map_mul, map_inv, DoubledPlacesCentralElements.cmp_loc_ne hw, component_central_uniformizer_eq_one_of_ne hG₂ n _ hw, inv_one, one_mul]
  refine Subgroup.mem_inf.2 ⟨?_, ?_⟩
  · rw [hG.K]
    show _ ∈ prodGL _
    refine DoubledPlacesCentralElements.mem_prod.2 fun w => ?_
    by_cases hw : w = Λ₂.w n (Fin.natAdd q i)
    · rw [hw, map_mul, map_inv, DoubledPlacesCentralElements.cmp_loc, component_localEmbedding hG₂, if_neg (hG₂.off n _).1, (hG₂.off n _).2]
      unfold NormFunctor.piQ
      rw [Pi.mulSingle_eq_same]
      exact sc_mem _ _ (Λ₂.tw n _).unif
    · rw [jumpPattern_of_ne w hw]
      exact one_mem _
  · refine Subgroup.mem_comap.2 (Subgroup.mem_bot.2 (funext fun a => ?_))
    rw [hG.proj]
    exact jumpPattern_of_ne _ fun e => hsep a e.symm
end ScalarElementComponents
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq localToAdelicGL localComponentGL prodGL)
open AdelicSymplecticBasics (Pl)
open NormFunctor (LvJ GQ MaximalCompactAtQ IwahoriPowerSubgroupPi levelAwayFromPrime)
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace TraceInvariance
open T

theorem reindex {G W : Type} [Group G] [AddCommMonoid W] (Y : Finset G) (K1 : Subgroup G) (c : G) (φ : G → W)
    (hφ : ∀ y ∈ Y, ∀ κ ∈ K1, φ (y * κ) = φ y) (hu : ∀ y ∈ Y, ∃! y', y' ∈ Y ∧ y'⁻¹ * (c * y) ∈ K1)
    (hu2 : ∀ y ∈ Y, ∃! y', y' ∈ Y ∧ y'⁻¹ * y ∈ K1) : ∑ y ∈ Y, φ (c * y) = ∑ y ∈ Y, φ y := by
  let σ : G → G := fun y => if h : y ∈ Y then (hu y h).exists.choose else y
  have hσ : ∀ y ∈ Y, σ y ∈ Y ∧ (σ y)⁻¹ * (c * y) ∈ K1 := fun y h => by
    simp only [σ, dif_pos h]; exact (hu y h).exists.choose_spec
  have step1 : ∀ y ∈ Y, φ (c * y) = φ (σ y) := by
    intro y h
    have := hφ (σ y) (hσ y h).1 _ (hσ y h).2
    rw [mul_inv_cancel_left] at this
    exact this
  rw [Finset.sum_congr rfl step1]
  have inj : Set.InjOn σ Y := by
    intro y₁ h₁ y₂ h₂ e
    have a1 := (hσ y₁ h₁).2
    have a2 := (hσ y₂ h₂).2
    rw [e] at a1
    have e' : ((σ y₂)⁻¹ * (c * y₁))⁻¹ * ((σ y₂)⁻¹ * (c * y₂)) = y₁⁻¹ * y₂ := by group
    have h3 : y₁⁻¹ * y₂ ∈ K1 := e' ▸ K1.mul_mem (K1.inv_mem a1) a2
    exact (hu2 y₂ h₂).unique ⟨h₁, h3⟩ ⟨h₂, by simp⟩
  have himg : Y.image σ = Y := Finset.eq_of_subset_of_card_le
    (fun x hx => by obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx; exact (hσ y hy).1)
    (by rw [Finset.card_image_of_injOn inj])
  rw [← Finset.sum_image inj, himg]

theorem trInv : CentralTranslationTrace.TrInv := by
  intro L _ _ m l q U Λ Λ₂ 𝒬 𝒬₂ Jl ix ix₂ hG hG₂ hD V _ n Y f hY hf k hk g
  have hF : ∀ k' ∈ (𝒬₂.D n).lev (IwahoriPowerSubgroupPi (Λ₂.w n) m (l ^ n)), ∀ x, f (CoefficientCastHom.toZ (x * k')) = f (CoefficientCastHom.toZ x) := by
    intro k' hk' x
    rw [← CoefficientCastHom.smul_toZ]
    exact hf _ (inv_mem hk') _
  have hK1 : ∀ κ ∈ IwahoriPowerSubgroupPi (Λ₂.w n) m (l ^ n), (𝒬₂.D n).j κ ∈ (𝒬₂.D n).lev (IwahoriPowerSubgroupPi (Λ₂.w n) m (l ^ n)) :=
    fun κ hκ => NormFunctor.InvariantFunctionsHeckeSums.j_mem_lev _ (NormFunctor.TameFreeAction.iwahoriPowerSubgroupPi_le_iwQ.trans NormFunctor.TameFreeAction.IwQ_le_maximalCompactAtQ) hκ
  obtain ⟨hkK, hkp⟩ := Subgroup.mem_inf.1 hk
  have hkp' : (𝒬.D n).p k = 1 := Subgroup.mem_bot.1 (Subgroup.mem_comap.1 hkp)
  have hK2 : 𝒬₂.K = 𝒬.K := by rw [hG.K, hG₂.K]
  have hkK₂ : k ∈ 𝒬₂.K := hK2 ▸ hkK
  have hcK : (𝒬₂.D n).p k ∈ MaximalCompactAtQ (Λ₂.w n) m := (𝒬₂.D n).pK k hkK₂
  have hc1 : ∀ a, (𝒬₂.D n).p k (Fin.castAdd q a) = 1 := by
    intro a
    obtain ⟨h, -, -⟩ := hD.fst n a
    rw [hG₂.proj, ← h, ← hG.proj, hkp']
    rfl
  have hk₂p : (𝒬₂.D n).p (k * ((𝒬₂.D n).j ((𝒬₂.D n).p k))⁻¹) = 1 := by
    rw [map_mul, map_inv, (𝒬₂.D n).pj, mul_inv_cancel]
  have hk₂ : k * ((𝒬₂.D n).j ((𝒬₂.D n).p k))⁻¹ ∈ (𝒬₂.D n).lev (IwahoriPowerSubgroupPi (Λ₂.w n) m (l ^ n)) :=
    Subgroup.mem_inf.2 ⟨(𝒬₂.K).mul_mem hkK₂ ((𝒬₂.K).inv_mem ((𝒬₂.D n).jK _ hcK)),
      Subgroup.mem_comap.2 (by rw [hk₂p]; exact one_mem _)⟩
  have hterm : ∀ y, f (CoefficientCastHom.toZ (g * k * (𝒬₂.D n).j y)) = f (CoefficientCastHom.toZ (g * (𝒬₂.D n).j ((𝒬₂.D n).p k * y))) := by
    intro y
    have e : g * k * (𝒬₂.D n).j y = g * (𝒬₂.D n).j ((𝒬₂.D n).p k * y) * (k * ((𝒬₂.D n).j ((𝒬₂.D n).p k))⁻¹) := by
      have hc := ((𝒬₂.D n).cm _ ((𝒬₂.D n).p k * y) hk₂p).eq
      rw [mul_assoc g ((𝒬₂.D n).j _) _, ← hc, map_mul]
      group
    rw [e, hF _ hk₂]
  unfold TraceMapCharacterisation.trZ
  simp_rw [CoefficientCastHom.smul_toZ]
  rw [Finset.sum_congr rfl fun y _ => hterm y]
  refine reindex Y (IwahoriPowerSubgroupPi (Λ₂.w n) m (l ^ n)) ((𝒬₂.D n).p k) (fun y => f (CoefficientCastHom.toZ (g * (𝒬₂.D n).j y))) ?_ ?_ ?_
  · intro y _ κ hκ
    show f (CoefficientCastHom.toZ (g * (𝒬₂.D n).j (y * κ))) = f (CoefficientCastHom.toZ (g * (𝒬₂.D n).j y))
    rw [map_mul, ← mul_assoc]
    exact hF _ (hK1 κ hκ) _
  · intro y hy
    obtain ⟨hyK, hy1⟩ := hY.1 y hy
    exact hY.2 _ (mul_mem hcK hyK) fun a => by rw [Pi.mul_apply, hc1, hy1, one_mul]
  · intro y hy
    exact hY.2 y (hY.1 y hy).1 (hY.1 y hy).2

end TraceInvariance
end Classicality
end
end
section

noncomputable section
namespace Classicality
namespace TraceCorestrictionIdentities

theorem keyF_holds : KeyF := TraceIdentityFullDegree.keyF_of TraceInvariance.trInv TopSymmetricCentralTranslation.central_translation_trace_holds ScalarElementComponents.scal

end TraceCorestrictionIdentities

theorem CentralTranslationTrace.trInv_holds : CentralTranslationTrace.TrInv := TraceInvariance.trInv
theorem CentralTranslationTrace.elementarySymmetricIsCentral_holds : CentralTranslationTrace.ElementarySymmetricIsCentral := TopSymmetricCentralTranslation.central_translation_trace_holds
theorem CentralTranslationTrace.scal_holds : CentralTranslationTrace.Scal := ScalarElementComponents.scal

end Classicality

end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq)
open NormFunctor (MaximalCompactAtQ IwahoriPowerSubgroupPi GQ)
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace TraceNaturalityComponents
open TraceMapCharacterisation
section
variable {A R Γ : Type} [CommRing A] [CommRing R] [Group Γ] {C G : ModuleCat.{0} A ⥤ Rep.{0} R Γ} {I : Ideal R}
theorem gcSurj (hG : G = C ⋙ idealQuotientRepFunctor I) {X : ModuleCat.{0} A} (e : ((C.obj X).V ⧸ (I • ⊤ : Submodule R (C.obj X).V)) = (G.obj X).V)
    (v : (G.obj X).V) : ∃ x, cast e (Submodule.Quotient.mk x) = v := by
  subst hG
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective (I • ⊤ : Submodule R (C.obj X).V) v
  exact ⟨x, hx⟩
theorem gcMap (hG : G = C ⋙ idealQuotientRepFunctor I) {X Y : ModuleCat.{0} A} (f : X ⟶ Y)
    (e : ((C.obj X).V ⧸ (I • ⊤ : Submodule R (C.obj X).V)) = (G.obj X).V)
    (e' : ((C.obj Y).V ⧸ (I • ⊤ : Submodule R (C.obj Y).V)) = (G.obj Y).V) (x : (C.obj X).V) :
    (G.map f).hom (cast e (Submodule.Quotient.mk x)) = cast e' (Submodule.Quotient.mk ((C.map f).hom x)) := by
  subst hG; rfl
theorem gcRho (hG : G = C ⋙ idealQuotientRepFunctor I) {X : ModuleCat.{0} A} (e : ((C.obj X).V ⧸ (I • ⊤ : Submodule R (C.obj X).V)) = (G.obj X).V)
    (γ : Γ) (x : (C.obj X).V) : (G.obj X).ρ γ (cast e (Submodule.Quotient.mk x)) = cast e (Submodule.Quotient.mk ((C.obj X).ρ γ x)) := by
  subst hG; rfl
theorem castMap (J : Ideal A) {X Y : ModuleCat.{0} A} (f : X ⟶ Y) {k k' : ℕ} (h : k' = k) (a : (moduleReductionFunctor (J ^ k')).obj X) :
    ((moduleReductionFunctor (J ^ k)).map f).hom (cast (congrArg (fun k => ((moduleReductionFunctor (J ^ k)).obj X : Type)) h) a) =
      cast (congrArg (fun k => ((moduleReductionFunctor (J ^ k)).obj Y : Type)) h) (((moduleReductionFunctor (J ^ k')).map f).hom a) := by
  subst h; rfl
end
section
variable {F : Type} [Field F] [NumberField F] {l q m : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {ℋ : Type} [Group ℋ]
  {𝒬 : GlobalLevelData Λ m ℋ} {A Γ : Type} [CommRing A] [Group Γ] {J : Ideal A} {𝒞 ℰ : PrimeToPFunctor A Γ U (𝒬.R J)} {M : ℕ → ℕ} {P : ∀ n, PlaceRankIndex q m → 𝒬.R J n}
  (hE : IsElim 𝒞 ℰ M (𝒬.δ J) P)
theorem clsSurj (n : ℕ) (X : ModuleCat.{0} A) (v : ((ℰ.F n).obj X).V) : ∃ x, eliminationClass hE n X x = v := gcSurj (hE.F n) _ v
theorem clsMap (n : ℕ) {X Y : ModuleCat.{0} A} (f : X ⟶ Y) (x) : ((ℰ.F n).map f).hom (eliminationClass hE n X x) = eliminationClass hE n Y (((𝒞.F n).map f).hom x) :=
  gcMap (hE.F n) f _ _ x
theorem clsRho (n : ℕ) (X : ModuleCat.{0} A) (γ : Γ) (x) : ((ℰ.F n).obj X).ρ γ (eliminationClass hE n X x) = eliminationClass hE n X (((𝒞.F n).obj X).ρ γ x) :=
  gcRho (hE.F n) _ γ x
end
section
variable {L : Fld} [NumberField L] [IsCMField L] {m l q h : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U} {Λ₂ : AuxiliaryLocalData L l (q + q) U}
  {𝒬 : GlobalLevelData Λ m (GLa L m)} {𝒬₂ : GlobalLevelData Λ₂ m (GLa L m)} {O A : Type} [CommRing O] [CommRing A] [Algebra O A] {J : Ideal A}
  {η : Fin h → A} {c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m} {c₂ : ℕ → PlaceRankIndex (q + q) m → Fin h → LaurentRingAtQ O (q + q) m} {hD : IsDbl Λ Λ₂}
  {Pk : CochainPackage 𝒬 J (GLq L m) (AdelicGLBiSet L m) η c} {Pk₂ : CochainPackage 𝒬₂ J (GLq L m) (AdelicGLBiSet L m) η c₂}
  {τ : ∀ n X, ((Pk.𝒟.F n).obj X).V →+ ((Pk₂.𝒟.F n).obj X).V} {τ' : ∀ n X, ((Pk₂.𝒟.F n).obj X).V →+ ((Pk.𝒟.F n).obj X).V}
theorem coeffCast_naturality (n : ℕ) {X Y : ModuleCat.{0} A} (f : X ⟶ Y) (a : CoefficientReduction Λ₂ J n X) :
    ((moduleReductionFunctor (J ^ Λ.κ n)).map f).hom (TraceMapCharacterisation.xc hD J n X a) = TraceMapCharacterisation.xc hD J n Y (((moduleReductionFunctor (J ^ Λ₂.κ n)).map f).hom a) :=
  castMap J f (congrFun hD.κ n) a
theorem trMap (n : ℕ) {X Y : ModuleCat.{0} A} (f : X ⟶ Y) (Yr : Finset (GQ (Λ₂.w n) m)) (x₂) (z : AdelicGLBiSet L m) :
    ((moduleReductionFunctor (J ^ Λ₂.κ n)).map f).hom (TraceMapCharacterisation.trZ 𝒬₂ n Yr (Pk₂.e n X x₂) z) = TraceMapCharacterisation.trZ 𝒬₂ n Yr (Pk₂.e n Y (((Pk₂.𝒞.F n).map f).hom x₂)) z := by
  unfold TraceMapCharacterisation.trZ; rw [map_sum]; exact Finset.sum_congr rfl fun y _ => (Pk₂.hC.nat n f x₂ _).symm
theorem smulComm (γ : GLq L m) (g : GLa L m) (z : AdelicGLBiSet L m) : g • γ • z = γ • g • z :=
  mul_assoc (ArithmeticGroupCohomology.rationalToAdelicGL₅ L m γ) (show GLa L m from z) (MonoidHom.id (GLa L m) g)⁻¹
theorem trRho (n : ℕ) (X : ModuleCat.{0} A) (Yr : Finset (GQ (Λ₂.w n) m)) (x₂) (γ : GLq L m) (z : AdelicGLBiSet L m) :
    TraceMapCharacterisation.trZ 𝒬₂ n Yr (Pk₂.e n X (((Pk₂.𝒞.F n).obj X).ρ γ x₂)) z = TraceMapCharacterisation.trZ 𝒬₂ n Yr (Pk₂.e n X x₂) (γ⁻¹ • z) := by
  unfold TraceMapCharacterisation.trZ; exact Finset.sum_congr rfl fun y _ => by rw [Pk₂.hC.act, smulComm]
set_option maxHeartbeats 1000000 in
theorem transferUp_naturality (hT : TraceMapCharacterisation.IsTr hD Pk Pk₂ τ τ') (n : ℕ) {X Y : ModuleCat.{0} A} (f : X ⟶ Y) (v) :
    τ n Y (((Pk.𝒟.F n).map f).hom v) = ((Pk₂.𝒟.F n).map f).hom (τ n X v) := by
  obtain ⟨Yr, hY⟩ := hT.rep n
  obtain ⟨x0, hx0⟩ := (Pk.hD.rng n X (Pk.i n X v)).1 ⟨v, rfl⟩
  obtain ⟨x, rfl⟩ := clsSurj Pk.hE n X x0
  obtain ⟨x₂, hx₂⟩ := hT.onto n X Yr hY x
  have h1 := hT.up n X Yr hY v x x₂ hx0.symm hx₂
  have h2 : Pk.i n Y (((Pk.𝒟.F n).map f).hom v) = ∑ w, Pk.s n w Y (eliminationClass Pk.hE n Y (((Pk.𝒞.F n).map f).hom x)) := by
    rw [Pk.hD.nat, ← hx0, map_sum]
    exact Finset.sum_congr rfl fun w _ => by rw [← Pk.hD.s_nat, clsMap]
  have h3 : ∀ z, Pk.e n Y (((Pk.𝒞.F n).map f).hom x) z =
      TraceMapCharacterisation.xc hD J n Y (TraceMapCharacterisation.trZ 𝒬₂ n Yr (Pk₂.e n Y (((Pk₂.𝒞.F n).map f).hom x₂)) z) := fun z => by
    rw [Pk.hC.nat, hx₂, coeffCast_naturality, trMap]
  have h4 := hT.up n Y Yr hY _ _ _ h2 h3
  apply Pk₂.hD.inj n Y
  rw [h4, Pk₂.hD.nat, h1, map_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← clsMap Pk₂.hE n f x₂]
  exact Pk₂.hD.s_nat n w f _
set_option maxHeartbeats 1000000 in
theorem transferUp_equivariant (hT : TraceMapCharacterisation.IsTr hD Pk Pk₂ τ τ') (n : ℕ) (X : ModuleCat.{0} A) (γ : GLq L m) (v) :
    τ n X (((Pk.𝒟.F n).obj X).ρ γ v) = ((Pk₂.𝒟.F n).obj X).ρ γ (τ n X v) := by
  obtain ⟨Yr, hY⟩ := hT.rep n
  obtain ⟨x0, hx0⟩ := (Pk.hD.rng n X (Pk.i n X v)).1 ⟨v, rfl⟩
  obtain ⟨x, hx⟩ := clsSurj Pk.hE n X x0
  rw [← hx] at hx0
  obtain ⟨x₂, hx₂⟩ := hT.onto n X Yr hY x
  have h1 := hT.up n X Yr hY v x x₂ hx0.symm hx₂
  have h2 : Pk.i n X (((Pk.𝒟.F n).obj X).ρ γ v) = ∑ w, Pk.s n w X (eliminationClass Pk.hE n X (((Pk.𝒞.F n).obj X).ρ γ x)) := by
    rw [Pk.hD.rho, ← hx0, map_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← clsRho Pk.hE n X γ x]
    exact (Pk.hD.s_rho n w X γ _).symm
  have h3 : ∀ z, Pk.e n X (((Pk.𝒞.F n).obj X).ρ γ x) z =
      TraceMapCharacterisation.xc hD J n X (TraceMapCharacterisation.trZ 𝒬₂ n Yr (Pk₂.e n X (((Pk₂.𝒞.F n).obj X).ρ γ x₂)) z) := fun z => by
    rw [Pk.hC.act, hx₂, trRho]
  have h4 := hT.up n X Yr hY _ _ _ h2 h3
  apply Pk₂.hD.inj n X
  rw [h4, Pk₂.hD.rho, h1, map_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← clsRho Pk₂.hE n X γ x₂]
  exact Pk₂.hD.s_rho n w X γ _
end
end TraceNaturalityComponents
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq)
open NormFunctor (MaximalCompactAtQ IwahoriPowerSubgroupPi GQ)
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace TraceNaturalTransformations
open TraceNaturalityComponents
section
variable {L : Fld} [NumberField L] [IsCMField L] {m l q h : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U} {Λ₂ : AuxiliaryLocalData L l (q + q) U}
  {𝒬 : GlobalLevelData Λ m (GLa L m)} {𝒬₂ : GlobalLevelData Λ₂ m (GLa L m)} {O A : Type} [CommRing O] [CommRing A] [Algebra O A] {J : Ideal A}
  {η : Fin h → A} {c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m} {c₂ : ℕ → PlaceRankIndex (q + q) m → Fin h → LaurentRingAtQ O (q + q) m} {hD : IsDbl Λ Λ₂}
  {Pk : CochainPackage 𝒬 J (GLq L m) (AdelicGLBiSet L m) η c} {Pk₂ : CochainPackage 𝒬₂ J (GLq L m) (AdelicGLBiSet L m) η c₂}
  {τ : ∀ n X, ((Pk.𝒟.F n).obj X).V →+ ((Pk₂.𝒟.F n).obj X).V} {τ' : ∀ n X, ((Pk₂.𝒟.F n).obj X).V →+ ((Pk.𝒟.F n).obj X).V}
set_option maxHeartbeats 1000000 in
theorem natDn (hT : TraceMapCharacterisation.IsTr hD Pk Pk₂ τ τ') (n : ℕ) {X Y : ModuleCat.{0} A} (f : X ⟶ Y) (v₂) :
    τ' n Y (((Pk₂.𝒟.F n).map f).hom v₂) = ((Pk.𝒟.F n).map f).hom (τ' n X v₂) := by
  obtain ⟨Yr, hY⟩ := hT.rep n
  obtain ⟨x₂, hx₂⟩ := clsSurj Pk₂.hE n X (Pk₂.i n X v₂)
  obtain ⟨x, hx⟩ := hT.tr n X Yr hY x₂
  have h1 := hT.dn n X Yr hY v₂ x₂ x hx₂.symm hx
  have h2 : Pk₂.i n Y (((Pk₂.𝒟.F n).map f).hom v₂) = eliminationClass Pk₂.hE n Y (((Pk₂.𝒞.F n).map f).hom x₂) := by
    rw [Pk₂.hD.nat, ← hx₂, clsMap]
  have h3 : ∀ z, Pk.e n Y (((Pk.𝒞.F n).map f).hom x) z =
      TraceMapCharacterisation.xc hD J n Y (TraceMapCharacterisation.trZ 𝒬₂ n Yr (Pk₂.e n Y (((Pk₂.𝒞.F n).map f).hom x₂)) z) := fun z => by
    rw [Pk.hC.nat, hx, coeffCast_naturality, trMap]
  have h4 := hT.dn n Y Yr hY _ _ _ h2 h3
  apply Pk.hD.inj n Y
  rw [h4, Pk.hD.nat, h1, clsMap]
set_option maxHeartbeats 1000000 in
theorem transferDown_equivariant (hT : TraceMapCharacterisation.IsTr hD Pk Pk₂ τ τ') (n : ℕ) (X : ModuleCat.{0} A) (γ : GLq L m) (v₂) :
    τ' n X (((Pk₂.𝒟.F n).obj X).ρ γ v₂) = ((Pk.𝒟.F n).obj X).ρ γ (τ' n X v₂) := by
  obtain ⟨Yr, hY⟩ := hT.rep n
  obtain ⟨x₂, hx₂⟩ := clsSurj Pk₂.hE n X (Pk₂.i n X v₂)
  obtain ⟨x, hx⟩ := hT.tr n X Yr hY x₂
  have h1 := hT.dn n X Yr hY v₂ x₂ x hx₂.symm hx
  have h2 : Pk₂.i n X (((Pk₂.𝒟.F n).obj X).ρ γ v₂) = eliminationClass Pk₂.hE n X (((Pk₂.𝒞.F n).obj X).ρ γ x₂) := by
    rw [Pk₂.hD.rho, ← hx₂, clsRho]
  have h3 : ∀ z, Pk.e n X (((Pk.𝒞.F n).obj X).ρ γ x) z =
      TraceMapCharacterisation.xc hD J n X (TraceMapCharacterisation.trZ 𝒬₂ n Yr (Pk₂.e n X (((Pk₂.𝒞.F n).obj X).ρ γ x₂)) z) := fun z => by
    rw [Pk.hC.act, hx, trRho]
  have h4 := hT.dn n X Yr hY _ _ _ h2 h3
  apply Pk.hD.inj n X
  rw [h4, Pk.hD.rho, h1, clsRho]
theorem isIntertwined_natural_fst (hT : TraceMapCharacterisation.IsTr hD Pk Pk₂ τ τ') : SemilinearNatMap Pk.𝒟 Pk₂.𝒟 (IsIntertwined τ) τ :=
  ⟨fun n _ _ f v => transferUp_naturality hT n f v, fun n X γ v => transferUp_equivariant hT n X γ v, fun n X r r' v hr => hr X v⟩
theorem isIntertwined_natural_snd (hT : TraceMapCharacterisation.IsTr hD Pk Pk₂ τ τ') : SemilinearNatMap Pk₂.𝒟 Pk.𝒟 (IsIntertwined τ') τ' :=
  ⟨fun n _ _ f v => natDn hT n f v, fun n X γ v => transferDown_equivariant hT n X γ v, fun n X r r' v hr => hr X v⟩
end
end TraceNaturalTransformations
end Classicality
end
end
section

namespace Classicality
namespace TraceMapCharacterisation
theorem trNat_holds : TrNat := by
  intro L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp hm hG hJ hA hη hl Λ₂ 𝒬₂ ix₂ c₂ Pk₂ hD hG₂ hκ hix hcp hc τ τ' hT
  exact ⟨TraceNaturalTransformations.isIntertwined_natural_fst hT, TraceNaturalTransformations.isIntertwined_natural_snd hT⟩
theorem invariantMapsConstruction_of (h₁ : TrEx) (h₃ : TrComp) (h₄ : TrCorQ) (h₅ : TrCorE) : InvariantMapsStatements.InvariantMapsConstruction := asm h₁ trNat_holds h₃ h₄ h₅
end TraceMapCharacterisation
end Classicality

end
section

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace TracePreservingOperators
theorem scalarsPreserveTrace_holds : ScalarsPreserveTrace := TracePreservingScalars.scalarsPreserveTrace₂
end TracePreservingOperators
namespace TraceMapCharacterisation
theorem trComp_holds : TrComp := TraceClassMapLinearity.trComp_of (TraceIdentityFromHecke.trKey_of TraceHeckeCompatibility.traceHeckeIdentity_holds)
theorem trCorQ_holds : TrCorQ :=
  PrefixProductPreservesTrace.trCorQ_of TracePreservingOperators.scalarsPreserveTrace_holds TracePreservingOperators.diamondsPreserveTrace_holds HeckeProductPreservesTrace.uPres_holds TracePreservingOperators.genOp_holds
end TraceMapCharacterisation
namespace TraceMapExistence
theorem trEx : TraceMapCharacterisation.TrEx :=
  TraceMapCharacterisation.trEx_of' TraceRelations.trGenQ_holds TraceRelations.trGenC_holds
    (WeylTraceFromKernel.weylOperatorsCommuteTrace_of_ker (TraceRepresentativeProperties.trKer_holds TraceRepresentativeProperties.trIn_holds TraceRelations.trGenQ_holds TraceRelations.trGenC_holds))
    (TraceRepresentativeProperties.trUp_holds IwahoriTrace.weylIwahoriTraceOfNormLift_holds IwahoriTrace.iwGenE_holds)
theorem invariantMapsConstruction_of_keyT (hKT : TraceCorestrictionIdentities.KeyT) : InvariantMapsStatements.InvariantMapsConstruction :=
  TraceMapCharacterisation.invariantMapsConstruction_of trEx TraceMapCharacterisation.trComp_holds TraceMapCharacterisation.trCorQ_holds (TraceCorestrictionIdentities.trCorE_of hKT TraceCorestrictionIdentities.keyF_holds)
end TraceMapExistence
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory IsDedekindDomain
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq localToAdelicGL localComponentGL)
open NormFunctor (LvJ MaximalCompactAtQ IwahoriPowerSubgroupPi GQ HyperspecialFactorData piQ)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace ConjugatePlaceTraceIdentity
open T LocalTraceIdentities ConjugatePlaceLevelTrace ConjugatePlaceHeckeSum CoefficientCastHom BottomLevelComparison

theorem key_c : KeyC := by
  intro L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp hm hG hJ hA hη hl Λ₂ 𝒬₂ ix₂ c₂ Pk₂ hD hG₂ hκ hix
    hcp hc n i k j hj Xm hXm X Y hY x₂ z
  have hL : ∀ Mx : Multiset (GLa L m), (Mx.map fun g => TraceMapCharacterisation.trZ 𝒬₂ n Y (Pk₂.e n X x₂) (g⁻¹ • z)).sum =
      (Mx.map fun g => trF Pk₂ n X Y x₂ (ofZ z * g)).sum := by
    intro Mx
    congr 1
  have h1 := (hG.ops n j).2.2.2.2
  rw [hj] at h1
  obtain ⟨e, -⟩ := hD.snd n i
  simp only [if_true] at h1
  rw [e] at h1
  rw [hL, hL, ← IntegralDuality.TranslationPushforwardHecke.transl_multisetSum_apply (𝒬.X n j) (trF Pk₂ n X Y x₂) (ofZ z),
    IntegralDuality.TranslationPushforwardHecke.transl_congr h1 (tr_bot hG hG₂ hD Pk₂ n X hY x₂),
    dbl_sum hG₂ n i k _ (fun c hc g => traceFunction_mul_conjugateCompact Pk₂ n X hY x₂ hc g) hXm]
end ConjugatePlaceTraceIdentity
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory IsDedekindDomain
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq)
open NormFunctor (LvJ MaximalCompactAtQ IwahoriPowerSubgroupPi GQ HyperspecialFactorData piQ fixedVectors₂ hkG)
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace AuxiliaryPlaceLevelSubgroup
open T LocalTraceIdentities ConjugatePlaceHeckeData

section
variable {L : Fld} [NumberField L] [IsCMField L] {m l q : ℕ} {U : Ultrafilter ℕ} {Λ₂ : AuxiliaryLocalData L l (q + q) U}
  {𝒬₂ : GlobalLevelData Λ₂ m (GLa L m)}

def TrivialAtAuxiliaryPlaces (Λ₂ : AuxiliaryLocalData L l (q + q) U) (m n : ℕ) : Subgroup (GQ (Λ₂.w n) m) := Subgroup.pi (Set.range (Fin.castAdd q)) fun _ => ⊥

theorem mem_trivialAtAuxiliaryPlaces_iff {n : ℕ} {a : GQ (Λ₂.w n) m} : a ∈ TrivialAtAuxiliaryPlaces Λ₂ m n ↔ ∀ i, a (Fin.castAdd q i) = 1 := by
  unfold TrivialAtAuxiliaryPlaces
  rw [Subgroup.mem_pi]
  refine ⟨fun h i => Subgroup.mem_bot.1 (h _ ⟨i, rfl⟩), ?_⟩
  rintro h _ ⟨i, rfl⟩
  exact Subgroup.mem_bot.2 (h i)

def conjugatePlaceComponents (𝒬₂ : GlobalLevelData Λ₂ m (GLa L m)) (n : ℕ) : GLa L m →* GQ (wc Λ₂ n) m where
  toFun h i := (𝒬₂.D n).p h (Fin.natAdd q i)
  map_one' := by funext i; simp
  map_mul' a b := by funext i; simp

theorem emb_inj (n : ℕ) : Function.Injective (emb Λ₂ m n) := fun a b h => by
  funext i
  have := congrFun h (Fin.natAdd q i)
  rwa [emb_r, emb_r] at this

theorem emb_mem_conjugateCompact_iff {n : ℕ} {x : GQ (wc Λ₂ n) m} : emb Λ₂ m n x ∈ MaximalCompactAtConjugatePlaces Λ₂ m n ↔ x ∈ MaximalCompactAtQ (wc Λ₂ n) m := by
  rw [ConjugatePlaceLevelTrace.mem_conjugateCompact_iff]
  constructor
  · rintro ⟨h, -⟩
    rw [NormFunctor.AntitoneHeckeRelation.pi_mem] at h ⊢
    intro i
    have := h (Fin.natAdd q i)
    rwa [emb_r] at this
  · intro h
    refine ⟨emb_mem (H := fun a => TameTaylorWilesSystems.Kx (Λ₂.w n a) m) h, fun i => emb_l Λ₂ m n x i⟩

theorem eq_emb_of_mem_conjugateCompact {n : ℕ} {c : GQ (Λ₂.w n) m} (hc : c ∈ MaximalCompactAtConjugatePlaces Λ₂ m n) : c = emb Λ₂ m n fun i => c (Fin.natAdd q i) := by
  obtain ⟨-, h1⟩ := ConjugatePlaceLevelTrace.mem_conjugateCompact_iff.1 hc
  funext a
  refine Fin.addCases (motive := fun a => c a = emb Λ₂ m n (fun i => c (Fin.natAdd q i)) a) (fun i => ?_) (fun i => ?_) a
  · rw [emb_l, h1]
  · rw [emb_r]

theorem natAdd_comp_mem_maximalCompact {n : ℕ} {c : GQ (Λ₂.w n) m} (hc : c ∈ MaximalCompactAtConjugatePlaces Λ₂ m n) : (fun i => c (Fin.natAdd q i)) ∈ MaximalCompactAtQ (wc Λ₂ n) m := by
  rw [← emb_mem_conjugateCompact_iff, ← eq_emb_of_mem_conjugateCompact hc]; exact hc

theorem emb_uniformizerDiagonal (n : ℕ) (i : Fin q) (S : Finset (Fin m)) :
    emb Λ₂ m n (piQ (pc Λ₂ n) i S) = piQ (Λ₂.π n) (Fin.natAdd q i) S := by
  funext a
  refine Fin.addCases (motive := fun a => emb Λ₂ m n (piQ (pc Λ₂ n) i S) a = piQ (Λ₂.π n) (Fin.natAdd q i) S a)
    (fun b => ?_) (fun b => ?_) a
  · rw [emb_l, ConjugatePlaceLevelQuotient.uniformizerDiagonal_apply_of_ne n i S (ConjugatePlaceLevelQuotient.cast_ne b i)]
  · rw [emb_r]
    by_cases hb : b = i
    · subst hb; simp only [piQ, Pi.mulSingle_eq_same]
    · have hb' : Fin.natAdd q b ≠ Fin.natAdd q i := fun e => hb ((Fin.natAdd_inj q).1 e)
      rw [ConjugatePlaceLevelQuotient.uniformizerDiagonal_apply_of_ne n i S hb']
      simp only [piQ]
      rw [Pi.mulSingle_eq_of_ne hb]
end
end AuxiliaryPlaceLevelSubgroup
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory IsDedekindDomain
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq)
open NormFunctor (LvJ MaximalCompactAtQ IwahoriPowerSubgroupPi GQ HyperspecialFactorData piQ fixedVectors₂ hkG)
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace ConjugatePlaceDoubleCoset
open T LocalTraceIdentities ConjugatePlaceHeckeData AuxiliaryPlaceLevelSubgroup

section
variable {L : Fld} [NumberField L] [IsCMField L] {m l q : ℕ} {U : Ultrafilter ℕ} {Λ₂ : AuxiliaryLocalData L l (q + q) U}

def dC (𝒬₂ : GlobalLevelData Λ₂ m (GLa L m)) (n : ℕ) : HyperspecialFactorData (wc Λ₂ n) m (GLa L m) ((𝒬₂.D n).lev (TrivialAtAuxiliaryPlaces Λ₂ m n)) where
  j := ((𝒬₂.D n).j).comp (emb Λ₂ m n)
  p := conjugatePlaceComponents 𝒬₂ n
  pj h := by
    funext i
    show (𝒬₂.D n).p ((𝒬₂.D n).j (emb Λ₂ m n h)) (Fin.natAdd q i) = h i
    rw [(𝒬₂.D n).pj, emb_r]
  cm g h hg := by
    have hg' : ∀ i, (𝒬₂.D n).p g (Fin.natAdd q i) = 1 := fun i => congrFun hg i
    have e : g = (𝒬₂.D n).j ((𝒬₂.D n).p g) * (((𝒬₂.D n).j ((𝒬₂.D n).p g))⁻¹ * g) := by group
    have h1 : Commute (((𝒬₂.D n).j ((𝒬₂.D n).p g))⁻¹ * g) ((𝒬₂.D n).j (emb Λ₂ m n h)) :=
      (𝒬₂.D n).cm _ _ (by rw [map_mul, map_inv, (𝒬₂.D n).pj, inv_mul_cancel])
    have h2 : Commute ((𝒬₂.D n).p g) (emb Λ₂ m n h) := by
      show (𝒬₂.D n).p g * emb Λ₂ m n h = emb Λ₂ m n h * (𝒬₂.D n).p g
      funext a
      refine Fin.addCases (motive := fun a => ((𝒬₂.D n).p g * emb Λ₂ m n h) a = (emb Λ₂ m n h * (𝒬₂.D n).p g) a)
        (fun i => ?_) (fun i => ?_) a
      · simp only [Pi.mul_apply, emb_l, mul_one, one_mul]
      · simp only [Pi.mul_apply, hg' i, mul_one, one_mul]
    show Commute g ((𝒬₂.D n).j (emb Λ₂ m n h))
    rw [e]
    exact (h2.map (𝒬₂.D n).j).mul_left h1
  pK u hu := by
    have := (𝒬₂.D n).pK u (Subgroup.mem_inf.1 hu).1
    rw [NormFunctor.AntitoneHeckeRelation.pi_mem] at this ⊢
    exact fun i => this (Fin.natAdd q i)
  jK h hh := by
    refine Subgroup.mem_inf.2 ⟨(𝒬₂.D n).jK _ (emb_mem (H := fun a => TameTaylorWilesSystems.Kx (Λ₂.w n a) m) hh), ?_⟩
    refine Subgroup.mem_comap.2 (mem_trivialAtAuxiliaryPlaces_iff.2 fun i => ?_)
    show (𝒬₂.D n).p ((𝒬₂.D n).j (emb Λ₂ m n h)) (Fin.castAdd q i) = 1
    rw [(𝒬₂.D n).pj, emb_l]

theorem dC_j_eq_j_emb (𝒬₂ : GlobalLevelData Λ₂ m (GLa L m)) (n : ℕ) (h : GQ (wc Λ₂ n) m) : (dC 𝒬₂ n).j h = (𝒬₂.D n).j (emb Λ₂ m n h) := rfl
theorem dc_jc_of_dc_kq (𝒬₂ : GlobalLevelData Λ₂ m (GLa L m)) (n : ℕ) (g : GQ (wc Λ₂ n) m) (Ys : Multiset (GLa L m))
    (hD : (dC 𝒬₂ n).IsDoubleCosetList (MaximalCompactAtQ (wc Λ₂ n) m) g Ys) : (𝒬₂.D n).IsDoubleCosetList (MaximalCompactAtConjugatePlaces Λ₂ m n) (emb Λ₂ m n g) Ys := by
  obtain ⟨Z', rfl, h1, h2⟩ := hD
  refine ⟨Z'.image (emb Λ₂ m n), ?_, ?_, ?_⟩
  · rw [Finset.image_val_of_injOn (fun a _ b _ e => emb_inj n e), Multiset.map_map]
    rfl
  · intro z hz
    obtain ⟨z', hz', rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨c, hc, c', hc', rfl⟩ := h1 z' hz'
    exact ⟨_, emb_mem_conjugateCompact_iff.2 hc, _, emb_mem_conjugateCompact_iff.2 hc', by rw [map_mul, map_mul]⟩
  · intro c hc
    have hc' := natAdd_comp_mem_maximalCompact hc
    obtain ⟨z', ⟨hz', hz2⟩, hu⟩ := h2 _ hc'
    refine ⟨emb Λ₂ m n z', ⟨Finset.mem_image.2 ⟨z', hz', rfl⟩, ?_⟩, ?_⟩
    · rw [eq_emb_of_mem_conjugateCompact hc, ← map_mul, ← map_inv, ← map_mul]; exact emb_mem_conjugateCompact_iff.2 hz2
    · rintro z ⟨hz, hz3⟩
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
      rw [eq_emb_of_mem_conjugateCompact hc, ← map_mul, ← map_inv, ← map_mul, emb_mem_conjugateCompact_iff] at hz3
      rw [hu y ⟨hy, hz3⟩]

end
end ConjugatePlaceDoubleCoset
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory IsDedekindDomain
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq)
open NormFunctor (LvJ MaximalCompactAtQ IwahoriPowerSubgroupPi GQ HyperspecialFactorData piQ fixedVectors₂ hkG)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace ConjugatePlaceHeckeSystem
open T LocalTraceIdentities ConjugatePlaceHeckeData AuxiliaryPlaceLevelSubgroup ConjugatePlaceDoubleCoset

theorem conjugatePlaceDoubleCosetSystem_holds : ConjugatePlaceDoubleCosetSystem := by
  intro L _ _ m l q U Λ₂ 𝒬₂ A _ J n X i k hm
  have hfin : Finite (MaximalCompactAtQ (wc Λ₂ n) m ⧸ TameTaylorWilesSystems.cap (MaximalCompactAtQ (wc Λ₂ n) m) (MaximalCompactAtQ (wc Λ₂ n) m) (piQ (pc Λ₂ n) i (TameTaylorWilesSystems.firstS m k))) :=
    NormFunctor.AntitoneHeckeRelation.finite_heckeQuotient_of_mem_levels (M := 1) (by simp) (by simp) _
  obtain ⟨Ys, hYs⟩ := NormFunctor.DoubleCosetFunctionSum.exists_doubleCoset_multiset (dC 𝒬₂ n) (MaximalCompactAtQ (wc Λ₂ n) m) (piQ (pc Λ₂ n) i (TameTaylorWilesSystems.firstS m k)) hfin
  refine ⟨Ys, ?_, ?_⟩
  · have := dc_jc_of_dc_kq 𝒬₂ n _ Ys hYs
    rwa [emb_uniformizerDiagonal] at this
  · intro F hF z
    have hF0 : F.1 ∈ NormFunctor.HSetFunctionStatements.kernelInvariantFunctions (dC 𝒬₂ n) (AdelicGLBiSet L m) (A ⧸ J ^ Λ₂.κ n) (CoefficientReduction Λ₂ J n X) := by
      intro u hu hp z'
      refine F.2 u (Subgroup.mem_inf.1 hu).1 ?_ z'
      have hq := mem_trivialAtAuxiliaryPlaces_iff.1 (Subgroup.mem_comap.1 (Subgroup.mem_inf.1 hu).2)
      funext a
      refine Fin.addCases (motive := fun a => (𝒬₂.D n).p u a = (1 : GQ (Λ₂.w n) m) a) (fun b => ?_) (fun b => ?_) a
      · exact hq b
      · exact congrFun hp b
    let F' : NormFunctor.HSetFunctionStatements.kernelInvariantFunctions (dC 𝒬₂ n) (AdelicGLBiSet L m) (A ⧸ J ^ Λ₂.κ n) (CoefficientReduction Λ₂ J n X) := ⟨F.1, hF0⟩
    have hF' : F' ∈ fixedVectors₂ (NormFunctor.HSetFunctionStatements.kernelInvariantFunctionsRep (dC 𝒬₂ n) (AdelicGLBiSet L m) (A ⧸ J ^ Λ₂.κ n) (CoefficientReduction Λ₂ J n X)) (MaximalCompactAtQ (wc Λ₂ n) m) := by
      refine (NormFunctor.HeckeFixedSubmoduleBasics.mem_fixedVectors_iff₂ _).2 fun u hu => Subtype.ext (funext fun z' => ?_)
      have := congrArg (fun v : NormFunctor.HSetFunctionStatements.kernelInvariantFunctions (𝒬₂.D n) (AdelicGLBiSet L m) (A ⧸ J ^ Λ₂.κ n) (CoefficientReduction Λ₂ J n X) => v.1 z')
        ((NormFunctor.HeckeFixedSubmoduleBasics.mem_fixedVectors_iff₂ _).1 hF u hu)
      exact this
    have h1 := NormFunctor.DoubleCosetFunctionSum.heckeOperator_apply_eq_doubleCoset_sum (dC 𝒬₂ n) (AdelicGLBiSet L m) (MaximalCompactAtQ (wc Λ₂ n) m) _ Ys hYs hfin F' hF' z
    have := Fintype.ofFinite (MaximalCompactAtQ (wc Λ₂ n) m ⧸ TameTaylorWilesSystems.cap (MaximalCompactAtQ (wc Λ₂ n) m) (MaximalCompactAtQ (wc Λ₂ n) m) (piQ (pc Λ₂ n) i (TameTaylorWilesSystems.firstS m k)))
    have hL : ((hkG (conjugatePlacesFunctionRep 𝒬₂ J n X) (MaximalCompactAtQ (wc Λ₂ n) m) (MaximalCompactAtQ (wc Λ₂ n) m) (piQ (pc Λ₂ n) i (TameTaylorWilesSystems.firstS m k)) F).1 z) =
        ((hkG (NormFunctor.HSetFunctionStatements.kernelInvariantFunctionsRep (dC 𝒬₂ n) (AdelicGLBiSet L m) (A ⧸ J ^ Λ₂.κ n) (CoefficientReduction Λ₂ J n X)) (MaximalCompactAtQ (wc Λ₂ n) m) (MaximalCompactAtQ (wc Λ₂ n) m)
          (piQ (pc Λ₂ n) i (TameTaylorWilesSystems.firstS m k)) F').1 z) := by
      simp only [hkG, finsum_eq_sum_of_fintype, LinearMap.sum_apply, Submodule.coe_sum, Finset.sum_apply]
      rfl
    rw [hL]
    exact h1.symm
end ConjugatePlaceHeckeSystem
end Classicality
end
end

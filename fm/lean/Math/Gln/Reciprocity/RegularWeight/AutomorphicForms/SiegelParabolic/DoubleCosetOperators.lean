import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.TraceHeckeCompatibility
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.IwahoriTraceDiamonds
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.TorusGenerators
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.CohomologyBounds.ProductRetract
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriHecke.BruhatDecomposition
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.LevelIdeal
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.LocalFieldParahorics
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryLevels.CharacterTwist
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.GeneralLinearStatements
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.KernelMaps
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.LeviOccurrence
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.CochainTowers.ModuleTwist
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.ConjugatePlaces
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.EquivariantCochainMaps
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.GeneralLinearPoint
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.PatchedCohomology.CentralAction
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SiegelParabolic.OccurrenceIdealTransfer
import Gln.Reciprocity.RegularWeight.ClassFieldTheory.RayClassCharacters.SplitPlacesChebotarev
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.InvariantSubalgebra
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryCuspForms.KernelIntertwining
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.PatchedPoints.CongruentScalars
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
namespace DoubleCosetFirstProducts
open T LocalTraceIdentities ConjugatePlaceHeckeData AuxiliaryPlaceLevelSubgroup ConjugatePlaceDoubleCoset

section
variable {L : Fld} [NumberField L] [IsCMField L] {m l q : ℕ} {U : Ultrafilter ℕ} {Λ₂ : AuxiliaryLocalData L l (q + q) U}
  {𝒬₂ : GlobalLevelData Λ₂ m (GLa L m)} {A : Type} [CommRing A] {J : Ideal A} {X : ModuleCat.{0} A}

theorem mem_fnK0_dC {n : ℕ} (f : NormFunctor.HSetFunctionStatements.kernelInvariantFunctions (𝒬₂.D n) (AdelicGLBiSet L m) (A ⧸ J ^ Λ₂.κ n) (CoefficientReduction Λ₂ J n X)) :
    f.1 ∈ NormFunctor.HSetFunctionStatements.kernelInvariantFunctions (dC 𝒬₂ n) (AdelicGLBiSet L m) (A ⧸ J ^ Λ₂.κ n) (CoefficientReduction Λ₂ J n X) := by
  intro u hu hp z'
  refine f.2 u (Subgroup.mem_inf.1 hu).1 ?_ z'
  have hq := mem_trivialAtAuxiliaryPlaces_iff.1 (Subgroup.mem_comap.1 (Subgroup.mem_inf.1 hu).2)
  funext a
  refine Fin.addCases (motive := fun a => (𝒬₂.D n).p u a = (1 : GQ (Λ₂.w n) m) a) (fun b => ?_) (fun b => ?_) a
  · exact hq b
  · exact congrFun hp b

theorem mem_fixS_rhoZ_dC {n : ℕ} {J' : Subgroup (GQ (wc Λ₂ n) m)} {f : NormFunctor.HSetFunctionStatements.kernelInvariantFunctions (𝒬₂.D n) (AdelicGLBiSet L m) (A ⧸ J ^ Λ₂.κ n) (CoefficientReduction Λ₂ J n X)}
    (hf : f ∈ fixedVectors₂ (conjugatePlacesFunctionRep 𝒬₂ J n X) J') :
    (⟨f.1, mem_fnK0_dC f⟩ : NormFunctor.HSetFunctionStatements.kernelInvariantFunctions (dC 𝒬₂ n) (AdelicGLBiSet L m) (A ⧸ J ^ Λ₂.κ n) (CoefficientReduction Λ₂ J n X)) ∈
      fixedVectors₂ (NormFunctor.HSetFunctionStatements.kernelInvariantFunctionsRep (dC 𝒬₂ n) (AdelicGLBiSet L m) (A ⧸ J ^ Λ₂.κ n) (CoefficientReduction Λ₂ J n X)) J' := by
  refine (NormFunctor.HeckeFixedSubmoduleBasics.mem_fixedVectors_iff₂ _).2 fun u hu => Subtype.ext (funext fun z' => ?_)
  have := congrArg (fun v : NormFunctor.HSetFunctionStatements.kernelInvariantFunctions (𝒬₂.D n) (AdelicGLBiSet L m) (A ⧸ J ^ Λ₂.κ n) (CoefficientReduction Λ₂ J n X) => v.1 z')
    ((NormFunctor.HeckeFixedSubmoduleBasics.mem_fixedVectors_iff₂ _).1 hf u hu)
  exact this

theorem hkG_rhoC_apply_eq_hkG_rhoZ {n : ℕ} (J' : Subgroup (GQ (wc Λ₂ n) m)) (g : GQ (wc Λ₂ n) m) [Finite (J' ⧸ TameTaylorWilesSystems.cap J' J' g)]
    (f : NormFunctor.HSetFunctionStatements.kernelInvariantFunctions (𝒬₂.D n) (AdelicGLBiSet L m) (A ⧸ J ^ Λ₂.κ n) (CoefficientReduction Λ₂ J n X)) (z : AdelicGLBiSet L m) :
    (hkG (conjugatePlacesFunctionRep 𝒬₂ J n X) J' J' g f).1 z =
      (hkG (NormFunctor.HSetFunctionStatements.kernelInvariantFunctionsRep (dC 𝒬₂ n) (AdelicGLBiSet L m) (A ⧸ J ^ Λ₂.κ n) (CoefficientReduction Λ₂ J n X)) J' J' g ⟨f.1, mem_fnK0_dC f⟩).1 z := by
  have := Fintype.ofFinite (J' ⧸ TameTaylorWilesSystems.cap J' J' g)
  simp only [hkG, finsum_eq_sum_of_fintype, LinearMap.sum_apply, Submodule.coe_sum, Finset.sum_apply]
  rfl

theorem emb_mem_iwahoriPowerSubgroupPi_iff {n M : ℕ} {x : GQ (wc Λ₂ n) m} : emb Λ₂ m n x ∈ IwahoriPowerSubgroupPi (Λ₂.w n) m M ↔ x ∈ IwahoriPowerSubgroupPi (wc Λ₂ n) m M := by
  constructor
  · intro h
    rw [NormFunctor.AntitoneHeckeRelation.pi_mem] at h ⊢
    intro i
    have := h (Fin.natAdd q i)
    rwa [emb_r] at this
  · intro h
    exact emb_mem (H := fun a => NormFunctor.IwahoriPowerSubgroup (Λ₂.w n a) m M) h
end
section
variable {L : Fld} [NumberField L] [IsCMField L] {m l q : ℕ} {U : Ultrafilter ℕ} {Λ₂ : AuxiliaryLocalData L l (q + q) U}

theorem dc_iwahoriPowerSubgroupPi_emb (𝒬₂ : GlobalLevelData Λ₂ m (GLa L m)) (n M : ℕ) (g : GQ (wc Λ₂ n) m) (Ys : Multiset (GLa L m))
    (hD : (dC 𝒬₂ n).IsDoubleCosetList (IwahoriPowerSubgroupPi (wc Λ₂ n) m M) g Ys) : (𝒬₂.D n).IsDoubleCosetList (IwahoriPowerSubgroupPi (Λ₂.w n) m M) (emb Λ₂ m n g) Ys := by
  obtain ⟨Z', rfl, h1, h2⟩ := hD
  refine ⟨Z'.image (emb Λ₂ m n), ?_, ?_, ?_⟩
  · rw [Finset.image_val_of_injOn (fun a _ b _ e => emb_inj n e), Multiset.map_map]
    rfl
  · intro z hz
    obtain ⟨z', hz', rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨c, hc, c', hc', rfl⟩ := h1 z' hz'
    exact ⟨_, emb_mem_iwahoriPowerSubgroupPi_iff.2 hc, _, emb_mem_iwahoriPowerSubgroupPi_iff.2 hc', by rw [map_mul, map_mul]⟩
  · intro c hc
    have hcc : (fun i => c (Fin.natAdd q i)) ∈ IwahoriPowerSubgroupPi (wc Λ₂ n) m M := by
      rw [NormFunctor.AntitoneHeckeRelation.pi_mem] at hc ⊢; exact fun i => hc (Fin.natAdd q i)
    have key : ∀ y : GQ (wc Λ₂ n) m, (emb Λ₂ m n y)⁻¹ * (c * emb Λ₂ m n g) ∈ IwahoriPowerSubgroupPi (Λ₂.w n) m M ↔
        y⁻¹ * ((fun i => c (Fin.natAdd q i)) * g) ∈ IwahoriPowerSubgroupPi (wc Λ₂ n) m M := by
      intro y
      rw [NormFunctor.AntitoneHeckeRelation.pi_mem, NormFunctor.AntitoneHeckeRelation.pi_mem]
      rw [NormFunctor.AntitoneHeckeRelation.pi_mem] at hc
      constructor
      · intro h i
        have := h (Fin.natAdd q i)
        simpa only [Pi.mul_apply, Pi.inv_apply, emb_r] using this
      · intro h a
        refine Fin.addCases (motive := fun a => ((emb Λ₂ m n y)⁻¹ * (c * emb Λ₂ m n g)) a ∈ NormFunctor.IwahoriPowerSubgroup (Λ₂.w n a) m M)
          (fun b => ?_) (fun b => ?_) a
        · simp only [Pi.mul_apply, Pi.inv_apply, emb_l, inv_one, one_mul, mul_one]
          exact hc _
        · simp only [Pi.mul_apply, Pi.inv_apply, emb_r]
          exact h b
    obtain ⟨z', ⟨hz', hz2⟩, hu⟩ := h2 _ hcc
    refine ⟨emb Λ₂ m n z', ⟨Finset.mem_image.2 ⟨z', hz', rfl⟩, (key z').2 hz2⟩, ?_⟩
    rintro z ⟨hz, hz3⟩
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
    rw [hu y ⟨hy, (key y).1 hz3⟩]

theorem prod_first_acts_as_double_coset : UOperatorIsDoubleCoset := by
  intro L _ _ m l q U Λ₂ 𝒬₂ A _ J 𝒞 e hC hm n X i a x z
  have hfin : Finite (IwahoriPowerSubgroupPi (wc Λ₂ n) m (l ^ n) ⧸
      TameTaylorWilesSystems.cap (IwahoriPowerSubgroupPi (wc Λ₂ n) m (l ^ n)) (IwahoriPowerSubgroupPi (wc Λ₂ n) m (l ^ n)) (piQ (pc Λ₂ n) i (TameTaylorWilesSystems.firstS m (a.val + 1)))) :=
    NormFunctor.AntitoneHeckeRelation.finite_heckeQuotient_of_mem_levels NormFunctor.AntitoneHeckeRelation.iwahoriPowerSubgroupPi_mem_levels NormFunctor.AntitoneHeckeRelation.iwahoriPowerSubgroupPi_mem_levels _
  obtain ⟨Ys, hYs⟩ := NormFunctor.DoubleCosetFunctionSum.exists_doubleCoset_multiset (dC 𝒬₂ n) (IwahoriPowerSubgroupPi (wc Λ₂ n) m (l ^ n)) (piQ (pc Λ₂ n) i (TameTaylorWilesSystems.firstS m (a.val + 1))) hfin
  have hD := dc_iwahoriPowerSubgroupPi_emb 𝒬₂ n (l ^ n) _ Ys hYs
  rw [emb_uniformizerDiagonal] at hD
  have hfix := fix_res (H := fun a => NormFunctor.IwahoriPowerSubgroup (Λ₂.w n a) m (l ^ n)) (NormFunctor.DoubleCosetFunctionSum.e_fix hC n X x)
  rw [hC.upOperator n X (Fin.natAdd q i, a) x z Ys hD, hkG_rhoC_apply_eq_hkG_rhoZ,
    NormFunctor.DoubleCosetFunctionSum.heckeOperator_apply_eq_doubleCoset_sum (dC 𝒬₂ n) (AdelicGLBiSet L m) (IwahoriPowerSubgroupPi (wc Λ₂ n) m (l ^ n)) _ Ys hYs hfin _ (mem_fixS_rhoZ_dC hfix) z]
end

end DoubleCosetFirstProducts
end Classicality
end
end
section

namespace Classicality
namespace LocalTraceIdentities
theorem keyLoc_holds : KeyLoc := LocalTraceIdentityProof.key_loc
theorem keyC_holds : KeyC := ConjugatePlaceTraceIdentity.key_c
end LocalTraceIdentities
namespace ConjugatePlaceHeckeData
theorem conjugatePlaceDoubleCosetSystem_holds₂ : ConjugatePlaceDoubleCosetSystem := ConjugatePlaceHeckeSystem.conjugatePlaceDoubleCosetSystem_holds
theorem uOperatorIsDoubleCoset_holds : UOperatorIsDoubleCoset := DoubleCosetFirstProducts.prod_first_acts_as_double_coset
end ConjugatePlaceHeckeData
end Classicality
end
section

namespace Classicality
namespace LocalTraceIdentities
theorem keyBr_holds : KeyBr :=
  TraceIdentityLocalToGlobal.keyBr_of TraceRepresentativeRestriction.trRep_holds (PrefixIndexProducts.trT_of ConjugatePlaceHeckeData.uOperatorIsDoubleCoset_holds) ConjugatePlaceHeckeData.conjugatePlaceDoubleCosetSystem_holds₂
end LocalTraceIdentities
namespace TraceCorestrictionIdentities
theorem keyT_holds : KeyT := LocalTraceIdentities.keyT_of LocalTraceIdentities.keyLoc_holds LocalTraceIdentities.keyC_holds LocalTraceIdentities.keyBr_holds
end TraceCorestrictionIdentities
end Classicality

end
section

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace InvariantMapsStatements
theorem invariantMapsConstruction_holds : InvariantMapsConstruction := TraceMapExistence.invariantMapsConstruction_of_keyT TraceCorestrictionIdentities.keyT_holds
end InvariantMapsStatements
end Classicality
end
end
section

open ChangeOfWeight Classicality
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq localToAdelicGL Level dbl)
open NormFunctor (LvJ levelAwayFromPrime IwahoriPowerSubgroupPi MaximalCompactAtQ piQ)

set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace CharacterOnDoubleCosets
theorem piQ_empty {F : Type} [Field F] [NumberField F] {q m : ℕ} {w : Fin q → IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)}
    (ϖ : ∀ i, (TameTaylorWilesSystems.Fv (w i))ˣ) (i : Fin q) : piQ ϖ i (∅ : Finset (Fin m)) = 1 := by
  unfold piQ; rw [TameTaylorWilesSystems.ParahoricHeckeTheory.diagonalPowerOnSet_empty, Pi.mulSingle_one]
theorem piQ_insert {F : Type} [Field F] [NumberField F] {q m : ℕ} {w : Fin q → IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)}
    (ϖ : ∀ i, (TameTaylorWilesSystems.Fv (w i))ˣ) (i : Fin q) {a : Fin m} {S : Finset (Fin m)} (ha : a ∉ S) :
    piQ ϖ i (insert a S) = piQ ϖ i {a} * piQ ϖ i S := by
  unfold piQ; rw [TameTaylorWilesSystems.ParahoricHeckeTheory.diagonalPowerOnSet_insert _ ha, Pi.mulSingle_mul]
theorem map_piQ_eq_prod {F : Type} [Field F] [NumberField F] {q m : ℕ} {w : Fin q → IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)}
    {G O : Type} [Group G] [CommMonoid O] (f : NormFunctor.GQ w m →* G) (χ : G →* O)
    (ϖ : ∀ i, (TameTaylorWilesSystems.Fv (w i))ˣ) (i : Fin q) (S : Finset (Fin m)) :
    χ (f (piQ ϖ i S)) = ∏ a ∈ S, χ (f (piQ ϖ i {a})) := by
  induction S using Finset.induction_on with
  | empty => rw [piQ_empty, map_one, map_one, Finset.prod_empty]
  | insert a S ha ih => rw [piQ_insert _ _ ha, map_mul, map_mul, ih, Finset.prod_insert ha]
section
variable {G O : Type} [Group G] [CommRing O] (χ : G →* Oˣ)
def chiRing : MonoidAlgebra ℤ G →+* MonoidAlgebra ℤ Oˣ := MonoidAlgebra.mapDomainRingHom ℤ χ
theorem chiRing_single (g : G) (c : ℤ) : chiRing χ (MonoidAlgebra.single g c) = MonoidAlgebra.single (χ g) c := by
  simp [chiRing, MonoidAlgebra.mapDomain_single]
theorem chiRing_ideal {K : Subgroup G} (hK : ∀ k ∈ K, χ k = 1) {t : MonoidAlgebra ℤ G}
    (ht : t ∈ (Level.triv ℤ K).ideal) : chiRing χ t = 0 := by
  have : (Level.triv ℤ K).ideal ≤ RingHom.ker (chiRing χ) := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨k, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, chiRing_single, chiRing_single, hK k k.2]
    have e1 : (Level.triv ℤ K).χ k = 1 := rfl
    rw [e1, Units.val_one, map_one, sub_self]
  exact this ht
theorem chiRing_opS (X : Multiset G) : chiRing χ (NormFunctor.opS ℤ X) = (X.map fun x => MonoidAlgebra.single (χ x) (1 : ℤ)).sum := by
  unfold NormFunctor.opS
  rw [map_multiset_sum, Multiset.map_map]
  congr 1
  exact Multiset.map_congr rfl fun x _ => chiRing_single χ x 1
theorem coeff_multiset_sum {M : Type} [Monoid M] (X : Multiset (MonoidAlgebra ℤ M)) (g : M) :
    X.sum.coeff g = (X.map fun t => t.coeff g).sum := by
  induction X using Multiset.induction_on with
  | empty => simp
  | cons a X ih => rw [Multiset.sum_cons, MonoidAlgebra.coeff_add, Finsupp.add_apply, ih, Multiset.map_cons, Multiset.sum_cons]
theorem fin_form {α : Type} (s : Set α) (f : α → MonoidAlgebra ℤ G) (c : Oˣ)
    (hf : ∀ a ∈ s, chiRing χ (f a) = MonoidAlgebra.single c 1) :
    ∃ N : ℕ, chiRing χ (∑ᶠ a ∈ s, f a) = N • MonoidAlgebra.single c (1 : ℤ) := by
  by_cases hs : (s ∩ Function.support f).Finite
  · rw [← finsum_mem_inter_support, finsum_mem_eq_finite_toFinset_sum _ hs, map_sum]
    refine ⟨hs.toFinset.card, ?_⟩
    rw [Finset.sum_congr rfl (fun a ha => hf a (hs.mem_toFinset.1 ha).1), Finset.sum_const]
  · exact ⟨0, by rw [finsum_mem_eq_zero_of_infinite hs, map_zero, zero_smul]⟩
theorem chiRing_dbl {H : Type} [Group H] (j : H →* G) (Kw : Subgroup H) (hk : ∀ k ∈ Kw, χ (j k) = 1) (δ : H) :
    ∃ N : ℕ, chiRing χ (dbl ℤ j Kw δ) = N • MonoidAlgebra.single (χ (j δ)) (1 : ℤ) := by
  unfold dbl
  refine fin_form χ _ _ _ fun h hh => ?_
  rw [chiRing_single]
  obtain ⟨k, rfl⟩ := hh
  have e : (QuotientGroup.mk (((k • (δ : H ⧸ Kw)) : H ⧸ Kw).out) : H ⧸ Kw) = QuotientGroup.mk ((k : H) * δ) :=
    Quotient.out_eq' _
  have hm := QuotientGroup.eq.1 e.symm
  have : ((k • (δ : H ⧸ Kw)) : H ⧸ Kw).out = (k : H) * δ * (((k : H) * δ)⁻¹ * ((k • (δ : H ⧸ Kw)) : H ⧸ Kw).out) := by
    group
  rw [this, map_mul, map_mul, map_mul, map_mul, hk _ k.2, hk _ hm, one_mul, mul_one]
end
theorem pos_of {G O : Type} [Group G] [CommRing O] (χ : G →* Oˣ) (X : Multiset G) {h : G} (hh : h ∈ X) (c : Oˣ) (N : ℕ)
    (e : (X.map fun x => MonoidAlgebra.single (χ x) (1 : ℤ)).sum = N • MonoidAlgebra.single c (1 : ℤ)) : χ h = c := by
  classical
  by_contra hne
  have : (X.map fun x => MonoidAlgebra.single (χ x) (1 : ℤ)).sum.coeff (χ h) =
      (N • MonoidAlgebra.single c (1 : ℤ)).coeff (χ h) := by rw [e]
  rw [CharacterOnDoubleCosets.coeff_multiset_sum, Multiset.map_map, ← Multiset.cons_erase hh, Multiset.map_cons, Multiset.sum_cons,
    MonoidAlgebra.coeff_smul_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg (Ne.symm hne), smul_zero,
    Function.comp_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply, if_pos rfl] at this
  have hs : 0 ≤ ((X.erase h).map ((fun t : MonoidAlgebra ℤ Oˣ => t.coeff (χ h)) ∘
      fun x => MonoidAlgebra.single (χ x) (1 : ℤ))).sum := Multiset.sum_nonneg fun x hx => by
    obtain ⟨y, -, rfl⟩ := Multiset.mem_map.1 hx
    rw [Function.comp_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs <;> norm_num
  omega
end CharacterOnDoubleCosets
theorem chiUpo : IntegralDuality.CharacterOnCosets.CharacterCosetProduct := by
  intro L _ m l q _ U Λ 𝒬 Jl ix O _ χ hm hG hχ n i S Y hY h hh
  obtain ⟨Z, rfl, hZ, -⟩ := hY
  obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hh
  obtain ⟨c, hc, c', hc', rfl⟩ := hZ z hz
  have hK : ∀ k ∈ IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n), χ ((𝒬.D n).j k) = 1 := fun k hk =>
    hχ _ (hG.K ▸ (𝒬.D n).jK k ((NormFunctor.PermutationDoubleCosets.iwahoriPowerSubgroupPi_le_iwahoriPi _).trans NormFunctor.PermutationDoubleCosets.iwahoriPi_le_maximalCompactAtQ hk))
  rw [map_mul, map_mul, map_mul, map_mul, hK c hc, hK c' hc', one_mul, mul_one]
  exact CharacterOnDoubleCosets.map_piQ_eq_prod (𝒬.D n).j χ (Λ.π n) i S
theorem chiOp : IntegralDuality.CharacterOnCosets.ChiOp := by
  intro L _ m l q _ U Λ 𝒬 Jl ix O _ χ hm hG hχ n i h hh
  obtain ⟨hov, hJ, -, -, hop⟩ := hG.ops n i
  have hK : ∀ k ∈ (𝒬.D n).lev ⊥, χ k = 1 := fun k hk => hχ k (hG.K ▸ (Subgroup.mem_inf.1 hk).1)
  have hk : ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup (ix n i).1 (Fin m), χ (localToAdelicGL (ix n i).1 k) = 1 := fun k hk' => hχ _ (by
    unfold NormFunctor.levelAwayFromPrime; exact NormFunctor.LocalComponentCommutation.loc_mem (by rw [if_neg hov, hJ]; exact hk'))
  obtain ⟨N, hN⟩ := CharacterOnDoubleCosets.chiRing_dbl χ (localToAdelicGL (ix n i).1) _ hk (if (ix n i).2.2 then UnitaryTraceFormula.tk (ix n i).1 m (ix n i).2.1
    else (UnitaryTraceFormula.tk (ix n i).1 m (ix n i).2.1)⁻¹)
  have h0 := CharacterOnDoubleCosets.chiRing_ideal χ hK hop
  rw [map_sub, sub_eq_zero, CharacterOnDoubleCosets.chiRing_opS, hN] at h0
  exact CharacterOnDoubleCosets.pos_of χ _ hh _ N h0
end IntegralDuality
end
end
section

noncomputable section
namespace IntegralDuality
theorem twist : Classicality.T.Twist := CharacterTwistAssembly.twist_of chiOp chiUpo
end IntegralDuality
end

end
section

open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace LaurentWeylSmul
variable {O : Type} [CommRing O] {q m : ℕ}

theorem smul_def {q m : ℕ} (w : NormFunctor.WQ q m) (z : PlaceRankIndex q m) : w • z = (z.1, w z.1 z.2) := rfl
theorem inv_smul_def {q m : ℕ} (w : NormFunctor.WQ q m) (z : PlaceRankIndex q m) : w⁻¹ • z = (z.1, (w z.1).symm z.2) := rfl

def expo (q m : ℕ) : (PlaceRankIndex q (2 * m) → ℤ) →+ (PlaceRankIndex (q + q) m → ℤ) where
  toFun e y := Fin.addCases (motive := fun _ => ℤ) (fun i => e (i, posB m false y.2)) (fun i => -e (i, posB m true y.2.rev)) y.1
  map_zero' := by
    funext ⟨j, a⟩
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [Fin.addCases_left]; rfl
    · simp only [Fin.addCases_right]; simp
  map_add' e e' := by
    funext ⟨j, a⟩
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [Fin.addCases_left, Pi.add_apply]
    · simp only [Fin.addCases_right, Pi.add_apply, neg_add]

theorem expo_apply_castAdd (e : PlaceRankIndex q (2 * m) → ℤ) (i : Fin q) (a : Fin m) : expo q m e (Fin.castAdd q i, a) = e (i, posB m false a) := by
  simp [expo]
theorem expo_apply_natAdd (e : PlaceRankIndex q (2 * m) → ℤ) (i : Fin q) (a : Fin m) : expo q m e (Fin.natAdd q i, a) = -e (i, posB m true a.rev) := by
  simp only [expo, AddMonoidHom.coe_mk, ZeroHom.coe_mk]; rw [Fin.addCases_right]

def sg (O : Type) [CommRing O] (q m : ℕ) : LaurentRingAtQ O q (2 * m) →ₐ[O] LaurentRingAtQ O (q + q) m :=
  AddMonoidAlgebra.mapDomainAlgHom O O (expo q m)

theorem sg_eq_mapDomain (x : LaurentRingAtQ O q (2 * m)) : sg O q m x = AddMonoidAlgebra.mapDomain (expo q m) x := rfl

theorem mapDomain_comp' {M N P : Type} (f : N → P) (g : M → N) (x : AddMonoidAlgebra O M) :
    AddMonoidAlgebra.mapDomain f (AddMonoidAlgebra.mapDomain g x) = AddMonoidAlgebra.mapDomain (f ∘ g) x := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [AddMonoidAlgebra.mapDomain_add, AddMonoidAlgebra.mapDomain_add, AddMonoidAlgebra.mapDomain_add, hx, hy]
  | single e o => simp

def eo (m : ℕ) : Fin (2 * m) ≃ Fin m ⊕ Fin m := (finCongr (two_mul m)).trans finSumFinEquiv.symm

theorem eo_symm_inl_eq_posB (a : Fin m) : (eo m).symm (Sum.inl a) = posB m false a := by
  ext; simp [eo, posB]
theorem eo_symm_inr_eq_posB (a : Fin m) : (eo m).symm (Sum.inr a) = posB m true a := by
  ext; simp [eo, posB, Nat.add_comm]
theorem eo_posB_false (a : Fin m) : eo m (posB m false a) = Sum.inl a := by
  rw [← eo_symm_inl_eq_posB, Equiv.apply_symm_apply]
theorem eo_posB_true (a : Fin m) : eo m (posB m true a) = Sum.inr a := by
  rw [← eo_symm_inr_eq_posB, Equiv.apply_symm_apply]

theorem posB_cases (l : Fin (2 * m)) : ∃ b a, l = posB m b a := by
  rcases h : eo m l with a | a
  · exact ⟨false, a, by rw [← eo_symm_inl_eq_posB, ← h, Equiv.symm_apply_apply]⟩
  · exact ⟨true, a, by rw [← eo_symm_inr_eq_posB, ← h, Equiv.symm_apply_apply]⟩

theorem posB_mem_firstBlock_iff (b : Bool) (a : Fin m) : posB m b a ∈ firstBlock m ↔ b = false := by
  cases b
  · simp only [firstBlock, Finset.mem_image, Finset.mem_univ, true_and, iff_true]; exact ⟨a, rfl⟩
  · simp only [firstBlock, Finset.mem_image, Finset.mem_univ, true_and, Bool.true_eq_false, iff_false, not_exists]
    intro c h
    have := congrArg Fin.val h
    simp [posB] at this; omega

def lw (w : NormFunctor.WQ (q + q) m) : NormFunctor.WQ q (2 * m) := fun i =>
  ((eo m).trans (Equiv.sumCongr (w (Fin.castAdd q i)) (Fin.revPerm.trans ((w (Fin.natAdd q i)).trans Fin.revPerm)))).trans (eo m).symm

theorem lw_posB_false (w : NormFunctor.WQ (q + q) m) (i : Fin q) (a : Fin m) : lw w i (posB m false a) = posB m false (w (Fin.castAdd q i) a) := by
  simp [lw, eo_posB_false, eo_symm_inl_eq_posB]
theorem lw_posB_true (w : NormFunctor.WQ (q + q) m) (i : Fin q) (a : Fin m) : lw w i (posB m true a) = posB m true (w (Fin.natAdd q i) a.rev).rev := by
  simp [lw, eo_posB_true, eo_symm_inr_eq_posB]
theorem lw_symm_posB_false (w : NormFunctor.WQ (q + q) m) (i : Fin q) (a : Fin m) :
    (lw w i).symm (posB m false a) = posB m false ((w (Fin.castAdd q i)).symm a) := by
  rw [Equiv.symm_apply_eq, lw_posB_false, Equiv.apply_symm_apply]
theorem lw_symm_posB_true (w : NormFunctor.WQ (q + q) m) (i : Fin q) (a : Fin m) :
    (lw w i).symm (posB m true a) = posB m true ((w (Fin.natAdd q i)).symm a.rev).rev := by
  rw [Equiv.symm_apply_eq, lw_posB_true, Fin.rev_rev, Equiv.apply_symm_apply, Fin.rev_rev]

theorem lw_smul_snd_mem_blkB_iff (w : NormFunctor.WQ (q + q) m) (i : Fin q) (l : Fin (2 * m)) : (lw w • ((i, l) : PlaceRankIndex q (2 * m))).2 ∈ firstBlock m ↔ l ∈ firstBlock m := by
  obtain ⟨b, a, rfl⟩ := posB_cases l
  rw [smul_def]
  cases b
  · simp only [lw_posB_false, posB_mem_firstBlock_iff]
  · simp only [lw_posB_true, posB_mem_firstBlock_iff]

end LaurentWeylSmul
end Classicality
end
end
section

open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace WeylActionBlockInvariance
open LaurentWeylSmul
variable {O : Type} [CommRing O] {q m : ℕ}

def auxiliaryTransform {q N : ℕ} (w : NormFunctor.WQ q N) : (PlaceRankIndex q N → ℤ) →+ (PlaceRankIndex q N → ℤ) where
  toFun e := fun y => e (w⁻¹ • y)
  map_zero' := rfl
  map_add' _ _ := rfl

def laurentWeylAction (O : Type) [CommRing O] {q N : ℕ} (w : NormFunctor.WQ q N) : LaurentRingAtQ O q N →ₐ[O] LaurentRingAtQ O q N :=
  AddMonoidAlgebra.mapDomainAlgHom O O (auxiliaryTransform w)

theorem laurentWeylAction_apply {q N : ℕ} (w : NormFunctor.WQ q N) (x : LaurentRingAtQ O q N) :
    laurentWeylAction O w x = AddMonoidAlgebra.mapDomain (fun e y => e (w⁻¹ • y)) x := rfl

theorem expo_comp_lw_inv_smul (w : NormFunctor.WQ (q + q) m) (e : PlaceRankIndex q (2 * m) → ℤ) :
    expo q m (fun y => e ((lw w)⁻¹ • y)) = fun y => expo q m e (w⁻¹ • y) := by
  funext ⟨j, a⟩
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · rw [expo_apply_castAdd, inv_smul_def, inv_smul_def]; dsimp only; rw [expo_apply_castAdd, lw_symm_posB_false]
  · rw [expo_apply_natAdd, inv_smul_def, inv_smul_def]; dsimp only; rw [expo_apply_natAdd, lw_symm_posB_true, Fin.rev_rev]

theorem sg_actW_lw (w : NormFunctor.WQ (q + q) m) (x : LaurentRingAtQ O q (2 * m)) : sg O q m (laurentWeylAction O (lw w) x) = laurentWeylAction O w (sg O q m x) := by
  rw [laurentWeylAction_apply, laurentWeylAction_apply, sg_eq_mapDomain, sg_eq_mapDomain, mapDomain_comp', mapDomain_comp']
  congr 1; funext e; exact expo_comp_lw_inv_smul w e

def IsLiftedWeylEquivariant (f : PlaceRankIndex q (2 * m) → LaurentRingAtQ O q (2 * m)) : Prop := ∀ (w : NormFunctor.WQ (q + q) m) z, f (lw w • z) = laurentWeylAction O (lw w) (f z)

theorem lEqv_of_blk {f : PlaceRankIndex q (2 * m) → LaurentRingAtQ O q (2 * m)} (h : BlkEqv (firstBlock m) f) : IsLiftedWeylEquivariant f := fun w z => h (lw w) (lw_smul_snd_mem_blkB_iff w) z

def tr (f g : PlaceRankIndex q (2 * m) → LaurentRingAtQ O q (2 * m)) (z : PlaceRankIndex (q + q) m) : LaurentRingAtQ O (q + q) m :=
  Fin.addCases (motive := fun _ => LaurentRingAtQ O (q + q) m) (fun i => sg O q m (f (i, posB m false z.2)))
    (fun i => sg O q m (g (i, posB m true z.2.rev))) z.1

theorem tr_castAdd (f g : PlaceRankIndex q (2 * m) → LaurentRingAtQ O q (2 * m)) (i : Fin q) (a : Fin m) :
    tr f g (Fin.castAdd q i, a) = sg O q m (f (i, posB m false a)) := by
  simp only [tr, Fin.addCases_left]
theorem tr_natAdd (f g : PlaceRankIndex q (2 * m) → LaurentRingAtQ O q (2 * m)) (i : Fin q) (a : Fin m) :
    tr f g (Fin.natAdd q i, a) = sg O q m (g (i, posB m true a.rev)) := by
  simp only [tr]; rw [Fin.addCases_right]

theorem tr_eqv {f g : PlaceRankIndex q (2 * m) → LaurentRingAtQ O q (2 * m)} (hf : IsLiftedWeylEquivariant f) (hg : IsLiftedWeylEquivariant g) (w : NormFunctor.WQ (q + q) m) (z : PlaceRankIndex (q + q) m) :
    tr f g (w • z) = AddMonoidAlgebra.mapDomain (fun e y => e (w⁻¹ • y)) (tr f g z) := by
  obtain ⟨j, a⟩ := z
  rw [← laurentWeylAction_apply]
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · rw [smul_def]; dsimp only; rw [tr_castAdd, tr_castAdd, ← sg_actW_lw, ← hf, smul_def]; dsimp only; rw [lw_posB_false]
  · rw [smul_def]; dsimp only; rw [tr_natAdd, tr_natAdd, ← sg_actW_lw, ← hg, smul_def]; dsimp only; rw [lw_posB_true, Fin.rev_rev]

theorem map_esymm' {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (s : Multiset R) (n : ℕ) :
    f (s.esymm n) = (s.map f).esymm n := by
  unfold Multiset.esymm
  rw [map_multiset_sum, Multiset.map_map, Multiset.powersetCard_map, Multiset.map_map]
  congr 1
  exact Multiset.map_congr rfl fun t _ => by simp [map_multiset_prod]

theorem act_laurentVar {q N : ℕ} (w : NormFunctor.WQ q N) (z : PlaceRankIndex q N) : laurentWeylAction O w (laurentVar O z) = laurentVar O (w • z) := by
  rw [laurentWeylAction_apply, laurentVar, laurentVar, AddMonoidAlgebra.mapDomain_single]
  congr 1; funext y; simp only [Pi.single_apply, inv_smul_eq_iff]

theorem map_perm {R : Type} {N : ℕ} (S : Finset (Fin N)) (π : Equiv.Perm (Fin N)) (hπ : ∀ l, π l ∈ S ↔ l ∈ S) (f : Fin N → R) :
    S.val.map (fun a => f (π a)) = S.val.map f := by
  rw [show (fun a => f (π a)) = f ∘ π from rfl, ← Multiset.map_map f π]
  congr 1
  have : S.map π.toEmbedding = S := by
    ext b; rw [Finset.mem_map_equiv, ← hπ, Equiv.apply_symm_apply]
  calc Multiset.map π S.val = (S.map π.toEmbedding).val := by rw [Finset.map_val]; rfl
    _ = S.val := by rw [this]

theorem laurentWeylAction_blockEsymmSub (w : NormFunctor.WQ (q + q) m) (τ : PlaceRankIndex q (2 * m) → Oˣ) (x : Fin q × Bool × Fin (2 * m + 1)) :
    laurentWeylAction O (lw w) (blockEsymmSub (firstBlock m) τ x) = blockEsymmSub (firstBlock m) τ x := by
  unfold blockEsymmSub
  rw [map_sub, AlgHom.commutes]
  congr 1
  have key : ∀ (s : Multiset (LaurentRingAtQ O q (2 * m))) (k : ℕ), laurentWeylAction O (lw w) (s.esymm k) = (s.map (laurentWeylAction O (lw w))).esymm k :=
    fun s k => map_esymm' (laurentWeylAction O (lw w)).toRingHom s k
  rw [key, Multiset.map_map]
  congr 1
  have hp : ∀ l, lw w x.1 l ∈ (if x.2.1 then firstBlock m else (firstBlock m)ᶜ) ↔ l ∈ (if x.2.1 then firstBlock m else (firstBlock m)ᶜ) := by
    intro l
    have h := lw_smul_snd_mem_blkB_iff w x.1 l
    rw [smul_def] at h
    split_ifs
    · exact h
    · simp only [Finset.mem_compl]; exact not_congr h
  rw [← map_perm _ (lw w x.1) hp (fun a => laurentVar O (x.1, a))]
  refine Multiset.map_congr rfl fun a _ => ?_
  simp only [Function.comp_apply]
  rw [act_laurentVar, smul_def]

end WeylActionBlockInvariance
end Classicality
end
end
section

open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace LaurentSingleAlgebra
open LaurentWeylSmul WeylActionBlockInvariance

section gen
variable {F : Type} [Field F] [NumberField F] {l q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {m : ℕ}
  {ℋ : Type} [Group ℋ] (𝒬 : GlobalLevelData Λ m ℋ) {A O : Type} [CommRing A] [CommRing O] [Algebra O A] (J : Ideal A) (n : ℕ)

theorem laurentMap_single₄ (e : PlaceRankIndex q m → ℤ) (o : O) :
    𝒬.laurentToHecke J n (AddMonoidAlgebra.single e o) = 𝒬.o J n (algebraMap O A o) * ((∏ z, 𝒬.t J n z ^ e z : (𝒬.R J n)ˣ) : 𝒬.R J n) :=
  AddMonoidAlgebra.liftNC_single _ _ _ _

theorem lau_algebraMap₂ (o : O) : 𝒬.laurentToHecke J n (algebraMap O (LaurentRingAtQ O q m) o) = 𝒬.o J n (algebraMap O A o) := by
  rw [AddMonoidAlgebra.coe_algebraMap, Function.comp_apply, Algebra.algebraMap_self, RingHom.id_apply, laurentMap_single₄]
  simp

theorem o_fix (w : NormFunctor.WQ q m) (a : A) : w • 𝒬.o J n a = 𝒬.o J n a := NormFunctor.DiamondLaurentRing.smul_alg (NormFunctor.WQ q m) w _

theorem lau_mapDomain_eq_smul (w : NormFunctor.WQ q m) (x : LaurentRingAtQ O q m) :
    𝒬.laurentToHecke J n (AddMonoidAlgebra.mapDomain (fun e y => e (w⁻¹ • y)) x) = w • 𝒬.laurentToHecke J n x := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [AddMonoidAlgebra.mapDomain_add, map_add, map_add, smul_add, hx, hy]
  | single e o =>
    rw [AddMonoidAlgebra.mapDomain_single, laurentMap_single₄, laurentMap_single₄, smul_mul', o_fix]
    congr 1
    have h1 : ∀ z, Units.map (MulSemiringAction.toRingHom (NormFunctor.WQ q m) (𝒬.R J n) w).toMonoidHom (𝒬.t J n z) = 𝒬.t J n (w • z) :=
      fun z => Units.ext (NormFunctor.DiamondLaurentRing.smul_t (NormFunctor.WQ q m) w z)
    show _ = ((Units.map (MulSemiringAction.toRingHom (NormFunctor.WQ q m) (𝒬.R J n) w).toMonoidHom (∏ z, 𝒬.t J n z ^ e z) : (𝒬.R J n)ˣ) : 𝒬.R J n)
    rw [map_prod, ← Equiv.prod_comp (MulAction.toPerm w)]
    simp only [map_zpow, h1, MulAction.toPerm_apply, inv_smul_smul]

theorem o_pow_kappa (ϖ : A) : 𝒬.o (Ideal.span {ϖ}) n ϖ ^ Λ.κ n = 0 := by
  rw [← map_pow]
  simp only [GlobalLevelData.o, RingHom.coe_comp, Function.comp_apply]
  rw [(Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self ϖ) _)]
  simp
end gen

theorem prod_two {M : Type} [CommMonoid M] {m : ℕ} (f : Fin (2 * m) → M) :
    ∏ k, f k = (∏ a, f (posB m false a)) * ∏ a, f (posB m true a) := by
  rw [← Equiv.prod_comp (eo m).symm, Fintype.prod_sum_type]
  simp only [eo_symm_inl_eq_posB, eo_symm_inr_eq_posB]

end LaurentSingleAlgebra
end Classicality
end
end
section

open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq)
open IwahoriModel (Rank)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace RiD
open LaurentWeylSmul WeylActionBlockInvariance

variable [Rank] {L : Fld} [NumberField L] [IsCMField L] {l q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U}
  {S : Finset (Pl L)} {Jt : AutomorphicCohomology.LocalLevelFamily L} {Λ₂ : AuxiliaryLocalData L l (q + q) U} {𝒬t : GlobalLevelData Λ (2 * Rank.r) (hU l S Jt)}
  {𝒬₂ : GlobalLevelData Λ₂ Rank.r (GLa L Rank.r)} {twistedPlaceIndex : ∀ n, 𝒬t.I n → Pl L × ℕ} {ix₂ : ∀ n, 𝒬₂.I n → Pl L × ℕ × Bool}
  {A : Type} [CommRing A] {J : Ideal A}

theorem map_lau_eq_lau_sg {ρ : ∀ n, 𝒬t.R J n →+* 𝒬₂.R J n} (hρ : IsRho 𝒬t 𝒬₂ twistedPlaceIndex ix₂ J ρ) {O : Type} [CommRing O] [Algebra O A] (n : ℕ)
    (p : LaurentRingAtQ O q (2 * Rank.r)) : ρ n (𝒬t.laurentToHecke J n p) = 𝒬₂.laurentToHecke J n (sg O q Rank.r p) := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, map_add]
  | single e o =>
    rw [sg_eq_mapDomain, AddMonoidAlgebra.mapDomain_single, LaurentSingleAlgebra.laurentMap_single₄, LaurentSingleAlgebra.laurentMap_single₄, map_mul, hρ.o]
    congr 1
    have hf : ∀ i a, Units.map (ρ n).toMonoidHom (𝒬t.t J n (i, posB _ false a)) = 𝒬₂.t J n (Fin.castAdd q i, a) :=
      fun i a => Units.ext (hρ.fst n i a).2
    have hs : ∀ i a, Units.map (ρ n).toMonoidHom (𝒬t.t J n (i, posB _ true a)) = (𝒬₂.t J n (Fin.natAdd q i, a.rev))⁻¹ :=
      fun i a => eq_inv_of_mul_eq_one_left (Units.ext (by simpa using (hρ.snd n i a).2))
    show ((Units.map (ρ n).toMonoidHom (∏ z, 𝒬t.t J n z ^ e z) : (𝒬₂.R J n)ˣ) : 𝒬₂.R J n) = _
    congr 1
    rw [map_prod, Fintype.prod_prod_type, Fintype.prod_prod_type, Fin.prod_univ_add, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [LaurentSingleAlgebra.prod_two]
    simp only [map_zpow, hf, hs, expo_apply_castAdd, expo_apply_natAdd]
    congr 1
    exact Fintype.prod_equiv Fin.revPerm _ _ fun a => by simp [inv_zpow']

end RiD
end Classicality
end
end
section

open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace LaurentEquivalence
open LaurentWeylSmul WeylActionBlockInvariance
variable {O : Type} [CommRing O] {q m : ℕ}

theorem lEqv_neg {f : PlaceRankIndex q (2 * m) → LaurentRingAtQ O q (2 * m)} (hf : IsLiftedWeylEquivariant f) : IsLiftedWeylEquivariant (fun z => -f z) := fun w z => by
  simp only [hf w z, map_neg]

theorem lEqv_mul {f g : PlaceRankIndex q (2 * m) → LaurentRingAtQ O q (2 * m)} (hf : IsLiftedWeylEquivariant f) (hg : IsLiftedWeylEquivariant g) : IsLiftedWeylEquivariant (fun z => f z * g z) := fun w z => by
  simp only [hf w z, hg w z, map_mul]

def geo (c : O) (K : ℕ) (f : PlaceRankIndex q (2 * m) → LaurentRingAtQ O q (2 * m)) (z : PlaceRankIndex q (2 * m)) : LaurentRingAtQ O q (2 * m) :=
  ∑ k ∈ Finset.range K, (-algebraMap O (LaurentRingAtQ O q (2 * m)) c * f z) ^ k

theorem lEqv_geo (c : O) (K : ℕ) {f : PlaceRankIndex q (2 * m) → LaurentRingAtQ O q (2 * m)} (hf : IsLiftedWeylEquivariant f) : IsLiftedWeylEquivariant (geo c K f) := fun w z => by
  simp only [geo, hf w z, map_sum, map_pow, map_mul, map_neg, AlgHom.commutes]

set_option maxRecDepth 20000 in
theorem trunc_inv {R : Type} [CommRing R] (v u : R) (K : ℕ) (hv : v ^ K = 0) :
    (1 + v * (-u * ∑ k ∈ Finset.range K, (-v * u) ^ k)) * (1 + v * u) = 1 := by
  have h1 := geom_sum_mul_neg (-v * u) K
  have hX : (-v * u) ^ (K + 1) = 0 := by rw [pow_succ, mul_pow, neg_pow, hv, mul_zero, zero_mul, zero_mul]
  linear_combination (-v * u) * h1 - hX

theorem posB_inj {b b' : Bool} {a a' : Fin m} (h : posB m b a = posB m b' a') : b = b' ∧ a = a' := by
  have h2 := congrArg (eo m) h
  cases b <;> cases b' <;> simp only [eo_posB_false, eo_posB_true, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h2 <;> simp [h2]

theorem castAdd_ne_natAdd' (i i' : Fin q) : (Fin.castAdd q i : Fin (q + q)) ≠ Fin.natAdd q i' := by
  intro h; have := congrArg Fin.val h; simp at this; omega

theorem expo_neg_single (i : Fin q) (b : Fin m) :
    expo q m (-Pi.single (i, posB m false b) 1) = -Pi.single (Fin.castAdd q i, b) 1 := by
  rw [map_neg]; congr 1
  funext ⟨j, a⟩
  refine Fin.addCases (fun i' => ?_) (fun i' => ?_) j
  · rw [expo_apply_castAdd]
    by_cases h : i' = i ∧ a = b
    · obtain ⟨rfl, rfl⟩ := h; simp
    · rw [Pi.single_apply, Pi.single_apply, if_neg, if_neg]
      · intro h'; apply h; simp only [Prod.mk.injEq] at h'; exact ⟨Fin.castAdd_injective _ _ h'.1, h'.2⟩
      · intro h'; apply h; simp only [Prod.mk.injEq] at h'; exact ⟨h'.1, (posB_inj h'.2).2⟩
  · rw [expo_apply_natAdd, Pi.single_apply, Pi.single_apply, if_neg, if_neg, neg_zero]
    · intro h'; simp only [Prod.mk.injEq] at h'; exact castAdd_ne_natAdd' i i' h'.1.symm
    · intro h'; simp only [Prod.mk.injEq] at h'; exact Bool.noConfusion (posB_inj h'.2).1

end LaurentEquivalence
end Classicality
end
end
section

open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq)
open IwahoriModel (Rank)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace ZeroFamilyEquivariance
open LaurentWeylSmul WeylActionBlockInvariance

theorem cZero_castAdd {O : Type} [CommRing O] {q m : ℕ} (η' : Fin q → O) (n : ℕ) (i : Fin q) (b : Fin m) (a : Fin 1) :
    T.cZero (m := m) η' n (Fin.castAdd q i, b) a = AddMonoidAlgebra.single (-Pi.single (Fin.castAdd q i, b) 1) (η' i) := by
  simp only [T.cZero, Fin.addCases_left]

theorem cZero_natAdd {O : Type} [CommRing O] {q m : ℕ} (η' : Fin q → O) (n : ℕ) (i : Fin q) (b : Fin m) (a : Fin 1) :
    T.cZero (m := m) η' n (Fin.natAdd q i, b) a = 0 := by
  simp only [T.cZero]; rw [Fin.addCases_right]

theorem eqv_cZero {O : Type} [CommRing O] {q m : ℕ} (η' : Fin q → O) : Eqv (T.cZero (m := m) η') := by
  intro n w z a
  obtain ⟨j, b⟩ := z
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · rw [smul_def]; dsimp only
    rw [cZero_castAdd, cZero_castAdd, AddMonoidAlgebra.mapDomain_single]
    congr 1; funext yy; simp only [Pi.neg_apply, Pi.single_apply, inv_smul_eq_iff]; rfl
  · rw [smul_def]; dsimp only
    rw [cZero_natAdd, cZero_natAdd, AddMonoidAlgebra.mapDomain_zero]

end ZeroFamilyEquivariance

theorem rhoFam_holds : T.RhoFam := by
  intro _ L _ _ l q _ U Λ Λ₂ S Jl Jt 𝒬t 𝒬₂ twistedPlaceIndex ix₂ O E _ _ _ _ Lc pv κ 𝒢 hr hUnr hLoc hD hUU hGL hLC hops O' _ ϖ τ η' ct ρ hρ hct hdec
  choose Q y hQ hy hcd using hdec
  have hnil : ∀ n, 𝒬₂.o (Ideal.span {ϖ}) n ϖ ^ Λ.κ n = 0 := fun n => by
    rw [← congrFun hD.κ n]; exact LaurentSingleAlgebra.o_pow_kappa 𝒬₂ n ϖ
  have hf : ∀ n, WeylActionBlockInvariance.IsLiftedWeylEquivariant (fun z => ct n z 0) := fun n w z => hct n (LaurentWeylSmul.lw w) z 0
  obtain ⟨c₂, hc₂⟩ : ∃ c₂ : ℕ → PlaceRankIndex (q + q) Rank.r → Fin 1 → LaurentRingAtQ O' (q + q) Rank.r, ∀ n z a, c₂ n z a =
      WeylActionBlockInvariance.tr (fun z => ct n z 0) (fun z => -ct n z 0 * LaurentEquivalence.geo ϖ (Λ.κ n) (fun z => ct n z 0) z) z := ⟨_, fun _ _ _ => rfl⟩
  have hc₂e : Eqv c₂ := fun n w z a => by
    rw [hc₂, hc₂]
    exact WeylActionBlockInvariance.tr_eqv (hf n) (LaurentEquivalence.lEqv_mul (LaurentEquivalence.lEqv_neg (hf n)) (LaurentEquivalence.lEqv_geo _ _ (hf n))) w z
  have hφ : ∀ (k : Fin q × Bool × Fin (2 * Rank.r + 1)) n, 𝒬₂.laurentToHecke (Ideal.span {ϖ}) n (LaurentWeylSmul.sg O' q Rank.r (blockEsymmSub (firstBlock Rank.r) τ k)) ∈
      FixedPoints.subring (𝒬₂.R (Ideal.span {ϖ}) n) (NormFunctor.WQ (q + q) Rank.r) := fun k n => by
    intro w
    show w • _ = _
    rw [← LaurentSingleAlgebra.lau_mapDomain_eq_smul, ← WeylActionBlockInvariance.laurentWeylAction_apply, ← WeylActionBlockInvariance.sg_actW_lw, WeylActionBlockInvariance.laurentWeylAction_blockEsymmSub]
  have hkill : ∀ n (X W : LaurentRingAtQ O' q (2 * Rank.r)), 𝒬₂.laurentToHecke (Ideal.span {ϖ}) n (LaurentWeylSmul.sg O' q Rank.r
      (X + algebraMap O' (LaurentRingAtQ O' q (2 * Rank.r)) (ϖ ^ Λ.κ n) * W)) = 𝒬₂.laurentToHecke (Ideal.span {ϖ}) n (LaurentWeylSmul.sg O' q Rank.r X) := by
    intro n X W
    rw [map_add, map_mul, AlgHom.commutes, map_add, map_mul, LaurentSingleAlgebra.lau_algebraMap₂, Algebra.algebraMap_self, RingHom.id_apply, map_pow,
      hnil n, zero_mul, add_zero]
  let eX := Fintype.equivFin (Fin q × Bool × Fin (2 * Rank.r + 1))
  refine ⟨c₂, _, fun k n => ⟨_, hφ (eX.symm k) n⟩, eX.symm, hc₂e, ZeroFamilyEquivariance.eqv_cZero η', ?_, ?_, eX.symm.surjective,
    fun k n => (RiD.map_lau_eq_lau_sg hρ n _).symm⟩
  · intro n i a
    simp only [GlobalLevelData.P, Fin.sum_univ_one]
    constructor
    · rw [hc₂, WeylActionBlockInvariance.tr_castAdd, map_mul, hρ.o, RiD.map_lau_eq_lau_sg hρ]
    · rw [hc₂, WeylActionBlockInvariance.tr_natAdd]
      simp only [Fin.rev_rev, map_mul, hρ.o, RiD.map_lau_eq_lau_sg hρ, LaurentEquivalence.geo, map_neg, map_sum, map_pow, AlgHom.commutes, LaurentSingleAlgebra.lau_algebraMap₂,
        Algebra.algebraMap_self, RingHom.id_apply]
      exact LaurentEquivalence.trunc_inv _ _ _ (hnil n)
  · refine ⟨fun k n => LaurentWeylSmul.sg O' q Rank.r (blockEsymmSub (firstBlock Rank.r) τ (eX.symm k)),
      fun k n z _ => WeylActionBlockInvariance.tr (fun z => -Q n (eX.symm k) z) (fun z => Q n (eX.symm k) z * LaurentEquivalence.geo ϖ (Λ.κ n) (fun z => ct n z 0) z) z,
      fun k n w z a => WeylActionBlockInvariance.tr_eqv (LaurentEquivalence.lEqv_neg (WeylActionBlockInvariance.lEqv_of_blk (hQ n _))) (LaurentEquivalence.lEqv_mul (WeylActionBlockInvariance.lEqv_of_blk (hQ n _)) (LaurentEquivalence.lEqv_geo _ _ (hf n))) w z,
      fun k n => rfl, ?_⟩
    intro n z a
    obtain ⟨j, b⟩ := z
    have hsum : ∀ (F : Fin q × Bool × Fin (2 * Rank.r + 1) → LaurentRingAtQ O' q (2 * Rank.r)),
        ∑ k, LaurentWeylSmul.sg O' q Rank.r (blockEsymmSub (firstBlock Rank.r) τ (eX.symm k)) * LaurentWeylSmul.sg O' q Rank.r (F (eX.symm k)) =
        LaurentWeylSmul.sg O' q Rank.r (∑ x, blockEsymmSub (firstBlock Rank.r) τ x * F x) := fun F => by
      rw [map_sum]; simp only [map_mul]
      exact Equiv.sum_comp eX.symm (fun x => LaurentWeylSmul.sg O' q Rank.r (blockEsymmSub (firstBlock Rank.r) τ x) * LaurentWeylSmul.sg O' q Rank.r (F x))
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · have hC := hcd n (i, posB Rank.r false b)
      rw [if_pos ((LaurentWeylSmul.posB_mem_firstBlock_iff false b).mpr rfl)] at hC
      try dsimp only at hC
      have hs : LaurentWeylSmul.sg O' q Rank.r (AddMonoidAlgebra.single (-Pi.single (i, posB Rank.r false b) 1) (η' i)) =
          AddMonoidAlgebra.single (-Pi.single (Fin.castAdd q i, b) 1) (η' i) := by
        rw [LaurentWeylSmul.sg_eq_mapDomain, AddMonoidAlgebra.mapDomain_single, LaurentEquivalence.expo_neg_single]
      simp only [ZeroFamilyEquivariance.cZero_castAdd, hc₂, WeylActionBlockInvariance.tr_castAdd]
      have h1 := hsum (fun x => -Q n x (i, posB Rank.r false b))
      beta_reduce at h1
      rw [h1, ← hs, ← map_sub, hC, ← hkill n (∑ x, blockEsymmSub (firstBlock Rank.r) τ x * -Q n x (i, posB Rank.r false b)) (-y n (i, posB Rank.r false b))]
      congr 2
      simp only [mul_neg, Finset.sum_neg_distrib]; ring
    · have hC := hcd n (i, posB Rank.r true b.rev)
      rw [if_neg (by rw [LaurentWeylSmul.posB_mem_firstBlock_iff]; exact Bool.noConfusion)] at hC
      try dsimp only at hC
      simp only [ZeroFamilyEquivariance.cZero_natAdd, hc₂, WeylActionBlockInvariance.tr_natAdd]
      have h1 := hsum (fun x => Q n x (i, posB Rank.r true b.rev) * LaurentEquivalence.geo ϖ (Λ.κ n) (fun z => ct n z 0) (i, posB Rank.r true b.rev))
      beta_reduce at h1
      rw [h1, zero_sub, ← map_neg,
        ← hkill n (∑ x, blockEsymmSub (firstBlock Rank.r) τ x * (Q n x (i, posB Rank.r true b.rev) * LaurentEquivalence.geo ϖ (Λ.κ n) (fun z => ct n z 0) (i, posB Rank.r true b.rev))) (y n (i, posB Rank.r true b.rev) * LaurentEquivalence.geo ϖ (Λ.κ n) (fun z => ct n z 0) (i, posB Rank.r true b.rev))]
      congr 2
      rw [hC]
      simp only [← mul_assoc, ← Finset.sum_mul]; ring

end Classicality

end
end
section

namespace Classicality
namespace SiegelCochainTowers
theorem incQ : T.ConjugatePlacesExtension := conjugatePlacesExtension_of InvariantMapsStatements.invariantMapsConstruction_holds invariantsGenerated_holds
theorem cenEx : T.CenEx := cenExOf_holds IntegralDuality.central_element_acts_through_ring_element prinEx_holds UnitTorsionInputs.rayF UnitaryCusps.globEx
theorem kEend_of (hc : FrameSplitStatements.HeckeCharacterCongruence) (ha : FrameSplitStatements.FrameFirstHalfOf) : T.ExistsFrame :=
  existsFrameOfParts_holds hc ha frameSecondHalfOf_holds T.packageOfSlowGrowth_holds cEx packageExists_holds dSwap kE2_holds kosNak_holds UnitaryCusps.qglEx UnitaryCusps.levExN UnitaryCusps.globEx rhoEx_holds
    rhoFam_holds UnitTorsionInputs.familyAtQExists_holds IntegralDuality.levelChange_holds kerMap_holds IntegralDuality.twist modTw_holds modC_holds incQ sameP_closed occurrenceForPoints_holds occRel_holds sNatK_holds
    extPt_holds fibreTowerFinite_holds IntegralDuality.generalLinearCohomologyBounds_holds modEx_holds monoA_holds locIw_holds ptsId_holds datum_of_iwahoriFactorization
end SiegelCochainTowers
end Classicality
end
section

namespace Classicality
namespace SiegelCochainTowers
theorem kEend : T.ExistsFrame := kEend_of heckeCharacterCongruence_holds FrameSplitStatements.frameFirstHalfOf_holds
end SiegelCochainTowers
end Classicality
end

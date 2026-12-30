import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.UProductsTraceRelation
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.TraceWeylLift
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TraceRelations.TraceSurjective
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.DoubleCosets.ProductSystems
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.NormFunctor.Statements
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq)
open NormFunctor (LvJ IsHyperspecialOutsideLevel MaximalCompactAtQ IwahoriPowerSubgroupPi GQ)
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace SingleHeckePreservesTrace
open T TracePreservingOperators
section
variable {L : Fld} [NumberField L] [IsCMField L] {m l q h : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U} {Λ₂ : AuxiliaryLocalData L l (q + q) U}
  {𝒬 : GlobalLevelData Λ m (GLa L m)} {𝒬₂ : GlobalLevelData Λ₂ m (GLa L m)} {O A : Type} [CommRing O] [CommRing A] [Algebra O A] {J : Ideal A}
  {η : Fin h → A} {c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m} {c₂ : ℕ → PlaceRankIndex (q + q) m → Fin h → LaurentRingAtQ O (q + q) m}
  {hD : IsDbl Λ Λ₂} {Pk : CochainPackage 𝒬 J (GLq L m) (AdelicGLBiSet L m) η c} {Pk₂ : CochainPackage 𝒬₂ J (GLq L m) (AdelicGLBiSet L m) η c₂} {n : ℕ}

theorem rel_unique {X : ModuleCat.{0} A} {Y : Finset (GQ (Λ₂.w n) m)} {x x' : ((Pk.𝒞.F n).obj X).V}
    {x₂ : ((Pk₂.𝒞.F n).obj X).V} (h1 : Rel hD Pk Pk₂ n X Y x x₂) (h2 : Rel hD Pk Pk₂ n X Y x' x₂) : x = x' :=
  by apply Pk.hC.inj n X; funext z; exact (h1 z).trans (h2 z).symm

theorem presMul {a b : 𝒬.R J n} {a' b' : 𝒬₂.R J n} (ha : Pres hD Pk Pk₂ n a a') (hb : Pres hD Pk Pk₂ n b b') :
    Pres hD Pk Pk₂ n (a * b) (a' * b') := by
  intro X Y hY x x₂ hx
  rw [mul_smul, mul_smul]
  exact ha X Y hY _ _ (hb X Y hY _ _ hx)

theorem presInv (hr : ∀ X Y, TraceMapCharacterisation.IsRep Λ₂ m n Y → ∀ x₂, ∃ x, Rel hD Pk Pk₂ n X Y x x₂)
    {u : (𝒬.R J n)ˣ} {u' : (𝒬₂.R J n)ˣ} (hu : Pres hD Pk Pk₂ n u u') : Pres hD Pk Pk₂ n ↑u⁻¹ ↑u'⁻¹ := by
  intro X Y hY x x₂ hx
  obtain ⟨x'', hx''⟩ := hr X Y hY ((↑u'⁻¹ : 𝒬₂.R J n) • x₂)
  have h3 := hu X Y hY _ _ hx''
  rw [smul_smul, Units.mul_inv, one_smul] at h3
  have h4 := rel_unique h3 hx
  rw [← h4, smul_smul, Units.inv_mul, one_smul]
  exact hx''

theorem first_zero (k : Fin m) (hk : k.val = 0) : TameTaylorWilesSystems.firstS m (k.val + 1) = {k} := by
  ext i
  simp only [TameTaylorWilesSystems.firstS, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
  omega

theorem first_succ (k : Fin m) (j : ℕ) (hk : k.val = j + 1) :
    TameTaylorWilesSystems.firstS m (k.val + 1) = insert k (TameTaylorWilesSystems.firstS m (j + 1)) ∧ k ∉ TameTaylorWilesSystems.firstS m (j + 1) := by
  constructor
  · ext i
    simp only [TameTaylorWilesSystems.firstS, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  · simp only [TameTaylorWilesSystems.firstS, Finset.mem_filter, Finset.mem_univ, true_and]
    omega

theorem presOne (hr : ∀ X Y, TraceMapCharacterisation.IsRep Λ₂ m n Y → ∀ x₂, ∃ x, Rel hD Pk Pk₂ n X Y x x₂)
    (f : Fin m → (𝒬.R J n)ˣ) (f₂ : Fin m → (𝒬₂.R J n)ˣ)
    (hP : ∀ k : Fin m, Pres hD Pk Pk₂ n (∏ i ∈ TameTaylorWilesSystems.firstS m (k.val + 1), (f i : 𝒬.R J n))
      (∏ i ∈ TameTaylorWilesSystems.firstS m (k.val + 1), (f₂ i : 𝒬₂.R J n))) (k : Fin m) : Pres hD Pk Pk₂ n (f k) (f₂ k) := by
  rcases Nat.eq_zero_or_eq_succ_pred k.val with hk | hk
  · have := hP k
    rwa [first_zero k hk, Finset.prod_singleton, Finset.prod_singleton] at this
  · set j := k.val.pred
    have hj : j < m := by omega
    obtain ⟨e1, e2⟩ := first_succ k j hk
    have hk' : (⟨j, hj⟩ : Fin m).val + 1 = j + 1 := rfl
    have hP' := hP ⟨j, hj⟩
    rw [hk'] at hP'
    have hPk := hP k
    rw [e1, Finset.prod_insert e2, Finset.prod_insert e2] at hPk
    have hv : Pres hD Pk Pk₂ n ↑(∏ i ∈ TameTaylorWilesSystems.firstS m (j + 1), f i) ↑(∏ i ∈ TameTaylorWilesSystems.firstS m (j + 1), f₂ i) := by
      rw [Units.coe_prod, Units.coe_prod]; exact hP'
    have hPk' : Pres hD Pk Pk₂ n ↑(f k * ∏ i ∈ TameTaylorWilesSystems.firstS m (j + 1), f i) ↑(f₂ k * ∏ i ∈ TameTaylorWilesSystems.firstS m (j + 1), f₂ i) := by
      rw [Units.val_mul, Units.coe_prod, Units.val_mul, Units.coe_prod]; exact hPk
    have hw := presMul hPk' (presInv hr hv)
    rw [← Units.val_mul, ← Units.val_mul, mul_inv_cancel_right, mul_inv_cancel_right] at hw
    exact hw

end

theorem torusOperatorsPreserveTrace_of (h1 : TracePreservingOperators.TrRng) (h2 : HeckeProductPreservesTrace.UOperatorsPreserveTrace) : TracePreservingOperators.TorusOperatorsPreserveTrace := by
  intro L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp hm hG hJ hA hη hl Λ₂ 𝒬₂ ix₂ c₂ Pk₂ hD hG₂ hκ hix hcp hc n z
  have hr := h1 L m l q h U Λ 𝒬 Jl S ix O A 𝒢 σ J η c Pk P jp hm hG hJ hA hη hl Λ₂ 𝒬₂ ix₂ c₂ Pk₂ hD hG₂ hκ hix hcp hc n
  have hP := h2 L m l q h U Λ 𝒬 Jl S ix O A 𝒢 σ J η c Pk P jp hm hG hJ hA hη hl Λ₂ 𝒬₂ ix₂ c₂ Pk₂ hD hG₂ hκ hix hcp hc n
  exact presOne hr (fun k => 𝒬.t J n (z.1, k)) (fun k => 𝒬₂.t J n (Fin.castAdd q z.1, k)) (fun k => hP (z.1, k)) z.2

end SingleHeckePreservesTrace
end Classicality
end
end
section

noncomputable section
namespace Classicality
namespace TracePreservingOperators

theorem diamondsPreserveTrace_holds : DiamondsPreserveTrace := DiamondPreservesTrace.diamondsPreserveTrace₂

theorem genOp_holds : GenOp := GlobalOperatorPreservesTrace.genOp

theorem torusOperatorsPreserveTrace_holds (hr : TrRng) : TorusOperatorsPreserveTrace := SingleHeckePreservesTrace.torusOperatorsPreserveTrace_of hr HeckeProductTraceSums.uPres

end TracePreservingOperators
namespace HeckeProductPreservesTrace

theorem uPres_holds : UOperatorsPreserveTrace := HeckeProductTraceSums.uPres

end HeckeProductPreservesTrace
end Classicality

end
end
section

noncomputable section
namespace Classicality
namespace TraceRepresentativeProperties
theorem trRep_holds : TrRep := TraceRepresentativeExistence.rep
theorem trIn_holds : TrIn := TraceLevelInvariance.traceRepresentativeProperty_holds
theorem traceIndepOfRepresentatives_holds₂ : TraceIndepOfRepresentatives := TraceRepresentativeIndependence.traceIndepOfRepresentatives_holds
end TraceRepresentativeProperties
namespace TraceMapCharacterisation
theorem trEx_of (h₅ : TraceRepresentativeProperties.TrKer) (h₆ : TraceRepresentativeProperties.TrDn) (h₇ : TraceRepresentativeProperties.TrUp) : TrEx :=
  TraceDownConstruction.asm TraceRepresentativeProperties.trRep_holds TraceRepresentativeProperties.trIn_holds TraceRepresentativeProperties.trOnto_holds TraceRepresentativeProperties.traceIndepOfRepresentatives_holds₂ h₅ h₆ h₇
theorem trEx_of' (hQ : TraceRelations.TrGenQ) (hC : TraceRelations.TrGenC) (hW : TraceRelations.WeylOperatorsCommuteTrace) (h₇ : TraceRepresentativeProperties.TrUp) : TrEx :=
  trEx_of (TraceRepresentativeProperties.trKer_holds TraceRepresentativeProperties.trIn_holds hQ hC)
    (TraceRepresentativeProperties.trDn_holds TraceRepresentativeProperties.trIn_holds (TraceRepresentativeProperties.trKer_holds TraceRepresentativeProperties.trIn_holds hQ hC) hW) h₇
end TraceMapCharacterisation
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
namespace TraceCorestrictionIdentities
open T TraceMapCharacterisation
def KeyT : Prop := ForallGLData fun L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp => ∀ (Λ₂ : AuxiliaryLocalData L l (q + q) U)
  (𝒬₂ : GlobalLevelData Λ₂ m (GLa L m)) ix₂ (c₂ : ℕ → PlaceRankIndex (q + q) m → Fin h → LaurentRingAtQ O (q + q) m) (Pk₂ : CochainPackage 𝒬₂ J (GLq L m) (AdelicGLBiSet L m) η c₂) (hD : IsDbl Λ Λ₂),
  GeneralLinearGlobalData 𝒬₂ Jl ix₂ → (∀ n, Λ.κ n = 0 ∨ (l : A) ^ n ∈ J ^ Λ.κ n) → (∀ n j, ∃ i, ix n i = ix₂ n j) →
  (∀ n i, (∀ k ≤ m, 0 < k → ∃ j, ix n j = (cP (Λ.w n i), k, true)) ∧ ∃ j, ix n j = (cP (Λ.w n i), m, false)) →
  (∀ n i b a, c₂ n (Fin.castAdd q i, b) a = extendLaurent (c n (i, b) a) ∧ c₂ n (Fin.natAdd q i, b) a = 0) →
  ∀ n i k j r', ix n j = (cP (Λ.w n i), k, true) → 𝒬₂.IsElementarySymmetricInvariant J n (Fin.natAdd q i) k r' →
  ∀ X Y, IsRep Λ₂ m n Y → ∀ x₂ z, TraceMapCharacterisation.trZ 𝒬₂ n Y (Pk₂.e n X (InvariantRing.val _ _ r' • x₂)) z =
    ((𝒬.X n j).map fun g => TraceMapCharacterisation.trZ 𝒬₂ n Y (Pk₂.e n X x₂) (g⁻¹ • z)).sum
def KeyF : Prop := ForallGLData fun L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp => ∀ (Λ₂ : AuxiliaryLocalData L l (q + q) U)
  (𝒬₂ : GlobalLevelData Λ₂ m (GLa L m)) ix₂ (c₂ : ℕ → PlaceRankIndex (q + q) m → Fin h → LaurentRingAtQ O (q + q) m) (Pk₂ : CochainPackage 𝒬₂ J (GLq L m) (AdelicGLBiSet L m) η c₂) (hD : IsDbl Λ Λ₂),
  GeneralLinearGlobalData 𝒬₂ Jl ix₂ → (∀ n, Λ.κ n = 0 ∨ (l : A) ^ n ∈ J ^ Λ.κ n) → (∀ n j, ∃ i, ix n i = ix₂ n j) →
  (∀ n i, (∀ k ≤ m, 0 < k → ∃ j, ix n j = (cP (Λ.w n i), k, true)) ∧ ∃ j, ix n j = (cP (Λ.w n i), m, false)) →
  (∀ n i b a, c₂ n (Fin.castAdd q i, b) a = extendLaurent (c n (i, b) a) ∧ c₂ n (Fin.natAdd q i, b) a = 0) →
  ∀ n i j e u, ix n j = (cP (Λ.w n i), m, false) → 𝒬₂.IsElementarySymmetricInvariant J n (Fin.natAdd q i) m e → u * e = 1 →
  ∀ X Y, IsRep Λ₂ m n Y → ∀ x₂ z, TraceMapCharacterisation.trZ 𝒬₂ n Y (Pk₂.e n X (InvariantRing.val _ _ u • x₂)) z =
    ((𝒬.X n j).map fun g => TraceMapCharacterisation.trZ 𝒬₂ n Y (Pk₂.e n X x₂) (g⁻¹ • z)).sum
theorem trCorE_of (hT : KeyT) (hF : KeyF) : TraceMapCharacterisation.TrCorE := by
  intro L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp hm hG hJ hA hη hl Λ₂ 𝒬₂ ix₂ c₂ Pk₂ hD hG₂ hκ hix hcp hc τ τ' hTr
  refine ⟨fun n i k j r' hj hE => ?_, fun n i j e u hj hE hu => ?_⟩
  · exact CoefficientCastComparison.cor_of hD hTr n _ r' (CoefficientCastComparison.cmp_of hD Pk Pk₂ n j _ (hT L m l q h U Λ 𝒬 Jl S ix O A 𝒢 σ J η c Pk P jp hm hG hJ hA hη hl Λ₂ 𝒬₂ ix₂ c₂ Pk₂ hD hG₂ hκ hix hcp hc n i k j r' hj hE))
  · exact CoefficientCastComparison.cor_of hD hTr n _ u (CoefficientCastComparison.cmp_of hD Pk Pk₂ n j _ (hF L m l q h U Λ 𝒬 Jl S ix O A 𝒢 σ J η c Pk P jp hm hG hJ hA hη hl Λ₂ 𝒬₂ ix₂ c₂ Pk₂ hD hG₂ hκ hix hcp hc n i j e u hj hE hu))
end TraceCorestrictionIdentities
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace LocalTraceIdentities
def KeyLoc : Prop := NormFunctor.C.ForallRepsAtQ fun _ _ _ q w m M ϖ u T N _ _ _ ρ =>
  (M : T) = 0 → (∀ i, (Ideal.absNorm (w i).asIdeal : T) = 1) → ∀ x ∈ NormFunctor.fixedVectors₂ ρ (NormFunctor.IwahoriPowerSubgroupPi w m M), ∀ (i : Fin q) (k : ℕ), k ≤ m →
    NormFunctor.hkG ρ (NormFunctor.MaximalCompactAtQ w m) (NormFunctor.IwahoriPowerSubgroupPi w m M) 1
        (∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard k, NormFunctor.hkG ρ (NormFunctor.IwahoriPowerSubgroupPi w m M) (NormFunctor.IwahoriPowerSubgroupPi w m M) (NormFunctor.piQ ϖ i S) x) =
      NormFunctor.hkG ρ (NormFunctor.MaximalCompactAtQ w m) (NormFunctor.MaximalCompactAtQ w m) (NormFunctor.piQ ϖ i (TameTaylorWilesSystems.firstS m k)) (NormFunctor.hkG ρ (NormFunctor.MaximalCompactAtQ w m) (NormFunctor.IwahoriPowerSubgroupPi w m M) 1 x)
def MaximalCompactAtConjugatePlaces {L : CharactersWithLocalConditions.Fld} [NumberField L] {l q : ℕ} {U : Ultrafilter ℕ} (Λ₂ : AuxiliaryLocalData L l (q + q) U) (m n : ℕ) :
    Subgroup (NormFunctor.GQ (Λ₂.w n) m) :=
  NormFunctor.MaximalCompactAtQ (Λ₂.w n) m ⊓ Subgroup.pi (Set.range (Fin.castAdd q)) fun _ => ⊥
open UnitaryLift (cP) in
open T TraceMapCharacterisation in
def KeyC : Prop := ForallGLData fun L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp => ∀ (Λ₂ : AuxiliaryLocalData L l (q + q) U)
  (𝒬₂ : GlobalLevelData Λ₂ m (ArithmeticGroupCohomology.GLa L m)) ix₂ (c₂ : ℕ → PlaceRankIndex (q + q) m → Fin h → LaurentRingAtQ O (q + q) m)
  (Pk₂ : CochainPackage 𝒬₂ J (ArithmeticGroupCohomology.GLq L m) (AdelicGLBiSet L m) η c₂) (hD : IsDbl Λ Λ₂),
  GeneralLinearGlobalData 𝒬₂ Jl ix₂ → (∀ n, Λ.κ n = 0 ∨ (l : A) ^ n ∈ J ^ Λ.κ n) → (∀ n j, ∃ i, ix n i = ix₂ n j) →
  (∀ n i, (∀ k ≤ m, 0 < k → ∃ j, ix n j = (cP (Λ.w n i), k, true)) ∧ ∃ j, ix n j = (cP (Λ.w n i), m, false)) →
  (∀ n i b a, c₂ n (Fin.castAdd q i, b) a = extendLaurent (c n (i, b) a) ∧ c₂ n (Fin.natAdd q i, b) a = 0) →
  ∀ n i k j, ix n j = (cP (Λ.w n i), k, true) → ∀ Xm : Multiset (ArithmeticGroupCohomology.GLa L m),
    (𝒬₂.D n).IsDoubleCosetList (MaximalCompactAtConjugatePlaces Λ₂ m n) (NormFunctor.piQ (Λ₂.π n) (Fin.natAdd q i) (TameTaylorWilesSystems.firstS m k)) Xm →
    ∀ X Y, IsRep Λ₂ m n Y → ∀ x₂ z, ((𝒬.X n j).map fun g => TraceMapCharacterisation.trZ 𝒬₂ n Y (Pk₂.e n X x₂) (g⁻¹ • z)).sum =
      (Xm.map fun g => TraceMapCharacterisation.trZ 𝒬₂ n Y (Pk₂.e n X x₂) (g⁻¹ • z)).sum
def KeyBr : Prop := KeyLoc → KeyC → TraceCorestrictionIdentities.KeyT
theorem keyT_of (h₁ : KeyLoc) (h₂ : KeyC) (h₃ : KeyBr) : TraceCorestrictionIdentities.KeyT := h₃ h₁ h₂
end LocalTraceIdentities
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq)
open NormFunctor (LvJ IsHyperspecialOutsideLevel MaximalCompactAtQ IwahoriPowerSubgroupPi GQ fixedVectors₂ hkG piQ)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace ConjugatePlaceHeckeData
section
variable {L : Fld} [NumberField L] {m l q : ℕ} {U : Ultrafilter ℕ}
abbrev wc (Λ₂ : AuxiliaryLocalData L l (q + q) U) (n : ℕ) : Fin q → IsDedekindDomain.HeightOneSpectrum (𝓞 L) := fun i => Λ₂.w n (Fin.natAdd q i)
abbrev pc (Λ₂ : AuxiliaryLocalData L l (q + q) U) (n : ℕ) : ∀ i, (TameTaylorWilesSystems.Fv (wc Λ₂ n i))ˣ := fun i => Λ₂.π n (Fin.natAdd q i)
abbrev uc (Λ₂ : AuxiliaryLocalData L l (q + q) U) (n : ℕ) : ∀ i, (TameTaylorWilesSystems.Fv (wc Λ₂ n i))ˣ := fun i => Λ₂.u n (Fin.natAdd q i)
def conjugatePlacesEmbedding (Λ₂ : AuxiliaryLocalData L l (q + q) U) (m n : ℕ) (g : GQ (wc Λ₂ n) m) : GQ (Λ₂.w n) m :=
  fun a => Fin.addCases (motive := fun a => TameTaylorWilesSystems.Gv (Λ₂.w n a) m) (fun _ => 1) (fun i => g i) a
theorem conjugatePlacesEmbedding_castAdd (Λ₂ : AuxiliaryLocalData L l (q + q) U) (m n : ℕ) (g : GQ (wc Λ₂ n) m) (i : Fin q) : conjugatePlacesEmbedding Λ₂ m n g (Fin.castAdd q i) = 1 :=
  by unfold conjugatePlacesEmbedding; exact Fin.addCases_left (motive := fun a => TameTaylorWilesSystems.Gv (Λ₂.w n a) m) i
theorem conjugatePlacesEmbedding_natAdd (Λ₂ : AuxiliaryLocalData L l (q + q) U) (m n : ℕ) (g : GQ (wc Λ₂ n) m) (i : Fin q) : conjugatePlacesEmbedding Λ₂ m n g (Fin.natAdd q i) = g i :=
  by unfold conjugatePlacesEmbedding; exact Fin.addCases_right (motive := fun a => TameTaylorWilesSystems.Gv (Λ₂.w n a) m) i
def emb (Λ₂ : AuxiliaryLocalData L l (q + q) U) (m n : ℕ) : GQ (wc Λ₂ n) m →* GQ (Λ₂.w n) m where
  toFun := conjugatePlacesEmbedding Λ₂ m n
  map_one' := by
    funext a; refine Fin.addCases (fun i => ?_) (fun i => ?_) a
    · rw [conjugatePlacesEmbedding_castAdd]; rfl
    · rw [conjugatePlacesEmbedding_natAdd]; rfl
  map_mul' g h := by
    funext a; refine Fin.addCases (fun i => ?_) (fun i => ?_) a
    · rw [Pi.mul_apply, conjugatePlacesEmbedding_castAdd, conjugatePlacesEmbedding_castAdd, conjugatePlacesEmbedding_castAdd, one_mul]
    · rw [Pi.mul_apply, conjugatePlacesEmbedding_natAdd, conjugatePlacesEmbedding_natAdd, conjugatePlacesEmbedding_natAdd]; rfl
theorem emb_l (Λ₂ : AuxiliaryLocalData L l (q + q) U) (m n : ℕ) (g : GQ (wc Λ₂ n) m) (i : Fin q) : emb Λ₂ m n g (Fin.castAdd q i) = 1 :=
  conjugatePlacesEmbedding_castAdd Λ₂ m n g i
theorem emb_r (Λ₂ : AuxiliaryLocalData L l (q + q) U) (m n : ℕ) (g : GQ (wc Λ₂ n) m) (i : Fin q) : emb Λ₂ m n g (Fin.natAdd q i) = g i :=
  conjugatePlacesEmbedding_natAdd Λ₂ m n g i
variable {A : Type} [CommRing A]
abbrev conjugatePlacesFunctionRep {Λ₂ : AuxiliaryLocalData L l (q + q) U} (𝒬₂ : GlobalLevelData Λ₂ m (GLa L m)) (J : Ideal A) (n : ℕ) (X : ModuleCat.{0} A) :
    Representation (A ⧸ J ^ Λ₂.κ n) (GQ (wc Λ₂ n) m) (NormFunctor.HSetFunctionStatements.kernelInvariantFunctions (𝒬₂.D n) (AdelicGLBiSet L m) (A ⧸ J ^ Λ₂.κ n) (CoefficientReduction Λ₂ J n X)) :=
  (NormFunctor.DoubleCosetFunctionSum.quotientCoefficientFunctionRep 𝒬₂ J (AdelicGLBiSet L m) n X).comp (emb Λ₂ m n)
end
section
variable {L : Fld} [NumberField L] {m l q : ℕ} {U : Ultrafilter ℕ} {Λ₂ : AuxiliaryLocalData L l (q + q) U} {n : ℕ}
theorem emb_mem {H : ∀ a, Subgroup (TameTaylorWilesSystems.Gv (Λ₂.w n a) m)} {g : GQ (wc Λ₂ n) m} (hg : g ∈ Subgroup.pi Set.univ fun i => H (Fin.natAdd q i)) :
    emb Λ₂ m n g ∈ Subgroup.pi Set.univ H := by
  rw [Subgroup.mem_pi] at hg ⊢
  intro a _
  refine Fin.addCases (motive := fun a => emb Λ₂ m n g a ∈ H a) (fun i => ?_) (fun i => ?_) a
  · rw [emb_l]; exact one_mem _
  · rw [emb_r]; exact hg i (Set.mem_univ _)
variable {A : Type} [CommRing A] {𝒬₂ : GlobalLevelData Λ₂ m (GLa L m)} {J : Ideal A} {X : ModuleCat.{0} A}
theorem fix_res {H : ∀ a, Subgroup (TameTaylorWilesSystems.Gv (Λ₂.w n a) m)} {f : NormFunctor.HSetFunctionStatements.kernelInvariantFunctions (𝒬₂.D n) (AdelicGLBiSet L m) (A ⧸ J ^ Λ₂.κ n) (CoefficientReduction Λ₂ J n X)}
    (hf : f ∈ fixedVectors₂ (NormFunctor.DoubleCosetFunctionSum.quotientCoefficientFunctionRep 𝒬₂ J (AdelicGLBiSet L m) n X) (Subgroup.pi Set.univ H)) :
    f ∈ fixedVectors₂ (conjugatePlacesFunctionRep 𝒬₂ J n X) (Subgroup.pi Set.univ fun i => H (Fin.natAdd q i)) := by
  simp only [fixedVectors₂, Submodule.mem_iInf, LinearMap.mem_ker] at hf ⊢
  intro g hg
  exact hf (emb Λ₂ m n g) (emb_mem hg)
end
def TrRep : Prop := ∀ (L : Fld) [NumberField L] [IsCMField L] (m l q : ℕ) (U : Ultrafilter ℕ) (Λ₂ : AuxiliaryLocalData L l (q + q) U)
  (𝒬₂ : GlobalLevelData Λ₂ m (GLa L m)) (A : Type) [CommRing A] (J : Ideal A) (n : ℕ) (X : ModuleCat.{0} A) (Y : Finset (GQ (Λ₂.w n) m)),
  0 < m → TraceMapCharacterisation.IsRep Λ₂ m n Y → ∀ f ∈ fixedVectors₂ (conjugatePlacesFunctionRep 𝒬₂ J n X) (IwahoriPowerSubgroupPi (wc Λ₂ n) m (l ^ n)), ∀ z,
    (hkG (conjugatePlacesFunctionRep 𝒬₂ J n X) (MaximalCompactAtQ (wc Λ₂ n) m) (IwahoriPowerSubgroupPi (wc Λ₂ n) m (l ^ n)) 1 f).1 z = TraceMapCharacterisation.trZ 𝒬₂ n Y f.1 z
def UOperatorIsDoubleCoset : Prop := ∀ (L : Fld) [NumberField L] [IsCMField L] (m l q : ℕ) (U : Ultrafilter ℕ) (Λ₂ : AuxiliaryLocalData L l (q + q) U)
  (𝒬₂ : GlobalLevelData Λ₂ m (GLa L m)) (A : Type) [CommRing A] (J : Ideal A) (𝒞 : PrimeToPFunctor A (GLq L m) U (𝒬₂.R J))
  (e : ∀ n (X : ModuleCat.{0} A), ((𝒞.F n).obj X).V →+ (AdelicGLBiSet L m → CoefficientReduction Λ₂ J n X)) (hC : IsC 𝒬₂ J (GLq L m) (AdelicGLBiSet L m) 𝒞 e),
  0 < m → ∀ n X (i : Fin q) (a : Fin m) x z,
    e n X ((∏ b ∈ TameTaylorWilesSystems.firstS m (a.val + 1), (𝒬₂.t J n (Fin.natAdd q i, b) : 𝒬₂.R J n)) • x) z =
      (hkG (conjugatePlacesFunctionRep 𝒬₂ J n X) (IwahoriPowerSubgroupPi (wc Λ₂ n) m (l ^ n)) (IwahoriPowerSubgroupPi (wc Λ₂ n) m (l ^ n)) (piQ (pc Λ₂ n) i (TameTaylorWilesSystems.firstS m (a.val + 1)))
        ⟨e n X x, NormFunctor.DoubleCosetFunctionSum.e_K0 hC n X x⟩).1 z
def TrT : Prop := ∀ (L : Fld) [NumberField L] [IsCMField L] (m l q : ℕ) (U : Ultrafilter ℕ) (Λ₂ : AuxiliaryLocalData L l (q + q) U)
  (𝒬₂ : GlobalLevelData Λ₂ m (GLa L m)) (A : Type) [CommRing A] (J : Ideal A) (𝒞 : PrimeToPFunctor A (GLq L m) U (𝒬₂.R J))
  (e : ∀ n (X : ModuleCat.{0} A), ((𝒞.F n).obj X).V →+ (AdelicGLBiSet L m → CoefficientReduction Λ₂ J n X)) (hC : IsC 𝒬₂ J (GLq L m) (AdelicGLBiSet L m) 𝒞 e),
  0 < m → 0 < l → ∀ n, ((l ^ n : ℕ) : A ⧸ J ^ Λ₂.κ n) = 0 → ∀ X (i : Fin q) (S : Finset (Fin m)) x z,
    (hkG (conjugatePlacesFunctionRep 𝒬₂ J n X) (MaximalCompactAtQ (wc Λ₂ n) m) (IwahoriPowerSubgroupPi (wc Λ₂ n) m (l ^ n)) 1
      ⟨e n X ((∏ b ∈ S, (𝒬₂.t J n (Fin.natAdd q i, b) : 𝒬₂.R J n)) • x), NormFunctor.DoubleCosetFunctionSum.e_K0 hC n X _⟩).1 z =
    (hkG (conjugatePlacesFunctionRep 𝒬₂ J n X) (MaximalCompactAtQ (wc Λ₂ n) m) (IwahoriPowerSubgroupPi (wc Λ₂ n) m (l ^ n)) 1
      (hkG (conjugatePlacesFunctionRep 𝒬₂ J n X) (IwahoriPowerSubgroupPi (wc Λ₂ n) m (l ^ n)) (IwahoriPowerSubgroupPi (wc Λ₂ n) m (l ^ n)) (piQ (pc Λ₂ n) i S)
        ⟨e n X x, NormFunctor.DoubleCosetFunctionSum.e_K0 hC n X x⟩)).1 z
def ConjugatePlaceDoubleCosetSystem : Prop := ∀ (L : Fld) [NumberField L] [IsCMField L] (m l q : ℕ) (U : Ultrafilter ℕ) (Λ₂ : AuxiliaryLocalData L l (q + q) U)
  (𝒬₂ : GlobalLevelData Λ₂ m (GLa L m)) (A : Type) [CommRing A] (J : Ideal A) (n : ℕ) (X : ModuleCat.{0} A) (i : Fin q) (k : ℕ),
  0 < m → ∃ Xm : Multiset (GLa L m), (𝒬₂.D n).IsDoubleCosetList (LocalTraceIdentities.MaximalCompactAtConjugatePlaces Λ₂ m n) (piQ (Λ₂.π n) (Fin.natAdd q i) (TameTaylorWilesSystems.firstS m k)) Xm ∧
    ∀ F ∈ fixedVectors₂ (conjugatePlacesFunctionRep 𝒬₂ J n X) (MaximalCompactAtQ (wc Λ₂ n) m), ∀ z,
      (Xm.map fun g => F.1 (g⁻¹ • z)).sum = (hkG (conjugatePlacesFunctionRep 𝒬₂ J n X) (MaximalCompactAtQ (wc Λ₂ n) m) (MaximalCompactAtQ (wc Λ₂ n) m) (piQ (pc Λ₂ n) i (TameTaylorWilesSystems.firstS m k)) F).1 z
section
variable {L : Fld} [NumberField L] [IsCMField L] {m l q : ℕ} {U : Ultrafilter ℕ} {Λ₂ : AuxiliaryLocalData L l (q + q) U} {𝒬₂ : GlobalLevelData Λ₂ m (GLa L m)}
theorem traceOnFunctions_sum {V ι : Type} [AddCommMonoid V] (n : ℕ) (Y : Finset (GQ (Λ₂.w n) m)) (t : Finset ι) (f : ι → AdelicGLBiSet L m → V) (z : AdelicGLBiSet L m) :
    TraceMapCharacterisation.trZ 𝒬₂ n Y (∑ s ∈ t, f s) z = ∑ s ∈ t, TraceMapCharacterisation.trZ 𝒬₂ n Y (f s) z := by
  simp only [TraceMapCharacterisation.trZ, Finset.sum_apply]; exact Finset.sum_comm
end
end ConjugatePlaceHeckeData
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField CategoryTheory
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq)
open NormFunctor (MaximalCompactAtQ IwahoriPowerSubgroupPi GQ fixedVectors₂ hkG)
open scoped Classical

noncomputable section
namespace Classicality
namespace TraceRepresentativeRestriction
section gen
variable {G T N : Type} [Group G] [CommRing T] [AddCommGroup N] [Module T N] (ρ : Representation T G N)
theorem repSumG (J J' : Subgroup G) (Ys : Finset G) (hY : ∀ k ∈ J, ∃! y, y ∈ Ys ∧ y⁻¹ * k ∈ J')
    (hYJ : ∀ y ∈ Ys, y ∈ J) (hfin : Finite (J ⧸ TameTaylorWilesSystems.cap J J' 1)) (x : N) (hx : x ∈ fixedVectors₂ ρ J') :
    hkG ρ J J' 1 x = ∑ y ∈ Ys, ρ y x := by
  have := Fintype.ofFinite (J ⧸ TameTaylorWilesSystems.cap J J' 1)
  simp only [fixedVectors₂, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at hx
  have hcap : ∀ {a b : J}, ((a : G)⁻¹ * b ∈ J') → (QuotientGroup.mk a : J ⧸ TameTaylorWilesSystems.cap J J' 1) = QuotientGroup.mk b := by
    intro a b h
    refine QuotientGroup.eq.2 ?_
    rw [TameTaylorWilesSystems.cap, Subgroup.mem_subgroupOf, Subgroup.mem_map]
    exact ⟨_, h, by simp⟩
  have hex : ∀ c : J ⧸ TameTaylorWilesSystems.cap J J' 1, ∃ y, y ∈ Ys ∧ y⁻¹ * ((c.out : J) : G) ∈ J' :=
    fun c => (hY _ c.out.2).exists
  rw [hkG, finsum_eq_sum_of_fintype, LinearMap.sum_apply]
  apply Finset.sum_bij (fun c _ => (hex c).choose)
  · intro c _; exact (hex c).choose_spec.1
  · intro c1 _ c2 _ he
    have s1 := (hex c1).choose_spec.2
    have s2 := (hex c2).choose_spec.2
    rw [he] at s1
    have h12 : (((c1.out : J) : G))⁻¹ * ((c2.out : J) : G) ∈ J' := by
      have := mul_mem (inv_mem s1) s2
      simpa [mul_assoc] using this
    exact (QuotientGroup.out_eq' c1).symm.trans ((hcap h12).trans (QuotientGroup.out_eq' c2))
  · intro b hb
    refine ⟨QuotientGroup.mk ⟨b, hYJ b hb⟩, Finset.mem_univ _, ?_⟩
    apply (hY _ (QuotientGroup.mk (s := TameTaylorWilesSystems.cap J J' 1) (⟨b, hYJ b hb⟩ : J)).out.2).unique (hex _).choose_spec
    refine ⟨hb, ?_⟩
    obtain ⟨dd, hd⟩ := QuotientGroup.mk_out_eq_mul (TameTaylorWilesSystems.cap J J' 1) (⟨b, hYJ b hb⟩ : J)
    have hdm : ((dd : J) : G) ∈ J'.map (MulAut.conj (1 : G)).toMonoidHom := Subgroup.mem_subgroupOf.1 dd.2
    rw [Subgroup.mem_map] at hdm
    obtain ⟨e', he', hde⟩ := hdm
    rw [hd, Subgroup.coe_mul, ← hde]
    simpa using he'
  · intro c _
    have s := (hex c).choose_spec.2
    set y := (hex c).choose
    have e1 := hx _ s
    rw [mul_one, show ((c.out : J) : G) = y * (y⁻¹ * ((c.out : J) : G)) by group, map_mul, Module.End.mul_apply, e1, Module.End.one_apply]
end gen

section tr
variable {L : Fld} [NumberField L] {m l q : ℕ} {U : Ultrafilter ℕ} {Λ₂ : AuxiliaryLocalData L l (q + q) U} {n : ℕ}
def restr (y : GQ (Λ₂.w n) m) : GQ (ConjugatePlaceHeckeData.wc Λ₂ n) m := fun i => y (Fin.natAdd q i)
theorem emb_restr {y : GQ (Λ₂.w n) m} (h : ∀ i, y (Fin.castAdd q i) = 1) : ConjugatePlaceHeckeData.emb Λ₂ m n (restr y) = y := by
  funext a
  refine Fin.addCases (motive := fun a => ConjugatePlaceHeckeData.emb Λ₂ m n (restr y) a = y a) (fun i => ?_) (fun i => ?_) a
  · rw [ConjugatePlaceHeckeData.emb_l, h]
  · rw [ConjugatePlaceHeckeData.emb_r]; rfl
end tr

theorem trRep_holds : ConjugatePlaceHeckeData.TrRep := by
  intro L _ _ m l q U Λ₂ 𝒬₂ A _ J n X Y hm hY f hf z
  have hEx := NormFunctor.C.hExactM _ q (ConjugatePlaceHeckeData.wc Λ₂ n) m (l ^ n) (ConjugatePlaceHeckeData.pc Λ₂ n) (ConjugatePlaceHeckeData.uc Λ₂ n) _ _ (ConjugatePlaceHeckeData.conjugatePlacesFunctionRep 𝒬₂ J n X)
    (fun i => Λ₂.tw n (Fin.natAdd q i)) hm
  beta_reduce at hEx
  have hfin := (hEx.1 (MaximalCompactAtQ (ConjugatePlaceHeckeData.wc Λ₂ n) m) (by simp) (IwahoriPowerSubgroupPi (ConjugatePlaceHeckeData.wc Λ₂ n) m (l ^ n)) (by simp) 1).1
  have hres : ∀ y ∈ Y, ConjugatePlaceHeckeData.emb Λ₂ m n (restr y) = y := fun y hy => emb_restr (hY.1 y hy).2
  rw [repSumG _ _ _ (Y.image restr) ?_ ?_ hfin f hf]
  · rw [Submodule.coe_sum, Finset.sum_apply,
      Finset.sum_image (fun y1 h1 y2 h2 he => by rw [← hres y1 h1, ← hres y2 h2, he])]
    refine Finset.sum_congr rfl fun y hy => ?_
    show f.1 (((𝒬₂.D n).j (ConjugatePlaceHeckeData.emb Λ₂ m n (restr y)))⁻¹ • z) = _
    rw [hres y hy]
  · intro k hk
    obtain ⟨y, ⟨hyY, hyk⟩, hu⟩ := hY.2 (ConjugatePlaceHeckeData.emb Λ₂ m n k) (ConjugatePlaceHeckeData.emb_mem hk) (fun i => ConjugatePlaceHeckeData.emb_l Λ₂ m n k i)
    refine ⟨restr y, ⟨Finset.mem_image_of_mem _ hyY, ?_⟩, ?_⟩
    · rw [Subgroup.mem_pi] at hyk ⊢
      intro i _
      have := hyk (Fin.natAdd q i) (Set.mem_univ _)
      rw [Pi.mul_apply, Pi.inv_apply, ConjugatePlaceHeckeData.emb_r] at this
      exact this
    · rintro y' ⟨hy', hy'k⟩
      obtain ⟨y1, hy1, rfl⟩ := Finset.mem_image.1 hy'
      have hm1 : y1⁻¹ * ConjugatePlaceHeckeData.emb Λ₂ m n k ∈ IwahoriPowerSubgroupPi (Λ₂.w n) m (l ^ n) := by
        rw [Subgroup.mem_pi] at hy'k ⊢
        intro a _
        refine Fin.addCases (motive := fun a => (y1⁻¹ * ConjugatePlaceHeckeData.emb Λ₂ m n k) a ∈ NormFunctor.IwahoriPowerSubgroup (Λ₂.w n a) m (l ^ n))
          (fun i => ?_) (fun i => ?_) a
        · rw [Pi.mul_apply, Pi.inv_apply, ConjugatePlaceHeckeData.emb_l, (hY.1 y1 hy1).2 i, inv_one, one_mul]; exact one_mem _
        · have := hy'k i (Set.mem_univ _)
          rw [Pi.mul_apply, Pi.inv_apply] at this
          rw [Pi.mul_apply, Pi.inv_apply, ConjugatePlaceHeckeData.emb_r]; exact this
      rw [hu y1 ⟨hy1, hm1⟩]
  · intro y' hy'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hy'
    rw [Subgroup.mem_pi]
    intro i _
    exact (hY.1 y hy).1 (Fin.natAdd q i) (Set.mem_univ _)
end TraceRepresentativeRestriction
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq)
open NormFunctor (LvJ IsHyperspecialOutsideLevel MaximalCompactAtQ IwahoriPowerSubgroupPi GQ fixedVectors₂ hkG piQ)
open scoped Classical

noncomputable section
namespace Classicality
namespace TraceIdentityLocalToGlobal
open ConjugatePlaceHeckeData
open UnitaryLift (cP) in
open T TraceMapCharacterisation in
theorem keyBr_of (h1 : TrRep) (h3 : TrT) (h4 : ConjugatePlaceDoubleCosetSystem) : LocalTraceIdentities.KeyBr := by
  intro hLoc hKC L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp hm hG hJ hA hη hl Λ₂ 𝒬₂ ix₂ c₂ Pk₂ hD hG₂ hκ
    hix hcp hc n i k j r' hj hE X Y hY x₂ z
  have hz : ((l ^ n : ℕ) : A ⧸ J ^ Λ₂.κ n) = 0 := by
    rw [hD.κ]
    have e1 : ((l ^ n : ℕ) : A ⧸ J ^ Λ.κ n) = Ideal.Quotient.mk _ ((l : A) ^ n) := by simp
    rw [e1, Ideal.Quotient.eq_zero_iff_mem]
    rcases hκ n with h0 | h0
    · rw [h0, pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
    · exact h0
  have hl0 : 0 < l := (Fact.out : l.Prime).pos
  have hk : k ≤ m := by have := (hG.ops n j).2.2.2.1; rw [hj] at this; exact this
  have hnorm : ∀ i, (Ideal.absNorm (wc Λ₂ n i).asIdeal : A ⧸ J ^ Λ₂.κ n) = 1 := fun i => by
    obtain ⟨b, hb⟩ := (Λ₂.tw n (Fin.natAdd q i)).dvd
    have hne : Ideal.absNorm (wc Λ₂ n i).asIdeal ≠ 0 := by
      rw [Ne, Ideal.absNorm_eq_zero_iff]; exact (wc Λ₂ n i).ne_bot
    have e : Ideal.absNorm (wc Λ₂ n i).asIdeal = l ^ n * b + 1 := by simp only [wc] at hne ⊢; omega
    rw [e, Nat.cast_add, Nat.cast_mul, hz, zero_mul, zero_add, Nat.cast_one]
  let fx : NormFunctor.HSetFunctionStatements.kernelInvariantFunctions (𝒬₂.D n) (AdelicGLBiSet L m) (A ⧸ J ^ Λ₂.κ n) (CoefficientReduction Λ₂ J n X) := ⟨Pk₂.e n X x₂, NormFunctor.DoubleCosetFunctionSum.e_K0 Pk₂.hC n X x₂⟩
  have hfx : fx ∈ fixedVectors₂ (conjugatePlacesFunctionRep 𝒬₂ J n X) (IwahoriPowerSubgroupPi (wc Λ₂ n) m (l ^ n)) := fix_res (Λ₂ := Λ₂) (n := n) (𝒬₂ := 𝒬₂) (J := J) (X := X) (H := fun a => NormFunctor.IwahoriPowerSubgroup (Λ₂.w n a) m (l ^ n)) (f := fx)
    (NormFunctor.DoubleCosetFunctionSum.e_fix Pk₂.hC n X x₂)
  have hL := hLoc L q (wc Λ₂ n) m (l ^ n) (pc Λ₂ n) (uc Λ₂ n) _ _ (conjugatePlacesFunctionRep 𝒬₂ J n X) (fun i => Λ₂.tw n (Fin.natAdd q i)) hm hz
    hnorm fx hfx i k hk
  have hEx := NormFunctor.C.hExactM _ q (wc Λ₂ n) m (l ^ n) (pc Λ₂ n) (uc Λ₂ n) _ _ (conjugatePlacesFunctionRep 𝒬₂ J n X) (fun i => Λ₂.tw n (Fin.natAdd q i)) hm
  have hF : hkG (conjugatePlacesFunctionRep 𝒬₂ J n X) (MaximalCompactAtQ (wc Λ₂ n) m) (IwahoriPowerSubgroupPi (wc Λ₂ n) m (l ^ n)) 1 fx ∈ fixedVectors₂ (conjugatePlacesFunctionRep 𝒬₂ J n X) (MaximalCompactAtQ (wc Λ₂ n) m) :=
    (hEx.1 _ (by simp) _ (by simp) 1).2 fx hfx
  obtain ⟨Xm, hDc, hXm⟩ := h4 L m l q U Λ₂ 𝒬₂ A J n X i k hm
  rw [hKC L m l q h U Λ 𝒬 Jl S ix O A 𝒢 σ J η c Pk P jp hm hG hJ hA hη hl Λ₂ 𝒬₂ ix₂ c₂ Pk₂ hD hG₂ hκ hix hcp hc n i k j hj Xm hDc
    X Y hY x₂ z]
  have hT : ∀ w, TraceMapCharacterisation.trZ 𝒬₂ n Y (Pk₂.e n X x₂) w =
      (hkG (conjugatePlacesFunctionRep 𝒬₂ J n X) (MaximalCompactAtQ (wc Λ₂ n) m) (IwahoriPowerSubgroupPi (wc Λ₂ n) m (l ^ n)) 1 fx).1 w :=
    fun w => (h1 L m l q U Λ₂ 𝒬₂ A J n X Y hm hY fx hfx w).symm
  simp only [hT]
  rw [hXm _ hF z, ← hL, show InvariantRing.val _ _ r' = _ from hE]
  simp only [NormFunctor.elementarySymmetricValue, Finset.sum_smul, map_sum, traceOnFunctions_sum, Submodule.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← h3 L m l q U Λ₂ 𝒬₂ A J Pk₂.𝒞 Pk₂.e Pk₂.hC hm hl0 n hz X i s x₂ z]
  exact (h1 L m l q U Λ₂ 𝒬₂ A J n X Y hm hY _ (fix_res (Λ₂ := Λ₂) (n := n) (𝒬₂ := 𝒬₂) (J := J) (X := X) (H := fun a => NormFunctor.IwahoriPowerSubgroup (Λ₂.w n a) m (l ^ n))
    (NormFunctor.DoubleCosetFunctionSum.e_fix Pk₂.hC n X _)) z).symm
end TraceIdentityLocalToGlobal
end Classicality
end
end

import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryCuspForms.KernelIntertwining
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriHecke.BruhatDecomposition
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
namespace TraceMapCharacterisation
open T
section
variable {L : Fld} [NumberField L] [IsCMField L] {m l q h : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U} {Λ₂ : AuxiliaryLocalData L l (q + q) U}
  {𝒬 : GlobalLevelData Λ m (GLa L m)} {𝒬₂ : GlobalLevelData Λ₂ m (GLa L m)} {O A : Type} [CommRing O] [CommRing A] [Algebra O A] {J : Ideal A}
  {η : Fin h → A} {c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m} {c₂ : ℕ → PlaceRankIndex (q + q) m → Fin h → LaurentRingAtQ O (q + q) m}
def IsRep (Λ₂ : AuxiliaryLocalData L l (q + q) U) (m n : ℕ) (Y : Finset (GQ (Λ₂.w n) m)) : Prop :=
  (∀ y ∈ Y, y ∈ MaximalCompactAtQ (Λ₂.w n) m ∧ ∀ i, y (Fin.castAdd q i) = 1) ∧
  ∀ k ∈ MaximalCompactAtQ (Λ₂.w n) m, (∀ i, k (Fin.castAdd q i) = 1) → ∃! y, y ∈ Y ∧ y⁻¹ * k ∈ IwahoriPowerSubgroupPi (Λ₂.w n) m (l ^ n)
def trZ {V : Type} [AddCommMonoid V] (𝒬₂ : GlobalLevelData Λ₂ m (GLa L m)) (n : ℕ) (Y : Finset (GQ (Λ₂.w n) m)) (f : AdelicGLBiSet L m → V) : AdelicGLBiSet L m → V :=
  fun z => ∑ y ∈ Y, f (((𝒬₂.D n).j y)⁻¹ • z)
def xc (hD : IsDbl Λ Λ₂) (J : Ideal A) (n : ℕ) (X : ModuleCat.{0} A) : CoefficientReduction Λ₂ J n X → CoefficientReduction Λ J n X :=
  cast (congrArg (fun k => ((moduleReductionFunctor (J ^ k)).obj X : Type)) (congrFun hD.κ n))
structure IsTr (hD : IsDbl Λ Λ₂) (Pk : CochainPackage 𝒬 J (GLq L m) (AdelicGLBiSet L m) η c) (Pk₂ : CochainPackage 𝒬₂ J (GLq L m) (AdelicGLBiSet L m) η c₂)
    (τ : ∀ n X, ((Pk.𝒟.F n).obj X).V →+ ((Pk₂.𝒟.F n).obj X).V) (τ' : ∀ n X, ((Pk₂.𝒟.F n).obj X).V →+ ((Pk.𝒟.F n).obj X).V) :
    Prop where
  rep : ∀ n, ∃ Y, IsRep Λ₂ m n Y
  onto : ∀ n X Y, IsRep Λ₂ m n Y → ∀ x, ∃ x₂, ∀ z, Pk.e n X x z = xc hD J n X (trZ 𝒬₂ n Y (Pk₂.e n X x₂) z)
  tr : ∀ n X Y, IsRep Λ₂ m n Y → ∀ x₂, ∃ x, ∀ z, Pk.e n X x z = xc hD J n X (trZ 𝒬₂ n Y (Pk₂.e n X x₂) z)
  dn : ∀ n X Y, IsRep Λ₂ m n Y → ∀ v₂ x₂ x, Pk₂.i n X v₂ = eliminationClass Pk₂.hE n X x₂ →
    (∀ z, Pk.e n X x z = xc hD J n X (trZ 𝒬₂ n Y (Pk₂.e n X x₂) z)) → Pk.i n X (τ' n X v₂) = eliminationClass Pk.hE n X x
  up : ∀ n X Y, IsRep Λ₂ m n Y → ∀ v x x₂, Pk.i n X v = ∑ w, Pk.s n w X (eliminationClass Pk.hE n X x) →
    (∀ z, Pk.e n X x z = xc hD J n X (trZ 𝒬₂ n Y (Pk₂.e n X x₂) z)) → Pk₂.i n X (τ n X v) = ∑ w, Pk₂.s n w X (eliminationClass Pk₂.hE n X x₂)
end
def TrEx : Prop := ForallGLData fun L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp => ∀ (Λ₂ : AuxiliaryLocalData L l (q + q) U)
  (𝒬₂ : GlobalLevelData Λ₂ m (GLa L m)) ix₂ (c₂ : ℕ → PlaceRankIndex (q + q) m → Fin h → LaurentRingAtQ O (q + q) m) (Pk₂ : CochainPackage 𝒬₂ J (GLq L m) (AdelicGLBiSet L m) η c₂) (hD : IsDbl Λ Λ₂),
  GeneralLinearGlobalData 𝒬₂ Jl ix₂ → (∀ n, Λ.κ n = 0 ∨ (l : A) ^ n ∈ J ^ Λ.κ n) → (∀ n j, ∃ i, ix n i = ix₂ n j) →
  (∀ n i, (∀ k ≤ m, 0 < k → ∃ j, ix n j = (cP (Λ.w n i), k, true)) ∧ ∃ j, ix n j = (cP (Λ.w n i), m, false)) →
  (∀ n i b a, c₂ n (Fin.castAdd q i, b) a = extendLaurent (c n (i, b) a) ∧ c₂ n (Fin.natAdd q i, b) a = 0) →
  ∃ τ τ', IsTr hD Pk Pk₂ τ τ'
def TrNat : Prop := ForallGLData fun L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp => ∀ (Λ₂ : AuxiliaryLocalData L l (q + q) U)
  (𝒬₂ : GlobalLevelData Λ₂ m (GLa L m)) ix₂ (c₂ : ℕ → PlaceRankIndex (q + q) m → Fin h → LaurentRingAtQ O (q + q) m) (Pk₂ : CochainPackage 𝒬₂ J (GLq L m) (AdelicGLBiSet L m) η c₂) (hD : IsDbl Λ Λ₂),
  GeneralLinearGlobalData 𝒬₂ Jl ix₂ → (∀ n, Λ.κ n = 0 ∨ (l : A) ^ n ∈ J ^ Λ.κ n) → (∀ n j, ∃ i, ix n i = ix₂ n j) →
  (∀ n i, (∀ k ≤ m, 0 < k → ∃ j, ix n j = (cP (Λ.w n i), k, true)) ∧ ∃ j, ix n j = (cP (Λ.w n i), m, false)) →
  (∀ n i b a, c₂ n (Fin.castAdd q i, b) a = extendLaurent (c n (i, b) a) ∧ c₂ n (Fin.natAdd q i, b) a = 0) →
  ∀ τ τ', IsTr hD Pk Pk₂ τ τ' →
    SemilinearNatMap Pk.𝒟 Pk₂.𝒟 (IsIntertwined τ) τ ∧ SemilinearNatMap Pk₂.𝒟 Pk.𝒟 (IsIntertwined τ') τ'
def TrComp : Prop := ForallGLData fun L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp => ∀ (Λ₂ : AuxiliaryLocalData L l (q + q) U)
  (𝒬₂ : GlobalLevelData Λ₂ m (GLa L m)) ix₂ (c₂ : ℕ → PlaceRankIndex (q + q) m → Fin h → LaurentRingAtQ O (q + q) m) (Pk₂ : CochainPackage 𝒬₂ J (GLq L m) (AdelicGLBiSet L m) η c₂) (hD : IsDbl Λ Λ₂),
  GeneralLinearGlobalData 𝒬₂ Jl ix₂ → (∀ n, Λ.κ n = 0 ∨ (l : A) ^ n ∈ J ^ Λ.κ n) → (∀ n j, ∃ i, ix n i = ix₂ n j) →
  (∀ n i, (∀ k ≤ m, 0 < k → ∃ j, ix n j = (cP (Λ.w n i), k, true)) ∧ ∃ j, ix n j = (cP (Λ.w n i), m, false)) →
  (∀ n i b a, c₂ n (Fin.castAdd q i, b) a = extendLaurent (c n (i, b) a) ∧ c₂ n (Fin.natAdd q i, b) a = 0) →
  ∀ τ τ', IsTr hD Pk Pk₂ τ τ' →
    ∀ n X v, τ' n X (τ n X v) = ((m.factorial ^ q : ℕ) : 𝒬.WeylInvariantLevelRing J n) • v
def TrCorQ : Prop := ForallGLData fun L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp => ∀ (Λ₂ : AuxiliaryLocalData L l (q + q) U)
  (𝒬₂ : GlobalLevelData Λ₂ m (GLa L m)) ix₂ (c₂ : ℕ → PlaceRankIndex (q + q) m → Fin h → LaurentRingAtQ O (q + q) m) (Pk₂ : CochainPackage 𝒬₂ J (GLq L m) (AdelicGLBiSet L m) η c₂) (hD : IsDbl Λ Λ₂),
  GeneralLinearGlobalData 𝒬₂ Jl ix₂ → (∀ n, Λ.κ n = 0 ∨ (l : A) ^ n ∈ J ^ Λ.κ n) → (∀ n j, ∃ i, ix n i = ix₂ n j) →
  (∀ n i, (∀ k ≤ m, 0 < k → ∃ j, ix n j = (cP (Λ.w n i), k, true)) ∧ ∃ j, ix n j = (cP (Λ.w n i), m, false)) →
  (∀ n i b a, c₂ n (Fin.castAdd q i, b) a = extendLaurent (c n (i, b) a) ∧ c₂ n (Fin.natAdd q i, b) a = 0) →
  ∀ τ τ', IsTr hD Pk Pk₂ τ τ' →
    (∀ n x, Cor τ τ' n (Pk.𝒟.s n x) (Pk₂.𝒟.s n x)) ∧
    (∀ n i j, ix n i = ix₂ n j → Cor τ τ' n (𝒬.tW J n (X i)) (𝒬₂.tW J n (X j))) ∧
    (∀ n (x : LaurentRingAtQ O q m) r r', InvariantRing.val _ _ r = 𝒬.laurentToHecke J n x → InvariantRing.val _ _ r' = 𝒬₂.laurentToHecke J n (extendLaurent x) → Cor τ τ' n r r') ∧
    ∀ n p r r', InvariantRing.val _ _ r = InvariantMapsStatements.evQ 𝒬 J n p → InvariantRing.val _ _ r' = InvariantMapsStatements.evQ 𝒬₂ J n (InvariantMapsStatements.embedVariablesDouble A q m p) → Cor τ τ' n r r'
def TrCorE : Prop := ForallGLData fun L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp => ∀ (Λ₂ : AuxiliaryLocalData L l (q + q) U)
  (𝒬₂ : GlobalLevelData Λ₂ m (GLa L m)) ix₂ (c₂ : ℕ → PlaceRankIndex (q + q) m → Fin h → LaurentRingAtQ O (q + q) m) (Pk₂ : CochainPackage 𝒬₂ J (GLq L m) (AdelicGLBiSet L m) η c₂) (hD : IsDbl Λ Λ₂),
  GeneralLinearGlobalData 𝒬₂ Jl ix₂ → (∀ n, Λ.κ n = 0 ∨ (l : A) ^ n ∈ J ^ Λ.κ n) → (∀ n j, ∃ i, ix n i = ix₂ n j) →
  (∀ n i, (∀ k ≤ m, 0 < k → ∃ j, ix n j = (cP (Λ.w n i), k, true)) ∧ ∃ j, ix n j = (cP (Λ.w n i), m, false)) →
  (∀ n i b a, c₂ n (Fin.castAdd q i, b) a = extendLaurent (c n (i, b) a) ∧ c₂ n (Fin.natAdd q i, b) a = 0) →
  ∀ τ τ', IsTr hD Pk Pk₂ τ τ' →
    (∀ n i k j r', ix n j = (cP (Λ.w n i), k, true) → 𝒬₂.IsElementarySymmetricInvariant J n (Fin.natAdd q i) k r' → Cor τ τ' n (𝒬.tW J n (X j)) r') ∧
    ∀ n i j e u, ix n j = (cP (Λ.w n i), m, false) → 𝒬₂.IsElementarySymmetricInvariant J n (Fin.natAdd q i) m e → u * e = 1 → Cor τ τ' n (𝒬.tW J n (X j)) u
theorem asm (h₁ : TrEx) (h₂ : TrNat) (h₃ : TrComp) (h₄ : TrCorQ) (h₅ : TrCorE) : InvariantMapsStatements.InvariantMapsConstruction := by
  intro L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp hm hG hJ hA hη hl Λ₂ 𝒬₂ ix₂ c₂ Pk₂ hD hG₂ hκ hix hcp hc
  obtain ⟨τ, τ', hT⟩ := h₁ L m l q h U Λ 𝒬 Jl S ix O A 𝒢 σ J η c Pk P jp hm hG hJ hA hη hl Λ₂ 𝒬₂ ix₂ c₂ Pk₂ hD hG₂ hκ hix hcp hc
  obtain ⟨hs, hs'⟩ := h₂ L m l q h U Λ 𝒬 Jl S ix O A 𝒢 σ J η c Pk P jp hm hG hJ hA hη hl Λ₂ 𝒬₂ ix₂ c₂ Pk₂ hD hG₂ hκ hix hcp hc τ τ' hT
  have hr := h₃ L m l q h U Λ 𝒬 Jl S ix O A 𝒢 σ J η c Pk P jp hm hG hJ hA hη hl Λ₂ 𝒬₂ ix₂ c₂ Pk₂ hD hG₂ hκ hix hcp hc τ τ' hT
  obtain ⟨hsc, htw, hla, hev⟩ := h₄ L m l q h U Λ 𝒬 Jl S ix O A 𝒢 σ J η c Pk P jp hm hG hJ hA hη hl Λ₂ 𝒬₂ ix₂ c₂ Pk₂ hD hG₂ hκ hix hcp hc τ τ' hT
  obtain ⟨hE, hinv⟩ := h₅ L m l q h U Λ 𝒬 Jl S ix O A 𝒢 σ J η c Pk P jp hm hG hJ hA hη hl Λ₂ 𝒬₂ ix₂ c₂ Pk₂ hD hG₂ hκ hix hcp hc τ τ' hT
  exact ⟨τ, τ', hs, hs', hr, hsc, htw, hla, hev, hE, hinv⟩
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
namespace TracePreservingOperators
open T
section
variable {L : Fld} [NumberField L] [IsCMField L] {m l q h : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U} {Λ₂ : AuxiliaryLocalData L l (q + q) U}
  {𝒬 : GlobalLevelData Λ m (GLa L m)} {𝒬₂ : GlobalLevelData Λ₂ m (GLa L m)} {O A : Type} [CommRing O] [CommRing A] [Algebra O A] {J : Ideal A}
  {η : Fin h → A} {c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m} {c₂ : ℕ → PlaceRankIndex (q + q) m → Fin h → LaurentRingAtQ O (q + q) m}
def Rel (hD : IsDbl Λ Λ₂) (Pk : CochainPackage 𝒬 J (GLq L m) (AdelicGLBiSet L m) η c) (Pk₂ : CochainPackage 𝒬₂ J (GLq L m) (AdelicGLBiSet L m) η c₂) (n : ℕ)
    (X : ModuleCat.{0} A) (Y : Finset (GQ (Λ₂.w n) m)) (x : ((Pk.𝒞.F n).obj X).V) (x₂ : ((Pk₂.𝒞.F n).obj X).V) : Prop :=
  ∀ z, Pk.e n X x z = TraceMapCharacterisation.xc hD J n X (TraceMapCharacterisation.trZ 𝒬₂ n Y (Pk₂.e n X x₂) z)
def Pres (hD : IsDbl Λ Λ₂) (Pk : CochainPackage 𝒬 J (GLq L m) (AdelicGLBiSet L m) η c) (Pk₂ : CochainPackage 𝒬₂ J (GLq L m) (AdelicGLBiSet L m) η c₂) (n : ℕ)
    (a : 𝒬.R J n) (a' : 𝒬₂.R J n) : Prop :=
  ∀ X Y, TraceMapCharacterisation.IsRep Λ₂ m n Y → ∀ x x₂, Rel hD Pk Pk₂ n X Y x x₂ → Rel hD Pk Pk₂ n X Y (a • x) (a' • x₂)
end
def TrRng : Prop := ForallGLData fun L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp => ∀ (Λ₂ : AuxiliaryLocalData L l (q + q) U)
  (𝒬₂ : GlobalLevelData Λ₂ m (GLa L m)) ix₂ (c₂ : ℕ → PlaceRankIndex (q + q) m → Fin h → LaurentRingAtQ O (q + q) m) (Pk₂ : CochainPackage 𝒬₂ J (GLq L m) (AdelicGLBiSet L m) η c₂) (hD : IsDbl Λ Λ₂),
  GeneralLinearGlobalData 𝒬₂ Jl ix₂ → (∀ n, Λ.κ n = 0 ∨ (l : A) ^ n ∈ J ^ Λ.κ n) → (∀ n j, ∃ i, ix n i = ix₂ n j) →
  (∀ n i, (∀ k ≤ m, 0 < k → ∃ j, ix n j = (cP (Λ.w n i), k, true)) ∧ ∃ j, ix n j = (cP (Λ.w n i), m, false)) →
  (∀ n i b a, c₂ n (Fin.castAdd q i, b) a = extendLaurent (c n (i, b) a) ∧ c₂ n (Fin.natAdd q i, b) a = 0) →
 ∀ n X Y, TraceMapCharacterisation.IsRep Λ₂ m n Y → ∀ x₂, ∃ x, Rel hD Pk Pk₂ n X Y x x₂
def TrKey : Prop := ForallGLData fun L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp => ∀ (Λ₂ : AuxiliaryLocalData L l (q + q) U)
  (𝒬₂ : GlobalLevelData Λ₂ m (GLa L m)) ix₂ (c₂ : ℕ → PlaceRankIndex (q + q) m → Fin h → LaurentRingAtQ O (q + q) m) (Pk₂ : CochainPackage 𝒬₂ J (GLq L m) (AdelicGLBiSet L m) η c₂) (hD : IsDbl Λ Λ₂),
  GeneralLinearGlobalData 𝒬₂ Jl ix₂ → (∀ n, Λ.κ n = 0 ∨ (l : A) ^ n ∈ J ^ Λ.κ n) → (∀ n j, ∃ i, ix n i = ix₂ n j) →
  (∀ n i, (∀ k ≤ m, 0 < k → ∃ j, ix n j = (cP (Λ.w n i), k, true)) ∧ ∃ j, ix n j = (cP (Λ.w n i), m, false)) →
  (∀ n i b a, c₂ n (Fin.castAdd q i, b) a = extendLaurent (c n (i, b) a) ∧ c₂ n (Fin.natAdd q i, b) a = 0) →
 ∀ n X Y, TraceMapCharacterisation.IsRep Λ₂ m n Y → ∀ x x₂, Rel hD Pk Pk₂ n X Y x x₂ → ∃ x₂' x',
    eliminationClass Pk₂.hE n X x₂' = ∑ w, Pk₂.s n w X (eliminationClass Pk₂.hE n X x₂) ∧ Rel hD Pk Pk₂ n X Y x' x₂' ∧
    eliminationClass Pk.hE n X x' = ((m.factorial ^ q : ℕ) : 𝒬.R J n) • ∑ w, Pk.s n w X (eliminationClass Pk.hE n X x)
def ScalarsPreserveTrace : Prop := ForallGLData fun L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp => ∀ (Λ₂ : AuxiliaryLocalData L l (q + q) U)
  (𝒬₂ : GlobalLevelData Λ₂ m (GLa L m)) ix₂ (c₂ : ℕ → PlaceRankIndex (q + q) m → Fin h → LaurentRingAtQ O (q + q) m) (Pk₂ : CochainPackage 𝒬₂ J (GLq L m) (AdelicGLBiSet L m) η c₂) (hD : IsDbl Λ Λ₂),
  GeneralLinearGlobalData 𝒬₂ Jl ix₂ → (∀ n, Λ.κ n = 0 ∨ (l : A) ^ n ∈ J ^ Λ.κ n) → (∀ n j, ∃ i, ix n i = ix₂ n j) →
  (∀ n i, (∀ k ≤ m, 0 < k → ∃ j, ix n j = (cP (Λ.w n i), k, true)) ∧ ∃ j, ix n j = (cP (Λ.w n i), m, false)) →
  (∀ n i b a, c₂ n (Fin.castAdd q i, b) a = extendLaurent (c n (i, b) a) ∧ c₂ n (Fin.natAdd q i, b) a = 0) →
 ∀ n a, Pres hD Pk Pk₂ n (𝒬.o J n a) (𝒬₂.o J n a)
def DiamondsPreserveTrace : Prop := ForallGLData fun L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp => ∀ (Λ₂ : AuxiliaryLocalData L l (q + q) U)
  (𝒬₂ : GlobalLevelData Λ₂ m (GLa L m)) ix₂ (c₂ : ℕ → PlaceRankIndex (q + q) m → Fin h → LaurentRingAtQ O (q + q) m) (Pk₂ : CochainPackage 𝒬₂ J (GLq L m) (AdelicGLBiSet L m) η c₂) (hD : IsDbl Λ Λ₂),
  GeneralLinearGlobalData 𝒬₂ Jl ix₂ → (∀ n, Λ.κ n = 0 ∨ (l : A) ^ n ∈ J ^ Λ.κ n) → (∀ n j, ∃ i, ix n i = ix₂ n j) →
  (∀ n i, (∀ k ≤ m, 0 < k → ∃ j, ix n j = (cP (Λ.w n i), k, true)) ∧ ∃ j, ix n j = (cP (Λ.w n i), m, false)) →
  (∀ n i b a, c₂ n (Fin.castAdd q i, b) a = extendLaurent (c n (i, b) a) ∧ c₂ n (Fin.natAdd q i, b) a = 0) →
 ∀ n (z : PlaceRankIndex q m), Pres hD Pk Pk₂ n (𝒬.δ J n z : 𝒬.R J n) (𝒬₂.δ J n (Fin.castAdd q z.1, z.2) : 𝒬₂.R J n)
def TorusOperatorsPreserveTrace : Prop := ForallGLData fun L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp => ∀ (Λ₂ : AuxiliaryLocalData L l (q + q) U)
  (𝒬₂ : GlobalLevelData Λ₂ m (GLa L m)) ix₂ (c₂ : ℕ → PlaceRankIndex (q + q) m → Fin h → LaurentRingAtQ O (q + q) m) (Pk₂ : CochainPackage 𝒬₂ J (GLq L m) (AdelicGLBiSet L m) η c₂) (hD : IsDbl Λ Λ₂),
  GeneralLinearGlobalData 𝒬₂ Jl ix₂ → (∀ n, Λ.κ n = 0 ∨ (l : A) ^ n ∈ J ^ Λ.κ n) → (∀ n j, ∃ i, ix n i = ix₂ n j) →
  (∀ n i, (∀ k ≤ m, 0 < k → ∃ j, ix n j = (cP (Λ.w n i), k, true)) ∧ ∃ j, ix n j = (cP (Λ.w n i), m, false)) →
  (∀ n i b a, c₂ n (Fin.castAdd q i, b) a = extendLaurent (c n (i, b) a) ∧ c₂ n (Fin.natAdd q i, b) a = 0) →
 ∀ n (z : PlaceRankIndex q m), Pres hD Pk Pk₂ n (𝒬.t J n z : 𝒬.R J n) (𝒬₂.t J n (Fin.castAdd q z.1, z.2) : 𝒬₂.R J n)
def GenOp : Prop := ForallGLData fun L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp => ∀ (Λ₂ : AuxiliaryLocalData L l (q + q) U)
  (𝒬₂ : GlobalLevelData Λ₂ m (GLa L m)) ix₂ (c₂ : ℕ → PlaceRankIndex (q + q) m → Fin h → LaurentRingAtQ O (q + q) m) (Pk₂ : CochainPackage 𝒬₂ J (GLq L m) (AdelicGLBiSet L m) η c₂) (hD : IsDbl Λ Λ₂),
  GeneralLinearGlobalData 𝒬₂ Jl ix₂ → (∀ n, Λ.κ n = 0 ∨ (l : A) ^ n ∈ J ^ Λ.κ n) → (∀ n j, ∃ i, ix n i = ix₂ n j) →
  (∀ n i, (∀ k ≤ m, 0 < k → ∃ j, ix n j = (cP (Λ.w n i), k, true)) ∧ ∃ j, ix n j = (cP (Λ.w n i), m, false)) →
  (∀ n i b a, c₂ n (Fin.castAdd q i, b) a = extendLaurent (c n (i, b) a) ∧ c₂ n (Fin.natAdd q i, b) a = 0) →
 ∀ n i j, ix n i = ix₂ n j → Pres hD Pk Pk₂ n (𝒬.op J n i) (𝒬₂.op J n j)
end TracePreservingOperators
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
namespace TraceHeckeCompatibility
open T
section
variable {F O A Γ ℋ Z : Type} [Field F] [NumberField F] [CommRing A] [Group Γ] [Group ℋ]
  [MulAction ℋ Z] [MulAction Γ Z] {l q m : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {𝒬 : GlobalLevelData Λ m ℋ} {J : Ideal A}
  {𝒞 ℰ : PrimeToPFunctor A Γ U (𝒬.R J)} {M : ℕ → ℕ} {P : ∀ n, PlaceRankIndex q m → 𝒬.R J n}
theorem eliminationClass_map_add (h : IsElim 𝒞 ℰ M (𝒬.δ J) P) (n : ℕ) (X : ModuleCat.{0} A) (x y : ((𝒞.F n).obj X).V) :
    eliminationClass h n X (x + y) = eliminationClass h n X x + eliminationClass h n X y := by
  have key : ∀ (G : ModuleCat.{0} A ⥤ Rep.{0} (𝒬.R J n) Γ) (hG : G = 𝒞.F n ⋙ idealQuotientRepFunctor (NormFunctor.diamondEliminationIdeal (𝒬.δ J n) (P n)))
      (hT : (((𝒞.F n).obj X).V ⧸ (NormFunctor.diamondEliminationIdeal (𝒬.δ J n) (P n) • ⊤ : Submodule (𝒬.R J n) ((𝒞.F n).obj X).V)) = (G.obj X).V),
      cast hT (Submodule.Quotient.mk (x + y)) = cast hT (Submodule.Quotient.mk x) + cast hT (Submodule.Quotient.mk y) := by
    rintro G rfl hT; rfl
  exact key _ (h.F n) _
def eliminationClassHom (h : IsElim 𝒞 ℰ M (𝒬.δ J) P) (n : ℕ) (X : ModuleCat.{0} A) : ((𝒞.F n).obj X).V →+ ((ℰ.F n).obj X).V :=
  AddMonoidHom.mk' (eliminationClass h n X) (eliminationClass_map_add h n X)
end
def WeylDoubleCosetSumLift : Prop := ∀ {F : Type} [Field F] [NumberField F] {l q m : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {ℋ : Type} [Group ℋ]
  (𝒬 : GlobalLevelData Λ m ℋ) {O A Γ Z : Type} [CommRing O] [CommRing A] [Algebra O A] [Group Γ] [MulAction ℋ Z] [MulAction Γ Z]
  (J : Ideal A) {h : ℕ} (η : Fin h → A) (c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m) (Pk : CochainPackage 𝒬 J Γ Z η c) (n : ℕ)
  (s : NormFunctor.WQ q m) (Y : Multiset ℋ), (𝒬.D n).IsDoubleCosetList (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)) (NormFunctor.permElementPi s) Y →
  ∀ X x, ∃ x', ∀ z, Pk.e n X x' z = (Y.map fun g => Pk.e n X x (g⁻¹ • z)).sum
def TraceHeckeIdentity : Prop := ForallGLData fun L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp => ∀ (Λ₂ : AuxiliaryLocalData L l (q + q) U)
  (𝒬₂ : GlobalLevelData Λ₂ m (GLa L m)) ix₂ (c₂ : ℕ → PlaceRankIndex (q + q) m → Fin h → LaurentRingAtQ O (q + q) m) (Pk₂ : CochainPackage 𝒬₂ J (GLq L m) (AdelicGLBiSet L m) η c₂) (hD : IsDbl Λ Λ₂),
  GeneralLinearGlobalData 𝒬₂ Jl ix₂ → (∀ n, Λ.κ n = 0 ∨ (l : A) ^ n ∈ J ^ Λ.κ n) → (∀ n j, ∃ i, ix n i = ix₂ n j) →
  (∀ n i, (∀ k ≤ m, 0 < k → ∃ j, ix n j = (cP (Λ.w n i), k, true)) ∧ ∃ j, ix n j = (cP (Λ.w n i), m, false)) →
  (∀ n i b a, c₂ n (Fin.castAdd q i, b) a = extendLaurent (c n (i, b) a) ∧ c₂ n (Fin.natAdd q i, b) a = 0) →
  ∀ n Y, TraceMapCharacterisation.IsRep Λ₂ m n Y → ∃ (Y₂ : NormFunctor.WQ (q + q) m → Multiset (GLa L m)) (Y₁ : NormFunctor.WQ q m → Multiset (GLa L m)),
    (∀ s, (𝒬₂.D n).IsDoubleCosetList (IwahoriPowerSubgroupPi (Λ₂.w n) m (l ^ n)) (NormFunctor.permElementPi s) (Y₂ s)) ∧ (∀ s, (𝒬.D n).IsDoubleCosetList (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)) (NormFunctor.permElementPi s) (Y₁ s)) ∧
    ∀ X (f₂ : AdelicGLBiSet L m → CoefficientReduction Λ₂ J n X), (∀ k ∈ (𝒬₂.D n).lev (IwahoriPowerSubgroupPi (Λ₂.w n) m (l ^ n)), ∀ z, f₂ (k • z) = f₂ z) → ∀ z,
      TraceMapCharacterisation.xc hD J n X (TraceMapCharacterisation.trZ 𝒬₂ n Y (fun z' => ∑ s, ((Y₂ s).map fun g => f₂ (g⁻¹ • z')).sum) z) =
        (m.factorial ^ q) • ∑ s, ((Y₁ s).map fun g => TraceMapCharacterisation.xc hD J n X (TraceMapCharacterisation.trZ 𝒬₂ n Y f₂ (g⁻¹ • z))).sum
theorem asm (hW : WeylDoubleCosetSumLift) (hH : TraceHeckeIdentity) : TracePreservingOperators.TrKey := by
  intro L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp hm hG hJ hA hη hl Λ₂ 𝒬₂ ix₂ c₂ Pk₂ hD hG₂ hκ hix hcp hc
    n X Y hY x x₂ hx
  obtain ⟨Y₂, Y₁, h₂, h₁, hid⟩ := hH L m l q h U Λ 𝒬 Jl S ix O A 𝒢 σ J η c Pk P jp hm hG hJ hA hη hl Λ₂ 𝒬₂ ix₂ c₂ Pk₂
    hD hG₂ hκ hix hcp hc n Y hY
  choose a ha using fun s => hW 𝒬₂ J η c₂ Pk₂ n s (Y₂ s) (h₂ s) X x₂
  choose b hb using fun s => hW 𝒬 J η c Pk n s (Y₁ s) (h₁ s) X x
  have hinv := (Pk₂.hC.rng n X (Pk₂.e n X x₂)).1 ⟨x₂, rfl⟩
  have he₂ : Pk₂.e n X (∑ s, a s) = fun z' => ∑ s, ((Y₂ s).map fun g => Pk₂.e n X x₂ (g⁻¹ • z')).sum := by
    funext z'
    rw [map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun s _ => ha s z'
  refine ⟨∑ s, a s, (m.factorial ^ q) • ∑ s, b s, ?_, ?_, ?_⟩
  · change eliminationClassHom Pk₂.hE n X (∑ s, a s) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun s _ => (Pk₂.weylOperator₃ n s X x₂ (a s) (Y₂ s) (h₂ s) (ha s)).symm
  · intro z
    rw [he₂, hid X _ hinv z, map_nsmul, map_sum, Pi.smul_apply, Finset.sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hb s z]
    congr 1
    exact Multiset.map_congr rfl fun g _ => hx _
  · change eliminationClassHom Pk.hE n X _ = _
    rw [map_nsmul, map_sum, Nat.cast_smul_eq_nsmul]
    congr 1
    exact Finset.sum_congr rfl fun s _ => (Pk.weylOperator₃ n s X x (b s) (Y₁ s) (h₁ s) (hb s)).symm
end TraceHeckeCompatibility
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory
open NormFunctor (IwahoriPowerSubgroupPi MaximalCompactAtQ GQ)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace DoubleCosetTranslateLift
open T
section
variable {F : Type} [Field F] [NumberField F] {q m : ℕ} {w : Fin q → IsDedekindDomain.HeightOneSpectrum (𝓞 F)}
  {ℋ Z V : Type} [Group ℋ] [MulAction ℋ Z] [AddCommMonoid V] {K : Subgroup ℋ} (D : NormFunctor.HyperspecialFactorData w m ℋ K)
  {J : Subgroup (GQ w m)} {g : GQ w m} {Zs : Finset (GQ w m)}

theorem j_mem (hJ : J ≤ MaximalCompactAtQ w m) {c : GQ w m} (hc : c ∈ J) : D.j c ∈ D.lev J :=
  ⟨D.jK c (hJ hc), by show D.p (D.j c) ∈ J; rw [D.pj]; exact hc⟩

theorem uniq (hU : ∀ c ∈ J, ∃! z, z ∈ Zs ∧ z⁻¹ * (c * g) ∈ J) {x u v : GQ w m}
    (hx : ∃ a ∈ J, ∃ b ∈ J, x = a * g * b) (hu : u ∈ Zs) (hv : v ∈ Zs) (h1 : u⁻¹ * x ∈ J) (h2 : v⁻¹ * x ∈ J) : u = v := by
  obtain ⟨a, ha, b, hb, rfl⟩ := hx
  have e1 : u⁻¹ * (a * g) ∈ J := by convert J.mul_mem h1 (J.inv_mem hb) using 1; group
  have e2 : v⁻¹ * (a * g) ∈ J := by convert J.mul_mem h2 (J.inv_mem hb) using 1; group
  exact (hU a ha).unique ⟨hu, e1⟩ ⟨hv, e2⟩

theorem exi (hU : ∀ c ∈ J, ∃! z, z ∈ Zs ∧ z⁻¹ * (c * g) ∈ J) {x : GQ w m}
    (hx : ∃ a ∈ J, ∃ b ∈ J, x = a * g * b) : ∃ u ∈ Zs, u⁻¹ * x ∈ J := by
  obtain ⟨a, ha, b, hb, rfl⟩ := hx
  obtain ⟨u, ⟨hu, h⟩, -⟩ := hU a ha
  exact ⟨u, hu, by convert J.mul_mem h hb using 1; group⟩

theorem mul_mem_doubleCoset₂ (hZ : ∀ z ∈ Zs, ∃ c ∈ J, ∃ c' ∈ J, z = c * g * c') {c u : GQ w m} (hc : c ∈ J) (hu : u ∈ Zs) :
    ∃ a ∈ J, ∃ b ∈ J, c * u = a * g * b := by
  obtain ⟨a, ha, b, hb, rfl⟩ := hZ u hu
  exact ⟨c * a, J.mul_mem hc ha, b, hb, by group⟩
theorem sum_inv (hJ : J ≤ MaximalCompactAtQ w m) (hZ : ∀ z ∈ Zs, ∃ c ∈ J, ∃ c' ∈ J, z = c * g * c')
    (hU : ∀ c ∈ J, ∃! z, z ∈ Zs ∧ z⁻¹ * (c * g) ∈ J) (f : Z → V) (hf : ∀ k ∈ D.lev J, ∀ z, f (k • z) = f z)
    (k : ℋ) (hk : k ∈ D.lev J) (z : Z) :
    ∑ u ∈ Zs, f ((D.j u)⁻¹ • k • z) = ∑ u ∈ Zs, f ((D.j u)⁻¹ • z) := by
  have hc : D.p k ∈ J := hk.2
  have hp0 : D.p ((D.j (D.p k))⁻¹ * k) = 1 := by rw [map_mul, map_inv, D.pj, inv_mul_cancel]
  have hk0 : (D.j (D.p k))⁻¹ * k ∈ D.lev J :=
    ⟨K.mul_mem (K.inv_mem (D.jK _ (hJ hc))) hk.1, by show D.p _ ∈ J; rw [hp0]; exact J.one_mem⟩
  have step : ∀ u, f ((D.j u)⁻¹ • k • z) = f (D.j (u⁻¹ * D.p k) • z) := by
    intro u
    have h1 : (D.j u)⁻¹ * k = ((D.j (D.p k))⁻¹ * k) * D.j (u⁻¹ * D.p k) := by
      rw [(D.cm _ (u⁻¹ * D.p k) hp0).eq, map_mul, map_inv]; group
    rw [smul_smul, h1, mul_smul, hf _ hk0]
  simp_rw [step]
  have hi : ∀ u ∈ Zs, ∃ v ∈ Zs, v⁻¹ * ((D.p k)⁻¹ * u) ∈ J := fun u hu => exi hU (mul_mem_doubleCoset₂ hZ (J.inv_mem hc) hu)
  have hj : ∀ v ∈ Zs, ∃ u ∈ Zs, u⁻¹ * (D.p k * v) ∈ J := fun v hv => exi hU (mul_mem_doubleCoset₂ hZ hc hv)
  choose i hi1 hi2 using hi
  choose j hj1 hj2 using hj
  refine Finset.sum_bij' i j hi1 hj1 (fun u hu => ?_) (fun v hv => ?_) (fun u hu => ?_)
  · refine uniq hU (mul_mem_doubleCoset₂ hZ hc (hi1 u hu)) (hj1 _ (hi1 u hu)) hu (hj2 _ _) ?_
    convert J.inv_mem (hi2 u hu) using 1; group
  · refine uniq hU (mul_mem_doubleCoset₂ hZ (J.inv_mem hc) (hj1 v hv)) (hi1 _ (hj1 v hv)) hv (hi2 _ _) ?_
    convert J.inv_mem (hj2 v hv) using 1; group
  · have ht := J.inv_mem (hi2 u hu)
    have h1 : u⁻¹ * D.p k = ((i u hu)⁻¹ * ((D.p k)⁻¹ * u))⁻¹ * (i u hu)⁻¹ := by group
    rw [h1, map_mul, mul_smul, hf _ (j_mem D hJ ht), map_inv]
end
theorem weyLift : TraceHeckeCompatibility.WeylDoubleCosetSumLift := by
  intro F _ _ l q m U Λ ℋ _ 𝒬 O A Γ Z _ _ _ _ _ _ J h η c Pk n s Y hY X x
  obtain ⟨Zs, rfl, hZ, hU⟩ := hY
  have hJ : IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n) ≤ MaximalCompactAtQ (Λ.w n) m := (NormFunctor.PermutationDoubleCosets.iwahoriPowerSubgroupPi_le_iwahoriPi _).trans NormFunctor.PermutationDoubleCosets.iwahoriPi_le_maximalCompactAtQ
  have hf := (Pk.hC.rng n X (Pk.e n X x)).1 ⟨x, rfl⟩
  have hF : ∀ z, ((Zs.val.map (𝒬.D n).j).map fun g => Pk.e n X x (g⁻¹ • z)).sum =
      ∑ u ∈ Zs, Pk.e n X x (((𝒬.D n).j u)⁻¹ • z) := fun z => by
    rw [Multiset.map_map, Finset.sum_eq_multiset_sum]; rfl
  obtain ⟨x', hx'⟩ := (Pk.hC.rng n X fun z => ((Zs.val.map (𝒬.D n).j).map fun g => Pk.e n X x (g⁻¹ • z)).sum).2
    fun k hk z => by rw [hF, hF]; exact sum_inv (𝒬.D n) hJ hZ hU _ hf k hk z
  exact ⟨x', fun z => congrFun hx' z⟩
end DoubleCosetTranslateLift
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
namespace TraceClassMapLinearity
open T
section
variable {F O A Γ ℋ Z : Type} [Field F] [NumberField F] [CommRing A] [Group Γ] [Group ℋ]
  [MulAction ℋ Z] [MulAction Γ Z] {l q m : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {𝒬 : GlobalLevelData Λ m ℋ} {J : Ideal A}
  {𝒞 ℰ : PrimeToPFunctor A Γ U (𝒬.R J)} {M : ℕ → ℕ} {P : ∀ n, PlaceRankIndex q m → 𝒬.R J n}

theorem eliminationClass_add (h : IsElim 𝒞 ℰ M (𝒬.δ J) P) (n : ℕ) (X : ModuleCat.{0} A) (x y : ((𝒞.F n).obj X).V) :
    eliminationClass h n X (x + y) = eliminationClass h n X x + eliminationClass h n X y := by
  have key : ∀ (G : ModuleCat.{0} A ⥤ Rep.{0} (𝒬.R J n) Γ) (hG : G = 𝒞.F n ⋙ idealQuotientRepFunctor (NormFunctor.diamondEliminationIdeal (𝒬.δ J n) (P n)))
      (hT : (((𝒞.F n).obj X).V ⧸ (NormFunctor.diamondEliminationIdeal (𝒬.δ J n) (P n) • ⊤ : Submodule (𝒬.R J n) ((𝒞.F n).obj X).V)) = (G.obj X).V),
      cast hT (Submodule.Quotient.mk (x + y)) = cast hT (Submodule.Quotient.mk x) + cast hT (Submodule.Quotient.mk y) := by
    rintro G rfl hT; rfl
  exact key _ (h.F n) _

theorem eliminationClass_smul (h : IsElim 𝒞 ℰ M (𝒬.δ J) P) (n : ℕ) (X : ModuleCat.{0} A) (r : 𝒬.R J n) (x : ((𝒞.F n).obj X).V) :
    eliminationClass h n X (r • x) = r • eliminationClass h n X x := by
  have key : ∀ (G : ModuleCat.{0} A ⥤ Rep.{0} (𝒬.R J n) Γ) (hG : G = 𝒞.F n ⋙ idealQuotientRepFunctor (NormFunctor.diamondEliminationIdeal (𝒬.δ J n) (P n)))
      (hT : (((𝒞.F n).obj X).V ⧸ (NormFunctor.diamondEliminationIdeal (𝒬.δ J n) (P n) • ⊤ : Submodule (𝒬.R J n) ((𝒞.F n).obj X).V)) = (G.obj X).V),
      cast hT (Submodule.Quotient.mk (r • x)) = r • cast hT (Submodule.Quotient.mk x) := by
    rintro G rfl hT; rfl
  exact key _ (h.F n) _

theorem eliminationClass_surjective₂ (h : IsElim 𝒞 ℰ M (𝒬.δ J) P) (n : ℕ) (X : ModuleCat.{0} A) (y : ((ℰ.F n).obj X).V) :
    ∃ x, eliminationClass h n X x = y := by
  have key : ∀ (G : ModuleCat.{0} A ⥤ Rep.{0} (𝒬.R J n) Γ) (hG : G = 𝒞.F n ⋙ idealQuotientRepFunctor (NormFunctor.diamondEliminationIdeal (𝒬.δ J n) (P n)))
      (hT : (((𝒞.F n).obj X).V ⧸ (NormFunctor.diamondEliminationIdeal (𝒬.δ J n) (P n) • ⊤ : Submodule (𝒬.R J n) ((𝒞.F n).obj X).V)) = (G.obj X).V)
      (y : (G.obj X).V), ∃ x, cast hT (Submodule.Quotient.mk x) = y := by
    rintro G rfl hT y
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (show (((𝒞.F n).obj X).V ⧸
      (NormFunctor.diamondEliminationIdeal (𝒬.δ J n) (P n) • ⊤ : Submodule (𝒬.R J n) ((𝒞.F n).obj X).V)) from y)
    exact ⟨x, hx⟩
  exact key _ (h.F n) _ y
end
theorem trComp_of (hK : TracePreservingOperators.TrKey) : TraceMapCharacterisation.TrComp := by
  intro L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp hm hG hJ hA hη hl Λ₂ 𝒬₂ ix₂ c₂ Pk₂ hD hG₂ hκ hix hcp hc τ τ' hT n X v
  have hK' := hK L m l q h U Λ 𝒬 Jl S ix O A 𝒢 σ J η c Pk P jp hm hG hJ hA hη hl Λ₂ 𝒬₂ ix₂ c₂ Pk₂ hD hG₂ hκ hix hcp hc
  obtain ⟨Y, hY⟩ := hT.rep n
  obtain ⟨e0, he0⟩ := (Pk.hD.rng n X (Pk.i n X v)).1 ⟨v, rfl⟩
  obtain ⟨x, rfl⟩ := eliminationClass_surjective₂ Pk.hE n X e0
  obtain ⟨x₂, hx₂⟩ := hT.onto n X Y hY x
  have hup := hT.up n X Y hY v x x₂ he0.symm hx₂
  obtain ⟨x₂', x', h1, h2, h3⟩ := hK' n X Y hY x x₂ hx₂
  have hdn := hT.dn n X Y hY (τ n X v) x₂' x' (hup.trans h1.symm) h2
  apply Pk.hD.inj n X
  rw [hdn, h3, Pk.hD.lin, he0, map_natCast]
end TraceClassMapLinearity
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
namespace TraceIntertwiningNorm
open T TracePreservingOperators
section
variable {A : Type} [CommRing A] {J : Ideal A} {X : ModuleCat.{0} A}
theorem cast_add (k k' : ℕ) (h : k = k') (u w : ((moduleReductionFunctor (J ^ k)).obj X : Type)) :
    cast (congrArg (fun k => ((moduleReductionFunctor (J ^ k)).obj X : Type)) h) (u + w) =
      cast (congrArg (fun k => ((moduleReductionFunctor (J ^ k)).obj X : Type)) h) u + cast (congrArg (fun k => ((moduleReductionFunctor (J ^ k)).obj X : Type)) h) w := by
  cases h; rfl
end
section
variable {F O A Γ ℋ Z : Type} [Field F] [NumberField F] [CommRing O] [CommRing A] [Algebra O A] [Group Γ] [Group ℋ]
  [MulAction ℋ Z] [MulAction Γ Z] {l q m h : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {𝒬 : GlobalLevelData Λ m ℋ} {J : Ideal A}
  {η : Fin h → A} {c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m}
theorem norm_smul (P : CochainPackage 𝒬 J Γ Z η c) (n : ℕ) (X : ModuleCat.{0} A) (r : 𝒬.WeylInvariantLevelRing J n) (x : ((P.𝒞.F n).obj X).V) :
    InvariantRing.val _ _ r • ∑ w, P.s n w X (eliminationClass P.hE n X x) = ∑ w, P.s n w X (eliminationClass P.hE n X (InvariantRing.val _ _ r • x)) := by
  rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun w _ => ?_
  have hw : w • (InvariantRing.val (𝒬.R J n) (NormFunctor.WQ q m) r) = InvariantRing.val _ _ r := r.2 w
  rw [TraceClassMapLinearity.eliminationClass_smul, P.hD.s_smul, hw]
end
section
variable {L : Fld} [NumberField L] [IsCMField L] {m l q h : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U} {Λ₂ : AuxiliaryLocalData L l (q + q) U}
  {𝒬 : GlobalLevelData Λ m (GLa L m)} {𝒬₂ : GlobalLevelData Λ₂ m (GLa L m)} {O A : Type} [CommRing O] [CommRing A] [Algebra O A] {J : Ideal A}
  {η : Fin h → A} {c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m} {c₂ : ℕ → PlaceRankIndex (q + q) m → Fin h → LaurentRingAtQ O (q + q) m}
  {hD : IsDbl Λ Λ₂} {Pk : CochainPackage 𝒬 J (GLq L m) (AdelicGLBiSet L m) η c} {Pk₂ : CochainPackage 𝒬₂ J (GLq L m) (AdelicGLBiSet L m) η c₂} {n : ℕ}

theorem coefficientComparison_add (X : ModuleCat.{0} A) (u w : CoefficientReduction Λ₂ J n X) :
    TraceMapCharacterisation.xc hD J n X (u + w) = TraceMapCharacterisation.xc hD J n X u + TraceMapCharacterisation.xc hD J n X w :=
  cast_add _ _ (congrFun hD.κ n) u w

theorem rel_add {X : ModuleCat.{0} A} {Y} {x y x₂ y₂} (h1 : Rel hD Pk Pk₂ n X Y x x₂) (h2 : Rel hD Pk Pk₂ n X Y y y₂) :
    Rel hD Pk Pk₂ n X Y (x + y) (x₂ + y₂) := by
  intro z
  rw [map_add, Pi.add_apply, h1 z, h2 z, ← coefficientComparison_add]
  congr 1
  simp only [TraceMapCharacterisation.trZ, map_add, Pi.add_apply, Finset.sum_add_distrib]

theorem pres_add {a b : 𝒬.R J n} {a' b' : 𝒬₂.R J n} (ha : Pres hD Pk Pk₂ n a a') (hb : Pres hD Pk Pk₂ n b b') :
    Pres hD Pk Pk₂ n (a + b) (a' + b') := fun X Y hY x x₂ hx => by
  rw [add_smul, add_smul]; exact rel_add (ha X Y hY x x₂ hx) (hb X Y hY x x₂ hx)

theorem pres_mul {a b : 𝒬.R J n} {a' b' : 𝒬₂.R J n} (ha : Pres hD Pk Pk₂ n a a') (hb : Pres hD Pk Pk₂ n b b') :
    Pres hD Pk Pk₂ n (a * b) (a' * b') := fun X Y hY x x₂ hx => by
  rw [mul_smul, mul_smul]; exact ha X Y hY _ _ (hb X Y hY x x₂ hx)

theorem pres_one : Pres hD Pk Pk₂ n 1 1 := fun X Y hY x x₂ hx => by
  rw [one_smul, one_smul]; exact hx

theorem pres_inv {τ : ∀ n X, ((Pk.𝒟.F n).obj X).V →+ ((Pk₂.𝒟.F n).obj X).V} {τ' : ∀ n X, ((Pk₂.𝒟.F n).obj X).V →+ ((Pk.𝒟.F n).obj X).V}
    (hT : TraceMapCharacterisation.IsTr hD Pk Pk₂ τ τ') {u : (𝒬.R J n)ˣ} {u' : (𝒬₂.R J n)ˣ}
    (hu : Pres hD Pk Pk₂ n u u') : Pres hD Pk Pk₂ n (↑u⁻¹ : 𝒬.R J n) (↑u'⁻¹ : 𝒬₂.R J n) := by
  intro X Y hY x x₂ hx
  obtain ⟨y, hy⟩ := hT.tr n X Y hY ((↑u'⁻¹ : 𝒬₂.R J n) • x₂)
  have h1 := hu X Y hY y _ hy
  rw [← mul_smul, Units.mul_inv, one_smul] at h1
  have h3 : ∀ z, Pk.e n X ((u : 𝒬.R J n) • y) z = Pk.e n X x z := fun z => by rw [h1 z, hx z]
  have h2 : (u : 𝒬.R J n) • y = x := Pk.hC.inj n X (funext h3)
  rw [← h2, ← mul_smul, Units.inv_mul, one_smul]; exact hy

theorem intertwines_of_isTrace {τ : ∀ n X, ((Pk.𝒟.F n).obj X).V →+ ((Pk₂.𝒟.F n).obj X).V} {τ' : ∀ n X, ((Pk₂.𝒟.F n).obj X).V →+ ((Pk.𝒟.F n).obj X).V}
    (hT : TraceMapCharacterisation.IsTr hD Pk Pk₂ τ τ') (r : 𝒬.WeylInvariantLevelRing J n) (r' : 𝒬₂.WeylInvariantLevelRing J n)
    (hP : Pres hD Pk Pk₂ n (InvariantRing.val _ _ r) (InvariantRing.val _ _ r')) : IsIntertwined τ n r r' := by
    intro X v
    obtain ⟨Y, hY⟩ := hT.rep n
    obtain ⟨e0, he0⟩ := (Pk.hD.rng n X (Pk.i n X v)).1 ⟨v, rfl⟩
    obtain ⟨x, rfl⟩ := TraceClassMapLinearity.eliminationClass_surjective₂ Pk.hE n X e0
    obtain ⟨x₂, hx₂⟩ := hT.onto n X Y hY x
    have h0 := hT.up n X Y hY v x x₂ he0.symm hx₂
    have hi : Pk.i n X (r • v) = ∑ w, Pk.s n w X (eliminationClass Pk.hE n X (InvariantRing.val _ _ r • x)) := by
      rw [Pk.hD.lin, ← he0, norm_smul]
    have h1 := hT.up n X Y hY (r • v) _ _ hi (hP X Y hY x x₂ hx₂)
    apply Pk₂.hD.inj n X
    rw [h1, Pk₂.hD.lin, h0, norm_smul]

theorem trace_intertwines_of_preserves {τ : ∀ n X, ((Pk.𝒟.F n).obj X).V →+ ((Pk₂.𝒟.F n).obj X).V} {τ' : ∀ n X, ((Pk₂.𝒟.F n).obj X).V →+ ((Pk.𝒟.F n).obj X).V}
    (hT : TraceMapCharacterisation.IsTr hD Pk Pk₂ τ τ') (r : 𝒬.WeylInvariantLevelRing J n) (r' : 𝒬₂.WeylInvariantLevelRing J n)
    (hP : Pres hD Pk Pk₂ n (InvariantRing.val _ _ r) (InvariantRing.val _ _ r')) : IsIntertwined τ' n r' r := by
    intro X v₂
    obtain ⟨Y, hY⟩ := hT.rep n
    obtain ⟨x₂, hx₂⟩ := TraceClassMapLinearity.eliminationClass_surjective₂ (𝒬 := 𝒬₂) Pk₂.hE n X (Pk₂.i n X v₂)
    obtain ⟨x, hx⟩ := hT.tr n X Y hY x₂
    have h0 := hT.dn n X Y hY v₂ x₂ x hx₂.symm hx
    have hi : Pk₂.i n X (r' • v₂) = eliminationClass Pk₂.hE n X (InvariantRing.val _ _ r' • x₂) := by
      rw [Pk₂.hD.lin, TraceClassMapLinearity.eliminationClass_smul, hx₂]
    have h1 := hT.dn n X Y hY (r' • v₂) _ _ hi (hP X Y hY x x₂ hx)
    apply Pk.hD.inj n X
    rw [h1, Pk.hD.lin, h0, TraceClassMapLinearity.eliminationClass_smul]

theorem corOf {τ : ∀ n X, ((Pk.𝒟.F n).obj X).V →+ ((Pk₂.𝒟.F n).obj X).V} {τ' : ∀ n X, ((Pk₂.𝒟.F n).obj X).V →+ ((Pk.𝒟.F n).obj X).V}
    (hT : TraceMapCharacterisation.IsTr hD Pk Pk₂ τ τ') (r : 𝒬.WeylInvariantLevelRing J n) (r' : 𝒬₂.WeylInvariantLevelRing J n)
    (hP : Pres hD Pk Pk₂ n (InvariantRing.val _ _ r) (InvariantRing.val _ _ r')) : Cor τ τ' n r r' := ⟨intertwines_of_isTrace hT r r' hP, trace_intertwines_of_preserves hT r r' hP⟩
end
end TraceIntertwiningNorm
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
namespace TracePreservingUnits
open T TracePreservingOperators
section
variable {L : Fld} [NumberField L] [IsCMField L] {m l q h : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U} {Λ₂ : AuxiliaryLocalData L l (q + q) U}
  {𝒬 : GlobalLevelData Λ m (GLa L m)} {𝒬₂ : GlobalLevelData Λ₂ m (GLa L m)} {O A : Type} [CommRing O] [CommRing A] [Algebra O A] {J : Ideal A}
  {η : Fin h → A} {c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m} {c₂ : ℕ → PlaceRankIndex (q + q) m → Fin h → LaurentRingAtQ O (q + q) m}
  {hD : IsDbl Λ Λ₂} {Pk : CochainPackage 𝒬 J (GLq L m) (AdelicGLBiSet L m) η c} {Pk₂ : CochainPackage 𝒬₂ J (GLq L m) (AdelicGLBiSet L m) η c₂} {n : ℕ}
  {τ : ∀ n X, ((Pk.𝒟.F n).obj X).V →+ ((Pk₂.𝒟.F n).obj X).V} {τ' : ∀ n X, ((Pk₂.𝒟.F n).obj X).V →+ ((Pk.𝒟.F n).obj X).V}

def UnitsPreserveTrace (hD : IsDbl Λ Λ₂) (Pk : CochainPackage 𝒬 J (GLq L m) (AdelicGLBiSet L m) η c) (Pk₂ : CochainPackage 𝒬₂ J (GLq L m) (AdelicGLBiSet L m) η c₂) (n : ℕ)
    (u : (𝒬.R J n)ˣ) (u' : (𝒬₂.R J n)ˣ) : Prop := Pres hD Pk Pk₂ n (u : 𝒬.R J n) (u' : 𝒬₂.R J n)

theorem unitsPreserveTrace_mul {u v : (𝒬.R J n)ˣ} {u' v' : (𝒬₂.R J n)ˣ} (hu : UnitsPreserveTrace hD Pk Pk₂ n u u') (hv : UnitsPreserveTrace hD Pk Pk₂ n v v') :
    UnitsPreserveTrace hD Pk Pk₂ n (u * v) (u' * v') := by
  unfold UnitsPreserveTrace; rw [Units.val_mul, Units.val_mul]; exact TraceIntertwiningNorm.pres_mul hu hv

theorem unitsPreserveTrace_one : UnitsPreserveTrace hD Pk Pk₂ n 1 1 := by
  unfold UnitsPreserveTrace; rw [Units.val_one, Units.val_one]; exact TraceIntertwiningNorm.pres_one

theorem unitsPreserveTrace_pow {u : (𝒬.R J n)ˣ} {u' : (𝒬₂.R J n)ˣ} (hu : UnitsPreserveTrace hD Pk Pk₂ n u u') (k : ℕ) :
    UnitsPreserveTrace hD Pk Pk₂ n (u ^ k) (u' ^ k) := by
  induction k with
  | zero => rw [pow_zero, pow_zero]; exact unitsPreserveTrace_one
  | succ k ih => rw [pow_succ, pow_succ]; exact unitsPreserveTrace_mul ih hu

theorem unitsPreserveTrace_zpow (hT : TraceMapCharacterisation.IsTr hD Pk Pk₂ τ τ') {u : (𝒬.R J n)ˣ} {u' : (𝒬₂.R J n)ˣ} (hu : UnitsPreserveTrace hD Pk Pk₂ n u u') (k : ℤ) :
    UnitsPreserveTrace hD Pk Pk₂ n (u ^ k) (u' ^ k) := by
  cases k with
  | ofNat k => rw [Int.ofNat_eq_coe, zpow_natCast, zpow_natCast]; exact unitsPreserveTrace_pow hu k
  | negSucc k =>
    rw [zpow_negSucc, zpow_negSucc]
    exact TraceIntertwiningNorm.pres_inv hT (unitsPreserveTrace_pow hu (k + 1))

theorem unitsPreserveTrace_prod {ι : Type} (s : Finset ι) (f : ι → (𝒬.R J n)ˣ) (g : ι → (𝒬₂.R J n)ˣ) (hfg : ∀ i, UnitsPreserveTrace hD Pk Pk₂ n (f i) (g i)) :
    UnitsPreserveTrace hD Pk Pk₂ n (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty]; exact unitsPreserveTrace_one
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha]; exact unitsPreserveTrace_mul (hfg a) ih

theorem prod_split (F : PlaceRankIndex (q + q) m → (𝒬₂.R J n)ˣ) :
    ∏ y, F y = (∏ z : PlaceRankIndex q m, F (Fin.castAdd q z.1, z.2)) * ∏ z : PlaceRankIndex q m, F (Fin.natAdd q z.1, z.2) := by
  simp only [Fintype.prod_prod_type, Fin.prod_univ_add]

theorem preserves_trace_laurent (hT : TraceMapCharacterisation.IsTr hD Pk Pk₂ τ τ') (hO : ∀ a, Pres hD Pk Pk₂ n (𝒬.o J n a) (𝒬₂.o J n a))
    (ht : ∀ z : PlaceRankIndex q m, UnitsPreserveTrace hD Pk Pk₂ n (𝒬.t J n z) (𝒬₂.t J n (Fin.castAdd q z.1, z.2))) (x : LaurentRingAtQ O q m) :
    Pres hD Pk Pk₂ n (𝒬.laurentToHecke J n x) (𝒬₂.laurentToHecke J n (extendLaurent x)) := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero =>
    have h0 := hO 0
    rw [map_zero, map_zero] at h0
    rw [extendLaurent, AddMonoidAlgebra.mapDomain_zero, map_zero, map_zero]; exact h0
  | add x y hx hy =>
    rw [extendLaurent, AddMonoidAlgebra.mapDomain_add, map_add, map_add]; exact TraceIntertwiningNorm.pres_add hx hy
  | single e a =>
    have key : UnitsPreserveTrace hD Pk Pk₂ n (∏ z, 𝒬.t J n z ^ e z)
        (∏ y, 𝒬₂.t J n y ^ (Fin.addCases (motive := fun _ => ℤ) (fun i => e (i, y.2)) (fun _ => 0) y.1)) := by
      rw [prod_split]
      simp only [Fin.addCases_left, Fin.addCases_right, zpow_zero, Finset.prod_const_one, mul_one]
      exact unitsPreserveTrace_prod _ _ _ fun z => unitsPreserveTrace_zpow hT (ht z) (e z)
    rw [extendLaurent, AddMonoidAlgebra.mapDomain_single, GlobalLevelData.laurentToHecke, GlobalLevelData.laurentToHecke, AddMonoidAlgebra.liftNCRingHom_single,
      AddMonoidAlgebra.liftNCRingHom_single]
    exact TraceIntertwiningNorm.pres_mul (hO _) key

theorem presEv (hT : TraceMapCharacterisation.IsTr hD Pk Pk₂ τ τ') (hO : ∀ a, Pres hD Pk Pk₂ n (𝒬.o J n a) (𝒬₂.o J n a))
    (hd : ∀ z : PlaceRankIndex q m, UnitsPreserveTrace hD Pk Pk₂ n (𝒬.δ J n z) (𝒬₂.δ J n (Fin.castAdd q z.1, z.2)))
    (ht : ∀ z : PlaceRankIndex q m, UnitsPreserveTrace hD Pk Pk₂ n (𝒬.t J n z) (𝒬₂.t J n (Fin.castAdd q z.1, z.2))) (p : MvPolynomial (PlaceRankIndex q m × Fin 3) A) :
    Pres hD Pk Pk₂ n (InvariantMapsStatements.evQ 𝒬 J n p) (InvariantMapsStatements.evQ 𝒬₂ J n (InvariantMapsStatements.embedVariablesDouble A q m p)) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [InvariantMapsStatements.evQ, InvariantMapsStatements.embedVariablesDouble, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_C, coe_eval₂Hom, eval₂_C]
    exact hO a
  | add p r hp hr => rw [map_add, map_add, map_add]; exact TraceIntertwiningNorm.pres_add hp hr
  | mul_X p v hp =>
    rw [map_mul, map_mul, map_mul]
    refine TraceIntertwiningNorm.pres_mul hp ?_
    simp only [InvariantMapsStatements.evQ, InvariantMapsStatements.embedVariablesDouble, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_X, coe_eval₂Hom, eval₂_X]
    split_ifs
    · exact hd v.1
    · exact ht v.1
    · exact TraceIntertwiningNorm.pres_inv hT (ht v.1)
end
end TracePreservingUnits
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
namespace TracePreservingScalars
open T TracePreservingOperators
section
variable {F : Type} [Field F] [NumberField F] {l q m : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {ℋ : Type} [Group ℋ]
  {𝒬 : GlobalLevelData Λ m ℋ} {A : Type} [CommRing A] {J : Ideal A} {Γ Z : Type} [Group Γ] [MulAction ℋ Z]
  [MulAction Γ Z] {𝒞 : PrimeToPFunctor A Γ U (𝒬.R J)} {e : ∀ n (X : ModuleCat.{0} A), ((𝒞.F n).obj X).V →+ (Z → CoefficientReduction Λ J n X)}
theorem e_o (hC : IsC 𝒬 J Γ Z 𝒞 e) (n : ℕ) (X : ModuleCat.{0} A) (a : A) (x) (z : Z) :
    e n X (𝒬.o J n a • x) z = Ideal.Quotient.mk (J ^ Λ.κ n) a • e n X x z := by
  rw [← hC.s n, ← 𝒞.smul n X a x]
  refine (hC.nat n (ModuleCat.ofHom (a • LinearMap.id)) x z).trans ?_
  induction e n X x z using Submodule.Quotient.induction_on with
  | H v => rfl
end
theorem cast_smul {A : Type} [CommRing A] {J : Ideal A} {X : ModuleCat.{0} A} (k k' : ℕ) (h : k = k') (a : A)
    (u : ((moduleReductionFunctor (J ^ k)).obj X : Type)) :
    cast (congrArg (fun k => ((moduleReductionFunctor (J ^ k)).obj X : Type)) h) (Ideal.Quotient.mk (J ^ k) a • u) =
      Ideal.Quotient.mk (J ^ k') a • cast (congrArg (fun k => ((moduleReductionFunctor (J ^ k)).obj X : Type)) h) u := by
  cases h; rfl
theorem scalarsPreserveTrace₂ : ScalarsPreserveTrace := by
  intro L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp hm hG hJ hA hη hl Λ₂ 𝒬₂ ix₂ c₂ Pk₂ hD hG₂ hκ hix hcp hc n a X Y hY x x₂ hx z
  rw [e_o Pk.hC n X a x z, hx z]
  simp only [TraceMapCharacterisation.trZ, e_o Pk₂.hC, ← Finset.smul_sum]
  exact (cast_smul (J := J) (X := X) _ _ (congrFun hD.κ n) a _).symm
theorem trCorQ_of (hO : ScalarsPreserveTrace) (hDl : DiamondsPreserveTrace) (hTt : TorusOperatorsPreserveTrace) (hOp : GenOp) : TraceMapCharacterisation.TrCorQ := by
  intro L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp hm hG hJ hA hη hl Λ₂ 𝒬₂ ix₂ c₂ Pk₂ hD hG₂ hκ hix hcp hc τ τ' hT
  have hO' := hO L m l q h U Λ 𝒬 Jl S ix O A 𝒢 σ J η c Pk P jp hm hG hJ hA hη hl Λ₂ 𝒬₂ ix₂ c₂ Pk₂ hD hG₂ hκ hix hcp hc
  have hD' := hDl L m l q h U Λ 𝒬 Jl S ix O A 𝒢 σ J η c Pk P jp hm hG hJ hA hη hl Λ₂ 𝒬₂ ix₂ c₂ Pk₂ hD hG₂ hκ hix hcp hc
  have hT' := hTt L m l q h U Λ 𝒬 Jl S ix O A 𝒢 σ J η c Pk P jp hm hG hJ hA hη hl Λ₂ 𝒬₂ ix₂ c₂ Pk₂ hD hG₂ hκ hix hcp hc
  have hP' := hOp L m l q h U Λ 𝒬 Jl S ix O A 𝒢 σ J η c Pk P jp hm hG hJ hA hη hl Λ₂ 𝒬₂ ix₂ c₂ Pk₂ hD hG₂ hκ hix hcp hc
  refine ⟨fun n x => ?_, fun n i j hij => ?_, fun n x r r' h1 h2 => ?_, fun n p r r' h1 h2 => ?_⟩
  · apply TraceIntertwiningNorm.corOf hT
    have e1 : InvariantRing.val _ _ (Pk.𝒟.s n x) = 𝒬.o J n x := by rw [Pk.hD.hs, Pk.hE.s, Pk.hC.s]
    have e2 : InvariantRing.val _ _ (Pk₂.𝒟.s n x) = 𝒬₂.o J n x := by rw [Pk₂.hD.hs, Pk₂.hE.s, Pk₂.hC.s]
    rw [e1, e2]; exact hO' n x
  · exact TraceIntertwiningNorm.corOf hT _ _ (hP' n i j hij)
  · exact TraceIntertwiningNorm.corOf hT r r' (by rw [h1, h2]; exact TracePreservingUnits.preserves_trace_laurent hT (hO' n) (fun z => hT' n z) x)
  · exact TraceIntertwiningNorm.corOf hT r r' (by rw [h1, h2]; exact TracePreservingUnits.presEv hT (hO' n) (fun z => hD' n z) (fun z => hT' n z) p)
end TracePreservingScalars
end Classicality
end
end

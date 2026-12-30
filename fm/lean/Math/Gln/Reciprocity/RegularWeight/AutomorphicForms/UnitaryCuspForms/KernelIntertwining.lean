import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.KernelMapStatements
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.TranslationRepresentation
import Gln.Reciprocity.RegularWeight.ClassFieldTheory.RayClassCharacters.RayClassGroup
import Gln.Reciprocity.RegularWeight.ClassFieldTheory.RayClassCharacters.PrincipalElements
section

open CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace LaurentIntertwiner
open KernelOperatorDoubleCoset KernelInducedMap IntertwiningClosure KernelHeckeCompat
variable {F : Type} [Field F] [NumberField F] {l q m : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {ℋ ℋ' Γ Z Z' : Type} [Group ℋ]
  [Group ℋ'] [Group Γ] [MulAction ℋ Z] [MulAction Γ Z] [MulAction ℋ' Z'] [MulAction Γ Z'] {𝒬 : GlobalLevelData Λ m ℋ} {𝒬' : GlobalLevelData Λ m ℋ'}
  {k : Z' → Multiset Z} {A O : Type} [CommRing A] [CommRing O] [Algebra O A] {J : Ideal A}
  {𝒞 : PrimeToPFunctor A Γ U (𝒬.R J)} {e : ∀ n (X : ModuleCat.{0} A), ((𝒞.F n).obj X).V →+ (Z → CoefficientReduction Λ J n X)} (hC : IsC 𝒬 J Γ Z 𝒞 e)
  {𝒞' : PrimeToPFunctor A Γ U (𝒬'.R J)} {e' : ∀ n (X : ModuleCat.{0} A), ((𝒞'.F n).obj X).V →+ (Z' → CoefficientReduction Λ J n X)} (hC' : IsC 𝒬' J Γ Z' 𝒞' e')
  (hk : IsEquivariantKernel 𝒬 𝒬' Γ k)
theorem itw_tC_t (n : ℕ) (y : PlaceRankIndex q m) : IsIntertwined (tC hC hC' hk) n (𝒬.t J n y : 𝒬.R J n) (𝒬'.t J n y : 𝒬'.R J n) := by
  obtain ⟨i0, j⟩ := y
  have hP : ∀ j' : ℕ, j' ≤ m → IsIntertwined (tC hC hC' hk) n ((∏ i ∈ TameTaylorWilesSystems.firstS m j', 𝒬.t J n (i0, i) : (𝒬.R J n)ˣ) : 𝒬.R J n)
      ((∏ i ∈ TameTaylorWilesSystems.firstS m j', 𝒬'.t J n (i0, i) : (𝒬'.R J n)ˣ) : 𝒬'.R J n) := by
    intro j' hj'
    rw [Units.coe_prod, Units.coe_prod]
    cases j' with
    | zero =>
      have h0 : TameTaylorWilesSystems.firstS m 0 = ∅ := by ext i; simp [TameTaylorWilesSystems.firstS]
      rw [h0, Finset.prod_empty, Finset.prod_empty]; exact isIntertwined_one _ n
    | succ j' => exact itw_tC_prod_firstS_t hC hC' hk n (i0, ⟨j', by omega⟩)
  have hs := NormFunctor.DiagonalPermutationIdentities.firstS_succ (m := m) j.val j.isLt
  have hn := NormFunctor.DiagonalPermutationIdentities.notMem_firstS (m := m) j.val j.isLt
  have e1 : (𝒬.t J n (i0, j) : 𝒬.R J n) = ((∏ i ∈ TameTaylorWilesSystems.firstS m (j.val + 1), 𝒬.t J n (i0, i) : (𝒬.R J n)ˣ) : 𝒬.R J n) *
      ((∏ i ∈ TameTaylorWilesSystems.firstS m j.val, 𝒬.t J n (i0, i) : (𝒬.R J n)ˣ)⁻¹ : (𝒬.R J n)ˣ) := by
    rw [hs, Finset.prod_insert hn, Units.val_mul, mul_assoc, Units.mul_inv, mul_one]
  have e2 : (𝒬'.t J n (i0, j) : 𝒬'.R J n) = ((∏ i ∈ TameTaylorWilesSystems.firstS m (j.val + 1), 𝒬'.t J n (i0, i) : (𝒬'.R J n)ˣ) : 𝒬'.R J n) *
      ((∏ i ∈ TameTaylorWilesSystems.firstS m j.val, 𝒬'.t J n (i0, i) : (𝒬'.R J n)ˣ)⁻¹ : (𝒬'.R J n)ˣ) := by
    rw [hs, Finset.prod_insert hn, Units.val_mul, mul_assoc, Units.mul_inv, mul_one]
  rw [e1, e2]
  exact isIntertwined_mul _ n (hP _ j.isLt) (intertwines_units_inv _ n (hP _ j.isLt.le))
theorem itw_tC_t_inv (n : ℕ) (y : PlaceRankIndex q m) :
    IsIntertwined (tC hC hC' hk) n ((𝒬.t J n y)⁻¹ : (𝒬.R J n)ˣ).val ((𝒬'.t J n y)⁻¹ : (𝒬'.R J n)ˣ).val :=
  intertwines_units_inv _ n (itw_tC_t hC hC' hk n y)
theorem itw_tC_laurent (n : ℕ) (x : LaurentRingAtQ O q m) : IsIntertwined (tC hC hC' hk) n (𝒬.laurentToHecke J n x) (𝒬'.laurentToHecke J n x) := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => exact fun X v => by simp
  | add x y hx hy => rw [map_add, map_add]; exact isIntertwined_add _ n hx hy
  | single d o =>
    rw [PackageSwapEquivalence.laurent_single_eq_mul_prod_zpow₂ 𝒬 J n d o, PackageSwapEquivalence.laurent_single_eq_mul_prod_zpow₂ 𝒬' J n d o, Units.coe_prod, Units.coe_prod]
    exact isIntertwined_mul _ n (itw_tC_o hC hC' hk n _) (intertwines_prod _ n _ _ _ fun z _ => intertwines_zpow _ n (itw_tC_t hC hC' hk n z) (itw_tC_t_inv hC hC' hk n z) _)
theorem itw_tC_P {h : ℕ} (η : Fin h → A) (c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m) (n : ℕ) (z : PlaceRankIndex q m) :
    IsIntertwined (tC hC hC' hk) n (𝒬.P J η c n z) (𝒬'.P J η c n z) :=
  intertwines_sum _ n _ _ _ fun a _ => isIntertwined_mul _ n (itw_tC_o hC hC' hk n _) (itw_tC_laurent hC hC' hk n _)
theorem itw_tC_delta_sub_one_sub_P {h : ℕ} (η : Fin h → A) (c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m) (n : ℕ) (z : PlaceRankIndex q m) :
    IsIntertwined (tC hC hC' hk) n ((𝒬.δ J n z : 𝒬.R J n) - 1 - 𝒬.P J η c n z) ((𝒬'.δ J n z : 𝒬'.R J n) - 1 - 𝒬'.P J η c n z) :=
  intertwines_sub _ n (intertwines_sub _ n (itw_tC_delta hC hC' hk n z) (isIntertwined_one _ n)) (itw_tC_P hC hC' hk η c n z)
end LaurentIntertwiner
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq)
open NormFunctor (LvJ IsHyperspecialOutsideLevel)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace InvariantMapsStatements
open T
section
variable {F : Type} [Field F] [NumberField F] {l q m : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {ℋ : Type} [Group ℋ]
  {A : Type} [CommRing A]
def evQ (𝒬 : GlobalLevelData Λ m ℋ) (J : Ideal A) (n : ℕ) : MvPolynomial (PlaceRankIndex q m × Fin 3) A →+* 𝒬.R J n :=
  eval₂Hom (𝒬.o J n) fun p => if p.2 = 0 then ((𝒬.δ J n p.1 : (𝒬.R J n)ˣ) : 𝒬.R J n)
    else if p.2 = 1 then ((𝒬.t J n p.1 : (𝒬.R J n)ˣ) : 𝒬.R J n) else (((𝒬.t J n p.1)⁻¹ : (𝒬.R J n)ˣ) : 𝒬.R J n)
end
def embedVariablesDouble (A : Type) [CommRing A] (q m : ℕ) : MvPolynomial (PlaceRankIndex q m × Fin 3) A →+* MvPolynomial (PlaceRankIndex (q + q) m × Fin 3) A :=
  (rename fun p : PlaceRankIndex q m × Fin 3 => (((Fin.castAdd q p.1.1, p.1.2) : PlaceRankIndex (q + q) m), p.2)).toRingHom
def InvariantMapsConstruction : Prop := ForallGLData fun L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp => ∀ (Λ₂ : AuxiliaryLocalData L l (q + q) U)
  (𝒬₂ : GlobalLevelData Λ₂ m (GLa L m)) ix₂ (c₂ : ℕ → PlaceRankIndex (q + q) m → Fin h → LaurentRingAtQ O (q + q) m) (Pk₂ : CochainPackage 𝒬₂ J (GLq L m) (AdelicGLBiSet L m) η c₂), IsDbl Λ Λ₂ →
  GeneralLinearGlobalData 𝒬₂ Jl ix₂ → (∀ n, Λ.κ n = 0 ∨ (l : A) ^ n ∈ J ^ Λ.κ n) → (∀ n j, ∃ i, ix n i = ix₂ n j) →
  (∀ n i, (∀ k ≤ m, 0 < k → ∃ j, ix n j = (cP (Λ.w n i), k, true)) ∧ ∃ j, ix n j = (cP (Λ.w n i), m, false)) →
  (∀ n i b a, c₂ n (Fin.castAdd q i, b) a = extendLaurent (c n (i, b) a) ∧ c₂ n (Fin.natAdd q i, b) a = 0) →
  ∃ τ τ', SemilinearNatMap Pk.𝒟 Pk₂.𝒟 (IsIntertwined τ) τ ∧ SemilinearNatMap Pk₂.𝒟 Pk.𝒟 (IsIntertwined τ') τ' ∧
    (∀ n X v, τ' n X (τ n X v) = ((m.factorial ^ q : ℕ) : 𝒬.WeylInvariantLevelRing J n) • v) ∧ (∀ n x, Cor τ τ' n (Pk.𝒟.s n x) (Pk₂.𝒟.s n x)) ∧
    (∀ n i j, ix n i = ix₂ n j → Cor τ τ' n (𝒬.tW J n (X i)) (𝒬₂.tW J n (X j))) ∧
    (∀ n (x : LaurentRingAtQ O q m) r r', InvariantRing.val _ _ r = 𝒬.laurentToHecke J n x → InvariantRing.val _ _ r' = 𝒬₂.laurentToHecke J n (extendLaurent x) → Cor τ τ' n r r') ∧
    (∀ n p r r', InvariantRing.val _ _ r = evQ 𝒬 J n p → InvariantRing.val _ _ r' = evQ 𝒬₂ J n (embedVariablesDouble A q m p) → Cor τ τ' n r r') ∧
    (∀ n i k j r', ix n j = (cP (Λ.w n i), k, true) → 𝒬₂.IsElementarySymmetricInvariant J n (Fin.natAdd q i) k r' → Cor τ τ' n (𝒬.tW J n (X j)) r') ∧
    ∀ n i j e u, ix n j = (cP (Λ.w n i), m, false) → 𝒬₂.IsElementarySymmetricInvariant J n (Fin.natAdd q i) m e → u * e = 1 → Cor τ τ' n (𝒬.tW J n (X j)) u
def InvariantGenerators {F : Type} [Field F] [NumberField F] {l q m : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {Λ₂ : AuxiliaryLocalData F l (q + q) U}
    {ℋ ℋ₂ : Type} [Group ℋ] [Group ℋ₂] {A : Type} [CommRing A] (𝒬 : GlobalLevelData Λ m ℋ) (𝒬₂ : GlobalLevelData Λ₂ m ℋ₂) (J : Ideal A) (n : ℕ) :
    Set (𝒬₂.WeylInvariantLevelRing J n) :=
  Set.range (fun i => 𝒬₂.tW J n (X i)) ∪ {r' | ∃ p, ∃ r : 𝒬.WeylInvariantLevelRing J n, InvariantRing.val _ _ r = evQ 𝒬 J n p ∧ InvariantRing.val _ _ r' = evQ 𝒬₂ J n (embedVariablesDouble A q m p)} ∪
    {r' | ∃ i k, 0 < k ∧ k ≤ m ∧ 𝒬₂.IsElementarySymmetricInvariant J n (Fin.natAdd q i) k r'} ∪ {u | ∃ i e, 𝒬₂.IsElementarySymmetricInvariant J n (Fin.natAdd q i) m e ∧ u * e = 1} ∪
    {r' | InvariantRing.val _ _ r' ∈ Ideal.span (Set.range fun z : PlaceRankIndex q m => ((𝒬₂.δ J n (Fin.natAdd q z.1, z.2) : (𝒬₂.R J n)ˣ) : 𝒬₂.R J n) - 1)}
def InvariantsGenerated : Prop := ∀ (F : Type) [Field F] [NumberField F] (l q m : ℕ) (U : Ultrafilter ℕ) (Λ : AuxiliaryLocalData F l q U) (Λ₂ : AuxiliaryLocalData F l (q + q) U)
  (ℋ ℋ₂ : Type) [Group ℋ] [Group ℋ₂] (A : Type) [CommRing A] (𝒬 : GlobalLevelData Λ m ℋ) (𝒬₂ : GlobalLevelData Λ₂ m ℋ₂) (J : Ideal A) (n : ℕ), 0 < m →
  ∀ r', r' ∈ Subring.closure (InvariantGenerators 𝒬 𝒬₂ J n)
def ConjugateDeltaEqOne : Prop := ForallGLData fun L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp => ∀ (Λ₂ : AuxiliaryLocalData L l (q + q) U)
  (𝒬₂ : GlobalLevelData Λ₂ m (GLa L m)) ix₂ (c₂ : ℕ → PlaceRankIndex (q + q) m → Fin h → LaurentRingAtQ O (q + q) m) (Pk₂ : CochainPackage 𝒬₂ J (GLq L m) (AdelicGLBiSet L m) η c₂), IsDbl Λ Λ₂ →
  GeneralLinearGlobalData 𝒬₂ Jl ix₂ → (∀ n, Λ.κ n = 0 ∨ (l : A) ^ n ∈ J ^ Λ.κ n) → (∀ n j, ∃ i, ix n i = ix₂ n j) →
  (∀ n i, (∀ k ≤ m, 0 < k → ∃ j, ix n j = (cP (Λ.w n i), k, true)) ∧ ∃ j, ix n j = (cP (Λ.w n i), m, false)) →
  (∀ n i b a, c₂ n (Fin.castAdd q i, b) a = extendLaurent (c n (i, b) a) ∧ c₂ n (Fin.natAdd q i, b) a = 0) →
  ∀ n (r' : 𝒬₂.WeylInvariantLevelRing J n), InvariantRing.val _ _ r' ∈ Ideal.span (Set.range fun z : PlaceRankIndex q m => ((𝒬₂.δ J n (Fin.natAdd q z.1, z.2) : (𝒬₂.R J n)ˣ) : 𝒬₂.R J n) - 1) →
    ∀ X (v : ((Pk₂.𝒟.F n).obj X).V), r' • v = 0
def corSub {A Γ : Type} [CommRing A] [Group Γ] {U : Ultrafilter ℕ} {R R' : ℕ → Type} [∀ n, CommRing (R n)] [∀ n, CommRing (R' n)]
    {𝒳 : PrimeToPFunctor A Γ U R} {𝒴 : PrimeToPFunctor A Γ U R'} (τ : ∀ n X, ((𝒳.F n).obj X).V →+ ((𝒴.F n).obj X).V)
    (τ' : ∀ n X, ((𝒴.F n).obj X).V →+ ((𝒳.F n).obj X).V) (n : ℕ) : Subring (R' n) where
  carrier := {r' | ∃ r, Cor τ τ' n r r'}
  one_mem' := ⟨1, fun X v => by simp, fun X v => by simp⟩
  zero_mem' := ⟨0, fun X v => by simp, fun X v => by simp⟩
  add_mem' := by
    rintro a b ⟨r, h1, h2⟩ ⟨s, k1, k2⟩
    exact ⟨r + s, fun X v => by simp [add_smul, h1 X v, k1 X v], fun X v => by simp [add_smul, h2 X v, k2 X v]⟩
  mul_mem' := by
    rintro a b ⟨r, h1, h2⟩ ⟨s, k1, k2⟩
    exact ⟨r * s, fun X v => by simp [mul_smul, h1 X, k1 X v], fun X v => by simp [mul_smul, h2 X, k2 X v]⟩
  neg_mem' := by
    rintro a ⟨r, h1, h2⟩
    exact ⟨-r, fun X v => by simp [neg_smul, h1 X v], fun X v => by simp [neg_smul, h2 X v]⟩
theorem asm (h₁ : InvariantMapsConstruction) (h₂ : InvariantsGenerated) (h₃ : ConjugateDeltaEqOne) : T.ConjugatePlacesExtension := by
  intro L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp hm hG hJ hA hη hl Λ₂ 𝒬₂ ix₂ c₂ Pk₂ hD hG₂ hκ hix hcp hc
  obtain ⟨τ, τ', hs, hs', hr, hsc, htw, hla, hev, hE, hinv⟩ :=
    h₁ L m l q h U Λ 𝒬 Jl S ix O A 𝒢 σ J η c Pk P jp hm hG hJ hA hη hl Λ₂ 𝒬₂ ix₂ c₂ Pk₂ hD hG₂ hκ hix hcp hc
  have hann := h₃ L m l q h U Λ 𝒬 Jl S ix O A 𝒢 σ J η c Pk P jp hm hG hJ hA hη hl Λ₂ 𝒬₂ ix₂ c₂ Pk₂ hD hG₂ hκ hix hcp hc
  refine ⟨τ, τ', ⟨hs, hs', hr, fun n r' => ?_, hsc⟩, htw, hla, hE⟩
  have hsub : InvariantGenerators 𝒬 𝒬₂ J n ⊆ corSub τ τ' n := by
    rintro x ((((⟨j, rfl⟩ | ⟨p, r, h1, h2⟩) | ⟨i, k, hk0, hkm, hk⟩) | ⟨i, e, he, hu⟩) | hx)
    · obtain ⟨i, hi⟩ := hix n j
      exact ⟨_, htw n i j hi⟩
    · exact ⟨r, hev n p r x h1 h2⟩
    · obtain ⟨j, hj⟩ := (hcp n i).1 k hkm hk0
      exact ⟨_, hE n i k j x hj hk⟩
    · obtain ⟨j, hj⟩ := (hcp n i).2
      exact ⟨_, hinv n i j e x hj he hu⟩
    · refine ⟨0, fun X v => ?_, fun X v => ?_⟩
      · simp [hann n x hx X]
      · simp [hann n x hx X v]
  exact (Subring.closure_le.mpr hsub) (h₂ L l q m U Λ Λ₂ _ _ A 𝒬 𝒬₂ J n hm r')
end InvariantMapsStatements
end Classicality
end
end
section

noncomputable section
namespace Classicality

theorem rhoEx_holds : Classicality.T.RhoEx := by
  intro _ L _ _ l q _ U Λ Λ₂ S Jl Jt 𝒬t 𝒬₂ twistedPlaceIndex ix₂ O E _ _ _ _ Lc pv κ 𝒢 _ _ _ hD _ _ _ hix A _ J
  exact ⟨RingMapOnGenerators.rho 𝒬t 𝒬₂ twistedPlaceIndex ix₂ J hD.κ, RingMapOnInvariants.leviInvariantsHom 𝒬t 𝒬₂ twistedPlaceIndex ix₂ J hD.κ, RingMapOnInvariants.isRho 𝒬t 𝒬₂ twistedPlaceIndex ix₂ J hD.κ hix,
    RingMapOnInvariants.isRhoW 𝒬t 𝒬₂ twistedPlaceIndex ix₂ J hD.κ⟩

end Classicality

end
end
section

open NumberField IsDedekindDomain
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions

noncomputable section
namespace Classicality
namespace UnitPowerCongruence₂
variable {L : Type} [Field L] [NumberField L]

theorem pow_cong (u : (𝓞 L)ˣ) (T : Finset (Pl L)) (e : Pl L → ℕ) :
    ∃ m : ℕ, 0 < m ∧ ∀ v ∈ T, ((u : 𝓞 L) ^ m - 1) ∈ v.asIdeal ^ e v := by
  have h1 : ∀ v : Pl L, ∃ m : ℕ, 0 < m ∧ ((u : 𝓞 L) ^ m - 1) ∈ v.asIdeal ^ e v := by
    intro v
    have hI : v.asIdeal ^ e v ≠ ⊥ := by
      rw [Ne, ← Ideal.zero_eq_bot]
      exact pow_ne_zero _ (by rw [Ne, Ideal.zero_eq_bot]; exact v.ne_bot)
    have := Ideal.finiteQuotientOfFreeOfNeBot _ hI
    let w : (𝓞 L ⧸ v.asIdeal ^ e v)ˣ := Units.map (Ideal.Quotient.mk (v.asIdeal ^ e v)).toMonoidHom u
    refine ⟨orderOf w, (isOfFinOrder_of_finite w).orderOf_pos, ?_⟩
    have h := congrArg Units.val (pow_orderOf_eq_one w)
    rw [Units.val_pow_eq_pow_val, Units.val_one] at h
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, map_one]
    exact sub_eq_zero.2 h
  choose m hm hm' using h1
  refine ⟨∏ v ∈ T, m v, Finset.prod_pos fun v _ => hm v, fun v hv => ?_⟩
  obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem m hv
  rw [hk, pow_mul]
  obtain ⟨c, hc⟩ := sub_dvd_pow_sub_pow ((u : 𝓞 L) ^ m v) 1 k
  rw [one_pow] at hc
  rw [hc]
  exact Ideal.mul_mem_right _ _ (hm' v)

theorem prod_lt_one' {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ) (hs : s.Nonempty) (h0 : ∀ i ∈ s, 0 ≤ f i)
    (h1 : ∀ i ∈ s, f i < 1) : ∏ i ∈ s, f i < 1 := by
  obtain ⟨i, hi⟩ := hs
  rw [← Finset.mul_prod_erase s f hi]
  have h2 : ∏ j ∈ s.erase i, f j ≤ 1 :=
    Finset.prod_le_one₀ (fun j hj => h0 j (Finset.mem_of_mem_erase hj)) fun j hj => (h1 j (Finset.mem_of_mem_erase hj)).le
  calc f i * ∏ j ∈ s.erase i, f j ≤ f i * 1 := mul_le_mul_of_nonneg_left h2 (h0 i hi)
    _ < 1 := by rw [mul_one]; exact h1 i hi

end UnitPowerCongruence₂
end Classicality
end
end
section

open NumberField IsDedekindDomain
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions

noncomputable section
namespace Classicality
namespace UnitExistence

theorem unitEx : Classicality.T.UnitEx := by
  classical
  intro L _ _ T e X hX hτ
  obtain ⟨τ₀, h0, h0'⟩ := hτ
  obtain ⟨u, hu⟩ := NumberField.Units.dirichletUnitTheorem.exists_unit (K := L) (InfinitePlace.mk τ₀)
  let u' : (𝓞 L)ˣ := u * IsCMField.unitsComplexConj L u
  obtain ⟨m, hm, hmT⟩ := UnitPowerCongruence₂.pow_cong u' T e
  let a : L := ((u : 𝓞 L) : L)
  have hc : (((u' ^ m : (𝓞 L)ˣ) : 𝓞 L) : L) = (a * IsCMField.complexConj L a) ^ m := by
    simp [u', a]
  refine ⟨Units.map (algebraMap (𝓞 L) L).toMonoidHom (u' ^ m), ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro v hv
    have h := UnitNormPowers.norm_mem_pow v _ _ (hmT v hv)
    simpa using h
  · intro w hw
    have h := UnitNormPowers.norm_unit w (u' ^ m)
    simpa using h
  · intro v hv
    exact UnitNormPowers.norm_unit v (u' ^ m)
  · show IsCMField.complexConj L (((u' ^ m : (𝓞 L)ˣ) : 𝓞 L) : L) = (((u' ^ m : (𝓞 L)ˣ) : 𝓞 L) : L)
    rw [hc, map_pow, map_mul, IsCMField.complexConj_apply_apply, mul_comm]
  · intro n hn h1
    have hlt : ∀ σ ∈ X, ‖σ (((u' ^ m : (𝓞 L)ˣ) : 𝓞 L) : L)‖ < 1 := by
      intro σ hσ
      have hne : InfinitePlace.mk σ ≠ InfinitePlace.mk τ₀ := by
        intro h
        rcases InfinitePlace.mk_eq_iff.1 h with h | h
        · exact h0 (h ▸ hσ)
        · apply h0'; rw [← h]; convert hσ using 1; ext x; simp
      have h2 := hu _ hne
      have hpos : 0 < InfinitePlace.mk σ a := by
        rw [InfinitePlace.pos_iff]; simp [a]
      have h3 : InfinitePlace.mk σ a < 1 := (Real.log_neg_iff hpos).1 h2
      rw [InfinitePlace.apply] at h3
      rw [hc, map_pow, map_mul, IsCMField.complexEmbedding_complexConj, norm_pow, norm_mul, Complex.norm_conj]
      exact pow_lt_one₀ (by positivity) (mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) h3 h3.le) hm.ne'
    have h4 : ‖(∏ σ ∈ X, σ (((u' ^ m : (𝓞 L)ˣ) : 𝓞 L) : L)) ^ n‖ < 1 := by
      rw [norm_pow, norm_prod]
      exact pow_lt_one₀ (by positivity) (UnitPowerCongruence₂.prod_lt_one' X _ hX (fun _ _ => norm_nonneg _) hlt) hn.ne'
    have h5 : (∏ σ ∈ X, σ (((u' ^ m : (𝓞 L)ˣ) : 𝓞 L) : L)) ^ n = 1 := h1
    rw [h5, norm_one] at h4
    exact lt_irrefl _ h4

end UnitExistence
end Classicality
end
end
section

namespace Classicality

theorem unitEx_holds : Classicality.T.UnitEx := UnitExistence.unitEx

theorem prinEx_holds : Classicality.T.PrincipalSplitPrimeExists := PrincipalElementExistence.prinEx

end Classicality

end
section

open NumberField
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open AdelicSymplecticBasics (Pl)

noncomputable section
namespace Classicality
namespace TraceApproximationFamily
variable {p : ℕ} [Fact p.Prime]

theorem lip {V : Type} (u u' : V → Ql p) (δ : ℝ) (hδ : 0 ≤ δ) (hu : ∀ z, ‖u z‖ ≤ 1) (hu' : ∀ z, ‖u' z‖ ≤ 1)
    (hd : ∀ z, ‖u z - u' z‖ ≤ δ) (Q : MvPolynomial V (Ol p)) :
    ‖MvPolynomial.aeval u Q - MvPolynomial.aeval u' Q‖ ≤ δ := by
  refine MvPolynomial.induction_on (motive := fun Q => ‖MvPolynomial.aeval u Q - MvPolynomial.aeval u' Q‖ ≤ δ) Q ?_ ?_ ?_
  · intro c
    simp [hδ]
  · intro A B hA hB
    rw [map_add, map_add, add_sub_add_comm]
    exact le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le hA hB)
  · intro A z hA
    rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    have h1 : MvPolynomial.aeval u A * u z - MvPolynomial.aeval u' A * u' z =
        (MvPolynomial.aeval u A - MvPolynomial.aeval u' A) * u z + MvPolynomial.aeval u' A * (u z - u' z) := by ring
    rw [h1]
    refine le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le ?_ ?_)
    · rw [norm_mul]
      calc _ ≤ δ * 1 := mul_le_mul hA (hu z) (norm_nonneg _) hδ
        _ = δ := mul_one δ
    · rw [norm_mul]
      calc _ ≤ 1 * δ := mul_le_mul (LagrangeInterpolation.aeval_le_one u' hu' A) (hd z) (norm_nonneg _) zero_le_one
        _ = δ := one_mul δ

theorem tr_le {N : ℕ} (σ : Rep N (Ol p)) (g : G) : ‖(gen σ g).val.trace‖ ≤ 1 :=
  TameTaylorWilesSystems.TaylorWilesLevels.TriangularEigenvalueNorm.norm_sum_le_of_forall_le_padic _ _ zero_le_one fun i _ => FrobeniusTraceDensity.gen_le σ g i i

theorem pow_small (C : ℝ) (K : ℕ) : ∃ D : ℕ, C * ‖(p : Ql p)‖ ^ D ≤ ‖(p : Ql p)‖ ^ K := by
  have h0 : 0 < ‖(p : Ql p)‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have h1 : ‖(p : Ql p)‖ < 1 := by
    have h2 : ‖(p : Ql p)‖ = ‖(p : ℚ_[p])‖ := by
      rw [← PadicAlgCl.norm_extends, map_natCast]
    rw [h2]
    exact Padic.norm_p_lt_one
  rcases le_or_gt C 0 with hC | hC
  · exact ⟨0, by rw [pow_zero, mul_one]; exact le_trans hC (pow_nonneg h0.le K)⟩
  obtain ⟨D, hD⟩ := exists_pow_lt_of_lt_one (div_pos (pow_pos h0 K) hC) h1
  refine ⟨D, ?_⟩
  rw [lt_div_iff₀ hC] at hD
  linarith

section
variable {L : Fld} [NumberField L] [IsCMField L] {N : ℕ}
def Fam (Sn : Finset (Pl L)) (j : Qb →+* Ql p) (Φ : PadicHodge.LRep p N → (ℕ → Ql p) → Prop) {m : ℕ}
    (σ : Fin m → Rep N (Ol p)) (b : Fin m → ℕ → Ql p) : Prop :=
  ∀ i, IsRep (Gal L) (σ i) ∧ (∀ (w : Pl L) P', w ∉ Sn → TameTaylorWilesSystems.Ov w P' → Unram L P' (σ i)) ∧ (∀ e, ‖b i e‖ ≤ 1) ∧
    Φ (PadicHodge.localPullbackRep j (σ i)) (b i)

def AreCloseToTranslatesAtDepth {Sn : Finset (Pl L)} {m : ℕ} (σ : Fin m → Rep N (Ol p)) (b : Fin m → ℕ → Ql p) (D K : ℕ)
    (x : UnitaryTraceFormula.Ix N Sn → Ql p) (a : ℕ → Ql p) : Prop :=
  ∀ (T : Type) (ω : T → UnitaryTraceFormula.Ix N Sn) (ψ τ : T → G), (∀ t, (ω t).2.val = 1 ∧ FrAt (ω t).1.1 (ψ t) ∧
      ∀ i, ‖(gen (σ i) (ψ t)⁻¹).val.trace - (gen (σ i) (τ t)).val.trace‖ ≤ ‖(p : Ql p)‖ ^ D) →
    ∀ Q : MvPolynomial (T ⊕ ℕ) (Ol p), (∀ i, MvPolynomial.aeval (Sum.elim (fun t => (gen (σ i) (τ t)).val.trace) (b i)) Q = 0) →
      ‖MvPolynomial.aeval (Sum.elim (x ∘ ω) a) Q‖ ≤ ‖(p : Ql p)‖ ^ K
end
end TraceApproximationFamily
end Classicality
end
end
section

open NumberField Filter
open AdelicSymplecticBasics (Pl)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl

noncomputable section
namespace Classicality
namespace LevelwiseNormBound

theorem norm_p_le {p : ℕ} [Fact p.Prime] : ‖(p : Ql p)‖ ≤ 1 := by
  have h := mem_padicClosureIntegers_iff_norm_le_one₂.mp (p : Ol p).2
  simpa using h

theorem limit_of_heckeEigenvalue_approximation (hMem : T.CuspFormRepAtSphericalPlace) (hL : GaloisRepresentationStatements.LagrangeApproximation) (hT : GaloisRepresentationStatements.TrFr) {L : Fld} [NumberField L] [IsCMField L]
    {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (U : Ultrafilter ℕ) (S : ℕ → Finset (Pl L)) (v : Pl L) (V : UnitarySimilitudeShimura.Over L v)
    (j : Qb →+* Ql p) (f : ℕ) (hU : (U : Filter ℕ) ≤ cofinite) (hS : ∀ n, UnitaryTraceFormula.ovP L p ⊆ S n) (hv : v ∈ UnitaryTraceFormula.ovP L p)
    (hI : PadicHodge.Ind j V.P) (hq : UnitarySimilitudeShimura.qw v = p ^ f) (nn : ℕ) (wt : (L →+* ℂ) → Fin (nn + 1) → ℤ) (κ : Ql p)
    (hwt : ∀ τ, Antitone (wt τ)) (n K : ℕ) (x : UnitaryTraceFormula.Ix (nn + 1) (S n) → Ql p) (a : ℕ → Ql p) (J : Type) [Fintype J]
    (P : J → Cusp L (Fin (nn + 1)))
    (hP : ∀ i, UnitaryTraceFormula.Coh wt (P i) ∧ UnitaryTraceFormula.SphIn (P i) ∧ (∀ w ∉ S n, ((P i).loc w).Sph) ∧ ((P i).loc v).Sph ∧
      ∀ z, ‖scaledHeckeEigenvalues ι (S n) v κ (P i) z‖ ≤ 1)
    (hQ : ∀ Q : MvPolynomial (UnitaryTraceFormula.Ix (nn + 1) (S n) ⊕ ℕ) (Ol p),
      (∀ i, MvPolynomial.aeval (scaledHeckeEigenvalues ι (S n) v κ (P i)) Q = 0) → ‖MvPolynomial.aeval (Sum.elim x a) Q‖ ≤ ‖(p : Ql p)‖ ^ K) :
    ∃ (m : ℕ) (σ : Fin m → Rep (nn + 1) (Ol p)) (b : Fin m → ℕ → Ql p) (D : ℕ),
      TraceApproximationFamily.Fam (S n) j (IsCrystallineKilledByPolynomial (PadicHodge.localGaloisComap j L V.P) f (htW ι wt j) κ) σ b ∧ TraceApproximationFamily.AreCloseToTranslatesAtDepth σ b D K x a := by
  have hrep : ∀ i, ∃ r : Rep (nn + 1) (Ol p), IsRep (Gal L) r ∧ (∀ (w : Pl L) (W : UnitarySimilitudeShimura.Over L w), w ∉ UnitaryTraceFormula.ovP L p →
      ((P i).loc w).Sph → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι L W.P r (UnitaryTraceFormula.NormalizedHeckePolynomial (nn + 1) w (AutomorphicTensorProduct.sat ((P i).loc w)))) ∧
      IsCrystallineKilledByPolynomial (PadicHodge.localGaloisComap j L V.P) f (htW ι wt j) κ (PadicHodge.localPullbackRep j r)
        (fun e => κ * ι.symm ((UnitaryTraceFormula.NormalizedHeckePolynomial (nn + 1) v (AutomorphicTensorProduct.sat ((P i).loc v))).coeff e)) :=
    fun i => hMem L p ι U S v V j f hU hS hv hI hq nn wt κ (P i) (hP i).1 hwt (hP i).2.2.2.1
      (fun e => (hP i).2.2.2.2 (Sum.inr e))
  choose r hr using hrep
  obtain ⟨C, hC⟩ := hL p (UnitaryTraceFormula.Ix (nn + 1) (S n) ⊕ ℕ) J (fun i => scaledHeckeEigenvalues ι (S n) v κ (P i)) (Sum.elim x a)
    (‖(p : Ql p)‖ ^ K) (pow_le_one₀ (norm_nonneg _) norm_p_le) (fun i z => (hP i).2.2.2.2 z) hQ
  obtain ⟨D, hD⟩ := TraceApproximationFamily.pow_small (p := p) C K
  refine ⟨Fintype.card J, fun k => r ((Fintype.equivFin J).symm k),
    fun k e => κ * ι.symm ((UnitaryTraceFormula.NormalizedHeckePolynomial (nn + 1) v (AutomorphicTensorProduct.sat ((P ((Fintype.equivFin J).symm k)).loc v))).coeff e), D,
    fun k => ⟨(hr _).1, fun w P' hw hOv => ((hr _).2.1 w ⟨P', hOv.1, hOv.2.symm⟩ (fun h => hw (hS n h))
      ((hP _).2.2.1 w hw)).1, fun e => (hP _).2.2.2.2 (Sum.inr e), (hr _).2.2⟩, ?_⟩
  intro T ω ψ τ hω Q hQ0
  have hre : MvPolynomial.aeval (Sum.elim (x ∘ ω) a) Q = MvPolynomial.aeval (Sum.elim x a)
      (MvPolynomial.rename (Sum.elim (fun t => Sum.inl (ω t)) Sum.inr) Q) := by
    rw [MvPolynomial.aeval_rename]
    have hf : Sum.elim (x ∘ ω) a = Sum.elim x a ∘ Sum.elim (fun t => Sum.inl (ω t)) Sum.inr := by
      funext z
      cases z <;> rfl
    rw [hf]
  rw [hre]
  refine le_trans (hC _ (‖(p : Ql p)‖ ^ D) fun i => ?_) (max_le le_rfl hD)
  rw [MvPolynomial.aeval_rename]
  have hev : (scaledHeckeEigenvalues ι (S n) v κ (P i) ∘ Sum.elim (fun t => Sum.inl (ω t)) Sum.inr) = Sum.elim
      (fun t => (gen (r i) (ψ t)⁻¹).val.trace) (fun e => κ * ι.symm ((UnitaryTraceFormula.NormalizedHeckePolynomial (nn + 1) v (AutomorphicTensorProduct.sat ((P i).loc v))).coeff e)) := by
    funext z
    cases z with
    | inl t =>
      obtain ⟨h1, ⟨P', hOv, hFr⟩, -⟩ := hω t
      have hw := (ω t).1.2.1
      have hF := (hr i).2.1 (ω t).1.1 ⟨P', hOv.1, hOv.2.symm⟩ (fun h => hw (hS n h)) ((hP i).2.2.1 _ hw)
      simp only [Function.comp_apply, Sum.elim_inl]
      rw [hT L p ι (nn + 1) (ω t).1.1 P' (r i) _ (ψ t) (Nat.succ_pos nn) hF hFr, scaledHeckeEigenvalues, Sum.elim_inl, h1]
    | inr e => rfl
  rw [hev]
  have h0 := hQ0 (Fintype.equivFin J i)
  simp only [Equiv.symm_apply_apply] at h0
  rw [← sub_zero (MvPolynomial.aeval _ Q), ← h0]
  refine TraceApproximationFamily.lip _ _ _ (pow_nonneg (norm_nonneg _) D) ?_ ?_ ?_ Q
  · intro z
    cases z with
    | inl t => exact TraceApproximationFamily.tr_le _ _
    | inr e => exact (hP i).2.2.2.2 (Sum.inr e)
  · intro z
    cases z with
    | inl t => exact TraceApproximationFamily.tr_le _ _
    | inr e => exact (hP i).2.2.2.2 (Sum.inr e)
  · intro z
    cases z with
    | inl t =>
      have h2 := (hω t).2.2 (Fintype.equivFin J i)
      simp only [Equiv.symm_apply_apply] at h2
      exact h2
    | inr e => simp
end LevelwiseNormBound
end Classicality
end
end

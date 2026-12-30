import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.FunctionSpaces
import Gln.ForMathlib.Compatibility.MemLp
section

open ChangeOfWeight Filter CategoryTheory MvPolynomial IsDedekindDomain NumberField
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace CoeffBaseChangeDefs
open T
def BaseChangeRingMapExists : Prop := ForallPackage fun O A Γ F ℋ Z _ _ _ _ _ _ _ _ _ l q m h U Λ 𝒬 J η c Pk => ∀ (A' : Type) [CommRing A'] [Algebra O A']
  (J' : Ideal A') (f : A →ₐ[O] A') (Pk' : CochainPackage 𝒬 J' Γ Z (f ∘ η) c), J ≤ J'.comap f →
  ∃ ρ, 𝒬.IsCoeffBaseChange J J' (f : A →+* A') ρ ∧ (Function.Surjective f → ∀ n, Function.Surjective (ρ n) ∧
      RingHom.ker (ρ n) = (J'.comap f ^ Λ.κ n ⊔ RingHom.ker f).map (Pk.𝒟.s n))
def BaseChangeCohomologyTransport : Prop := ForallPackage fun O A Γ F ℋ Z _ _ _ _ _ _ _ _ _ l q m h U Λ 𝒬 J η c Pk => ∀ (A' : Type) [CommRing A'] [Algebra O A']
  (J' : Ideal A') (f : A →ₐ[O] A') (Pk' : CochainPackage 𝒬 J' Γ Z (f ∘ η) c), J ≤ J'.comap f → ∀ ρ, 𝒬.IsCoeffBaseChange J J' (f : A →+* A') ρ →
    ∀ (𝒢 σ Y : Type) [Group 𝒢] [MulAction Γ Y] (P : HeckeMonoidDatum Γ 𝒢 σ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (M : ProfiniteCoefficientModule A P.Δ) (M' : ProfiniteCoefficientModule A' P.Δ) (e : M.X ≃+ M'.X)
      (θ : List (∀ n, MvPolynomial σ (𝒬.WeylInvariantLevelRing J n))) j, IsTopologicallyNilpotentOn J' M' → (∀ x v, e (x • v) = f x • e v) → (∀ δ v, e (M.act δ v) = M'.act δ (e v)) →
      (∀ i v, v ∈ M.F i ↔ e v ∈ M'.F i) →
      (∀ b, ((Pk.𝒟.cy P 𝒜 ℬ M).kos θ).KillsCohomology₂ U j b ↔ ((Pk'.𝒟.cy P 𝒜 ℬ M').kos (θ.map (piMvPolynomialMap σ ρ))).KillsCohomology₂ U j (piMvPolynomialMap σ ρ b)) ∧
      ∃ ε : ((Pk.𝒟.cy P 𝒜 ℬ M).kos θ).L U j ≃+ ((Pk'.𝒟.cy P 𝒜 ℬ M').kos (θ.map (piMvPolynomialMap σ ρ))).L U j, ∀ b x, ε (b • x) = piMvPolynomialMap σ ρ b • ε x
theorem asm (h₁ : BaseChangeRingMapExists) (h₂ : BaseChangeCohomologyTransport) : T.BaseCh := by
  intro O A Γ F ℋ Z _ _ _ _ _ _ _ _ _ l q m h U Λ 𝒬 J η c Pk A' _ _ J' f Pk' hJ
  obtain ⟨ρ, hρ, hs⟩ := h₁ O A Γ F ℋ Z l q m h U Λ 𝒬 J η c Pk A' J' f Pk' hJ
  exact ⟨ρ, hρ, hs, h₂ O A Γ F ℋ Z l q m h U Λ 𝒬 J η c Pk A' J' f Pk' hJ ρ hρ⟩
section
variable {R R' : ℕ → Type} [∀ n, CommRing (R n)] [∀ n, CommRing (R' n)]
def piR (ρ : ∀ n, R n →+* R' n) : (∀ n, R n) →+* ∀ n, R' n := RingHom.pi fun n => (ρ n).comp (Pi.evalRingHom _ n)
structure EvIso (U : Ultrafilter ℕ) (ρ : ∀ n, R n →+* R' n) (T : ComplexTower₂ R) (T' : ComplexTower₂ R') : Type where
  F : ∀ n i j, (T.X n i).X j →+ (T'.X n i).X j
  G : ∀ n i j, (T'.X n i).X j →+ (T.X n i).X j
  dF : ∀ n i j v, F n i (j + 1) ((T.X n i).d j v) = (T'.X n i).d j (F n i j v)
  dG : ∀ n i j v, G n i (j + 1) ((T'.X n i).d j v) = (T.X n i).d j (G n i j v)
  sF : ∀ n i j (c : R n) v, F n i j (c • v) = ρ n c • F n i j v
  sG : ∀ n i j (c : R n) v, G n i j (ρ n c • v) = c • G n i j v
  inv : ∀ i, ∀ᶠ n in (U : Filter ℕ), ∀ j, (∀ v, G n i j (F n i j v) = v) ∧ ∀ v, F n i j (G n i j v) = v
  tF : ∀ i i' (h : i ≤ i'), ∀ᶠ n in (U : Filter ℕ), ∀ j v, F n i j ((T.tr n h).f j v) = (T'.tr n h).f j (F n i' j v)
end
def TwIsoK : Prop := ∀ (R R' : ℕ → Type) [∀ n, CommRing (R n)] [∀ n, CommRing (R' n)] (U : Ultrafilter ℕ) (ρ : ∀ n, R n →+* R' n)
  (T : ComplexTower₂ R) (T' : ComplexTower₂ R'), EvIso U ρ T T' → ∀ (θ : List (∀ n, R n)) j,
  (∀ b, (T.kos θ).KillsCohomology₂ U j b ↔ (T'.kos (θ.map (piR ρ))).KillsCohomology₂ U j (piR ρ b)) ∧
  ∃ ε : (T.kos θ).L U j ≃+ (T'.kos (θ.map (piR ρ))).L U j, ∀ b x, ε (b • x) = piR ρ b • ε x
def BaseChangeTowerIso : Prop := ForallPackage fun O A Γ F ℋ Z _ _ _ _ _ _ _ _ _ l q m h U Λ 𝒬 J η c Pk => ∀ (A' : Type) [CommRing A'] [Algebra O A']
  (J' : Ideal A') (f : A →ₐ[O] A') (Pk' : CochainPackage 𝒬 J' Γ Z (f ∘ η) c), J ≤ J'.comap f → ∀ ρ, 𝒬.IsCoeffBaseChange J J' (f : A →+* A') ρ →
    ∀ (𝒢 σ Y : Type) [Group 𝒢] [MulAction Γ Y] (P : HeckeMonoidDatum Γ 𝒢 σ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (M : ProfiniteCoefficientModule A P.Δ) (M' : ProfiniteCoefficientModule A' P.Δ) (e : M.X ≃+ M'.X),
      IsTopologicallyNilpotentOn J' M' → (∀ x v, e (x • v) = f x • e v) → (∀ δ v, e (M.act δ v) = M'.act δ (e v)) → (∀ i v, v ∈ M.F i ↔ e v ∈ M'.F i) →
      Nonempty (EvIso U (fun n => MvPolynomial.map (ρ n)) (Pk.𝒟.cy P 𝒜 ℬ M) (Pk'.𝒟.cy P 𝒜 ℬ M'))
theorem asmCoh (h₁ : BaseChangeTowerIso) (h₂ : TwIsoK) : BaseChangeCohomologyTransport := by
  intro O A Γ F ℋ Z _ _ _ _ _ _ _ _ _ l q m h U Λ 𝒬 J η c Pk A' _ _ J' f Pk' hJ ρ hρ 𝒢 σ Y _ _ P 𝒜 ℬ M M' e θ j hN he hδ hF
  obtain ⟨E⟩ := h₁ O A Γ F ℋ Z l q m h U Λ 𝒬 J η c Pk A' J' f Pk' hJ ρ hρ 𝒢 σ Y P 𝒜 ℬ M M' e hN he hδ hF
  exact h₂ _ _ U _ _ _ E θ j
end CoeffBaseChangeDefs
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory MvPolynomial IsDedekindDomain NumberField
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace LevelwiseBaseChange
open T CoeffBaseChangeDefs
section
variable {A A' Γ 𝒢 σ : Type} [CommRing A] [CommRing A'] [Group Γ] [Group 𝒢] {U : Ultrafilter ℕ} {R R' : ℕ → Type}
  [∀ n, CommRing (R n)] [∀ n, CommRing (R' n)]
abbrev DepthQuotientValues (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 σ) (M : ProfiniteCoefficientModule A P.Δ) (n i : ℕ) : Type := ((𝒳.F n).obj (ModuleCat.of A (M.q i).X)).V
structure LevelwiseSemilinearMaps (𝒳 : PrimeToPFunctor A Γ U R) (𝒳' : PrimeToPFunctor A' Γ U R') (ρ : ∀ n, R n →+* R' n) (P : HeckeMonoidDatum Γ 𝒢 σ) (M : ProfiniteCoefficientModule A P.Δ)
    (M' : ProfiniteCoefficientModule A' P.Δ) : Type where
  φ : ∀ n i, DepthQuotientValues 𝒳 P M n i →+ DepthQuotientValues 𝒳' P M' n i
  ψ : ∀ n i, DepthQuotientValues 𝒳' P M' n i →+ DepthQuotientValues 𝒳 P M n i
  φρ : ∀ n i γ v, φ n i (((𝒳.F n).obj (ModuleCat.of A (M.q i).X)).ρ γ v) = ((𝒳'.F n).obj (ModuleCat.of A' (M'.q i).X)).ρ γ (φ n i v)
  ψρ : ∀ n i γ v, ψ n i (((𝒳'.F n).obj (ModuleCat.of A' (M'.q i).X)).ρ γ v) = ((𝒳.F n).obj (ModuleCat.of A (M.q i).X)).ρ γ (ψ n i v)
  φs : ∀ n i (c : R n) v, φ n i (c • v) = ρ n c • φ n i v
  ψs : ∀ n i (c : R n) v, ψ n i (ρ n c • v) = c • ψ n i v
  φδ : ∀ n i (δ : P.Δ) v, φ n i (fm (𝒳.F n) ((M.q i).act δ) v) = fm (𝒳'.F n) ((M'.q i).act δ) (φ n i v)
  ψδ : ∀ n i (δ : P.Δ) v, ψ n i (fm (𝒳'.F n) ((M'.q i).act δ) v) = fm (𝒳.F n) ((M.q i).act δ) (ψ n i v)
  tr : ∀ i i' (h : i ≤ i'), ∀ᶠ n in (U : Filter ℕ), ∀ v, φ n i (fm (𝒳.F n) (quotientTransition M h).1 v) = fm (𝒳'.F n) (quotientTransition M' h).1 (φ n i' v)
  inv : ∀ i, ∀ᶠ n in (U : Filter ℕ), (∀ v, ψ n i (φ n i v) = v) ∧ ∀ v, φ n i (ψ n i v) = v
end
def TwLift : Prop := ∀ (A A' Γ 𝒢 σ Y : Type) [CommRing A] [CommRing A'] [Group Γ] [Group 𝒢] [MulAction Γ Y] (U : Ultrafilter ℕ)
  (R R' : ℕ → Type) [∀ n, CommRing (R n)] [∀ n, CommRing (R' n)] (𝒳 : PrimeToPFunctor A Γ U R) (𝒳' : PrimeToPFunctor A' Γ U R') (ρ : ∀ n, R n →+* R' n)
  (P : HeckeMonoidDatum Γ 𝒢 σ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (M : ProfiniteCoefficientModule A P.Δ) (M' : ProfiniteCoefficientModule A' P.Δ), LevelwiseSemilinearMaps 𝒳 𝒳' ρ P M M' →
  Nonempty (EvIso U (fun n => MvPolynomial.map (ρ n)) (𝒳.cy P 𝒜 ℬ M) (𝒳'.cy P 𝒜 ℬ M'))
def BaseChangeLevelwiseMaps : Prop := ForallPackage fun O A Γ F ℋ Z _ _ _ _ _ _ _ _ _ l q m h U Λ 𝒬 J η c Pk => ∀ (A' : Type) [CommRing A'] [Algebra O A']
  (J' : Ideal A') (f : A →ₐ[O] A') (Pk' : CochainPackage 𝒬 J' Γ Z (f ∘ η) c), J ≤ J'.comap f → ∀ ρ, 𝒬.IsCoeffBaseChange J J' (f : A →+* A') ρ →
    ∀ (𝒢 σ : Type) [Group 𝒢] (P : HeckeMonoidDatum Γ 𝒢 σ) (M : ProfiniteCoefficientModule A P.Δ) (M' : ProfiniteCoefficientModule A' P.Δ) (e : M.X ≃+ M'.X),
      IsTopologicallyNilpotentOn J' M' → (∀ x v, e (x • v) = f x • e v) → (∀ δ v, e (M.act δ v) = M'.act δ (e v)) → (∀ i v, v ∈ M.F i ↔ e v ∈ M'.F i) →
      Nonempty (LevelwiseSemilinearMaps Pk.𝒟 Pk'.𝒟 ρ P M M')
theorem asm (h₁ : TwLift) (h₂ : BaseChangeLevelwiseMaps) : BaseChangeTowerIso := by
  intro O A Γ F ℋ Z _ _ _ _ _ _ _ _ _ l q m h U Λ 𝒬 J η c Pk A' _ _ J' f Pk' hJ ρ hρ 𝒢 σ Y _ _ P 𝒜 ℬ M M' e hN he hδ hF
  obtain ⟨E⟩ := h₂ O A Γ F ℋ Z l q m h U Λ 𝒬 J η c Pk A' J' f Pk' hJ ρ hρ 𝒢 σ P M M' e hN he hδ hF
  exact h₁ _ _ _ _ _ _ U _ _ _ _ ρ P 𝒜 ℬ M M' E
end LevelwiseBaseChange
end Classicality
end
end
section

open ChangeOfWeight Filter

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace ConeKoszulIso
open CoeffBaseChangeDefs
section
variable {S S' : Type} [CommRing S] [CommRing S']

def shA {C : NonnegCochainComplex S} {C' : NonnegCochainComplex S'} (F : ∀ j, C.X j →+ C'.X j) : ∀ j, C.shX j →+ C'.shX j
  | 0 => 0
  | j + 1 => F j

def coA {C : NonnegCochainComplex S} {C' : NonnegCochainComplex S'} (φ : NonnegCochainMap C C) (φ' : NonnegCochainMap C' C') (F : ∀ j, C.X j →+ C'.X j) (j : ℕ) :
    (C.cone φ).X j →+ (C'.cone φ').X j :=
  AddMonoidHom.prodMap (F j) (shA F j)

theorem coneAddMap_apply {C : NonnegCochainComplex S} {C' : NonnegCochainComplex S'} (φ : NonnegCochainMap C C) (φ' : NonnegCochainMap C' C') (F : ∀ j, C.X j →+ C'.X j) (j : ℕ)
    (a : C.X j) (b : C.shX j) : coA φ φ' F j (a, b) = (F j a, shA F j b) := rfl

theorem coneAddMap_comm_d {C : NonnegCochainComplex S} {C' : NonnegCochainComplex S'} (φ : NonnegCochainMap C C) (φ' : NonnegCochainMap C' C') (F : ∀ j, C.X j →+ C'.X j)
    (hd : ∀ j v, F (j + 1) (C.d j v) = C'.d j (F j v)) (hφ : ∀ j v, F j (φ.f j v) = φ'.f j (F j v)) (j : ℕ) (v) :
    coA φ φ' F (j + 1) ((C.cone φ).d j v) = (C'.cone φ').d j (coA φ φ' F j v) := by
  obtain ⟨a, b⟩ := v
  refine Prod.ext (hd j a) ?_
  cases j with
  | zero =>
    show shA F 1 (C.shPhi φ 0 a + C.shD 0 b) = C'.shPhi φ' 0 (F 0 a) + C'.shD 0 (shA F 0 b)
    have h0 : C.shD 0 b = 0 := rfl
    have h1 : C'.shD 0 (shA F 0 b) = 0 := rfl
    rw [h0, h1, add_zero, add_zero]
    exact hφ 0 a
  | succ k =>
    show F (k + 1) (φ.f (k + 1) a + -(C.d k) b) = φ'.f (k + 1) (F (k + 1) a) + -(C'.d k) (F k b)
    rw [map_add, map_neg, hφ]
    exact congrArg (φ'.f (k + 1) (F (k + 1) a) + ·) (congrArg Neg.neg (hd k b))

theorem coneAddMap_smul {C : NonnegCochainComplex S} {C' : NonnegCochainComplex S'} (φ : NonnegCochainMap C C) (φ' : NonnegCochainMap C' C') (F : ∀ j, C.X j →+ C'.X j) (ρ : S →+* S')
    (hs : ∀ j (c : S) v, F j (c • v) = ρ c • F j v) (j : ℕ) (c : S) (v) :
    coA φ φ' F j (c • v) = ρ c • coA φ φ' F j v := by
  obtain ⟨a, b⟩ := v
  refine Prod.ext (hs j c a) ?_
  cases j with
  | zero => exact Subsingleton.elim (α := PUnit) _ _
  | succ k => exact hs k c b

theorem coneAddMap_leftInverse {C : NonnegCochainComplex S} {C' : NonnegCochainComplex S'} (φ : NonnegCochainMap C C) (φ' : NonnegCochainMap C' C') (F : ∀ j, C.X j →+ C'.X j)
    (G : ∀ j, C'.X j →+ C.X j) (h : ∀ j v, G j (F j v) = v) (j : ℕ) (v) :
    coA φ' φ G j (coA φ φ' F j v) = v := by
  obtain ⟨a, b⟩ := v
  refine Prod.ext (h j a) ?_
  cases j with
  | zero => exact Subsingleton.elim (α := PUnit) _ _
  | succ k => exact h k b

theorem coneAddMap_comm_coneMap {C₁ C₂ : NonnegCochainComplex S} {C₁' C₂' : NonnegCochainComplex S'} {φ₁ : NonnegCochainMap C₁ C₁} {φ₂ : NonnegCochainMap C₂ C₂} {φ₁' : NonnegCochainMap C₁' C₁'}
    {φ₂' : NonnegCochainMap C₂' C₂'} (t : NonnegCochainMap C₁ C₂) (ht : ∀ j v, t.f j (φ₁.f j v) = φ₂.f j (t.f j v))
    (t' : NonnegCochainMap C₁' C₂') (ht' : ∀ j v, t'.f j (φ₁'.f j v) = φ₂'.f j (t'.f j v))
    (F : ∀ j, C₂.X j →+ C₂'.X j) (F' : ∀ j, C₁.X j →+ C₁'.X j) (h : ∀ j v, F j (t.f j v) = t'.f j (F' j v)) (j : ℕ) (v) :
    coA φ₂ φ₂' F j ((NonnegCochainMap.coneMap t ht).f j v) = (NonnegCochainMap.coneMap t' ht').f j (coA φ₁ φ₁' F' j v) := by
  obtain ⟨a, b⟩ := v
  refine Prod.ext (h j a) ?_
  cases j with
  | zero => exact Subsingleton.elim (α := PUnit) _ _
  | succ k => exact h k b
theorem coneAddMap_map_smul {C : NonnegCochainComplex S} {C' : NonnegCochainComplex S'} (φ : NonnegCochainMap C C) (φ' : NonnegCochainMap C' C') (G : ∀ j, C'.X j →+ C.X j) (ρ : S →+* S')
    (hs : ∀ j (c : S) v, G j (ρ c • v) = c • G j v) (j : ℕ) (c : S) (v) :
    coA φ' φ G j (ρ c • v) = c • coA φ' φ G j v := by
  obtain ⟨a, b⟩ := v
  refine Prod.ext (hs j c a) ?_
  cases j with
  | zero => exact Subsingleton.elim (α := PUnit) _ _
  | succ k => exact hs k c b
end

section
variable {R R' : ℕ → Type} [∀ n, CommRing (R n)] [∀ n, CommRing (R' n)] {U : Ultrafilter ℕ} {ρ : ∀ n, R n →+* R' n}

theorem piRingHom_apply (b : ∀ n, R n) (n : ℕ) : piR ρ b n = ρ n (b n) := rfl

def coneIso {T : ComplexTower₂ R} {T' : ComplexTower₂ R'} (E : EvIso U ρ T T') (θ : ∀ n, R n) : EvIso U ρ (T.cone θ) (T'.cone (piR ρ θ)) where
  F n i j := coA (mulC _ (θ n)) (mulC _ (piR ρ θ n)) (E.F n i) j
  G n i j := coA (mulC _ (piR ρ θ n)) (mulC _ (θ n)) (E.G n i) j
  dF n i j v := coneAddMap_comm_d _ _ _ (E.dF n i) (fun j v => E.sF n i j (θ n) v) j v
  dG n i j v := coneAddMap_comm_d _ _ _ (E.dG n i) (fun j v => E.sG n i j (θ n) v) j v
  sF n i j c v := coneAddMap_smul _ _ _ (ρ n) (E.sF n i) j c v
  sG n i j c v := coneAddMap_map_smul _ _ _ (ρ n) (E.sG n i) j c v
  inv i := by
    filter_upwards [E.inv i] with n h
    intro j
    exact ⟨coneAddMap_leftInverse _ _ _ _ (fun j => (h j).1) j, coneAddMap_leftInverse _ _ _ _ (fun j => (h j).2) j⟩
  tF i i' h := by
    filter_upwards [E.tF i i' h] with n hn
    intro j v
    exact coneAddMap_comm_coneMap _ (fun j v => by simp [mulC]) _ (fun j v => by simp [mulC]) _ _ hn j v

def kosIso {T : ComplexTower₂ R} {T' : ComplexTower₂ R'} (E : EvIso U ρ T T') : ∀ l : List (∀ n, R n), EvIso U ρ (T.kos l) (T'.kos (l.map (piR ρ)))
  | [] => E
  | θ :: l => coneIso (kosIso E l) θ
end
end ConeKoszulIso
end Classicality
end
end
section

open ChangeOfWeight Filter

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace CohomologyAdditiveIso
section
variable {S S' : Type} [CommRing S] [CommRing S']

def zA {C : NonnegCochainComplex S} {C' : NonnegCochainComplex S'} (F : ∀ j, C.X j →+ C'.X j) (hd : ∀ j v, F (j + 1) (C.d j v) = C'.d j (F j v)) (j : ℕ) :
    LinearMap.ker (C.d j) →+ LinearMap.ker (C'.d j) where
  toFun v := ⟨F j v.1, by
    have h := v.2
    rw [LinearMap.mem_ker] at h ⊢
    rw [← hd, h, map_zero]⟩
  map_zero' := Subtype.ext (map_zero (F j))
  map_add' v w := Subtype.ext (map_add (F j) v.1 w.1)

def hA {C : NonnegCochainComplex S} {C' : NonnegCochainComplex S'} (F : ∀ j, C.X j →+ C'.X j) (hd : ∀ j v, F (j + 1) (C.d j v) = C'.d j (F j v)) (j : ℕ) :
    ComplexCohomology C j →+ ComplexCohomology C' j :=
  QuotientAddGroup.map ((C.B j).submoduleOf (LinearMap.ker (C.d j))).toAddSubgroup
    ((C'.B j).submoduleOf (LinearMap.ker (C'.d j))).toAddSubgroup (zA F hd j) (by
    intro x hx
    change (x : C.X j) ∈ C.B j at hx
    change F j x.1 ∈ C'.B j
    cases j with
    | zero =>
      simp only [NonnegCochainComplex.B, Submodule.mem_bot] at hx ⊢
      rw [hx, map_zero]
    | succ j =>
      simp only [NonnegCochainComplex.B, LinearMap.mem_range] at hx ⊢
      obtain ⟨y, hy⟩ := hx
      exact ⟨F j y, by rw [← hd, hy]⟩)

theorem cohomologyAddMap_mk {C : NonnegCochainComplex S} {C' : NonnegCochainComplex S'} (F : ∀ j, C.X j →+ C'.X j) (hd : ∀ j v, F (j + 1) (C.d j v) = C'.d j (F j v))
    (j : ℕ) (v : LinearMap.ker (C.d j)) :
    hA F hd j (Submodule.Quotient.mk v : ComplexCohomology C j) = (Submodule.Quotient.mk (zA F hd j v) : ComplexCohomology C' j) := rfl

theorem hA_smul {C : NonnegCochainComplex S} {C' : NonnegCochainComplex S'} (F : ∀ j, C.X j →+ C'.X j) (hd : ∀ j v, F (j + 1) (C.d j v) = C'.d j (F j v))
    (ρ : S →+* S') (hs : ∀ j (c : S) v, F j (c • v) = ρ c • F j v) (j : ℕ) (c : S) (x : ComplexCohomology C j) :
    hA F hd j (c • x) = ρ c • hA F hd j x := by
  induction x using Submodule.Quotient.induction_on with
  | H v =>
    change hA F hd j (Submodule.Quotient.mk (c • v) : ComplexCohomology C j) = (Submodule.Quotient.mk (ρ c • zA F hd j v) : ComplexCohomology C' j)
    rw [cohomologyAddMap_mk]
    exact congrArg Submodule.Quotient.mk (Subtype.ext (hs j c v.1))

theorem hA_map_smul {C : NonnegCochainComplex S} {C' : NonnegCochainComplex S'} (G : ∀ j, C'.X j →+ C.X j) (hd : ∀ j v, G (j + 1) (C'.d j v) = C.d j (G j v))
    (ρ : S →+* S') (hs : ∀ j (c : S) v, G j (ρ c • v) = c • G j v) (j : ℕ) (c : S) (x : ComplexCohomology C' j) :
    hA G hd j (ρ c • x) = c • hA G hd j x := by
  induction x using Submodule.Quotient.induction_on with
  | H v =>
    change hA G hd j (Submodule.Quotient.mk (ρ c • v) : ComplexCohomology C' j) = (Submodule.Quotient.mk (c • zA G hd j v) : ComplexCohomology C j)
    rw [cohomologyAddMap_mk]
    exact congrArg Submodule.Quotient.mk (Subtype.ext (hs j c v.1))

theorem hA_hA_of_leftInverse {C : NonnegCochainComplex S} {C' : NonnegCochainComplex S'} (F : ∀ j, C.X j →+ C'.X j) (hd : ∀ j v, F (j + 1) (C.d j v) = C'.d j (F j v))
    (G : ∀ j, C'.X j →+ C.X j) (hd' : ∀ j v, G (j + 1) (C'.d j v) = C.d j (G j v)) (j : ℕ)
    (h : ∀ v, G j (F j v) = v) (x : ComplexCohomology C j) : hA G hd' j (hA F hd j x) = x := by
  induction x using Submodule.Quotient.induction_on with
  | H v =>
    rw [cohomologyAddMap_mk, cohomologyAddMap_mk]
    exact congrArg Submodule.Quotient.mk (Subtype.ext (h v.1))

theorem hA_hm_comm {C₁ C₂ : NonnegCochainComplex S} {C₁' C₂' : NonnegCochainComplex S'} (t : NonnegCochainMap C₁ C₂) (t' : NonnegCochainMap C₁' C₂')
    (F : ∀ j, C₂.X j →+ C₂'.X j) (hd : ∀ j v, F (j + 1) (C₂.d j v) = C₂'.d j (F j v))
    (F' : ∀ j, C₁.X j →+ C₁'.X j) (hd' : ∀ j v, F' (j + 1) (C₁.d j v) = C₁'.d j (F' j v)) (j : ℕ)
    (h : ∀ v, F j (t.f j v) = t'.f j (F' j v)) (x : ComplexCohomology C₁ j) : hA F hd j (hm t j x) = hm t' j (hA F' hd' j x) := by
  induction x using Submodule.Quotient.induction_on with
  | H v =>
    rw [cohomologyAddMap_mk]
    exact congrArg Submodule.Quotient.mk (Subtype.ext (h v.1))
end
end CohomologyAdditiveIso
end Classicality
end
end
section

open ChangeOfWeight Filter

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace UltraproductTowerIso
open CoeffBaseChangeDefs CohomologyAdditiveIso ConeKoszulIso
section
variable {R R' : ℕ → Type} [∀ n, CommRing (R n)] [∀ n, CommRing (R' n)] {U : Ultrafilter ℕ}
  {X Y : ℕ → Type} [∀ n, AddCommGroup (X n)] [∀ n, Module (R n) (X n)] [∀ n, AddCommGroup (Y n)] [∀ n, Module (R' n) (Y n)]

def upA (U : Ultrafilter ℕ) (g : ∀ n, X n →+ Y n) : UPr U R X →+ UPr U R' Y :=
  QuotientAddGroup.map (UPz U R X).toAddSubgroup (UPz U R' Y).toAddSubgroup
    (AddMonoidHom.pi fun n => (g n).comp (Pi.evalAddMonoidHom X n)) (by
    intro x hx
    change ∀ᶠ n in (U : Filter ℕ), x n = 0 at hx
    change ∀ᶠ n in (U : Filter ℕ), g n (x n) = 0
    filter_upwards [hx] with n h
    rw [h, map_zero])

theorem ultraproductAddMap_mk (g : ∀ n, X n →+ Y n) (x : ∀ n, X n) :
    upA (R := R) (R' := R') U g (Submodule.Quotient.mk x : UPr U R X) = (Submodule.Quotient.mk (fun n => g n (x n)) : UPr U R' Y) := rfl

theorem ultraproductAddMap_smul (ρ : ∀ n, R n →+* R' n) (g : ∀ n, X n →+ Y n) (hs : ∀ n (c : R n) v, g n (c • v) = ρ n c • g n v)
    (b : ∀ n, R n) (y : UPr U R X) : upA (R := R) (R' := R') U g (b • y) = piR ρ b • upA (R := R) (R' := R') U g y := by
  induction y using Submodule.Quotient.induction_on with
  | H x =>
    change (Submodule.Quotient.mk (fun n => g n (b n • x n)) : UPr U R' Y) =
      Submodule.Quotient.mk (piR ρ b • fun n => g n (x n))
    exact congrArg Submodule.Quotient.mk (funext fun n => hs n (b n) (x n))

theorem ultraproductAddMap_map_smul (ρ : ∀ n, R n →+* R' n) (g : ∀ n, Y n →+ X n) (hs : ∀ n (c : R n) v, g n (ρ n c • v) = c • g n v)
    (b : ∀ n, R n) (y : UPr U R' Y) : upA (R := R') (R' := R) U g (piR ρ b • y) = b • upA (R := R') (R' := R) U g y := by
  induction y using Submodule.Quotient.induction_on with
  | H x =>
    change (Submodule.Quotient.mk (fun n => g n (ρ n (b n) • x n)) : UPr U R X) =
      Submodule.Quotient.mk (b • fun n => g n (x n))
    exact congrArg Submodule.Quotient.mk (funext fun n => hs n (b n) (x n))

theorem ultraproductAddMap_leftInverse (g : ∀ n, X n →+ Y n) (g' : ∀ n, Y n →+ X n) (h : ∀ᶠ n in (U : Filter ℕ), ∀ v, g' n (g n v) = v)
    (y : UPr U R X) : upA (R := R') (R' := R) U g' (upA (R := R) (R' := R') U g y) = y := by
  induction y using Submodule.Quotient.induction_on with
  | H x =>
    rw [ultraproductAddMap_mk, ultraproductAddMap_mk]
    refine (Submodule.Quotient.eq _).2 ?_
    change ∀ᶠ n in (U : Filter ℕ), g' n (g n (x n)) - x n = 0
    filter_upwards [h] with n hn
    rw [hn, sub_self]
end

section
variable {R R' : ℕ → Type} [∀ n, CommRing (R n)] [∀ n, CommRing (R' n)] {U : Ultrafilter ℕ} {ρ : ∀ n, R n →+* R' n}
  {T : ComplexTower₂ R} {T' : ComplexTower₂ R'}

theorem ultraproductAddMap_comm_cohomologyMap {T₁ : ComplexTower₂ R} {T₂ : ComplexTower₂ R'} {i i' j : ℕ} (t : ∀ n, NonnegCochainMap (T₁.X n i') (T₁.X n i))
    (t' : ∀ n, NonnegCochainMap (T₂.X n i') (T₂.X n i)) (g₁ : ∀ n, ComplexCohomology (T₁.X n i') j →+ ComplexCohomology (T₂.X n i') j)
    (g₂ : ∀ n, ComplexCohomology (T₁.X n i) j →+ ComplexCohomology (T₂.X n i) j) (h : ∀ᶠ n in (U : Filter ℕ), ∀ v, g₂ n (hm (t n) j v) = hm (t' n) j (g₁ n v))
    (y : T₁.UltraproductCohomology₂ U j i') : upA (R := R) (R' := R') U g₂ (upH U t j y) = upH U t' j (upA (R := R) (R' := R') U g₁ y) := by
  induction y using Submodule.Quotient.induction_on with
  | H x =>
    change (Submodule.Quotient.mk (fun n => g₂ n (hm (t n) j (x n))) : T₂.UltraproductCohomology₂ U j i) =
      Submodule.Quotient.mk (fun n => hm (t' n) j (g₁ n (x n)))
    refine (Submodule.Quotient.eq _).2 ?_
    change ∀ᶠ n in (U : Filter ℕ), g₂ n (hm (t n) j (x n)) - hm (t' n) j (g₁ n (x n)) = 0
    filter_upwards [h] with n hn
    rw [hn, sub_self]

def eF (E : EvIso U ρ T T') (n i j : ℕ) : ComplexCohomology (T.X n i) j →+ ComplexCohomology (T'.X n i) j := hA (E.F n i) (E.dF n i) j
def eG (E : EvIso U ρ T T') (n i j : ℕ) : ComplexCohomology (T'.X n i) j →+ ComplexCohomology (T.X n i) j := hA (E.G n i) (E.dG n i) j

theorem gTr (E : EvIso U ρ T T') {i i' : ℕ} (h : i ≤ i') :
    ∀ᶠ n in (U : Filter ℕ), ∀ j w, E.G n i j ((T'.tr n h).f j w) = (T.tr n h).f j (E.G n i' j w) := by
  filter_upwards [E.inv i, E.inv i', E.tF i i' h] with n h1 h2 h3 j w
  calc E.G n i j ((T'.tr n h).f j w) = E.G n i j ((T'.tr n h).f j (E.F n i' j (E.G n i' j w))) := by rw [(h2 j).2 w]
    _ = E.G n i j (E.F n i j ((T.tr n h).f j (E.G n i' j w))) := by rw [h3 j]
    _ = _ := (h1 j).1 _

theorem eventually_forward_comm_transition (E : EvIso U ρ T T') (j : ℕ) {i i' : ℕ} (h : i ≤ i') :
    ∀ᶠ n in (U : Filter ℕ), ∀ v, eF E n i j (hm (T.tr n h) j v) = hm (T'.tr n h) j (eF E n i' j v) := by
  filter_upwards [E.tF i i' h] with n hn v
  exact hA_hm_comm _ _ _ _ _ _ j (hn j) v

theorem eventually_backward_comm_transition (E : EvIso U ρ T T') (j : ℕ) {i i' : ℕ} (h : i ≤ i') :
    ∀ᶠ n in (U : Filter ℕ), ∀ v, eG E n i j (hm (T'.tr n h) j v) = hm (T.tr n h) j (eG E n i' j v) := by
  filter_upwards [gTr E h] with n hn v
  exact hA_hm_comm _ _ _ _ _ _ j (hn j) v

def limitCohomologyEquiv (E : EvIso U ρ T T') (j : ℕ) : T.L U j ≃+ T'.L U j where
  toFun x := ⟨fun i => upA (R := R) (R' := R') U (fun n => eF E n i j) (x.1 i), fun i i' h =>
    (ultraproductAddMap_comm_cohomologyMap _ _ _ _ (eventually_forward_comm_transition E j h) (x.1 i')).symm.trans (congrArg _ (x.2 i i' h))⟩
  invFun x := ⟨fun i => upA (R := R') (R' := R) U (fun n => eG E n i j) (x.1 i), fun i i' h =>
    (ultraproductAddMap_comm_cohomologyMap _ _ _ _ (eventually_backward_comm_transition E j h) (x.1 i')).symm.trans (congrArg _ (x.2 i i' h))⟩
  left_inv x := Subtype.ext (funext fun i => ultraproductAddMap_leftInverse _ _ (by
    filter_upwards [E.inv i] with n hn v
    exact hA_hA_of_leftInverse _ _ _ _ j (hn j).1 v) (x.1 i))
  right_inv x := Subtype.ext (funext fun i => ultraproductAddMap_leftInverse _ _ (by
    filter_upwards [E.inv i] with n hn v
    exact hA_hA_of_leftInverse _ _ _ _ j (hn j).2 v) (x.1 i))
  map_add' x y := Subtype.ext (funext fun i => map_add _ _ _)

theorem lEq_s (E : EvIso U ρ T T') (j : ℕ) (b : ∀ n, R n) (x : T.L U j) : limitCohomologyEquiv E j (b • x) = piR ρ b • limitCohomologyEquiv E j x :=
  Subtype.ext (funext fun i => ultraproductAddMap_smul ρ _ (fun n c v => hA_smul _ _ (ρ n) (E.sF n i) j c v) b (x.1 i))

theorem kills_iff_of_eventualIso (E : EvIso U ρ T T') (j : ℕ) (b : ∀ n, R n) : T.KillsCohomology₂ U j b ↔ T'.KillsCohomology₂ U j (piR ρ b) := by
  constructor
  · intro hb i
    filter_upwards [hb i, E.inv i] with n h1 h2 y
    rw [← hA_hA_of_leftInverse (E.G n i) (E.dG n i) (E.F n i) (E.dF n i) j (h2 j).2 y, piRingHom_apply,
      ← hA_smul _ _ (ρ n) (E.sF n i) j, h1, map_zero]
  · intro hb i
    filter_upwards [hb i, E.inv i] with n h1 h2 x
    rw [← hA_hA_of_leftInverse (E.F n i) (E.dF n i) (E.G n i) (E.dG n i) j (h2 j).1 (b n • x),
      hA_smul _ _ (ρ n) (E.sF n i) j, ← piRingHom_apply (ρ := ρ), h1, map_zero]
end

theorem twIsoK : CoeffBaseChangeDefs.TwIsoK := fun R R' _ _ U ρ T T' E θ j =>
  ⟨fun b => kills_iff_of_eventualIso (ConeKoszulIso.kosIso E θ) j b, limitCohomologyEquiv (ConeKoszulIso.kosIso E θ) j, lEq_s (ConeKoszulIso.kosIso E θ) j⟩
end UltraproductTowerIso
end Classicality
end
end
section

open ChangeOfWeight MvPolynomial
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace OrbitSumCoeffChange
variable {T T' : Type} [CommRing T] [CommRing T'] {q m M : ℕ}

def exponentMonomial (p : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex q m) M) (c : T) : LevelLaurentRing T q m M := AddMonoidAlgebra.single p c

def mapCoeffLaurent (g : T →+* T') : LevelLaurentRing T q m M →+* LevelLaurentRing T' q m M := AddMonoidAlgebra.mapRingHom _ g

theorem mapCoeffLaurent_single (g : T →+* T') (p : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex q m) M) (c : T) :
    mapCoeffLaurent g (exponentMonomial p c) = exponentMonomial p (g c) :=
  AddMonoidAlgebra.mapRingHom_single _ _ _

theorem mapCoeffLaurent_coeff (g : T →+* T') (x : LevelLaurentRing T q m M) (p : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex q m) M) :
    (show AddMonoidAlgebra T' _ from mapCoeffLaurent g x).coeff p = g ((show AddMonoidAlgebra T _ from x).coeff p) :=
  AddMonoidAlgebra.coeff_mapRingHom _ _ _

theorem mapCoeffLaurent_smul (g : T →+* T') (w : NormFunctor.WQ q m) (x : LevelLaurentRing T q m M) : mapCoeffLaurent g (w • x) = w • mapCoeffLaurent g x := by
  have key : (mapCoeffLaurent g).toAddMonoidHom.comp (DistribSMul.toAddMonoidHom (LevelLaurentRing T q m M) w) =
      (DistribSMul.toAddMonoidHom (LevelLaurentRing T' q m M) w).comp (mapCoeffLaurent g).toAddMonoidHom := by
    apply AddMonoidAlgebra.addMonoidHom_ext
    intro p c
    show mapCoeffLaurent g (w • exponentMonomial p c) = w • mapCoeffLaurent g (exponentMonomial p c)
    unfold exponentMonomial
    erw [NormFunctor.DiamondLaurentRing.smul_single, mapCoeffLaurent_single, mapCoeffLaurent_single, NormFunctor.DiamondLaurentRing.smul_single]; rfl
  exact DFunLike.congr_fun key x

theorem mapCoeffLaurent_alg (g : T →+* T') (c : T) :
    mapCoeffLaurent (q := q) (m := m) (M := M) g (algebraMap T _ c) = algebraMap T' _ (g c) :=
  mapCoeffLaurent_single g 0 c

theorem mapCoeffLaurent_unit (g : T →+* T') (p : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex q m) M) :
    mapCoeffLaurent g (exponentMonomial (q := q) (m := m) (M := M) p 1) = exponentMonomial p 1 := by
  rw [mapCoeffLaurent_single, map_one]

def mapCoeffInvariants (g : T →+* T') : InvariantRing (LevelLaurentRing T q m M) (NormFunctor.WQ q m) →+* InvariantRing (LevelLaurentRing T' q m M) (NormFunctor.WQ q m) :=
  ((mapCoeffLaurent g).comp (InvariantRing.val _ _)).codRestrict (FixedPoints.subring _ (NormFunctor.WQ q m)) fun x w => by
    show w • mapCoeffLaurent g x.1 = mapCoeffLaurent g x.1
    rw [← mapCoeffLaurent_smul]; congr 1; exact x.2 w

theorem mapCoeffInvariants_val (g : T →+* T') (x : InvariantRing (LevelLaurentRing T q m M) (NormFunctor.WQ q m)) : InvariantRing.val _ _ (mapCoeffInvariants g x) = mapCoeffLaurent g (InvariantRing.val _ _ x) := rfl


def laurentCoeff (x : LevelLaurentRing T q m M) : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex q m) M →₀ T := (show AddMonoidAlgebra T _ from x).coeff

theorem ext_laurentCoeff {x y : LevelLaurentRing T q m M} (h : ∀ p, laurentCoeff x p = laurentCoeff y p) : x = y :=
  AddMonoidAlgebra.ext (Finsupp.ext h)

theorem laurentCoeff_smul (w : NormFunctor.WQ q m) (x : LevelLaurentRing T q m M) (p) : laurentCoeff (w • x) p = laurentCoeff x ((NormFunctor.DiamondLaurentRing.exponentPermEquiv (NormFunctor.WQ q m) w).symm p) :=
  AddMonoidAlgebra.coeff_domCongr _ _ _

theorem laurentCoeff_mapCoeffLaurent (g : T →+* T') (x : LevelLaurentRing T q m M) (p) : laurentCoeff (mapCoeffLaurent g x) p = g (laurentCoeff x p) := mapCoeffLaurent_coeff g x p

theorem laurentCoeff_exponentMonomial (p p' : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex q m) M) (c : T) : laurentCoeff (exponentMonomial p c) p' = if p = p' then c else 0 := by
  simp only [laurentCoeff, exponentMonomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

theorem laurentCoeff_add₂ (x y : LevelLaurentRing T q m M) (p) : laurentCoeff (x + y) p = laurentCoeff x p + laurentCoeff y p := rfl
theorem laurentCoeff_sub₂ (x y : LevelLaurentRing T q m M) (p) : laurentCoeff (x - y) p = laurentCoeff x p - laurentCoeff y p := rfl

theorem laurentCoeff_perm_of_invariant (x : InvariantRing (LevelLaurentRing T q m M) (NormFunctor.WQ q m)) (w : NormFunctor.WQ q m) (p) :
    laurentCoeff (InvariantRing.val _ _ x) (NormFunctor.DiamondLaurentRing.exponentPermEquiv (NormFunctor.WQ q m) w p) = laurentCoeff (InvariantRing.val _ _ x) p := by
  have h := laurentCoeff_smul w (InvariantRing.val _ _ x) (NormFunctor.DiamondLaurentRing.exponentPermEquiv (NormFunctor.WQ q m) w p)
  rw [AddEquiv.symm_apply_apply] at h
  rw [← h]; exact congrArg (fun v => laurentCoeff v (NormFunctor.DiamondLaurentRing.exponentPermEquiv (NormFunctor.WQ q m) w p)) (x.2 w).symm

theorem mapCoeffInvariants_surj (g : T →+* T') (hg : Function.Surjective g) : Function.Surjective (mapCoeffInvariants (q := q) (m := m) (M := M) g) := by
  intro y
  let s : T' → T := fun c => if c = 0 then 0 else Function.surjInv hg c
  have hs0 : s 0 = 0 := by simp [s]
  have hgs : ∀ c, g (s c) = c := fun c => by
    by_cases h : c = 0
    · simp [s, h]
    · simp only [s, h, if_false]; exact Function.surjInv_eq hg c
  let x : LevelLaurentRing T q m M := AddMonoidAlgebra.ofCoeff (Finsupp.mapRange s hs0 (laurentCoeff (InvariantRing.val _ _ y)))
  have hx : ∀ p, laurentCoeff x p = s (laurentCoeff (InvariantRing.val _ _ y) p) := fun p => Finsupp.mapRange_apply (hf := hs0)
  have hinv : ∀ w : NormFunctor.WQ q m, w • x = x := fun w => ext_laurentCoeff fun p => by
    rw [laurentCoeff_smul, hx, hx, ← laurentCoeff_perm_of_invariant y w, AddEquiv.apply_symm_apply]
  refine ⟨⟨x, hinv⟩, Subtype.ext (ext_laurentCoeff fun p => ?_)⟩
  show laurentCoeff (mapCoeffLaurent g x) p = _
  rw [laurentCoeff_mapCoeffLaurent, hx, hgs]; rfl


def exponentPerm (w : NormFunctor.WQ q m) : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex q m) M ≃+ NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex q m) M := NormFunctor.DiamondLaurentRing.exponentPermEquiv (NormFunctor.WQ q m) w

theorem exponentPerm_mul (w v : NormFunctor.WQ q m) (p : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex q m) M) : exponentPerm (w * v) p = exponentPerm w (exponentPerm v p) := by
  ext y <;> simp [exponentPerm, NormFunctor.DiamondLaurentRing.exponentPermEquiv, mul_smul]

theorem exponentPerm_one (p : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex q m) M) : exponentPerm 1 p = p := by
  ext y <;> simp [exponentPerm, NormFunctor.DiamondLaurentRing.exponentPermEquiv]

def exponentOrbit (p : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex q m) M) : Finset (NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex q m) M) := Finset.univ.image fun w => exponentPerm w p

theorem mem_exponentOrbit {p p' : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex q m) M} : p' ∈ exponentOrbit p ↔ ∃ w, exponentPerm w p = p' := by
  simp [exponentOrbit]

theorem symm_mem_exponentOrbit_iff (w : NormFunctor.WQ q m) (p p' : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex q m) M) :
    (NormFunctor.DiamondLaurentRing.exponentPermEquiv (NormFunctor.WQ q m) w).symm p' ∈ exponentOrbit p ↔ p' ∈ exponentOrbit p := by
  rw [mem_exponentOrbit, mem_exponentOrbit]
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨w * v, ?_⟩
    rw [exponentPerm_mul, hv]; exact AddEquiv.apply_symm_apply _ _
  · rintro ⟨u, hu⟩
    refine ⟨w⁻¹ * u, ?_⟩
    rw [← hu, ← AddEquiv.symm_apply_apply (NormFunctor.DiamondLaurentRing.exponentPermEquiv (NormFunctor.WQ q m) w) (exponentPerm (w⁻¹ * u) p)]
    congr 1
    show exponentPerm w (exponentPerm (w⁻¹ * u) p) = exponentPerm u p
    rw [← exponentPerm_mul, mul_inv_cancel_left]

def orbitSumLaurent (p : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex q m) M) (t : T) : LevelLaurentRing T q m M := ∑ p' ∈ exponentOrbit p, exponentMonomial p' t

theorem laurentCoeff_sum (s : Finset (NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex q m) M)) (f : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex q m) M → LevelLaurentRing T q m M) (p) :
    laurentCoeff (∑ i ∈ s, f i) p = ∑ i ∈ s, laurentCoeff (f i) p := by
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, laurentCoeff_add₂, ih]

theorem laurentCoeff_orbitSumLaurent (p p'' : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex q m) M) (t : T) : laurentCoeff (orbitSumLaurent p t) p'' = if p'' ∈ exponentOrbit p then t else 0 := by
  rw [orbitSumLaurent, laurentCoeff_sum]
  simp only [laurentCoeff_exponentMonomial]
  exact Finset.sum_ite_eq' _ _ _

theorem orbitSumLaurent_inv (p : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex q m) M) (t : T) (w : NormFunctor.WQ q m) : w • orbitSumLaurent (M := M) p t = orbitSumLaurent p t :=
  ext_laurentCoeff fun p'' => by rw [laurentCoeff_smul, laurentCoeff_orbitSumLaurent, laurentCoeff_orbitSumLaurent]; simp only [symm_mem_exponentOrbit_iff]

def orbitSumInvariant (p : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex q m) M) (t : T) : InvariantRing (LevelLaurentRing T q m M) (NormFunctor.WQ q m) := ⟨orbitSumLaurent p t, fun w => orbitSumLaurent_inv p t w⟩

theorem orbitSumInvariant_add (p : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex q m) M) (a b : T) : orbitSumInvariant p (a + b) = orbitSumInvariant p a + orbitSumInvariant p b :=
  Subtype.ext (ext_laurentCoeff fun p'' => by
    show laurentCoeff (orbitSumLaurent p (a + b)) p'' = laurentCoeff (orbitSumLaurent p a + orbitSumLaurent p b) p''
    rw [laurentCoeff_add₂, laurentCoeff_orbitSumLaurent, laurentCoeff_orbitSumLaurent, laurentCoeff_orbitSumLaurent]; split_ifs <;> simp)

theorem orbitSumInvariant_zero (p : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex q m) M) : orbitSumInvariant p (0 : T) = 0 :=
  Subtype.ext (ext_laurentCoeff fun p'' => by
    show laurentCoeff (orbitSumLaurent p (0 : T)) p'' = laurentCoeff 0 p''
    rw [laurentCoeff_orbitSumLaurent]; split_ifs <;> rfl)

theorem algebraMap_mul_exponentMonomial (c r : T) (p : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex q m) M) : algebraMap T (LevelLaurentRing T q m M) c * exponentMonomial p r = exponentMonomial p (c * r) := by
  have h : (AddMonoidAlgebra.single 0 c * AddMonoidAlgebra.single p r : AddMonoidAlgebra T (NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex q m) M)) =
      AddMonoidAlgebra.single p (c * r) := by
    rw [AddMonoidAlgebra.single_mul_single, zero_add]
  exact h

theorem orbitSumLaurent_mul (p : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex q m) M) (c r : T) : orbitSumLaurent (M := M) p (c * r) = algebraMap T _ c * orbitSumLaurent p r := by
  rw [orbitSumLaurent, orbitSumLaurent, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p' _ => (algebraMap_mul_exponentMonomial c r p').symm

end OrbitSumCoeffChange
end Classicality
end
end
section

open ChangeOfWeight MvPolynomial IsDedekindDomain NumberField
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace CoeffRingBaseChange
open OrbitSumCoeffChange
variable {F : Type} [Field F] [NumberField F] {l q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {m : ℕ} {ℋ : Type} [Group ℋ]
  (𝒬 : GlobalLevelData Λ m ℋ) {A A' : Type} [CommRing A] [CommRing A'] {J : Ideal A} {J' : Ideal A'} (f : A →+* A')

theorem pow_le_comap_pow (hJ : J ≤ J'.comap f) (k : ℕ) : J ^ k ≤ (J' ^ k).comap f :=
  (Ideal.pow_right_mono hJ k).trans (Ideal.le_comap_pow f k)

def idealPowQuotientMap (hJ : J ≤ J'.comap f) (n : ℕ) : A ⧸ J ^ Λ.κ n →+* A' ⧸ J' ^ Λ.κ n := Ideal.quotientMap _ f (pow_le_comap_pow f hJ _)
def polM (hJ : J ≤ J'.comap f) (n : ℕ) : 𝒬.T J n →+* 𝒬.T J' n := MvPolynomial.map (idealPowQuotientMap (Λ := Λ) f hJ n)
def levelRingMap (hJ : J ≤ J'.comap f) (n : ℕ) : 𝒬.R J n →+* 𝒬.R J' n := mapCoeffLaurent (polM 𝒬 f hJ n)
def levelInvariantsMap (hJ : J ≤ J'.comap f) (n : ℕ) : 𝒬.WeylInvariantLevelRing J n →+* 𝒬.WeylInvariantLevelRing J' n := mapCoeffInvariants (polM 𝒬 f hJ n)

theorem levelRingMap_scalar (hJ : J ≤ J'.comap f) (n : ℕ) (a : A) : levelRingMap 𝒬 f hJ n (𝒬.o J n a) = 𝒬.o J' n (f a) := by
  simp only [GlobalLevelData.o, RingHom.comp_apply, levelRingMap]
  rw [mapCoeffLaurent_alg, polM, MvPolynomial.map_C, idealPowQuotientMap, Ideal.quotientMap_mk]

theorem levelRingMap_op (hJ : J ≤ J'.comap f) (n : ℕ) (i : 𝒬.I n) : levelRingMap 𝒬 f hJ n (𝒬.op J n i) = 𝒬.op J' n i := by
  simp only [GlobalLevelData.op, levelRingMap]
  rw [mapCoeffLaurent_alg, polM, MvPolynomial.map_X]

theorem levelRingMap_delta (hJ : J ≤ J'.comap f) (n : ℕ) (z : PlaceRankIndex q m) :
    levelRingMap 𝒬 f hJ n (𝒬.δ J n z) = 𝒬.δ J' n z := mapCoeffLaurent_unit _ _

theorem levelRingMap_t (hJ : J ≤ J'.comap f) (n : ℕ) (z : PlaceRankIndex q m) :
    levelRingMap 𝒬 f hJ n (𝒬.t J n z) = 𝒬.t J' n z := mapCoeffLaurent_unit _ _

theorem isCoeffBaseChange_rhoM (hJ : J ≤ J'.comap f) : 𝒬.IsCoeffBaseChange J J' f (levelInvariantsMap 𝒬 f hJ) := fun n =>
  ⟨levelRingMap 𝒬 f hJ n, fun x => rfl, levelRingMap_scalar 𝒬 f hJ n, levelRingMap_op 𝒬 f hJ n, fun z => ⟨levelRingMap_delta 𝒬 f hJ n z, levelRingMap_t 𝒬 f hJ n z⟩⟩

open OrbitSumCoeffChange
section
variable {T : Type} [CommRing T] {q m M : ℕ} {A : Type} [CommRing A]

theorem orbitSumInvariant_mem (aT : A →+* T) (sW : A →+* InvariantRing (LevelLaurentRing T q m M) (NormFunctor.WQ q m))
    (hs : ∀ a, InvariantRing.val _ _ (sW a) = algebraMap T _ (aT a)) (K : Ideal A) (p : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex q m) M) (t : T)
    (ht : t ∈ K.map aT) : ∀ r, orbitSumInvariant p (r * t) ∈ K.map sW := by
  unfold Ideal.map at ht
  induction ht using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, hk, rfl⟩ := hx
    intro r
    have : orbitSumInvariant p (r * aT k) = sW k * orbitSumInvariant p r := Subtype.ext (by
      show orbitSumLaurent p (r * aT k) = InvariantRing.val _ _ (sW k) * orbitSumLaurent p r
      rw [hs, mul_comm r, orbitSumLaurent_mul])
    rw [this]; exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hk)
  | zero => intro r; rw [mul_zero, orbitSumInvariant_zero]; exact Ideal.zero_mem _
  | add x y _ _ hx hy => intro r; rw [mul_add, orbitSumInvariant_add]; exact Ideal.add_mem _ (hx r) (hy r)
  | smul a x _ hx => intro r; rw [smul_eq_mul, ← mul_assoc]; exact hx (r * a)

theorem zero_of_supp (x : InvariantRing (LevelLaurentRing T q m M) (NormFunctor.WQ q m)) (h : (laurentCoeff (InvariantRing.val _ _ x)).support = ∅) : x = 0 :=
  Subtype.ext (ext_laurentCoeff fun p => by
    show laurentCoeff (InvariantRing.val _ _ x) p = laurentCoeff 0 p
    rw [Finsupp.support_eq_empty.mp h]; rfl)

theorem ker_mem (aT : A →+* T) (sW : A →+* InvariantRing (LevelLaurentRing T q m M) (NormFunctor.WQ q m))
    (hs : ∀ a, InvariantRing.val _ _ (sW a) = algebraMap T _ (aT a)) (K : Ideal A) : ∀ (N : ℕ) (x : InvariantRing (LevelLaurentRing T q m M) (NormFunctor.WQ q m)),
    (laurentCoeff (InvariantRing.val _ _ x)).support.card ≤ N → (∀ p, laurentCoeff (InvariantRing.val _ _ x) p ∈ K.map aT) → x ∈ K.map sW := by
  intro N
  induction N with
  | zero =>
    intro x hc _
    rw [zero_of_supp x (Finset.card_eq_zero.mp (Nat.le_zero.mp hc))]; exact Ideal.zero_mem _
  | succ N ih =>
    intro x hc hx
    by_cases he : (laurentCoeff (InvariantRing.val _ _ x)).support = ∅
    · rw [zero_of_supp x he]; exact Ideal.zero_mem _
    obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr he
    have hy : orbitSumInvariant p (laurentCoeff (InvariantRing.val _ _ x) p) ∈ K.map sW := by
      simpa using orbitSumInvariant_mem aT sW hs K p _ (hx p) 1
    have hcz : ∀ p', laurentCoeff (InvariantRing.val _ _ (x - orbitSumInvariant p (laurentCoeff (InvariantRing.val _ _ x) p))) p' =
        laurentCoeff (InvariantRing.val _ _ x) p' - if p' ∈ exponentOrbit p then laurentCoeff (InvariantRing.val _ _ x) p else 0 := fun p' => by
      rw [map_sub, laurentCoeff_sub₂]; exact congrArg _ (laurentCoeff_orbitSumLaurent p p' _)
    have hz : x - orbitSumInvariant p (laurentCoeff (InvariantRing.val _ _ x) p) ∈ K.map sW := by
      refine ih _ ?_ fun p' => ?_
      · have hsub : (laurentCoeff (InvariantRing.val _ _ (x - orbitSumInvariant p (laurentCoeff (InvariantRing.val _ _ x) p)))).support ⊆ (laurentCoeff (InvariantRing.val _ _ x)).support.erase p := by
          intro p' hp'
          rw [Finsupp.mem_support_iff, hcz] at hp'
          by_cases ho : p' ∈ exponentOrbit p
          · exfalso; apply hp'
            obtain ⟨w, rfl⟩ := mem_exponentOrbit.mp ho
            rw [if_pos ho]; exact sub_eq_zero.mpr (laurentCoeff_perm_of_invariant x w p)
          · rw [if_neg ho, sub_zero] at hp'
            refine Finset.mem_erase.mpr ⟨fun h => ho ?_, Finsupp.mem_support_iff.mpr hp'⟩
            rw [h]; exact mem_exponentOrbit.mpr ⟨1, exponentPerm_one p⟩
        have := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hp] at this
        omega
      · rw [hcz]
        refine Ideal.sub_mem _ (hx p') ?_
        split_ifs
        · exact hx p
        · exact Ideal.zero_mem _
    simpa using Ideal.add_mem _ hz hy
end

open OrbitSumCoeffChange

theorem comap_pow_eq_sup_ker (hf : Function.Surjective f) (k : ℕ) : (J' ^ k).comap f = J'.comap f ^ k ⊔ RingHom.ker f := by
  conv_lhs => rw [← Ideal.map_comap_of_surjective f hf J']
  rw [← Ideal.map_pow, Ideal.comap_map_of_surjective f hf, RingHom.ker_eq_comap_bot]

theorem ker_idealPowQuotientMap (hJ : J ≤ J'.comap f) (hf : Function.Surjective f) (n : ℕ) (x : A ⧸ J ^ Λ.κ n)
    (hx : idealPowQuotientMap (Λ := Λ) f hJ n x = 0) : x ∈ (J'.comap f ^ Λ.κ n ⊔ RingHom.ker f).map (Ideal.Quotient.mk _) := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [idealPowQuotientMap, Ideal.quotientMap_mk, Ideal.Quotient.eq_zero_iff_mem] at hx
  apply Ideal.mem_map_of_mem
  rw [← comap_pow_eq_sup_ker f hf]; exact hx

theorem le_comap (hJ : J ≤ J'.comap f) (k : ℕ) : J'.comap f ^ k ⊔ RingHom.ker f ≤ (J' ^ k).comap f :=
  sup_le (Ideal.le_comap_pow f k) fun x hx => by
    rw [Ideal.mem_comap, RingHom.mem_ker.mp hx]; exact Ideal.zero_mem _

theorem rho_surj (hJ : J ≤ J'.comap f) (hf : Function.Surjective f) (n : ℕ) : Function.Surjective (levelInvariantsMap 𝒬 f hJ n) :=
  mapCoeffInvariants_surj _ (MvPolynomial.map_surjective _ (Ideal.quotientMap_surjective hf))

theorem rho_ker (hJ : J ≤ J'.comap f) (hf : Function.Surjective f) (n : ℕ) (sW : A →+* 𝒬.WeylInvariantLevelRing J n)
    (hs : ∀ a, InvariantRing.val _ _ (sW a) = 𝒬.o J n a) :
    RingHom.ker (levelInvariantsMap 𝒬 f hJ n) = (J'.comap f ^ Λ.κ n ⊔ RingHom.ker f).map sW := by
  apply le_antisymm
  · intro x hx
    refine ker_mem ((C : (A ⧸ J ^ Λ.κ n) →+* 𝒬.T J n).comp (Ideal.Quotient.mk _)) sW hs _ _ x le_rfl fun p => ?_
    have h0 : laurentCoeff (mapCoeffLaurent (polM 𝒬 f hJ n) (InvariantRing.val _ _ x)) p = 0 := by
      rw [← mapCoeffInvariants_val]; show laurentCoeff (InvariantRing.val _ _ (levelInvariantsMap 𝒬 f hJ n x)) p = 0
      rw [RingHom.mem_ker.mp hx]; rfl
    rw [laurentCoeff_mapCoeffLaurent] at h0
    rw [← Ideal.map_map, CompatibilityTheory.MvPolynomial.mem_map_C_iff]
    intro d
    apply ker_idealPowQuotientMap f hJ hf n
    have := congrArg (MvPolynomial.coeff d) h0
    rwa [polM, CompatibilityTheory.MvPolynomial.coeff_map, CompatibilityTheory.MvPolynomial.coeff_zero] at this
  · rw [Ideal.map_le_iff_le_comap]
    intro k hk
    rw [Ideal.mem_comap, RingHom.mem_ker]
    apply Subtype.ext
    show levelRingMap 𝒬 f hJ n (InvariantRing.val _ _ (sW k)) = 0
    rw [hs, levelRingMap_scalar]
    simp only [GlobalLevelData.o, RingHom.comp_apply]
    rw [(Ideal.Quotient.eq_zero_iff_mem (I := J' ^ Λ.κ n)).mpr (le_comap f hJ _ hk), map_zero, map_zero]

theorem bcRing : CoeffBaseChangeDefs.BaseChangeRingMapExists := by
  intro O A Γ F ℋ Z _ _ _ _ _ _ _ _ _ l q m h U Λ 𝒬 J η c Pk A' _ _ J' f Pk' hJ
  refine ⟨levelInvariantsMap 𝒬 (f : A →+* A') hJ, isCoeffBaseChange_rhoM 𝒬 (f : A →+* A') hJ, fun hf n => ⟨rho_surj 𝒬 (f : A →+* A') hJ hf n, ?_⟩⟩
  exact rho_ker 𝒬 (f : A →+* A') hJ hf n (Pk.𝒟.s n) fun a => by rw [Pk.hD.hs, Pk.hE.s, Pk.hC.s]

end CoeffRingBaseChange
end Classicality
end
end
section

set_option linter.unusedVariables false
namespace Classicality
theorem baseCh_red (h₁ : CoeffBaseChangeDefs.BaseChangeTowerIso) (h₂ : CoeffBaseChangeDefs.TwIsoK) : T.BaseCh :=
  CoeffBaseChangeDefs.asm CoeffRingBaseChange.bcRing (CoeffBaseChangeDefs.asmCoh h₁ h₂)
end Classicality

end

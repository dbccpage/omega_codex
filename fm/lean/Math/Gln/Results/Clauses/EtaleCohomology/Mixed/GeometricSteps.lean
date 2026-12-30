import Gln.Results.Clauses.EtaleCohomology.Mixed.AlgebraicSteps
import Gln.Results.Clauses.Schemes.Modifications.ResolutionStatement
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.Main

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Abelian Opposite Function EtaleCohomologyTheory NumberField

namespace MainClauses.ArithmeticGeometry.Mixed

abbrev res (Λ : Type) [CommRing Λ] {Z X : Scheme.{0}} (i : Z ⟶ X) : Sh Λ X ⥤ Sh Λ X := pb Λ i ⋙ push Λ i

structure St_Sub (Λ : Type) [CommRing Λ] : Prop where
  mono {X : Scheme.{0}} (U : X.Opens) (F) : Mono ((subι Λ U).app F)
  lin {X : Scheme.{0}} (U : X.Opens) : (sub Λ U).Linear Λ
  inside {X Y : Scheme.{0}} (γ : Y ⟶ X) (U : X.Opens) (F) : (∀ y, γ y ∈ U) → IsIso ((pb Λ γ).map ((subι Λ U).app F))
  outside {X Y : Scheme.{0}} (γ : Y ⟶ X) (U : X.Opens) (F) : (∀ y, γ y ∉ U) → IsZero ((pb Λ γ).obj ((sub Λ U).obj F))
  push {Z X : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i] : PreservesFiniteColimits (push Λ i) ∧ IsIso (etalePullbackPushAdj Λ i).counit
  exact {Z X : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i] (U : X.Opens) (F) : Set.range i = (U : Set X)ᶜ →
    ∃ h : (subι Λ U).app F ≫ (etalePullbackPushAdj Λ i).unit.app F = 0, (ShortComplex.mk _ _ h).ShortExact
  spec {X Y : Scheme.{0}} (γ : Y ⟶ X) (U V F) : γ ⁻¹ᵁ U ≤ V → subPull γ U V F ≫ (subι Λ V).app _ = (pb Λ γ).map ((subι Λ U).app F)
  iso {X Y : Scheme.{0}} (γ : Y ⟶ X) (U : X.Opens) : ∃ e : sub Λ U ⋙ pb Λ γ ≅ pb Λ γ ⋙ sub Λ (γ ⁻¹ᵁ U), ∀ F, e.hom.app F = subPull γ U _ F
  res_congr {Z Z' X : Scheme.{0}} (i : Z ⟶ X) (i' : Z' ⟶ X) [IsClosedImmersion i] [IsClosedImmersion i'] : Set.range i = Set.range i' → Nonempty (res Λ i ≅ res Λ i')
  restrictPullback₂ {Z Z' X X' : Scheme.{0}} (i : Z ⟶ X) (i' : Z' ⟶ X') [IsClosedImmersion i] [IsClosedImmersion i'] (γ : X' ⟶ X) :
    Set.range i' = γ ⁻¹' Set.range i → Nonempty (res Λ i ⋙ pb Λ γ ≅ pb Λ γ ⋙ res Λ i')

structure RelativeCohomologyLaws (Λ : Type) [CommRing Λ] : Prop where
  map_id {X : Scheme.{0}} (U : X.Opens) (M : ModuleCat.{0} Λ) (i x) : RelativeEtaleCohomology₂.map U (𝟙 M) i x = x
  map_comp {X : Scheme.{0}} (U : X.Opens) {M N P : ModuleCat.{0} Λ} (a : M ⟶ N) (b : N ⟶ P) (i x) : RelativeEtaleCohomology₂.map U (a ≫ b) i x = RelativeEtaleCohomology₂.map U b i (RelativeEtaleCohomology₂.map U a i x)
  pull_id {X : Scheme.{0}} (U : X.Opens) (M : ModuleCat.{0} Λ) (i x) : RelativeEtaleCohomology₂.pull (𝟙 X) U U M i x = x
  pull_comp {X Y Z : Scheme.{0}} (γ : Y ⟶ X) (δ : Z ⟶ Y) (U V W) (M : ModuleCat.{0} Λ) (i x) : γ ⁻¹ᵁ U ≤ V → δ ⁻¹ᵁ V ≤ W →
    RelativeEtaleCohomology₂.pull (δ ≫ γ) U W M i x = RelativeEtaleCohomology₂.pull δ V W M i (RelativeEtaleCohomology₂.pull γ U V M i x)
  pull_map {X Y : Scheme.{0}} (γ : Y ⟶ X) (U V) {M N : ModuleCat.{0} Λ} (a : M ⟶ N) (i x) : γ ⁻¹ᵁ U ≤ V →
    RelativeEtaleCohomology₂.pull γ U V N i (RelativeEtaleCohomology₂.map U a i x) = RelativeEtaleCohomology₂.map V a i (RelativeEtaleCohomology₂.pull γ U V M i x)
  forget_map {X : Scheme.{0}} (U : X.Opens) {M N : ModuleCat.{0} Λ} (a : M ⟶ N) (i x) : RelativeEtaleCohomology₂.forget U N i (RelativeEtaleCohomology₂.map U a i x) = ConstantSheafCohomology.map X a i (RelativeEtaleCohomology₂.forget U M i x)
  forget_pull {X Y : Scheme.{0}} (γ : Y ⟶ X) (U V) (M : ModuleCat.{0} Λ) (i x) : γ ⁻¹ᵁ U ≤ V →
    RelativeEtaleCohomology₂.forget V M i (RelativeEtaleCohomology₂.pull γ U V M i x) = ConstantSheafCohomology.pull γ M i (RelativeEtaleCohomology₂.forget U M i x)
  top {X : Scheme.{0}} (U : X.Opens) (M : ModuleCat.{0} Λ) (i) : U = ⊤ → Bijective (RelativeEtaleCohomology₂.forget U M i)
  bot {X : Scheme.{0}} (U : X.Opens) (M : ModuleCat.{0} Λ) (i) : U = ⊥ → Subsingleton (RelativeEtaleCohomology₂ U M i)
  arrow : ∃ e : ∀ {X : Scheme.{0}} (U : X.Opens) (M : ModuleCat.{0} Λ) (i : ℕ), RelativeEtaleCohomology₂ U M i ≃ₗ[Λ] EtaleHypercohomology ((singleTerm₂ Λ X).obj ((sub Λ U).obj ((cst Λ X).obj M))) i,
    ∀ {X Y : Scheme.{0}} (γ : Y ⟶ X) (U V M i x), e V M i (RelativeEtaleCohomology₂.pull γ U V M i x) =
      (DerivedArrowOver.ofSh (subPull γ U V _ ≫ (sub Λ V).map ((constantSheafPullbackIso Λ γ).hom.app M))).act (e U M i x) i

def OpenClosedFunctorLaws : Prop := ∀ (Λ : Type) [CommRing Λ], St_Sub Λ
def RelativeCohomologyLawsAllRings : Prop := ∀ (Λ : Type) [CommRing Λ], RelativeCohomologyLaws Λ

def IsTriple {Z X : Scheme.{0}} (i : Z ⟶ X) (V' V : X.Opens) (W : Z.Opens) : Prop :=
  IsClosedImmersion i ∧ (V' : Set X) = (V : Set X) \ Set.range i ∧ W = i ⁻¹ᵁ V

def EtaleTripleLongExactSequence : Prop := ∀ (Λ : Type) [CommRing Λ],
  ∃ δ : ∀ {Z X : Scheme.{0}} (_ : Z ⟶ X) (V' _V : X.Opens) (W : Z.Opens) (M : ModuleCat.{0} Λ) (n : ℕ), RelativeEtaleCohomology₂ W M n →ₗ[Λ] RelativeEtaleCohomology₂ V' M (n + 1),
    ∀ {Z X : Scheme.{0}} (i : Z ⟶ X) (V' V W), IsTriple i V' V W →
      (∀ M : ModuleCat.{0} Λ, Function.Injective (RelativeEtaleCohomology₂.pull (𝟙 X) V' V M 0) ∧ ∀ n, Exact (RelativeEtaleCohomology₂.pull (𝟙 X) V' V M n) (RelativeEtaleCohomology₂.pull i V W M n) ∧ Exact (RelativeEtaleCohomology₂.pull i V W M n) (δ i V' V W M n) ∧
        Exact (δ i V' V W M n) (RelativeEtaleCohomology₂.pull (𝟙 X) V' V M (n + 1))) ∧
      (∀ {M N} (a : M ⟶ N) n x, δ i V' V W N n (RelativeEtaleCohomology₂.map W a n x) = RelativeEtaleCohomology₂.map V' a (n + 1) (δ i V' V W M n x)) ∧
      ∀ {Z₁ X₁ : Scheme.{0}} (i₁ : Z₁ ⟶ X₁) (V₁' V₁ W₁), IsTriple i₁ V₁' V₁ W₁ → ∀ (γ : X₁ ⟶ X) (ζ : Z₁ ⟶ Z), ζ ≫ i = i₁ ≫ γ → γ ⁻¹ᵁ V ≤ V₁ → γ ⁻¹ᵁ V' ≤ V₁' →
        ∀ M n x, δ i₁ V₁' V₁ W₁ M n (RelativeEtaleCohomology₂.pull ζ W W₁ M n x) = RelativeEtaleCohomology₂.pull γ V' V₁' M (n + 1) (δ i V' V W M n x)

def St_Chg : Prop := ∀ (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ),
  (∀ {X : Scheme.{0}} (U : X.Opens) (i : ℕ), Subsingleton (RelativeEtaleCohomology₂ U (Zn ℓ 0) i)) ∧
  ∃ e : ∀ {X : Scheme.{0}} (U : X.Opens) (i : ℕ), RelativeEtaleCohomology₂ U (ModuleCat.of (ZMod (ℓ ^ n)) (ZMod (ℓ ^ n))) i ≃+ RelativeEtaleCohomology₂ U (Zn ℓ n) i,
    ∀ {X Y : Scheme.{0}} (γ : Y ⟶ X) (U V i x), γ ⁻¹ᵁ U ≤ V → e V i (RelativeEtaleCohomology₂.pull γ U V _ i x) = RelativeEtaleCohomology₂.pull γ U V _ i (e U i x)

section

variable {κ : Type} [Field κ] {X Y : Scheme.{0}} (f : X ⟶ Sp κ)

def IsRelProj (π : Y ⟶ X) : Prop := ∃ (P : Scheme.{0}) (q : P ⟶ Sp κ) (e : Y ⟶ P) (h : π ≫ f = e ≫ q), EtaleCohomologyTheory.IsProj q ∧ IsFinite (pullback.lift π e h)

def IsSmall (T : Set X) (d : ℕ) : Prop :=
  ∀ (Ω : Type) [Field Ω] [Algebra κ Ω] (x : Sp Ω ⟶ X), x ≫ f = specMapOfRingHom₂ (algebraMap κ Ω) → IsPreimmersion x → x (IsLocalRing.closedPoint Ω) ∈ T → Algebra.trdeg κ Ω < d

def IsModif (d : ℕ) (π : Y ⟶ X) (W : X.Opens) : Prop :=
  IsRelProj f π ∧ IsIso (π ∣_ W) ∧ IsSmall f (W : Set X)ᶜ d ∧ IsSmall (π ≫ f) ((π ⁻¹ᵁ W : Y.Opens) : Set Y)ᶜ d

end

structure SchemeBaseChangeLaws : Prop where
  small {κ : Type} [Field κ] {X : Scheme.{0}} (f : X ⟶ Sp κ) (d : ℕ) (W : X.Opens) : IsIntegral X → SmoothOfRelativeDimension d f → (W : Set X).Nonempty →
    IsSmall f (W : Set X)ᶜ d
  restrict {κ : Type} [Field κ] {X Y : Scheme.{0}} (f : X ⟶ Sp κ) (j : Y ⟶ X) [IsPreimmersion j] (T d) : IsSmall (j ≫ f) (j ⁻¹' T) d ↔ IsSmall f (T ∩ Set.range j) d
  closure {κ : Type} [Field κ] {X : Scheme.{0}} (f : X ⟶ Sp κ) [LocallyOfFiniteType f] (T d) : IsSmall f T d → IsLocallyClosed T → IsSmall f (closure T) d
  finite {κ : Type} [Field κ] {X Y : Scheme.{0}} (f : X ⟶ Sp κ) (j : Y ⟶ X) [IsFinite j] (d) : IsSmall (j ≫ f) Set.univ d ↔ IsSmall f (Set.range j) d
  comp {κ : Type} [Field κ] {X Y Z : Scheme.{0}} (f : X ⟶ Sp κ) (π : Y ⟶ X) (i : Z ⟶ Y) [IsFinite i] : IsRelProj f (𝟙 X) ∧ (IsRelProj f π → IsRelProj f (i ≫ π))
  pbc {κ : Type} [Field κ] {X Y : Scheme.{0}} (f : X ⟶ Sp κ) (π : Y ⟶ X) (Λ : Type) [CommRing Λ] {l n : ℕ} [Coef Λ l n] : (l : κ) ≠ 0 → IsRelProj f π →
    IsProper π ∧ UniversalPushforwardBaseChange Λ π
  relProjective {k : CharactersWithLocalConditions.Fld} {X Y : Scheme.{0}} (f : X ⟶ Spec (.of k)) (π : Y ⟶ X) : IsRelProj f π →
    IsRelProj (X := fibre f) (pullback.snd _ _) (UnitarySimilitudeShimura.bcMap (f := π ≫ f) _ π rfl)
  iso {k : CharactersWithLocalConditions.Fld} {X Y : Scheme.{0}} (f : X ⟶ Spec (.of k)) (π : Y ⟶ X) (W) : IsIso (π ∣_ W) → IsIso (UnitarySimilitudeShimura.bcMap (f := π ≫ f) _ π rfl ∣_ fibreOpen f W)
  modif {k : CharactersWithLocalConditions.Fld} {X Y : Scheme.{0}} (f : X ⟶ Spec (.of k)) (d) (π : Y ⟶ X) (W) : IsModif f d π W →
    IsModif (X := fibre f) (pullback.snd _ _) d (UnitarySimilitudeShimura.bcMap (f := π ≫ f) _ π rfl) (fibreOpen f W)

def St_Exc : Prop := ∀ (Λ : Type) [CommRing Λ] {X Y : Scheme.{0}} [IsQuasiCompactSeparated X] (π : Y ⟶ X) (V : X.Opens), UniversalPushforwardBaseChange Λ π → IsIso (π ∣_ V) →
  ∀ (M : ModuleCat.{0} Λ) i, Bijective (RelativeEtaleCohomology₂.pull π V (π ⁻¹ᵁ V) M i)

def St_Semi : Prop := ∀ (Λ : Type) [CommRing Λ] {l n : ℕ} [Coef Λ l n] (κ : Type) [Field κ] [IsAlgClosed κ], (l : κ) ≠ 0 →
  ∀ {X E : Scheme.{0}} [IsQuasiCompactSeparated X] (f : X ⟶ Sp κ) (d : ℕ) [SmoothOfRelativeDimension d f] (q : E ⟶ X), IsRelProj f q → IsSmall (q ≫ f) Set.univ d →
    ∀ (L : D Λ X) (φ : DerivedArrowOver q 0 (done Λ E) L), φ.IsPush → ∀ i : ℤ, i ≤ 1 → Subsingleton (DerivedArrowOver (𝟙 X) i (done Λ X) L)

def St_SemiAffine : Prop := ∀ (Λ : Type) [CommRing Λ] {l n : ℕ} [Coef Λ l n] (κ : Type) [Field κ] [IsAlgClosed κ], (l : κ) ≠ 0 →
  ∀ {X E : Scheme.{0}} [IsAffine X] (f : X ⟶ Sp κ) (d : ℕ) [SmoothOfRelativeDimension d f] (q : E ⟶ X), IsRelProj f q → IsSmall (q ≫ f) Set.univ d →
    ∀ (L : D Λ X) (φ : DerivedArrowOver q 0 (done Λ E) L), φ.IsPush → ∀ i : ℤ, i ≤ 1 → Subsingleton (DerivedArrowOver (𝟙 X) i (done Λ X) L)

def St_Inj : Prop := ∀ (Λ : Type) [CommRing Λ] {l n : ℕ} [Coef Λ l n] (κ : Type) [Field κ] [IsAlgClosed κ], (l : κ) ≠ 0 →
  ∀ {X Y : Scheme.{0}} [IsQuasiCompactSeparated X] (f : X ⟶ Sp κ) (d : ℕ) [SmoothOfRelativeDimension d f] (π : Y ⟶ X) (W), IsModif f d π W →
    ∀ (V : X.Opens) i, Injective (RelativeEtaleCohomology₂.pull π V (π ⁻¹ᵁ V) (ModuleCat.of Λ Λ) i)

def St_Modification : Prop := ∀ (κ : Type) [Field κ] [CharZero κ] {X : Scheme.{0}} (f : X ⟶ Sp κ), IsSeparatedOfFiniteType f → IsIntegral X →
  ∃ (d : ℕ) (Y O : Scheme.{0}) (g : Y ⟶ Sp κ) (j : O ⟶ Y) (π : O ⟶ X) (W : X.Opens), ReciprocityAllWeights.EtaleCohomologyOfVarieties.IsVariety d g ∧ IsIntegral Y ∧ IsIntegral O ∧ IsOpenImmersion j ∧
    j ≫ g = π ≫ f ∧ (W : Set X).Nonempty ∧ IsModif f d π W ∧ topologicalKrullDim X = d ∧ topologicalKrullDim Y = d ∧ topologicalKrullDim O = d ∧ (IsProper f → IsIso j)

section

variable {k : CharactersWithLocalConditions.Fld} {X Y : Scheme.{0}} (f : X ⟶ Spec (.of k)) (ℓ : ℕ) [Fact ℓ.Prime]

theorem gal_fst (g : Gal(CharactersWithLocalConditions.Qb/k)) : gal f g ≫ pullback.fst _ _ = pullback.fst _ _ := galMap_fst f _ _ (RingHom.ext g.commutes)

def galAct : Act ℓ (Sh ℤ_[ℓ] X) (Sh ℤ_[ℓ] (fibre f)) Gal(CharactersWithLocalConditions.Qb/k) where
  p := ⟨pb _ (pullback.fst _ _), inferInstance, inferInstance, inferInstance⟩
  σ g := ⟨pb _ (gal f g), inferInstance, inferInstance, inferInstance⟩
  lin g := inferInstanceAs ((pb _ (gal f g)).Linear _)
  e g := pbComp _ _ _ _ (gal_fst f g)

def etaleCohomologyTower (i : ℕ) : Tower Gal(CharactersWithLocalConditions.Qb/k) ℓ where
  M n := .of ℤ_[ℓ] (TorsionEtaleCohomology ℓ (fibre f) n i)
  red h := red _ h i
  act g _ := ConstantSheafCohomology.pull (gal f g) _ i

abbrev constantZModSheaves (X : Scheme.{0}) : ℕᵒᵖ ⥤ Sh ℤ_[ℓ] X := zmodPowSystem ℓ ⋙ cst ℤ_[ℓ] X

def relPull {f' : Y ⟶ Spec (.of k)} (π : Y ⟶ X) (h : π ≫ f = f') (U : X.Opens) (V : Y.Opens) (i n : ℕ) :
    (relTower f U ℓ i).M n →ₗ[ℤ_[ℓ]] (relTower f' V ℓ i).M n := RelativeEtaleCohomology₂.pull (UnitarySimilitudeShimura.bcMap _ π h) _ _ _ i

end

structure St_Rel (k : CharactersWithLocalConditions.Fld) (ℓ : ℕ) [Fact ℓ.Prime] : Prop where
  preimage {X Y : Scheme.{0}} {f : X ⟶ Spec (.of k)} {f' : Y ⟶ Spec (.of k)} (π : Y ⟶ X) (h : π ≫ f = f') (U : X.Opens) :
    UnitarySimilitudeShimura.bcMap _ π h ⁻¹ᵁ fibreOpen f U = fibreOpen f' (π ⁻¹ᵁ U) ∧ IsPullback (pullback.fst f' _) (UnitarySimilitudeShimura.bcMap (algebraMap k CharactersWithLocalConditions.Qb) π h) π (pullback.fst f _) ∧
      ∀ g, gal f g ⁻¹ᵁ fibreOpen f U = fibreOpen f U ∧ gal f' g ≫ UnitarySimilitudeShimura.bcMap _ π h = UnitarySimilitudeShimura.bcMap _ π h ≫ gal f g
  pull {X Y : Scheme.{0}} {f : X ⟶ Spec (.of k)} {f' : Y ⟶ Spec (.of k)} (π : Y ⟶ X) (h : π ≫ f = f') (U V i) : π ⁻¹ᵁ U ≤ V →
    (relTower f U ℓ i).IsHom (relTower f' V ℓ i) (relPull f ℓ π h U V i)
  forget {X : Scheme.{0}} (f : X ⟶ Spec (.of k)) (U i) : (relTower f U ℓ i).IsHom (etaleCohomologyTower f ℓ i) fun _ => RelativeEtaleCohomology₂.forget _ _ i
  top {X : Scheme.{0}} (f : X ⟶ Spec (.of k)) (i) : (relTower f ⊤ ℓ i).Iso (etaleCohomologyTower f ℓ i) ∧ (etaleCohomologyTower f ℓ i).space.Iso (cohomology f ℓ i)
  ext {X : Scheme.{0}} (f : X ⟶ Spec (.of k)) (U i) : ((galAct f ℓ).ext (one _ X) (constantZModSheaves ℓ X ⋙ sub _ U) i).Iso (relTower f U ℓ i) ∧
    ((galAct f ℓ).ext (one _ X) (constantZModSheaves ℓ X) i).Iso (etaleCohomologyTower f ℓ i)
  variety (Y : Variety k) (i) : (etaleCohomologyTower Y.g ℓ i).IsFinite ∧ (etaleCohomologyTower Y.g ℓ i).Lifts ∧ (2 * Y.d < i → ∀ n, Subsingleton ((etaleCohomologyTower Y.g ℓ i).M n))
  longExactSequence₃ {Z X : Scheme.{0}} (f : X ⟶ Spec (.of k)) (i : Z ⟶ X) (V' V W) : IsTriple i V' V W →
    ∃ δ : ∀ m n, (relTower (i ≫ f) W ℓ m).M n →ₗ[ℤ_[ℓ]] (relTower f V' ℓ (m + 1)).M n, (∀ n, Injective (relPull f ℓ (𝟙 X) (Category.id_comp f) V' V 0 n)) ∧
      ∀ m, (relTower (i ≫ f) W ℓ m).IsHom _ (δ m) ∧ ∀ n, Exact (relPull f ℓ (𝟙 X) (Category.id_comp f) V' V m n) (relPull f ℓ i rfl V W m n) ∧
        Exact (relPull f ℓ i rfl V W m n) (δ m n) ∧ Exact (δ m n) (relPull f ℓ (𝟙 X) (Category.id_comp f) V' V (m + 1) n)

def St_Rels : Prop := ∀ (k : CharactersWithLocalConditions.Fld) (ℓ : ℕ) [Fact ℓ.Prime], St_Rel k ℓ

end MainClauses.ArithmeticGeometry.Mixed

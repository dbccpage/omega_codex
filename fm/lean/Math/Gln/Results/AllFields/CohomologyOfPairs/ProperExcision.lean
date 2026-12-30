import Gln.Results.AllFields.CohomologyOfPairs.Statement
import Gln.Results.AllFields.WeightFiltration.GeometricStatements
import Gln.Results.Clauses.EtaleCohomology.Mixed.ExcisionStatement
import Gln.Results.Clauses.EtaleCohomology.Mixed.ExtTransport

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Function EtaleCohomologyTheory

namespace MainClauses.ArithmeticGeometry.Mixed

namespace Compact

section

variable {X Y Z : Scheme.{0}}

theorem iso_mono (π : Y ⟶ X) {V' V : X.Opens} (e : V' ≤ V) (h : IsIso (π ∣_ V)) : IsIso (π ∣_ V') := by
  have s : IsPullback (π ∣_ V') (π ⁻¹ᵁ V').ι (X.homOfLE e ≫ V.ι) π := by
    rw [X.homOfLE_ι e]
    exact isPullback_morphismRestrict π V'
  exact (IsPullback.of_bot' s (isPullback_morphismRestrict π V)).isIso_fst_of_isIso h

theorem surj (π : Y ⟶ X) {V : X.Opens} (h : IsIso (π ∣_ V)) {x} (hx : x ∈ V) : ∃ y, π y = x := by
  obtain ⟨y, e⟩ := (π ∣_ V).surjective ⟨x, hx⟩
  exact ⟨y.1, (morphismRestrict_base_coe π V y).symm.trans (congrArg Subtype.val e)⟩

theorem inj (π : Y ⟶ X) {V : X.Opens} (h : IsIso (π ∣_ V)) {y y'} (hy : π y ∈ V) (e : π y' = π y) : y' = y := by
  have hy' : π y' ∈ V := e ▸ hy
  refine congrArg Subtype.val ((π ∣_ V).isOpenEmbedding.injective (a₁ := ⟨y', hy'⟩) (a₂ := ⟨y, hy⟩) (Subtype.ext ?_))
  exact (morphismRestrict_base_coe π V _).trans (e.trans (morphismRestrict_base_coe π V ⟨y, hy⟩).symm)

theorem image (h : Y ⟶ X) : ∃ (I : Scheme.{0}) (a : Y ⟶ I) (b : I ⟶ X), IsSchemeTheoreticallyDominant a ∧ IsClosedImmersion b ∧ a ≫ b = h := by
  refine ⟨_, h.toImage, h.imageι, ⟨?_⟩, inferInstance, h.toImage_imageι⟩
  have e : (h.toImage.imageι ≫ h.imageι).ker = (h.toImage ≫ h.imageι).ker := by
    rw [Scheme.Hom.ker_comp, Scheme.Hom.ker_comp, Scheme.IdealSheafData.ker_subschemeι]
  have : IsIso h.toImage.imageι := IsClosedImmersion.isIso_of_ker_eq (h.toImage.imageι ≫ h.imageι) h.imageι _ rfl
    (e.trans ((congrArg Scheme.Hom.ker h.toImage_imageι).trans h.ker.ker_subschemeι.symm))
  exact h.toImage.ker.ker_subschemeι.symm.trans h.toImage.imageι.ker_eq_bot_of_isIso

theorem iso_image (a : Z ⟶ Y) (p : Y ⟶ X) [IsSchemeTheoreticallyDominant a] [QuasiCompact a] [IsSeparated p] (V : X.Opens)
    (h : IsClosedImmersion ((a ≫ p) ∣_ V)) : IsIso (a ∣_ p ⁻¹ᵁ V) := by
  have : IsClosedImmersion (a ∣_ p ⁻¹ᵁ V ≫ p ∣_ V) := morphismRestrict_comp a p V ▸ h
  have : IsSeparated (p ∣_ V) := MorphismProperty.of_isPullback (isPullback_morphismRestrict p V).flip ‹_›
  have := IsClosedImmersion.of_comp (a ∣_ p ⁻¹ᵁ V) (p ∣_ V)
  exact IsClosedImmersion.isIso_iff_ker_eq_bot.2 (IsSchemeTheoreticallyDominant.of_isPullback (isPullback_morphismRestrict a _).flip).ker_eq_bot

theorem iso_comp (a : Z ⟶ Y) (p : Y ⟶ X) (V : X.Opens) (h : IsIso (a ∣_ p ⁻¹ᵁ V)) (h' : IsIso (p ∣_ V)) : IsIso ((a ≫ p) ∣_ V) := by
  have : IsIso (a ∣_ p ⁻¹ᵁ V ≫ p ∣_ V) := inferInstance
  exact morphismRestrict_comp a p V ▸ this

theorem closed_comp (a : Z ⟶ Y) (p : Y ⟶ X) (V : X.Opens) [IsClosedImmersion a] (h' : IsIso (p ∣_ V)) : IsClosedImmersion ((a ≫ p) ∣_ V) := by
  have : IsClosedImmersion (a ∣_ p ⁻¹ᵁ V) := MorphismProperty.of_isPullback (isPullback_morphismRestrict a _).flip ‹_›
  have : IsClosedImmersion (a ∣_ p ⁻¹ᵁ V ≫ p ∣_ V) := inferInstance
  exact morphismRestrict_comp a p V ▸ this

theorem graph (a : Z ⟶ Y) (p : Y ⟶ X) [IsSchemeTheoreticallyDominant a] [QuasiCompact a] [IsSeparated p] (j : Z ⟶ X) [IsOpenImmersion j] (e : a ≫ p = j) :
    IsIso (p ∣_ j.opensRange) ∧ ((p ⁻¹ᵁ j.opensRange : Y.Opens) : Set Y) = Set.range a := by
  subst e
  have h : IsIso ((a ≫ p) ∣_ (a ≫ p).opensRange) :=
    ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff (morphismRestrictOpensRange _ _)).2 (inferInstanceAs (IsIso (pullback.snd (a ≫ p) (a ≫ p))))
  have h' := iso_image a p (a ≫ p).opensRange inferInstance
  have : IsIso (a ∣_ p ⁻¹ᵁ (a ≫ p).opensRange ≫ p ∣_ (a ≫ p).opensRange) := morphismRestrict_comp a p _ ▸ h
  refine ⟨IsIso.of_isIso_comp_left (a ∣_ p ⁻¹ᵁ (a ≫ p).opensRange) _, Set.ext fun y => ⟨fun hy => surj a h' hy, ?_⟩⟩
  rintro ⟨z, rfl⟩
  exact ⟨z, Scheme.Hom.comp_apply a p z⟩

theorem isSeparatedOfFiniteType_proper_comp {S : Scheme.{0}} {f : X ⟶ S} (h : IsSeparatedOfFiniteType f) (b : Y ⟶ X) [IsProper b] : IsSeparatedOfFiniteType (b ≫ f) := by
  obtain ⟨_, _, _⟩ := h
  exact ⟨inferInstance, inferInstance, inferInstance⟩

variable {Λ : Type} [CommRing Λ] (H : RelativeCohomologyLaws Λ)
include H

theorem square {Y' : Scheme.{0}} {γ : Y ⟶ X} {δ : Z ⟶ Y} {γ' : Y' ⟶ X} {δ' : Z ⟶ Y'} (e : δ ≫ γ = δ' ≫ γ') {U V V' W} (a : γ ⁻¹ᵁ U ≤ V) (b : δ ⁻¹ᵁ V ≤ W)
    (a' : γ' ⁻¹ᵁ U ≤ V') (b' : δ' ⁻¹ᵁ V' ≤ W) (M : ModuleCat.{0} Λ) (n) :
    RelativeEtaleCohomology₂.pull δ V W M n ∘ₗ RelativeEtaleCohomology₂.pull γ U V M n = RelativeEtaleCohomology₂.pull δ' V' W M n ∘ₗ RelativeEtaleCohomology₂.pull γ' U V' M n :=
  LinearMap.ext fun x => (H.pull_comp γ δ U V W M n x a b).symm.trans ((congrArg (RelativeEtaleCohomology₂.pull · U W M n x) e).trans (H.pull_comp γ' δ' U V' W M n x a' b'))

theorem five (L : EtaleTripleLongExactSequence) {Z₁ X₁ : Scheme.{0}} {i : Z ⟶ X} {i₁ : Z₁ ⟶ X₁} {V' V W V₁' V₁ W₁} (t : IsTriple i V' V W) (t₁ : IsTriple i₁ V₁' V₁ W₁)
    {γ : X₁ ⟶ X} {ζ : Z₁ ⟶ Z} (e : ζ ≫ i = i₁ ≫ γ) (h : γ ⁻¹ᵁ V ≤ V₁) (h' : γ ⁻¹ᵁ V' ≤ V₁') (h'' : ζ ⁻¹ᵁ W ≤ W₁) (M : ModuleCat.{0} Λ)
    (a : ∀ n, Bijective (RelativeEtaleCohomology₂.pull γ V' V₁' M n)) (c : ∀ n, Bijective (RelativeEtaleCohomology₂.pull ζ W W₁ M n)) (n) : Bijective (RelativeEtaleCohomology₂.pull γ V V₁ M n) := by
  obtain ⟨δ, hδ⟩ := L Λ
  obtain ⟨x, -, nat⟩ := hδ _ _ _ _ t
  obtain ⟨x₀, x⟩ := x M
  obtain ⟨y₀, y⟩ := (hδ _ _ _ _ t₁).1 M
  have s₁ (n) : δ i₁ V₁' V₁ W₁ M n ∘ₗ RelativeEtaleCohomology₂.pull ζ W W₁ M n = RelativeEtaleCohomology₂.pull γ V' V₁' M (n + 1) ∘ₗ δ i V' V W M n :=
    LinearMap.ext (nat _ _ _ _ t₁ γ ζ e h h' M n)
  have s₂ := square H (γ := γ) (δ := 𝟙 X₁) (γ' := 𝟙 X) (δ' := γ) (by simp) (U := V') (V := V₁') (V' := V) (W := V₁) h' (fun _ z => (t₁.2.1.le z).1)
    (fun _ z => (t.2.1.le z).1) h M
  have s₃ := square H e.symm h t₁.2.2.ge t.2.2.ge h'' M
  refine ⟨?_, LinearMap.surjective_of_surjective_of_surjective_of_injective _ _ _ _ _ _ _ _ _ _ (s₂ n) (s₃ n) (s₁ n) (x n).2.1 (y n).1 (y n).2.1
    (a n).2 (c n).2 (a _).1⟩
  rcases n with _ | n
  · exact LinearMap.injective_of_surjective_of_injective_of_injective (0 : Λ →ₗ[Λ] _) _ _ (0 : Λ →ₗ[Λ] _) _ _ LinearMap.id _ _ _ (by simp) (s₂ 0) (s₃ 0)
      ((LinearMap.exact_zero_iff_injective _ _).2 x₀) (x 0).1 ((LinearMap.exact_zero_iff_injective _ _).2 y₀) surjective_id (a 0).1 (c 0).1
  · exact LinearMap.injective_of_surjective_of_injective_of_injective _ _ _ _ _ _ _ _ _ _ (s₁ n) (s₂ _) (s₃ _) (x n).2.2 (x _).1 (y n).2.2 (c n).2 (a _).1 (c _).1

end

variable {k : CharactersWithLocalConditions.Fld} (ℓ : ℕ) [Fact ℓ.Prime] {X Y Z : Scheme.{0}}

theorem excision_baseChangeMap_comp {f : X ⟶ Spec (.of k)} {g : Y ⟶ Spec (.of k)} {s : Z ⟶ Spec (.of k)} {π : Y ⟶ X} {ρ : Z ⟶ Y} {τ : Z ⟶ X} (h : π ≫ f = g) (h' : ρ ≫ g = s)
    (h'' : τ ≫ f = s) (e : ρ ≫ π = τ) : UnitarySimilitudeShimura.bcMap (algebraMap k CharactersWithLocalConditions.Qb) ρ h' ≫ UnitarySimilitudeShimura.bcMap _ π h = UnitarySimilitudeShimura.bcMap _ τ h'' := by
  subst e
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, Tr.bcMap_fst₂, Tr.bcMap_fst₂, ← Category.assoc, Tr.bcMap_fst₂, Category.assoc]
  · rw [Category.assoc, Tr.bc_snd, Tr.bc_snd, Tr.bc_snd]

def IsExcisive (g : Y ⟶ Spec (.of k)) (U : Y.Opens) : Prop :=
  ∀ {X : Scheme.{0}} (f : X ⟶ Spec (.of k)) (π : Y ⟶ X) (h : π ≫ f = g) (V V₁), IsSeparatedOfFiniteType f → IsProper π → IsIso (π ∣_ V) → π ⁻¹ᵁ V = V₁ → V₁ ≤ U →
    ∀ i n, Bijective (RelativeEtaleCohomology₂.pull (UnitarySimilitudeShimura.bcMap _ π h) (fibreOpen f V) (fibreOpen g V₁) (Zn ℓ n) i)

variable {ℓ} (H : RelativeCohomologyLaws ℤ_[ℓ]) (R : St_Rel k ℓ)

include R in
theorem triple {f : X ⟶ Spec (.of k)} {i : Z ⟶ X} {V' V W} (t : IsTriple i V' V W) :
    IsTriple (UnitarySimilitudeShimura.bcMap (algebraMap k CharactersWithLocalConditions.Qb) i (rfl : i ≫ f = i ≫ f)) (fibreOpen f V') (fibreOpen f V) (fibreOpen (i ≫ f) W) := by
  obtain ⟨a, b, -⟩ := R.preimage (f := f) i rfl V
  refine ⟨MorphismProperty.of_isPullback b t.1, ?_, by rw [a, t.2.2]⟩
  have := Scheme.image_preimage_eq_of_isPullback b Set.univ
  rw [Set.preimage_univ, Set.image_univ, Set.image_univ] at this
  rw [this]
  exact congrArg (fun T : Set X => (pullback.fst f _ : fibre f ⟶ X) ⁻¹' T) t.2.1

include H in
theorem bot (g : Y ⟶ Spec (.of k)) : IsExcisive ℓ g ⊥ := by
  rintro X f π h V _ - - iso rfl le i n
  obtain rfl : V = ⊥ := le_bot_iff.1 fun x hx => by
    obtain ⟨y, rfl⟩ := surj π iso hx
    exact le hx
  exact ⟨fun _ _ _ => (H.bot (fibreOpen f ⊥) _ i rfl).elim _ _, fun _ => ⟨0, (H.bot (fibreOpen g (π ⁻¹ᵁ ⊥)) _ i rfl).elim _ _⟩⟩

theorem relProj (P : Variety k) (j : Y ⟶ P.Y) [IsOpenImmersion j] (f : X ⟶ Spec (.of k)) (π : Y ⟶ X) [IsProper π] (h : π ≫ f = j ≫ P.g) : IsRelProj f π := by
  have hq : EtaleCohomologyTheory.IsProj P.g := P.variety.sp.2
  have := hq.isProper
  have : IsProper (pullback.lift π j h ≫ pullback.fst f P.g) := by rwa [pullback.lift_fst]
  have := IsProper.of_comp (pullback.lift π j h) (pullback.fst f P.g)
  have : IsImmersion (pullback.lift π j h ≫ pullback.snd f P.g) := by
    rw [pullback.lift_snd]
    infer_instance
  have := IsImmersion.of_comp (pullback.lift π j h) (pullback.snd f P.g)
  have := IsClosedImmersion.of_isPreimmersion _ (pullback.lift π j h).isClosedMap.isClosed_range
  exact ⟨_, _, j, h, hq, inferInstance⟩

theorem base (E : ExcisionOverField) (P : Variety k) (j : Y ⟶ P.Y) [IsOpenImmersion j] : IsExcisive ℓ (j ≫ P.g) ⊤ := by
  rintro X f π h V _ hf _ iso rfl -
  have pr := relProj P j f π h
  generalize j ≫ P.g = g at h
  subst h
  exact E k ℓ f π V hf pr iso

include H R

theorem exc (E : ExcisionOverField) (g : Y ⟶ Spec (.of k)) (ρ : Z ⟶ Y) [IsProper ρ] (U) (hg : IsSeparatedOfFiniteType g) (pr : IsRelProj g ρ) (hρ : IsIso (ρ ∣_ U))
    (p : IsExcisive ℓ (ρ ≫ g) (ρ ⁻¹ᵁ U)) : IsExcisive ℓ g U := by
  rintro X f π h V _ hf _ iso rfl le i n
  have hρ' := iso_mono ρ le hρ
  have w : (ρ ≫ π) ≫ f = ρ ≫ g := by rw [Category.assoc, h]
  have a := p f (ρ ≫ π) w V (ρ ⁻¹ᵁ π ⁻¹ᵁ V) hf inferInstance (iso_comp ρ π V hρ' iso) rfl (ρ.preimage_mono le) i n
  have b : Bijective (RelativeEtaleCohomology₂.pull (UnitarySimilitudeShimura.bcMap _ ρ rfl) (fibreOpen g (π ⁻¹ᵁ V)) (fibreOpen (ρ ≫ g) (ρ ⁻¹ᵁ π ⁻¹ᵁ V)) (Zn ℓ n) i) := E k ℓ g ρ _ hg pr hρ' i n
  rw [← excision_baseChangeMap_comp h rfl w rfl] at a
  refine (b.of_comp_iff' _).1 ?_
  convert a using 1
  exact funext fun x => (H.pull_comp _ _ _ _ _ _ i x (R.preimage π h V).1.le (R.preimage ρ rfl _).1.le).symm

theorem mid (L : EtaleTripleLongExactSequence) (g : Y ⟶ Spec (.of k)) (i : Z ⟶ Y) {U' U W} (t : IsTriple i U' U W) (p : IsExcisive ℓ g U') (q : IsExcisive ℓ (i ≫ g) W) :
    IsExcisive ℓ g U := by
  rintro X f π h V _ hf _ iso rfl le m n
  have := t.1
  obtain ⟨I, a, b, _, _, e⟩ := image (i ≫ π)
  have : IsProper (a ≫ b) := e ▸ inferInstance
  have := IsProper.of_comp a b
  have ha := iso_image a b V (e ▸ closed_comp i π V iso)
  have ev (z) : b (a z) = π (i z) := by rw [← Scheme.Hom.comp_apply, e, Scheme.Hom.comp_apply]
  let V' : X.Opens := ⟨(V : Set X) \ Set.range b, V.2.sdiff b.isClosedEmbedding.isClosed_range⟩
  have t₀ : IsTriple b V' V (b ⁻¹ᵁ V) := ⟨‹_›, rfl, rfl⟩
  have t₁ : IsTriple i (π ⁻¹ᵁ V') (π ⁻¹ᵁ V) (i ⁻¹ᵁ π ⁻¹ᵁ V) := by
    refine ⟨‹_›, Set.ext fun y => ⟨fun hy => ⟨hy.1, ?_⟩, fun hy => ⟨hy.1, ?_⟩⟩, rfl⟩
    · rintro ⟨z, rfl⟩
      exact hy.2 ⟨_, ev z⟩
    · rintro ⟨x, hx⟩
      obtain ⟨z, rfl⟩ := surj a ha (x := x) (show b x ∈ V from hx ▸ hy.1)
      exact hy.2 ⟨z, inj π iso hy.1 ((ev z).symm.trans hx)⟩
  have w : a ≫ b ≫ f = i ≫ g := by rw [← Category.assoc, e, Category.assoc, h]
  have w' : (i ≫ π) ≫ f = i ≫ g := by rw [Category.assoc, h]
  have o : a ⁻¹ᵁ b ⁻¹ᵁ V = i ⁻¹ᵁ π ⁻¹ᵁ V := congrArg (· ⁻¹ᵁ V) e
  refine five H L (triple R t₀) (triple R t₁) (ζ := UnitarySimilitudeShimura.bcMap _ a w) ((excision_baseChangeMap_comp rfl w w' e).trans (excision_baseChangeMap_comp h rfl w' rfl).symm) (R.preimage π h V).1.le
    (R.preimage π h V').1.le (o ▸ (R.preimage a w _).1.le) _ (fun m => p f π h V' _ hf ‹_› (iso_mono π (fun _ z => z.1) iso) rfl ?_ m n)
    (fun m => q (b ≫ f) a w _ _ (isSeparatedOfFiniteType_proper_comp hf b) ‹_› ha o (t.2.2 ▸ i.preimage_mono le) m n) m
  exact fun y hy => t.2.1.ge ⟨le (t₁.2.1.le hy).1, (t₁.2.1.le hy).2⟩

end Compact

open Mixed.Compact

theorem excision_for_proper_maps : RelativeCohomologyLawsAllRings → EtaleTripleLongExactSequence → St_Rels → ExcisionOverField → St_Devissage → ProperExcisionStatement := fun H L R E D k ℓ _ _ _ f π V hf _ iso => by
  obtain ⟨⟨d, hd⟩, D⟩ := D k (π ≫ f) (isSeparatedOfFiniteType_proper_comp hf π)
  refine D False (fun _ _ g U => IsExcisive ℓ g U) ?_ ⟨isSeparatedOfFiniteType_proper_comp hf π, False.elim⟩ d ⊤ ((⊤ : Scheme.Opens _).ι.isOpenEmbedding.isInducing.topologicalKrullDim_le.trans hd)
    f π rfl V _ hf ‹_› iso rfl le_top
  exact
    { bot := fun g _ => bot (H _) g
      mono := fun _ _ _ p => p
      mid := fun g i _ _ _ _ t => mid (H _) (R k ℓ) L g i t
      left := fun _ _ _ _ _ _ t _ p _ f π h V V₁ a b c e le => p f π h V V₁ a b c e (le.trans fun _ z => (t.2.1.le z).1)
      exc := fun g ρ U a _ => exc (H _) (R k ℓ) E g ρ U a.1
      base := fun P _ j _ _ => base E P j }

theorem compact : TowerLimitLaws → St_Rels → ProperExcisionStatement → CompactSupport := fun T R E k ℓ _ i U X X' f f' j j' _ _ _ _ w => by
  have A {X Y : Scheme.{0}} (f : X ⟶ Spec (.of k)) (g) (π : Y ⟶ X) (U V) (h : π ≫ f = g) (e : π ⁻¹ᵁ U = V) (hf : IsSeparatedOfFiniteType f) (hπ : IsProper π)
      (iso : IsIso (π ∣_ U)) : (relTower f U ℓ i).Iso (relTower g V ℓ i) := by
    subst h e
    exact ⟨_, (R k ℓ).pull π rfl U _ i le_rfl, E k ℓ f π U hf hπ iso i⟩
  obtain ⟨I, a, b, _, _, e⟩ := image (pullback.lift j j' w)
  have e₁ : a ≫ b ≫ pullback.fst f f' = j := by rw [← Category.assoc, e, pullback.lift_fst]
  have e₂ : a ≫ b ≫ pullback.snd f f' = j' := by rw [← Category.assoc, e, pullback.lift_snd]
  have := LocallyOfFiniteType.isLocallyNoetherian f
  have : QuasiCompact (a ≫ b ≫ pullback.fst f f') := e₁ ▸ inferInstance
  have := QuasiCompact.of_comp a (b ≫ pullback.fst f f')
  obtain ⟨i₁, r₁⟩ := graph a _ j e₁
  obtain ⟨i₂, r₂⟩ := graph a _ j' e₂
  exact ((T _ ℓ).iso ((T _ ℓ).trans (A f _ _ _ _ rfl rfl ⟨inferInstance, inferInstance, inferInstance⟩ inferInstance i₁) ((T _ ℓ).symm
    (A f' _ _ _ _ (by rw [Category.assoc, Category.assoc, pullback.condition]) (SetLike.coe_injective (r₂.trans r₁.symm))
      ⟨inferInstance, inferInstance, inferInstance⟩ inferInstance i₂)))).1

end MainClauses.ArithmeticGeometry.Mixed

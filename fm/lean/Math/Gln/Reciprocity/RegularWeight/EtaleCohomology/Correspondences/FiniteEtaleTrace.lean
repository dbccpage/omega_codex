import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.ProjectiveCompactification
import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycleOperators.ModelsAndPoints
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.ExtensionByZero
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.ExtensionByZeroMaps
import Gln.Functoriality.SmallRank.EtaleCohomology.CupProduct.TensorProduct
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.LocalPurity
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.CartesianArrows
import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycleOperators.FiniteEtaleTraces
import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycleOperators.FiniteMorphismPoints
import Gln.Reciprocity.RegularWeight.EtaleCohomology.MiddleDegreeVanishing.StalkCriterion
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.ExtensionByZero
import Gln.Reciprocity.RegularWeight.EtaleCohomology.MiddleDegreeVanishing.IntegralSections
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.WeightsUnderBaseChange
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace EtaleCoverTraceData

variable {Λ : Type} [CommRing Λ]

theorem exists_traceData_of_finiteEtale_cover {X V E₂ Eb₂ : SmallScheme₂} [IsQuasiCompactSeparated X] [IsQuasiCompactSeparated V] (j : V ⟶ X) [IsOpenImmersion j] (r : E₂ ⟶ V) [IsFinite r]
    [Etale r] (i₂ : E₂ ⟶ Eb₂) [IsOpenImmersion i₂] (pb₂ : Eb₂ ⟶ X) (hpb : UniversalPushforwardBaseChange Λ pb₂) (hw : i₂ ≫ pb₂ = r ≫ j)
    (hr : pb₂ ⁻¹' Set.range j = Set.range i₂) {JV : D Λ X} {J₂ : D Λ Eb₂} (eV : DerivedArrowOver j 0 (done Λ V) JV)
    (e₂ : DerivedArrowOver i₂ 0 (done Λ E₂) J₂) (heV : eV.IsExt0) (he₂ : e₂.IsExt0) :
    ∃ (JU : D Λ X) (φ : DerivedArrowOver pb₂ 0 J₂ JU) (τ : DerivedArrowOver (𝟙 X) 0 JV JU) (P₀ : D Λ V) (φ₀ : DerivedArrowOver r 0 (done Λ E₂) P₀)
      (τ₀ : DerivedArrowOver (𝟙 V) 0 (done Λ V) P₀) (β : DerivedArrowOver j 0 P₀ JU), φ.IsPush ∧ φ₀.IsPush ∧ IsTr φ₀ τ₀ ∧ β.IsCartesianOfDegree ∧
      e₂.comp φ (i₂ ≫ pb₂) 0 = φ₀.comp β (i₂ ≫ pb₂) 0 (by rw [hw]) ∧ eV.comp τ j 0 = τ₀.comp β j 0 := by
  have : J₂.IsGE 0 := (isGE_and_isLE_of_isExt0 he₂).1
  have hJ₂ : Bdd J₂ := ⟨0, inferInstance⟩
  have hφ := derivedPushArrow_push pb₂ hJ₂
  have hφ₀ := derivedPushArrow_push r (show Bdd (done Λ E₂) from bounded_single₂ _)
  obtain ⟨τ₀, hτ₀, -⟩ := exists_isTr r hφ₀
  have sq : IsPullback i₂ r pb₂ j := by
    refine (IsOpenImmersion.isPullback r i₂ j pb₂ hw ?_).flip
    ext1
    simpa using hr
  obtain ⟨φ', hbc⟩ := exists_isBC sq (derivedPushArrow pb₂ J₂) e₂ (DerivedArrowOver.cartesianArrow j (chosenDerivedPush pb₂ J₂)) he₂.1 (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hφ' : φ'.IsPush := hpb.baseChangeAlong_of_properBaseChange j φ' _ e₂ _ hbc hJ₂ hφ
  obtain ⟨ψ, hψ⟩ := (hφ₀.bij (𝟙 V) r (Category.comp_id r) 0 0 (add_zero 0) _).2 φ'
  replace hψ : (derivedPushArrow r (done Λ E₂)).comp ψ r 0 (Category.comp_id r) = φ' := hψ
  have hψc : ψ.IsCartesianOfDegree := (DerivedArrowOver.isPush_iff_isCartesianOfDegree ψ).1 (DerivedArrowOver.IsPush.of_comp _ _ (by rw [hψ]; exact hφ') hφ₀)
  let β : DerivedArrowOver j 0 (chosenDerivedPush r (done Λ E₂)) (chosenDerivedPush pb₂ J₂) := ψ.comp (DerivedArrowOver.cartesianArrow j (chosenDerivedPush pb₂ J₂)) j 0 (Category.id_comp j)
  have hvan : VanOn (chosenDerivedPush pb₂ J₂) (Set.range j)ᶜ := by
    have h0 := NearbyCycles.PushExtensionByZero.van_push hpb he₂ hφ
    intro y hy
    apply h0 y
    rintro ⟨t, ht⟩
    apply hy
    refine ⟨r t, ?_⟩
    show (r ≫ j) t = _
    rw [← hw]; exact ht
  have hE : (DerivedArrowOver.cartesianArrow j (chosenDerivedPush pb₂ J₂)).IsExt0 := ⟨DerivedArrowOver.cart_isCartesianOfDegree _ _, hvan⟩
  have sqj : IsPullback j (𝟙 V) (𝟙 X) j := IsPullback.of_vert_isIso ⟨by simp⟩
  obtain ⟨τ, hτ, -⟩ := hE.bij sqj eV heV.1 0 (τ₀.comp ψ (𝟙 V) 0)
  refine ⟨chosenDerivedPush pb₂ J₂, derivedPushArrow pb₂ J₂, τ, chosenDerivedPush r (done Λ E₂), derivedPushArrow r (done Λ E₂), τ₀, β, hφ, hφ₀, hτ₀,
    hψc.comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) _ _, ?_, ?_⟩
  · rw [← hbc.w]
    rw [← DerivedArrowOver.comp_assoc (derivedPushArrow r (done Λ E₂)) ψ (DerivedArrowOver.cartesianArrow j (chosenDerivedPush pb₂ J₂)) (ef := r) (fg := j) (efg := i₂ ≫ pb₂)
      (a := 0) (b := 0) (c := 0) (Category.comp_id r) (Category.id_comp j) (by rw [hw]) (by simp) (by simp) (by simp),
      hψ]
  · show eV.comp τ j 0 = τ₀.comp (ψ.comp (DerivedArrowOver.cartesianArrow j (chosenDerivedPush pb₂ J₂)) j 0 (Category.id_comp j)) j 0 (Category.id_comp j)
    rw [← DerivedArrowOver.comp_assoc τ₀ ψ (DerivedArrowOver.cartesianArrow j (chosenDerivedPush pb₂ J₂)) (ef := 𝟙 V) (fg := j) (efg := j) (a := 0) (b := 0) (c := 0)
      (Category.comp_id _) (Category.id_comp j) (Category.id_comp j) (by simp) (by simp) (by simp)]
    exact hτ

end EtaleCoverTraceData
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace EtaleCoverWeightTransfer

variable (Λ : Type) [CommRing Λ]

def WtU : Prop := ∀ (κ : Type) [Field κ] [IsAlgClosed κ] ⦃X V G Γ : SmallScheme₂⦄ (f : X ⟶ Sp κ) [IsProper f]
  (j : V ⟶ X) [IsOpenImmersion j] [IsAffine V] (p : G ⟶ X) [IsProper p], UniversalPushforwardBaseChange Λ p →
  ∀ (jΓ : Γ ⟶ G) [IsOpenImmersion jΓ] (q : Γ ⟶ V), jΓ ≫ p = q ≫ j →
    (∀ x : Sp κ ⟶ V, x ≫ j ≫ f = 𝟙 _ → {a : Sp κ ⟶ Γ | a ≫ q = x}.Finite) →
  ∀ ⦃E E₂ : SmallScheme₂⦄ (c : E ⟶ Γ) [IsFinite c] [Etale (c ≫ q)] (o : E ⟶ E₂) [IsOpenImmersion o] (r : E₂ ⟶ V)
    [IsFinite r] [Etale r], o ≫ r = c ≫ q → ∀ w : LocallyConstant E ℤ,
  ∀ ⦃Eb : SmallScheme₂⦄ (i : E ⟶ Eb) [IsOpenImmersion i] (h : Eb ⟶ G) [IsProper h], ∀ (hih : i ≫ h = c ≫ jΓ),
    h ⁻¹' Set.range jΓ = Set.range i →
  ∀ ⦃JV : D Λ X⦄ ⦃JG : D Λ G⦄ ⦃JE : D Λ Eb⦄ (eV : DerivedArrowOver j 0 (done Λ V) JV) (eG : DerivedArrowOver jΓ 0 (done Λ Γ) JG)
    (eE : DerivedArrowOver i 0 (done Λ E) JE), eV.IsExt0 → eG.IsExt0 → eE.IsExt0 →
  ∀ (ψ : DerivedArrowOver h 0 JE JG), eE.comp ψ (i ≫ h) 0 = (DerivedArrowOver.u c).comp eG (i ≫ h) 0 (by rw [hih]) →
  ∀ (ω : DerivedArrowOver (𝟙 Eb) 0 JE JE), eE.comp ω i 0 = (LocallyConstantMultiplication.locallyConstantMul₂ Λ w).comp eE i 0 →
  ∀ ⦃P : D Λ X⦄ (φ : DerivedArrowOver p 0 JG P), φ.IsPush →
  ∀ ⦃Eb₂ : SmallScheme₂⦄ (i₂ : E₂ ⟶ Eb₂) [IsOpenImmersion i₂] (pb₂ : Eb₂ ⟶ X) [IsProper pb₂], UniversalPushforwardBaseChange Λ pb₂ →
  ∀ (hw₂ : i₂ ≫ pb₂ = r ≫ j), pb₂ ⁻¹' Set.range j = Set.range i₂ →
  ∀ ⦃J₂ : D Λ Eb₂⦄ (e₂ : DerivedArrowOver i₂ 0 (done Λ E₂) J₂), e₂.IsExt0 →
  ∀ ⦃JU : D Λ X⦄ (φ₂ : DerivedArrowOver pb₂ 0 J₂ JU) (τ : DerivedArrowOver (𝟙 X) 0 JV JU) ⦃P₀ : D Λ V⦄ (φ₀ : DerivedArrowOver r 0 (done Λ E₂) P₀)
    (τ₀ : DerivedArrowOver (𝟙 V) 0 (done Λ V) P₀) (β : DerivedArrowOver j 0 P₀ JU), φ₂.IsPush → φ₀.IsPush → IsTr φ₀ τ₀ → β.IsCartesianOfDegree →
    e₂.comp φ₂ (i₂ ≫ pb₂) 0 = φ₀.comp β (i₂ ≫ pb₂) 0 (by rw [hw₂]) → eV.comp τ j 0 = τ₀.comp β j 0 →
  ∀ ⦃Eb₃ : SmallScheme₂⦄ (i₃ : E ⟶ Eb₃) [IsOpenImmersion i₃] (h₃ : Eb₃ ⟶ Eb) (π₃ : Eb₃ ⟶ Eb₂) [IsProper h₃] [IsProper π₃],
  ∀ (hi₃ : i₃ ≫ h₃ = i) (hi₃π : i₃ ≫ π₃ = o ≫ i₂) (hπh : π₃ ≫ pb₂ = h₃ ≫ h ≫ p),
    h₃ ⁻¹' Set.range i = Set.range i₃ → π₃ ⁻¹' Set.range (o ≫ i₂) = Set.range i₃ →
  ∀ ⦃JE₃ : D Λ Eb₃⦄ ⦃JE' : D Λ Eb₂⦄ (e₃ : DerivedArrowOver i₃ 0 (done Λ E) JE₃) (e' : DerivedArrowOver (i₃ ≫ π₃) 0 (done Λ E) JE'),
    e₃.IsExt0 → e'.IsExt0 →
  ∀ (ζ : DerivedArrowOver π₃ 0 JE₃ JE') (ζ₃ : DerivedArrowOver h₃ 0 JE₃ JE) (κ₂ : DerivedArrowOver (𝟙 Eb₂) 0 J₂ JE'), ζ.IsPush → ζ₃.IsPush →
    e₃.comp ζ (i₃ ≫ π₃) 0 = e' → e₃.comp ζ₃ i 0 hi₃ = eE → IsKap o hi₃π.symm e₂ e' κ₂ →
  ∀ (M : DerivedArrowOver pb₂ 0 JE' P) (ν : DerivedArrowOver (𝟙 X) 0 JU P),
    ζ.comp M (π₃ ≫ pb₂) 0 = ((ζ₃.comp ω h₃ 0).comp ψ (h₃ ≫ h) 0).comp φ (π₃ ≫ pb₂) 0 (by rw [hπh, Category.assoc]) →
    φ₂.comp ν pb₂ 0 = κ₂.comp M pb₂ 0 →
  ∀ x : Sp κ ⟶ V, x ≫ j ≫ f = 𝟙 _ →
    IsStalkWeight jΓ eG φ (τ.comp ν (𝟙 X) 0) (x ≫ j) ((DerivedArrowOver.u x).comp eV (x ≫ j) 0) (GenericWeightSymmetry.weightedCoverWeight c w Λ)

variable {Λ}

theorem coverSideWeights_of_traceWeights (l : ℕ) (hU : WtU Λ) : CoverSideWeights.WeightedTraceArrowExists Λ l := by
  intro k _ κ _ _ ζ hζ n X V G Γ f _ hf j _ _ _ p _ hp jΓ _ q hq hfin E E₂ c _ _ o _ r _ _ ho w Eb i _ h _ hph hih hr
    JV JG JE eV eG eE heV heG heE ψ hψ ω hω fE hfE tV tE hNV hPV hNE P φ hφ
  subst hfE
  have : X.IsSeparated := ⟨by rw [show terminal.from X = f ≫ terminal.from _ from terminal.hom_ext _ _]; infer_instance⟩
  have : IsQuasiCompactSeparated X := ⟨QuasiCompact.compactSpace_of_compactSpace f, inferInstance⟩
  have : IsQuasiCompactSeparated V := of_affine4l V
  have hUn : IsUnit ((l ^ k : ℕ) : κ) := LocallyConstantMultiplication.unit_of_prim (Coef.pr Λ) (Coef.pos Λ) hζ
  obtain ⟨Eb₂, i₂, pb₂, _, _, hw₂, hr₂, hpbc⟩ := FiniteCoverCompactification.cpt f j r
  have hpb₂ : UniversalPushforwardBaseChange Λ pb₂ := hpbc Λ (l ^ k) hUn
  obtain ⟨J₂, e₂, he₂, -⟩ := exists_isExt0 i₂ (done Λ E₂)
  obtain ⟨JU, φ₂, τ, P₀, φ₀, τ₀, β, hφ₂, hφ₀, hτ₀, hβ, hc₁, hc₂⟩ :=
    EtaleCoverTraceData.exists_traceData_of_finiteEtale_cover j r i₂ pb₂ hpb₂ hw₂ hr₂ eV e₂ heV he₂
  have : IsLocallyNoetherian Eb₂ := LocallyOfFiniteType.isLocallyNoetherian (pb₂ ≫ f)
  have : CompactSpace Eb₂ := QuasiCompact.compactSpace_of_compactSpace (pb₂ ≫ f)
  have : IsNoetherian Eb₂ := {}
  have := (o ≫ i₂).isOpenEmbedding.isInducing.noetherianSpace
  have hw3 : (o ≫ i₂) ≫ pb₂ = 𝟙 E ≫ i ≫ h ≫ p := by
    simp only [Category.assoc, Category.id_comp]
    rw [hw₂, ← Category.assoc o, ho, ← Category.assoc i h, hih]
    simp only [Category.assoc, hq]
  obtain ⟨Eb₃, i₃, h₃, π₃, _, _, _, hi₃h, hi₃π, hπh, hr₃, hrπ, hpbcG, hpbcπ⟩ :=
    LocallyConstantMultiplication.exists_cover_compactification (h ≫ p) i (𝟙 E) pb₂ (o ≫ i₂) hw3
  have hph₃ : UniversalPushforwardBaseChange Λ h₃ := hpbcG Λ hpb₂
  have hpπ₃ : UniversalPushforwardBaseChange Λ π₃ := hpbcπ Λ (hph.comp hp)
  have hi₃ : i₃ ≫ h₃ = i := by rw [hi₃h, Category.id_comp]
  subst hi₃
  have : E.IsSeparated := ⟨by
    rw [show terminal.from E = (o ≫ i₂ ≫ pb₂ ≫ f) ≫ terminal.from _ from terminal.hom_ext _ _]; infer_instance⟩
  have : IsQuasiCompactSeparated E := ⟨inferInstance, inferInstance⟩
  have : Eb₂.IsSeparated := ⟨by
    rw [show terminal.from Eb₂ = (pb₂ ≫ f) ≫ terminal.from _ from terminal.hom_ext _ _]; infer_instance⟩
  have : IsQuasiCompactSeparated Eb₂ := ⟨inferInstance, inferInstance⟩
  have : Eb.IsSeparated := ⟨by
    rw [show terminal.from Eb = (h ≫ p ≫ f) ≫ terminal.from _ from terminal.hom_ext _ _]; infer_instance⟩
  have : IsQuasiCompactSeparated Eb := ⟨QuasiCompact.compactSpace_of_compactSpace (h ≫ p ≫ f), inferInstance⟩
  obtain ⟨JE₃, e₃, he₃, -⟩ := exists_isExt0 i₃ (done Λ E)
  have : IsOpenImmersion (i₃ ≫ π₃) := by rw [hi₃π]; infer_instance
  obtain ⟨JE', e', he', -⟩ := exists_isExt0 (i₃ ≫ π₃) (done Λ E)
  have hrπ' : π₃ ⁻¹' Set.range (i₃ ≫ π₃) = Set.range i₃ := by rw [hi₃π]; exact hrπ
  have sqπ : IsPullback i₃ (𝟙 E) π₃ (i₃ ≫ π₃) := by
    refine (IsOpenImmersion.isPullback (𝟙 E) i₃ (i₃ ≫ π₃) π₃ (by simp) ?_).flip
    ext1
    simpa using hrπ'
  have sqh : IsPullback i₃ (𝟙 E) h₃ (i₃ ≫ h₃) := by
    refine (IsOpenImmersion.isPullback (𝟙 E) i₃ (i₃ ≫ h₃) h₃ (by simp) ?_).flip
    ext1
    simpa using hr₃
  obtain ⟨ζ₁, hζp, hζe⟩ := NearbyCycles.PushExtensionByZero.exists_isPush_extensionByZero hpπ₃ sqπ he₃ he'
  obtain ⟨ζ₃, hζ₃p, hζ₃e⟩ := NearbyCycles.PushExtensionByZero.exists_isPush_extensionByZero hph₃ sqh he₃ heE
  obtain ⟨κ₂, hκ₂, -⟩ := existsUnique_isKap o hi₃π.symm he₂.1 he'
  obtain ⟨M, hM⟩ := (hζp.bij pb₂ (π₃ ≫ pb₂) rfl 0 0 (add_zero 0) P).2
    (((ζ₃.comp ω h₃ 0).comp ψ (h₃ ≫ h) 0).comp φ (π₃ ≫ pb₂) 0 (by rw [hπh, Category.assoc]))
  obtain ⟨ν, hν⟩ := (hφ₂.bij (𝟙 X) pb₂ (Category.comp_id _) 0 0 (add_zero 0) P).2 (κ₂.comp M pb₂ 0)
  refine ⟨τ.comp ν (𝟙 X) 0, fun x hx => hU κ f j p hp jΓ q hq hfin c o r ho w (i₃ ≫ h₃) h hih hr eV eG eE heV heG heE
    ψ hψ ω hω φ hφ i₂ pb₂ hpb₂ hw₂ hr₂ e₂ he₂ φ₂ τ φ₀ τ₀ β hφ₂ hφ₀ hτ₀ hβ hc₁ hc₂ i₃ h₃ π₃ rfl hi₃π hπh hr₃ hrπ
    e₃ e' he₃ he' ζ₁ ζ₃ κ₂ hζp hζ₃p hζe hζ₃e hκ₂ M ν hM hν x hx, fun w₂ => ?_⟩
  replace hν : φ₂.comp ν pb₂ 0 (Category.comp_id _) = κ₂.comp M pb₂ 0 := hν
  replace hM : ζ₁.comp M (π₃ ≫ pb₂) 0 rfl =
      ((ζ₃.comp ω h₃ 0).comp ψ (h₃ ≫ h) 0).comp φ (π₃ ≫ pb₂) 0 (by rw [hπh, Category.assoc]) := hM
  have : SmoothOfRelativeDimension n (i₂ ≫ pb₂ ≫ f) := by
    have := smoothOfRelativeDimension_comp 0 n r (j ≫ f)
    rw [zero_add] at this
    rw [← Category.assoc, hw₂, Category.assoc]; exact this
  have hP₂ : UniversalPushforwardBaseChange Λ (pb₂ ≫ f) := hpb₂.comp hf
  obtain ⟨t₂, hPt₂, hNt₂⟩ := exists_perfOn_norm_of_smooth hζ (d := n) hP₂ he₂
  have : SmoothOfRelativeDimension n (i₃ ≫ π₃ ≫ pb₂ ≫ f) := by
    have := smoothOfRelativeDimension_comp 0 n o (i₂ ≫ pb₂ ≫ f)
    rw [zero_add] at this
    rw [← Category.assoc, hi₃π, Category.assoc]; exact this
  have hP₃ : UniversalPushforwardBaseChange Λ (π₃ ≫ pb₂ ≫ f) := hpπ₃.comp hP₂
  obtain ⟨tE₃, -, hNE₃⟩ := exists_perfOn_norm_of_smooth hζ (d := n) hP₃ he₃
  have e1 := finiteEtaleTraceCompatibility_holds Λ l k κ hζ n f hf (pb₂ ≫ f) hP₂ j i₂ pb₂ rfl r hw₂ hr₂ hpb₂ eV e₂ heV he₂ φ₂ hφ₂ τ φ₀ τ₀ β hφ₀
    hτ₀ hβ hc₁ hc₂ tV t₂ hNV hNt₂ hPt₂ (ν.act w₂ (2 * n))
  have e2 := TraceIdentityComparison.normalised_functional_push_eq Λ l k hζ n (pb₂ ≫ f) hP₂ i₂ o hi₃π.symm i₃ π₃ hpπ₃ rfl hrπ' he' he₃ hκ₂ hζp hζe hNt₂ hNE₃
    (M.act w₂ (2 * n))
  have e4 : π₃ ≫ pb₂ ≫ f = h₃ ≫ h ≫ p ≫ f := by rw [← Category.assoc, hπh]; simp only [Category.assoc]
  rw [e4] at hNE₃
  have : SmoothOfRelativeDimension n ((i₃ ≫ h₃) ≫ h ≫ p ≫ f) := by
    have e5 : (i₃ ≫ h₃) ≫ h ≫ p ≫ f = i₃ ≫ π₃ ≫ pb₂ ≫ f := by rw [e4]; simp only [Category.assoc]
    rw [e5]; infer_instance
  have hPE : UniversalPushforwardBaseChange Λ (h ≫ p ≫ f) := hph.comp (hp.comp hf)
  have e3 := TraceIdentityComparison.normalised_functional_push_eq Λ l k hζ n (h ≫ p ≫ f) hPE (i₃ ≫ h₃) (𝟙 E) (Category.id_comp _) i₃ h₃ hph₃ rfl hr₃ heE he₃
    (IsKap.id eE) hζ₃p hζ₃e hNE hNE₃ (ω.act (ψ.act (φ.act w₂ (2 * n)) (2 * n)) (2 * n))
  have e6 : (DerivedArrowOver.id JE).act (ω.act (ψ.act (φ.act w₂ (2 * n)) (2 * n)) (2 * n)) (2 * n) =
      ω.act (ψ.act (φ.act w₂ (2 * n)) (2 * n)) (2 * n) := by rw [DerivedArrowOver.act_id_map, DerivedArrowOver.id_comp]
  rw [e6] at e3
  have A1 : (τ.comp ν (𝟙 X) 0).act w₂ (2 * n) = τ.act (ν.act w₂ (2 * n)) (2 * n) :=
    (DerivedArrowOver.act_act τ ν w₂ (a := 2 * (n : ℤ)) (b := 2 * (n : ℤ)) (d := 0) (Category.comp_id _) (zero_add _) (zero_add _)
      (add_zero _)).symm
  have A2 : φ₂.act (ν.act w₂ (2 * n)) (2 * n) = κ₂.act (M.act w₂ (2 * n)) (2 * n) := by
    rw [DerivedArrowOver.act_act φ₂ ν w₂ (a := 2 * (n : ℤ)) (b := 2 * (n : ℤ)) (d := 0) (Category.comp_id _) (zero_add _)
      (zero_add _) (add_zero _), hν, ← DerivedArrowOver.act_act κ₂ M w₂ (a := 2 * (n : ℤ)) (b := 2 * (n : ℤ)) (d := 0)
      (Category.id_comp _) (zero_add _) (zero_add _) (add_zero _)]
  have A3 : ζ₁.act (M.act w₂ (2 * n)) (2 * n) = ζ₃.act (ω.act (ψ.act (φ.act w₂ (2 * n)) (2 * n)) (2 * n)) (2 * n) := by
    rw [DerivedArrowOver.act_act ζ₁ M w₂ (a := 2 * (n : ℤ)) (b := 2 * (n : ℤ)) (d := 0) rfl (zero_add _) (zero_add _) (add_zero _), hM,
      ← DerivedArrowOver.act_act ((ζ₃.comp ω h₃ 0).comp ψ (h₃ ≫ h) 0) φ w₂ (a := 2 * (n : ℤ)) (b := 2 * (n : ℤ)) (d := 0)
        (by rw [hπh, Category.assoc]) (zero_add _) (zero_add _) (add_zero _),
      ← DerivedArrowOver.act_act (ζ₃.comp ω h₃ 0) ψ (φ.act w₂ (2 * n)) (a := 2 * (n : ℤ)) (b := 2 * (n : ℤ)) (d := 0) rfl
        (zero_add _) (zero_add _) (add_zero _),
      ← DerivedArrowOver.act_act ζ₃ ω (ψ.act (φ.act w₂ (2 * n)) (2 * n)) (a := 2 * (n : ℤ)) (b := 2 * (n : ℤ)) (d := 0)
        (Category.comp_id _) (zero_add _) (zero_add _) (add_zero _)]
  rw [A1, e1, A2, e2, A3, e3]

end EtaleCoverWeightTransfer

variable (Λ : Type) [CommRing Λ] (l : ℕ)

theorem genericWeightSymmetry_of_traceWeights (hD : WtDet Λ) (hB : WeightUniquenessBaseChange.WeightBaseChange Λ) (hU : EtaleCoverWeightTransfer.WtU Λ) : GenericWeightSymmetry.FieldFunctionalSymmetry Λ l :=
  fieldFunctionalSymmetry_of_weights Λ l hD hB (EtaleCoverWeightTransfer.coverSideWeights_of_traceWeights l hU)

end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace WeightOfTraceData

variable {Λ : Type} [CommRing Λ]

theorem compAs {W X Y Z : SmallScheme₂} {e : W ⟶ X} {f : X ⟶ Y} {g : Y ⟶ Z} {J : D Λ W} {K : D Λ X} {L : D Λ Y} {M : D Λ Z}
    (α : DerivedArrowOver e 0 J K) (φ : DerivedArrowOver f 0 K L) (ψ : DerivedArrowOver g 0 L M) {ef : W ⟶ Y} {fg : X ⟶ Z} {efg : W ⟶ Z}
    (h₁ : e ≫ f = ef) (h₂ : f ≫ g = fg) (h₃ : ef ≫ g = efg) :
    (α.comp φ ef 0).comp ψ efg 0 = α.comp (φ.comp ψ fg 0) efg 0 (by rw [← h₂, ← h₃, ← h₁]; simp) :=
  DerivedArrowOver.comp_assoc α φ ψ h₁ h₂ h₃ (add_zero 0) (add_zero 0) (add_zero 0)

theorem weightedTrace_weights {κ : Type} [Field κ] [IsAlgClosed κ] {X V G Γ E E₂ : SmallScheme₂} {j : V ⟶ X} [IsOpenImmersion j]
    {p : G ⟶ X} {jΓ : Γ ⟶ G} {q : Γ ⟶ V} (hq : jΓ ≫ p = q ≫ j) (c : E ⟶ Γ) (o : E ⟶ E₂) [Mono o]
    (r : E₂ ⟶ V) [IsFinite r] [Etale r] (ho : o ≫ r = c ≫ q) (w : LocallyConstant E ℤ)
    {JV : D Λ X} {JG : D Λ G} {P : D Λ X} (eV : DerivedArrowOver j 0 (done Λ V) JV) (eG : DerivedArrowOver jΓ 0 (done Λ Γ) JG)
    (φ : DerivedArrowOver p 0 JG P) {JU : D Λ X} (τ : DerivedArrowOver (𝟙 X) 0 JV JU) {P₀ : D Λ V} (φ₀ : DerivedArrowOver r 0 (done Λ E₂) P₀)
    (hφ₀ : φ₀.IsPush) (τ₀ : DerivedArrowOver (𝟙 V) 0 (done Λ V) P₀) (hτ₀ : IsTr φ₀ τ₀) (β : DerivedArrowOver j 0 P₀ JU)
    (hτ : eV.comp τ j 0 = τ₀.comp β j 0) (ν : DerivedArrowOver (𝟙 X) 0 JU P) (x : Sp κ ⟶ V) {m : E₂ ⟶ X} (hm : r ≫ j = m)
    (hfin : {a : Sp κ ⟶ Γ | a ≫ q = x}.Finite)
    (h1 : ∀ e : Sp κ ⟶ E, ∀ he : e ≫ c ≫ q = x,
      (DerivedArrowOver.u (e ≫ o)).comp ((φ₀.comp β m 0 hm).comp ν m 0) (x ≫ j) 0
        (by rw [← hm, ← he]; simp only [Category.assoc, reassoc_of% ho]) =
      ((w (e (closedPoint κ)) : ℤ) : Λ) • (DerivedArrowOver.u (e ≫ c)).comp (eG.comp φ (jΓ ≫ p) 0) (x ≫ j) 0
        (by rw [← he]; simp only [Category.assoc, hq]))
    (h0 : ∀ y : Sp κ ⟶ E₂, ∀ hy : y ≫ r = x, (∀ e : Sp κ ⟶ E, e ≫ o ≠ y) →
      (DerivedArrowOver.u y).comp ((φ₀.comp β m 0 hm).comp ν m 0) (x ≫ j) 0
        (by rw [← hm, ← Category.assoc, hy]) = 0) :
    IsStalkWeight jΓ eG φ (τ.comp ν (𝟙 X) 0) (x ≫ j) ((DerivedArrowOver.u x).comp eV (x ≫ j) 0) (GenericWeightSymmetry.weightedCoverWeight c w Λ) := by
  subst hm
  classical
  have hA : Finite {a : Sp κ ⟶ Γ // a ≫ jΓ ≫ p = x ≫ j} := by
    have : Finite {a : Sp κ ⟶ Γ | a ≫ q = x} := hfin.to_subtype
    refine Finite.of_injective (β := {a : Sp κ ⟶ Γ | a ≫ q = x})
      (fun a => ⟨a.1, (cancel_mono j).1 (by rw [Category.assoc, ← hq]; exact a.2)⟩) ?_
    intro a b h
    simp only [Subtype.mk.injEq] at h
    exact Subtype.ext h
  have := Fintype.ofFinite {a : Sp κ ⟶ Γ // a ≫ jΓ ≫ p = x ≫ j}
  have : Finite {y : Sp κ ⟶ E₂ // y ≫ r = x} := finite_geometric_fiber_of_isFinite r x
  have := Fintype.ofFinite {y : Sp κ ⟶ E₂ // y ≫ r = x}
  have hS : Finite {e : Sp κ ⟶ E // e ≫ c ≫ q = x} :=
    Finite.of_injective (fun e => (⟨e.1 ≫ o, by rw [Category.assoc, ho]; exact e.2⟩ : {y // y ≫ r = x}))
      (fun a b h => Subtype.ext ((cancel_mono o).1 (by simpa using h)))
  have := Fintype.ofFinite {e : Sp κ ⟶ E // e ≫ c ≫ q = x}
  refine WeightOfPoints.hasWeights_of_pointwise eG φ _ (x ≫ j) _ _ ?_
  have s1 : ((DerivedArrowOver.u x).comp eV (x ≫ j) 0).comp (τ.comp ν (𝟙 X) 0) (x ≫ j) 0 =
      ∑ y : {y : Sp κ ⟶ E₂ // y ≫ r = x}, (DerivedArrowOver.u y.1).comp ((φ₀.comp β (r ≫ j) 0).comp ν (r ≫ j) 0) (x ≫ j) 0
        (by rw [← Category.assoc, y.2]) := by
    rw [← compAs _ τ ν (Category.comp_id _) (Category.comp_id _) (Category.comp_id _),
      compAs (DerivedArrowOver.u x) eV τ rfl (Category.comp_id j) (Category.comp_id _), hτ,
      ← compAs (DerivedArrowOver.u x) τ₀ β (Category.comp_id x) (Category.id_comp j) rfl,
      PointwiseEtaleTrace.pt_fib (PointwiseEtaleTrace.pt_of_isTr hφ₀ hτ₀) x, DerivedArrowOver.sum_comp_c3, DerivedArrowOver.sum_comp_c3]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [compAs (DerivedArrowOver.u y.1) φ₀ β y.2 rfl rfl,
      compAs (DerivedArrowOver.u y.1) _ ν (by rw [← Category.assoc, y.2]) (Category.comp_id _) (Category.comp_id _)]
  rw [s1]
  have s2 : (∑ y : {y : Sp κ ⟶ E₂ // y ≫ r = x}, (DerivedArrowOver.u y.1).comp ((φ₀.comp β (r ≫ j) 0).comp ν (r ≫ j) 0) (x ≫ j) 0
        (by rw [← Category.assoc, y.2])) = ∑ e : {e : Sp κ ⟶ E // e ≫ c ≫ q = x},
      ((w (e.1 (closedPoint κ)) : ℤ) : Λ) • (DerivedArrowOver.u (e.1 ≫ c)).comp (eG.comp φ (jΓ ≫ p) 0) (x ≫ j) 0
        (by simp only [Category.assoc, hq, reassoc_of% e.2]) := by
    symm
    refine Fintype.sum_of_injective (fun e => (⟨e.1 ≫ o, by rw [Category.assoc, ho]; exact e.2⟩ : {y // y ≫ r = x}))
      (fun a b h => Subtype.ext ((cancel_mono o).1 (by simpa using h))) _ _ ?_ ?_
    · intro y hy
      exact h0 y.1 y.2 fun e he => hy ⟨⟨e, by rw [← ho, ← Category.assoc, he, y.2]⟩, Subtype.ext he⟩
    · intro e
      exact (h1 e.1 e.2).symm
  rw [s2, ← Fintype.sum_fiberwise (fun e : {e : Sp κ ⟶ E // e ≫ c ≫ q = x} =>
    (⟨e.1 ≫ c, by simp only [Category.assoc, hq, reassoc_of% e.2]⟩ : {a : Sp κ ⟶ Γ // a ≫ jΓ ≫ p = x ≫ j}))]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine (Finset.sum_congr rfl fun e _ => congrArg (((w (e.1.1 (closedPoint κ)) : ℤ) : Λ) • ·)
    (PointwiseEtaleTrace.u_comp_congr (eG.comp φ (jΓ ≫ p) 0) (congrArg Subtype.val e.2) _ a.2)).trans ?_
  rw [← Finset.sum_smul]
  congr 1
  have ha : a.1 ≫ q = x := (cancel_mono j).1 (by rw [Category.assoc, ← hq]; exact a.2)
  have hF : Finite {e : Sp κ ⟶ E // e ≫ c = a.1} :=
    Finite.of_injective (fun e => (⟨e.1, by rw [← Category.assoc, e.2, ha]⟩ : {e : Sp κ ⟶ E // e ≫ c ≫ q = x}))
      (fun a b h => Subtype.ext (by simpa using h))
  have := Fintype.ofFinite {e : Sp κ ⟶ E // e ≫ c = a.1}
  simp only [GenericWeightSymmetry.weightedCoverWeight]
  rw [finsum_eq_sum_of_fintype, Int.cast_sum]
  exact Fintype.sum_equiv ⟨fun e => ⟨e.1.1, congrArg Subtype.val e.2⟩,
    fun e => ⟨⟨e.1, by rw [← Category.assoc, e.2, ha]⟩, Subtype.ext e.2⟩, fun e => rfl, fun e => rfl⟩ _ _
    fun e => rfl

end WeightOfTraceData
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace CorrespondenceWeightComposition

variable {Λ : Type} [CommRing Λ]

theorem u_comp_wmul_eq_smul {κ : Type} [Field κ] [IsAlgClosed κ] {E : SmallScheme₂} (w : LocallyConstant E ℤ) (e : Sp κ ⟶ E) :
    (DerivedArrowOver.u e).comp (LocallyConstantMultiplication.locallyConstantMul₂ Λ w) e 0 = ((w (e (closedPoint κ)) : ℤ) : Λ) • DerivedArrowOver.u e := by
  rw [← DerivedArrowOver.act_comp_u (DerivedArrowOver.u e) (LocallyConstantMultiplication.locallyConstantMul₂ Λ w) (add_zero (0:ℤ)), DegreeZeroClassAction.cohomology_zero_point_eq_smul_id ((DerivedArrowOver.u e).act _ 0),
    DerivedArrowOver.smul_comp, DerivedArrowOver.id_comp]
  erw [lcEquiv_act]
  congr 1
  simp [LocallyConstantMultiplication.locallyConstantMul₂]

theorem u_comp' {X Y Z : SmallScheme₂} (f : X ⟶ Y) (g : Y ⟶ Z) {fg : X ⟶ Z} (h : f ≫ g = fg) :
    (DerivedArrowOver.u (Λ := Λ) f).comp (DerivedArrowOver.u g) fg 0 h = DerivedArrowOver.u fg := DerivedArrowOver.cst_comp _ h

end CorrespondenceWeightComposition

theorem wtU (Λ : Type) [CommRing Λ] : EtaleCoverWeightTransfer.WtU Λ := by
  intro κ _ _ X V G Γ f _ j _ _ p _ hp jΓ _ q hq hfin E E₂ c _ _ o _ r _ _ ho w Eb i _ h _ hih hr JV JG JE eV eG eE
    heV heG heE ψ hψ ω hω P φ hφ Eb₂ i₂ _ pb₂ _ hpb₂ hw₂ hr₂ J₂ e₂ he₂ JU φ₂ τ P₀ φ₀ τ₀ β hφ₂ hφ₀ hτ₀ hβ hc₁ hc₂
    Eb₃ i₃ _ h₃ π₃ _ _ hi₃ hi₃π hπh hr₃ hrπ JE₃ JE' e₃ e' he₃ he' ζ ζ₃ κ₂ hζ hζ₃ hζe hζ₃e hκ M ν hM hν x hx
  have hm : r ≫ j = i₂ ≫ pb₂ := hw₂.symm
  refine WeightOfTraceData.weightedTrace_weights hq c o r ho w eV eG φ τ φ₀ hφ₀ τ₀ hτ₀ β hc₂ ν x hm (hfin x hx) ?_ ?_
  · intro e he
    have hx' : (e ≫ i₃ ≫ π₃) ≫ pb₂ = x ≫ j := by
      simp only [Category.assoc, hπh, reassoc_of% hi₃, reassoc_of% hih, hq, reassoc_of% he]
    have hE : (e ≫ i₃) ≫ h₃ = e ≫ i := by rw [Category.assoc, hi₃]
    have hEh : (e ≫ i) ≫ h = e ≫ c ≫ jΓ := by rw [Category.assoc, hih]
    have k1 : (DerivedArrowOver.u (e ≫ o)).comp (e₂.comp κ₂ i₂ 0) (e ≫ i₃ ≫ π₃) 0 (by rw [Category.assoc, hi₃π]) =
        (DerivedArrowOver.u e).comp e' (e ≫ i₃ ≫ π₃) 0 := by
      rw [← CorrespondenceWeightComposition.u_comp' e o rfl,
        WeightOfTraceData.compAs (DerivedArrowOver.u e) (DerivedArrowOver.u o) (e₂.comp κ₂ i₂ 0) rfl hi₃π.symm (by rw [Category.assoc, hi₃π]),
        ← WeightOfTraceData.compAs (DerivedArrowOver.u o) e₂ κ₂ hi₃π.symm (Category.comp_id i₂) (Category.comp_id _),
        show ((DerivedArrowOver.u o).comp e₂ (i₃ ≫ π₃) 0 hi₃π.symm).comp κ₂ (i₃ ≫ π₃) 0 = e' from hκ]
    have k2 : ((DerivedArrowOver.u e).comp e₃ (e ≫ i₃) 0).comp ((ζ₃.comp ω h₃ 0).comp ψ (h₃ ≫ h) 0) (e ≫ c ≫ jΓ) 0
        (by simp only [Category.assoc, reassoc_of% hi₃, hih]) =
        ((w (e (closedPoint κ)) : ℤ) : Λ) • (DerivedArrowOver.u (e ≫ c)).comp eG (e ≫ c ≫ jΓ) 0 := by
      rw [← WeightOfTraceData.compAs _ (ζ₃.comp ω h₃ 0) ψ hE rfl hEh,
        ← WeightOfTraceData.compAs _ ζ₃ ω hE (Category.comp_id h₃) (Category.comp_id _),
        WeightOfTraceData.compAs (DerivedArrowOver.u e) e₃ ζ₃ rfl hi₃ hE, hζ₃e,
        WeightOfTraceData.compAs (DerivedArrowOver.u e) eE ω rfl (Category.comp_id i) (Category.comp_id _), hω,
        ← WeightOfTraceData.compAs (DerivedArrowOver.u e) (LocallyConstantMultiplication.locallyConstantMul₂ Λ w) eE (Category.comp_id e) (Category.id_comp i) rfl,
        CorrespondenceWeightComposition.u_comp_wmul_eq_smul, DerivedArrowOver.smul_comp, DerivedArrowOver.smul_comp,
        WeightOfTraceData.compAs (DerivedArrowOver.u e) eE ψ rfl rfl hEh, hψ,
        ← WeightOfTraceData.compAs (DerivedArrowOver.u e) (DerivedArrowOver.u c) eG rfl hih.symm (Category.assoc _ _ _), CorrespondenceWeightComposition.u_comp' e c rfl]
    rw [← hc₁, WeightOfTraceData.compAs e₂ φ₂ ν rfl (Category.comp_id _) (Category.comp_id _), hν,
      ← WeightOfTraceData.compAs e₂ κ₂ M (Category.comp_id i₂) (Category.id_comp pb₂) rfl,
      ← WeightOfTraceData.compAs (DerivedArrowOver.u (e ≫ o)) (e₂.comp κ₂ i₂ 0) M (by rw [Category.assoc, hi₃π]) rfl hx', k1, ← hζe,
      ← WeightOfTraceData.compAs (DerivedArrowOver.u e) e₃ ζ rfl rfl (Category.assoc _ _ _),
      WeightOfTraceData.compAs _ ζ M (Category.assoc _ _ _) rfl hx', hM,
      ← WeightOfTraceData.compAs ((DerivedArrowOver.u e).comp e₃ (e ≫ i₃) 0) ((ζ₃.comp ω h₃ 0).comp ψ (h₃ ≫ h) 0) φ
        (show (e ≫ i₃) ≫ h₃ ≫ h = e ≫ c ≫ jΓ by simp only [Category.assoc, reassoc_of% hi₃, hih])
        (show (h₃ ≫ h) ≫ p = π₃ ≫ pb₂ by rw [hπh, Category.assoc])
        (show (e ≫ c ≫ jΓ) ≫ p = x ≫ j by simp only [Category.assoc, hq, reassoc_of% he]),
      k2, DerivedArrowOver.smul_comp, WeightOfTraceData.compAs (DerivedArrowOver.u (e ≫ c)) eG φ (Category.assoc _ _ _) rfl
        (show (e ≫ c ≫ jΓ) ≫ p = x ≫ j by simp only [Category.assoc, hq, reassoc_of% he])]
  · intro y hy hne
    have H := WeightedTraceVanishing.wt_h0 o i₂ hw₂ hi₃π e₂ e' he' φ₂ φ₀ β hc₁ κ₂ M ν hν x y hy hne
    generalize hg : i₂ ≫ pb₂ = m at hm ⊢
    subst hm
    exact H

end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles

theorem symK_holds (Λ : Type) [CommRing Λ] (l : ℕ) : GenericWeightSymmetry.FieldFunctionalSymmetry Λ l := by
  intro k _
  exact genericWeightSymmetry_of_traceWeights Λ l (wtDet Λ l k) (weightBaseChange_holds Λ) (wtU Λ) k

end NearbyCycles
end
end

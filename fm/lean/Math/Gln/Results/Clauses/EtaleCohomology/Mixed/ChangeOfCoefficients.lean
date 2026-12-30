import Gln.Results.Clauses.EtaleCohomology.Mixed.GeometricSteps

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Abelian Function EtaleCohomologyTheory

namespace MainClauses.ArithmeticGeometry.Mixed

namespace ChangeOfCoefficients

theorem kernel_iso {C : Type*} [Category* C] [Abelian C] {A A' B Q Q' : C} {a : A ⟶ B} {a' : A' ⟶ B} {g : B ⟶ Q} {g' : B ⟶ Q'} {w : a ≫ g = 0} {w' : a' ≫ g' = 0}
    (h : (ShortComplex.mk a g w).ShortExact) (h' : (ShortComplex.mk a' g' w').ShortExact) (m : Q' ≅ Q) (hm : g' ≫ m.hom = g) :
    ∃ e : A ≅ A', e.hom ≫ a' = a := by
  have : Mono a := h.mono_f
  have : Mono a' := h'.mono_f
  obtain ⟨u, hu⟩ := h'.exact.lift' a (show a ≫ g' = 0 by rw [← cancel_mono m.hom, Category.assoc, hm, w, zero_comp])
  obtain ⟨v, hv⟩ := h.exact.lift' a' (show a' ≫ g = 0 by rw [← hm, reassoc_of% w', zero_comp])
  change A ⟶ A' at u
  change A' ⟶ A at v
  change u ≫ a' = a at hu
  change v ≫ a = a' at hv
  exact ⟨⟨u, v, by rw [← cancel_mono a, Category.assoc, hv, hu, Category.id_comp], by rw [← cancel_mono a', Category.assoc, hu, hv, Category.id_comp]⟩, hu⟩

variable {Λ Λ' : Type} [CommRing Λ] [CommRing Λ'] {σ : Λ →+* Λ'} {X Y : Scheme.{0}}

abbrev ι (U : X.Opens) (F : Sh Λ X) : (sub Λ U).obj F ⟶ F := (subι Λ U).app F

theorem ι_nat (U : X.Opens) {F G : Sh Λ X} (a : F ⟶ G) : (sub Λ U).map a ≫ ι U G = ι U F ≫ a := (subι Λ U).naturality a

theorem exists_iso (S : St_Sub Λ) (S' : St_Sub Λ') (U : X.Opens) {F : Sh Λ' X} {G : Sh Λ X} (t : (restrictScalarsSheaf σ X).obj F ≅ G) :
    ∃ e : (restrictScalarsSheaf σ X).obj ((sub Λ' U).obj F) ≅ (sub Λ U).obj G, e.hom ≫ ι U G = (restrictScalarsSheaf σ X).map (ι U F) ≫ t.hom := by
  let i := (Scheme.IdealSheafData.vanishingIdeal U.compl).subschemeι
  have hi : Set.range i = (U : Set X)ᶜ := by simp [i]
  obtain ⟨w, h⟩ := S.exact i U ((restrictScalarsSheaf σ X).obj F) hi
  obtain ⟨w', h'⟩ := S'.exact i U F hi
  obtain ⟨e, he⟩ := kernel_iso (a := (restrictScalarsSheaf σ X).map (ι U F)) (a' := ι U ((restrictScalarsSheaf σ X).obj F)) (h'.map_of_exact (restrictScalarsSheaf σ X)) h ((push Λ i).mapIso ((pullbackRestrictScalarsIso σ i).app F)) (pullbackRestrictScalarsIso_unit₂ σ i F)
  exact ⟨e ≪≫ (sub Λ U).mapIso t, by rw [Iso.trans_hom, Functor.mapIso_hom, Category.assoc, ι_nat, reassoc_of% he]⟩

theorem pull_apply (γ : Y ⟶ X) (U : X.Opens) (V : Y.Opens) (M : ModuleCat.{0} Λ) (i : ℕ) (x : RelativeEtaleCohomology₂ U M i) :
    RelativeEtaleCohomology₂.pull γ U V M i x = (Ext.mk₀ ((constantSheafPullbackIso Λ γ).inv.app (ModuleCat.of Λ Λ))).comp
      ((x.mapExactFunctor (pb Λ γ)).comp (Ext.mk₀ (subPull γ U V _ ≫ (sub Λ V).map ((constantSheafPullbackIso Λ γ).hom.app M))) (add_zero i)) (zero_add i) :=
  Ext.comp_assoc _ _ _ (zero_add i) (add_zero i) (by omega)

theorem pull_ι (S : St_Sub Λ) (γ : Y ⟶ X) (U : X.Opens) (V : Y.Opens) (h : γ ⁻¹ᵁ U ≤ V) {F : Sh Λ X} {G : Sh Λ Y} (a : (pb Λ γ).obj F ⟶ G) :
    (subPull γ U V F ≫ (sub Λ V).map a) ≫ ι V G = (pb Λ γ).map (ι U F) ≫ a := by
  rw [Category.assoc, ι_nat, ← Category.assoc]
  exact congrArg (· ≫ a) (S.spec γ U V F h)

theorem square (S : St_Sub Λ) (S' : St_Sub Λ') (γ : Y ⟶ X) (U : X.Opens) (V : Y.Opens) (h : γ ⁻¹ᵁ U ≤ V) {F : Sh Λ' X} {G : Sh Λ X} {F₁ : Sh Λ' Y} {G₁ : Sh Λ Y}
    {t : (restrictScalarsSheaf σ X).obj F ⟶ G} {t₁ : (restrictScalarsSheaf σ Y).obj F₁ ⟶ G₁} {e : (restrictScalarsSheaf σ X).obj ((sub Λ' U).obj F) ⟶ (sub Λ U).obj G}
    {e₁ : (restrictScalarsSheaf σ Y).obj ((sub Λ' V).obj F₁) ⟶ (sub Λ V).obj G₁} (he : e ≫ ι U G = (restrictScalarsSheaf σ X).map (ι U F) ≫ t) (he₁ : e₁ ≫ ι V G₁ = (restrictScalarsSheaf σ Y).map (ι V F₁) ≫ t₁)
    {a : (pb Λ' γ).obj F ⟶ F₁} {b : (pb Λ γ).obj G ⟶ G₁} {τ : (pb Λ γ).obj ((restrictScalarsSheaf σ X).obj F) ⟶ (restrictScalarsSheaf σ Y).obj ((pb Λ' γ).obj F)}
    {τ' : (pb Λ γ).obj ((restrictScalarsSheaf σ X).obj ((sub Λ' U).obj F)) ⟶ (restrictScalarsSheaf σ Y).obj ((pb Λ' γ).obj ((sub Λ' U).obj F))}
    (hτ : (pb Λ γ).map ((restrictScalarsSheaf σ X).map (ι U F)) ≫ τ = τ' ≫ (restrictScalarsSheaf σ Y).map ((pb Λ' γ).map (ι U F))) (H : τ ≫ (restrictScalarsSheaf σ Y).map a ≫ t₁ = (pb Λ γ).map t ≫ b) :
    τ' ≫ (restrictScalarsSheaf σ Y).map (subPull γ U V F ≫ (sub Λ' V).map a) ≫ e₁ = (pb Λ γ).map e ≫ subPull γ U V G ≫ (sub Λ V).map b := by
  have : Mono (ι V G₁) := S.mono V G₁
  rw [← cancel_mono (ι V G₁), Category.assoc ((pb Λ γ).map e), pull_ι S γ U V h, ← Functor.map_comp_assoc, he, Category.assoc, Category.assoc, he₁,
    ← Functor.map_comp_assoc, pull_ι S' γ U V h, Functor.map_comp_assoc, ← reassoc_of% hτ, H, Functor.map_comp_assoc]

theorem main (S : St_Sub Λ) (S' : St_Sub Λ') {N : ModuleCat.{0} Λ} {M : ModuleCat.{0} Λ'} (r : RestrictScalarsIdentification σ N M) :
    ∃ e : ∀ {X : Scheme.{0}} (U : X.Opens) (i : ℕ), RelativeEtaleCohomology₂ U M i ≃+ RelativeEtaleCohomology₂ U N i,
      ∀ {X Y : Scheme.{0}} (γ : Y ⟶ X) (U V i x), γ ⁻¹ᵁ U ≤ V → e V i (RelativeEtaleCohomology₂.pull γ U V _ i x) = RelativeEtaleCohomology₂.pull γ U V _ i (e U i x) := by
  choose e he using fun (X : Scheme.{0}) (U : X.Opens) => exists_iso S S' U (r.sh X)
  refine ⟨fun {X} U i => AddEquiv.ofBijective (AddMonoidHom.mk' (fun x : RelativeEtaleCohomology₂ U M i => ((Ext.mk₀ (restrictScalarsUnit σ X)).comp
    ((x.mapExactFunctor (restrictScalarsSheaf σ X)).comp (Ext.mk₀ (e X U).hom) (add_zero i)) (zero_add i) : RelativeEtaleCohomology₂ U N i))
      fun x y => by rw [Ext.mapExactFunctor_add, Ext.add_comp, Ext.comp_add]) ?_, fun {X Y} γ U V i x h => ?_⟩
  · convert (bijective_ext_comp_mk_iso (e X U) i).comp (bijective_ext_restrictScalars σ _ i) using 1
    exact funext fun x => (Ext.comp_assoc _ _ _ (zero_add i) (add_zero i) (by omega)).symm
  · rw [pull_apply, pull_apply]
    exact ext_mapExactFunctor_pullback_square (restrictScalarsSheaf σ X) (pb Λ γ) (pb Λ' γ) (restrictScalarsSheaf σ Y) (pullbackRestrictScalarsIso σ γ) _ _ _ _ _ _ _ _ (constantSheafPullbackIso_restrictScalarsUnit γ)
      (square S S' γ U V h (he X U) (he Y V) ((pullbackRestrictScalarsIso σ γ).hom.naturality _) (restrictScalars_constantSheafPullbackIso_comm r γ)) x

end ChangeOfCoefficients

theorem chg : OpenClosedFunctorLaws → RelativeCohomologyLawsAllRings → St_Chg := fun hS _ ℓ _ n => by
  refine ⟨fun U i => ?_, ChangeOfCoefficients.main (hS _) (hS _) (zmodPowRestrictScalars ℓ n)⟩
  obtain ⟨e, -⟩ := ChangeOfCoefficients.main (hS _) (hS _) (zmodPowRestrictScalars ℓ 0)
  have : Subsingleton (ZMod (ℓ ^ 0)) := ZMod.subsingleton_iff.2 (pow_zero ℓ)
  have : Subsingleton (RelativeEtaleCohomology₂ U (ModuleCat.of (ZMod (ℓ ^ 0)) (ZMod (ℓ ^ 0))) i) := Module.subsingleton (ZMod (ℓ ^ 0)) _
  exact (e U i).surjective.subsingleton

end MainClauses.ArithmeticGeometry.Mixed

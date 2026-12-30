import Gln.Results.Clauses.EtaleCohomology.Mixed.ExtTransport

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Abelian Opposite Function EtaleCohomologyTheory

namespace MainClauses.ArithmeticGeometry.Mixed

namespace Rel

open Tr

section

variable {Λ : Type} [CommRing Λ] {X Y Z : Scheme.{0}}

def ι (U : X.Opens) (F : Sh Λ X) : (sub Λ U).obj F ⟶ F := (subι Λ U).app F

def cp (γ : Y ⟶ X) (M : ModuleCat.{0} Λ) : (pb Λ γ).obj ((cst Λ X).obj M) ≅ (cst Λ Y).obj M := (constantSheafPullbackIso Λ γ).app M

def pullbackCompIsoApp {δ : Z ⟶ Y} {γ : Y ⟶ X} {t : Z ⟶ X} (h : δ ≫ γ = t) (F : Sh Λ X) : (pb Λ δ).obj ((pb Λ γ).obj F) ≅ (pb Λ t).obj F := (pbComp Λ δ γ t h).app F

def κ (γ : Y ⟶ X) (U : X.Opens) (V : Y.Opens) (M : ModuleCat.{0} Λ) : (pb Λ γ).obj ((sub Λ U).obj ((cst Λ X).obj M)) ⟶ (sub Λ V).obj ((cst Λ Y).obj M) :=
  subPull γ U V _ ≫ (sub Λ V).map (cp γ M).hom

theorem ι_nat (U : X.Opens) {F F' : Sh Λ X} (a : F ⟶ F') : (sub Λ U).map a ≫ ι U F' = ι U F ≫ a := (subι Λ U).naturality a

theorem cp_hom_naturality (γ : Y ⟶ X) {M N : ModuleCat.{0} Λ} (a : M ⟶ N) : (cp γ M).hom ≫ (cst Λ Y).map a = (pb Λ γ).map ((cst Λ X).map a) ≫ (cp γ N).hom :=
  ((constantSheafPullbackIso Λ γ).hom.naturality a).symm

theorem pc_nat {δ : Z ⟶ Y} {γ : Y ⟶ X} {t : Z ⟶ X} (h : δ ≫ γ = t) {F F' : Sh Λ X} (a : F ⟶ F') :
    (pullbackCompIsoApp h F).hom ≫ (pb Λ t).map a = (pb Λ δ).map ((pb Λ γ).map a) ≫ (pullbackCompIsoApp h F').hom := ((pbComp Λ δ γ t h).hom.naturality a).symm

theorem pullbackCompIsoApp_cp {δ : Z ⟶ Y} {γ : Y ⟶ X} {t : Z ⟶ X} (h : δ ≫ γ = t) (M : ModuleCat.{0} Λ) :
    (pullbackCompIsoApp h _).hom ≫ (cp t M).hom = (pb Λ δ).map (cp γ M).hom ≫ (cp δ M).hom := (constantSheafPullbackIso_comp_app Λ δ γ t h M).symm

theorem cjL_bijective {A A' B B' : Sh Λ X} (a : A ≅ A') {b : B ⟶ B'} (_ : IsIso b) (i : ℕ) : Bijective (extConjLinear Λ a.inv b i) := cj_bijective a.inv b

variable (S : St_Sub Λ)
include S

theorem κ_ι (γ : Y ⟶ X) {U : X.Opens} {V : Y.Opens} (h : γ ⁻¹ᵁ U ≤ V) (M : ModuleCat.{0} Λ) : κ γ U V M ≫ ι V _ = (pb Λ γ).map (ι U _) ≫ (cp γ M).hom := by
  have e : subPull γ U V ((cst Λ X).obj M) ≫ ι V _ = (pb Λ γ).map (ι U _) := S.spec γ U V _ h
  rw [κ, Category.assoc, ι_nat, ← Category.assoc, e]

theorem κ_nat (γ : Y ⟶ X) {U : X.Opens} {V : Y.Opens} (h : γ ⁻¹ᵁ U ≤ V) {M N : ModuleCat.{0} Λ} (a : M ⟶ N) :
    κ γ U V M ≫ (sub Λ V).map ((cst Λ Y).map a) = (pb Λ γ).map ((sub Λ U).map ((cst Λ X).map a)) ≫ κ γ U V N := by
  have : Mono (ι V ((cst Λ Y).obj N)) := S.mono V _
  rw [← cancel_mono (ι V ((cst Λ Y).obj N)), Category.assoc, Category.assoc, ι_nat, κ_ι S γ h, ← Category.assoc, κ_ι S γ h, Category.assoc, cp_hom_naturality,
    ← Category.assoc, ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp, ι_nat]

theorem κ_comp {δ : Z ⟶ Y} {γ : Y ⟶ X} {t : Z ⟶ X} (e : δ ≫ γ = t) {U : X.Opens} {V : Y.Opens} {W : Z.Opens} (h : γ ⁻¹ᵁ U ≤ V) (h' : δ ⁻¹ᵁ V ≤ W)
    (h'' : t ⁻¹ᵁ U ≤ W) (M : ModuleCat.{0} Λ) : (pullbackCompIsoApp e _).hom ≫ κ t U W M = (pb Λ δ).map (κ γ U V M) ≫ κ δ V W M := by
  have : Mono (ι W ((cst Λ Z).obj M)) := S.mono W _
  rw [← cancel_mono (ι W ((cst Λ Z).obj M)), Category.assoc, Category.assoc, κ_ι S t h'', κ_ι S δ h', ← Category.assoc, pc_nat, Category.assoc, pullbackCompIsoApp_cp,
    ← Category.assoc, ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp, κ_ι S γ h]

theorem κ_iso (γ : Y ⟶ X) (U : X.Opens) (M : ModuleCat.{0} Λ) : IsIso (κ γ U (γ ⁻¹ᵁ U) M) := by
  obtain ⟨e, he⟩ := S.iso γ U
  have : IsIso (subPull γ U (γ ⁻¹ᵁ U) ((cst Λ X).obj M)) := he _ ▸ (e.app _).isIso_hom
  rw [κ]
  infer_instance

end

variable {k : CharactersWithLocalConditions.Fld} {ℓ : ℕ} [Fact ℓ.Prime] {X Y Z : Scheme.{0}} (H : RelativeCohomologyLaws ℤ_[ℓ])

theorem bcMap_preimage_fibreOpen_le {f : X ⟶ Spec (.of k)} {f' : Y ⟶ Spec (.of k)} (π : Y ⟶ X) (h : π ≫ f = f') {U V} (e : π ⁻¹ᵁ U ≤ V) :
    UnitarySimilitudeShimura.bcMap _ π h ⁻¹ᵁ fibreOpen f U ≤ fibreOpen f' V := (bcMap_preimage_fibreOpen π h U).le.trans fun _ hx => e hx

theorem triple (f : X ⟶ Spec (.of k)) {i : Z ⟶ X} {V' V W} (h : IsTriple i V' V W) :
    IsTriple (UnitarySimilitudeShimura.bcMap (algebraMap k CharactersWithLocalConditions.Qb) i (rfl : i ≫ f = i ≫ f)) (fibreOpen f V') (fibreOpen f V) (fibreOpen (i ≫ f) W) := by
  refine ⟨MorphismProperty.of_isPullback (isPullback_bcMap₂ i rfl) h.1, ?_, ?_⟩
  · rw [range_bcMap₂]
    exact congrArg (fun T : Set X => (pullback.fst f _ : fibre f ⟶ X) ⁻¹' T) h.2.1
  · rw [bcMap_preimage_fibreOpen, h.2.2]

theorem galAct_ext_iso_etaleCohomologyTower (E : St_Ext) (f : X ⟶ Spec (.of k)) (i) : ((galAct f ℓ).ext (one _ X) (constantZModSheaves ℓ X) i).Iso (etaleCohomologyTower f ℓ i) :=
  ⟨fun n => extConjLinear ℤ_[ℓ] (cp (pullback.fst f _) _).inv (cp (pullback.fst f _) (Zn ℓ n)).hom i,
    ⟨(E (galAct f ℓ)).lawful _ _ _, etaleCohomologyTower_lawful ℓ i f, fun h x => cj_comp_mk_eq _ (cp_hom_naturality _ (Zn.r h)) x, fun g n x =>
      cj_cj_mapExactFunctor (pullbackCompIsoApp (gal_fst f g) _) (cp _ _) (cp _ _) (cp (gal f g) _) (pullbackCompIsoApp_cp _ _) (pullbackCompIsoApp_cp (gal_fst f g) (Zn ℓ n)) x⟩,
    fun n => cjL_bijective (cp (pullback.fst f _) _) (cp (pullback.fst f _) (Zn ℓ n)).isIso_hom i⟩

include H

theorem lawful (f : X ⟶ Spec (.of k)) (U i) : (relTower f U ℓ i).Lawful where
  refl n x := (congrArg (RelativeEtaleCohomology₂.map _ · i x) (zn_r_refl n)).trans (H.map_id _ _ i x)
  trans h h' x := (H.map_comp _ _ _ i x).symm.trans (congrArg (RelativeEtaleCohomology₂.map _ · i x) (zn_r_comp h h'))
  act g _ _ h x := (H.pull_map (gal f g) _ _ (Zn.r h) i x (gal_preimage U g).le).symm

theorem pull {f : X ⟶ Spec (.of k)} {f' : Y ⟶ Spec (.of k)} (π : Y ⟶ X) (h : π ≫ f = f') (U V i) (e : π ⁻¹ᵁ U ≤ V) :
    (relTower f U ℓ i).IsHom (relTower f' V ℓ i) (relPull f ℓ π h U V i) where
  left := lawful H _ _ _
  right := lawful H _ _ _
  red r x := (H.pull_map _ _ _ (Zn.r r) i x (bcMap_preimage_fibreOpen_le π h e)).symm
  act g n x := (H.pull_comp _ _ _ _ _ _ i x (gal_preimage U g).le (bcMap_preimage_fibreOpen_le π h e)).symm.trans
    ((congrArg (RelativeEtaleCohomology₂.pull · _ _ (Zn ℓ n) i x) (gal_comp_bcMap π h g).symm).trans (H.pull_comp _ _ _ _ _ _ i x (bcMap_preimage_fibreOpen_le π h e) (gal_preimage V g).le))

theorem forget (f : X ⟶ Spec (.of k)) (U i) : (relTower f U ℓ i).IsHom (etaleCohomologyTower f ℓ i) fun _ => RelativeEtaleCohomology₂.forget _ _ i where
  left := lawful H _ _ _
  right := etaleCohomologyTower_lawful ℓ i f
  red r x := (H.forget_map _ (Zn.r r) i x).symm
  act g _ x := H.forget_pull _ _ _ _ i x (gal_preimage U g).le

theorem ext_rel (S : St_Sub ℤ_[ℓ]) (E : St_Ext) (f : X ⟶ Spec (.of k)) (U i) :
    ((galAct f ℓ).ext (one _ X) (constantZModSheaves ℓ X ⋙ sub _ U) i).Iso (relTower f U ℓ i) :=
  ⟨fun n => extConjLinear ℤ_[ℓ] (cp (pullback.fst f _) _).inv (κ (pullback.fst f _) U (fibreOpen f U) (Zn ℓ n)) i,
    ⟨(E (galAct f ℓ)).lawful _ _ _, lawful H f U i, fun h x => cj_comp_mk_eq _ (κ_nat S _ le_rfl (Zn.r h)) x, fun g n x =>
      cj_cj_mapExactFunctor (pullbackCompIsoApp (gal_fst f g) _) (cp _ _) (cp _ _) (cp (gal f g) _) (pullbackCompIsoApp_cp _ _) (κ_comp S (gal_fst f g) le_rfl (gal_preimage U g).le le_rfl (Zn ℓ n)) x⟩,
    fun n => cjL_bijective (cp (pullback.fst f _) _) (κ_iso S (pullback.fst f _) U (Zn ℓ n)) i⟩

theorem relative_cohomology_exact (L : EtaleTripleLongExactSequence) (f : X ⟶ Spec (.of k)) (i : Z ⟶ X) (V' V W) (h : IsTriple i V' V W) :
    ∃ δ : ∀ m n, (relTower (i ≫ f) W ℓ m).M n →ₗ[ℤ_[ℓ]] (relTower f V' ℓ (m + 1)).M n, (∀ n, Injective (relPull f ℓ (𝟙 X) (Category.id_comp f) V' V 0 n)) ∧
      ∀ m, (relTower (i ≫ f) W ℓ m).IsHom _ (δ m) ∧ ∀ n, Exact (relPull f ℓ (𝟙 X) (Category.id_comp f) V' V m n) (relPull f ℓ i rfl V W m n) ∧
        Exact (relPull f ℓ i rfl V W m n) (δ m n) ∧ Exact (δ m n) (relPull f ℓ (𝟙 X) (Category.id_comp f) V' V (m + 1) n) := by
  obtain ⟨δ, hδ⟩ := L ℤ_[ℓ]
  obtain ⟨h₁, h₂, h₃⟩ := hδ _ _ _ _ (triple f h)
  have e (m n) : relPull f ℓ (𝟙 X) (Category.id_comp f) V' V m n = RelativeEtaleCohomology₂.pull (𝟙 _) (fibreOpen f V') (fibreOpen f V) (Zn ℓ n) m :=
    congrArg (RelativeEtaleCohomology₂.pull · _ _ (Zn ℓ n) m) (bcMap_id₂ _)
  refine ⟨fun m n => δ (UnitarySimilitudeShimura.bcMap (algebraMap k CharactersWithLocalConditions.Qb) i (rfl : i ≫ f = i ≫ f)) (fibreOpen f V') (fibreOpen f V) (fibreOpen (i ≫ f) W) (Zn ℓ n) m,
    fun n => ?_, fun m => ⟨⟨lawful H _ _ _, lawful H _ _ _, fun r x => (h₂ (Zn.r r) m x).symm, fun g n x =>
      h₃ _ _ _ _ (triple f h) (gal f g) (gal (i ≫ f) g) (gal_comp_bcMap i rfl g) (gal_preimage V g).le (gal_preimage V' g).le (Zn ℓ n) m x⟩, fun n => ?_⟩⟩
  · rw [e]
    exact (h₁ _).1
  · rw [e, e]
    exact (h₁ _).2 m

omit H in
theorem variety (Y : Variety k) (i) :
    (etaleCohomologyTower Y.g ℓ i).IsFinite ∧ (etaleCohomologyTower Y.g ℓ i).Lifts ∧ (2 * Y.d < i → ∀ n, Subsingleton ((etaleCohomologyTower Y.g ℓ i).M n)) := by
  have hf := sp_pullback_snd_spm Y.variety.sp (algebraMap k CharactersWithLocalConditions.Qb)
  refine ⟨fun n => allFin_of_smoothProper hf n i, ?_, fun h n => TorsionEtaleCohomology.torsionCohomology_subsingleton_of_SP hf n i h⟩
  obtain ⟨N, hN⟩ := (allFin_of_smoothProper (l := ℓ) hf).lift i
  refine ⟨N, fun n y => ?_⟩
  obtain ⟨x, hx⟩ := hN n y
  exact ⟨⟨x.1, (mem_lim ℓ (etaleCohomologyTower Y.g ℓ i) _).2 x.2⟩, hx⟩

end Rel

open Tr in
theorem rels : OpenClosedFunctorLaws → RelativeCohomologyLawsAllRings → EtaleTripleLongExactSequence → St_Ext → TowerLimitLaws → St_Rels := fun S H L E _ _ ℓ _ =>
  { preimage := fun π h U => ⟨bcMap_preimage_fibreOpen π h U, isPullback_bcMap₂ π h, fun g => ⟨gal_preimage U g, gal_comp_bcMap π h g⟩⟩
    pull := Rel.pull (H _)
    forget := Rel.forget (H _)
    top := fun f i => ⟨⟨_, Rel.forget (H _) f ⊤ i, fun _ => (H _).top _ _ i rfl⟩, spaceEquiv ℓ i f, spaceEquiv_map ℓ i f⟩
    ext := fun f U i => ⟨Rel.ext_rel (H _) (S _) E f U i, Rel.galAct_ext_iso_etaleCohomologyTower E f i⟩
    variety := Rel.variety
    longExactSequence₃ := Rel.relative_cohomology_exact (H _) L }

end MainClauses.ArithmeticGeometry.Mixed

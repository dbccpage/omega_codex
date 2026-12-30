import Gln.Results.Clauses.EtaleCohomology.Mixed.GeometricSteps
import Gln.Reciprocity.AllWeights.EtaleCohomology.KisinLocalConstancy.IntegralCohomologyFunctor

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Abelian Opposite Function EtaleCohomologyTheory

namespace MainClauses.ArithmeticGeometry.Mixed.Tr

section

variable {C D D' E : Type 1} [Category.{1} C] [Category.{1} D] [Category.{1} D'] [Category.{1} E] [Abelian C] [Abelian D] [Abelian D'] [Abelian E]
  [HasExt.{0} C] [HasExt.{0} D] [HasExt.{0} D'] [HasExt.{0} E] {i : ℕ}

def cj {A A' B B' : C} (a : A' ⟶ A) (b : B ⟶ B') (x : Ext.{0} A B i) : Ext.{0} A' B' i :=
  ((Ext.mk₀ a).comp x (zero_add i)).comp (Ext.mk₀ b) (add_zero i)

theorem extPrePostComp_extPrePostComp {A A' A'' B B' B'' : C} (a : A' ⟶ A) (a' : A'' ⟶ A') (b : B ⟶ B') (b' : B' ⟶ B'') (x : Ext.{0} A B i) :
    cj a' b' (cj a b x) = cj (a' ≫ a) (b ≫ b') x := by simp [cj]

theorem prePostComp_id {A B : C} (x : Ext.{0} A B i) : cj (𝟙 A) (𝟙 B) x = x := by simp [cj]

theorem cj_comp_mk {A A' B B' B'' : C} (a : A' ⟶ A) (b : B ⟶ B') (b' : B' ⟶ B'') (x : Ext.{0} A B i) :
    (cj a b x).comp (Ext.mk₀ b') (add_zero i) = cj a (b ≫ b') x := by simp [cj]

theorem cj_of_comp_mk {A A' B B' B'' : C} (a : A' ⟶ A) (b : B ⟶ B') (b' : B' ⟶ B'') (x : Ext.{0} A B i) :
    cj a b' (x.comp (Ext.mk₀ b) (add_zero i)) = cj a (b ≫ b') x := by simp [cj]

theorem cj_comp_mk_eq {A A' B B₁ B₂ B' : C} (a : A' ⟶ A) {b : B ⟶ B₁} {b' : B₁ ⟶ B'} {c : B ⟶ B₂} {c' : B₂ ⟶ B'} (h : b ≫ b' = c ≫ c') (x : Ext.{0} A B i) :
    (cj a b x).comp (Ext.mk₀ b') (add_zero i) = cj a c' (x.comp (Ext.mk₀ c) (add_zero i)) := by rw [cj_comp_mk, cj_of_comp_mk, h]

theorem cj_bijective {A A' B B' : C} (a : A' ⟶ A) (b : B ⟶ B') [IsIso a] [IsIso b] : Bijective (cj (i := i) a b) :=
  bijective_iff_has_inverse.2 ⟨cj (inv a) (inv b), fun x => by simp [extPrePostComp_extPrePostComp, prePostComp_id], fun x => by simp [extPrePostComp_extPrePostComp, prePostComp_id]⟩

def extConjLinear (R : Type) [CommRing R] [Linear R C] {A A' B B' : C} (a : A' ⟶ A) (b : B ⟶ B') (i : ℕ) : Ext.{0} A B i →ₗ[R] Ext.{0} A' B' i :=
  (Ext.mk₀ b).postcompOfLinear R _ (add_zero i) ∘ₗ (Ext.mk₀ a).precompOfLinear R _ (zero_add i)

variable {F F₁ : C ⥤ D} [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] [F₁.Additive] [PreservesFiniteLimits F₁] [PreservesFiniteColimits F₁]
  {G : D ⥤ E} [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  {F' : C ⥤ D'} [F'.Additive] [PreservesFiniteLimits F'] [PreservesFiniteColimits F']
  {G' : D' ⥤ E} [G'.Additive] [PreservesFiniteLimits G'] [PreservesFiniteColimits G']
  {H : C ⥤ E} [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
  {R : D ⥤ C} [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]

theorem mapExactFunctor_cj {A A' B B' : C} (a : A' ⟶ A) (b : B ⟶ B') (x : Ext.{0} A B i) :
    (cj a b x).mapExactFunctor F = cj (F.map a) (F.map b) (x.mapExactFunctor F) := by
  simp only [cj, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]

theorem cj_mapExactFunctor_comp_mk_eq {A B B₂ : C} {A' B₁ B' : D} (a : A' ⟶ F.obj A) {b : F.obj B ⟶ B₁} {b' : B₁ ⟶ B'} {c : B ⟶ B₂} {c' : F.obj B₂ ⟶ B'}
    (h : b ≫ b' = F.map c ≫ c') (x : Ext.{0} A B i) :
    (cj a b (x.mapExactFunctor F)).comp (Ext.mk₀ b') (add_zero i) = cj a c' ((x.comp (Ext.mk₀ c) (add_zero i)).mapExactFunctor F) := by
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, cj_comp_mk_eq a h]

theorem cj_mapExactFunctor_naturality (τ : F ⟶ F₁) {A B : C} {A' B' : D} (a : A' ⟶ F.obj A) (b : F₁.obj B ⟶ B') (x : Ext.{0} A B i) :
    cj (a ≫ τ.app A) b (x.mapExactFunctor F₁) = cj a (τ.app B ≫ b) (x.mapExactFunctor F) := by
  rw [← cj_of_comp_mk, Ext.mapExactFunctor_comp_mk₀_natTransApp]
  simp [cj]

theorem map_map (e : F ⋙ G ≅ H) {A B : C} (x : Ext.{0} A B i) : (x.mapExactFunctor F).mapExactFunctor G =
    cj (A' := G.obj (F.obj A)) (B' := G.obj (F.obj B)) (e.hom.app A) (e.inv.app B) (x.mapExactFunctor H) := by
  have h := cj_mapExactFunctor_naturality e.hom (𝟙 _) (e.inv.app B) x
  rw [Category.id_comp, Iso.hom_inv_id_app, prePostComp_id, Ext.comp_mapExactFunctor] at h
  exact h.symm

theorem cj_cj_mapExactFunctor {A B A₁ B₁ : C} {A₂ B₂ A' B' : D} (a : F.obj A ≅ A₂) (a' : A₂ ≅ A') (c : A ≅ A₁) (c' : F.obj A₁ ≅ A')
    {b : F.obj B ⟶ B₂} {b' : B₂ ⟶ B'} {d : B ⟶ B₁} {d' : F.obj B₁ ⟶ B'} (ha : a.hom ≫ a'.hom = F.map c.hom ≫ c'.hom) (hb : b ≫ b' = F.map d ≫ d')
    (x : Ext.{0} A B i) : cj a'.inv b' (cj a.inv b (x.mapExactFunctor F)) = cj c'.inv d' ((cj c.inv d x).mapExactFunctor F) := by
  have h : a ≪≫ a' = F.mapIso c ≪≫ c' := Iso.ext ha
  have h' : a'.inv ≫ a.inv = c'.inv ≫ F.map c.inv := congrArg Iso.inv h
  rw [mapExactFunctor_cj, extPrePostComp_extPrePostComp, extPrePostComp_extPrePostComp, hb, h']

theorem comm (e : F ⋙ G ≅ H) (e' : F' ⋙ G' ≅ H) {A B : C} {A₁ B₁ : D} {A₂ B₂ : D'} {A' B' : E} (a : F.obj A ≅ A₁) (a' : G.obj A₁ ≅ A')
    (c : F'.obj A ≅ A₂) (c' : G'.obj A₂ ≅ A') {b : F.obj B ⟶ B₁} {b' : G.obj B₁ ⟶ B'} {d : F'.obj B ⟶ B₂} {d' : G'.obj B₂ ⟶ B'}
    (ha : e.inv.app A ≫ G.map a.hom ≫ a'.hom = e'.inv.app A ≫ G'.map c.hom ≫ c'.hom)
    (hb : e.inv.app B ≫ G.map b ≫ b' = e'.inv.app B ≫ G'.map d ≫ d') (x : Ext.{0} A B i) :
    cj a'.inv b' ((cj a.inv b (x.mapExactFunctor F)).mapExactFunctor G) = cj c'.inv d' ((cj c.inv d (x.mapExactFunctor F')).mapExactFunctor G') := by
  have h : e.symm.app A ≪≫ G.mapIso a ≪≫ a' = e'.symm.app A ≪≫ G'.mapIso c ≪≫ c' := Iso.ext ha
  rw [mapExactFunctor_cj, mapExactFunctor_cj, extPrePostComp_extPrePostComp, extPrePostComp_extPrePostComp, map_map e, map_map e', extPrePostComp_extPrePostComp, extPrePostComp_extPrePostComp]
  exact congrArg₂ (fun s t => cj s t _) (congrArg Iso.inv h) hb

theorem bij_comp (e : F ⋙ G ≅ H) {A B : C} (h : Bijective fun x : Ext.{0} A B i => x.mapExactFunctor F)
    (h' : Bijective fun x : Ext.{0} (F.obj A) (F.obj B) i => x.mapExactFunctor G) : Bijective fun x : Ext.{0} A B i => x.mapExactFunctor H := by
  refine (Bijective.of_comp_iff' (cj_bijective (e.hom.app A) (e.inv.app B)) _).1 ?_
  have e' : (cj (e.hom.app A) (e.inv.app B) ∘ fun x : Ext.{0} A B i => x.mapExactFunctor H) =
      (fun x : Ext.{0} (F.obj A) (F.obj B) i => x.mapExactFunctor G) ∘ fun x : Ext.{0} A B i => x.mapExactFunctor F := funext fun x => (map_map e x).symm
  exact e' ▸ h'.comp h

theorem unit_extPrePostComp (η : 𝟭 C ⟶ F ⋙ R) {A B A' B' : C} (a : A' ⟶ A) (b : R.obj (F.obj B) ⟶ B') (x : Ext.{0} A B i) :
    cj (A := R.obj (F.obj A)) (a ≫ η.app A) b ((x.mapExactFunctor F).mapExactFunctor R) = cj (B := B) a (η.app B ≫ b) x := by
  have h := cj_mapExactFunctor_naturality η a b x
  rw [Ext.comp_mapExactFunctor, Ext.id_mapExactFunctor] at h
  exact h

theorem counit_extPrePostComp (ε : F ⋙ R ⟶ 𝟭 C) {A B A' B' : C} (a : A' ⟶ R.obj (F.obj A)) (b : B ⟶ B') (x : Ext.{0} A B i) :
    cj (B := R.obj (F.obj B)) a (ε.app B ≫ b) ((x.mapExactFunctor F).mapExactFunctor R) = cj (A := A) (a ≫ ε.app A) b x := by
  have h := cj_mapExactFunctor_naturality ε a b x
  rw [Ext.comp_mapExactFunctor, Ext.id_mapExactFunctor] at h
  exact h.symm

theorem bij_left (adj : F ⊣ R) (A B : C) [IsIso (adj.unit.app B)] : Bijective fun x : Ext.{0} A B i => x.mapExactFunctor F := by
  obtain ⟨s, hs, -⟩ : ∃ s : R.obj (F.obj B) ⟶ B, adj.unit.app B ≫ s = 𝟙 B ∧ _ := IsIso.out (f := adj.unit.app B)
  refine bijective_iff_has_inverse.2 ⟨fun y => cj (A := R.obj (F.obj A)) (𝟙 A ≫ adj.unit.app A) s (y.mapExactFunctor R), fun x => ?_, fun y => ?_⟩
  · exact (unit_extPrePostComp adj.unit _ s x).trans ((congrArg (cj _ · x) hs).trans (prePostComp_id x))
  · have h : F.map s = adj.counit.app (F.obj B) ≫ 𝟙 (F.obj B) := by
      rw [← cancel_epi (F.map (adj.unit.app B))]
      exact ((F.map_comp _ _).symm.trans ((congrArg F.map hs).trans (F.map_id _))).trans (adj.left_triangle_components_assoc B _).symm
    refine (mapExactFunctor_cj _ _ _).trans ((congrArg (cj _ · _) h).trans ((counit_extPrePostComp adj.counit _ _ y).trans ((congrArg (cj · _ y) ?_).trans (prePostComp_id y))))
    exact (congrArg (F.map · ≫ _) (Category.id_comp _)).trans (adj.left_triangle_components A)

theorem bij_right (adj : R ⊣ F) (A B : C) [IsIso (adj.counit.app A)] : Bijective fun x : Ext.{0} A B i => x.mapExactFunctor F := by
  obtain ⟨s, -, hs⟩ : ∃ s : A ⟶ R.obj (F.obj A), _ ∧ s ≫ adj.counit.app A = 𝟙 A := IsIso.out (f := adj.counit.app A)
  refine bijective_iff_has_inverse.2 ⟨fun y => cj (B := R.obj (F.obj B)) s (adj.counit.app B ≫ 𝟙 B) (y.mapExactFunctor R), fun x => ?_, fun y => ?_⟩
  · exact (counit_extPrePostComp adj.counit s _ x).trans ((congrArg (cj · _ x) hs).trans (prePostComp_id x))
  · have h : F.map s = 𝟙 (F.obj A) ≫ adj.unit.app (F.obj A) := by
      rw [← cancel_mono (F.map (adj.counit.app A))]
      exact ((F.map_comp _ _).symm.trans ((congrArg F.map hs).trans (F.map_id _))).trans
        ((congrArg (· ≫ _) (Category.id_comp _)).trans (adj.right_triangle_components A)).symm
    refine (mapExactFunctor_cj _ _ _).trans ((congrArg (cj · _ _) h).trans ((unit_extPrePostComp adj.unit _ _ y).trans ((congrArg (cj _ · y) ?_).trans (prePostComp_id y))))
    exact (congrArg (_ ≫ F.map ·) (Category.comp_id _)).trans (adj.right_triangle_components B)

end

section

variable {k : CharactersWithLocalConditions.Fld} {X Y : Scheme.{0}} {f : X ⟶ Spec (.of k)} {f' : Y ⟶ Spec (.of k)} (π : Y ⟶ X) (h : π ≫ f = f')

theorem bcMap_fst₂ : UnitarySimilitudeShimura.bcMap (algebraMap k CharactersWithLocalConditions.Qb) π h ≫ pullback.fst f _ = pullback.fst f' _ ≫ π := pullback.lift_fst _ _ _

theorem bc_snd : UnitarySimilitudeShimura.bcMap (algebraMap k CharactersWithLocalConditions.Qb) π h ≫ pullback.snd f _ = pullback.snd f' _ := (pullback.lift_snd _ _ _).trans (Category.comp_id _)

theorem bcMap_id₂ (h : 𝟙 X ≫ f = f) : UnitarySimilitudeShimura.bcMap (algebraMap k CharactersWithLocalConditions.Qb) (𝟙 X) h = 𝟙 _ := pullback.map_id

theorem isPullback_bcMap₂ : IsPullback (pullback.fst f' _) (UnitarySimilitudeShimura.bcMap (algebraMap k CharactersWithLocalConditions.Qb) π h) π (pullback.fst f _) := by
  refine IsPullback.of_bot ?_ (bcMap_fst₂ π h).symm (IsPullback.of_hasPullback f _)
  rw [bc_snd, h]
  exact IsPullback.of_hasPullback f' _

theorem range_bcMap₂ : Set.range (UnitarySimilitudeShimura.bcMap (algebraMap k CharactersWithLocalConditions.Qb) π h) = (pullback.fst f _ : fibre f ⟶ X) ⁻¹' Set.range π := by
  have := Scheme.image_preimage_eq_of_isPullback (isPullback_bcMap₂ π h) Set.univ
  rwa [Set.preimage_univ, Set.image_univ, Set.image_univ] at this

theorem bcMap_preimage_fibreOpen (U : X.Opens) : UnitarySimilitudeShimura.bcMap _ π h ⁻¹ᵁ fibreOpen f U = fibreOpen f' (π ⁻¹ᵁ U) :=
  congrArg (fun t : fibre f' ⟶ X => t ⁻¹ᵁ U) (bcMap_fst₂ π h)

theorem gal_preimage (U : X.Opens) (g) : gal f g ⁻¹ᵁ fibreOpen f U = fibreOpen f U := congrArg (fun t : fibre f ⟶ X => t ⁻¹ᵁ U) (gal_fst f g)

theorem gal_snd (g : Gal(CharactersWithLocalConditions.Qb/k)) : gal f g ≫ pullback.snd f _ = pullback.snd f _ ≫ UnitarySimilitudeShimura.spectrumMap₂ (g : CharactersWithLocalConditions.Qb →+* CharactersWithLocalConditions.Qb) := by
  have e : (g : CharactersWithLocalConditions.Qb →+* CharactersWithLocalConditions.Qb).comp (algebraMap k CharactersWithLocalConditions.Qb) = algebraMap k CharactersWithLocalConditions.Qb := RingHom.ext g.commutes
  rw [show gal f g = _ from ReciprocityAllWeights.EtaleCohomologyOfVarieties.galMap_eq_along e]
  exact ReciprocityAllWeights.EtaleCohomologyOfVarieties.Functor.along_snd _ e

theorem gal_comp_bcMap (g) : gal f' g ≫ UnitarySimilitudeShimura.bcMap _ π h = UnitarySimilitudeShimura.bcMap _ π h ≫ gal f g := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, gal_fst, bcMap_fst₂, ← Category.assoc, gal_fst]
  · rw [Category.assoc, Category.assoc, gal_snd, bc_snd, ← Category.assoc, bc_snd, gal_snd]

variable (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ)

theorem etaleCohomologyTower_lawful (f : X ⟶ Spec (.of k)) : (etaleCohomologyTower f ℓ i).Lawful :=
  ⟨fun n x => torsionCohomology_red_refl n i x, fun h h' x => torsionCohomology_red_red h h' i x, fun g _ _ h x => (ConstantSheafCohomology.pull_map (gal f g) (Zn.r h) i x).symm⟩

theorem mem_lim {G : Type} (A : Tower G ℓ) (x) : x ∈ A.lim ↔ ∀ n m (h : m ≤ n), A.red h (x n) = x m := by
  simp [Tower.lim, Submodule.mem_iInf]

theorem limMap_apply {G : Type} (A B : Tower G ℓ) (u : ∀ n, A.M n →ₗ[ℤ_[ℓ]] B.M n) (hu : ∀ n m (h : m ≤ n) x, B.red h (u n x) = u m (A.red h x)) (x n) :
    (A.limMap B u x).1 n = u n (x.1 n) := by
  have h : ∀ x ∈ A.lim, LinearMap.piMap u x ∈ B.lim := fun x hx => (mem_lim ℓ B _).2 fun n m h => (hu n m h _).trans (congrArg (u m) ((mem_lim ℓ A x).1 hx n m h))
  rw [Tower.limMap, dite_eq_left h]
  rfl

def limEquiv (f : X ⟶ Spec (.of k)) : (etaleCohomologyTower f ℓ i).lim ≃ₗ[ℤ_[ℓ]] IntegralAdicCohomology ℓ (fibre f) i :=
  LinearEquiv.ofEq _ _ (Submodule.ext fun x => mem_lim ℓ (etaleCohomologyTower f ℓ i) x)

def spaceEquiv (f : X ⟶ Spec (.of k)) : (etaleCohomologyTower f ℓ i).space.V ≃ₗ[ℚ_[ℓ]] (cohomology f ℓ i).V :=
  LinearEquiv.baseChange ℤ_[ℓ] ℚ_[ℓ] _ _ (limEquiv ℓ i f)

theorem base_comm {M N M' N' : Type} [AddCommMonoid M] [Module ℤ_[ℓ] M] [AddCommMonoid N] [Module ℤ_[ℓ] N] [AddCommMonoid M'] [Module ℤ_[ℓ] M']
    [AddCommMonoid N'] [Module ℤ_[ℓ] N'] (e : M ≃ₗ[ℤ_[ℓ]] M') (e' : N ≃ₗ[ℤ_[ℓ]] N') (u : M →ₗ[ℤ_[ℓ]] N) (u' : M' →ₗ[ℤ_[ℓ]] N') (h : ∀ x, e' (u x) = u' (e x)) (x) :
    LinearEquiv.baseChange ℤ_[ℓ] ℚ_[ℓ] _ _ e' (u.baseChange ℚ_[ℓ] x) = u'.baseChange ℚ_[ℓ] (LinearEquiv.baseChange ℤ_[ℓ] ℚ_[ℓ] _ _ e x) := by
  induction x with
  | zero => simp
  | tmul a y => simp [h]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem spaceEquiv_pull (γ : fibre f' ⟶ fibre f) (x) :
    spaceEquiv ℓ i f' ((etaleCohomologyTower f ℓ i).spaceMap (etaleCohomologyTower f' ℓ i) (fun n => ConstantSheafCohomology.pull γ (Zn ℓ n) i) x) = (W ℓ).pull γ i (spaceEquiv ℓ i f x) :=
  base_comm ℓ (limEquiv ℓ i f) (limEquiv ℓ i f') ((etaleCohomologyTower f ℓ i).limMap (etaleCohomologyTower f' ℓ i) fun n => ConstantSheafCohomology.pull γ (Zn ℓ n) i) (ReciprocityAllWeights.EtaleCohomologyOfVarieties.integralCohomologyPullback ℓ γ i)
    (fun y => Subtype.ext (funext fun n => (limMap_apply ℓ (etaleCohomologyTower f ℓ i) (etaleCohomologyTower f' ℓ i) _ (fun _ _ h z => (ConstantSheafCohomology.pull_map γ (Zn.r h) i z).symm) y n).trans
      (ReciprocityAllWeights.EtaleCohomologyOfVarieties.Functor.integralCohomologyPullback_apply γ i n (limEquiv ℓ i f y)).symm)) x

theorem spaceEquiv_map (f : X ⟶ Spec (.of k)) : (etaleCohomologyTower f ℓ i).space.IsMap (cohomology f ℓ i) (spaceEquiv ℓ i f).toLinearMap :=
  fun g x => spaceEquiv_pull ℓ i (gal f g) x

end

end MainClauses.ArithmeticGeometry.Mixed.Tr

import Gln.Results.Clauses.AbelianVarieties.Statements.AlgebraicSteps

set_option autoImplicit false

noncomputable section
namespace MainClauses.AbelianCuspForms
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj MonoidalCategory CartesianMonoidalCategory

theorem isMonHom_of_mul {C : Type*} [Category C] [CartesianMonoidalCategory C] {X Y : C} [GrpObj X] [GrpObj Y] (φ : X ⟶ Y)
    (h : ∀ (T : C) (x y : T ⟶ X), (x * y) ≫ φ = (x ≫ φ) * (y ≫ φ)) : IsMonHom φ where
  one_hom := by
    have h1 := h (𝟙_ C) 1 1
    rw [_root_.mul_one] at h1
    rw [MonObj.one_eq_one, MonObj.one_eq_one]
    exact (mul_eq_left.1 h1.symm)
  mul_hom := by
    rw [MonObj.mul_eq_mul, h, MonObj.mul_eq_mul, MonObj.comp_mul]
    simp

section
variable {R S : Type} [CommRing R] [CommRing S] {f : R →+* S} {X : Over (Spec (.of R))} [GrpObj X] {Y : Over (Spec (.of S))} [GrpObj Y] {pr : Y.left ⟶ X.left}

theorem IsBaseChange.mul_left (h : IsBaseChange f X Y pr) (T : Over (Spec (.of S))) (T' : Over (Spec (.of R))) (u : T.left ⟶ T'.left)
    (hu : u ≫ T'.hom = T.hom ≫ Spec.map (CommRingCat.ofHom f)) (x y : T ⟶ Y) (x' y' : T' ⟶ X) (hx : u ≫ x'.left = x.left ≫ pr) (hy : u ≫ y'.left = y.left ≫ pr) :
    u ≫ (x' * y').left = (x * y).left ≫ pr := by
  let w : Over.mk (T.hom ≫ Spec.map (CommRingCat.ofHom f)) ⟶ T' := Over.homMk u hu
  have := h.mul T x y (w ≫ x') (w ≫ y') hx hy
  rw [← MonObj.comp_mul] at this
  exact this

theorem IsBaseChange.hom_ext (h : IsBaseChange f X Y pr) {T : Over (Spec (.of S))} {x y : T ⟶ Y} (e : x.left ≫ pr = y.left ≫ pr) : x = y :=
  Over.OverMorphism.ext (h.isPullback.hom_ext e (by rw [Over.w, Over.w]))

def IsBaseChange.down (h : IsBaseChange f X Y pr) {T : Over (Spec (.of S))} (x : T ⟶ Y) : Over.mk (T.hom ≫ Spec.map (CommRingCat.ofHom f)) ⟶ X :=
  Over.homMk (x.left ≫ pr) (by
    change (x.left ≫ pr) ≫ X.hom = T.hom ≫ _
    rw [Category.assoc, h.isPullback.w, ← Category.assoc, Over.w])

theorem IsBaseChange.one_left (h : IsBaseChange f X Y pr) (T : Over (Spec (.of S))) (T' : Over (Spec (.of R))) (u : T.left ⟶ T'.left)
    (hu : u ≫ T'.hom = T.hom ≫ Spec.map (CommRingCat.ofHom f)) : u ≫ (1 : T' ⟶ X).left = (1 : T ⟶ Y).left ≫ pr := by
  let w : Over.mk (T.hom ≫ Spec.map (CommRingCat.ofHom f)) ⟶ T' := Over.homMk u hu
  have h1 := h.mul T 1 1 (h.down 1) (h.down 1) rfl rfl
  rw [_root_.mul_one] at h1
  have h2 : h.down (1 : T ⟶ Y) * h.down 1 = h.down 1 := Over.OverMorphism.ext h1
  have h3 : h.down (1 : T ⟶ Y) = w ≫ 1 := by rw [MonObj.comp_one]; exact mul_eq_left.1 h2
  exact (congrArg (·.left) h3).symm

theorem IsBaseChange.exists_up (h : IsBaseChange f X Y pr) (T : Over (Spec (.of S))) (a : T.left ⟶ X.left)
    (ha : a ≫ X.hom = T.hom ≫ Spec.map (CommRingCat.ofHom f)) : ∃ x : T ⟶ Y, x.left ≫ pr = a :=
  ⟨Over.homMk (h.isPullback.lift a T.hom ha) (h.isPullback.lift_snd _ _ _), h.isPullback.lift_fst _ _ _⟩
end

section
variable {R S : Type} [CommRing R] [CommRing S] {f : R →+* S} {X X' : Over (Spec (.of R))} [GrpObj X] [GrpObj X'] {Y Y' : Over (Spec (.of S))} [GrpObj Y] [GrpObj Y']
  {pr : Y.left ⟶ X.left} {pr' : Y'.left ⟶ X'.left}

theorem IsBaseChange.points (h : IsBaseChange f X Y pr) (T : Over (Spec (.of S))) (t : T.left ⟶ Spec (.of R)) (ht : t = T.hom ≫ Spec.map (CommRingCat.ofHom f)) :
    ∃ e : (T ⟶ Y) ≃* (Over.mk t ⟶ X), ∀ y, (e y).left = y.left ≫ pr := by
  subst ht
  have hm : ∀ a b : T ⟶ Y, h.down (a * b) = h.down a * h.down b := fun a b => Over.OverMorphism.ext (h.mul T a b _ _ rfl rfl).symm
  have hb : Function.Bijective (MonoidHom.mk' (fun a : T ⟶ Y => h.down a) hm) := by
    refine ⟨fun a b e => h.hom_ext (congrArg (fun z : Over.mk (T.hom ≫ Spec.map (CommRingCat.ofHom f)) ⟶ X => z.left) e), fun z => ?_⟩
    obtain ⟨x, hx⟩ := h.exists_up T z.left (Over.w z)
    exact ⟨x, Over.OverMorphism.ext hx⟩
  exact ⟨MulEquiv.ofBijective _ hb, fun _ => rfl⟩

theorem IsBaseChange.isMonHom (h : IsBaseChange f X Y pr) (h' : IsBaseChange f X' Y' pr') (φ : X ⟶ X') (φ' : Y ⟶ Y') (hφ : φ'.left ≫ pr' = pr ≫ φ.left) [IsMonHom φ] :
    IsMonHom φ' := by
  refine isMonHom_of_mul φ' fun T x y => h'.hom_ext ?_
  have e : ∀ z : T ⟶ Y, (h.down z ≫ φ).left = (z ≫ φ').left ≫ pr' := fun z => by
    change (z.left ≫ pr) ≫ φ.left = (z.left ≫ φ'.left) ≫ pr'
    rw [Category.assoc, Category.assoc, hφ]
  have e1 := h'.mul T (x ≫ φ') (y ≫ φ') _ _ (e x) (e y)
  have e2 : h.down x * h.down y = h.down (x * y) := Over.OverMorphism.ext (h.mul T x y _ _ rfl rfl)
  have e3 := e (x * y)
  rw [← e2, MonObj.mul_comp] at e3
  exact e3.symm.trans e1
end

theorem base_hom : St_base_hom := by
  intro R S _ _ f X X' _ _ Y Y' _ _ pr pr' h h'
  refine ⟨fun U _ k => ?_, fun φ => ?_, fun φ φ' hφ => ⟨fun hm => h.isMonHom h' φ φ' hφ, fun h1 => ?_, fun ψ ψ' hψ => ?_⟩⟩
  · exact h.points (specAlongRingHom k) (Spec.map (CommRingCat.ofHom (k.comp f))) (Spec.map_comp (CommRingCat.ofHom f) (CommRingCat.ofHom k))
  · obtain ⟨x, hx⟩ := h'.exists_up Y (pr ≫ φ.left) (by rw [Category.assoc, Over.w, h.isPullback.w])
    exact ⟨x, hx, fun y hy => h'.hom_ext (hy.trans hx.symm)⟩
  · subst h1
    exact h'.hom_ext (hφ.trans (h'.one_left Y X pr h.isPullback.w))
  · exact (h'.mul_left Y X pr h.isPullback.w φ' ψ' φ ψ hφ.symm hψ.symm).symm

section
variable {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (X : Over (Spec (.of R))) [GrpObj X]
def pullRep : (((Over.map (Spec.map (CommRingCat.ofHom f))).op ⋙ yonedaGrpObj X) ⋙ forget GrpCat).RepresentableBy
    (Over.mk (pullback.snd X.hom (Spec.map (CommRingCat.ofHom f)))) where
  homEquiv {T} :=
    { toFun := fun x => (Over.homMk (x.left ≫ pullback.fst _ _) (by
        change (x.left ≫ pullback.fst _ _) ≫ X.hom = T.hom ≫ _
        rw [Category.assoc, pullback.condition, ← Category.assoc]
        exact congrArg (· ≫ _) (Over.w x)) : (Over.map (Spec.map (CommRingCat.ofHom f))).obj T ⟶ X)
      invFun := fun (x : (Over.map (Spec.map (CommRingCat.ofHom f))).obj T ⟶ X) => Over.homMk (pullback.lift x.left T.hom (Over.w x)) (pullback.lift_snd _ _ _)
      left_inv := fun x => Over.OverMorphism.ext (pullback.hom_ext (pullback.lift_fst _ _ _) ((pullback.lift_snd _ _ _).trans (Over.w x).symm))
      right_inv := fun x => Over.OverMorphism.ext (pullback.lift_fst _ _ _) }
  homEquiv_comp a b := Over.OverMorphism.ext (Category.assoc _ _ _)

theorem exists_baseChange : ∃ _ : GrpObj (Over.mk (pullback.snd X.hom (Spec.map (CommRingCat.ofHom f)))),
    IsBaseChange f X (Over.mk (pullback.snd X.hom (Spec.map (CommRingCat.ofHom f)))) (pullback.fst _ _) := by
  let this := GrpObj.ofRepresentableBy _ _ (pullRep f X)
  refine ⟨this, IsPullback.of_hasPullback _ _, fun T x y x' y' hx hy => ?_⟩
  have := ((yonedaGrpObjIsoOfRepresentableBy _ _ (pullRep f X)).hom.app (Opposite.op T)).hom.map_mul x y
  have e1 : x' = (pullRep f X).homEquiv x := Over.OverMorphism.ext hx
  have e2 : y' = (pullRep f X).homEquiv y := Over.OverMorphism.ext hy
  subst e1 e2
  exact (congrArg (fun z : (Over.map (Spec.map (CommRingCat.ofHom f))).obj T ⟶ X => z.left) this).symm
end

theorem base_change : St_base_change := by
  refine ⟨fun R L _ _ f X _ _ _ => ?_, fun R S U _ _ _ f k X _ Y _ Z _ pr pr' h h' => ?_⟩
  · obtain ⟨g, hg⟩ := exists_baseChange f X
    have h1 : IsProper (Over.mk (pullback.snd X.hom (Spec.map (CommRingCat.ofHom f)))).hom := inferInstanceAs (IsProper (pullback.snd _ _))
    have h2 : GeometricallyIntegral (Over.mk (pullback.snd X.hom (Spec.map (CommRingCat.ofHom f)))).hom := inferInstanceAs (GeometricallyIntegral (pullback.snd _ _))
    exact ⟨@AbelianVariety.mk L _ _ g h1 h2, _, hg, fun n hn => (smoothOfRelativeDimension_isStableUnderBaseChange n).of_isPullback hg.isPullback hn⟩
  · have hs : Spec.map (CommRingCat.ofHom (k.comp f)) = Spec.map (CommRingCat.ofHom k) ≫ Spec.map (CommRingCat.ofHom f) := by
      rw [← Spec.map_comp]; rfl
    refine ⟨hs ▸ h'.isPullback.paste_horiz h.isPullback, fun T x y x' y' hx hy => ?_⟩
    have e1 := h'.mul T x y (h'.down x) (h'.down y) rfl rfl
    have e2 := h.mul_left (Over.mk (T.hom ≫ Spec.map (CommRingCat.ofHom k))) (Over.mk (T.hom ≫ Spec.map (CommRingCat.ofHom (k.comp f)))) (𝟙 T.left)
      (by change 𝟙 _ ≫ T.hom ≫ _ = (T.hom ≫ _) ≫ _; rw [Category.id_comp, hs, Category.assoc]) (h'.down x) (h'.down y) x' y'
      ((Category.id_comp _).trans (hx.trans (Category.assoc _ _ _).symm)) ((Category.id_comp _).trans (hy.trans (Category.assoc _ _ _).symm))
    rw [e1] at e2
    exact ((Category.id_comp _).symm.trans e2).trans (Category.assoc _ _ _)

theorem conjugate : St_conjugate := by
  intro K L _ _ _ A A' pr h
  have hσ : ∀ σ : L ≃ₐ[K] L, Spec.map (CommRingCat.ofHom (σ : L →+* L)) ≫ Spec.map (CommRingCat.ofHom (algebraMap K L)) = Spec.map (CommRingCat.ofHom (algebraMap K L)) := fun σ => by
    rw [← Spec.map_comp]
    congr 1
    ext a
    exact σ.commutes a
  have hw : ∀ σ : L ≃ₐ[K] L, pr ≫ A.X.hom = (A'.X.hom ≫ Spec.map (CommRingCat.ofHom (σ : L →+* L))) ≫ Spec.map (CommRingCat.ofHom (algebraMap K L)) := fun σ => by
    rw [Category.assoc, hσ, h.isPullback.w]
  refine ⟨?_, fun σ => h.isPullback.lift pr _ (hw σ), fun σ t => ⟨fun e => e ▸ ⟨h.isPullback.lift_fst _ _ _, h.isPullback.lift_snd _ _ _⟩, fun e =>
    h.isPullback.hom_ext (e.1.trans (h.isPullback.lift_fst _ _ _).symm) (e.2.trans (h.isPullback.lift_snd _ _ _).symm)⟩, fun B B' qr h' σ t ht ht' φ hφ => ?_⟩
  · have : Flat pr := MorphismProperty.of_isPullback (P := @Flat) h.isPullback.flip inferInstance
    have : Surjective pr := MorphismProperty.of_isPullback (P := @Surjective) h.isPullback.flip inferInstance
    exact Flat.epi_of_flat_of_surjective pr
  · have s1 := h.isPullback.lift_fst pr _ (hw σ)
    have s2 := h.isPullback.lift_snd pr _ (hw σ)
    beta_reduce
    generalize h.isPullback.lift pr _ (hw σ) = s at s1 s2 ⊢
    obtain ⟨φ', hφ'⟩ := h'.exists_up A'.X (s ≫ φ.left ≫ qr) (by
      rw [Category.assoc, Category.assoc, h'.isPullback.w, Over.w_assoc, ← Category.assoc, s2, Category.assoc, hσ])
    refine ⟨φ', ⟨isMonHom_of_mul φ' fun T x y => h'.hom_ext ?_, h'.isPullback.hom_ext ?_ ?_⟩, fun ψ hψ => h'.hom_ext ?_⟩
    · let T₁ : Over (Spec (.of L)) := Over.mk (T.hom ≫ Spec.map (CommRingCat.ofHom (σ : L →+* L)))
      let c : (T ⟶ A'.X) → (T₁ ⟶ A'.X) := fun z => Over.homMk (z.left ≫ s) (by
        change (z.left ≫ s) ≫ A'.X.hom = T.hom ≫ _
        rw [Category.assoc, s2, Over.w_assoc])
      have hu : (𝟙 T.left : T₁.left ⟶ (Over.mk (T.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap K L)))).left) ≫
          (Over.mk (T.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap K L)))).hom = T₁.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap K L)) := by
        change 𝟙 T.left ≫ T.hom ≫ _ = (T.hom ≫ _) ≫ _
        rw [Category.id_comp, Category.assoc, hσ]
      have c1 : ∀ z : T ⟶ A'.X, z.left ≫ pr = (c z).left ≫ pr := fun z => by
        change _ = (z.left ≫ s) ≫ pr
        rw [Category.assoc, s1]
      have c2 : ∀ z : T ⟶ A'.X, (z ≫ φ').left ≫ qr = (c z ≫ φ).left ≫ qr := fun z => by
        change (z.left ≫ φ'.left) ≫ qr = ((z.left ≫ s) ≫ φ.left) ≫ qr
        simp only [Category.assoc, hφ']
      have e1 : c (x * y) = c x * c y := h.hom_ext <| by
        have a1 := h.mul_left T₁ _ _ hu (c x) (c y) (h.down x) (h.down y) ((Category.id_comp _).trans (c1 x)) ((Category.id_comp _).trans (c1 y))
        exact ((c1 _).symm.trans (h.mul T x y _ _ rfl rfl).symm).trans ((Category.id_comp _).symm.trans a1)
      have a2 := h'.mul_left T₁ _ _ hu (c x ≫ φ) (c y ≫ φ) (h'.down (x ≫ φ')) (h'.down (y ≫ φ')) ((Category.id_comp _).trans (c2 x)) ((Category.id_comp _).trans (c2 y))
      rw [c2, e1, MonObj.mul_comp]
      exact (a2.symm.trans (Category.id_comp _)).trans (h'.mul T _ _ _ _ rfl rfl)
    · rw [Category.assoc, ht, hφ', Category.assoc]
    · rw [Category.assoc, ht', Over.w_assoc, Category.assoc, Over.w, s2]
    · rw [hφ', ← ht, ← Category.assoc, hψ.2, Category.assoc, ht]

end MainClauses.AbelianCuspForms

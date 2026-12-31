import Gln.Results.Clauses.AbelianVarieties.Statements.Defs
import Gln.Results.Clauses.NumberFields.ReciprocityModels.AdicTransport

set_option autoImplicit false

noncomputable section
namespace MainClauses.ArithmeticGeometry.Field
open CategoryTheory AlgebraicGeometry MonObj Matrix MainClauses.AbelianCuspForms MainClauses.ArithmeticGeometry.Model

section schemes
variable {K F : Type} [Field K] [Field F] {σ : K ≃+* F}

abbrev specMap (σ : K ≃+* F) : Spec (.of F) ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (σ : K →+* F))

theorem specMap_symm (σ : K ≃+* F) : specMap σ ≫ specMap σ.symm = 𝟙 _ := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, RingEquiv.comp_symm, CommRingCat.ofHom_id, Spec.map_id]

def specIso (σ : K ≃+* F) : Spec (.of F) ≅ Spec (.of K) := ⟨specMap σ, specMap σ.symm, specMap_symm σ, specMap_symm σ.symm⟩

instance : IsIso (specMap σ) := (specIso σ).isIso_hom

variable (σ) in
structure Along (X' : Over (Spec (.of K))) (X : Over (Spec (.of F))) where
  u : X'.left ≅ X.left
  w : u.hom ≫ X.hom ≫ specMap σ = X'.hom

variable {T' X' Y' : Over (Spec (.of K))} {T X Y : Over (Spec (.of F))}

def Along.symm (a : Along σ X' X) : Along σ.symm X X' :=
  ⟨a.u.symm, by rw [← a.w, Iso.symm_hom, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, specMap_symm, Category.comp_id]⟩

theorem Along.exists_symm (a : Along σ.symm X X') : ∃ b : Along σ X' X, a = b.symm := ⟨a.symm, rfl⟩

variable (σ X) in
def Along.self : Along σ ((Over.map (specMap σ)).obj X) X := ⟨Iso.refl _, Category.id_comp _⟩

variable (σ X') in
theorem Along.exists_right : ∃ X, Nonempty (Along σ X' X) := ⟨_, ⟨(Along.self σ.symm X').symm⟩⟩

def Along.map (a : Along σ T' T) (b : Along σ X' X) (x : T ⟶ X) : T' ⟶ X' :=
  Over.homMk (a.u.hom ≫ x.left ≫ b.u.inv) (by
    rw [← b.w, ← a.w, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, Over.w_assoc])

theorem Along.map_left (a : Along σ T' T) (b : Along σ X' X) (x : T ⟶ X) : (a.map b x).left = a.u.hom ≫ x.left ≫ b.u.inv := rfl

theorem Along.map_comp (a : Along σ T' T) (b : Along σ X' X) (c : Along σ Y' Y) (x : T ⟶ X) (f : X ⟶ Y) :
    a.map c (x ≫ f) = a.map b x ≫ b.map c f := by
  ext1; simp [Along.map_left]

theorem Along.map_id (a : Along σ X' X) : a.map a (𝟙 X) = 𝟙 X' := by
  ext1; simp [Along.map_left]

def Along.equiv (a : Along σ T' T) (b : Along σ X' X) : (T ⟶ X) ≃ (T' ⟶ X') where
  toFun := a.map b
  invFun := a.symm.map b.symm
  left_inv x := by ext1; simp [Along.map_left, Along.symm]
  right_inv x := by ext1; simp [Along.map_left, Along.symm]

variable (σ) in
structure Link (A' : AbelianVariety K) (A : AbelianVariety F) where
  b : Along σ A'.X A.X
  mul {T' : Over (Spec (.of K))} {T : Over (Spec (.of F))} (a : Along σ T' T) (x y : T ⟶ A.X) : a.map b (x * y) = a.map b x * a.map b y

variable {A' B' : AbelianVariety K} {A B : AbelianVariety F}

def Link.points (l : Link σ A' A) (a : Along σ T' T) : (T ⟶ A.X) ≃* (T' ⟶ A'.X) := ⟨a.equiv l.b, l.mul a⟩

def Link.symm (l : Link σ A' A) : Link σ.symm A A' where
  b := l.b.symm
  mul a x y := by
    obtain ⟨a, rfl⟩ := a.exists_symm
    exact (l.points a).symm.map_mul x y

variable (σ A) in
theorem exists_link : ∃ A', Nonempty (Link σ A' A) := by
  let : (Over.map (specMap σ)).Monoidal := .ofChosenFiniteProducts _
  let : GrpObj ((Over.map (specMap σ)).obj A.X) := Functor.grpObjObj
  have p : IsProper ((Over.map (specMap σ)).obj A.X).hom := inferInstanceAs (IsProper (A.X.hom ≫ specMap σ))
  have g : GeometricallyIntegral ((Over.map (specMap σ)).obj A.X).hom :=
    show GeometricallyIntegral (A.X.hom ≫ specMap σ) from MorphismProperty.of_isPullback (IsPullback.of_horiz_isIso (fst := 𝟙 _) (g := specMap σ.symm)
      ⟨by rw [Category.id_comp, Category.assoc, specMap_symm, Category.comp_id]⟩) A.geomIntegral
  refine ⟨⟨(Over.map (specMap σ)).obj A.X⟩, ⟨⟨.self σ A.X, fun {T' T} a x y => ?_⟩⟩⟩
  let i : T' ⟶ (Over.map (specMap σ)).obj T := Over.homMk a.u.hom a.w
  have e (z : T ⟶ A.X) : a.map (.self σ A.X) z = i ≫ (Over.map (specMap σ)).map z :=
    Over.OverMorphism.ext (congrArg (a.u.hom ≫ ·) (Category.comp_id _))
  exact (e _).trans ((congrArg (i ≫ ·) ((Over.map (specMap σ)).map_mul x y)).trans
    ((MonObj.comp_mul _ _ _).trans (congrArg₂ (· * ·) (e x).symm (e y).symm)))

theorem Link.dim (l : Link σ A' A) : topologicalKrullDim A'.X.left = topologicalKrullDim A.X.left :=
  IsHomeomorph.topologicalKrullDim_eq _ (Scheme.homeoOfIso l.b.u).isHomeomorph

def closure {J : AlgebraicClosure K ≃+* AlgebraicClosure F} (h : ∀ a, J (algebraMap K _ a) = algebraMap F _ (σ a)) :
    Along σ (specAlong (algebraMap K (AlgebraicClosure K))) (specAlong (algebraMap F (AlgebraicClosure F))) where
  u := specIso J.symm
  w := show Spec.map _ ≫ Spec.map _ ≫ Spec.map _ = Spec.map _ by
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) (RingHom.ext fun a => J.symm_apply_eq.2 (h a).symm)

end schemes

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F] {σ : K ≃+* F} {θ : GaloisGroup K ≃* GaloisGroup F}
  {A' : AbelianVariety K} {A : AbelianVariety F} {ℓ : ℕ} [Fact ℓ.Prime]

def Link.transportTate (l : Link σ A' A) {J : AlgebraicClosure K ≃+* AlgebraicClosure F} (h : ∀ a, J (algebraMap K _ a) = algebraMap F _ (σ a))
    (c : ∀ g z, θ g (J z) = J (g z)) (T : Tate ℓ A) : Tate ℓ A' where
  N := T.N
  ρ := T.ρ.comp θ.toMonoidHom
  p := (l.points (closure h)).toMonoidHom.comp T.p
  ker x := (l.points (closure h)).map_eq_one_iff.trans (T.ker x)
  range y := by
    obtain ⟨y, rfl⟩ := (l.points (closure h)).surjective y
    refine (exists_congr fun x => (l.points (closure h)).apply_eq_iff_eq).trans ((T.range y).trans (exists_congr fun m => ?_))
    rw [← map_pow, MulEquiv.map_eq_one_iff]
  gal g x := by
    have e : specMap J.symm ≫ Spec.map (CommRingCat.ofHom (θ g : AlgebraicClosure F →+* AlgebraicClosure F)) =
        Spec.map (CommRingCat.ofHom (g : AlgebraicClosure K →+* AlgebraicClosure K)) ≫ specMap J.symm := by
      rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
      refine congrArg (fun f => Spec.map (CommRingCat.ofHom f)) (RingHom.ext fun z => J.symm_apply_eq.2 ?_)
      exact (congrArg (θ g) (J.apply_symm_apply z).symm).trans (c g _)
    exact (congrArg (fun f => specMap J.symm ≫ f ≫ l.b.u.inv) (T.gal (θ g) x)).trans
      ((congrArg (specMap J.symm ≫ ·) (Category.assoc ..)).trans ((Category.assoc ..).symm.trans
        ((congrArg (· ≫ _) e).trans (Category.assoc ..))))

theorem abelian_move (σ : K ≃+* F) (θ : GaloisGroup K ≃* GaloisGroup F) (t : IsTransport σ θ) (A : AbelianVariety F) :
    ∃ A' : AbelianVariety K, topologicalKrullDim A'.X.left = topologicalKrullDim A.X.left ∧ ∀ (ℓ : ℕ) [Fact ℓ.Prime],
      (∀ T : Tate ℓ A, ∃ (T' : Tate ℓ A') (h : T'.N = T.N), ∀ g, (T'.ρ g).val = (T.ρ (θ g)).val.submatrix (Fin.cast h) (Fin.cast h)) ∧
      ∀ T' : Tate ℓ A', ∃ T : Tate ℓ A, T.N = T'.N := by
  obtain ⟨A', ⟨l⟩⟩ := exists_link σ A
  obtain ⟨J', h', c'⟩ := t.symm
  obtain ⟨J, h, c⟩ := t
  exact ⟨A', l.dim, fun ℓ _ => ⟨fun T => ⟨l.transportTate h c T, rfl, fun g => rfl⟩, fun T' => ⟨l.symm.transportTate h' c' T', rfl⟩⟩⟩

end MainClauses.ArithmeticGeometry.Field

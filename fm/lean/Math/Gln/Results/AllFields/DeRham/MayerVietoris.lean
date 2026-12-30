import Gln.Results.AllFields.DeRham.PeriodSheafDefs

set_option autoImplicit false

noncomputable section

open CategoryTheory PerfectRingCohomology Function

namespace MainClauses.ArithmeticGeometry.Mixed.Dr

variable {C U : Type 1} [Category.{0} C] [Category.{0} U] {R : Type} [CommRing R] {G : U ⥤ C} {F₁ F₂ F₃ : C ⥤ ModuleCat.{0} R}
  {f : F₁ ⟶ F₂} {g : F₂ ⟶ F₃}

theorem sq_map (G : U ⥤ C) (f : F₁ ⟶ F₂) (q : ℕ) : (FunctorExtGroup.map (Functor.whiskerLeft G f)).comp (FunctorExtGroup.res G (P := ZZ C) (F := F₁) (q := q)) =
    (FunctorExtGroup.res G (P := ZZ C) (F := F₂) (q := q)).comp (FunctorExtGroup.map f) := LinearMap.ext fun x => (FunctorExtGroup.res_map G f x).symm

theorem sq_δ (G : U ⥤ C) (h : FunctorShortExact f g) (q : ℕ) : (FunctorExtGroup.δ (h.wh G) _ q).comp (FunctorExtGroup.res G (P := ZZ C) (F := F₃) (q := q)) =
    (FunctorExtGroup.res G (P := ZZ C) (F := F₁) (q := q + 1)).comp (FunctorExtGroup.δ h _ q) := LinearMap.ext fun x => (FunctorExtGroup.res_δ G h x).symm

theorem Same.left (h : FunctorShortExact f g) (h₂ : Same G F₂) (h₃ : Same G F₃) : Same G F₁
  | 0 => LinearMap.bijective_of_bijective_of_injective_of_left_exact _ _ _ _ _ _ _ (sq_map G f 0) (sq_map G g 0) (FunctorExtGroup.ex₂ h _ 0)
      (FunctorExtGroup.ex₂ (h.wh G) _ 0) (h₂ 0) (h₃ 0).1 (FunctorExtGroup.inj₀ h _) (FunctorExtGroup.inj₀ (h.wh G) _)
  | q + 1 => LinearMap.bijective_of_surjective_of_bijective_of_bijective_of_injective _ _ _ _ _ _ _ _ _ _ _ _ _ (sq_map G g q) (sq_δ G h q)
      (sq_map G f _) (sq_map G g _) (FunctorExtGroup.ex₃ h _ q) (FunctorExtGroup.ex₁ h _ q) (FunctorExtGroup.ex₂ h _ _) (FunctorExtGroup.ex₃ (h.wh G) _ q) (FunctorExtGroup.ex₁ (h.wh G) _ q) (FunctorExtGroup.ex₂ (h.wh G) _ _)
      (h₂ q).2 (h₃ q) (h₂ _) (h₃ _).1

theorem Same.middle (h : FunctorShortExact f g) (h₁ : Same G F₁) (h₃ : Same G F₃) : Same G F₂ := fun q => by
  refine ⟨?_, LinearMap.surjective_of_surjective_of_surjective_of_injective _ _ _ _ _ _ _ _ _ _ (sq_map G f q) (sq_map G g q) (sq_δ G h q)
    (FunctorExtGroup.ex₃ h _ q) (FunctorExtGroup.ex₂ (h.wh G) _ q) (FunctorExtGroup.ex₃ (h.wh G) _ q) (h₁ q).2 (h₃ q).2 (h₁ _).1⟩
  cases q with
  | zero =>
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    obtain ⟨y, rfl⟩ := (FunctorExtGroup.ex₂ h _ 0 x).1 ((h₃ 0).1 (by rw [FunctorExtGroup.res_map, hx, map_zero, map_zero]))
    rw [FunctorExtGroup.res_map] at hx
    rw [(h₁ 0).1 ((FunctorExtGroup.inj₀ (h.wh G) _ (hx.trans (map_zero _).symm)).trans (map_zero _).symm), map_zero]
  | succ q =>
    exact LinearMap.injective_of_surjective_of_injective_of_injective _ _ _ _ _ _ _ _ _ _ (sq_δ G h q) (sq_map G f _) (sq_map G g _)
      (FunctorExtGroup.ex₁ h _ q) (FunctorExtGroup.ex₂ h _ _) (FunctorExtGroup.ex₁ (h.wh G) _ q) (h₃ q).2 (h₁ _).1 (h₃ _).1

def kerF (g : F₂ ⟶ F₃) : C ⥤ ModuleCat.{0} R where
  obj c := ModuleCat.of R (LinearMap.ker (g.app c).hom)
  map u := ModuleCat.ofHom ((F₂.map u).hom.restrict fun x hx =>
    (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (g.naturality u)) x).trans ((congrArg (F₃.map u).hom hx).trans (map_zero _)))
  map_id c := ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (F₂.map_id_apply c x.1))
  map_comp u v := ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (F₂.map_comp_apply u v x.1))

def kerι (g : F₂ ⟶ F₃) : kerF g ⟶ F₂ where
  app c := ModuleCat.ofHom (LinearMap.ker (g.app c).hom).subtype
  naturality _ _ _ := rfl

theorem glue : St_Glue := by
  intro C U _ _ R _ G F₀ F₁ F₂ F₃ a₁ a₂ b₁ b₂ w inj ex surj h₁ h₂ h₃
  have w' (c x) : b₁.app c (a₁.app c x) = b₂.app c (a₂.app c x) :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (congr_app w c)) x
  have s₀ : FunctorShortExact (kerι a₂) a₂ := ⟨fun _ => Subtype.val_injective, fun c x => ⟨fun h => ⟨⟨x, h⟩, rfl⟩, fun ⟨y, h⟩ => h ▸ y.2⟩, fun c y => by
    obtain ⟨z, hz⟩ := surj c (b₂.app c y)
    exact (ex c z y hz).imp fun _ h => h.2⟩
  have s₁ : FunctorShortExact (kerι a₂ ≫ a₁) b₁ := ⟨fun c => (injective_iff_map_eq_zero ((kerι a₂ ≫ a₁).app c).hom).2 fun x hx => Subtype.ext (inj c x.1 hx x.2),
    fun c x => ⟨fun h => by
      obtain ⟨y, e₁, e₂⟩ := ex c x 0 (h.trans (map_zero (b₂.app c).hom).symm)
      exact ⟨⟨y, e₂⟩, e₁⟩, fun ⟨y, h⟩ => h ▸ (w' c y.1).trans ((congrArg (b₂.app c).hom y.2).trans (map_zero _))⟩, surj⟩
  exact Same.middle s₀ (Same.left s₁ h₁ h₃) h₂

end MainClauses.ArithmeticGeometry.Mixed.Dr

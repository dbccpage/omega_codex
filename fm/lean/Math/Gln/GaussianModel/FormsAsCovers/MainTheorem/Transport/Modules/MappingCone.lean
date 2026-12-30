import Gln.GaussianModel.FormsAsCovers.GenericFibre.RationalHeart.NaturalCone

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Transport.Across
open CategoryTheory Limits CochainComplex mappingCone
open GenericFibreTheory.Rational (Splits)

variable {A A' : Type*} [Category A] [Abelian A] [Category A'] [Abelian A'] {F F' : A ⥤ A'} [F.Additive] [F'.Additive] (τ : F ⟶ F') {K L M : CochainComplex A ℤ}

def coneTerm (u : ∀ n, K.X n ⟶ L.X n) (n : ℤ) :
    (mappingCone ((τ.mapHomologicalComplex _).app K)).X n ⟶ (mappingCone ((τ.mapHomologicalComplex _).app L)).X n :=
  (fst _).1.v n (n + 1) rfl ≫ F.map (u _) ≫ (inl ((τ.mapHomologicalComplex _).app L)).v (n + 1) n (by omega) +
    (snd _).v n n (add_zero n) ≫ F'.map (u n) ≫ (inr ((τ.mapHomologicalComplex _).app L)).f n

theorem coneTerm_id (n) : coneTerm τ (fun n => 𝟙 (K.X n)) n = 𝟙 _ := by
  rw [coneTerm, F.map_id, F'.map_id]
  exact (congrArg₂ _ (_ ≫= Category.id_comp _) (_ ≫= Category.id_comp _)).trans (id_X _ n (n + 1) rfl)

theorem coneTerm_comp (u : ∀ n, K.X n ⟶ L.X n) (v : ∀ n, L.X n ⟶ M.X n) (n) : coneTerm τ u n ≫ coneTerm τ v n = coneTerm τ (fun n => u n ≫ v n) n := by
  simp [coneTerm]

theorem coneTerm_add (u v : ∀ n, K.X n ⟶ L.X n) (n) : coneTerm τ u n + coneTerm τ v n = coneTerm τ (fun n => u n + v n) n := by
  simp only [coneTerm, Functor.map_add, Preadditive.add_comp, Preadditive.comp_add]; abel

theorem map_f (f : K ⟶ L) (n) : (map _ _ _ _ ((τ.mapHomologicalComplex (.up ℤ)).naturality f).symm).f n = coneTerm τ f.f n := by
  simp [map, desc_f _ _ _ _ n (n + 1) rfl, coneTerm]

def mappingConeFunctor : CochainComplex A ℤ ⥤ CochainComplex A' ℤ where
  obj K := mappingCone ((τ.mapHomologicalComplex _).app K)
  map f := map _ _ _ _ ((τ.mapHomologicalComplex (.up ℤ)).naturality f).symm
  map_id _ := HomologicalComplex.hom_ext _ _ fun n => (map_f ..).trans (coneTerm_id τ n)
  map_comp _ _ := HomologicalComplex.hom_ext _ _ fun n => by rw [HomologicalComplex.comp_f, map_f, map_f, map_f, coneTerm_comp]; rfl

theorem mappingConeFunctor_map_f (f : K ⟶ L) (n) : ((mappingConeFunctor τ).map f).f n = coneTerm τ f.f n := map_f ..

instance : (mappingConeFunctor τ).Additive :=
  ⟨HomologicalComplex.hom_ext _ _ fun n => by rw [HomologicalComplex.add_f_apply, mappingConeFunctor_map_f, mappingConeFunctor_map_f, mappingConeFunctor_map_f, coneTerm_add]; rfl⟩

theorem splits {S : ShortComplex (CochainComplex A ℤ)} (h : Splits S) : Splits (S.map (mappingConeFunctor τ)) := fun n => by
  have id {K : CochainComplex A ℤ} {u : ∀ n, K.X n ⟶ K.X n} (e : ∀ n, u n = 𝟙 _) : coneTerm τ u n = 𝟙 _ := by rw [funext e, coneTerm_id]
  refine ⟨coneTerm τ (K := S.X₂) (L := S.X₁) (h · |>.some.r) n, coneTerm τ (K := S.X₃) (L := S.X₂) (h · |>.some.s) n, ?_, ?_, ?_⟩
  · exact (mappingConeFunctor_map_f τ S.f n =≫ _).trans ((coneTerm_comp ..).trans (id (h · |>.some.f_r)))
  · exact (_ ≫= mappingConeFunctor_map_f τ S.g n).trans ((coneTerm_comp ..).trans (id (h · |>.some.s_g)))
  exact (congrArg₂ _ ((_ ≫= mappingConeFunctor_map_f τ S.f n).trans (coneTerm_comp ..)) ((mappingConeFunctor_map_f τ S.g n =≫ _).trans (coneTerm_comp ..))).trans
    ((coneTerm_add ..).trans (id (h · |>.some.id)))

end FormsAsCovers.Summit.Transport.Across

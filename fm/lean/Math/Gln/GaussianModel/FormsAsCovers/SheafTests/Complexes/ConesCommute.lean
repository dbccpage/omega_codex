import Gln.GaussianModel.FormsAsCovers.SheafTests.Complexes.FormTorsion

noncomputable section
namespace FormsAsCovers.Tests.Mods
open CategoryTheory hiding map
open CategoryTheory.Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes
open RamanujanBound.Descent (cone toCone tri_cone ext_cone coneCongr coneMap ext_comp nine)
open CochainComplex (mappingCone)

section
open CochainComplex.mappingCone CochainComplex.HomComplex
variable {C : Type*} [Category C] [Preadditive C] [HasBinaryBiproducts C] {K L K' L' : CochainComplex C ℤ} {f : K ⟶ L} {f' : K' ⟶ L'} {a : K ⟶ K'} {b : L ⟶ L'}
  (w : f ≫ b = a ≫ f')

theorem inl_map {Z} (p q h) (u : _ ⟶ Z) : (inl f).v p q h ≫ (map f f' a b w).f q ≫ u = a.f p ≫ (inl f').v p q h ≫ u := by simp [map]
theorem inr_map {Z} (q) (u : _ ⟶ Z) : (inr f).f q ≫ (map f f' a b w).f q ≫ u = b.f q ≫ (inr f').f q ≫ u := by simp [map]

def exchange : mappingCone (map f f' a b w) ⟶ mappingCone (map a b f f' w.symm) :=
  desc _ (descCochain f (m := -2) (-(inl a).comp (inl _) rfl) ((inl b).comp (.ofHom (inr _)) (add_zero _)) rfl)
    (map _ _ (inr a) (inr b) (by simp [map])) (by
      rw [δ_descCochain _ _ _ _ 0 rfl, δ_neg, δ_comp _ _ _ 0 0 (-1) rfl rfl rfl, δ_comp_ofHom]
      ext p
      simp [ext_from_iff _ (p + 1) p rfl, inl_map, inr_map, Cochain.comp_v _ _ (add_neg_cancel 1) p (p + 1) p rfl (by omega)]
      simp [map])

theorem exchange_exchange : exchange w ≫ exchange w.symm = 𝟙 _ := by
  ext p
  simp [ext_from_iff _ (p + 1) p rfl, ext_from_iff _ (p + 1 + 1) (p + 1) rfl, exchange, inl_map, inr_map,
    Cochain.comp_v (n₁ := -1) (n₂ := -1) (n₁₂ := -2) _ _ _ (p + 1 + 1) (p + 1) p (by omega) (by omega)]
  simp [map]

def exchangeIso : mappingCone (map f f' a b w) ≅ mappingCone (map a b f f' w.symm) := ⟨_, _, exchange_exchange w, exchange_exchange w.symm⟩

end

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {K L : GradedComplex 𝒜 R} {E F H : 𝔸.Large R} (y z : Form 𝒜)

abbrev mulFormComplexMap₂ (K : GradedComplex 𝒜 R) : K ⟶ (twistComplex 𝒜 R y.g).obj K := ((toTwistF 𝒜 _ y.cen y.g).mapHomologicalComplex _).app K

omit [BigLength R] in
theorem mulFormComplexMap₂_comm (f : K ⟶ L) : f ≫ mulFormComplexMap₂ y L = mulFormComplexMap₂ y K ≫ (twistComplex 𝒜 R y.g).map f := ((toTwistF 𝒜 _ y.cen y.g).mapHomologicalComplex _).naturality f

def strictCone {i : E ≅ (𝔸.Q R).obj K} {j : F ≅ (𝔸.Q R).obj L} {α f} (h : Strict i j α f) : cone α ≅ (𝔸.Q R).obj (mappingCone f) :=
  (coneCongr i j h).symm ≪≫ (𝔸.isTri_cone f).coneIso

def timesCone (i : E ≅ (𝔸.Q R).obj K) : cone (E.times y.cen y.g) ≅ (𝔸.Q R).obj (mappingCone (mulFormComplexMap₂ y K)) := strictCone (Strict.toTwist i)

theorem cone_natural {C : Type*} [Category C] [Preadditive C] [HasBinaryBiproducts C] {T : C ⥤ C} [T.Additive] {K L : CochainComplex C ℤ} (f : K ⟶ L)
    (τ : ∀ K : CochainComplex C ℤ, K ⟶ (T.mapHomologicalComplex _).obj K) (h : ∀ (K L p q) (u : K.X p ⟶ L.X q), (τ K).f p ≫ T.map u = u ≫ (τ L).f q) (w) :
    τ (mappingCone f) ≫ (mappingCone.mapHomologicalComplexIso f T).hom = mappingCone.map f _ (τ K) (τ L) w := by
  ext p
  simp [mappingCone.ext_from_iff _ (p + 1) p rfl, mappingCone.mapHomologicalComplexIso, mappingCone.mapHomologicalComplexXIso,
    mappingCone.mapHomologicalComplexXIso', mappingCone.map, reassoc_of% h]

def timesSquare (f : K ⟶ L) (i : E ≅ (𝔸.Q R).obj (mappingCone f)) :
    cone (E.times y.cen y.g) ≅ (𝔸.Q R).obj (mappingCone (mappingCone.map _ _ _ _ (mulFormComplexMap₂_comm y f).symm)) :=
  strictCone (i := i) (j := (Model.twist y.g).on i ≪≫ (𝔸.Q R).mapIso (mappingCone.mapHomologicalComplexIso f _)) (by
    have := cone_natural f (mulFormComplexMap₂ y) (fun _ _ _ _ u => ((toTwistF 𝒜 _ y.cen y.g).naturality u).symm) (mulFormComplexMap₂_comm y f)
    have s := Strict.toTwist (x := y.cen) (a := y.g) i
    rw [Strict] at s ⊢
    rw [← this, Iso.trans_hom, reassoc_of% s, Functor.map_comp]; rfl) ≪≫ (𝔸.Q R).mapIso (exchangeIso (mulFormComplexMap₂_comm y f))

theorem ext_times (t : IsExt E F H) : IsExt (cone (E.times y.cen y.g)) (cone (F.times y.cen y.g)) (cone (H.times y.cen y.g)) := by
  obtain ⟨f, _, t⟩ := t
  obtain ⟨K, rfl⟩ := E.exists_Q
  obtain ⟨L, rfl⟩ := F.exists_Q
  obtain ⟨P, u, s, _, e, -⟩ := exists_left_fraction f
  exact (𝔸.isTri_cone _).isExt.of_iso (timesCone y (.refl _)).symm (timesCone y (asIso ((𝔸.Q R).map s))).symm
    (timesSquare y u (t.coneIso.symm ≪≫ strictCone (i := .refl _) (j := asIso ((𝔸.Q R).map s)) (e.trans (Category.id_comp _).symm))).symm

def coneCorner {L' : GradedComplex 𝒜 R} {f : K ⟶ L} {f' : K ⟶ L'} (e : L ≅ L') (h : f ≫ e.hom = f') : mappingCone f ≅ mappingCone f' where
  hom := mappingCone.map _ _ (𝟙 _) e.hom (by simpa)
  inv := mappingCone.map _ _ (𝟙 _) e.inv (by simp [← h])
  hom_inv_id := by simp [← mappingCone.map_comp, mappingCone.map_id]
  inv_hom_id := by simp [← mappingCone.map_comp, mappingCone.map_id]

def cornerIso {K' M M' : GradedComplex 𝒜 R} {f : K ⟶ L} {a : K ⟶ K'} {g : K' ⟶ M} {b : L ⟶ M} {g' : K' ⟶ M'} {b' : L ⟶ M'} (e : M ≅ M') (h : g ≫ e.hom = g')
    (k : b ≫ e.hom = b') (w w') : (𝔸.Q R).obj (mappingCone (mappingCone.map f g a b w)) ≅ (𝔸.Q R).obj (mappingCone (mappingCone.map f g' a b' w')) :=
  (𝔸.Q R).mapIso (coneCorner (coneCorner e h) (by simp [coneCorner, ← mappingCone.map_comp, k]))

def twistComm (a b : G) (K : GradedComplex 𝒜 R) : (twistComplex 𝒜 R b).obj ((twistComplex 𝒜 R a).obj K) ≅ (twistComplex 𝒜 R a).obj ((twistComplex 𝒜 R b).obj K) :=
  (NatIso.mapHomologicalComplex (twistAddF 𝒜 _ a b _ rfl ≪≫ (twistAddF 𝒜 _ b a _ (add_comm b a)).symm) _).app K

omit [BigLength R] in
theorem times_twistComm (a : G) (K : GradedComplex 𝒜 R) : mulFormComplexMap₂ y ((twistComplex 𝒜 R a).obj K) ≫ (twistComm a y.g K).hom = (twistComplex 𝒜 R a).map (mulFormComplexMap₂ y K) ∧
    (twistComplex 𝒜 R a).map (mulFormComplexMap₂ y K) ≫ (twistComm y.g a K).hom = mulFormComplexMap₂ y ((twistComplex 𝒜 R a).obj K) := by
  have (n : ℤ) (c d a b : G) : (K.X n).act c (d + b + a) y.x ≫ (K.X n).act _ (d + (a + b)) 1 ≫ (K.X n).act _ (d + a + b) 1 = (K.X n).act _ _ y.x := by
    rw [act_comp_one _ (by abel), act_comp_one _ (by abel)]
  exact ⟨HomologicalComplex.hom_ext _ _ fun n => GrMod.hom_ext fun d => this n (d + a) d a y.g,
    HomologicalComplex.hom_ext _ _ fun n => GrMod.hom_ext fun d => this n (d + a) d y.g a⟩

def timesComm (E : 𝔸.Large R) : cone ((cone (E.times z.cen z.g)).times y.cen y.g) ≅ cone ((cone (E.times y.cen y.g)).times z.cen z.g) :=
  timesSquare y _ (timesCone z E.complexIso) ≪≫ (𝔸.Q R).mapIso (exchangeIso _) ≪≫
    cornerIso (twistComm z.g y.g E.cx) (times_twistComm z y.g _).2 (times_twistComm y z.g _).1 _ (mulFormComplexMap₂_comm z _).symm ≪≫
    (timesSquare z _ (timesCone y E.complexIso)).symm

end FormsAsCovers.Tests.Mods

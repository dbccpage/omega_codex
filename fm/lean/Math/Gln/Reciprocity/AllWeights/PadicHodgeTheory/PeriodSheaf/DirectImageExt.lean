import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.FiniteMorphisms
import Gln.Functoriality.SmallRank.EtaleCohomology.Cech.ExtraDegeneracy
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.ProjectiveObjects
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.ExtFunctoriality
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.SkyscraperProducts

set_option maxHeartbeats 200000

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.Push

theorem ext_adj {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D] [HasExt.{0} C] [HasExt.{0} D]
    [EnoughInjectives D] {F : C ⥤ D} {G : D ⥤ C} [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G] (adj : F ⊣ G) {A : C} {A' B : D}
    (e : F.obj A ≅ A') {i : ℕ} (y : Ext.{0} A' B i) :
    ∃ x : Ext.{0} A (G.obj B) i, (Ext.mk₀ e.inv).comp
      ((x.mapExactFunctor F).comp (Ext.mk₀ (adj.counit.app B : F.obj (G.obj B) ⟶ B)) (add_zero i)) (zero_add i) = y := by
  let ε : ∀ T : D, F.obj (G.obj T) ⟶ T := fun T => adj.counit.app T
  have h1 : (Ext.mk₀ (ε A')).comp y (zero_add i) =
      ((y.mapExactFunctor G).mapExactFunctor F).comp (Ext.mk₀ (ε B)) (add_zero i) := by
    have h := EtaleCohomologyTheory.ext_map_nat adj.counit y
    rw [EtaleCohomologyTheory.ext_map_id, EtaleCohomologyTheory.ext_map_comp] at h
    exact h
  have h2 : F.map (adj.homEquiv _ _ e.hom) ≫ ε A' = e.hom := EtaleCohomologyTheory.map_homEquiv_comp_counit adj e.hom
  refine ⟨(Ext.mk₀ (adj.homEquiv _ _ e.hom)).comp (y.mapExactFunctor G) (zero_add i), ?_⟩
  change (Ext.mk₀ e.inv).comp (Ext.comp _ (Ext.mk₀ (ε B)) (add_zero i)) (zero_add i) = y
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Ext.comp_assoc_of_third_deg_zero, ← h1,
    Ext.mk₀_comp_mk₀_assoc, Ext.mk₀_comp_mk₀_assoc, Category.assoc, h2, e.inv_hom_id, Ext.mk₀_id_comp]

theorem epi_of_isIso {Λ : Type} [CommRing Λ] {Z X : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i] {F : EtaleCohomologyTheory.Sh Λ X}
    {G : EtaleCohomologyTheory.Sh Λ Z} (u : F ⟶ (EtaleCohomologyTheory.push Λ i).obj G) (hu : IsIso ((EtaleCohomologyTheory.pb Λ i).map u)) : Epi u := by
  refine EtaleCohomologyTheory.epi_of_small u fun x _ => ?_
  by_cases hx : x.pt ∈ Set.range i
  · obtain ⟨y, hy⟩ := EtaleCohomologyTheory.lift_closed4j (i := i) x.x hx
    have h : IsIso ((EtaleCohomologyTheory.pb Λ i ⋙ EtaleCohomologyTheory.pb Λ y).map u) := inferInstanceAs (IsIso ((EtaleCohomologyTheory.pb Λ y).map ((EtaleCohomologyTheory.pb Λ i).map u)))
    have : IsIso ((EtaleCohomologyTheory.pb Λ x.x).map u) := (NatIso.isIso_map_iff (EtaleCohomologyTheory.pbComp Λ y i x.x hy) u).1 h
    infer_instance
  · exact ⟨fun _ _ _ => (EtaleCohomologyTheory.isZero_pb_push_of_not_mem_range x hx G).eq_of_src _ _⟩

theorem push_van {Λ : Type} [CommRing Λ] {Z X : Scheme.{0}} (i : Z ⟶ X) (G : EtaleCohomologyTheory.Sh Λ Z) (U : X.Etale)
    (h : ∀ x : U.left, EtaleCohomologyTheory.eh U x ∉ Set.range i) : Subsingleton (((EtaleCohomologyTheory.push Λ i).obj G).obj.obj (Opposite.op U)) :=
  EtaleCohomologyTheory.sh_empty G ((EtaleCohomologyTheory.bcE i).obj U) ⟨fun w => h (EtaleCohomologyTheory.etaleBaseChangeFst i U w) ⟨EtaleCohomologyTheory.eh ((EtaleCohomologyTheory.bcE i).obj U) w, by
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, (EtaleCohomologyTheory.etaleBaseChange_isPullback i U).w]⟩⟩

theorem exists_push_const_iso_restrictScalars {Λ Λ' : Type} [CommRing Λ] [CommRing Λ'] {σ : Λ →+* Λ'} {Z X : Scheme.{0}} (i : Z ⟶ X)
    {N : ModuleCat.{0} Λ} {M : ModuleCat.{0} Λ'} (r : EtaleCohomologyTheory.RestrictScalarsIdentification σ N M) :
    ∃ B : EtaleCohomologyTheory.Sh Λ' X, Nonempty ((EtaleCohomologyTheory.push Λ i).obj ((EtaleCohomologyTheory.cst Λ Z).obj N) ≅ (EtaleCohomologyTheory.restrictScalarsSheaf σ X).obj B) :=
  ⟨(EtaleCohomologyTheory.push Λ' i).obj ((EtaleCohomologyTheory.cst Λ' Z).obj M), ⟨(EtaleCohomologyTheory.push Λ i).mapIso (r.sh Z).symm⟩⟩

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.Push

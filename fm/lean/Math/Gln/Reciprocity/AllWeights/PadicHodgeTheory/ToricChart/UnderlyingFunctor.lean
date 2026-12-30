import Gln.Functoriality.SmallRank.HomologicalAlgebra.FunctorCohomology.ProjectiveResolutions
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PerfectRings.AdicCompletion

set_option maxHeartbeats 200000

noncomputable section

open CategoryTheory CategoryTheory.Abelian PerfectRingCohomology

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.Torus

theorem exists_bridge {C : Type 1} [Category.{0} C] {S S' : Type} [CommRing S] [CommRing S'] (F : C ⥤ ModuleCat.{0} S)
    (F' : C ⥤ ModuleCat.{0} S') (i : (ab S).obj F ≅ (ab S').obj F') (q : ℕ) : ∃ b : FunctorExtGroup (ZZ C) F q ≃+ FunctorExtGroup (ZZ C) F' q,
      (∀ (r : S) (r' : S'), (ab S).map (r • 𝟙 F) ≫ i.hom = i.hom ≫ (ab S').map (r' • 𝟙 F') → ∀ x, b (r • x) = r' • b x) ∧
        ∀ (G : C ⥤ C) (e : G ⋙ (ab S).obj F ⟶ (ab S).obj F) (e' : G ⋙ (ab S').obj F' ⟶ (ab S').obj F'),
          e ≫ i.hom = Functor.whiskerLeft G i.hom ≫ e' → ∀ x, b (pull G e q x) = pull G e' q (b x) := by
  refine ⟨{ toFun x := Ext.comp (X := ZZ C) x (Ext.mk₀ i.hom) (add_zero q)
            invFun x := Ext.comp (X := ZZ C) x (Ext.mk₀ i.inv) (add_zero q)
            left_inv x := (post_post (P := ZZ C) x _ _).trans (by rw [i.hom_inv_id]; exact Ext.comp_mk₀_id _)
            right_inv x := (post_post (P := ZZ C) x _ _).trans (by rw [i.inv_hom_id]; exact Ext.comp_mk₀_id _)
            map_add' x y := Ext.add_comp x y _ _ }, fun r r' h x => ?_, fun G e e' h x => ?_⟩
  · exact (post_post (P := ZZ C) x _ _).trans ((congrArg (fun u => Ext.comp (X := ZZ C) x (Ext.mk₀ u) (add_zero q)) h).trans
      (post_post (P := ZZ C) x _ _).symm)
  · refine (post_post (P := ZZ C) (extWhiskerHom G (P := ZZ C) x) e i.hom).trans
      ((congrArg (fun u => Ext.comp (X := ZZ C) (extWhiskerHom G (P := ZZ C) x) (Ext.mk₀ u) (add_zero q)) h).trans
        ((post_post (P := ZZ C) (extWhiskerHom G (P := ZZ C) x) _ e').symm.trans ?_))
    exact congrArg (fun y => Ext.comp (X := ZZ C) y (Ext.mk₀ e') (add_zero q)) (extWhiskerHom_postcomp G (P := ZZ C) x i.hom).symm

variable {C : Type 1} [Category.{0} C] {S S' : Type} [CommRing S] [CommRing S'] {F : C ⥤ ModuleCat.{0} S} {F' : C ⥤ ModuleCat.{0} S'}

def addMk (a : ∀ c, F.obj c ≃+ F'.obj c) (nat : ∀ {c c'} (u : c ⟶ c') x, a c' (F.map u x) = F'.map u (a c x)) :
    (ab S).obj F ⟶ (ab S').obj F' where
  app c := AddCommGrpCat.ofHom (AddMonoidHom.mk' (fun x => ULift.up (a c x.down))
    fun x y => congrArg ULift.up (map_add (a c) x.down y.down))
  naturality _ _ u := by ext x; exact congrArg ULift.up (nat u x.down)

theorem exists_bridge' (a : ∀ c, F.obj c ≃+ F'.obj c) (nat : ∀ {c c'} (u : c ⟶ c') x, a c' (F.map u x) = F'.map u (a c x)) (q : ℕ) :
    ∃ b : FunctorExtGroup (ZZ C) F q ≃+ FunctorExtGroup (ZZ C) F' q,
      (∀ (r : S) (r' : S'), (∀ c x, a c (r • x) = r' • a c x) → ∀ x, b (r • x) = r' • b x) ∧
        ∀ (G : C ⥤ C) (e : G ⋙ (ab S).obj F ⟶ (ab S).obj F) (σ : S' →+* S') (t : ∀ c, (G ⋙ F').obj c →ₛₗ[σ] F'.obj c)
          (ht : ∀ {c c'} (u : c ⟶ c') x, t c' ((G ⋙ F').map u x) = F'.map u (t c x)),
          (∀ c (x : F.obj (G.obj c)), ∃ y : F.obj c, e.app c ⟨x⟩ = ⟨y⟩ ∧ a c y = t c (a (G.obj c) x)) →
            ∀ x, b (pull G e q x) = FunctorExtGroup.semilinearMap₂ (P := ZZ C) _ (semiMk_semi t ht) (FunctorExtGroup.res G (P := ZZ C) (F := F') (q := q) (b x)) := by
  have nat' : ∀ {c c'} (u : c ⟶ c') x, (a c').symm (F'.map u x) = F.map u ((a c).symm x) := fun {c c'} u x =>
    (a c').symm_apply_eq.2 (by rw [nat, AddEquiv.apply_symm_apply])
  obtain ⟨b, h₁, h₂⟩ := exists_bridge F F'
    { hom := addMk a nat
      inv := addMk (fun c => (a c).symm) nat'
      hom_inv_id := by ext c x; exact congrArg ULift.up ((a c).symm_apply_apply x.down)
      inv_hom_id := by ext c x; exact congrArg ULift.up ((a c).apply_symm_apply x.down) } q
  refine ⟨b, fun r r' h => h₁ r r' (by ext c x; exact congrArg ULift.up (h c x.down)), fun G e σ t ht h x =>
    h₂ G e (semiMk t ht) ?_ x⟩
  ext c x
  obtain ⟨y, hy, hy'⟩ := h c x.down
  exact (congrArg (fun z => (addMk a nat).app c z) hy).trans (congrArg ULift.up hy')

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.Torus

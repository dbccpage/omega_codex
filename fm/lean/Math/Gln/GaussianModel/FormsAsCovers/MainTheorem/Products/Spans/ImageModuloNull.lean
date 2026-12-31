import Gln.GaussianModel.FormsAsCovers.QuantitativeTransport.Roof.Rows
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SubspaceLattice.RealLengths

set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Products.Spans
open CategoryTheory Limits RamanujanBound FormsAsCovers.Rate.Roof
open GenericFibreTheory.Rational (toQuot serreQuotientLength)
variable {R : Type} [Ring R] [BigLength R] {V U : ModuleCat.{0} R} {W W' X X' : Serre.Quot (BigLength.null R)} {A B : Submodule R V}
  {π : (toQuot R).obj V ≅ X} {w : W ⟶ X} {w' : W' ⟶ X}

def IsImage (π : (toQuot R).obj V ≅ X) (A : Submodule R V) (w : W ⟶ X) : Prop :=
  ∀ ⦃Z⦄ (q : X ⟶ Z), (toQuot R).map (ModuleCat.ofHom A.subtype) ≫ π.hom ≫ q = 0 ↔ w ≫ q = 0

theorem isImage_range (π : _ ≅ X) (f : U ⟶ V) : IsImage π f.hom.range ((toQuot R).map f ≫ π.hom) := fun _ q => by
  have := (ModuleCat.epi_iff_surjective (ModuleCat.ofHom f.hom.rangeRestrict)).2 f.hom.surjective_rangeRestrict
  rw [← cancel_epi ((toQuot R).map (ModuleCat.ofHom f.hom.rangeRestrict)), ← Functor.map_comp_assoc, comp_zero, Category.assoc]; rfl

theorem ghost {T : ShortComplex (Serre.Quot (BigLength.null R))} (h : T.Exact) {x : W ⟶ T.X₂} {q : T.X₂ ⟶ X} (a : x ≫ T.g = 0) (b : T.f ≫ q = 0) : x ≫ q = 0 := by
  obtain ⟨_, p, _, y, e⟩ := h.exact_up_to_refinements x a
  rw [← cancel_epi p, reassoc_of% e, b]; simp

theorem exists_isImage (π : (toQuot R).obj V ≅ X) (w : W ⟶ X) : ∃ A, IsImage π A w := by
  obtain ⟨Z, c, z, ex⟩ : ∃ (Z : _) (c : _ ⟶ Z) (z : _), (ShortComplex.mk (w ≫ π.inv) c z).Exact := ⟨_, _, _, ShortComplex.exact_cokernel _⟩
  obtain ⟨Z, rfl⟩ := GenericFibreTheory.Rational.toQuot_surjective Z
  obtain ⟨_, f, s, _, e⟩ := GenericFibreTheory.Rational.exists_fraction c
  have k := ((ShortComplex.moduleCat_exact_iff (.mk (ModuleCat.ofHom f.hom.ker.subtype) f (by ext v; exact v.2))).2 fun v h => ⟨⟨v, h⟩, rfl⟩).map (toQuot R)
  refine ⟨f.hom.ker, fun _ q => ⟨fun h => by simpa using ghost k (x := w ≫ π.inv) ((_ ≫= e.symm).trans (by rw [← Category.assoc, z, zero_comp])) h, fun h =>
    ghost ex (zero_of_comp_mono ((toQuot R).map s) ((Category.assoc ..).trans ((_ ≫= e).trans (ShortComplex.zero (.map (.mk (ModuleCat.ofHom f.hom.ker.subtype) f (by ext v; exact v.2)) (toQuot R))))))
      (by simpa)⟩⟩

theorem serreQuotientRank_le (h : w ≫ cokernel.π w' = 0) : serreQuotientRank w ≤ serreQuotientRank w' :=
  kernel.lift_ι _ w h ▸ (serreQuotientRank_comp_le ..).trans ((serreQuotientRank_le_src _).trans (serreQuotientRank_eq _ _ (Abelian.image.fac w')).ge)

namespace IsImage

theorem top : IsImage π ⊤ (𝟙 X) := fun _ q => by
  have := isImage_range π (𝟙 V); rw [ModuleCat.hom_id, LinearMap.range_id] at this
  simpa using this q

theorem iSup {κ : Type} [Fintype κ] {A : κ → Submodule R V} {Z} (q : X ⟶ Z) :
    (toQuot R).map (ModuleCat.ofHom (⨆ i, A i).subtype) ≫ π.hom ≫ q = 0 ↔ ∀ i, (toQuot R).map (ModuleCat.ofHom (A i).subtype) ≫ π.hom ≫ q = 0 := by
  classical
  have mono {A B : Submodule R V} (l : A ≤ B) (h : (toQuot R).map (ModuleCat.ofHom B.subtype) ≫ π.hom ≫ q = 0) : (toQuot R).map (ModuleCat.ofHom A.subtype) ≫ π.hom ≫ q = 0 :=
    ((toQuot R).map_comp_assoc (ModuleCat.ofHom (Submodule.inclusion l)) (ModuleCat.ofHom B.subtype) _).trans ((_ ≫= h).trans comp_zero)
  refine ⟨fun h i => mono (le_iSup A i) h, fun h => mono ?_
    ((isImage_range π (∑ i, ModuleCat.ofHom (.proj (φ := (A ·)) i) ≫ ModuleCat.ofHom (A i).subtype) q).2 (by simp [Preadditive.sum_comp, h]))⟩
  refine iSup_le fun i v m => ⟨Pi.single i ⟨v, m⟩, ?_⟩
  rw [ModuleCat.hom_sum, LinearMap.sum_apply, Fintype.sum_eq_single i fun j ne => by simp [ne]]; simp

theorem bot : IsImage π ⊥ (0 : W ⟶ X) := fun _ q => by simp [Subsingleton.eq_zero (Submodule.subtype (⊥ : Submodule R V))]

variable (h : IsImage π A w)
include h

theorem sup (k : IsImage π B w') {v : X' ⟶ X} (both : ∀ ⦃Z⦄ (q : X ⟶ Z), v ≫ q = 0 ↔ w ≫ q = 0 ∧ w' ≫ q = 0) : IsImage π (A ⊔ B) v := by
  rw [sup_eq_iSup]; exact fun _ q => (iSup q).trans (Bool.forall_bool.trans ((and_congr (k q) (h q)).trans (and_comm.trans (both q).symm)))

theorem map {π' : (toQuot R).obj U ≅ X'} {φ : V ⟶ U} {f} (e : (toQuot R).map φ ≫ π'.hom = π.hom ≫ f) : IsImage π' (A.map φ.hom) (w ≫ f) := fun _ q => by
  have := isImage_range π' (ModuleCat.ofHom A.subtype ≫ φ)
  rw [ModuleCat.hom_comp, LinearMap.range_comp, ModuleCat.hom_ofHom, A.range_subtype] at this
  simpa [this q, reassoc_of% e] using h (f ≫ q)

theorem rank : serreQuotientRank w = elen (ModuleCat.of R A) := by
  have := (ModuleCat.mono_iff_injective (ModuleCat.ofHom A.subtype)).2 Subtype.val_injective
  exact ((serreQuotientRank_le ((h _).1 (by rw [← Category.assoc, cokernel.condition]))).antisymm (serreQuotientRank_le ((Category.assoc ..).trans ((h _).2 (cokernel.condition _))))).trans
    (serreQuotientRank_eq (𝟙 _) ((toQuot R).map (ModuleCat.ofHom A.subtype) ≫ π.hom) (Category.id_comp _))

end IsImage
end FormsAsCovers.Summit.Products.Spans

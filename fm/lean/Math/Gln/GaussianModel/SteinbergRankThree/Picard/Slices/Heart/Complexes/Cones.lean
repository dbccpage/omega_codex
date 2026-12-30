import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Heart.Complexes.Basic

noncomputable section

namespace SteinbergRankThree.Picard.Slices.Cubes
open CategoryTheory Limits CochainComplex mappingCone HomComplex

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

variable {B C : Type} [SmallCategory B] [Abelian B] [SmallCategory C] [Abelian C]

theorem shortExact_of_square {W X Y Z : B} {a : W ⟶ X} {b : W ⟶ Y} {c : X ⟶ Z} {d : Y ⟶ Z} (h : BicartesianSq a b c d) :
    h.toCommSq.shortComplex'.ShortExact where
  exact := h.toIsPullback.exact_shortComplex'
  mono_f := h.toIsPullback.mono_shortComplex'_f
  epi_g := ⟨fun _ _ e => h.toIsPushout.hom_ext (by simpa using biprod.inl ≫= e) (by simpa using biprod.inr ≫= e)⟩

theorem square_of_terms {W X Y Z : CochainComplex B ℤ} {a : W ⟶ X} {b : W ⟶ Y} {c : X ⟶ Z} {d : Y ⟶ Z}
    (h : ∀ n, BicartesianSq (a.f n) (b.f n) (c.f n) (d.f n)) : BicartesianSq a b c d :=
  have w : a ≫ c = b ≫ d := by ext n; exact (h n).w
  .of_isPullback_isPushout
    ⟨⟨w⟩, ⟨HomologicalComplex.isLimitOfEval _ _ fun n => (isLimitMapConePullbackConeEquiv _ w).symm (h n).toIsPullback.isLimit⟩⟩
    ⟨⟨w⟩, ⟨HomologicalComplex.isColimitOfEval _ _ fun n => (isColimitMapCoconePushoutCoconeEquiv _ w).symm (h n).toIsPushout.isColimit⟩⟩

@[simps] def cones : Arrow (CochainComplex B ℤ) ⥤ CochainComplex B ℤ where
  obj f := mappingCone f.hom
  map s := map _ _ s.left s.right s.w.symm
  map_id _ := map_id _
  map_comp _ _ := map_comp ..

def conesIso (F : B ⥤ C) [F.Additive] : cones ⋙ F.mapHomologicalComplex _ ≅ (F.mapHomologicalComplex _).mapArrow ⋙ cones :=
  NatIso.ofComponents (fun f => mapHomologicalComplexIso f.hom F) fun s => by
    ext n
    apply ext_to _ n (n + 1) rfl <;>
      simp [mapHomologicalComplexIso, mapHomologicalComplexXIso, mappingCone.map, desc_f _ _ _ _ n (n + 1) rfl, ← F.map_comp, -Functor.map_comp, -Functor.map_add]

def conesδ : cones ⟶ Arrow.leftFunc ⋙ CategoryTheory.shiftFunctor (CochainComplex B ℤ) (1 : ℤ) :=
  -⟨fun f => (triangle f.hom).mor₃, fun _ _ s => (triangleMap _ _ s.left s.right s.w.symm).comm₃.symm⟩

variable (S : ShortComplex (CochainComplex B ℤ))

def toCone : S.X₁⟦(1 : ℤ)⟧ ⟶ mappingCone S.g := (rotateHomotopyEquiv S.f).hom ≫ map _ _ (𝟙 _) (descShortComplex S) (by simp)

theorem toCone_f (n : ℤ) : (toCone S).f n = S.f.f (n + 1) ≫ (inl S.g).v (n + 1) n (by omega) := by
  simp [toCone, rotateHomotopyEquiv, mappingCone.map, lift_f _ _ _ _ n (n + 1) rfl, Cochain.leftShift_v _ 1 1 _ n (n + 1) rfl (n + 1) (add_zero _),
    Cochain.leftShift_v (inl S.f) 1 0 _ n n (add_zero _) (n + 1) (by omega), Int.negOnePow_even 2 ⟨1, rfl⟩]

theorem toCone_δ : toCone S ≫ conesδ.app (.mk S.g) = S.f⟦1⟧' := by
  ext n
  simp [toCone_f, conesδ]

variable {S}

theorem toCone_natural {S'} (s : S ⟶ S') : s.τ₁⟦1⟧' ≫ toCone S' = toCone S ≫ map _ _ s.τ₂ s.τ₃ s.comm₂₃.symm := by
  ext n
  have : s.τ₁.f (n + 1) ≫ S'.f.f _ = S.f.f _ ≫ s.τ₂.f _ := congr($(s.comm₁₂).f (n + 1))
  simp [toCone_f, mappingCone.map, reassoc_of% this]

theorem quasiIso_toCone (h : S.ShortExact) : QuasiIso (toCone S) := by
  let _ := HasDerivedCategory.standard B
  have := quasiIso_descShortComplex h
  have : QuasiIso (map (inr S.f) S.g (𝟙 _) (descShortComplex S) (by simp)) := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).1 <|
    Pretriangulated.isIso₃_of_isIso₁₂ (DerivedCategory.Q.mapTriangle.map (triangleMap (inr S.f) S.g (𝟙 _) (descShortComplex S) (by simp)))
      (DerivedCategory.mappingCone_triangle_distinguished _) (DerivedCategory.mappingCone_triangle_distinguished _)
      (by dsimp; infer_instance) (by dsimp; infer_instance)
  unfold toCone
  infer_instance

end SteinbergRankThree.Picard.Slices.Cubes

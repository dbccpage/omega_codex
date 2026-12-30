import Gln.GaussianModel.Ramanujan.Stability.Basic
import Mathlib.CategoryTheory.Triangulated.TStructure.AbelianSubcategory
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.CategoryTheory.Abelian.Exact

noncomputable section
namespace RamanujanBound.Slicing
open CategoryTheory Limits Real ZeroObject Triangulated

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  (σ : Slicing D) (θ : ℝ)

abbrev heart : ObjectProperty D := σ.Between θ (θ + π)

abbrev Heart := (σ.heart θ).FullSubcategory

instance : (σ.heart θ).IsClosedUnderIsomorphisms := ⟨fun e h => Between.of_iso h e⟩

instance : (σ.heart θ).ContainsZero := ⟨0, isZero_zero D, .zero (isZero_zero D)⟩

instance : (σ.heart θ).IsClosedUnderBinaryProducts := .mk' <| by
  rintro _ ⟨F, h⟩
  exact (Between.biprod (h _) (h _)).of_iso (biprod.isoProd _ _ ≪≫ (HasLimit.isoOfNatIso (diagramIsoPair F)).symm)

instance : (σ.heart θ).IsClosedUnderFiniteProducts := .mk'

variable {σ θ}

theorem Heart.perp ⦃X Y : σ.Heart θ⦄ ⦃n : ℤ⦄ (f : (σ.heart θ).ι.obj X ⟶ ((σ.heart θ).ι.obj Y)⟦n⟧) (h : n < 0) : f = 0 :=
  have : (n : ℝ) ≤ -1 := mod_cast Int.le_sub_one_of_lt h
  X.2.2.perp (Y.2.1.shift (θ := θ + π) n (by nlinarith [pi_pos])) le_rfl f

theorem Heart.admissible : AbelianSubcategory.admissibleMorphism (σ.heart θ).ι = ⊤ := by
  refine top_unique fun X Y f _ C _ _ t => ?_
  have t : IsExt X.obj Y.obj C := (isTri_of_mem t).isExt
  have p : σ.above (θ - π) C := t.above₃ X.2.1 Y.2.1.mono
  exact ⟨⟨(σ.lo θ C)⟦(-1 : ℤ)⟧, (p.between_lo θ).shift _⟩, ⟨σ.hi θ C, (t.below₃ X.2.2 Y.2.2).between_hi θ⟩,
    (σ.isExt θ C).iso₁ (shiftNegShift _ (1 : ℤ)).symm⟩

variable [IsTriangulated D] {A B C K : D} {a : ℝ}

instance : Abelian (σ.Heart θ) := AbelianSubcategory.abelian (σ.heart θ).ι Heart.perp Heart.admissible

theorem exists_image {f : A ⟶ B} {g : B ⟶ C} (t : IsTri f g) (h : σ.below (θ + π) A) (h' : σ.above θ B) :
    ∃ (I : D) (p : A ⟶ I) (i : I ⟶ B), p ≫ i = f ∧ σ.Between θ (θ + π) I ∧ IsTri i (g ≫ σ.hiπ θ C) ∧ ∃ q : I ⟶ σ.lo θ C, IsTri p q :=
  have ⟨I, i, s⟩ := IsTri.cocone (g ≫ σ.hiπ θ C)
  have ⟨p, q, k, e, _⟩ := t.octahedral_cocone (σ.isTri θ C) s
  ⟨I, p, i, e, ⟨s.isExt.above₁ h' (σ.above_hi θ C), k.isExt.below₂ h (σ.below_lo θ C).mono⟩, s, q, k⟩

namespace Heart
variable {X Y : σ.Heart θ}

theorem isZero_iff : IsZero X ↔ IsZero X.obj := ⟨(σ.heart θ).ι.map_isZero, IsZero.of_full_of_faithful_of_isZero (σ.heart θ).ι X⟩

theorem mono_iff {f : X ⟶ Y} {g : Y.obj ⟶ C} (t : IsTri f.hom g) : Mono f ↔ σ.above θ C := by
  refine ⟨fun _ => ?_, fun h => ⟨fun {Z} u v e => ObjectProperty.hom_ext _ (t.cancel_left (Z.2.2.perp (h.shift (θ := θ + π) _)) (congrArg (·.hom) e))⟩⟩
  obtain ⟨e, s⟩ := t.inv
  let u : (⟨_, (s.isExt.above₁ X.2.1 Y.2.1).between_lo _⟩ : σ.Heart θ) ⟶ X := ObjectProperty.homMk (σ.loι _ _ ≫ e)
  have : u = 0 := zero_of_comp_mono f (by ext; simp [u, s.zero])
  have : σ.loι (θ + π) (C⟦(-1 : ℤ)⟧) = 0 :=
    s.cancel_left ((σ.below_lo (θ + π) _).perp (Y.2.1.shift (θ := θ + π) _)) (by simpa [u] using congrArg (·.hom) this)
  exact above.of_shift (a := θ + π) (n := -1) (isZero_lo.1 ((IsZero.iff_id_eq_zero _).2 ((σ.below_lo ..).hom_ext (by simp [this]))))

theorem epi_iff {f : X ⟶ Y} {g : Y.obj ⟶ C} (t : IsTri f.hom g) : Epi f ↔ σ.below θ C := by
  refine ⟨fun _ => ?_, fun h => Preadditive.epi_of_cancel_zero _ fun {Z} u e => ?_⟩
  · let u : Y ⟶ ⟨_, (t.isExt.below₃ X.2.2 Y.2.2).between_hi _⟩ := ObjectProperty.homMk (g ≫ σ.hiπ _ _)
    have : u = 0 := zero_of_epi_comp f (by ext; simp [u, t.zero_assoc])
    have : σ.hiπ θ C = 0 := t.cancel_right ((X.2.2.shift (θ := θ) _).perp (σ.above_hi θ _)) (by simpa [u] using congrArg (·.hom) this)
    exact isZero_hi.1 ((IsZero.iff_id_eq_zero _).2 ((σ.above_hi ..).hom_ext (by simp [this])))
  · obtain ⟨v, k⟩ := t.desc u.hom (congrArg (·.hom) e)
    ext; simp [← k, h.perp Z.2.1 le_rfl v]

theorem shortExact_iff {S : ShortComplex (σ.Heart θ)} : S.ShortExact ↔ IsTri S.f.hom S.g.hom := by
  have k {S : ShortComplex (σ.Heart θ)} (t : IsTri S.f.hom S.g.hom) : S.ShortExact :=
    .mk' (S.exact_of_f_is_kernel (AbelianSubcategory.isLimitKernelForkOfDistTriang perp S.f S.g _ t.choose_spec)) ((mono_iff t).2 S.X₃.2.1)
      ((epi_iff t.rot.choose_spec).2 (S.X₁.2.2.shift _))
  refine ⟨fun h => ?_, k⟩
  obtain ⟨C, g, t⟩ := IsTri.cone S.f.hom
  let Q : σ.Heart θ := ⟨C, (mono_iff t).1 h.mono_f, t.isExt.below₃ S.X₁.2.2 S.X₂.2.2⟩
  have c := (k (S := .mk (X₃ := Q) S.f (ObjectProperty.homMk g) (ObjectProperty.hom_ext _ t.zero)) t).gIsCokernel
  exact t.of_iso (.refl _) (.refl _) ((σ.heart θ).ι.mapIso (c.coconePointUniqueUpToIso h.gIsCokernel)) (by simp)
    ((congrArg (·.hom) (c.comp_coconePointUniqueUpToIso_hom h.gIsCokernel .one)).trans (Category.id_comp _).symm)

theorem isTri_cokernel (f : X ⟶ Y) [Mono f] : IsTri f.hom (cokernel.π f).hom := shortExact_iff.1 ⟨ShortComplex.exact_cokernel f⟩

theorem isTri_kernel (f : X ⟶ Y) [Epi f] : IsTri (kernel.ι f).hom f.hom := shortExact_iff.1 ⟨ShortComplex.exact_kernel f⟩

theorem isTri_toImage (f : X ⟶ Y) : IsTri (kernel.ι f).hom (factorThruImage f).hom :=
  have e : kernel.ι f ≫ factorThruImage f = 0 := comp_factorThruImage_eq_zero (kernel.condition f)
  shortExact_iff.1 ⟨(ShortComplex.mk _ _ e).exact_of_f_is_kernel (isKernelOfComp (image.ι f) f (kernelIsKernel f) e (image.fac f))⟩

theorem isTri_image (f : X ⟶ Y) : IsTri (image.ι f).hom (cokernel.π f).hom :=
  have e : image.ι f ≫ cokernel.π f = 0 := image_ι_comp_eq_zero (cokernel.condition f)
  shortExact_iff.1 ⟨(ShortComplex.mk _ _ e).exact_of_g_is_cokernel (isCokernelOfComp (factorThruImage f) f (cokernelIsCokernel f) e (image.fac f))⟩

theorem cuts_cone {f : X ⟶ Y} {g : Y.obj ⟶ C} (t : IsTri f.hom g) : σ.Cuts θ ((kernel f).obj⟦(1 : ℤ)⟧) C (cokernel f).obj :=
  have ⟨_, _, k, _⟩ := (isTri_toImage f).rot.choose_spec.exists_octahedron (s := g) (isTri_image f) (by rwa [← image.fac f] at t)
  ⟨k.isExt, (kernel f).2.2.shift _, (cokernel f).2.1⟩

theorem above_of_mono (f : X ⟶ Y) [Mono f] (h : σ.above a Y.obj) : σ.above a X.obj := by
  rcases le_total a (θ + π) with l | l
  · exact (isTri_cokernel f).isExt.above₁ h (cokernel f).2.1
  · exact .zero (isZero_iff.1 (.of_mono f (isZero_iff.2 (Y.2.2.isZero h))))

theorem below_of_epi (f : X ⟶ Y) [Epi f] (h : σ.below a X.obj) : σ.below a Y.obj := by
  rcases le_total θ a with l | l
  · exact (isTri_kernel f).isExt.below₃ (kernel f).2.2 h
  · exact .zero (isZero_iff.1 (.of_epi f (isZero_iff.2 (h.isZero X.2.1))))

end Heart
end RamanujanBound.Slicing

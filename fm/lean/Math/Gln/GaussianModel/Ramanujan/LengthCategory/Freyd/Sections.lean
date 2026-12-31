import Gln.GaussianModel.Ramanujan.LengthCategory.Freyd.AdditiveFunctions
import Gln.GaussianModel.Ramanujan.LengthCategory.Freyd.PositiveObjects
import Gln.GaussianModel.Ramanujan.LengthCategory.Freyd.SmallValues

noncomputable section
namespace RamanujanBound
open CategoryTheory Limits
universe v u
variable {C : Type u} [Category.{v} C] [Abelian C] {ν : C → ℝ} {P Q D E : Type*} [Category P] [Category Q]
  [Category D] [Abelian D] [SemiLength D] [Category E] [Abelian E] [Length E]

structure IsSections (ν : C → ℝ) (F : P ⥤ C) (Φ : P ⥤ D) : Prop where
  euler : IsEuler ν
  rank_map {X Y : P} (f : X ⟶ Y) : rank (Φ.map f) = nuPlus ν (F.obj X) - nuPlus ν (kernel (F.map f))

namespace IsSections
variable {F : P ⥤ C} {Φ : P ⥤ D} {Ψ : P ⥤ E} {X Y : P}

theorem comp (h : IsSections ν F Φ) (J : Q ⥤ P) : IsSections ν (J ⋙ F) (J ⋙ Φ) := ⟨h.euler, fun f => h.rank_map (J.map f)⟩
theorem of_sameRanks (h : IsSections ν F Φ) (s : SameRanks Ψ Φ) : IsSections ν F Ψ := ⟨h.euler, fun f => (s f).trans (h.rank_map f)⟩

theorem len_obj (h : IsSections ν F Φ) (X : P) : len (Φ.obj X) = nuPlus ν (F.obj X) := by
  rw [← rank_id, ← Φ.map_id, h.rank_map, h.euler.plus_of_isZero (isZero_kernel_of_mono _), sub_zero]

theorem len_of_positive (h : IsSections ν F Φ) (p : NuPositive ν (F.obj X)) : len (Φ.obj X) = ν (F.obj X) :=
  (h.len_obj X).trans (h.euler.plus_of_positive p)

theorem len_kernel (h : IsSections ν F Φ) (f : X ⟶ Y) : len (kernel (Φ.map f)) = nuPlus ν (kernel (F.map f)) := by
  rw [RamanujanBound.len_kernel, h.len_obj, h.rank_map, sub_sub_cancel]

theorem rank_of_positive (h : IsSections ν F Φ) (f : X ⟶ Y) (p : NuPositive ν (F.obj X)) :
    rank (Φ.map f) = ν (image (F.map f)) - nuMinus ν (kernel (F.map f)) := by
  rw [h.rank_map, h.euler.plus_of_positive p, nuMinus, h.euler.additive.kernel]; ring

theorem len_cokernel (h : IsSections ν F Φ) (f : X ⟶ Y) (p : NuPositive ν (F.obj X)) (q : NuPositive ν (F.obj Y)) :
    len (cokernel (Φ.map f)) = ν (cokernel (F.map f)) + nuMinus ν (kernel (F.map f)) := by
  rw [RamanujanBound.len_cokernel, h.rank_of_positive f p, h.len_of_positive q, h.euler.additive.cokernel]; ring

theorem mono (h : IsSections ν F Ψ) (f : X ⟶ Y) [Mono (F.map f)] : Mono (Ψ.map f) := by
  rw [mono_iff_rank, h.rank_map, h.len_obj, h.euler.plus_of_isZero (isZero_kernel_of_mono _), sub_zero]

theorem isIso (h : IsSections ν F Ψ) (f : X ⟶ Y) [IsIso (F.map f)] : IsIso (Ψ.map f) :=
  have := h.mono f
  isIso_of_mono_of_len_le _ (by rw [h.len_obj, h.len_obj, h.euler.plus_congr (asIso (F.map f))])

variable [HasZeroMorphisms P] [F.PreservesZeroMorphisms] [Φ.PreservesZeroMorphisms] [Ψ.PreservesZeroMorphisms]

theorem len_homology (h : IsSections ν F Φ) (S : ShortComplex P) (p : NuPositive ν (F.obj S.X₁)) :
    len (S.map Φ).homology = nuPlus ν (S.map F).homology + nuMinus ν (kernel (F.map S.f)) := by
  have a : _ = len (Φ.obj S.X₂) - rank (Φ.map S.f) - rank (Φ.map S.g) := RamanujanBound.len_homology (S.map Φ)
  have b : _ = ν (F.obj S.X₂) - ν (image (F.map S.f)) - ν (image (F.map S.g)) := h.euler.additive.homology (S.map F)
  have c : _ = nuMinus ν (kernel (F.map S.g)) := h.euler.minus_homology (S.map F) p
  rw [nuMinus, nuMinus, h.euler.additive.kernel] at c
  linarith [h.rank_of_positive S.f p, h.rank_map S.g, h.len_obj S.X₂]

theorem len_homology' (h : IsSections ν F Φ) {ι : Type*} {s : ComplexShape ι} (L : HomologicalComplex P s) {i j : ι} (r : s.Rel i j)
    (p : NuPositive ν (F.obj (L.X i))) (q : NuPositive ν (F.obj (L.X (s.prev i)))) :
    len (((Φ.mapHomologicalComplex s).obj L).homology j) =
      nuPlus ν (((F.mapHomologicalComplex s).obj L).homology j) + nuMinus ν (((F.mapHomologicalComplex s).obj L).homology i) := by
  refine (h.len_homology (L.sc j) (by rwa [← s.prev_eq' r] at p)).trans <| congrArg _ <|
    Eq.trans ?_ (h.euler.minus_homology ((L.sc i).map F) q).symm
  exact congrArg₂ (fun a b => nuMinus ν (kernel (F.map (L.d a b)))) (s.prev_eq' r) (s.next_eq' r).symm

theorem len_cohomology (h : IsSections ν F Φ) (L : CochainComplex P ℤ) (p : ∀ j, NuPositive ν (F.obj (L.X j))) (j : ℤ) :
    len (((Φ.mapHomologicalComplex _).obj L).homology j) =
      nuPlus ν (((F.mapHomologicalComplex _).obj L).homology j) + nuMinus ν (((F.mapHomologicalComplex _).obj L).homology (j - 1)) :=
  h.len_homology' L (by simp) (p _) (p _)

theorem exact (h : IsSections ν F Ψ) {S : ShortComplex P} (e : (S.map F).Exact) [m : Mono (F.map S.f)] : (S.map Ψ).Exact := by
  have : Mono (S.map F).f := m
  have := h.mono S.f
  refine exact_of_len_le (?_ : len (Ψ.obj S.X₂) ≤ rank (Ψ.map S.f) + rank (Ψ.map S.g))
  rw [rank_of_mono (Ψ.map S.f), h.rank_map, h.len_obj, h.len_obj,
    h.euler.plus_congr (X := F.obj S.X₁) (Y := kernel (F.map S.g)) (e.fIsKernel.conePointUniqueUpToIso (limit.isLimit _))]
  linarith

theorem shortExact (h : IsSections ν F Ψ) {S : ShortComplex P} (e : (S.map F).ShortExact) (p : NuPositive ν (F.obj S.X₁)) :
    (S.map Ψ).ShortExact := by
  have : Mono (F.map S.f) := e.mono_f
  have : Epi (F.map S.g) := e.epi_g
  refine shortExact_of_mono (h.exact e.exact) (h.mono S.f) (?_ : len (Ψ.obj S.X₂) = len (Ψ.obj S.X₁) + len (Ψ.obj S.X₃))
  simp only [h.len_obj]
  refine le_antisymm (h.euler.plus_le_add e) ?_
  have a : ν (F.obj S.X₂) = ν (F.obj S.X₁) + ν (F.obj S.X₃) := h.euler.additive _ e
  have b := h.euler.minus_le_of_epi (F.map S.g)
  rw [nuMinus, nuMinus] at b
  linarith [h.euler.plus_of_positive p]

end IsSections

namespace IsEuler
variable (h : IsEuler ν)
attribute [local instance] Abelian.hasFiniteBiproducts

abbrev semiLength : SemiLength (Freyd C) :=
  have e := Freyd.exists_additive (nuPlus ν) h.plus_congr h.plus_biprod
  ⟨e.choose, fun X => by
    rw [Freyd.additive_eq e.choose_spec.1]
    simp only [e.choose_spec.2]
    linarith [h.plus_le_kernel X.rel], e.choose_spec.1⟩

def Sections : Type max u v := @NullSerreQuotient (Freyd C) _ _ h.semiLength

instance : Category.{max u v} h.Sections := letI := h.semiLength; (inferInstance : Category (NullSerreQuotient (Freyd C)))
instance : Abelian h.Sections := letI := h.semiLength; (inferInstance : Abelian (NullSerreQuotient (Freyd C)))
instance : Length h.Sections := letI := h.semiLength; (inferInstance : Length (NullSerreQuotient (Freyd C)))
instance {K : Type*} [Ring K] [Linear K C] : Linear K h.Sections := letI := h.semiLength; (inferInstance : Linear K (NullSerreQuotient (Freyd C)))

def sections : C ⥤ h.Sections := letI := h.semiLength; Freyd.of C ⋙ NullSerreQuotient.Q (Freyd C)

instance : h.sections.Additive := letI := h.semiLength; inferInstanceAs (Freyd.of C ⋙ NullSerreQuotient.Q (Freyd C)).Additive
instance : PreservesFiniteLimits h.sections := letI := h.semiLength; comp_preservesFiniteLimits (Freyd.of C) (NullSerreQuotient.Q (Freyd C))

instance {K : Type*} [Ring K] [Linear K C] : h.sections.Linear K :=
  letI := h.semiLength; inferInstanceAs ((Freyd.of C ⋙ NullSerreQuotient.Q (Freyd C)).Linear K)

@[simp] theorem len_sections (X : C) : len (h.sections.obj X) = nuPlus ν X :=
  letI := h.semiLength
  (NullSerreQuotient.len_obj ((Freyd.of C).obj X)).trans ((Freyd.exists_additive (nuPlus ν) h.plus_congr h.plus_biprod).choose_spec.2 X)

theorem rank_sections {X Y : C} (f : X ⟶ Y) : rank (h.sections.map f) = nuPlus ν X - nuPlus ν (kernel f) := by
  rw [← h.len_sections, ← h.len_sections, len_congr (PreservesKernel.iso _ f), len_kernel, sub_sub_cancel]

theorem isSections (F : P ⥤ C) : IsSections ν F (F ⋙ h.sections) := ⟨h, fun _ => h.rank_sections _⟩
theorem isSections_id : IsSections ν (𝟭 C) h.sections := ⟨h, h.rank_sections⟩

theorem len_homology (S : ShortComplex C) (p : NuPositive ν S.X₁) :
    len (S.map h.sections).homology = nuPlus ν S.homology + nuMinus ν (kernel S.f) := h.isSections_id.len_homology S p

theorem len_cohomology (L : CochainComplex C ℤ) (p : ∀ j, NuPositive ν (L.X j)) (j : ℤ) :
    len (((h.sections.mapHomologicalComplex _).obj L).homology j) = nuPlus ν (L.homology j) + nuMinus ν (L.homology (j - 1)) :=
  h.isSections_id.len_cohomology L p j

include h in
theorem exists_sections (K : Type) [Field K] [Linear K C] [Preadditive P] [Linear K P] [EssentiallySmall.{0} P] (F : P ⥤ C) [F.Additive]
    [F.Linear K] : ∃ (D : LenCat K) (Φ : P ⥤ D), Φ.Additive ∧ Φ.Linear K ∧ IsSections ν F Φ :=
  have ⟨D, Φ, a, l, s⟩ := exists_shrink K (F ⋙ h.sections)
  ⟨D, Φ, a, l, (h.isSections F).of_sameRanks s⟩

end IsEuler
end RamanujanBound

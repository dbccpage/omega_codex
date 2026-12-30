import Gln.GaussianModel.Ramanujan.LengthCategory.Basic
import Mathlib.CategoryTheory.Idempotents.Basic

noncomputable section
namespace RamanujanBound
open CategoryTheory Limits

variable {C D : Type*} [Category C] [Category D] {X Y : C}

variable (C) in
class IsSplit : Prop where
  regular {X Y : C} (f : X ⟶ Y) : ∃ g, f ≫ g ≫ f = f

namespace IsSplit
variable [IsSplit C]

theorem exists_retraction (f : X ⟶ Y) [Mono f] : ∃ g, f ≫ g = 𝟙 X := (regular f).imp fun _ h => by simpa [← cancel_mono f] using h

theorem exists_section (f : X ⟶ Y) [Epi f] : ∃ g, g ≫ f = 𝟙 Y := (regular f).imp fun _ h => by simpa [← cancel_epi f] using h

variable (C) in
abbrev abelian [Preadditive C] [HasFiniteProducts C] [IsIdempotentComplete C] : Abelian C where
  has_kernels := ⟨fun {X Y} f => by
    obtain ⟨g, h⟩ := regular f
    obtain ⟨Z, i, p, a, b⟩ := IsIdempotentComplete.idempotents_split X (𝟙 X - f ≫ g) (by simp [reassoc_of% h])
    have w : i ≫ f = 0 := by rw [← Category.id_comp (i ≫ f), ← a]; simp [reassoc_of% b, h]
    exact .mk ⟨_, KernelFork.IsLimit.ofι i w (fun k _ => k ≫ p) (fun k e => by simp [b, reassoc_of% e]) fun k _ m e => by simp [← e, a]⟩⟩
  has_cokernels := ⟨fun {X Y} f => by
    obtain ⟨g, h⟩ := regular f
    obtain ⟨Z, i, p, a, b⟩ := IsIdempotentComplete.idempotents_split Y (𝟙 Y - g ≫ f) (by simp [h])
    have w : f ≫ p = 0 := by rw [← Category.comp_id (f ≫ p), ← a]; simp [reassoc_of% b, reassoc_of% h]
    exact .mk ⟨_, CokernelCofork.IsColimit.ofπ p w (fun k _ => i ≫ k) (fun k e => by simp [reassoc_of% b, e])
      fun k _ m e => by simp [← e, reassoc_of% a]⟩⟩
  normalMonoOfMono {X Y} f _ := by
    obtain ⟨g, h⟩ := exists_retraction f
    have w : f ≫ (𝟙 Y - g ≫ f) = 0 := by simp [reassoc_of% h]
    exact ⟨_, _, w, KernelFork.IsLimit.ofι' f w fun k e => ⟨k ≫ g, by symm; simpa [sub_eq_zero] using e⟩⟩
  normalEpiOfEpi {X Y} f _ := by
    obtain ⟨g, h⟩ := exists_section f
    have w : (𝟙 X - f ≫ g) ≫ f = 0 := by simp [h]
    exact ⟨_, _, w, CokernelCofork.IsColimit.ofπ' f w fun k e => ⟨g ≫ k, by symm; simpa [sub_eq_zero] using e⟩⟩

theorem exact [Abelian C] [Abelian D] (F : C ⥤ D) [F.Additive] : PreservesFiniteLimits F ∧ PreservesFiniteColimits F :=
  (F.exact_tfae.out 1 4).1 fun (S : ShortComplex C) (h : S.ShortExact) =>
    have := h.epi_g
    let ⟨s, e⟩ := exists_section S.g
    ((ShortComplex.Splitting.ofExactOfSection S h.exact s e h.mono_f).map F).shortExact

end IsSplit

theorem exists_functor_of_semi [Preadditive C] [Preadditive D] [IsIdempotentComplete D] (M : C → D) (m : ∀ {X Y}, (X ⟶ Y) → (M X ⟶ M Y))
    (add : ∀ {X Y} (f g : X ⟶ Y), m (f + g) = m f + m g) (comp : ∀ {X Y Z} (f : X ⟶ Y) (g : Y ⟶ Z), m f ≫ m g = m (f ≫ g)) :
    ∃ (F : C ⥤ D) (_ : F.Additive) (i : ∀ X, F.obj X ⟶ M X) (p : ∀ X, M X ⟶ F.obj X), (∀ X, i X ≫ p X = 𝟙 _) ∧
      ∀ {X Y} (f : X ⟶ Y), p X ≫ F.map f ≫ i Y = m f := by
  choose Z i p a b using fun X => IsIdempotentComplete.idempotents_split _ (m (𝟙 X)) (by simp [comp])
  refine ⟨⟨Z, fun f => i _ ≫ m f ≫ p _, fun X => by simp [← b, a], fun f g => ?_⟩, ⟨by simp [add]⟩, i, p, a, fun f => ?_⟩
  · simp [reassoc_of% b, reassoc_of% @comp]
  · simp [reassoc_of% b, b, comp]

abbrev LenFunctor.ofRank {K : Type*} [Semiring K] [Abelian C] [SemiLength C] [Linear K C] [Abelian D] [Length D] [Linear K D] {c : ℝ} (F : C ⥤ D)
    [F.Additive] [F.Linear K] (h : ∀ {X Y} (f : X ⟶ Y), rank (F.map f) = c * rank f) : LenFunctor K C D c :=
  haveI l (X : C) : len (F.obj X) = c * len X := by simpa using h (𝟙 X)
  haveI e : PreservesFiniteLimits F ∧ PreservesFiniteColimits F := (F.exact_tfae.out 2 4).1 fun (S : ShortComplex C) (e : S.Exact) =>
    (exact_iff_len (S.map F)).2 <| show len (F.obj S.X₂) = rank (F.map S.f) + rank (F.map S.g) by rw [l, h, h, len_of_exact e, mul_add]
  { toFunctor := F, leftExact := e.1, rightExact := e.2, scales := ⟨l⟩ }

end RamanujanBound

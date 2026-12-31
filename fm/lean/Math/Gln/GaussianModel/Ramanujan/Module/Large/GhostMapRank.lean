import Gln.GaussianModel.Ramanujan.LengthCategory.ModuleLength
import Gln.GaussianModel.Ramanujan.Stability.Triangle
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor

noncomputable section
namespace RamanujanBound.Axes
open CategoryTheory Limits Pretriangulated
open scoped ENNReal

section
variable {C D : Type*} [Category C] [Category D] {A B A' B' X Y : C} {f : X ⟶ Y} {g : A ⟶ B} {k : A' ⟶ B'}

def Through (f : X ⟶ Y) (g : A ⟶ B) : Prop := ∃ u v, u ≫ g ≫ v = f

namespace Through

theorem refl (f : X ⟶ Y) : Through f f := ⟨𝟙 _, 𝟙 _, by simp⟩
theorem trans : Through f g → Through g k → Through f k := by rintro ⟨u, v, rfl⟩ ⟨u', v', rfl⟩; exact ⟨u ≫ u', v' ≫ v, by simp⟩
theorem map (h : Through f g) (F : C ⥤ D) : Through (F.map f) (F.map g) := by obtain ⟨u, v, rfl⟩ := h; exact ⟨F.map u, F.map v, by simp⟩
theorem of_iso (e : Arrow.mk f ≅ .mk g) : Through f g := ⟨_, _, (Arrow.iso_w' e.symm).symm⟩

variable [Preadditive C] [Preadditive D] [HasFiniteBiproducts C] [HasFiniteBiproducts D] {ι : Type} [Fintype ι] {A B X Y : ι → C}

theorem biproduct {f : ∀ i, X i ⟶ Y i} {g : ∀ i, A i ⟶ B i} (h : ∀ i, Through (f i) (g i)) : Through (biproduct.map f) (biproduct.map g) := by
  choose u v h using h
  exact ⟨biproduct.map u, biproduct.map v, biproduct.hom_ext _ _ (by simp [h])⟩

def biproductIso (F : C ⥤ D) [F.Additive] (f : ∀ i, X i ⟶ Y i) : Arrow.mk (F.map (biproduct.map f)) ≅ .mk (biproduct.map fun i => F.map (f i)) :=
  Arrow.isoMk' _ _ (F.mapBiproduct X) (F.mapBiproduct Y) <| by
    change (biproduct.lift fun i => F.map (biproduct.π X i)) ≫ _ = _ ≫ biproduct.lift fun i => F.map (biproduct.π Y i)
    exact biproduct.hom_ext _ _ (by simp [← Functor.map_comp])

end Through
end

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {D' : Type*} [Category D'] [Preadditive D'] [HasZeroObject D'] [HasShift D' ℤ] [∀ n : ℤ, (shiftFunctor D' n).Additive] [Pretriangulated D']

variable (D) in
structure RankFn where
  rk {X Y : D} : (X ⟶ Y) → ℝ≥0∞
  zero {X Y : D} : rk (0 : X ⟶ Y) = 0
  mono {A B X Y : D} {f : X ⟶ Y} {g : A ⟶ B} : Through f g → rk f ≤ rk g
  ghost {A B C X Y : D} {f : A ⟶ B} {g : B ⟶ C} : IsTri f g → ∀ (u : X ⟶ B) (v : B ⟶ Y), rk (u ≫ v) ≤ rk (u ≫ g) + rk (f ≫ v)

namespace RankFn
attribute [simp] zero
variable (ρ : RankFn D) {A B C X Y : D} {f : A ⟶ B} {g : B ⟶ C}

theorem le_left (f : A ⟶ B) (g : B ⟶ C) : ρ.rk (f ≫ g) ≤ ρ.rk f := ρ.mono ⟨𝟙 _, g, by simp⟩
theorem le_right (f : A ⟶ B) (g : B ⟶ C) : ρ.rk (f ≫ g) ≤ ρ.rk g := ρ.mono ⟨f, 𝟙 _, by simp⟩
theorem le_mid (f : A ⟶ B) (g : B ⟶ C) : ρ.rk (f ≫ g) ≤ ρ.rk (𝟙 B) := ρ.mono ⟨f, g, by simp⟩
theorem congr {g : X ⟶ Y} (e : Arrow.mk f ≅ .mk g) : ρ.rk f = ρ.rk g := (ρ.mono (.of_iso e)).antisymm (ρ.mono (.of_iso e.symm))
theorem congr_id (e : A ≅ B) : ρ.rk (𝟙 A) = ρ.rk (𝟙 B) := ρ.congr (Arrow.isoMk' _ _ e e)
@[simp] theorem iso_comp (f : A ⟶ B) [IsIso f] (g : B ⟶ C) : ρ.rk (f ≫ g) = ρ.rk g := ρ.congr (Arrow.isoMk' _ _ (asIso f) (.refl _))
@[simp] theorem comp_iso (f : A ⟶ B) (g : B ⟶ C) [IsIso g] : ρ.rk (f ≫ g) = ρ.rk f := ρ.congr (Arrow.isoMk' _ _ (.refl _) (asIso g).symm)
theorem le_comp_add (t : IsTri f g) (u : X ⟶ B) : ρ.rk u ≤ ρ.rk (u ≫ g) + ρ.rk f := by simpa using ρ.ghost t u (𝟙 _)
theorem le_comp_add' (t : IsTri f g) (v : B ⟶ Y) : ρ.rk v ≤ ρ.rk (f ≫ v) + ρ.rk g := by simpa [add_comm] using ρ.ghost t (𝟙 _) v

theorem add_le (f g : A ⟶ B) : ρ.rk (f + g) ≤ ρ.rk f + ρ.rk g := by
  simpa [add_comm] using ρ.ghost (.biprod A B) (biprod.lift (𝟙 _) g) (biprod.desc f (𝟙 _))

theorem sum_le {ι : Type*} (s : Finset ι) (f : ι → (A ⟶ B)) : ρ.rk (∑ i ∈ s, f i) ≤ ∑ i ∈ s, ρ.rk (f i) :=
  Finset.le_sum_of_subadditive ρ.rk ρ.zero.le ρ.add_le s f

@[simps] def comap (F : D' ⥤ D) [F.Additive] (h : ∀ {A B C} {f : A ⟶ B} {g : B ⟶ C}, IsTri f g → IsTri (F.map f) (F.map g)) : RankFn D' where
  rk f := ρ.rk (F.map f)
  zero := by simp
  mono h := ρ.mono (h.map F)
  ghost t u v := by simpa using ρ.ghost (h t) (F.map u) (F.map v)

theorem exists_localize [IsTriangulated D] (P : ObjectProperty D) [P.IsTriangulated] (L : D ⥤ D') [L.IsLocalization P.trW] [L.CommShift ℤ]
    [L.IsTriangulated] (z : ∀ Z, P Z → ρ.rk (𝟙 Z) = 0) : ∃ τ : RankFn D', ∀ {X Y} (f : X ⟶ Y), τ.rk (L.map f) = ρ.rk f := by
  have pre {A B C} {s : A ⟶ B} (f : B ⟶ C) : P.trW s → ρ.rk f ≤ ρ.rk (s ≫ f) := fun ⟨Z, g, w, t, p⟩ => by
    grw [ρ.le_comp_add' ⟨w, t⟩ f, ← Category.comp_id g, ρ.le_mid g, z Z p, add_zero]
  have post {A B C} (f : A ⟶ B) {s : B ⟶ C} (h : P.trW s) : ρ.rk f ≤ ρ.rk (f ≫ s) := by
    obtain ⟨Z, g, w, t, p⟩ := (P.trW_iff' s).1 h
    grw [ρ.le_comp_add ⟨w, t⟩ f, ← Category.id_comp g, ρ.le_mid _ g, z Z p, add_zero]
  have frac {A B X Y} (u : L.obj X ⟶ L.obj A) (v : L.obj B ⟶ L.obj Y) : ∃ (X' Y' : D) (s : X' ⟶ X) (t : Y ⟶ Y') (u' : _) (v' : _),
      P.trW s ∧ P.trW t ∧ L.map u' = L.map s ≫ u ∧ L.map v' = v ≫ L.map t := by
    obtain ⟨φ, rfl⟩ := Localization.exists_rightFraction L P.trW u
    obtain ⟨ψ, rfl⟩ := Localization.exists_leftFraction L P.trW v
    exact ⟨_, _, _, _, φ.f, ψ.f, φ.hs, ψ.hs, by simp, by simp⟩
  have key {A B X Y} {f : X ⟶ Y} {g : A ⟶ B} : Through (L.map f) (L.map g) → ρ.rk f ≤ ρ.rk g := fun ⟨u, v, e⟩ => by
    obtain ⟨_, _, s, t, u', v', hs, ht, a, b⟩ := frac u v
    obtain ⟨_, w, hw, e⟩ := (MorphismProperty.map_eq_iff_postcomp L P.trW (s ≫ f ≫ t) (u' ≫ g ≫ v')).1 (by simp [a, b, ← e])
    grw [post f ht, pre _ hs, post _ hw, e, le_left, le_right, le_left]
  let rk {X Y : D'} (f : X ⟶ Y) := ⨆ (g : Arrow D) (_ : Through (L.map g.hom) f), ρ.rk g.hom
  have eq {X Y} (f : X ⟶ Y) : rk (L.map f) = ρ.rk f := le_antisymm (iSup₂_le fun _ => key) (le_iSup₂_of_le (Arrow.mk f) (.refl _) le_rfl)
  have mono {A B X Y} {f : X ⟶ Y} {g : A ⟶ B} (h : Through f g) : rk f ≤ rk g := iSup_mono fun _ => iSup_const_mono (·.trans h)
  have := Localization.essSurj L P.trW
  have := Localization.essSurj_mapArrow L P.trW
  refine ⟨⟨rk, fun {X Y} => nonpos_iff_eq_zero.1 ((mono ⟨0, 0, zero_comp⟩).trans ((eq (0 : L.objPreimage X ⟶ L.objPreimage X)).trans ρ.zero).le), mono, ?_⟩, eq⟩
  rintro A B C X Y f g ⟨w, t⟩ u v
  obtain ⟨T, t, ⟨e⟩⟩ := L.mem_mapTriangle_essImage_of_distinguished _ t
  obtain ⟨a, b, c, hf, hg⟩ : ∃ (a : _ ≅ A) (b : _ ≅ B) (c : _ ≅ C), L.map T.mor₁ ≫ b.hom = a.hom ≫ f ∧ g ≫ c.inv = b.inv ≫ L.map T.mor₂ :=
    ⟨Triangle.π₁.mapIso e, Triangle.π₂.mapIso e, Triangle.π₃.mapIso e, e.hom.comm₁, e.inv.comm₂⟩
  have x := L.objObjPreimageIso X
  have y := L.objObjPreimageIso Y
  obtain ⟨_, _, s, s', u', v', hs, hs', p, q⟩ := frac (x.hom ≫ u ≫ b.inv) (b.hom ≫ v ≫ y.inv)
  have := Localization.inverts L _ _ hs
  have := Localization.inverts L _ _ hs'
  have := ρ.ghost (isTri_of_mem t) u' v'
  rw [← eq, ← eq, ← eq] at this
  exact (mono ⟨x.inv ≫ inv (L.map s), inv (L.map s') ≫ y.hom, by simp [p, q]⟩).trans <| this.trans <|
    add_le_add (mono ⟨L.map s ≫ x.hom, c.inv, by simp [p, hg]⟩) (mono ⟨a.hom, y.inv ≫ L.map s', by simp [q, reassoc_of% hf]⟩)

end RankFn

variable {R : Type} [Ring R] [BigLength R]

theorem imageLength_ghost {S : ShortComplex (ModuleCat.{0} R)} (h : S.Exact) {X Y} (u : X ⟶ S.X₂) (v : S.X₂ ⟶ Y) :
    erank (u ≫ v) ≤ erank (u ≫ S.g) + erank (S.f ≫ v) := by
  let N := (S.f ≫ v).hom.range.comap (u ≫ v).hom.range.subtype
  rw [erank, moduleLength_eq_add_quotient N, add_comm, erank, ← moduleLength_congr (u ≫ S.g).hom.quotKerEquivRange]
  refine add_le_add (moduleLength_le_of_surjective (Submodule.mapQ _ N (u ≫ v).hom.rangeRestrict fun x z => ?_) ?_)
    (moduleLength_le_of_injective (LinearMap.submoduleComap ..) fun _ _ e => Subtype.ext (Subtype.ext congr($e.1)))
  · exact (S.moduleCat_exact_iff.1 h (u x) z).imp fun _ e => congrArg v e
  · rintro ⟨_, x, rfl⟩; exact ⟨Submodule.mkQ _ x, rfl⟩

@[simps] def RankFn.ofHomological (F : D ⥤ ModuleCat.{0} R) [F.IsHomological] : RankFn D where
  rk f := erank (F.map f)
  zero := by simp
  mono := by rintro _ _ _ _ _ _ ⟨u, v, rfl⟩; grw [F.map_comp, F.map_comp, imageLength_comp_le_right, imageLength_comp_le_left]
  ghost t u v := by simp only [F.map_comp]; exact imageLength_ghost (F.map_distinguished_exact _ t.choose_spec) (F.map u) (F.map v)

theorem imageLength_biproduct {ι : Type} [Fintype ι] {X Y : ι → ModuleCat.{0} R} (f : ∀ i, X i ⟶ Y i) : erank (biproduct.map f) = ∑ i, erank (f i) :=
  (erank_eq_objectLength (biproduct.map fun i => factorThruImage (f i)) (biproduct.map fun i => image.ι (f i)) (biproduct.hom_ext _ _ (by simp))).trans (by simp)

end RamanujanBound.Axes

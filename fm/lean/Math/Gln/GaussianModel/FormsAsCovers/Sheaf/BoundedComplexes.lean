import Mathlib.Algebra.Homology.HomotopyCategory.Plus
import Mathlib.Algebra.Homology.HomotopyCategory.DegreewiseSplit
import Mathlib.Algebra.Homology.HomotopyCategory.SingleFunctors

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Sheaf

open CategoryTheory Limits ZeroObject Pretriangulated HomotopyCategory

variable {C D : Type*} [Category C] [Preadditive C] {K L : CochainComplex C ℤ} {a b : ℤ}

def Within (a b : ℤ) (K : CochainComplex C ℤ) : Prop := ∀ j, j < a ∨ b < j → IsZero (K.X j)

theorem Within.mono {a' b'} (h : Within a b K) (l : a' ≤ a := by omega) (l' : b ≤ b' := by omega) : Within a' b' K := fun j _ => h j (by omega)

theorem Within.shift (h : Within a b K) (n : ℤ) : Within (a - n) (b - n) (K⟦n⟧) := fun j _ => h (j + n) (by omega)

theorem Within.map [Category D] [Preadditive D] (h : Within a b K) (F : C ⥤ D) [F.Additive] : Within a b ((F.mapHomologicalComplex _).obj K) :=
  fun j l => F.map_isZero (h j l)

theorem Within.cone [HasBinaryBiproducts C] (h : Within (a + 1) (b + 1) K) (k : Within a b L) (f : K ⟶ L) : Within a b (CochainComplex.mappingCone f) :=
  fun j l => (CochainComplex.mappingCone.isZero_X_iff f j).2 ⟨h _ (by omega), k j l⟩

variable (C) in
def bounded : ObjectProperty (HomotopyCategory C (.up ℤ)) := fun K => ∃ a b, Within a b K.as

variable [HasZeroObject C] [HasBinaryBiproducts C]

instance : (bounded C).ContainsZero :=
  ⟨(quotient _ _).obj 0, Functor.map_isZero _ (isZero_zero _), 0, 0, fun j _ => (HomologicalComplex.eval C _ j).map_isZero (isZero_zero _)⟩

instance : (bounded C).IsStableUnderShift ℤ := ⟨fun n => ⟨fun K ⟨_, _, h⟩ => by
  obtain ⟨K, rfl⟩ := K.quotient_obj_surjective
  rw [ObjectProperty.prop_shift_iff, shift_quotient_obj]
  exact ⟨_, _, h.shift n⟩⟩⟩

instance : (bounded C).IsTriangulatedClosed₃ := ⟨fun T t ⟨a, b, h⟩ ⟨a', b', k⟩ => by
  obtain ⟨f : T.obj₁.as ⟶ T.obj₂.as, e⟩ := (quotient _ _).map_surjective T.mor₁
  exact ⟨_, ⟨min (a - 1) a', max b b', Within.cone h.mono k.mono f⟩, ⟨Triangle.π₃.mapIso <|
    isoTriangleOfIso₁₂ T _ t (mappingCone_triangleh_distinguished f) (.refl _) (.refl _) ((Category.comp_id _).trans (e.symm.trans (Category.id_comp _).symm))⟩⟩⟩

instance : (bounded C).IsTriangulated where
  toIsTriangulatedClosed₂ := .of_isTriangulatedClosed₃

variable (C) in
abbrev Bounded := (bounded C).FullSubcategory

omit [HasBinaryBiproducts C] in
theorem exists_ends (K : CochainComplex C ℤ) (n : ℤ) : ∃ (A B : CochainComplex C ℤ) (f : A ⟶ K) (g : K ⟶ B) (w : f ≫ g = 0)
    (_ : ∀ j, ((ShortComplex.mk f g w).map (HomologicalComplex.eval _ _ j)).Splitting), (∀ j ≤ n, IsZero (A.X j)) ∧ ∀ j, n < j → IsZero (B.X j) := by
  have (P : Prop) (j) : ∃ (Y : C) (i : Y ⟶ K.X j) (p : K.X j ⟶ Y), i ≫ p = 𝟙 _ ∧ (P → p ≫ i = 𝟙 _) ∧ (¬P → IsZero Y ∧ i = 0 ∧ p = 0) := by
    by_cases h : P
    · exact ⟨_, 𝟙 _, 𝟙 _, by simp [h]⟩
    · exact ⟨0, 0, 0, by simp [h, isZero_zero]⟩
  choose Y i p e yes no using this
  let T (P : ℤ → Prop) : CochainComplex C ℤ := ⟨fun j => Y (P j) j, fun j k => i _ j ≫ K.d j k ≫ p _ k, fun j k h => by simp [K.shape j k h],
    fun j k l _ _ => by by_cases h : P k; simp [reassoc_of% yes _ k h]; simp [(no _ k h).2]⟩
  have z (j) : i (n < j) j ≫ p (j ≤ n) j = 0 := by
    by_cases h : n < j
    · simp [(no (j ≤ n) j (by omega)).2]
    · simp [(no _ j h).2]
  refine ⟨T (n < ·), T (· ≤ n), ⟨fun j => i _ j, fun j k (r : j + 1 = k) => ?_⟩, ⟨fun j => p _ j, fun j k (r : j + 1 = k) => ?_⟩, by ext j; exact z j,
    fun j => ⟨p _ j, i _ j, e _ j, e _ j, ?_⟩, fun j h => (no _ j h.not_gt).1, fun j h => (no _ j h.not_ge).1⟩
  · by_cases h : n < k
    · simp [T, yes _ k h]
    · simp [T, (no (n < j) j (by omega)).2]
  · by_cases h : j ≤ n
    · simp [T, reassoc_of% yes _ j h]
    · simp [T, (no (k ≤ n) k (by omega)).2]
  · change p (n < j) j ≫ i _ j + p (j ≤ n) j ≫ i _ j = 𝟙 (K.X j)
    by_cases h : n < j
    · simp [yes _ j h, (no (j ≤ n) j (by omega)).2]
    · simp [yes (j ≤ n) j (by omega), (no _ j h).2]

theorem bounded_le (S : ObjectProperty (HomotopyCategory C (.up ℤ))) [S.IsTriangulated] [S.IsClosedUnderIsomorphisms]
    (h : ∀ X, S ((singleFunctor C 0).obj X)) : bounded C ≤ S := by
  have one {K : CochainComplex C ℤ} {n} (w : Within n n K) : S ((quotient _ _).obj K) := by
    have := (K.isStrictlyGE_iff n).2 fun j l => w j (.inl l)
    have := (K.isStrictlyLE_iff n).2 fun j l => w j (.inr l)
    obtain ⟨X, ⟨e⟩⟩ := K.exists_iso_single n
    exact S.prop_of_iso (((singleFunctors C).shiftIso (-n) n 0 (by simp)).app X ≪≫ (quotient _ _).mapIso e.symm) (S.le_shift (-n) _ (h X))
  rintro ⟨K⟩ ⟨a, b, w⟩
  obtain ⟨n, w⟩ : ∃ n : ℕ, Within a (a + n) K := ⟨(b - a).toNat, w.mono⟩
  clear! b
  induction n generalizing K with
  | zero => exact one (n := a) w.mono
  | succ n ih =>
    obtain ⟨A, B, f, g, z, s, p, q⟩ := exists_ends K (a + n)
    refine S.ext_of_isTriangulatedClosed₂ (CochainComplex.trianglehOfDegreewiseSplit _ s)
      ((distinguished_iff_iso_trianglehOfDegreewiseSplit _).2 ⟨_, s, ⟨.refl _⟩⟩) (one (K := A) (n := a + n + 1) fun j l => ?_) (ih B fun j l => ?_)
    · by_cases c : j ≤ a + n
      · exact p j c
      · have : Mono (f.f j) := (s j).mono_f
        exact (w j (by omega)).of_mono (f.f j)
    · have : Epi (g.f j) := (s j).epi_g
      exact l.elim (fun l => (w j (.inl l)).of_epi (g.f j)) (q j)

end FormsAsCovers.Sheaf

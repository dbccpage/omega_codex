import Gln.GaussianModel.AllRanks.Complexes.ExactFunctorLength
import Gln.GaussianModel.Ramanujan.Pairing.TorsionFunctor.Chart
import Gln.GaussianModel.FormsAsCovers.SheafTests.Complexes.Gluing

noncomputable section

namespace FormsAsCovers.Near

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand Grand.GradedComplexes Tests Real
open RamanujanBound.Descent (cone tri_cone ext_cone)
open scoped ModuleCat.Algebra

section
variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {σ : Stability D} {Q : ObjectProperty D} {c : ℝ} {β : D → ℝ}

variable (σ Q c β) in
structure IsTestOn : Prop extends IsTriClass Q where
  lo (θ E) : Q E → Q (σ.lo θ E)
  add {X Y W} : IsExt X Y W → Q X → Q Y → Q W → β Y = β X + β W
  le {E} : Q E → |β E| ≤ c * σ.mass E

variable [IsTriangulated D] [Linear ℚ D] {P : Type*} [Category P] [Preadditive P] [Linear ℚ P] [EssentiallySmall.{0} P]

variable (σ c β) in
def Realises (F : P ⥤ D) : Prop := ∃ (C : LenCat ℚ) (Φ : P ⥤ C) (_ : Φ.Additive), (∀ i, len (Φ.obj i) = 2 * c * (σ.Z (F.obj i)).re + β (F.obj i)) ∧
  (∀ {i j} (f : i ⟶ j), σ.Between (-(π / 4)) (π / 4) (cone (F.map f)) → Mono (Φ.map f)) ∧ ∀ W : ShortComplex P, IsTri (F.map W.f) (F.map W.g) → (W.map Φ).ShortExact

theorem realises (add : TriAdditive β) (le : ∀ E, |β E| ≤ c * σ.mass E) (pos : 0 ≤ c) (F : P ⥤ D) [F.Additive] [F.Linear ℚ]
    (narrow : ∀ i, σ.Between (-(π / 4)) (π / 4) (F.obj i)) : Realises σ c β F := by
  have sec i : Pairing.Sector Empty.elim σ (F.obj i) := ⟨nofun, narrow i⟩
  obtain ⟨C, Φ, _, -, len, mono, ex⟩ := Pairing.exists_phi pos ℚ F sec (β ·.obj) (fun _ _ _ ⟨_, _, _, e⟩ _ => add (Slicing.Heart.shortExact_iff.1 e).isExt) fun _ _ => le _
  refine ⟨C, Φ, inferInstance, len, fun f k => mono f _ (tri_cone _) ⟨nofun, k⟩, fun W t => ?_⟩
  have z := isZero_zero D
  refine shortExact_of_mono (ex W _ _ _ _ _ _ (Category.id_comp _) (Category.comp_id _) (.zero_id z _) t (.id_zero _ z) ⟨nofun, .zero z⟩ (sec _) (sec _)
    ⟨nofun, .zero z⟩) (mono _ _ t (sec _)) ((len _).trans (.trans ?_ (congrArg₂ (· + ·) (len _) (len _)).symm))
  simp only [σ.additive t.isExt, add t.isExt, Complex.add_re]; ring

theorem IsTestOn.realises (h : IsTestOn σ Q c β) (pos : 0 ≤ c) (F : P ⥤ D) [F.Additive] [F.Linear ℚ] (mem : ∀ i, Q (F.obj i))
    (narrow : ∀ i, σ.Between (-(π / 4)) (π / 4) (F.obj i)) : Realises σ c β F := by
  have : Q.IsClosedUnderIsomorphisms := ⟨h.iso⟩
  have : Q.IsTriangulated := {
    exists_zero := ⟨_, isZero_zero _, h.zero (isZero_zero _)⟩
    isStableUnderShiftBy n := ⟨fun _ => h.shift n⟩
    toIsTriangulatedClosed₂ := .mk' fun _ t => h.ext₂ (isTri_of_mem t).isExt }
  have : (Q.lift F mem).Linear ℚ := ⟨fun f c => ObjectProperty.hom_ext _ (F.map_smul c f)⟩
  obtain ⟨C, Φ, a, len, mono, ex⟩ := Near.realises (σ := Pairing.subStability σ h.lo) (β := fun E => β E.obj) (fun X Y W t => h.add (t.map Q.ι) X.2 Y.2 W.2)
    (fun E => (h.le E.2).trans_eq (by rw [Pairing.mass_subStability])) pos (Q.lift F mem) fun i => ⟨(narrow i).above, (narrow i).below⟩
  exact ⟨C, Φ, a, len, fun f k => have k := k.of_iso (Descent.coneMap Q.ι ((Q.lift F mem).map f)); mono f ⟨k.above, k.below⟩,
    fun W t => ex W ((isTri_map_iff Q.ι).1 t)⟩

end

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {s : Scale r} {σ : Stability (𝔸.Mod R)} {Q : ObjectProperty (𝔸.Mod R)} {c : ℝ} {β : 𝔸.Mod R → ℝ}

theorem IsTestOn.exists_functor [NeZero r] [Algebra ℚ R] (h : IsTestOn σ Q c β) (st : Standard s σ) (b : s.b₀ = 0) (pos : 0 ≤ c)
    {P : Type} [SmallCategory P] [Preadditive P] (M : P ⥤ GrMod 𝒜 (ModuleCat.{0} R)) [M.Additive]
    (fin : ∀ i, isFin _ ((𝔸.of R).obj (M.obj i))) (mem : ∀ i, Q ⟨_, fin i⟩) (good : ∀ i (n : ℕ), 𝔸.Good (M.obj i) (n • 𝔸.h)) :
    ∃ (C : LenCat ℚ) (Φ : P ⥤ C) (_ : Φ.Additive), (∀ i, len (Φ.obj i) = 2 * c * (σ.Z ⟨_, fin i⟩).re + β ⟨_, fin i⟩) ∧
      (∀ {i j} (f : i ⟶ j), (∀ {W} {u : _ ⟶ W}, IsTri ((𝔸.of R).map (M.map f)) u → ∀ n ≤ s.b₁.toNat, ∀ j ≠ 0, W.hl (n • 𝔸.h) j = 0) → Mono (Φ.map f)) ∧
      ∀ W : ShortComplex P, IsTri ((𝔸.of R).map (M.map W.f)) ((𝔸.of R).map (M.map W.g)) → (W.map Φ).ShortExact := by
  let F := inducedFunctor M.obj ⋙ 𝔸.of R
  let J := (isFin _).lift F fin
  have : (HomologicalComplex.single (GrMod 𝒜 (ModuleCat.{0} R)) (.up ℤ) 0).Linear ℚ := inferInstanceAs ((CochainComplex.singleFunctor _ 0).Linear ℚ)
  have : J.Linear ℚ := ⟨fun f c => ObjectProperty.hom_ext _ (F.map_smul c f)⟩
  obtain ⟨C, Φ, _, len, mono, ex⟩ := h.realises pos J mem fun i => (sector_of_homologyLength_eq_zero st b fun n _ j z => (cohomologyLength_of_good₂ (good i n) j).trans (ite_eq_right z)).between
  let T : P ⥤ InducedCategory _ M.obj := ⟨id, fun f => ⟨M.map f⟩, fun _ => InducedCategory.hom_ext (M.map_id _), fun _ _ => InducedCategory.hom_ext (M.map_comp ..)⟩
  have : T.Additive := ⟨InducedCategory.hom_ext M.map_add⟩
  exact ⟨C, T ⋙ Φ, inferInstance, len, fun f k => mono (T.map f) (sector_of_homologyLength_eq_zero st b (k (FinPart.isTri_iff.1 (tri_cone (J.map (T.map f)))))).between,
    fun W w => ex (W.map T) (FinPart.isTri_iff.2 w)⟩

end FormsAsCovers.Near

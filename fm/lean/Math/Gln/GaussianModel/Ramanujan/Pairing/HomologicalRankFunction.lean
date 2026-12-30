import Gln.GaussianModel.Ramanujan.LengthCategory.RankFunction
import Gln.GaussianModel.Ramanujan.LengthCategory.ModuleLength
import Gln.GaussianModel.Ramanujan.LengthCategory.Homology
import Gln.GaussianModel.Ramanujan.Stability.Triangle
import Mathlib.CategoryTheory.Abelian.ShortExact

noncomputable section
namespace RamanujanBound.Pairing
open CategoryTheory Limits BigLength

variable {R : Type} [Ring R] [BigLength R] {𝔅 : Type} [BooleanAlgebra 𝔅] {U V : Ops 𝔅 (ModuleCat.{0} R)} {c d : 𝔅}

abbrev toFinite (U : Ops 𝔅 (ModuleCat.{0} R)) (h : elen U.obj < ⊤) : Ops 𝔅 (finite R).FullSubcategory := ⟨⟨_, h⟩, fun c => ObjectProperty.homMk (U.e c)⟩

open Classical in
def bigRank (U : Ops 𝔅 (ModuleCat.{0} R)) (c : 𝔅) : ℝ := if h : elen U.obj < ⊤ then (toFinite U h).supAttainedRank c else 0

theorem bigRank_eq (h : elen U.obj < ⊤) : bigRank U c = (toFinite U h).supAttainedRank c := by simp [bigRank, h]

theorem bigRank_nonneg : 0 ≤ bigRank U c := by unfold bigRank; split <;> simp

theorem bigRank_le : bigRank U c ≤ (elen U.obj).toReal := by
  unfold bigRank; split
  exacts [Ops.supAttainedRank_le_len .., ENNReal.toReal_nonneg]

theorem bigRank_of_null (h : elen U.obj = 0) : bigRank U c = 0 := bigRank_nonneg.antisymm' (bigRank_le.trans (by simp [h]))

theorem bigRank_sup (h : Disjoint c d) : bigRank U (c ⊔ d) = bigRank U c + bigRank U d := by
  unfold bigRank; split <;> simp [Ops.supAttainedRank_sup _ h]

theorem bigRank_add {S : ShortComplex (Ops 𝔅 (ModuleCat.{0} R))} (s : S.ShortExact) (h : elen S.X₂.obj < ⊤) :
    bigRank S.X₂ c = bigRank S.X₁ c + bigRank S.X₃ c := by
  replace s := (Ops.shortExact_iff S).1 s
  obtain ⟨a, b⟩ := ENNReal.add_lt_top.1 (elength_add _ s ▸ h)
  rw [bigRank_eq h, bigRank_eq (U := S.X₁) a, bigRank_eq (U := S.X₃) b]
  let map {U V : Ops 𝔅 (ModuleCat.{0} R)} (f : U ⟶ V) a b : toFinite U a ⟶ toFinite V b :=
    ⟨ObjectProperty.homMk f.f, fun c => ObjectProperty.hom_ext _ (f.comm c)⟩
  exact Ops.isAdditive_supAttainedRank c (.mk (map S.f a h) (map S.g h b) (Ops.hom_ext (ObjectProperty.hom_ext _ (congrArg Ops.Hom.f S.zero))))
    ((Ops.shortExact_iff _).2 (CategoryTheory.ShortExact.reflects_shortExact_of_faithful (finite R).ι s))

theorem bigRank_rename (γ : 𝔅 ≃o 𝔅) (i : U.obj ≅ V.obj) (w : ∀ c, U.e c ≫ i.hom = i.hom ≫ V.e (γ c)) : bigRank V (γ c) = bigRank U c := by
  by_cases h : elen U.obj < ⊤
  · rw [bigRank_eq h, bigRank_eq (objectLength_congr i ▸ h)]
    exact Ops.supAttainedRank_congr γ (ObjectProperty.isoMk _ i) (fun c => ObjectProperty.hom_ext _ (w c)) c
  · simp [bigRank, ← objectLength_congr i, h]

theorem bigRank_congr (i : U ≅ V) : bigRank U c = bigRank V c := (bigRank_rename (.refl _) ((Ops.forget ..).mapIso i) i.hom.comm).symm

theorem bigRank_exact {S : ShortComplex (Ops 𝔅 (ModuleCat.{0} R))} (s : S.Exact) (h : elen S.X₂.obj < ⊤) :
    bigRank S.X₂ c = bigRank (image S.f) c + bigRank (image S.g) c :=
  have := (S.exact_iff_image_eq_kernel).1 s
  (bigRank_add (shortExact_kernel_image S.g) h).trans <| congrArg (· + _) <|
    bigRank_congr ((kernelSubobjectIso S.g).symm ≪≫ Subobject.isoOfEq _ _ this.symm ≪≫ imageSubobjectIso S.f)

theorem bigRank_of_imageLength (f : U ⟶ V) (h : elen U.obj < ⊤) (a : erank f.f = elen U.obj) (b : elen V.obj = elen U.obj) : bigRank U c = bigRank V c := by
  have k : elen (kernel f).obj = 0 := (objectLength_congr (PreservesKernel.iso (Ops.forget ..) f)).trans <|
    (ENNReal.add_left_inj h.ne).1 (by simpa [a] using elen_kernel_add_imageLength f.f)
  have q : elen (cokernel f).obj = 0 := (objectLength_congr (PreservesCokernel.iso (Ops.forget ..) f)).trans <|
    (ENNReal.add_right_inj h.ne).1 (by simpa [a, b] using imageLength_add_cokernel f.f)
  rw [bigRank_add (shortExact_kernel_image f) h, bigRank_add (shortExact_image_cokernel f) (b ▸ h)]
  simp [bigRank_of_null k, bigRank_of_null q]

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  (F : D ⥤ Ops 𝔅 (ModuleCat.{0} R)) {A B C : D}

def bigChi (A : D) (c : 𝔅) : ℝ := altSum fun j => bigRank (F.obj (A⟦j⟧)) c

structure HasChi (A : D) : Prop where
  lt_top (j : ℤ) : elen (F.obj (A⟦j⟧)).obj < ⊤
  finite : {j : ℤ | elen (F.obj (A⟦j⟧)).obj ≠ 0}.Finite

theorem bigChi_congr (i : A ≅ B) : bigChi F A = bigChi F B :=
  funext fun _ => congrArg altSum (funext fun j => bigRank_congr ((shiftFunctor D j ⋙ F).mapIso i))

theorem bigChi_shift (n : ℤ) : bigChi F (A⟦n⟧) = (-1 : ℝ) ^ n • bigChi F A :=
  funext fun _ => .trans (congrArg altSum (funext fun j => bigRank_congr (F.mapIso ((shiftFunctorAdd' D n j _ (add_comm ..)).symm.app A))))
    (altSum_shift (fun j => bigRank (F.obj (A⟦j⟧)) _) n)

variable {F}

theorem HasChi.support (h : HasChi F A) (c) : (fun j : ℤ => bigRank (F.obj (A⟦j⟧)) c).support.Finite := h.finite.subset fun _ => mt bigRank_of_null

theorem HasChi.sup (h : HasChi F A) (x : Disjoint c d) : bigChi F A (c ⊔ d) = bigChi F A c + bigChi F A d := by
  simp only [bigChi, bigRank_sup x, altSum_add (h.support c) (h.support d)]

theorem HasChi.abs_le (h : HasChi F A) : ENNReal.ofReal |bigChi F A c| ≤ ∑' j : ℤ, elen (F.obj (A⟦j⟧)).obj := by
  grw [bigChi, abs_altSum_le (h.support c) fun _ => bigRank_nonneg, finsum_eq_sum _ (h.support c), ENNReal.ofReal_sum_of_nonneg fun _ _ => bigRank_nonneg,
    ENNReal.sum_le_tsum]
  exact ENNReal.tsum_le_tsum fun _ => ENNReal.ofReal_le_of_le_toReal bigRank_le

theorem bigChi_add [F.IsHomological] (x : IsExt A B C) (hA : HasChi F A) (hB : HasChi F B) (hC : HasChi F C) : bigChi F B = bigChi F A + bigChi F C := by
  obtain ⟨f, g, h, t⟩ := x
  let _ := Functor.ShiftSequence.tautological F ℤ
  exact funext fun c => LongExact.altSum_eq ⟨fun j => bigRank (image ((F.shift j).map f)) c, fun j => bigRank (image ((F.shift j).map g)) c,
    fun j => bigRank (image (F.homologySequenceδ (.mk f g h) j _ rfl)) c, fun j => ⟨bigRank_nonneg, bigRank_nonneg, bigRank_nonneg,
      bigRank_exact (F.homologySequence_exact₁ _ t j _ rfl) (hA.lt_top _), bigRank_exact (F.homologySequence_exact₂ _ t j) (hB.lt_top _),
      bigRank_exact (F.homologySequence_exact₃ _ t j _ rfl) (hC.lt_top _)⟩⟩ (hA.support c) (hC.support c)

end RamanujanBound.Pairing

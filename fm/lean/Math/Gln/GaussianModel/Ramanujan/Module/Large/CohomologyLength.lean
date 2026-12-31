import Gln.GaussianModel.Ramanujan.Module.Large.Category
import Gln.GaussianModel.Ramanujan.Module.Large.GhostMapRank

noncomputable section
namespace RamanujanBound.Axes
open CategoryTheory Limits
open scoped ENNReal

variable {G B σ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike σ B] [AddSubgroupClass σ B] {𝒜 : G → σ} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {E F K X Y : 𝔸.Large R} {M N : GrMod 𝒜 (ModuleCat.{0} R)}

variable (𝔸 R) in
def rankFn (a : G) (j : ℤ) : RankFn (𝔸.Large R) := ((RankFn.ofHomological (𝔸.H R a j)).exists_localize (𝔸.null R) (𝔸.LargeLocalisation R) fun _ h => by simpa using h a j).choose

namespace Large

def hrank (f : E ⟶ F) (a : G) (j : ℤ) : ℝ≥0∞ := (𝔸.rankFn R a j).rk f

def hl (E : 𝔸.Large R) (a : G) (j : ℤ) : ℝ≥0∞ := hrank (𝟙 E) a j

theorem hrank_largeLocalisation_map {E F : GradedHomotopyCategory 𝒜 R} (f : E ⟶ F) (a j) : hrank ((𝔸.LargeLocalisation R).map f) a j = erank ((𝔸.H R a j).map f) :=
  ((RankFn.ofHomological (𝔸.H R a j)).exists_localize (𝔸.null R) (𝔸.LargeLocalisation R) fun _ h => by simpa using h a j).choose_spec f

attribute [irreducible] rankFn

theorem cohomologyLength_Qh_obj (E : GradedHomotopyCategory 𝒜 R) (a j) : hl ((𝔸.LargeLocalisation R).obj E) a j = elen ((𝔸.H R a j).obj E) := by simpa [hl] using hrank_largeLocalisation_map (𝔸 := 𝔸) (𝟙 E) a j
theorem hrank_comp_le_left (f : E ⟶ F) (g : F ⟶ K) (a j) : hrank (f ≫ g) a j ≤ hrank f a j := RankFn.le_left ..
theorem hrank_comp_le_right (f : E ⟶ F) (g : F ⟶ K) (a j) : hrank (f ≫ g) a j ≤ hrank g a j := RankFn.le_right ..
theorem hrank_le_src (f : E ⟶ F) (a j) : hrank f a j ≤ E.hl a j := RankFn.mono _ ⟨𝟙 _, f, by simp⟩
theorem hrank_le_tgt (f : E ⟶ F) (a j) : hrank f a j ≤ F.hl a j := RankFn.mono _ ⟨f, 𝟙 _, by simp⟩
@[simp] theorem hrank_zero (a j) : hrank (0 : E ⟶ F) a j = 0 := RankFn.zero _
@[simp] theorem hrank_neg (f : E ⟶ F) (a j) : hrank (-f) a j = hrank f a j := RankFn.congr _ (Arrow.isoMk' _ _ (.refl _) (-.refl _))
theorem hrank_add_le (f g : E ⟶ F) (a j) : hrank (f + g) a j ≤ hrank f a j + hrank g a j := RankFn.add_le ..
theorem hrank_sum_le {ι : Type*} (s : Finset ι) (f : ι → (E ⟶ F)) (a j) : hrank (∑ i ∈ s, f i) a j ≤ ∑ i ∈ s, hrank (f i) a j := RankFn.sum_le ..
@[simp] theorem hrank_iso_comp (f : E ⟶ F) [IsIso f] (g : F ⟶ K) (a j) : hrank (f ≫ g) a j = hrank g a j := RankFn.iso_comp ..
@[simp] theorem hrank_comp_iso (f : E ⟶ F) (g : F ⟶ K) [IsIso g] (a j) : hrank (f ≫ g) a j = hrank f a j := RankFn.comp_iso ..

theorem hrank_congr {f : E ⟶ F} {g : X ⟶ Y} (e : E ≅ X) (e' : F ≅ Y) (h : f ≫ e'.hom = e.hom ≫ g) (a j) : hrank f a j = hrank g a j :=
  RankFn.congr _ (Arrow.isoMk' _ _ e e' h.symm)

theorem cohomologyLength_congr₂ (e : E ≅ F) (a j) : E.hl a j = F.hl a j := RankFn.congr_id _ e

theorem cohomologyLength_eq_hrank_add {f : E ⟶ F} {g : F ⟶ K} (t : IsTri f g) (a j) : F.hl a j = hrank f a j + hrank g a j := by
  obtain ⟨T, t, ⟨e⟩⟩ := (𝔸.LargeLocalisation R).mem_mapTriangle_essImage_of_distinguished _ t.choose_spec
  have : hl ((𝔸.LargeLocalisation R).obj T.obj₂) a j = hrank ((𝔸.LargeLocalisation R).map T.mor₁) a j + hrank ((𝔸.LargeLocalisation R).map T.mor₂) a j := by
    rw [cohomologyLength_Qh_obj, hrank_largeLocalisation_map, hrank_largeLocalisation_map]; exact objectLength_of_exact ((𝔸.H R a j).map_distinguished_exact _ t)
  open Pretriangulated.Triangle in
  exact (cohomologyLength_congr₂ (π₂.mapIso e) a j).symm.trans (this.trans (congrArg₂ _
    (hrank_congr (π₁.mapIso e) (π₂.mapIso e) e.hom.comm₁ a j) (hrank_congr (π₂.mapIso e) (π₃.mapIso e) e.hom.comm₂ a j)))

theorem cohomologyLength_le_add (t : IsExt E F K) (a j) : F.hl a j ≤ E.hl a j + K.hl a j :=
  have ⟨_, _, t⟩ := t; (cohomologyLength_eq_hrank_add t a j).trans_le (add_le_add (hrank_le_src ..) (hrank_le_tgt ..))

theorem hrank_comp_le_add {f : E ⟶ F} {g : F ⟶ K} (t : IsTri f g) (u : X ⟶ F) (v : F ⟶ Y) (a j) :
    hrank (u ≫ v) a j ≤ hrank (u ≫ g) a j + hrank (f ≫ v) a j := RankFn.ghost _ t ..

theorem hrank_le_comp_add {f : E ⟶ F} {g : F ⟶ K} (t : IsTri f g) (u : X ⟶ F) (a j) : hrank u a j ≤ hrank (u ≫ g) a j + hrank f a j :=
  RankFn.le_comp_add _ t u

theorem hrank_le_comp_add' {f : E ⟶ F} {g : F ⟶ K} (t : IsTri f g) (v : F ⟶ Y) (a j) : hrank v a j ≤ hrank (f ≫ v) a j + hrank g a j :=
  RankFn.le_comp_add' _ t v

theorem rk_ext {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    (T : 𝔸.Large R ⥤ D) (ρ : RankFn D) {a j} (h : ∀ {K L} (f : K ⟶ L), ρ.rk (T.map ((𝔸.Q R).map f)) = erank ((𝔸.ComplexHypercohomology R a j).map f)) (f : E ⟶ F) :
    ρ.rk (T.map f) = hrank f a j := by
  obtain ⟨⟨⟨K⟩, ⟨L⟩, ⟨g : K ⟶ L⟩⟩, ⟨e : Arrow.mk ((𝔸.Q R).map g) ≅ _⟩⟩ := Functor.EssSurj.mem_essImage (𝔸.LargeLocalisation R).mapArrow (.mk f)
  exact (ρ.congr (T.mapArrow.mapIso e)).symm.trans ((h g).trans ((hrank_largeLocalisation_map ..).symm.trans (RankFn.congr _ e)))

theorem imageLength_natIso {C : Type*} [Category C] {S T : C ⥤ ModuleCat.{0} R} (e : S ≅ T) {K L} (f : K ⟶ L) : erank (S.map f) = erank (T.map f) := by
  rw [← imageLength_comp_mono _ (e.hom.app L), e.hom.naturality, imageLength_epi_comp]

@[simp] theorem hrank_shift (f : E ⟶ F) (n : ℤ) (a j) : hrank (f⟦n⟧') a j = hrank f a (j + n) :=
  rk_ext _ _ (fun f => (RankFn.congr _ (Arrow.isoOfNatIso ((𝔸.LargeLocalisation R).commShiftIso n).symm (.mk ((HomotopyCategory.quotient _ _).map f)))).trans
    ((hrank_largeLocalisation_map ..).trans (imageLength_natIso (𝔸.HShift R a n j) _))) f

@[simp] theorem cohomologyLength_shift₂ (E : 𝔸.Large R) (n : ℤ) (a j) : hl (E⟦n⟧) a j = E.hl a (j + n) := by simpa [hl] using hrank_shift (𝟙 E) n a j

@[simp] theorem cohomologyLength_biprod₂ (E F : 𝔸.Large R) (a j) : hl (E ⊞ F) a j = E.hl a j + F.hl a j := (cohomologyLength_le_add (.biprod E F) a j).antisymm <|
  (cohomologyLength_eq_hrank_add (.biprod E F) a j).ge.trans' (add_le_add (RankFn.mono _ ⟨𝟙 _, biprod.fst, by simp⟩) (RankFn.mono _ ⟨biprod.inr, 𝟙 _, by simp⟩))

theorem hrank_biproduct {ι : Type} [Fintype ι] {E F : ι → 𝔸.Large R} (f : ∀ i, E i ⟶ F i) (a j) :
    hrank (biproduct.map f) a j = ∑ i, hrank (f i) a j := by
  let g i := ((𝔸.LargeLocalisation R).mapArrow.objPreimage (.mk (f i))).hom
  have e i : Arrow.mk ((𝔸.LargeLocalisation R).map (g i)) ≅ .mk (f i) := (𝔸.LargeLocalisation R).mapArrow.objObjPreimageIso _
  have h := Arrow.iso_w' (Through.biproductIso (𝔸.H R a j) g).symm
  calc _ = hrank (biproduct.map fun i => (𝔸.LargeLocalisation R).map (g i)) a j :=
        le_antisymm (RankFn.mono _ (.biproduct fun i => .of_iso (e i).symm)) (RankFn.mono _ (.biproduct fun i => .of_iso (e i)))
    _ = hrank ((𝔸.LargeLocalisation R).map (biproduct.map g)) a j := RankFn.congr _ (Through.biproductIso ..).symm
    _ = ∑ i, erank ((𝔸.H R a j).map (g i)) := by
      rw [hrank_largeLocalisation_map, h]; exact (imageLength_epi_comp ..).trans ((imageLength_comp_mono ..).trans (imageLength_biproduct _))
    _ = _ := Finset.sum_congr rfl fun i _ => (hrank_largeLocalisation_map ..).symm.trans (RankFn.congr _ (e i))

@[simp] theorem cohomologyLength_biproduct {ι : Type} [Fintype ι] (E : ι → 𝔸.Large R) (a j) : hl (⨁ E) a j = ∑ i, (E i).hl a j :=
  .trans (congrArg (hrank · a j) (biproduct.hom_ext _ _ (by simp))) (hrank_biproduct (fun i => 𝟙 (E i)) a j)

theorem isZero_iff : IsZero E ↔ ∀ a j, E.hl a j = 0 := by
  obtain ⟨K, rfl⟩ := E.exists_Q
  exact isZero_Qh_iff.trans (forall₂_congr fun a j => by rw [← cohomologyLength_Qh_obj]; rfl)

theorem hrank_Q' {K L : GradedComplex 𝒜 R} (f : K ⟶ L) (a j) [Epi ((𝔸.toH R a j).app K)] [Mono ((𝔸.toH R a j).app L)] :
    hrank ((𝔸.Q R).map f) a j = erank ((PartCohomology 𝒜 R a j).map f) := by
  rw [← imageLength_comp_mono _ ((𝔸.toH R a j).app L), NatTrans.naturality, imageLength_epi_comp]; exact hrank_largeLocalisation_map ..

theorem hrank_Q {K L : GradedComplex 𝒜 R} (f : K ⟶ L) {a} (h : 𝔸.Saturated K a) (h' : 𝔸.Saturated L a) (j) :
    hrank ((𝔸.Q R).map f) a j = erank ((PartCohomology 𝒜 R a j).map f) := have := h j; have := h' j; hrank_Q' ..

theorem cohomologyLength_of_saturated₂ {K : GradedComplex 𝒜 R} {a} (h : 𝔸.Saturated K a) (j) : hl ((𝔸.Q R).obj K) a j = elen ((PartCohomology 𝒜 R a j).obj K) :=
  (cohomologyLength_Qh_obj ..).trans (objectLength_congr (@asIso _ _ _ _ _ (h j)).symm)

theorem cohomologyLength_Q_eq_zero_of_negligible {K : GradedComplex 𝒜 R} (a) {j : ℤ} (h : ∀ k, j - r ≤ k → k ≤ j → 𝔸.negligible R (K.homology k)) : hl ((𝔸.Q R).obj K) a j = 0 :=
  (cohomologyLength_Qh_obj ..).trans (objectLength_HC_eq_zero_of_negligible a h)

theorem cohomologyLength_of_obj_eq_zero (M : GrMod 𝒜 (ModuleCat.{0} R)) (a) {j : ℤ} (h : j < 0 ∨ r < j) : hl ((𝔸.of R).obj M) a j = 0 :=
  (cohomologyLength_Qh_obj ..).trans (elength_zero (𝔸.isZero_H_single h))

theorem hrank_of_map_eq_imageLength (f : M ⟶ N) (a) [Epi ((𝔸.toH₀ R a).app M)] [Mono ((𝔸.toH₀ R a).app N)] : hrank ((𝔸.of R).map f) a 0 = erank (f.app a) := by
  have := congrArg erank ((𝔸.toH₀ R a).naturality f)
  rw [imageLength_comp_mono, imageLength_epi_comp] at this
  exact (hrank_largeLocalisation_map ..).trans this.symm

theorem cohomologyLength_of_zero_eq_elen (M : GrMod 𝒜 (ModuleCat.{0} R)) (a) [IsIso ((𝔸.toH₀ R a).app M)] : hl ((𝔸.of R).obj M) a 0 = elen (M.obj a) :=
  (cohomologyLength_Qh_obj ..).trans (objectLength_congr (asIso ((𝔸.toH₀ R a).app M)).symm)

theorem cohomologyLength_of_good₂ {a} (h : 𝔸.Good M a) (j) : hl ((𝔸.of R).obj M) a j = if j = 0 then elen (M.obj a) else 0 := by
  have := (good_iff.1 h).1
  split_ifs with e
  exacts [e ▸ cohomologyLength_of_zero_eq_elen M a, (cohomologyLength_of_saturated₂ h j).trans (elength_zero (isZero_HP_single e))]

end Large
end RamanujanBound.Axes

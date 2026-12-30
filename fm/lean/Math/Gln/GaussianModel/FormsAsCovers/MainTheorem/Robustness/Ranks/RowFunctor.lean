import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.DeepSheafTests
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.Modules.SpannedComplex

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section
namespace FormsAsCovers.Summit.Robustness.Ranks
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Language Transport Filter Topology Finset GenericFibreTheory.Rational
open FormsAsCovers.Shear (tw sec)
open Language.Thick (coh len_coh)
open Transport.Frame (irreg IsSharp)
open RamanujanBound.Descent (cone toCone tri_cone)
open scoped ENNReal

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {X Y Z : 𝔸.Mod R} {f : X ⟶ Y} {q : Y ⟶ Z} {a b c g h : G} {j : ℤ} {J : Set ℤ} {V : Spaces R}

def cohMap (f : X ⟶ Y) : coh 0 X ⟶ coh 0 Y := (Ordinary.spaces 𝔸 R [] 0).map f

@[simp] theorem cohMap_id : cohMap (𝟙 X) = 𝟙 _ := CategoryTheory.Functor.map_id ..
@[simp] theorem cohMap_comp (f : X ⟶ Y) (q : Y ⟶ Z) : cohMap (f ≫ q) = cohMap f ≫ cohMap q := Functor.map_comp ..
@[simp] theorem cohMap_zero : cohMap (0 : X ⟶ Y) = 0 := Functor.map_zero ..
@[simp] theorem cohMap_add (f f' : X ⟶ Y) : cohMap (f + f') = cohMap f + cohMap f' := Functor.map_add ..

variable (𝔸 R) in
abbrev At (a : G) : 𝔸.Mod R ⥤ Spaces R := { obj X := (coh 0 X).obj a, map f := (cohMap f).app a }

instance : (At 𝔸 R a).Additive := ⟨GrMod.congr_app (cohMap_add ..) a⟩

theorem hrank_eq (f : X ⟶ Y) (a) : hrank f.hom a 0 = .ofReal (rank ((cohMap f).app a)) :=
  (Rate.Roof.hrank_eq ..).trans (Rate.Roof.ofReal_rank ((cohMap f).app a)).symm

theorem cohomologyLength_eq (X : 𝔸.Mod R) (a j) : X.obj.hl a j = .ofReal (len ((coh j X).obj a)) := Rate.Roof.hl_eq_len_rows ..

theorem app_eq_zero : (cohMap f).app a = 0 ↔ hrank f.hom a 0 = 0 := by rw [hrank_eq, ENNReal.ofReal_eq_zero, (rank_nonneg _).ge_iff_eq', RamanujanBound.rank_eq_zero_iff]

theorem len_eq_zero (z : X.obj.hl a j = 0) : len ((coh j X).obj a) = 0 := by simp [len_coh, z]

theorem len_tri (t : IsTri f q) (a) : len ((coh 0 Y).obj a) = rank ((cohMap f).app a) + rank ((cohMap q).app a) := by
  rw [len_coh, cohomologyLength_eq_hrank_add (FinPart.isTri_iff.1 t), hrank_eq, hrank_eq]; simp [ENNReal.toReal_add]

theorem len_shift (n : ℤ) : len ((coh 0 (X⟦n⟧)).obj a) = len ((coh n X).obj a) := by rw [len_coh, len_coh, Frame.homologyLength_shift, zero_add]

theorem ker_le (t : IsTri f q) (a) : len ((coh 0 X).obj a) ≤ rank ((cohMap f).app a) + len ((coh (-1) Z).obj a) := by
  obtain ⟨d, t⟩ := t.inv; linarith [len_tri t a, (rank_le_src ((cohMap d).app a)).trans_eq (len_shift _)]

theorem coker_le (t : IsTri f q) (a) : len ((coh 0 Z).obj a) ≤ rank ((cohMap q).app a) + len ((coh 1 X).obj a) := by
  obtain ⟨d, t⟩ := t.rot; linarith [len_tri t a, (rank_le_tgt ((cohMap d).app a)).trans_eq (len_shift _)]

theorem isoError_le_row (t : IsTri f q) (a) : isoError ((cohMap f).app a) ≤ 2 * Tests.Mods.row Z a := by
  linarith [isoError_eq ((cohMap f).app a), len_tri t a, ker_le t a, rank_le_tgt ((cohMap q).app a), len_le_row 0 a Z, len_le_row (-1) a Z]

@[reassoc] theorem app_comp_app (t : IsTri f q) (a) : (cohMap f).app a ≫ (cohMap q).app a = 0 := by simpa using congr((cohMap $t.zero).app a)

theorem exact_tri (t : IsTri f q) (a) : (ShortComplex.mk _ _ (app_comp_app t a)).Exact := (exact_iff_len _).2 (len_tri t a)

theorem exists_twist (X : 𝔸.Mod R) (e : a + g = b) : ∃ i : (coh 0 ((tw 𝔸 R g).obj X)).obj a ≅ (coh 0 X).obj b,
    ∀ z, (cohMap (sec z g X)).app a ≫ i.hom = (coh 0 X).act a b z := by
  subst e
  obtain ⟨i, e⟩ := Rate.Roof.exists_row_twist X.obj a g 0
  exact ⟨ObjectProperty.isoMk _ i, fun z => ObjectProperty.hom_ext _ (e z)⟩

section
variable {X Y Z : 𝔸.Large R}

theorem zero₂ (t : IsExt X Y Z) (x : X.hl a j = 0) (z : Z.hl a j = 0) : Y.hl a j = 0 := by simpa [x, z] using cohomologyLength_le_add t a j
theorem zero₁ (t : IsExt X Y Z) (y : Y.hl a j = 0) (z : Z.hl a (j + -1) = 0) : X.hl a j = 0 := zero₂ t.inv ((cohomologyLength_shift₂ ..).trans z) y
theorem zero₃ (t : IsExt X Y Z) (x : X.hl a (j + 1) = 0) (y : Y.hl a j = 0) : Z.hl a j = 0 := zero₂ t.rot y ((cohomologyLength_shift₂ ..).trans x)

end

def side (J : Set ℤ) (X : 𝔸.Mod R) (a : G) : ℝ := (∑' j : J, X.obj.hl a j).toReal

theorem ofReal_side : .ofReal (side J X a) = ∑' j : J, X.obj.hl a j := ENNReal.ofReal_toReal <| ne_top_of_le_ne_top ENNReal.ofReal_ne_top <|
  (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective _).trans (ofReal_row X a).ge

theorem hasSum_side (J) (X : 𝔸.Mod R) (a) : HasSum (Set.indicator J fun j => len ((coh j X).obj a)) (side J X a) := by
  have := ENNReal.hasSum_toReal (ofReal_side (J := J) (X := X) (a := a) ▸ ENNReal.ofReal_ne_top)
  rw [← ENNReal.tsum_toReal_eq fun j : J => cohomologyLength_ne_top₂ X.2 a j] at this
  simp only [len_coh]; exact hasSum_subtype_iff_indicator.1 this

theorem side_nonneg : 0 ≤ side J X a := ENNReal.toReal_nonneg

theorem side_eq_zero (z : ∀ j ∈ J, X.obj.hl a j = 0) : side J X a = 0 := by rw [side, ENNReal.tsum_eq_zero.2 fun j : J => z j j.2]; rfl

theorem irreg_eq (X : 𝔸.Mod R) (a) : irreg X a = side (.Iio 0) X a + side (.Ioi 0) X a := (Frame.hasSum_irreg X a).unique <| by
  convert (hasSum_side (.Iio 0) X a).add (hasSum_side (.Ioi 0) X a) using 2 with j
  simp only [Set.indicator_apply, Set.mem_Iio, Set.mem_Ioi]; split_ifs <;> first | omega | simp

theorem neg_le_irreg : side (.Iio 0) X a ≤ irreg X a := irreg_eq X a ▸ le_add_of_nonneg_right side_nonneg
theorem pos_le_irreg : side (.Ioi 0) X a ≤ irreg X a := irreg_eq X a ▸ le_add_of_nonneg_left side_nonneg

theorem side_le_row : side J X a ≤ Tests.Mods.row X a := hasSum_le (Set.indicator_le_self' fun _ _ => len_nonneg _) (hasSum_side ..) (hasSum_row ..)

theorem side_ext (t : IsExt X Y Z) (J a) : side J Y a ≤ side J X a + side J Z a := by
  refine ENNReal.toReal_le_of_le_ofReal (add_nonneg side_nonneg side_nonneg) ?_
  rw [ENNReal.ofReal_add side_nonneg side_nonneg, ofReal_side, ofReal_side, ← ENNReal.tsum_add]
  exact ENNReal.tsum_le_tsum fun _ => cohomologyLength_le_add (FinPart.isExt_iff.1 t) ..

theorem irreg_ext (t : IsExt X Y Z) (a) : irreg Y a ≤ irreg X a + irreg Z a := by
  simp only [irreg_eq]; linarith [side_ext t (.Iio 0) a, side_ext t (.Ioi 0) a]

theorem irreg_le_row (X : 𝔸.Mod R) (a) : irreg X a ≤ Tests.Mods.row X a := sub_le_self _ (len_nonneg _)

theorem irreg_near (t : IsExt X Y Z) (a) : irreg Y a ≤ irreg X a + Tests.Mods.row Z a ∧ irreg X a ≤ irreg Y a + Tests.Mods.row Z a := by
  constructor <;> linarith [irreg_ext t a, irreg_ext t.inv a, irreg_le_row Z a, (irreg_le_row (Z⟦(-1 : ℤ)⟧) a).trans_eq (Tests.Mods.row_shift ..)]

theorem homologyLength_eq_zero_of_irreg_eq_zero (z : irreg X a = 0) (n : j ≠ 0) : X.obj.hl a j = 0 := by rw [cohomologyLength_eq, ENNReal.ofReal_eq_zero, ← z]; exact Frame.len_le_irreg n

variable [Module ℝ G] {A : Rich 𝔸} {m n : ℕ}

theorem nef_sub (nef : h ∈ A.nef) (l : m ≤ n := by omega) : n • h - m • h ∈ A.nef := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le l; simpa [add_smul] using nsmul_mem nef k

theorem nef_trans (u : a - b ∈ A.nef) (v : b - c ∈ A.nef) : a - c ∈ A.nef := by simpa using add_mem u v

variable (A) in
def Clean (b : G) (k : ℤ) (X : 𝔸.Large R) : Prop := ∀ ⦃c⦄, b - c ∈ A.nef → ∀ j < k, X.hl c j = 0

theorem Clean.mono {k} {X : 𝔸.Large R} (x : Clean A b k X) (l : b - a ∈ A.nef) : Clean A a k X := fun _ m => x (nef_trans l m)

theorem Clean.earlier {X Z : 𝔸.Large R} (x : Clean A ((r + 2) • b) 0 X) (nef : a ∈ A.nef) (l : b - a ∈ A.nef) (w : Z ⟶ X) : hrank w a 0 ≤ (r + 1) * hrank w b 0 := by
  obtain ⟨s, e, no⟩ := A.sections l
  have := hrank_earlier (a := a) (Tests.Mods.covers_ofFn no X) (List.forall_mem_ofFn_iff.2 e) (fun k m => x <| by
    convert add_mem (nef_sub (n := r + 2) l (m.trans (by simp))) (nsmul_mem nef (r + 1)) using 1; module) w
    (η := hrank w (a + (b - a)) 0) fun _ _ => by grw [comp_times, hrank_comp_le_right (Z.times ..), hrank_twist]
  rwa [add_sub_cancel, List.length_ofFn, Nat.cast_succ] at this

theorem Clean.rank_le (x : Clean A ((r + 2) • b) 0 Y.obj) (nef : a ∈ A.nef) (l : b - a ∈ A.nef) (f : X ⟶ Y) :
    rank ((cohMap f).app a) ≤ (r + 1) * rank ((cohMap f).app b) := by
  have := x.earlier nef l f.hom
  rw [hrank_eq, hrank_eq] at this
  simpa [ENNReal.toReal_add] using ENNReal.toReal_mono (by finiteness) this

end FormsAsCovers.Summit.Robustness.Ranks

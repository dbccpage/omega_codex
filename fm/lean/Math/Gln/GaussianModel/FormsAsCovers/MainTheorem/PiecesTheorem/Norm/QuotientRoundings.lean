import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Splitting.RemainderCore
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Norm.ScaleComparison
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Norm.BoundaryEquation

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Strong
open CategoryTheory Limits GaussianFoundations.Laurent QuaternionForms RamanujanBound Ram RamanujanBound.Axes Finset Submodule GenericFibreTheory.Rational
open Products (GradedSubmodules)
open Products.Rough (HasLengths ex dm pre hom_act dim_range_eq_sub_dim_ker ex_of_le ex_eq length_top_rowModule)
open Products.Rough.Remote (Agrees missed)
open Grand.Limit (Divisors)
open Transport.Frame (rowModuleFunctor rowsOf irreg gauge_eq)
open FormsAsCovers.Summit.Generic (IsNear NearCommonModule reach)
open Language.Thick (coh)
open Prime.Split (sqMap len_sq rank_sqMap part twistMap)

variable {P K : Type} [Divisors P] [OpField K] [Algebra ℚ K] {d L : ℕ} [NeZero d] {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {c h : Deg H} {δ η : ℝ}

section
variable {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {M V : GrMod (Y.all.deg H) (Spaces R)} {E F : (Y.all.axes H).Mod R}

theorem Reads.reads_of_roof_of_irreg_le (x : NearCommonModule (bare Y H) h (reach d) M (coh 0 E) η) (y : ∀ n ∈ Icc 1 (reach d), irreg E (n • h) ≤ η) : Reads h ((rowModuleFunctor R _).obj M) E η :=
  ⟨⟨M, ⟨fun _ => Generic.hasRows_rowModule M _, ⟨fun _ => 𝟙 _, by simp⟩, fun n m => le_of_eq_of_le (by rw [Generic.error, imageLength_id]; ring) ((Transport.Frame.irreg_nonneg ..).trans (y n m))⟩, x⟩, y⟩

theorem Reads.of_near (k : IsNear (thicks Y H) h L M E η) (l : reach d ≤ L) : Reads h ((rowModuleFunctor R _).obj M) E η :=
  let ⟨Z, u, v, x⟩ := k.roof; .reads_of_roof_of_irreg_le ⟨Z, u, v, fun n m => x n (Icc_subset_Icc_right l m)⟩ fun n m => k.irreg n (Icc_subset_Icc_right l m)

theorem isNear_sum (x : IsNear (thicks Y H) h L M E η) (y : IsNear (thicks Y H) h L V F δ) : IsNear (thicks Y H) h L (M ⊞ V) (E ⊞ F) (η + δ) := by
  obtain ⟨⟨Z, u, v, k⟩, Z', u', v', k'⟩ := And.intro x.roof y.roof
  have := preservesBinaryBiproducts_of_preservesBiproducts (Ordinary.spaces (Y.all.axes H) R [] 0)
  refine ⟨x.has.sum y.has, .iso ((Ordinary.spaces (Y.all.axes H) R [] 0).mapBiprod E F).symm ⟨_, biprod.map u u', biprod.map v v', fun n m => ⟨⟨nofun, nofun, nofun⟩, ?_⟩⟩,
    fun n m => (Robustness.Ranks.irreg_ext (.biprod E F) _).trans (add_le_add (x.irreg n m) (y.irreg n m))⟩
  have sum {A B C D : GrMod (Y.all.deg H) (Spaces R)} (f : A ⟶ B) (g : C ⟶ D) (a) : isoError ((biprod.map f g).app a) = isoError (f.app a) + isoError (g.app a) := by
    simp only [isoError_eq, Robustness.Ranks.len_sum, Robustness.Ranks.rank_sum]; ring
  exact ⟨(sum ..).trans_le (add_le_add (k n m).2.1 (k' n m).2.1), (sum ..).trans_le (add_le_add (k n m).2.2 (k' n m).2.2)⟩

end

variable {M : GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} [HasLengths M] {U J N : GradedSubmodules M} {E F : (Y.all.axes H).Mod Kᵐᵒᵖ}

theorem isNear_parts (x : U ≤ J) (y : U ≤ N) (parted : ∀ n ∈ Icc 1 L, Prime.Split.row (J ⊔ N) (n • h + c) ≤ δ ∧ ex ((J ⊓ N).1 (n • h + c)) (U.1 _) ≤ δ)
    (j : IsNear (thicks Y H) h L ((Prime.Split.sq ⊤ J).twist c) E η) (k : IsNear (thicks Y H) h L ((Prime.Split.sq ⊤ N).twist c) F η) :
    IsNear (thicks Y H) h L ((Prime.Split.sq ⊤ U).twist c) (E ⊞ F) (η + η + 4 * (δ / 2)) :=
  have s := isNear_sum j k
  ⟨s.has, (s.roof.symm.pull _ fun n m => ⟨fun _ => False.elim, Prime.Split.error_compl x y ((add_halves δ).symm ▸ (parted n m).1) ((add_halves δ).symm ▸ (parted n m).2)⟩).symm,
    fun n m => by linarith only [s.irreg n m, (Products.Rough.ex_nonneg ..).trans (parted n m).2]⟩

theorem Reads.of_agrees {p : M ⟶ rowsOf E} (k : ∀ n ∈ Icc 1 (reach d), Agrees p (n • h + c) (U.1 _) δ) :
    Reads h ((rowModuleFunctor _ _).obj ((Prime.Split.sq ⊤ U).twist c)) ((Shear.tw _ _ c).obj E) (2 * δ) := by
  obtain ⟨y, ry⟩ : ∃ y : Prime.Split.sq ⊤ (U ⊓ pre p ⊥) ⟶ coh 0 E, ∀ a, RamanujanBound.rank (y.app a) = dm (p.app a).hom.range := by
    refine ⟨Generic.spacesMap _ (Generic.hasRows_rowModule _) (Generic.Part.ι _ ≫ GrMod.homMk (E := (part (U ⊓ pre p ⊥)).quot) (F := rowsOf E)
      (fun a => ModuleCat.ofHom (liftQ (U.1 a ⊓ _) (p.app a).hom inf_le_right))
      fun a b s m => ?_) ≫ (Generic.pointRowsModuleIso _).inv, fun a => ?_⟩
    · rw [GrMod.mk'_act m]; exact ModuleCat.hom_ext (LinearMap.ext (Quot.ind (hom_act p s)))
    rw [GrMod.comp_app, rank_comp_mono, Generic.rank_spacesMap, GrMod.comp_app, Generic.Part.erank_ι, gauge_eq]
    exact congrArg dm ((map_comp ..).symm.trans (Submodule.map_top (p.app a).hom))
  have key {a} (k : Agrees p a (U.1 a) δ) : isoError ((sqMap (le_refl ⊤) (inf_le_left (a := U) (b := pre p ⊥))).app a) ≤ 2 * δ ∧ isoError (y.app a) ≤ 2 * δ ∧ irreg E a ≤ 2 * δ := by
    obtain ⟨m, low, high⟩ := k
    have pos := (Products.Rough.ex_nonneg ..).trans low
    rw [missed, Products.Rough.cokerLen, ex_of_le le_top, length_top_rowModule] at m
    rw [ex_eq] at low high; rw [inf_comm] at high
    simp only [isoError_eq, rank_sqMap, len_sq, show ∀ a, (⊤ : GradedSubmodules M).1 a = ⊤ from fun _ => rfl, show (U ⊓ pre p ⊥).1 a = U.1 a ⊓ (p.app a).hom.ker from rfl]
    refine ⟨?_, ?_, ?_⟩ <;> linarith only [m, low, high, pos, ry a, ex_of_le (le_top (a := U.1 a)), ex_of_le (le_top (a := U.1 a ⊓ (p.app a).hom.ker)),
      dim_range_eq_sub_dim_ker (p.app a).hom, rank_le_tgt (y.app a), Transport.Frame.irreg_nonneg E a]
  obtain ⟨e, -⟩ := Far.Line.exists_rows_twist E.obj c 0
  exact .reads_of_roof_of_irreg_le (.iso (GrMod.isoMk (fun a => ObjectProperty.isoMk _ ((GrMod.eval _ _ a).mapIso e)) fun _ _ _ => ObjectProperty.hom_ext _ (e.hom.comm ..) :
    coh 0 ((Shear.tw _ _ c).obj E) ≅ (coh 0 E).twist c).symm ⟨_, twistMap c (sqMap le_rfl inf_le_left), twistMap c y,
    fun n m => ⟨⟨nofun, nofun, nofun⟩, (key (k n m)).1, (key (k n m)).2.1⟩⟩) fun n m => (Transport.Frame.irreg_tw ..).trans_le (key (k n m)).2.2

end FormsAsCovers.Summit.Strong

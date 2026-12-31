import Gln.GaussianModel.Ramanujan.Laminations.ColouredModule.OperatorColours
import Gln.GaussianModel.Ramanujan.Field.Spaces.SplitCategories
import Gln.GaussianModel.Ramanujan.Variety.Smooth.AbsoluteFrobenius
import Gln.GaussianModel.Ramanujan.Variety.GradedModule.DirectImage

noncomputable section

namespace RamanujanBound.Variety

open CategoryTheory Limits GrMod Filter

variable {k : Type} [Field k] (X : Variety k) (p : ℕ) [Fact p.Prime] [CharP k p]

def rootSections (g : X.G) : ℝ := limUnder (hyperfilter ℕ) fun e => (X.O.h 0 (p ^ e • g) : ℝ) / (p ^ e : ℕ) ^ X.dim

variable {X} in
def Mod.rootEuler (V : X.Mod) (g : X.G) : ℝ :=
  limUnder (hyperfilter ℕ) fun e => ((V.tensor ((X.frobenius p e).push X.O)).euler g : ℝ) / (p ^ e : ℕ) ^ X.dim

namespace Covering.Operators

variable {X} [X.Projective] {Γ Ω : Type} [Group Γ] [MeasurableSpace Ω] [MulAction Γ Ω] {C : X.Covering Γ} {𝒞 : Colours Ω} [𝒞.Invariant Γ]
  (O : C.Operators 𝒞) (D D' : LenCat k)

structure Start where
  sheaf : D ⥤ X.Sheaf D'
  [additive : sheaf.Additive]
  [linear : sheaf.Linear k]
  rank_map (g : X.G) {W W' : D} (f : W ⟶ W') : rank ((sheaf.map f).app g) = X.rootSections p g * rank f
  act_algebraMap (W g) (c : k) : (sheaf.obj W).act g g (algebraMap k X.A c) = c • 𝟙 _
  good (W) {g : X.G} : X.Ample g → (sheaf.obj W).el.Good g
  deep (W) {h : X.G} : X.Ample h → (sheaf.obj W).el.Deep X.dim h (-h)
  flat (W) : X.FlatOn C.Z (sheaf.obj W).el
  [regular (W) : (sheaf.obj W).IsRegular]
  [near (W) : (sheaf.obj W).RegularNear C.Z]
  action (W) : O.Action (.id X) (sheaf.obj W)
  action_map {W W' : D} (f : W ⟶ W') (z m) : (sheaf.map f).el ((action W).ρ z m) = (action W').ρ z ((sheaf.map f).el m)
  colouring (W) : (sheaf.obj W).Colouring C 𝒞
  actsAs (W V B) : O.ActsAs (action W) V B ((colouring W).e V B).el.hom
  central (W) (V : C.Compact) (B z) : Commute ((sheaf.obj W).secEnd V.V ((action W).ρ z)) ((colouring W).e V B).el.hom
  euler (W V B g) : (colouring W).euler V B g = 𝒞.mass B * V.V.rootEuler p g * len W

namespace Start

attribute [instance] additive linear regular near

variable {p O D D'} (L : O.Start p D D') {W W' : D}

abbrev part (g : X.G) : LenFunctor k D D' (X.rootSections p g) :=
  haveI : (L.sheaf ⋙ eval _ _ g).Linear k := ⟨fun f c => GrMod.congr_app (L.sheaf.map_smul c f) g⟩
  .ofRank (L.sheaf ⋙ eval _ _ g) (L.rank_map g)

theorem len_obj (W g) : len ((L.sheaf.obj W).obj g) = X.rootSections p g * len W := (L.part g).scales.len_obj W

instance : PreservesFiniteLimits L.sheaf := GrMod.preservesFiniteLimits _ fun g => (L.part g).leftExact

instance : PreservesFiniteColimits L.sheaf := GrMod.preservesFiniteColimits _ fun g => (L.part g).rightExact

abbrev module : D ⥤ GrMod O.deg D' where
  obj W := (L.action W).module
  map f := Alg.Action.hom _ _ (L.sheaf.map f) (L.action_map f)
  map_id W := hom_ext (GrMod.congr_app (L.sheaf.map_id W) :)
  map_comp f g := hom_ext (GrMod.congr_app (L.sheaf.map_comp f g) :)

instance : L.module.Additive := ⟨hom_ext (GrMod.congr_app L.sheaf.map_add :)⟩

instance : L.module.Linear k := ⟨fun f c => hom_ext (GrMod.congr_app (L.sheaf.map_smul c f) :)⟩

instance : PreservesFiniteLimits L.module := GrMod.preservesFiniteLimits _ fun g => (L.part g).leftExact

instance : PreservesFiniteColimits L.module := GrMod.preservesFiniteColimits _ fun g => (L.part g).rightExact

theorem isLinear (W) : (L.sheaf.obj W).IsLinear k := fun a b c x => by
  rw [Algebra.smul_def, mul_comm, act_mul _ _ _ (SetLike.algebraMap_mem_graded X.deg c) (zero_add a), L.act_algebraMap]; simp

theorem isLinear_module (W) : (L.module.obj W).IsLinear k := fun a b c x => by
  rw [Algebra.smul_def, Algebra.commutes, act_mul _ _ _ (SetLike.algebraMap_mem_graded O.deg c) (zero_add a), IsScalarTower.algebraMap_apply k X.A]
  exact (((L.action W).act_algebraMap _).trans (L.act_algebraMap W a c) =≫ _).trans (by simp)

theorem e_map (f : W ⟶ W') (V : C.Compact) (B) :
    (L.colouring W).e V B ≫ (L.sheaf.map f).sec V.V = (L.sheaf.map f).sec V.V ≫ (L.colouring W').e V B :=
  (L.actsAs W V B).hom (L.actsAs W' V B) _ (L.action_map f)

end Start

end Covering.Operators

end RamanujanBound.Variety

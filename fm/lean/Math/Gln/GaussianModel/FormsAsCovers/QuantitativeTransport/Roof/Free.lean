import Gln.GaussianModel.AllRanks.Complexes.RegularityCriteria
import Gln.GaussianModel.AllRanks.Complexes.SheafInvariance
import Mathlib.RingTheory.Flat.TorsionFree

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Rate.Roof
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Grand TensorProduct

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] (V : ModuleCat.{0} R)

@[reducible] def tensorF : ModuleCat.{0} ℤ ⥤ ModuleCat.{0} R where
  obj X := .of R (V ⊗[ℤ] X)
  map f := ModuleCat.ofHom (AlgebraTensorModule.lTensor R V f.hom)

instance : (tensorF V).Additive := ⟨by simp⟩

variable (𝒜) in
abbrev free (g : G) : GrMod 𝒜 (ModuleCat.{0} R) := ((selfMod 𝒜).map (tensorF V)).twist (-g)

variable {V} {M : GrMod 𝒜 (ModuleCat.{0} R)} {g b : G}

theorem exists_desc (φ : V ⟶ M.obj g) : ∃ f : free 𝒜 V g ⟶ M, ∀ a v (s : 𝒜 (a + -g)), f.app a (v ⊗ₜ s) = M.act g a s (φ v) := by
  let f (a : G) : V →ₗ[R] 𝒜 (a + -g) →ₗ[ℤ] M.obj a :=
    { toFun v := (AddMonoidHom.mk' (fun s : 𝒜 (a + -g) => M.act g a s (φ v)) (by simp)).toIntLinearMap
      map_add' _ _ := by ext; simp
      map_smul' _ _ := by ext; simp }
  refine ⟨GrMod.homMk (fun a => ModuleCat.ofHom (AlgebraTensorModule.lift (f a))) fun a b x m => ?_, fun _ _ _ => rfl⟩
  refine ModuleCat.hom_ext (AlgebraTensorModule.ext fun v (s : 𝒜 (a + -g)) => ?_)
  change M.act g b (((selfMod 𝒜).act (a + -g) (b + -g) x s : 𝒜 (b + -g))).1 (φ v) = M.act a b x (M.act g a s (φ v))
  rw [GradedComplexes.act_act M (by rw [sub_eq_add_neg]; exact s.2), GrMod.mk'_act (by simpa)]; rfl

variable [Algebra ℚ R] (V)

instance : (tensorF V).PreservesHomology := Functor.preservesHomology_of_map_exact _ fun T h => by
  let := Module.compHom V (algebraMap ℚ R)
  have := IsAddTorsionFree.of_module_rat V
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at h ⊢
  exact Module.Flat.lTensor_exact (R := ℤ) V (f := T.f.hom) (g := T.g.hom) h

theorem good_free (h : ∀ n : ℕ, 𝔸.Good (selfMod 𝒜) (b - g + n • 𝔸.h)) : 𝔸.Good (free 𝒜 V g) b := by
  have := (tensorF V).preservesFiniteLimits_of_preservesHomology
  have := (tensorF V).preservesFiniteColimits_of_preservesHomology
  exact good_twist.2 (by simpa [sub_eq_add_neg] using good_transfer (M := selfMod 𝒜) (U := 𝟭 _) h (tensorF V) 0)

end FormsAsCovers.Rate.Roof

import Gln.GaussianModel.FormsAsCovers.Sheaf.FreeMatrices
import Gln.GaussianModel.FormsAsCovers.Sheaf.BoundedComplexes
import Gln.GaussianModel.FormsAsCovers.HallTheorem.Gluing.RankLift
import Gln.GaussianModel.Ramanujan.Module.Large.Defs

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Sheaf

open CategoryTheory Limits RamanujanBound Real

variable {G B σ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike σ B] [AddSubgroupClass σ B] {𝒜 : G → σ} [GradedRing 𝒜]
  {G' T τ : Type} [AddCommGroup G'] [DecidableEq G'] [Ring T] [SetLike τ T] [AddSubgroupClass τ T] {𝒯 : G' → τ} [GradedRing 𝒯]
  {r : ℕ} {R : Type} [Ring R] [BigLength R]

variable (𝒜) in
abbrev FreeComplex₂ := Bounded (Free 𝒜)

namespace FreeComplex₂

abbrev of (K : CochainComplex (Free 𝒜) ℤ) {a b : ℤ} (h : Within a b K) : FreeComplex₂ 𝒜 := ⟨(HomotopyCategory.quotient _ _).obj K, a, b, h⟩

variable (𝒜) in
abbrev single : Free 𝒜 ⥤ FreeComplex₂ 𝒜 := (bounded _).lift (HomotopyCategory.singleFunctor _ 0) fun V =>
  ⟨0, 0, fun j _ => HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 V j (by omega)⟩

variable (𝒜) in
abbrev twist (g : G) : FreeComplex₂ 𝒜 ⥤ FreeComplex₂ 𝒜 :=
  (bounded _).lift ((bounded _).ι ⋙ (Free.twist 𝒜 g).mapHomotopyCategory _) fun ⟨_, a, b, h⟩ => ⟨a, b, h.map _⟩

variable (𝔸 : Axes 𝒯 r) (M : GrMod 𝒜 (GrMod 𝒯 (ModuleCat.{0} R)))

abbrev large : HomotopyCategory (Free 𝒜) (.up ℤ) ⥤ 𝔸.Large R := (Free.val M).mapHomotopyCategory _ ⋙ 𝔸.LargeLocalisation R

def largeSingle (V : Free 𝒜) : (large 𝔸 M).obj ((HomotopyCategory.singleFunctor _ 0).obj V) ≅ (𝔸.of R).obj ((Free.val M).obj V) :=
  (𝔸.Q R).mapIso ((HomologicalComplex.singleMapHomologicalComplex (Free.val M) (.up ℤ) 0).app V)

class _root_.FormsAsCovers.Sheaf.IsFinite : Prop where
  out (a : G) : isFin _ ((𝔸.of R).obj (M.obj a))

variable [IsFinite 𝔸 M]

theorem isFin_val (V : Free 𝒜) : isFin _ ((𝔸.of R).obj ((Free.val M).obj V)) :=
  isFin.of_iso ((isFin (𝔸.Large R)).prop_product fun i => IsFinite.out (𝔸 := 𝔸) (M := M) (V.deg i))
    ((𝔸.of R).mapBiproduct _ ≪≫ biproduct.isoProduct _).symm

abbrev val : FreeComplex₂ 𝒜 ⥤ 𝔸.Mod R := (isFin _).lift ((bounded _).ι ⋙ large 𝔸 M) fun P =>
  bounded_le ((isFin _).inverseImage (large 𝔸 M)) (fun V => (isFin_val 𝔸 M V).of_iso (largeSingle 𝔸 M V).symm) _ P.2

example : (val 𝔸 M).IsTriangulated := inferInstance
example (g) : (twist 𝒜 g).IsTriangulated := inferInstance

end FreeComplex₂

variable {P D : Type*} [Category P] [Preadditive P] [HasFiniteBiproducts P] [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]

abbrev Heart (s : Stability D) := s.Heart (-(π / 2))

abbrev coh (Φ : P ⥤ D) (s : Stability D) : P ⥤ Heart s := Φ ⋙ Hall.cohomology s.toSlicing _

abbrev Good.val (Φ : P ⥤ D) [Φ.Additive] (s : Stability D) : Formula P ⥤ Heart s := Formula.lift (coh Φ s)

example (𝔸 : Axes 𝒯 r) (M : GrMod 𝒜 (GrMod 𝒯 (ModuleCat.{0} R))) [IsFinite 𝔸 M] (s : Stability (𝔸.Mod R)) :
    PreservesFiniteLimits (Good.val (FreeComplex₂.val 𝔸 M) s) := inferInstance

end FormsAsCovers.Sheaf

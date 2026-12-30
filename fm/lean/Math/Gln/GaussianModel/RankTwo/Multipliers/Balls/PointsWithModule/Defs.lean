import Gln.GaussianModel.RankTwo.Multipliers.Balls.Subsystems

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Equiv

variable {Ω L : Lin} [Tensor Ω] [Tensor L] {k F : SubField Ω} {ι : Type} [Finite ι]

structure Spot (k F : SubField Ω) (L : Lin) [Tensor L] where
  sites : Set Site
  countable : sites.Countable
  base : PartialFieldEmb k L
  spec : PSpec (F.toClass ⊓ On sitesᶜ) L
  le : k ≤ F
  const {ι : Type} [Finite ι] {X : Ω.Sub ι} : k X → On sitesᶜ X → spec X = base X
  on {ι : Type} [Finite ι] {Y : Ω.Sub ι} {U : Set Site} : F Y → On sitesᶜ Y → On U Y → On (U ∪ sites) (spec Y)
  map_perm {ι : Type} [Finite ι] {Y : Ω.Sub ι} {g : Perm Site} : (∀ s ∈ sites, g s = s) → F Y → On sitesᶜ Y → spec (perm g Y) = perm g (spec Y)
  stable {Y : Ω.Sub Unit} {Z : L.Sub Unit} {U : Set Site} : F Y → Disjoint sites U → On U Y → On Uᶜ Z → rk (Z ⊓ spec Y) ≤ rk Z * rk Y

namespace Spot
variable (ψ : Spot k F L)

instance : CoeFun (Spot k F L) fun _ => ∀ {ι : Type} [Finite ι], Ω.Sub ι → L.Sub ι := ⟨fun ψ => @PSpec.toFun _ _ _ _ _ ψ.spec⟩

structure Keeps (U : Set Site) (Z : L.Sub Unit) : Prop where
  on : On (U ∪ ψ.sites) Z
  rk_inf {Y : Ω.Sub Unit} : F Y → On (U ∪ ψ.sites)ᶜ Y → rk (Z ⊓ ψ Y) = rk Z * rk Y

@[irreducible] def share (X : SubsystemClass Ω) : ℝ :=
  letI h := X.exists_off ψ.countable
  exc (ψ h.choose) (ψ (h.choose_spec.choose ⊓ h.choose_spec.choose_spec.choose)) / X.whole.rank

end Spot
end RankTwoForms

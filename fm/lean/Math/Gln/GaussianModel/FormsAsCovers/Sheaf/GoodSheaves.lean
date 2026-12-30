import Gln.GaussianModel.FormsAsCovers.Sheaf.Defs

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Sheaf

open CategoryTheory Limits RamanujanBound

variable {G B σ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike σ B] [AddSubgroupClass σ B] (𝒜 : G → σ) [GradedRing 𝒜]
  {G' T τ : Type} [AddCommGroup G'] [DecidableEq G'] [Ring T] [SetLike τ T] [AddSubgroupClass τ T] {𝒯 : G' → τ} [GradedRing 𝒯]
  {r : ℕ} {R : Type} [Ring R] [BigLength R] (S : Set G)

abbrev isIn : ObjectProperty (Free 𝒜) := fun V => V.In S

abbrev FreeIn := (isIn 𝒜 S).FullSubcategory

instance : HasFiniteBiproducts (FreeIn 𝒜 S) := ⟨fun _ => ⟨fun V =>
  hasBiproduct_of_total
    { pt := ⟨Free.sigma fun j => (V j).obj, fun p => (V p.1).2 p.2⟩
      π j := ObjectProperty.homMk ((Free.bicone fun j => (V j).obj).π j)
      ι j := ObjectProperty.homMk ((Free.bicone fun j => (V j).obj).ι j)
      ι_π j k := ObjectProperty.hom_ext _ <| ((Free.bicone fun j => (V j).obj).ι_π j k).trans <| by
        by_cases h : j = k
        · subst h; simp
        · simp [h] }
    ((isIn 𝒜 S).ι.map_injective ((Functor.map_sum ..).trans (Free.bicone_total fun j => (V j).obj)))⟩⟩

instance : HasBinaryBiproducts (FreeIn 𝒜 S) := hasBinaryBiproducts_of_finite_biproducts _

abbrev Good := Formula (FreeIn 𝒜 S)

variable {S} in
abbrev FreeIn.twist {g : G} (h : ∀ a ∈ S, a + g ∈ S) : FreeIn 𝒜 S ⥤ FreeIn 𝒜 S :=
  (isIn 𝒜 S).lift ((isIn 𝒜 S).ι ⋙ Free.twist 𝒜 g) fun V i => h _ (V.2 i)

variable {𝒜 S}

abbrev FreeIn.val (𝔸 : Axes 𝒯 r) (M : GrMod 𝒜 (GrMod 𝒯 (ModuleCat.{0} R))) [IsFinite 𝔸 M] : FreeIn 𝒜 S ⥤ 𝔸.Mod R :=
  (isFin _).lift ((isIn 𝒜 S).ι ⋙ Free.val M ⋙ 𝔸.of R) fun V => FreeComplex₂.isFin_val 𝔸 M V.obj

example (𝔸 : Axes 𝒯 r) (M : GrMod 𝒜 (GrMod 𝒯 (ModuleCat.{0} R))) [IsFinite 𝔸 M] (s : Stability (𝔸.Mod R)) :
    PreservesFiniteLimits (Good.val (FreeIn.val (S := S) 𝔸 M) s) := inferInstance

end FormsAsCovers.Sheaf

import Gln.GaussianModel.Ramanujan.Variety.ZariskiCovering
import Gln.GaussianModel.Ramanujan.Variety.GradedModules

noncomputable section
namespace RamanujanBound.Variety
open Function CategoryTheory
variable {k : Type} [CommRing k] {X : Variety k} {B : Type*} [AddCommGroup B]

structure Mod.IsCoherentSupportedIn (V : X.Mod) (S : Set X.Point) : Prop where
  coherent : X.Coherent V
  supp : X.supp V ⊆ S

structure IsAdditive (S : Set X.Point) (l : X.Mod → B) : Prop where
  null {V : X.Mod} : X.Null V → l V = 0
  exact {U V W : X.Mod} (f : U ⟶ V) (g : V ⟶ W) : V.IsCoherentSupportedIn S → Injective f → Exact f g → Surjective g → l V = l U + l W

abbrev Point.sheaf (x : X.Point) : X.Mod := X.O.quot x.ideal

structure Mod.Over (V : X.Mod) (x : X.Point) : Prop where
  finite : Module.Finite X.A V
  kills : ∀ a ∈ x.ideal, ∀ v : V, a • v = 0

structure IsFamily (S : Set X.Point) (l : X.Point → X.Mod → B) : Prop where
  null {x} {V : X.Mod} : x ∈ S → V.Over x → X.Null V → l x V = 0
  exact {x} {U V W : X.Mod} (f : U ⟶ V) (g : V ⟶ W) : x ∈ S → V.Over x → Injective f → Exact f g → Surjective g → l x V = l x U + l x W
  spec {x y} {V : X.Mod} : x ∈ S → x ≤ y → V.Over y → l x V = l y V

end RamanujanBound.Variety

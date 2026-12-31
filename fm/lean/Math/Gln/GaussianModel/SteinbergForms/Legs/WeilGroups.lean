import Gln.GaussianModel.SteinbergForms.Legs.Defs
import Gln.GaussianModel.SteinbergRankThree.Labels.GroundFields
import Gln.GaussianModel.SteinbergRankThree.Shimura.WeilGroup.Main

noncomputable section
namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Motives Maass Filter
open SteinbergRankThree (Origin Weil)

variable (O : Origin) [Sheaves O.L] [Places O.L]

structure TrueCover where
  Z : Flow
  N : Cover O.codes.Θ Z
  W : Weil Z
  isTrue {F : Type} [Field F] [NumberField F] (i : F →+* Qbar) : (W.artin i).IsTrue N (RayClassTheory.primeDiv O.W i)

def trueCovers : Filter (TrueCover O) := (Maass.Legs.covers O.codes.Θ).comap fun C => ⟨C.Z, C.N⟩

instance : (trueCovers O).NeBot := comap_neBot fun _ h =>
  let ⟨N, m, W, t⟩ := (Eventually.and h (Weil.eventually_isTrue O.codes)).exists
  ⟨⟨N.1, N.2, W, fun i => t _ i⟩, m⟩

instance : CountableInterFilter (trueCovers O) := inferInstanceAs (CountableInterFilter (comap _ _))

variable {O}

theorem eventually_trueCovers {P : (Σ Z, Cover O.codes.Θ Z) → Prop} (h : ∀ᶠ N in Maass.Legs.covers O.codes.Θ, P N) : ∀ᶠ C in trueCovers O, P ⟨C.Z, C.N⟩ :=
  h.comap _

end SteinbergForms

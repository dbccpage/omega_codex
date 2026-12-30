import Gln.GaussianModel.Ramanujan.Variety.Grading

noncomputable section
namespace RamanujanBound.Variety
variable {k : Type} [CommRing k] {X : Variety k} (M : Type) {N P : Type} [AddCommGroup M] [Module X.A M] [AddCommGroup N] [Module X.A N]
  [AddCommGroup P] [Module X.A P]

abbrev Point.Ring (x : X.Point) : Type := Localization.AtPrime x.ideal
abbrev Point.Stalk (x : X.Point) : Type := LocalizedModule x.ideal.primeCompl M

variable {M} in
abbrev Point.stalkMap (x : X.Point) (f : M →ₗ[X.A] N) : x.Stalk M →ₗ[x.Ring] x.Stalk N := LocalizedModule.map _ f

variable (X) (S : Set X.Point)

section
variable {M}
def InjOn (f : M →ₗ[X.A] N) : Prop := ∀ x ∈ S, Function.Injective (x.stalkMap f)
def SurjOn (f : M →ₗ[X.A] N) : Prop := ∀ x ∈ S, Function.Surjective (x.stalkMap f)
def IsoOn (f : M →ₗ[X.A] N) : Prop := ∀ x ∈ S, Function.Bijective (x.stalkMap f)
def ExactOn (f : M →ₗ[X.A] N) (g : N →ₗ[X.A] P) : Prop := ∀ x ∈ S, Function.Exact (x.stalkMap f) (x.stalkMap g)
end

def FlatOn (M : Type) [AddCommGroup M] [Module X.A M] : Prop := ∀ x ∈ S, Module.Flat x.Ring (x.Stalk M)

def ProjDimLE (M : Type) [AddCommGroup M] [Module X.A M] (n : ℕ) : Prop :=
  ∀ x ∈ S, CategoryTheory.HasProjectiveDimensionLE (ModuleCat.of x.Ring (x.Stalk M)) n

structure Bundle : Prop where
  finite : Module.Finite X.A M
  flat : X.FlatOn .univ M

structure Perfect : Prop where
  finite : Module.Finite X.A M
  bounded : ∃ n, X.ProjDimLE .univ M n

def RegularSeq (s : List X.A) : Prop := ∀ x ∈ X.zeros (.ofList s), RingTheory.Sequence.IsWeaklyRegular (x.Stalk M) s

def ass : Set X.Point := {x | IsAssociatedPrime x.ideal M}

end RamanujanBound.Variety

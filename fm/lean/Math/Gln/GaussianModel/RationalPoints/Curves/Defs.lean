import Gln.GaussianModel.RationalPoints.Curves.IrreducibleRepresentations
import Gln.GaussianModel.RationalPoints.Curves.Basic

namespace GaussianFoundations
open Galois Points
variable {L : Lin} {Z : Flow}

def Zeros.Spectrum.Orders [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} (S : Zeros.Spectrum Z) (N : Integers.Cover Θ Z) : Prop :=
  ∀ (π : Irrep Z) (m : ℕ), HasOrder N π m ↔ S.m π.unitaryFactor₂.char π.t = m

def Class.SolvesCocycles [Sited L] (P : Class L) : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (c : Label L G) (S g), c.In P → c.IsCocycle S g → ∃ u : Label L G, u.In P ∧ u.Solves c S g

end GaussianFoundations

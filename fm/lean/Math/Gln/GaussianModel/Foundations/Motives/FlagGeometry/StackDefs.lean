import Gln.GaussianModel.Foundations.Motives.FlagGeometry.Defs

noncomputable section
namespace GaussianFoundations.Flag
variable {α I : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [CompleteSpace α]

def stack (z y : Flag α) : α := (y + z) 0

def directSum (Q X : I → α) : α := lub fun i => X i ⊓ Q i

structure IndependentSpectators (L : Lin) [World L] (S : Set Site) (I : Type*) where
  gauss : L.SubspaceFlag
  part : I → L.Sub Unit
  sites : Set Site
  law_gauss : gauss.law = ProbabilityTheory.gaussianReal 0 1
  neutral_gauss (t) : Neutral (gauss t)
  neutral_part (i) : Neutral (part i)
  part_ne_bot (i) : part i ≠ ⊥
  supIndep (s : Finset I) : s.SupIndep part
  countable : (S ∪ sites).Countable
  disjoint : Disjoint S sites
  on_gauss (t) : On sites (gauss t)
  on_part (i) : On (S ∪ sites)ᶜ (part i)

def IndependentSpectators.sum {L : Lin} [World L] {S : Set Site} (K : IndependentSpectators L S I) (y : I → L.SubspaceFlag) : L.Sub Unit := directSum K.part fun i => stack K.gauss (y i)

end GaussianFoundations.Flag

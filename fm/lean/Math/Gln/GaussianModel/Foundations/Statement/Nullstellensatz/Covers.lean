import Gln.GaussianModel.Foundations.Statement.Nullstellensatz.EliminationOfImaginaries
import Gln.GaussianModel.Foundations.Statement.Nullstellensatz.ClosedSystems
import Gln.GaussianModel.Foundations.Statement.FieldOfIntegers

noncomputable section
namespace GaussianFoundations.Nullstellensatz
open Galois Integers Equiv

def IsCover {L : Lin} [World L] (Θ : Integers.Theta L) (F : SubField L) : Prop := ∃ (Z : Flow) (N : Cover Θ Z), Z.Lie ∧ N.field = F

def ApproximateCocycleNearCover : Prop := ∀ (G : Type) [Group G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G],
  NoSmallSubgroups G → ∀ ε > 0, ∃ δ > 0, ∀ (L : Lin) [World L] [Sheaves L] [Places L] [Integers.Large L] (Θ : Integers.Theta L)
    (c : Rough Θ.field.lin G) (S g), c.IsCocycle δ S g → ∃ (c' : Label Θ.field.lin G) (S' : Set Site) (g' : Perm Site) (u : Label L G),
      (∀ s ∈ S, s ∈ S' ∧ g s = g' s) ∧ c'.IsCocycle S' g' ∧ Within ε c c' ∧
      u.Solves (c'.image Θ.field.incl.toEmb) S' g' ∧ IsCover Θ (Θ.field ⊔ u.field)

def ClosedSystemsOverFieldOfIntegers : Prop := ∀ (L : Lin) [World L] [Sheaves L] [Places L] [Integers.Large L] (Θ : Integers.Theta L) (s : ClosedSystem Θ.field.lin),
  ((∃ (E : Extension Θ.field.lin) (ρ : _), s.Solves E.j ρ) ∨
    ∃ (c : SitedFieldEmbedding (constants L).lin Θ.field.lin) (N : Type) (l : Filter N) (_ : l.NeBot) (E C ρ : _),
      Θ.field.incl.comp c = (constants L).incl ∧ s.Approximate c l E C ρ) →
  ∃ (F : SubField L) (i : SitedFieldEmbedding Θ.field.lin F.lin) (E : Extension F.lin) (ρ : RankOneConstantFlag E.Ω), let B := Family.steps fun _ : Unit => ρ
    F = sSup {F | IsCover Θ F} ∧ F.incl.comp i = Θ.field.incl ∧ s.Solves (E.j.comp i) ρ ∧ Flat (E.j.comp i) B ∧ HasNoNewConstants (E.j.comp i) ∧
    ∀ D, IsCompactInvariant (typeOver (E.j.comp i) B) D → ∀ (E' : Extension F.lin) (B' B''),
      typeOver E'.j B' = typeOver E.j B → typeOver E'.j B'' = typeOver E.j B → onPair D (E'.j.comp i) B' B'' = 0

def CoversExample : Prop := ∃ (L : Lin) (_ : World L) (_ : Sheaves L) (_ : Places L) (_ : Integers.Large L) (Θ : Integers.Theta L),
  (∃ (G : Type) (_ : Group G) (_ : MetricSpace G) (_ : IsTopologicalGroup G) (_ : CompactSpace G) (_ : MeasurableSpace G) (_ : BorelSpace G)
    (c' : Label Θ.field.lin G) (u : Label L G) (S g : _), NoSmallSubgroups G ∧ u.Solves (c'.image Θ.field.incl.toEmb) S g ∧
      ¬u.In Θ.field.toClass ∧ ∀ δ > 0, ∃ c : Rough Θ.field.lin G, c.IsCocycle δ S g ∧ Within δ c c') ∧
  ∃ (s : ClosedSystem Θ.field.lin) (c : SitedFieldEmbedding (constants L).lin Θ.field.lin) (E C ρ : _),
    (∃ (E : Extension Θ.field.lin) (ρ : _), s.Solves E.j ρ) ∧ (∀ ρ, ¬s.Solves (.id _) ρ) ∧
    Θ.field.incl.comp c = (constants L).incl ∧ s.Approximate c (.atTop : Filter ℕ) E C ρ

end GaussianFoundations.Nullstellensatz

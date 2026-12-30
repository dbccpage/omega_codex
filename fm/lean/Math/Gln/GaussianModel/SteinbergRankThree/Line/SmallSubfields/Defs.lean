import Gln.GaussianModel.Foundations.Integers.Basic
import Gln.GaussianModel.MaassForms.RichFields.UltraproductSubfields
import Gln.GaussianModel.MaassForms.RichFields.Subfield

noncomputable section
namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass

variable {L K : Lin} {Z : GaussianFoundations.Flow}

variable (L) in
abbrev RankTest := Σ m n : ℕ, Mat (Fin m) (Fin n) × L.Sub (Fin m)

def KeepsRanks [Ranked L] [Ranked K] (x : ∀ {ι : Type} [Finite ι], L.Sub ι → K.Sub ι) (s : Set (RankTest L)) : Prop :=
  ∀ t ∈ s, rk (t.2.2.2.map t.2.2.1) ≤ rk ((x t.2.2.2).map t.2.2.1)

variable [World L] {Θ : Integers.Theta L}

@[ext] structure SmallField (N : Cover Θ Z) where
  field : SubField L
  le : field ≤ N.field
  act_mem {ι : Type} [Finite ι] (z) {X : L.Sub ι} : field X → field (N.act z X)
  packings : (field ⊓ constants L).HasPackings
  swaps : (field ⊓ constants L).Swaps field
  small : ∃ s : Set (Σ n, L.Sub (Fin n)), s.Countable ∧ (∀ X ∈ s, ∃ S : Finset Site, On S X.2) ∧ field = ⨆ X ∈ s, .single X.2

namespace SmallField
variable {N : Cover Θ Z} (F : SmallField N)

instance : PartialOrder (SmallField N) := .lift field fun _ _ => SmallField.ext

theorem rich : F.field.Rich :=
  ⟨fun ι _ _ => (F.packings ι).imp fun _ h => ⟨h.1, h.2.1⟩, fun g R c f _ _ _ m ε e => (F.swaps g R c f m ε e).imp fun _ h => ⟨h.1.1, h.2⟩⟩

end SmallField
end SteinbergRankThree

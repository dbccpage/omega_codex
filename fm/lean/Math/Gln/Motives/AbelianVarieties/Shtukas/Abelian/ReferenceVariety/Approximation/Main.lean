import Gln.Motives.AbelianVarieties.Shtukas.Abelian.ReferenceVariety.Approximation.Assembly
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.ReferenceVariety.Approximation.Discriminants
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.ReferenceVariety.Approximation.EmptyFibre
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.ReferenceVariety.Approximation.Family
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.ReferenceVariety.Approximation.HilbertIrreducibility

namespace ShtukaTheory.Abelian.Reference
open Approx

theorem approximation : Approximation := approximation_of (hilbert_of emptyFibre) fun _ I _ prime => by
  have := isPrime_of_map prime
  obtain ⟨e, h, int, lift⟩ := exists_family I prime
  obtain ⟨D, disc⟩ := exists_discriminants I h int
  exact ⟨e, h, D, int, disc, lift⟩

end ShtukaTheory.Abelian.Reference

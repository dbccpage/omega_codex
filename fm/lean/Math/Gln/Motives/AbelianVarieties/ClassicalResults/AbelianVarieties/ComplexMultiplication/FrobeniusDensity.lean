import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.ComplexMultiplication.Defs
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Prime
import Gln.Motives.AbelianVarieties.Shtukas.Galois.Main
import Gln.Motives.AbelianVarieties.Shtukas.Galois.SmallPrimesSpan

set_option autoImplicit false

namespace AbelianMotives.ClassicalResults₂.ComplexMultiplication
open ShtukaTheory.Galois

theorem aDense : ADense := fun H σ n o => by
  obtain ⟨C, -, k⟩ := exists_frob_coset
  obtain ⟨S, u⟩ := exists_unram o
  obtain ⟨τ, ⟨v, w, f⟩, m⟩ := k H S _ o u (le_max_left _ (n : ℝ)) σ
  exact ⟨v.p, v.abs, τ, v.isPrimeOver f.1, Nat.cast_le.1 (max_le_iff.1 (mem_window.1 w).2.2.1).2, f.toAbs, m⟩

end AbelianMotives.ClassicalResults₂.ComplexMultiplication

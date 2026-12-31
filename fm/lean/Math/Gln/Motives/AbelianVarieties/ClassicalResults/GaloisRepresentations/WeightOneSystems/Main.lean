import Gln.Motives.AbelianVarieties.ClassicalResults.GaloisRepresentations.WeightOneSystems.DualTateModule
import Gln.Motives.AbelianVarieties.ClassicalResults.GaloisRepresentations.WeightOneSystems.EulerPolynomials
import Gln.Motives.AbelianVarieties.ClassicalResults.GaloisRepresentations.WeightOneSystems.CompletedLFunction
import Gln.Motives.AbelianVarieties.ClassicalResults.GaloisRepresentations.WeightOneSystems.WeilDeligneParameters
import Gln.Motives.AbelianVarieties.ClassicalResults.GaloisRepresentations.WeightOneSystems.ArtinExponent
import Gln.Motives.AbelianVarieties.ClassicalResults.GaloisRepresentations.WeightOneSystems.ArtinExponentConjugation
import Gln.Motives.AbelianVarieties.ClassicalResults.GaloisRepresentations.WeightOneSystems.HodgeTateTrichotomy
import Gln.Motives.AbelianVarieties.ClassicalResults.GaloisRepresentations.WeightOneSystems.WeilDeligneReading
import Gln.Results.Clauses.AbelianVarieties.Modularity.Main

set_option autoImplicit false

namespace AbelianMotives.ClassicalResults₂.WeightOneSystems

open MainClauses.AbelianCuspForms in
theorem result : MainClauses.ArithmeticGeometry.Words ∧ Result ∧ (Faltings → EveryPlace ∧ (TheoremB 2 → ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k], FontaineMazurWeightsZeroOne k)) :=
  have S : Join.Steps := ⟨l_poly, l_local, l_exponent, l_conjugate, l_three, l_analytic, l_over, l_galois⟩
  have p := premisesFromTree (tree_of fromFermatFiles)
  have hC := p.2.2.1
  have lat := MainClauses.ArithmeticGeometry.AbelianModularity.lattice p.1 hC
  have r := MainClauses.ArithmeticGeometry.AbelianModularity.result
  have main : Result := ⟨fun hP => Join.everyPlace S r.2.1 hP (constituent lat (division hC) (centre_field (division hC) lat end_free) end_free
    (faltings hP coordinates extend_semisimple commutant_extend) (isotypic eigenspaces (matrix_units eigenspaces tensor_simple)) induced),
    fun T k _ => Join.corollary5 S (r.2.1.correspondence T k)⟩
  ⟨r.1, main, fun hF => ⟨main.1 (r.2.2 hF).1, fun hB => main.2 ((r.2.2 hF).2 hB)⟩⟩

end AbelianMotives.ClassicalResults₂.WeightOneSystems

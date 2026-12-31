import Gln.Results.Clauses.AbelianVarieties.Modularity.MatchingPairs
import Gln.Results.Clauses.AbelianVarieties.Modularity.WeilPolynomialFamily
import Gln.Results.Clauses.AbelianVarieties.Modularity.FromWeilPolynomials
import Gln.Results.Clauses.AbelianVarieties.Modularity.HomologyLattice
import Gln.Results.Clauses.AbelianVarieties.Modularity.LFunctionProduct
import Gln.Results.Clauses.AbelianVarieties.Modularity.GaloisForm
import Gln.Results.Clauses.EllipticCurves.Modularity.Main
import Gln.Results.Clauses.Statements.Definitions.ChosenObjects

set_option autoImplicit false

namespace MainClauses.ArithmeticGeometry.AbelianModularity

open MainClauses.AbelianCuspForms in
theorem result : Words ∧ Result ∧ (Faltings → CitedAbelianVarietyFacts ∧ (TheoremB 2 → CorrespondenceAllNumberFields)) :=
  have p := premisesFromTree (tree_of fromFermatFiles)
  have hC := p.2.2.1
  have lat := AbelianModularity.lattice p.1 hC
  have cen := centre_field (division hC) lat end_free
  have ind := index lat (division hC) cen end_free (square tensor_simple)
  have one := constituent_unique induced schur
  have fal (hP : CitedAbelianVarietyFacts) := faltings hP coordinates extend_semisimple commutant_extend
  have con (hP : CitedAbelianVarietyFacts) := constituent lat (division hC) cen end_free (fal hP) (isotypic eigenspaces (matrix_units eigenspaces tensor_simple)) induced
  have pow (hP : CitedAbelianVarietyFacts) := power_traces p.2.1 coordinates lat induced cen eigenspaces ind (con hP) one
  have sys (hP : CitedAbelianVarietyFacts) := system (compatible (pow hP) (power_sums MainClauses.IntegralRep.trace_pow) ind (con hP) one) (pow hP) ind (con hP)
    MainClauses.IntegralRep.places MainClauses.IntegralRep.frobenius
  have hom (hP : CitedAbelianVarietyFacts) := hom_tate (fal hP) product induced lat
  have dis (hP : CitedAbelianVarietyFacts) := distinct (hom hP) induced (fal hP)
  have move := transport_constituent hC induced lat
  have pairs := pairs_of one schur st_system fun k _ P => (ind k P).1
  ⟨words, ⟨⟨fun k _ => Etale.nonempty_equiv k, fun ℓ _ => Etale.nonempty_ringEquiv ℓ⟩, forms, fun k _ => nonempty_of Elliptic.result.1 k, pairs,
    st_modularity st_system lat p.2.1, fun hP => st_semisimple lat (fal hP),
    fun hP k _ P => ⟨(ind k P).2.1.exists, (@automorphic_of k _ st_system (sys hP) MainClauses.AbelianCuspForms.pure P (ind k P).1).imp fun _ h =>
      ⟨h, h.isogenous one schur (transport move) (isogeny hC (hom hP) (transport_pair hC lat) move (dis hP) (fal hP) induced)⟩⟩,
    fun hP => st_product pairs lat cen (con hP) (dis hP), fun T k _ => correspondence_of one schur pairs T k,
    fun T k _ => st_galoisForm st_system st_weil st_members k (correspondence_of one schur pairs T k)⟩,
    fun hF => ⟨published_of_homology_faltings p.1 hF, Collection.Top.abelianVarieties hF⟩⟩

end MainClauses.ArithmeticGeometry.AbelianModularity

import Gln.Results.Clauses.GaloisRepresentations.ArtinFormalism.RestrictionInduction
import Gln.Results.Clauses.GaloisRepresentations.ArtinFormalism.CentralCharacters
import Gln.Results.Clauses.GaloisRepresentations.ArtinFormalism.FiniteImage
import Gln.Results.Clauses.GaloisRepresentations.ArtinFormalism.EulerFactors
import Gln.Results.Clauses.AutomorphicForms.Functoriality.Main

set_option autoImplicit false

namespace MainClauses.ArithmeticGeometry.Formal

theorem inputs : Inputs := ⟨s_finite, fun k _ ℓ n _ σ τ _ near alg m =>
  have near' := near.mono fun _ e => (congrArg (inverseTranspose _ n) e).trans (map_one _)
  DualFunctionalEquation.st_geometric k ℓ n (dual τ) (Dict.isGeometric_of_matches (r := ⟨dual τ, continuous_of_near near'⟩) (j := σ) (semisimple (τ := dual τ) near') alg m)⟩

theorem pairs : ForPairs Pair := fun k _ n ρ A c => pair (s_euler artin_correspondence_holds k n ρ A c) c

theorem result : Result :=
  have X := exactOperations.2
  have L := exactLifts.2
  have W := words.2.2.1.2.2.2.2.2.2.1
  have O := operations inputs X L.2.2.2.2.2.2.2
  have D := determinant inputs W X.2.2.1 O
  ⟨words, X.2.1, L.2.2.2.1, X.2.2.2.1, ArtinSatoTate.sanFrob, existence inputs W D, pairs, O, restriction inputs X,
    induction inputs X pairs O transfers_holds.2.2.2.2.1 transfers_formal, D, adic_main inputs, Etale.nonempty_ringEquiv⟩

end MainClauses.ArithmeticGeometry.Formal

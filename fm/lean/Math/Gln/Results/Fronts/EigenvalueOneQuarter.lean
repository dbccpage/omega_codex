import Gln.GaussianModel.FiniteCovers.Statement.GaloisEigenvalues
import Gln.GaussianModel.FiniteCovers.Statement.AlgebraicCuspForms
import Gln.GaussianModel.FiniteCovers.Statement.UnramifiedPrimes
import Gln.GaussianModel.FiniteCovers.Statement.ClassicalModularForms
import Gln.GaussianModel.FiniteCovers.MainTheoremPart01
import Gln.GaussianModel.FiniteCovers.MainTheoremPart02
import Gln.GaussianModel.FiniteCovers.MainTheoremPart03
import Gln.GaussianModel.FiniteCovers.MainTheoremPart04

set_option autoImplicit false

namespace Collection.EigenvalueOneQuarter

theorem maass_forms : _root_.FiniteCoverTheory.Statement.MaassForms := _root_.FiniteCoverTheory.Main.maass_forms

theorem frobenius_exists : _root_.FiniteCoverTheory.Statement.FrobeniusExists := _root_.FiniteCoverTheory.Main.frobenius_exists

theorem artin_at_every_prime : _root_.FiniteCoverTheory.Statement.ArtinAtEveryPrime := _root_.FiniteCoverTheory.Main.artin_at_every_prime

theorem finite_at_every_prime : _root_.FiniteCoverTheory.Statement.FiniteAtEveryPrime := _root_.FiniteCoverTheory.Main.finite_at_every_prime

theorem weil_numbers : _root_.FiniteCoverTheory.Statement.WeilNumbers := _root_.FiniteCoverTheory.Main.weil_numbers

theorem galois_representations : _root_.FiniteCoverTheory.Statement.GaloisRepresentations := _root_.FiniteCoverTheory.Main.galois_representations

end Collection.EigenvalueOneQuarter

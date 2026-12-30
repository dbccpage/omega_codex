import Gln.Results.AllFields.ClassicalForms.PeriodicMeans
import Gln.Results.AllFields.ClassicalForms.CasimirTranslations
import Gln.Results.AllFields.ClassicalForms.Slices
import Gln.Results.AllFields.ClassicalForms.ExtensionByZero
import Gln.Results.AllFields.ClassicalForms.Spectrum
import Gln.Results.AllFields.ClassicalForms.FiniteDimension
import Gln.Results.AllFields.ClassicalForms.CuspidalVectors
import Gln.Results.AllFields.EigenvalueQuarter.GaloisArtinRepresentations
import Gln.Results.AllFields.ArchimedeanWeights.ComplexConjugationSigns
import Gln.Results.AllFields.ArchimedeanWeights.WeightParity
import Gln.Results.AllFields.EigenvalueQuarter.Dihedral
import Gln.Results.AllFields.MaassForms.FormsOnGroup
import Gln.Results.AllFields.MaassForms.CasimirCoordinates
import Gln.Results.AllFields.AdelicFamilies.FormsToFamilies
import Gln.Results.AllFields.AdelicFamilies.CentralCharacter
import Gln.Results.AllFields.MaassForms.OverRationals
import Gln.Results.AllFields.ClassicalForms.Eigenforms
import Gln.Results.AllFields.ArchimedeanWeights.MultiplicityOne
import Gln.Results.AllFields.EigenvalueQuarter.LevelConductor

set_option autoImplicit false

namespace MainClauses.ArithmeticGeometry.Congruence

theorem result : SelbergBoundClassicalForms ∧ EigenvalueOneQuarterClassicalForms ∧ Conductor :=
  have b := s_basic
  have s := s_slices s_mean b
  have e := s_extend s_mean b s
  have p := s_spectral b
  have v := s_vectors b p
  have o := s_bounds b p
  have w := s_weights b p o
  have g := s_geometry s_mean b
  have c := s_casimir b g
  have r := s_group s_mean b g c
  have C := s_cosets b s g r s_dihedral
  have a := adelisation_of_steps b s g r s_dihedral C
  have t := s_operators b g C
  have S := s_selberg b s e p o
  have Y := s_hyperbolic b e p w g c r S
  have H := s_hecke b s p (s_dimension b) v o g C a t
  have Q := s_quarter b p v o w (s_types b p) s_galois (s_signs b p) s_dihedral g C a t H
  ⟨⟨fun F _ _ => ⟨S F, Y F, H F, fun k => ((Q F).nonempty.1 k).imp fun _ h => h.imp fun _ h => ⟨_, h⟩⟩, s_rational s_mean Y⟩,
    ⟨fun F _ _ => ⟨Q F, frobeniusClasses_criterion b p v o s_galois (s_signs b p) s_dihedral F, Y F, H F⟩, s_rational s_mean Y⟩,
    conductor b p v o w (s_types b p) s_galois (s_signs b p) s_dihedral g C a (s_line b p)⟩

end MainClauses.ArithmeticGeometry.Congruence

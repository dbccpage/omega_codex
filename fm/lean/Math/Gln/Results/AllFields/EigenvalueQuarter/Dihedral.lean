import Gln.Results.AllFields.ClassicalForms.Steps
import Gln.Results.AllFields.EigenvalueQuarter.DihedralSigns
import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Assembly

set_option autoImplicit false

open MainClauses.ArithmeticGeometry.Congruence Dihedral in
theorem MainClauses.ArithmeticGeometry.Congruence.s_dihedral : St_dihedral := fun F _ _ => by
  have : Infinite (RamanujanSelberg.Pl F) := (GeneralLinearForms.Main.Top.numberFieldPlaces_residueCard_holds F).2.1
  obtain ⟨P, Q, ne⟩ := exists_pair_ne (RamanujanSelberg.Pl F)
  exact ⟨signed ne, conjugation, signs⟩

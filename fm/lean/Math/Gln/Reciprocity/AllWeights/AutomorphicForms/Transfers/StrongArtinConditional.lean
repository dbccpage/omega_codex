import Gln.Functoriality.ClassesOfFields.Main
import Gln.ArtinConjecture.AllFields.EveryField.Statement

theorem ReciprocityAllWeights.forall_numberField_of_strongArtin (h : ArtinAllFields.EF.Head) : ArtinSoluble.H.FunctorialityForClass fun _ _ => True :=
  ArtinSoluble.H.all_of fun a ε r L F K _ _ _ _ _ => (h a ε r L F).2 K

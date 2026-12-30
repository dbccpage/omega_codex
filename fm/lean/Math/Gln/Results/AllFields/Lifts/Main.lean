import Gln.Results.AllFields.Lifts.Normal
import Gln.Results.AllFields.Lifts.Lift
import Gln.Results.AllFields.Lifts.InfinitePlaces
import Gln.Results.AllFields.Lifts.AlongModels
import Gln.Results.AllFields.Lifts.Operations
import Gln.Results.AllFields.Lifts.Asai
import Gln.Results.AllFields.Lifts.GaloisReciprocity
import Gln.Results.AllFields.Lifts.Squares
import Gln.Results.AllFields.Lifts.Charts
import Gln.Results.AllFields.Lifts.LGroupRepresentations
import Gln.Results.AllFields.Lifts.GaloisHomomorphisms
import Gln.Results.AllFields.Lifts.BuzzardGee
import Gln.Results.AllFields.Lifts.FinitePlaces
import Gln.Results.AllFields.Lifts.Satake
import Gln.Results.AllFields.Lifts.FromLGroup

set_option autoImplicit false

theorem SectionsAndComplements.Close.FunctorialLifts.result : SectionsAndComplements.Close.FunctorialLifts.Result :=
  have m := a_models st_lift
  have o := a_operations m
  have l := a_lifts m
  have r := a_representations st_chart
  have c := a_charts st_chart (st_fin st_normal st_chart) (st_inf st_normal)
  have L := a_liftsL l st_chart (st_fin st_normal st_chart) (st_inf st_normal)
  glue m o l (a_squares m o l) (a_asai m o st_chart st_chartOn r c L) (a_galois m o l) r L c (a_buzzardGee m st_chart c (st_satake (st_attached m))) st_chart

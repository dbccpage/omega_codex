import Gln.Results.AllFields.WeilFormLifts.ArtinMapTransport
import Gln.Results.AllFields.WeilFormLifts.Charts
import Gln.Results.AllFields.WeilFormLifts.TateMapsFinite
import Gln.Results.AllFields.WeilFormLifts.WeilGroupPlaces
import Gln.Results.AllFields.WeilFormLifts.InfinitePlaces
import Gln.Results.AllFields.WeilFormLifts.Algebraicity
import Gln.Results.AllFields.WeilFormLifts.Representations
import Gln.Results.AllFields.WeilFormLifts.CompactPullback
import Gln.Results.AllFields.WeilFormLifts.FinitePlaces
import Gln.Results.AllFields.WeilFormLifts.LiftsFromChartsKey
import Gln.Results.AllFields.WeilFormLifts.Function
import Gln.Results.AllFields.WeilFormLifts.GaloisSide
import Gln.Results.AllFields.WeilFormLifts.Global

set_option autoImplicit false

namespace SectionsAndComplements.Close.Gr

theorem places : A_places := a_places s_move (s_chart s_move) (s_finMap s_move) (s_infMap s_move)

theorem result : Result :=
  have c := s_chart s_move
  have r := a_representations c s_alg places
  have u := s_pull c s_alg places
  have k := s_key places u (s_fin c (s_finMap s_move) u s_alg) (s_inf c (s_infMap s_move) u)
  glue WeilForm.inputs.more.free.weil.existence nonempty_J s_tied c places r
    (a_lifts places c s_alg k (s_function places r c u k) (s_galois places s_alg)) (a_charts c k) a_poles (a_global places r c u k)

end SectionsAndComplements.Close.Gr

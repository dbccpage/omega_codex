import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.SheafSequences.StripBound
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.Factors.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.SequenceAndBoundaryBounds
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.FactorSteps.BothFactors

namespace FormsAsCovers.Summit.Main
open Grand Grand.Limit FormsAsCovers.Graph FormsAsCovers.Close Filter Topology Fibres Choices

variable (G : Given)

theorem steps : Far.WingBlurStep.HasSteps G := Far.WingBlurStep.hasSteps G

theorem strips : Joint.EventuallyOnAllWings G fun _ _ _ _ _ _ w => Far.Long.HasStrips w := Far.Long.strips G

theorem farBound : Joint.EventuallyOnAllWings G fun _ _ _ _ _ _ w => Joint.HasFarBound w :=
  Far.Long.eventuallyOnAllWings_hasFarBound (Eventually.mono (Far.Short.points G) fun _ h _ =>
    ⟨fun a => let ⟨x, y, z⟩ := (h.1 a).2; Far.Long.hasInfinite x y z, fun a => let ⟨x, y, z⟩ := (h.2 a).2; Far.Long.hasInfinite x y z⟩)
      ((steps G).hasBlurs (Far.Short.five G)) (strips G)

theorem torsionBound : Joint.EventuallyOnAllWings G fun _ _ _ _ _ _ w => Joint.HasTorsionBound w := Far.Short.torsion G

theorem deep : ∀ᶠ C : Choices G in choices G, ∀ [C.HasGrids], (∀ a, (C.oneFactorWithLines a).IsDeep C.bandData) ∧ ∀ a, (C.wings a).IsDeep C.bandData :=
  Joint.isDeep (farBound G) (torsionBound G)

end FormsAsCovers.Summit.Main

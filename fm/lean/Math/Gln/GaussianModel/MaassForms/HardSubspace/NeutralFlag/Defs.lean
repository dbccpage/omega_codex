import Gln.GaussianModel.MaassForms.AdicConstants.OneNumberField.AdmissibleOperators
import Gln.GaussianModel.Foundations.ChargedBits.InitialAction
import Gln.GaussianModel.MaassForms.HardSubspace.CompatibleFlags
import Gln.GaussianModel.MaassForms.HardSubspace.Volume.Defs

namespace Maass.HardSubspace₂
open GaussianFoundations Maass.First
variable (K : Type) [Field K] [NumberField K]

structure Heights (L : Lin) [Ranked L] [Degrees L] extends PrimeDivisors L (Spot K), Kernels K (AddMonoid.End L.M) where
  act_morphism {I k D} : Good I k → First.Small (fun n => .of (k n)) D → IsMorphism (act k) (Finsupp.linearCombination ℝ div D)

variable {K} in
structure Heights.Const {L : Lin} [Ranked L] [Degrees L] (H : Heights K L) {ι : Type} [Finite ι] (X : L.Sub ι) : Prop where
  bdl : Bdl X
  ht_eq : ht X = 0
  keeps {I k} : Good I k → ∀ x ∈ X, (fun i => H.act k (x i)) ∈ X

def FirstFlag {ι : Type} [Fintype ι] (T : Letters ι) (D : ℝ) : Prop :=
  ∃ (L : Lin) (_ : Ranked L) (_ : Complete L) (_ : Degrees L) (H : Heights K L) (y : GaussianFoundations.Flag (L.Sub ι)), (∀ t, H.Const (y t)) ∧ IsFar T D y

class HasViews : Prop where
  out (K ι : Type) [Field K] [NumberField K] [Fintype ι] [DecidableEq ι] [Nonempty ι] (T : Letters ι) (D : ℝ) : T.Spans → 0 < D →
    (∀ (A P : Type) [Ring A] [Fintype P] (Φ : GaussianFoundations.Cost.Coeffs K A) (v : P → AbsoluteValue K ℝ), Φ.Covers v → Nonempty (Volumes Φ T v D)) →
    FirstFlag K T D

end Maass.HardSubspace₂

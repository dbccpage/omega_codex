import Gln.GaussianModel.Foundations.ChargedBits.SitePermutations
import Gln.GaussianModel.MaassForms.HardSubspace.NeutralFlag.Defs

namespace Maass.HardSubspace₂
open GaussianFoundations GaussianFoundations.TestsBoundedBy Maass.First
variable {K ι : Type} [Field K] [NumberField K] [Fintype ι] {L : Lin} [Ranked L] [Degrees L]

structure Copies (H : Heights K L) (T : Letters ι) (D : ℝ) where
  z : Site → GaussianFoundations.Flag (L.Sub ι)
  const (s t) : H.Const (z s t)
  bounded : ∃ B, ∀ s, z s (-B) = ⊤ ∧ z s B = ⊥
  obeys (s) : Obeys T (z s)
  mean (s) : (z s).mean = 0
  norm (s) : D * Fintype.card ι ≤ ‖z s‖ ^ 2
  semistable (s) (Y : L.Sub Unit) : (z s).meanOn (.inter fun i => Y.comap (.pull fun _ => i)) ≤ 0
  orthogonal {s s'} (t) : s ≠ s' → ((z s).map (repeats ι)).meanOn ((z s' t).left ι) = 0
  θ : finitary →* AddMonoid.End L.M
  θ_morphism (σ) : IsMorphism (θ σ) 0
  θ_act (σ) {I k} : Good I k → Commute (θ σ) (H.act k)
  θ_z (σ s t) : ∀ x ∈ z s t, (fun i => θ σ (x i)) ∈ z (σ.1 s) t

class HasOrthogonal : Prop where
  out (K ι : Type) [Field K] [NumberField K] [Fintype ι] [DecidableEq ι] [Nonempty ι] (T : Letters ι) (D : ℝ) : T.Spans → 0 < D →
    (∀ N > 0, FirstFlag K (T.power N) (D * N)) →
    ∃ (L : Lin) (_ : Ranked L) (_ : Complete L) (_ : Degrees L) (H : Heights K L), Nonempty (Copies H T (D / 100))

end Maass.HardSubspace₂

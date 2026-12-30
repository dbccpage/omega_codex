import Gln.ZilberPink.ShimuraEffective.GaloisOrbits.Statement
import Gln.ZilberPink.ShimuraEffective.LevelSystem

set_option autoImplicit false
noncomputable section
namespace ShimuraEffective.G
open ShimuraZilberPink

def MumfordTateSizeBound : Prop := ∀ (D : LieLatticeDatum) R, Big R → Small D.L R → ∀ U y X, D.Adm U y → D.md U y ≤ D.sd y → GaloisOrbits.Spn U X →
  GaloisOrbits.Spn (D.mt y) ((X + 2) ^ A 9 R)
def GraphDenominatorBound : Prop := GaloisOrbits.OnP fun D D' E e => ∀ R, Big R → E.n ≤ R → ∀ (G : RationalSubspace₃ E.n) (X : ℕ), GaloisOrbits.Spn G X → (∀ b, GaloisOrbits.pr e 0 b ∈ G → b = 0) →
  ∃ N : ℕ, 0 < N ∧ N ≤ (X + 2) ^ A 9 R ∧ ∀ (a : CoordVector D.n ℤ) (b : CoordVector D'.n ℚ), GaloisOrbits.pr e (cz a) b ∈ G → ∃ t, (N : ℚ) • b = cz t
def ModelBasePointChange : Prop := ∀ n (L : LieLat n), ∀ J ∈ pts L, ∀ J' ∈ dom L J, ∀ M R r (θ' : Fin r → Fr L J' → ℂ) ζ k,
  Model L J' θ' M R ζ → Orbits L J' θ' M ζ k → ∃ θ : Fin r → Fr L J → ℂ, Model L J θ M R ζ ∧ Orbits L J θ M ζ k
def GaloisBoundOfLemmas : Prop := ShimuraEffective.F.SpecAtLevel → ShimuraEffective.F.EffectiveLevelFrame → MumfordTateSizeBound → GraphDenominatorBound → ModelBasePointChange → ∀ F, LevelSystemHypotheses F → MDL F → Galois

end ShimuraEffective.G

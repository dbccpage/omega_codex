import Gln.GaussianModel.RankTwo.Square.Defs

namespace RankTwoForms.Square
open GaussianFoundations GaussianFoundations.Integers Real
variable {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L}

class OneOrbit (Q : Square Θ) [Q.Crossings] : Prop where
  same {p v v'} : 0 < Q.unit (p, v) → 0 < Q.unit (p, v') → ∃ s : Posn, ∀ {ι : Type} [Finite ι] {X Y : L.Sub ι} (θ), Θ.field X → Θ.field Y →
    Q.reductionRankModulo (p, v') θ X Y = Q.reductionRankModulo (p, v) (exp s.1 * θ) (Θ.tr s X) (Θ.tr s Y)
  periodic {x : PrimePlace L} {ι : Type} [Finite ι] {X Y : L.Sub ι} (θ) : 0 < Q.unit x → Θ.field X → Θ.field Y →
    Function.Periodic (fun s : Posn => Q.reductionRankModulo x (exp s.1 * θ) (Θ.tr s X) (Θ.tr s Y)) x.1.frob
  period {x : PrimePlace L} : 0 < Q.unit x → posFlow.of x.1.frob ∈ Θ.cover.act.periods x.2
  moved : ∀ᶠ p in Filter.cofinite, ∀ v, 0 < Q.unit (p, v) → ∃ t, ∀ z ∈ Θ.cover.act.periods v, posFlow.pos z ≠ t

end RankTwoForms.Square

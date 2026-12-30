import Gln.GaussianModel.RankTwo.Square.Defs
import Gln.GaussianModel.RankTwo.GenericSurface.GenericValues
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Defs

noncomputable section
namespace RankTwoForms.Points.Levels
open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Places Maass Lattices Planes Lin.Sub MeasureTheory Real
open Maass.Adic (Scalars)
open Maass.Reduction.ValuationRanks.Valuations (Numbers)

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {ι κ : Type} [Finite ι] [Finite κ]

def scaledGraph {V : L.Div} (n : Numbers V) (d : κ → ℝ) (f : Mat ι κ) (X : L.Sub ι) : L.Sub (ι ⊕ κ) :=
  X.comap .fst ⊓ inter fun k => (Scalars.val (n.toFun (d k))).graph.comap (.prod ((Mat.pull fun _ => k).comp f) (.pull fun _ => k))

variable (Θ : Integers.Theta L)

variable (W) in
structure LevelConstantPair (S : Set Site) (H : ℝ) (Z : L.Sub ι) (Z' : RayPrime → L.Sub ι) : Prop where
  countable : S.Countable
  bdl : Bdl Z
  isBundleCondition (p) : Bdl (Z' p)
  ht_le : ht Z ≤ H
  congruent (p) {θ} : 0 < θ → distAt (power W p θ) Z (Z' p) ≤ H * θ
  tests (p : RayPrime) {ν : Type} [Finite ν] {X : L.Sub (ν × ι)} : Θ.field X → On Sᶜ X → rk ((Z' p).right ν ⊓ Θ.tr p.frob X) = rk (Z.right ν ⊓ X)

class Reciprocal (Y : Rules W) : Prop where
  out {α ι κ : Type} [Finite α] [Finite ι] [Finite κ] (c : α → Equiv.Perm Site) (m : α → Member) (e : α → Cls) (f : Mat (α × Unit ⊕ ι) κ)
    (n : ∀ p, Numbers (power W p 1)) {d : κ → ℝ} {θ ε : ℝ} : 0 ≤ d → 0 < θ → 0 < ε → ∃ N : ℕ, ∀ H ≥ (2 : ℝ), ∀ t, H ^ N ≤ exp t →
    ∃ bad : G → Set Posn, (∀ g, volume (bad g) ≤ .ofReal ε) ∧ ∀ (g : α → G) (S Z Z'), ∀ ξ ∈ Set.Icc (0 : LogLeg) (1, 1, 0), LevelConstantPair W Θ S H Z Z' →
      (∀ j, log (size (g j)) ≤ H ∧ posn ξ ∉ bad (g j) ∧ Disjoint (c j '' Y.sites) S) →
      let T (x : PrimePlace L) (s w Z) := testAt (power W x.1 1) x.2 θ .snd <|
        scaledGraph (n x.1) d f ((pi fun j => perm (c j) (Y.member (.ofPoint (g j) s w (e j)) (m j))).prod Z)
      window Θ.primes 1 t {x | ε < |T x 1 (x.1.leg * .exp ξ) Z - T x x.1.leg (.exp ξ) (Z' x.1)|} ≤ .ofReal ε

end RankTwoForms.Points.Levels

import Gln.GaussianModel.RankTwo.Arithmetic.PositionBoxes
import Gln.GaussianModel.RankTwo.Descent.Defs
import Gln.GaussianModel.RankTwo.Points.Legs.Defs
import Gln.GaussianModel.RankTwo.Square.ModerateSize.Defs

noncomputable section

namespace RankTwoForms.Arithmetic
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Places GaussianFoundations.Integers Maass Descent Planes Filter Topology Real

variable {Ω : Lin} [Tensor Ω] [Complete Ω] (S : GenericSurface Ω) {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] (W : AllFields τ L)

structure Path extends Points.Far W where
  σ : I → LogLeg
  ξ : LogLeg
  position : Tendsto (fun i => σ i - (p i).leg.log) 𝒰 (𝓝 ξ)
  cls_eq : ξ.2.2 = 0

abbrev Choice := ∀ (P : Path W) (f : SitedFieldEmbedding S.const.lin P.K), Points.Quadrics S f → Prop

variable {S W} {Y : Coordinate W} (R : S.Realises Y) (𝒞 : Choice S W) {Θ : Integers.Theta L} (Q : Square Θ) [Q.Crossings]

namespace Path
variable (P : Path W)

abbrev x (i : P.I) : PrimePlace L := (P.p i, P.v i)

theorem generic : Tendsto (fun i => ((1, .exp (P.σ i)) : Leg × Leg)) P.𝒰 genericLegs := (P.isFar_exp P.position).generic'

theorem position_fst : Tendsto (fun i => (P.σ i).1 - log (P.p i : ℕ)) P.𝒰 (𝓝 P.ξ.1) := P.position.fst_nhds

theorem tendsto_position_sub_frob : Tendsto (fun i => posn (P.σ i) - (P.p i).frob) P.𝒰 (𝓝 (posn P.ξ)) :=
  ((continuous_toLogPosition.tendsto _).comp P.position).congr fun _ => map_sub posn ..

theorem turn : ∃ C, ∀ᶠ i in P.𝒰, ‖(P.σ i).2‖ ≤ C := ⟨_, (P.position.snd_nhds.norm.eventually_le_const (lt_add_one _)).mono fun i h =>
  (norm_le_norm_sub_add _ (P.p i).leg.log.2).trans (add_le_add h (norm_turn_le _))⟩

structure Chosen where
  f : SitedFieldEmbedding S.const.lin P.K
  embeds : P.EmbedsAt R f (fun _ => 1) fun i => .exp (P.σ i)
  Q : Points.Quadrics S f
  chosen : 𝒞 P f Q

variable {R 𝒞 P}

abbrev Chosen.shallow (B : P.Chosen R 𝒞) : Shallow S := ⟨P.K, B.f, B.Q, P.ξ.1⟩

structure Chosen.Residue (B : P.Chosen R 𝒞) (d : P.I → ℝ) extends Coeff S where
  red : Galois.Point (FieldUltrapower P.𝒰 L) k
  isReduction : Remote.IsReduction P.v (fun i => d i * Q.unit (P.x i)) (𝓝[>] 0) red
  dense (ι : Type) [Finite ι] : DenseRange fun X : (FieldUltrapower P.𝒰 L).Sub ι => red X
  comm {ι : Type} [Finite ι] (X : S.const.lin.Sub ι) : red (R.atLegs P.generic (S.const.incl X)) = f X
  spec : toCoeff.Spec B.shallow.coeff
  spec_red {ι : Type} [Finite ι] (X : (FieldUltrapower P.𝒰 L).Sub ι) : spec.point (red X) = P.limit.point X

end Path

structure Depths (t d : ℕ → ℝ) : Prop where
  tendsto : Tendsto d atTop atTop
  moderate : ∀ ε > 0, ∀ᶠ n in atTop, d n ≤ exp (ε * t n)

variable (Θ) in
def HasChosen : Prop := ∀ δ > 0, ∃ bad, (∀ᶠ s in atTop, window Θ.primes 1 s bad ≤ δ) ∧
  ∀ P : Path W, (∀ᶠ i in P.𝒰, P.x i ∉ bad) → Nonempty (P.Chosen R 𝒞)

variable (𝒦 : Descent.Classes S) (φ : Lattices.Lat → ℝ)

structure NearSide (t d : ℕ → ℝ) where
  y : ℕ → ℕ → Posn → L.Sub Unit
  rational (j) : Q.Rational Θ.field atTop t (y j)
  mem (j n σ) : Θ.field (y j n σ)
  sites (j) : ∃ T : Set Site, T.Countable ∧ ∀ n σ, On T (y j n σ)
  bad : ℕ → ℕ → Set (LogLeg × PrimePlace L)
  small : ∀ δ > 0, ∃ k, ∀ᶠ n in atTop, ∀ s ≥ t n, legs Θ 1 s (bad k n) ≤ δ
  out (𝒰 : Ultrafilter ℕ) (ξ : LogLeg) (N : Coeff S) (y' : ℕ → N.k.Sub Unit) : ↑𝒰 ≤ (atTop : Filter ℕ) → ∃ η,
    ∀ (P : Path W) (B : P.Chosen R 𝒞) (n : P.I → ℕ) (A : B.Residue Q (d ∘ n)) (e : N.Hom A.toCoeff) (k), Tendsto n P.𝒰 𝒰 → P.ξ = ξ →
      (∀ᶠ i in P.𝒰, (P.σ i, P.x i) ∉ bad k (n i)) → (∀ j, e.emb (y' j) = A.red (ulim P.𝒰 fun i => y j (n i) (posn (P.σ i)))) →
        𝒦.IsNear (A.spec.comp e.spec) φ η

variable (Θ) in
structure FarField (d : ℕ → ℝ) extends Coeff S where
  I : Type
  𝒰 : Ultrafilter I
  m : I → ℕ
  σ : I → LogLeg
  tendsto : Tendsto m 𝒰 atTop
  turn : ∃ C, ∀ᶠ i in 𝒰, ‖(σ i).2‖ ≤ C
  generic : Tendsto (fun i => ((1, .exp (σ i)) : Leg × Leg)) 𝒰 genericLegs
  incl : SitedFieldEmbedding k (FieldUltrapower 𝒰 L)
  comm {ι : Type} [Finite ι] (X : S.const.lin.Sub ι) : incl (f X) = R.atLegs generic (S.const.incl X)
  low {ι : Type} [Finite ι] (Z : I → L.Sub ι) [HasLim Z] : (∀ i, Θ.field (Z i) ∧ Bdl (Z i)) →
    (∀ ε > 0, ∀ᶠ i in 𝒰, ht (Z i) ≤ ε * (d (m i) * exp (σ i).1)) → ∃ X, incl X = ulim 𝒰 Z

structure FarSide (b : RayPrime → ℝ) (t d : ℕ → ℝ) where
  bad : ℕ → ℕ → Set (LogLeg × PrimePlace L)
  small : ∀ δ > 0, ∃ k, ∀ᶠ m in atTop, legs Θ 1 (t m) (bad k m) ≤ δ
  out (F : FarField R Θ fun n => √(d n)) : ∃ D, ‖D‖ ≤ 1 ∧
    ∀ (P : Path W) (B : P.Chosen R 𝒞) (u : P.I → F.I) (A : B.Residue Q (d ∘ F.m ∘ u)) (e : F.Hom A.toCoeff) (k l η), Tendsto u P.𝒰 F.𝒰 → P.σ = F.σ ∘ u →
      (∀ᶠ i in P.𝒰, (P.σ i, P.x i) ∉ bad k (F.m (u i))) →
      (∀ (ι : Type) [Finite ι] (X) (Z : F.I → L.Sub ι) [HasLim Z], F.incl X = ulim F.𝒰 Z → e.emb X = A.red (ulim P.𝒰 fun i => Z (u i))) →
      Tendsto (fun i => b (P.p i)) P.𝒰 (𝓝 l) → 𝒦.IsNear A.spec φ η → inner ℝ (e.prim D) η = l / 2

end RankTwoForms.Arithmetic

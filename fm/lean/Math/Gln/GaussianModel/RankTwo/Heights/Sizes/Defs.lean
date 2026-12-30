import Gln.GaussianModel.RankTwo.Heights.Defs
import Gln.GaussianModel.RankTwo.Points.Statement
import Gln.GaussianModel.RankTwo.Square.FixedPointFunctions.Defs
import Gln.GaussianModel.RankTwo.Square.Interpolation.HeightBoundsCost.Basic

noncomputable section
namespace RankTwoForms.Heights
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Planes Points Square Filter Topology ValuedField Real

variable {τ : Scale} {L Ω E : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {Θ : Integers.Theta L} (Q : Square Θ)
  [Tensor Ω] [Complete Ω] [Tensor E] {S : GenericSurface Ω} {Y : Coordinate W} (R : S.Realises Y) (j : SitedFieldEmbedding S.const.lin E) {ι : Type} [Finite ι]

variable (E) in
structure Germs where
  germ {ι : Type} [Finite ι] : (Posn → L.Sub ι) → E.Sub ι
  exists_germ {ι : Type} [Finite ι] (X : E.Sub ι) : ∃ A, Q.IsFn₂ A ∧ germ A = X
  tendsto_rk {ι : Type} [Finite ι] {A : Posn → L.Sub ι} : Q.IsFn₂ A → Tendsto (fun t => rk (A t)) (cocompact Posn) (𝓝 (rk (germ A)))
  germ_inf {ι : Type} [Finite ι] {A B : Posn → L.Sub ι} : Q.IsFn₂ A → Q.IsFn₂ B → (germ fun t => A t ⊓ B t) = germ A ⊓ germ B
  germ_map {ι κ : Type} [Finite ι] [Finite κ] {A : Posn → L.Sub ι} (f : Mat ι κ) : Q.IsFn₂ A → (germ fun t => (A t).map f) = (germ A).map f
  germ_comap {ι κ : Type} [Finite ι] [Finite κ] {A : Posn → L.Sub ι} (f : Mat κ ι) : Q.IsFn₂ A → (germ fun t => (A t).comap f) = (germ A).comap f
  germ_perm {ι : Type} [Finite ι] {A : Posn → L.Sub ι} (g) : Q.IsFn₂ A → (germ fun t => perm g (A t)) = perm g (germ A)

variable (Θ) in
def side (i : Fin 2) (A : Posn → L.Sub ι) : Posn → L.Sub ι := ![mirror Θ A, A] i

variable [Complete E] [IsRich E]

structure Ground extends Germs E Q, Sizes S j where
  j_base {ι : Type} [Finite ι] {X : Ω.Sub ι} : R.base X → j (S.const.toLin X) = germ fun _ => R.emb X
  j_value (g : Anchor) (m) : j (S.const.toLin (S.value g.g m g.sheet)) = germ (Y.fn g m)
  neutral_iff {ι : Type} [Finite ι] {X : E.Sub ι} : neutral X ↔ ∃ Z, Neutral Z ∧ (germ fun _ => Z) = X
  cost₁ {ι : Type} [Finite ι] {A : Posn → L.Sub ι} {H} : Q.IsFn₂ A → (Sized 0 H (Fun.const E (germ A)) ↔ HeightApproxAtBotCost Θ.field H A)
  cost₂ {ι : Type} [Finite ι] {A : Posn → L.Sub ι} {H} : Q.IsFn₂ A → (Sized 1 H (Fun.const E (germ A)) ↔ HeightApproxAtTopCost Θ.field H A)
  exists_low {ι α : Type} [Finite ι] [Finite α] {i H ε} {T : Set Site} {X : (Fun E).Sub ι} {A : α → Posn → L.Sub ι} : Sized i H X →
    (∀ a, Q.IsFn₂ (A a)) → 0 < ε → T.Countable → On Tᶜ X →
    ∃ᶠ t in Posn.atTop, ∃ B, On Tᶜ B ∧ Bdl B ∧ ht B ≤ (H + ε) * exp t.1 ∧ |rk B - rk X| ≤ ε ∧ ∀ a, |exc (side Θ i (A a) t) B - exc (Fun.const E (germ (A a))) X| ≤ ε

variable {Q R j} [Q.Crossings]

structure Ground.AtPrime (𝒢 : Ground Q R j) (F : Far W) where
  emb : MainLog → SitedFieldEmbedding E F.K
  emb_germ (u) {ι : Type} [Finite ι] {A : Posn → L.Sub ι} : Q.IsFn₂ A →
    emb u (𝒢.germ A) = F.limit.lim fun i => mirror Θ A (principalPosition u + (F.p i).frob)
  embAt : Posn → SitedFieldEmbedding E F.K
  embAt_germ (σ) {ι : Type} [Finite ι] {A : Posn → L.Sub ι} : Q.IsFn₂ A → embAt σ (𝒢.germ A) = F.limit.lim fun i => Square.mirror Θ A (σ + (F.p i).frob)
  good : F.IsGood R ((emb 0).comp j)
  unit : ℝ
  unit_pos : 0 < unit
  fine : Tendsto (fun i => (F.p i, F.v i)) F.𝒰 (most W.primes)
  tendsto_huge : Tendsto (fun i => (F.p i, F.v i)) F.𝒰 Q.huge
  large : Tendsto (fun i => (F.p i, F.v i)) F.𝒰 Q.large
  tendsto_unit : Tendsto (fun i => Q.unit (F.p i, F.v i) / Reduction.ValuationRanks.Valuations.ord (power W (F.p i) 1) (F.v i)) F.𝒰 (𝓝 unit)
  tendsto_reductionRankModulo {ι : Type} [Finite ι] (X Z : F.I → L.Sub ι) [HasLim X] [HasLim Z] {θ} : 0 < θ →
    Tendsto (fun i => Q.reductionRankModulo (F.p i, F.v i) θ (X i) (Z i)) F.𝒰 (𝓝 (excMod (θ * unit) (F.limit.lim X) (F.limit.lim Z)))
  excMod_emb (u) {ι : Type} [Finite ι] {A B : Posn → L.Sub ι} {θ} : Q.IsFn₂ A → Q.IsFn₂ B → 0 < θ →
    excMod (θ * unit) (emb u (𝒢.germ A)) (emb u (𝒢.germ B)) = Q.taylor θ (principalPosition u) (mirror Θ A) (mirror Θ B)
  emb_act (u) {ι : Type} [Finite ι] {X : Ω.Sub ι} : S.const X → emb u (j (S.const.toLin X)) = emb 0 (j (S.const.toLin (S.act (ratio u) X)))
  continuous_emb {ι : Type} [Finite ι] (X : E.Sub ι) : Continuous fun u => emb u X
  emb_neutral (u) {ι : Type} [Finite ι] {X : E.Sub ι} : 𝒢.neutral X → emb u X = emb 0 X
  red_sup {ι : Type} [Finite ι] {X X' : E.Sub ι} : 𝒢.neutral X → 𝒢.neutral X' → red (emb 0 (X ⊔ X')) = red (emb 0 X) ⊔ red (emb 0 X')
  losses : ∃ C > 0, ∀ (ι : Type) [Finite ι] (n i H H' θ ε) (A : (Fun E).Sub ι) (Z : E.Sub (Fin n × ι)), 𝒢.Sized i H A →
    𝒢.Sized i H' (Fun.const E Z) → 0 < θ → 0 < ε → ∃ D : MainLog → ℝ, Continuous D ∧ ∫ u in legBox 0 1, D u ≤ C * (H' + n * H) / θ + ε ∧ ∀ u (B : F.Pt → F.K.Sub ι),
      Tracks F.w.ae (fun _ => (Fun.const F.K).invOn) (fun z m => F.value Y.toRules z (m * ratio u))
        (fun m => fnOver S ((emb u).comp j) (S.member m)) B (Fun.map (emb u) A) →
      (F.w.pow n fun z => exc (.pi fun k => B (z k)) (emb u Z) - excMod θ (.pi fun k => B (z k)) (emb u Z)) ≤ D u + ε

namespace Ground.AtPrime
variable {𝒢 : Ground Q R j} {F : Far W} (𝒜 : 𝒢.AtPrime F) {γ : Weight F.Pt}

abbrev huge (g : (F.sample R ((𝒜.emb 0).comp j)).IsGeneric γ) : Huge S j := ⟨F.K, 𝒜.emb, 𝒜.emb_act, 𝒜.good.quadrics, γ, g⟩

end Ground.AtPrime
end RankTwoForms.Heights

import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.FinerCovers.JointAtlas
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.FinerCovers.InvariantShapes

set_option genSizeOf false
set_option genInjectivity false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent QuaternionForms Grand Filter FormsAsCovers.Period FormsAsCovers.Powers NumberField MeasureTheory
open FormsAsCovers.Summit.Cover (IsTight)
open FormsAsCovers.Near.Diagonal (scale)
open FormsAsCovers.Close (flow)
open Fintype (card)
open Model Model.Over
open scoped Grand.Volume

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] [FormsAsCovers.Graph.IsGauss (Fld n)]
  {Z : GaussianFoundations.Flow} {W₀ : Integers.Cover (thetaCode L) Z} {Λ₀ : LanglandsGroupTheory.Labels W₀ (Fld n)} (p : Weight Λ₀)

variable {P₁ : Type} [FormsAsCovers.Graph.Meets 1 P₁] {W' : Counted P₁} (c' : P₁ → Chain (FormsAsCovers.Graph.base n)) {D : LieCover Λ₀} (τ : P₁ → (flow D.labels → ℝ) →ₗ[ℝ] ℝ)
  {F' : CoverField L} [Closed.IsCover F'] {𝓣' : F'.Two} {H' : W'.Holds 𝓣'} {V' : Set (Op F'.lin)} {B' : FormsAsCovers.Near.Diagonal.Base 𝓣' V'} {A' : W'.Atlas}

variable {F : CoverField L} [Closed.IsCover F] {P P' : Type} {d d' : ℕ} [FormsAsCovers.Graph.Meets d P] [Limit.Divisors P'] {X : Model P' d'} {W : Counted P} {𝓣 : F.Two} {V : Set (Op F.lin)}
  {H : W.Holds 𝓣} {B : FormsAsCovers.Near.Diagonal.Base 𝓣 V} {A : W.Atlas} {r : Fin 2 → ℚ} {Y : X.Over} {pull : (P → ℝ) → P' → ℝ} {f : A.model.Lower X pull} {K : (convex P').Convex}
  {i₀ : Op (Far.Const L) →ₒ Y.C} {M : ClosureSquareData i₀}  {U : ConstantCompositum (toFn ((marked H).flow r) f Y)} {E : M.CompositumEmbedding U.change} {Λ : (thin U.change B).Layout} {h : IsBase ((marked H).flow r) B A}
  {dom : ∀ v, pull (poles ((marked H).flow r) v) ∈ Deg K} {rows shared : Set Site} {count : (rows ∪ shared).Countable} {apart : Disjoint rows shared}
  {𝓐 : (M.ground p.zone count apart).Tame tripleUltrafilter} (host : Host 𝓐 Λ.exchange.toTwin) (placing : Placing (M.ground p.zone count apart) (h.baseComparison₂ U Λ dom))
  {N : FinerBase H' B' A' r Y M} (𝒥 : Joint B N E) (R : (𝒥.finerBaseComparison₂ Λ).Trivial N.flat)

structure Tile (ψ : flow D.labels → ℝ) where
  profile : Profile ψ
  pos : 0 < ∫ y, ψ y
  box : (M.hosts.banded p.zone).ring →+* Op M.Ω
  ρ : N.ring host.splits placing.J →+* Up (Op M.Ω)
  power : (N.isGuest.boxed box).HasPower ρ
  reduces : (host.sites placing).Reduces (T := h.baseComparison₂ U Λ dom) (𝒥.plane Λ h dom R) power.reduction
  thetas {ε : ℝ} : 0 < ε → ∃ u ∈ Limit.units P₁, ∃ a b, IsTight c' τ ψ ε u a b ∧
    ∀ θ ≥ 0, ∀ y : Subring.center N.toOver.Ring, IsUnit y → y.1 ∈ N.toOver.all.sec (poles (marked H') θ - fun v => u v + (a * (c' v).z + b * (c' v).mirror.z)) →
    letI μ := (scale L * ∫ y, ψ y) / r 1; ∀ δ > 2 * |θ.2 / r 1 - μ|, (𝒥.plane Λ h dom R).MatchesCellLattice (T := h.baseComparison₂ U Λ dom) power.reduction (N.toOver.steady y) (θ.1 / r 0, θ.2 / r 1) μ δ

set_option maxHeartbeats 600000 in
structure Tiling (c : (M.ground p.zone count apart).Cell tripleUltrafilter) (m k : ℕ) (δ ε γ : ℝ) where
  w : ℝ
  J : Finset ℕ
  ψ : ℕ → flow D.labels → ℝ
  tile (j : J) : Tile p c' τ host placing 𝒥 R (ψ j)
  nonneg : 0 ≤ w
  few : w * J.card ≤ k / δ
  small : ∀ j ∈ J, lifted D.labels (ψ j) ≤ δ • p.zone.ψ ∧ ∫ y, ψ j y ≤ δ * (3 / k)
  means {φ} : Continuous φ → (∀ y, |φ y| ≤ 1) → |integral ((M.hosts.banded p.zone).length (c.slow m)) (φ <| D.q <| p.graph ·) - w * ∑ j ∈ J, ∫ y, ψ j y * φ y| ≤ ε
  ranks {α β : Type} [Fintype α] [Fintype β] (x : Matrix α β (N.ring host.splits placing.J)) :
    |Mx.rk (x.map ((host.splits.loc c m).comp (N.toLocal host.splits placing.J))) - ∑ j : J, w * (∫ y, ψ j y) * Mx.rk (x.map (tile j).ρ)| ≤ card (β ⊕ α) * γ

end FormsAsCovers.Summit.Prime.Yoneda

import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Rays.RaysForAllCovers
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Tilings.PowerCellTiling
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Twist.Defs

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
  {i₀ : Op (Far.Const L) →ₒ Y.C} {M : ClosureSquareData i₀}  {U : ConstantCompositum (toFn ((marked H).flow r) f Y)} {E : M.CompositumEmbedding U.change} {Λ : (Yoneda.thin U.change B).Layout} {h : IsBase ((marked H).flow r) B A}
  {dom : ∀ v, pull (poles ((marked H).flow r) v) ∈ Deg K} {rows shared : Set Site} {count : (rows ∪ shared).Countable} {apart : Disjoint rows shared}
  {𝓐 : (M.ground p.zone count apart).Tame tripleUltrafilter} (host : Host 𝓐 Λ.exchange.toTwin) (placing : Placing (M.ground p.zone count apart) (h.baseComparison₂ U Λ dom))
  {N : FinerBase H' B' A' r Y M} (𝒥 : Joint B N E) (R : (𝒥.finerBaseComparison₂ Λ).Trivial N.flat)

open FormsAsCovers.Summit.Fibres FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
open FormsAsCovers.Summit.Fibres.Finer (Query HasUnits)

variable [NeZero d'] {J : Site ↪ Site} {l : ℝ} {𝓔 : Y.Sheaf K} {flat : Model.Over.Flat fun _ => 𝓔.M} {near : (P' → ℝ) → AddSubgroup Y.flat.Fn} (Q : Subquotient flat J near)
  {𝔻 : Generic.Scale ℕ (Y.all.rich K)} {c : P' → Chain (FormsAsCovers.Graph.base n)} [Finer.HasPlainBands c] {roof : ℝ → ℝ} {bad : Finset (Ideles.Place (Fld n))} {g : Deg K}
  (ray : Finer.FibreRefinement.IsSuited 𝔻 c roof bad g l (scale L / r 1)) (σ : ℝ) {𝒟 : ℕ → LieCover Λ₀}
  (θ : ∀ j, P₁ → (flow (𝒟 j).labels → ℝ) →ₗ[ℝ] ℝ) (𝒮 : ∀ j, Submodule ℝ (flow (𝒟 j).labels → ℝ))

set_option genSizeOf false in
set_option genInjectivity false in
variable (h dom) in
structure RoundingInputs where
  jets : Finer.Jets N.toOver.Ring Y.flat.Fn Y.all
  O : Finer.Over (Y.all.deg K)
  𝔸 : Language.Rich (O.axes (Y.all.axes K))
  α : Finer.Acts N.toOver.all (Finer.fast c') (Finer.slow c') O (Y.all.cox K) ray.y ray.y'
  φ : O.B' →+* ℕ → Y.flat.Fn
  𝕂 : Type
  [ring : Ring 𝕂]
  [algebra : Algebra ℚ 𝕂]
  [big : RamanujanBound.BigLength 𝕂]
  𝕍 : RamanujanBound.GrMod O.deg (FormsAsCovers.GenericFibreTheory.Rational.Spaces 𝕂)
  cover (j : ℕ) : Covered (K := 𝕂) (α := α) (A := 𝔸) (𝓡 := {ρ | φ ρ.x = 0 ∧ Transport.Dom 𝔸 (relationDegreeBound d' • g) ρ.g}) (h := g) (Φ := ray.Φ) (z := l⁻¹ • ray.y)
    (z' := (scale L / r 1)⁻¹ • ray.y') (l' := scale L / r 1) (m := (· + 1)) (u := ray.u) (s := ray.N * ray.t * ray.b) (k := Fld n) (W := flow (𝒟 j).labels) (D := 𝔻) (ξ := 1 / 32) (σ := σ)
  same : jets.near = near
  nef : 𝔸.nef = (Y.all.cox K).nef
  mod : Q.IsModule O φ 𝕍
  acts : ActsBy (J := J) (side := N.lowSide) (l⁻¹ • ray.y) ((scale L / r 1)⁻¹ • ray.y') l (scale L / r 1) (h.baseComparison₂ U Λ dom) R α φ jets
  feeds : Q.Feeds (l⁻¹ • ray.y) ((scale L / r 1)⁻¹ • ray.y') l (scale L / r 1) α φ
  full (j : ℕ) : (cover j).C.IsFull
  order (j : ℕ) : (cover j).C.order = θ j
  dense (j : ℕ) : HasDensity (cover j).C 𝔻 (cover j).j (1 / 32) σ (𝒮 j)
  high (j : ℕ) (y : flow (𝒟 j).labels) : roof ((flow (𝒟 j).labels).pos y) - 1 ≤ (cover j).ψ y

attribute [instance] RoundingInputs.ring RoundingInputs.algebra RoundingInputs.big

variable {p c' 𝒥 R Q ray σ θ 𝒮} (Φ : RoundingInputs c' h dom 𝒥 R Q ray σ θ 𝒮) {s : ℝ} (s0 : s ∈ Set.Ioc 0 6)
  (deep : ∀ v, p.ψ v ≠ 0 → (exists_index Λ₀).choose * p.ψ v ≤ s * (fdeg n * (roof ((flow Λ₀).pos v) - 1)))
include Φ s0 deep

theorem RoundingInputs.depth (j m : ℕ) (v) : (m + 1) / s * ((exists_index Λ₀).choose * p.ψ v) ≤ (m + 1 : ℕ) * (fdeg n * (Φ.cover j).ψ ((𝒟 j).q v)) := by
  have := s0.1; have := (Φ.cover j).window.1.1 ((𝒟 j).q v)
  obtain e | e := eq_or_ne (p.ψ v) 0
  · rw [e, mul_zero, mul_zero]; positivity
  grw [deep v e, ← (𝒟 j).restricts.pos v, Φ.high]; exact le_of_eq (by push_cast; field_simp)

set_option maxHeartbeats 1000000 in
theorem RoundingInputs.eventually_agree [Generic.HasStandard (Y.all.axes K)] (cont : ∀ j, ∀ f ∈ 𝒮 j, Continuous f) {a b o : Deg K} {Z ρ} (t : Q.IsTrue a o (h.baseComparison₂ U Λ dom) Z ρ)
    (legs : AreLegs (l⁻¹ • ray.y) ((scale L / r 1)⁻¹ • ray.y') (h.baseComparison₂ U Λ dom)) (rich : HasUnits X) (pure : Q.IsPure (T := h.baseComparison₂ U Λ dom) (𝒥.plane Λ h dom R)) (inside : IsInside (b - a))
    (rows : ∀ m, ∀ e ∈ Generic.window (𝔻.κ m) (𝔻.h m) (Generic.reach d'), Limit.IsConvex e.1) {x I} (div : Products.Lat.Divides Y x g (d' • g.1))
    (flaws : ∀ e ≤ roundingFlawIndex d' (twistCount d'), ρ x g (b + e • g) ≤ I) (I0 : 0 ≤ I) {cell : Bool → (M.ground p.zone count apart).Cell tripleUltrafilter} {k : ℕ} (k0 : 0 < k)
    (tilings : ∀ e (m : ℕ), ∀ γ > 0, ∀ᶠ j in atTop, ∀ ε > 0, Nonempty (Tiling p c' (θ j) host placing 𝒥 R (cell e) m k ((m + 1) / s) ε γ))
    (equal : ∀ᶠ m in 𝔻.𝒰, ∃ᶠ j in atTop, ∀ f ∈ 𝒮 j, letI mean (e) := integral ((M.hosts.banded p.zone).length ((cell e).slow m)) (f <| (𝒟 j).q <| p.graph ·); mean true = mean false)
    {R₀ : Bool → ℕ → Type} [∀ e m, Ring (R₀ e m)] [∀ e m, Algebra ℚ (R₀ e m)] [∀ e m, RamanujanBound.BigLength (R₀ e m)] {V₀ : ∀ e m, RamanujanBound.GrMod (Y.all.deg K) (ModuleCat.{0} (R₀ e m))} {κ η : ℝ}
    (κ0 : 0 < κ) (boxes : ∀ e m (q : Query (Y.all.deg K) (Generic.window (𝔻.κ m) (𝔻.h m) (Generic.reach d'))),
      ∃ (α β : Type) (_ : Fintype α) (_ : Fintype β) (w : Matrix α β (N.ring host.splits placing.J)),
        Q.Boxes (T := h.baseComparison₂ U Λ dom) (𝒥.plane Λ h dom R) (host.sites placing).toLink (b + o) q w ∧
          q.gauge (V₀ e m) = κ * Mx.rk (w.map ((host.splits.loc (cell e) m).comp (N.toLocal host.splits placing.J))))
    (large : ray.cost * k * (κ * I) < η) {v : Bool → ℕ → ℝ} (values : ∀ e, 𝔻.HasValues η (V₀ e) (v e)) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ m in 𝔻.𝒰, |v true m - v false m| ≤ 2 * Generic.Scale.slack d' * η + ε := by
  obtain ⟨l0, l1⟩ := Φ.feeds.legs.1
  choose ω Q₀ modulus _ reads using fun e => (values e).exists_isRead (ν := 0) tendsto_const_nhds
  have := s0.1
  have key := Finer.FibreRefinement.eventually_agree (Q₀ := Q₀) (V₀ := V₀) (η := η) (r := κ / (l * (scale L / r 1)) * (k * 6)) (ω := ω true + ω false)
    (μ := fun j e m f => κ / (l * (scale L / r 1)) * integral ((M.hosts.banded p.zone).length ((cell e).slow m)) (f <| (𝒟 j).q <| p.graph ·))
    Φ.cover Φ.feeds Φ.mod t ray.slant.1 legs inside (SetLike.ext_iff.1 Φ.nef _) ray.slant.2 (fun _ k => k.imp_right (·.of_le (Φ.cover 0).levels.ample.nef inf_le_left)) div flaws I0 Φ.dense cont
    (fun _ _ _ t _ => (congrArg _ (integral_const_mul t _)).trans (mul_left_comm ..)) (equal.mono fun _ k => k.mono fun _ k f m => congrArg _ (k f m)) (by positivity) (fun e m 𝓕 γ γ0 => by
      choose α β _ _ w box gauge using boxes e m
      obtain ⟨δ, δ0, small⟩ := ((frequently_gt_nhds (0 : ℝ)).and_eventually (𝓕.eventually_all.2 fun q _ =>
        ((continuous_const_mul (κ / (l * (scale L / r 1)) * (l * (scale L / r 1)) * card (β q ⊕ α q))).tendsto' 0 0 (mul_zero _)).eventually_lt_const γ0)).exists
      exact (tilings e m δ δ0).mono fun j tilings => Tiling.tiles tilings Φ.acts Φ.same Φ.mod t.le legs rich pure
        (fun e k => add_assoc e b o ▸ t.good (by convert inside.add (rows m e k) using 1; abel)) box (by positivity) (fun q => by rw [gauge, div_mul_cancel₀ _ (by positivity)]) (Φ.full j)
        (Φ.order j) (Φ.cover j).window.1 m.succ_pos (by positivity) (Φ.depth s0 deep j m) (by grw [← s0.2]; exact le_of_eq (by push_cast; field_simp)) small)
    (lt_of_eq_of_lt (by rw [Finer.FibreRefinement.IsSuited.cost]; generalize (ray.N * ray.t * ray.b : ℝ) = u; generalize scale L / r 1 = w; field_simp; ring) large)
    ⟨fun m θ o => add_nonneg ((modulus true).1 m θ o) ((modulus false).1 m θ o), fun ε p => (((modulus true).2 _ (half_pos p)).and ((modulus false).2 _ (half_pos p))).mono fun _ k =>
      (k.1.and k.2).mono fun _ k => (add_le_add k.1 k.2).trans_eq (add_halves ε)⟩
    (fun e => (eventually_all.2 reads).mono fun m k => ⟨(k e).1.1, (k e).1.2, fun θ o => ((k e).1.3 θ o).trans (by cases e <;> simp [(modulus _).1 m θ o]),
      by simpa using! (k true).1.4.add (k false).1.4⟩) pos
  exact (key.and (eventually_all.2 reads)).mono fun m k => (k.2 true).2 ▸ (k.2 false).2 ▸ k.1

end FormsAsCovers.Summit.Prime.Yoneda

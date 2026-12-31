import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.RoundTests.TwoPowerCells
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.FinerBases.Stage
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Cells.Main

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
open FormsAsCovers.Summit.Fibres.Finer (Query HasUnits nearSec jetRing)

variable [NeZero d'] [Variety.Serves N.toOver.C U.F] {l : ℝ} {𝔻 : Generic.Scale ℕ (Y.all.rich K)} {c : P' → Chain (FormsAsCovers.Graph.base n)} [Finer.HasPlainBands c] {roof : ℝ → ℝ}
  {bad : Finset (Ideles.Place (Fld n))} {g : Deg K} (ray : Finer.FibreRefinement.IsSuited 𝔻 c roof bad g l (scale L / r 1)) (σ : ℝ) {𝒟 : ℕ → LieCover Λ₀}
  (θ : ∀ j, P₁ → (flow (𝒟 j).labels → ℝ) →ₗ[ℝ] ℝ) (𝒮 : ∀ j, Submodule ℝ (flow (𝒟 j).labels → ℝ))  (cell : Bool → (M.ground p.zone count apart).Cell tripleUltrafilter) (k : ℕ)

structure IsServed : Prop where
  pencils : Plane.HasPencils (T := h.baseComparison₂ U Λ dom) (𝒥.plane Λ h dom R)
  liftingCondition {J : Site ↪ Site} {𝓔 : Y.Sheaf K} {flat : Model.Over.Flat fun _ => 𝓔.M} {a o : Deg K} {ρ : _ → Deg K → Deg K → ℝ} : Disjoint (.range J) (h.baseComparison₂ U Λ dom).reserved →
    ∀ {Q : Subquotient flat J (nearSec (Finer.FibreRefinement.left Y J) (jetRing (Y := N.toOver) (Y₀ := Y) U.ι N.second R) ((Deg K).subtype ∘ₗ (h.baseComparison₂ U Λ dom).deg))},
      Q.IsTrue a o (h.baseComparison₂ U Λ dom) (jetRing (Y := N.toOver) (Y₀ := Y) U.ι N.second R) ρ → Nonempty (RoundingInputs c' h dom 𝒥 R Q ray σ θ 𝒮)
  legs : AreLegs (l⁻¹ • ray.y) ((scale L / r 1)⁻¹ • ray.y') (h.baseComparison₂ U Λ dom)
  rich : HasUnits X
  cont (j : ℕ) : ∀ f ∈ 𝒮 j, Continuous f
  pos : 0 < k
  tiled : ∃ s ∈ Set.Ioc (0 : ℝ) 6, (∀ v, p.ψ v ≠ 0 → (exists_index Λ₀).choose * p.ψ v ≤ s * (fdeg n * (roof ((flow Λ₀).pos v) - 1))) ∧
    ∀ e (m : ℕ), ∀ γ > 0, ∀ᶠ j in atTop, ∀ ε > 0, Nonempty (Tiling p c' (θ j) host placing 𝒥 R (cell e) m k ((m + 1) / s) ε γ)
  equal : ∀ᶠ m in 𝔻.𝒰, ∃ᶠ j in atTop, ∀ f ∈ 𝒮 j, letI mean (e) := integral ((M.hosts.banded p.zone).length ((cell e).slow m)) (f <| (𝒟 j).q <| p.graph ·); mean true = mean false

variable {p c' host placing 𝒥 R ray σ θ 𝒮 cell k}

variable (ray) in
include ray in
theorem convex_window {m e} : e ∈ Generic.window (𝔻.κ m) (𝔻.h m) (Generic.reach d') → Limit.IsConvex e.1 := by
  rintro ⟨j, mem, rfl | ⟨y, unit, rfl⟩⟩
  · exact (convex P').Convex.nsmul_mem (𝔻.ample m).nef j
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one.2 (Finset.mem_Icc.1 mem).1
  rw [ray.on.kind] at unit; obtain rfl := Set.mem_singleton_iff.1 unit
  have large := ray.large.2.2; simp only [levelCostConst, max_le_iff] at large
  have zero : 0 ≤ ray.N * ray.t * ray.b := by have := ray.large.1; positivity
  have more : ray.N * ray.t * ray.b ≤ ray.N * ray.t * ray.b * (m + 1) := le_mul_of_one_le_right zero (by simp)
  refine (congrArg (· ∈ (Y.all.rich K).nef) (?_ : (j + 1) • 𝔻.h m - _ = _)).mpr (add_mem (nsmul_mem (𝔻.ample m).nef j) (add_mem (b := Finer.FibreRefinement.twists _ _ _ _) ray.ample.nef (ray.slant.1.isConvex
    (u := (ray.N * ray.t * ray.b * (m + 1)) • 1 - (0, ray.u)) (sub_nonneg.2 (by simpa [Prod.le_def] using ⟨zero.trans more, large.1.2.trans more, large.2.trans more⟩)))))
  rw [succ_nsmul, add_sub_assoc, ray.on.degree]
  have ray' (x y z : Deg K) (t : ℝ) : Finer.FibreRefinement.twists x y z (t • 1) = t • Finer.FibreRefinement.twists x y z 1 := by simp [Finer.FibreRefinement.twists]
  rw [map_sub, ray', ← Nat.cast_smul_eq_nsmul ℝ (ray.N * _), smul_smul, add_sub_assoc,
    show ((ray.N * (ray.b * (m + 1)) : ℕ) : ℝ) * ray.t = ray.N * ray.t * ray.b * (m + 1) by push_cast; ring]
  rfl

set_option maxHeartbeats 1000000 in
theorem IsServed.exists_agree [Generic.HasStandard (Y.all.axes K)] (served : IsServed p c' host placing 𝒥 R ray σ θ 𝒮 cell k) {𝓔 : Y.Sheaf K} {flat : Model.Over.Flat fun _ => 𝓔.M} {o a : Deg K}
    {ν : Deg K → ℕ} {ℛ : ∀ a : Deg K, Limit.IsConvex a.1 → (host.sites placing).Row flat (a + o) (ν a)} {x : Fin (ν a) → Op 𝓐.L} (germ : Sites.Germ (𝒥.plane Λ h dom R) ℛ x)
    (clears : (h.baseComparison₂ U Λ dom).Clears) (ample : ∀ b : Deg K, Limit.IsConvex b.1 → (h.baseComparison₂ U Λ dom).Ample flat (b + o)) 
    (full : ∀ b : Deg K, Limit.IsConvex b.1 → (h.baseComparison₂ U Λ dom).Full flat (b + o)) (fit : IsFit flat (h.baseComparison₂ U Λ dom)) (start : Limit.IsConvex o.1) :
    ∃ U₀ : Set Site, U₀.Countable ∧ ∀ V ⊇ U₀, V.Countable → ∀ {J₀ 𝕄} {C : Strong.Chart ((Sites.inner ℛ).acts host.splits J₀) host.splits.ring.subtype 𝕄} {Z w},
      Gives (N := host.sites placing) C (N.toLocal host.splits placing.J) germ V Z w → 0 < w → ∀ {b : Deg K} {y I η}, IsInside (b - a) → Products.Lat.Divides Y y g (d' • g.1) → 0 ≤ I →
      (∀ e ≤ roundingFlawIndex d' (twistCount d'), w * genericSpanFlaw (Sites.inner ℛ) V x y g (b + e • g) ≤ I) → ray.cost * k * I < η →
      ∀ {𝕂 : Bool → ℕ → Type} [∀ e m, OpField (𝕂 e m)] [∀ e m, Algebra ℚ (𝕂 e m)] (ρ : ∀ e m, Strong.Rep (𝕂 e m) host.splits.ring) {𝕍 : ∀ e m, _}
        (chart : ∀ e m, Strong.Chart ((Sites.inner ℛ).acts host.splits J₀) (ρ e m).ψ (𝕍 e m)),
        (∀ e m, (chart e m).IsFull ∧ (ρ e m).bot = ⊥ ∧ (ρ e m).top = ⊤ ∧ ∃ θ : _ →+* 𝕂 e m, (ρ e m).ψ = θ.comp (host.splits.loc (cell e) m)) → ∀ {v : Bool → ℕ → ℝ},
        (∀ e, 𝔻.HasValues (R := fun m => (𝕂 e m)ᵐᵒᵖ) η (fun m => ((C.special host.splits.matrices (ρ e m) (chart e m) Z).mod ⊥).twist b) (v e)) →
        ∀ ε > 0, ∀ᶠ m in 𝔻.𝒰, |v true m - v false m| ≤ 2 * Generic.Scale.slack d' * η + ε := by
  obtain ⟨U₁, few, sub⟩ := Finer.FibreRefinement.exists_subquotient germ served.pencils clears ample fit start (𝒥.commutes Λ h dom R)
  obtain ⟨U₂, few', boxes⟩ := exists_boxes (R := ⊤) germ served.pencils clears full
  refine ⟨_, few.union few', fun V le count J₀ 𝕄 C Z w gives w0 b y I η inside div I0 flaws large 𝕂 _ _ ρ 𝕍 chart plain v values ε pos => ?_⟩
  obtain ⟨⟨J, off⟩, s, s0, deep, tilings⟩ := And.intro (Finer.FibreRefinement.exists_fresh count) served.tiled
  obtain ⟨Q, span, torsion, t⟩ := sub V (Set.subset_union_left.trans le) count J off
  obtain ⟨Φ⟩ := served.liftingCondition ((h.baseComparison₂ U Λ dom).off_free.mono_left (show Set.range (J.trans (h.baseComparison₂ U Λ dom).free) ⊆ _ from Set.range_comp_subset_range J (h.baseComparison₂ U Λ dom).free)) t
  have w1 : (0 : ℝ) < w := Nat.cast_pos.2 w0
  refine Φ.eventually_agree host placing s0 deep served.cont t served.legs served.rich ((boxes V (Set.subset_union_right.trans le) count off Q span torsion).1 t.inside) inside
    (fun _ _ => convex_window ray) div (fun e l => (le_div_iff₀' w1).2 (flaws e l)) (by positivity) served.pos tilings served.equal w1 (fun e m q => ?_)
    (by rwa [mul_div_cancel₀ _ w1.ne']) values pos
  obtain ⟨u, box, gauge⟩ := gives.boxes count off Q span torsion q (b := b) fun e => by convert inside.add (convex_window ray e.2) using 1; abel
  obtain ⟨whole, bot, top, same⟩ := plain e m
  exact ⟨_, _, inferInstance, inferInstance, u, box, gauge _ _ _ _ whole bot top same⟩

end FormsAsCovers.Summit.Prime.Yoneda

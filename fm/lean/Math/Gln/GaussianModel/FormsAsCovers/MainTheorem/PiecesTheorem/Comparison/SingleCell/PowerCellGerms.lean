import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.RichAlgebra.SubquotientHypotheses
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.RoundTests.EventualTwistsOfGerm
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.SingleCell.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.SingleCell.LinearDensityLimit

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
variable {p c' host placing 𝒥 R ray σ θ 𝒮 cell k}

theorem _root_.FormsAsCovers.Summit.Prime.Weight.graph_support {ψ : flow D.labels → ℝ} {δ : ℝ} {m : ℕ} (pos : 0 < δ)
    (deep : ∀ v, δ * ((exists_index Λ₀).choose * p.ψ v) ≤ m * (fdeg n * ψ (D.q v))) (σ) : D.q (p.graph σ) ∈ tsupport ψ :=
  have index : (0 : ℝ) < (exists_index Λ₀).choose := (NNReal.coe_nonneg _).lt_of_ne' (left_ne_zero_of_mul_eq_one (((exists_index Λ₀).choose_spec p.2 p.3).trans p.total))
  p.graph_mem ((isClosed_tsupport ψ).preimage D.q.2) (fun v ne => subset_tsupport ψ fun (e : ψ (D.q v) = 0) => by
    simpa [e] using (mul_pos pos (mul_pos index ((p.nonneg v).lt_of_ne' ne))).trans_le (deep v)) σ

set_option maxHeartbeats 3200000 in
theorem exists_tiedOnGerms [Generic.HasStandard (Y.all.axes K)] {cut : ∀ j, flow (𝒟 j).labels → ℝ} {lin : ∀ j, (Deg K → ℝ) →ₗ[ℝ] flow (𝒟 j).labels → ℝ}
    (pencils : Plane.HasPencils (T := h.baseComparison₂ U Λ dom) (𝒥.plane Λ h dom R))
    (liftingCondition : ∀ {J : Site ↪ Site} {𝓔 : Y.Sheaf K} {flat : Model.Over.Flat fun _ => 𝓔.M} {a o : Deg K} {ρ : _ → Deg K → Deg K → ℝ}, Disjoint (.range J) (h.baseComparison₂ U Λ dom).reserved →
    ∀ {Q : Subquotient flat J (nearSec (Finer.FibreRefinement.left Y J) (jetRing (Y := N.toOver) (Y₀ := Y) U.ι N.second R) ((Deg K).subtype ∘ₗ (h.baseComparison₂ U Λ dom).deg))},
      Q.IsTrue a o (h.baseComparison₂ U Λ dom) (jetRing (Y := N.toOver) (Y₀ := Y) U.ι N.second R) ρ → 
        ∃ Φ : RoundingInputs c' h dom 𝒥 R Q ray σ θ ⊤, ∀ j, HasLinear (Φ.cover j).C 𝔻 (Φ.cover j).j (1 / 32) σ (𝒮 j) (cut j) (lin j))
    (legs : AreLegs (l⁻¹ • ray.y) ((scale L / r 1)⁻¹ • ray.y') (h.baseComparison₂ U Λ dom)) (rich : HasUnits X) (finite : ∀ j, FiniteDimensional ℝ (𝒮 j)) (cont : ∀ j, ∀ f ∈ 𝒮 j, Continuous f)
    (smooth : ∀ j, Continuous (cut j)) (k0 : 0 < k) {s} (s0 : s ∈ Set.Ioc (0 : ℝ) 6)
    (deep : ∀ v, p.ψ v ≠ 0 → (exists_index Λ₀).choose * p.ψ v ≤ s * (fdeg n * (roof ((flow Λ₀).pos v) - 1))) {cell : (M.ground p.zone count apart).Cell tripleUltrafilter}
    (tilings : ∀ m : ℕ, ∀ γ > 0, ∀ᶠ j in atTop, ∀ ε > 0, Nonempty (Tiling p c' (θ j) host placing 𝒥 R cell m k ((m + 1) / s) ε γ)) {Θ : ℕ → ℕ → Transport.Test K}
    (means : ∀ m j χ, Θ m j χ = (l * (scale L / r 1))⁻¹ * integral ((M.hosts.banded p.zone).length (cell.slow m)) fun v => (cut j * lin j χ) ((𝒟 j).q (p.graph v)))
    (clears : (h.baseComparison₂ U Λ dom).Clears) : ∃ cost cost', ∀ o : Deg K, Limit.IsConvex o.1 → AllFit o (h.baseComparison₂ U Λ dom) →
      TiedOnGerms (T := h.baseComparison₂ U Λ dom) o (𝒥.plane Λ h dom R) (host.sites placing) (N.toLocal host.splits placing.J) cell 𝔻 g (l⁻¹ • ray.y) ((scale L / r 1)⁻¹ • ray.y') Θ cost cost' := by
  refine ⟨ray.cost * k, 4 * ⌈l⁻¹⌉₊ * (l * (scale L / r 1)) / Finer.boxSumErrorCostConstant d' (Generic.reach d') / (k * 6), fun o start fits 𝓔 flat a ν ℛ x germ tidy => ?_⟩
  obtain ⟨fit, ample⟩ := fits 𝓔 flat tidy
  obtain ⟨U₁, few, sub⟩ := Finer.FibreRefinement.exists_subquotient germ pencils clears (ample · · |>.1) fit start (𝒥.commutes Λ h dom R)
  obtain ⟨U₂, few', boxes⟩ := exists_boxes (R := ⊤) germ pencils clears (ample · · |>.2.1)
  refine ⟨_, few.union few', fun V le count J₀ 𝕄 C Z w gives w0 b y I η inside div I0 flaws large 𝕂 _ _ ρ 𝕍 chart plain v values J off => ?_⟩
  obtain ⟨Q, span, torsion, t⟩ := sub V (Set.subset_union_left.trans le) count J off
  refine ⟨_, _, _, Q, span, torsion, t, fun ε pos => ?_⟩
  obtain ⟨Φ, linear⟩ := liftingCondition ((h.baseComparison₂ U Λ dom).off_free.mono_left (show Set.range (J.trans (h.baseComparison₂ U Λ dom).free) ⊆ _ from Set.range_comp_subset_range J (h.baseComparison₂ U Λ dom).free)) t
  obtain ⟨⟨l0, l1⟩, ω, Q₀, modulus, -, reads⟩ := And.intro Φ.feeds.legs.1 (values.exists_isRead (ν := 0) tendsto_const_nhds)
  have := s0.1; have w1 : (0 : ℝ) < w := Nat.cast_pos.2 w0
  have one : (1 : ℝ) ≤ ray.N * ray.t * ray.b := one_le_mul_of_one_le_of_one_le ray.large.1
    (Nat.one_le_cast.2 (Nat.cast_pos.1 (pos_of_mul_pos_right ((Φ.cover 0).levels.bounds Φ.feeds).2.1 (zero_le_one.trans ray.large.1))))
  have key := Finer.FibreRefinement.eventually_linear (Q₀ := Q₀) (η := η) (r := w / (l * (scale L / r 1)) * (k * 6))
    (μ := fun j m f => w / (l * (scale L / r 1)) * integral ((M.hosts.banded p.zone).length (cell.slow m)) (f <| (𝒟 j).q <| p.graph ·))
    Φ.cover Φ.feeds Φ.mod t ray.slant.1 legs inside (SetLike.ext_iff.1 Φ.nef _) ray.slant.2 (fun _ k => k.imp_right (·.of_le (Φ.cover 0).levels.ample.nef inf_le_left)) div
    (fun e l => (le_div_iff₀' w1).2 (flaws e l)) (by positivity) linear (fun j f m => (smooth j).mul (cont j f m))
    (fun j m => isSpanned (𝒮 j) (Φ.cover j).C.supply (Φ.cover j).window.1 (cont j) (γ := ((𝒟 j).q <| p.graph ·)) ((𝒟 j).q.2.comp p.graph.2)
      (Weight.graph_support (div_pos (Nat.cast_add_one_pos 0) s0.1) (Φ.depth s0 deep j 0)) _ _ (smooth j)) one (by positivity) (fun m 𝓕 γ γ0 => by
      have rows {e} (k : e ∈ Generic.window (𝔻.κ m) (𝔻.h m) (Generic.reach d')) : IsInside (e + b - a) := by convert inside.add (convex_window ray k) using 1; abel
      choose u box gauge using fun q => gives.boxes count off Q span torsion q (b := b) fun e => rows e.2
      obtain ⟨δ, δ0, small⟩ := ((frequently_gt_nhds (0 : ℝ)).and_eventually (𝓕.eventually_all.2 fun q _ => ((continuous_const_mul (w / (l * (scale L / r 1)) * (l * (scale L / r 1)) *
        card ((Σ j, Fin (ν (q.a j + b))) ⊕ Σ j, Fin (ν (q.b j + b))))).tendsto' 0 0 (mul_zero _)).eventually_lt_const γ0)).exists
      obtain ⟨whole, bot, top, same⟩ := plain m
      exact (tilings m δ δ0).mono fun j tilings => Tiling.tiles tilings Φ.acts Φ.same Φ.mod t.le legs rich ((boxes V (Set.subset_union_right.trans le) count off Q span torsion).1 t.inside)
        (fun e k => add_assoc e b o ▸ t.good (rows k)) box (by positivity) (fun q => by rw [gauge q _ _ _ _ whole bot top same, div_mul_cancel₀ _ (by positivity)]) (Φ.full j)
        (Φ.order j) (Φ.cover j).window.1 m.succ_pos (by positivity) (Φ.depth s0 deep j m) (by grw [← s0.2]; exact le_of_eq (by push_cast; field_simp)) small)
    (lt_of_eq_of_lt (by rw [Finer.FibreRefinement.IsSuited.cost]; generalize (ray.N * ray.t * ray.b : ℝ) = u; generalize scale L / r 1 = w; field_simp; ring) large) modulus (reads.mono fun _ => And.left) pos
  rw [show ∀ x e l : ℝ, x * (η / e / (w / l * (k * 6))) = x * l / e / (k * 6) * η / w from fun _ _ _ => by simp only [div_eq_mul_inv, mul_inv, inv_inv]; ring] at key
  refine key.imp fun ω => .imp_right fun key => (key.and reads).mono fun m ⟨key, _, value⟩ => key.mono fun j key u mem => (key u mem).mono fun x key c e =>
    (key c e).imp fun T => .imp_right (le_of_eq_of_le (congrArg abs ?_))
  rw [value, means]; ring

end FormsAsCovers.Summit.Prime.Yoneda

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent QuaternionForms Grand Filter Powers FormsAsCovers.Near.Diagonal Prime.Yoneda FibreRefinement
open Grand.Limit (Divisors IsConvex units)
open Far.Wild.Base (chained)
open scoped Grand.Volume
variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (NumberField.RingOfIntegers (Fld n))] [FormsAsCovers.Graph.IsGauss (Fld n)] {𝓖 : Grand.Setting L n}
  {𝓗 : Grand.Setting L (Graph.base n)} {S₀ : Total.Surface L n} {T : Total 𝓖 𝓗 S₀} {a : T.IsFull} {F : CoverField L} {le : F.field ≤ S₀.F.field}
variable [Closed.IsCover F] {𝓣 : F.Two} {A : (T.toBase a).counted.Atlas} {𝒩 : Submodule ℝ (ℕ →₀ ℝ)} {𝓤 : Set ((chained T a).Place → ℝ)} {r : Fin 2 → ℚ} {Z : GaussianFoundations.Flow}
  {W : Integers.Cover (thetaCode L) Z} {Λ₀ : LanglandsGroupTheory.Labels W (Grand.Fld n)} {D : ℕ → LieCover Λ₀} {F' : CoverField L} [Closed.IsCover F']
  {S : Total.Surface L n} {T' : Total 𝓖 𝓗 S} {g : T.Hom T'} {b : T'.IsFull} {le' : F'.field ≤ S.F.field} {𝓣' : F'.Two} {G G'}
  {B : FormsAsCovers.Near.Diagonal.Base 𝓣 G} {B' : FormsAsCovers.Near.Diagonal.Base 𝓣' G'} {A' : (g.link a b).base.counted.Atlas} {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {π}
  {f : A.model.Lower X π} {K : (convex P).Convex} {i : Laurent.Op (Far.Const L) →ₒ Y.C} {M : ClosureSquareData i} {N : FinerBase (W' := (g.link a b).base.counted) (b.holds.restrict le' 𝓣') B' A' r Y M}
  {U : ConstantCompositum (toFn ((marked (W := (T.toBase a).counted) (a.holds.restrict le 𝓣)).flow r) f Y)} {E : M.CompositumEmbedding U.change} (𝒥 : Joint B N E) {Λ : (Prime.Yoneda.thin U.change B).Layout}
  {h : IsBase ((marked (W := (T.toBase a).counted) (a.holds.restrict le 𝓣)).flow r) B A} {dom : ∀ v, π (Prime.Yoneda.poles ((marked (W := (T.toBase a).counted) (a.holds.restrict le 𝓣)).flow r) v) ∈ Deg K}
  (R : (𝒥.finerBaseComparison₂ Λ).Trivial N.flat) {f' : A.model.Hom A'.model (g.link a b).pull} (same : f'.change = (g.link a b).hom.change)

include same in
set_option maxHeartbeats 800000 in
open FibreRefinement in
theorem IsMatched.exists_powerCell_comparison_data [NeZero d] (k : IsMatched le 𝓣 A 𝒩 𝓤) (fixes : ∀ s, Fixes B s) (rich : HasUnits X) (K0 : 0 ≤ K.1) {c} [HasPlainBands c]
    (above : IsAbove (chainOf (chained T a)) c (f.isPull.linear ∘ₗ lowering a)) {𝔻 : Summit.Generic.Scale ℕ (Y.all.rich K)} {roof bad e σ}
    (ray : FibreRefinement.IsSuited 𝔻 c roof bad e (lengths L n r).1 (FormsAsCovers.Near.Diagonal.scale L / r 1)) (isRoof : IsRoof roof σ) {J : Site ↪ Site}
    (off : Disjoint (.range J) (h.baseComparison₂ U Λ dom).reserved) {𝓔 : Y.Sheaf K} {flat : Model.Over.Flat fun _ => 𝓔.M} [Variety.Serves N.toOver.C U.F]
    {Q : Subquotient flat J (nearSec (FibreRefinement.left Y J) (jetRing (Y := N.toOver) (Y₀ := Y) U.ι N.second R) ((Deg K).subtype ∘ₗ (h.baseComparison₂ U Λ dom).deg))} {o o' ρ}
    (t : Q.IsTrue o o' (h.baseComparison₂ U Λ dom) (jetRing (Y := N.toOver) (Y₀ := Y) U.ι N.second R) ρ)
    {τ : ∀ j, _ → (FormsAsCovers.Close.flow (D j).labels → ℝ) →ₗ[ℝ] ℝ} {𝒮 : ∀ j, Submodule ℝ (FormsAsCovers.Close.flow (D j).labels → ℝ)}
    {cut : ∀ j, FormsAsCovers.Close.flow (D j).labels → ℝ} {lin : ∀ j, (Deg K → ℝ) →ₗ[ℝ] FormsAsCovers.Close.flow (D j).labels → ℝ}
    (covers : ∀ j, ∃ 𝓥 ⊆ 𝓤, HasLinearDensities (n := n) (P₀ := Only (unitsWithPowersOfTwo a 𝒩)) 𝔻 c (chainOf (g.link a b).base) (chainOf (chained T a)) 𝓥 (f.isPull.linear ∘ₗ lowering a)
      ((g.link a b).pull ∘ₗ lowering a) (τ j) roof σ bad (𝒮 j) (cut j) (lin j)) :
    ∃ Φ : RoundingInputs (chainOf (g.link a b).base) h dom 𝒥 R Q ray σ τ ⊤, ∀ j, HasLinear (Φ.cover j).C 𝔻 (Φ.cover j).j (1 / 32) σ (𝒮 j) (cut j) (lin j) := by
  obtain ⟨jets, O, 𝔸, α, φ, 𝕂, _, _, _, 𝕍, near, nef, ⟨moves⟩, mod, acts, last⟩ := k.exists_richAlgebra_module 𝒥 R same fixes rich K0 above ray.poles off t
  obtain ⟨feeds, both⟩ := last _ (Transport.IsAmple.smul (A := 𝔸) (h := e) (ray.ample.imp fun _ => .imp_right (nef.ge ·)) (relationDegreeBound_pos d))
  choose 𝓥 sub covers using covers
  choose ι 𝓑 𝒯 C j full order dense corner good wide ψ mem window band under using fun j => covers j 𝕂 𝔸 nef ⟨both.1, both.2, fun x m => both.3 x (sub j m)⟩
  have levels (i) := ray.levels feeds nef moves (fun _ => And.right) (good i) (wide i) (mem i) (band i) (isRoof.integral_le (window i).1 (under i · |>.2))
  exact ⟨{
    jets, O, 𝔸, α, φ, 𝕂, 𝕍, same := near, nef, mod, acts, feeds, full, order, high := (under · · |>.1)
    dense := fun i => let ⟨_, a, δ, test, eq, _, has, _⟩ := dense i; ⟨a, δ, test, eq, fun V tied => ⟨_, trivial, (has V tied).2⟩⟩
    cover := fun i => ⟨C i, j i, ψ i, corner i, window i, (levels i).1, (levels i).2⟩ }, dense⟩

end FormsAsCovers.Summit.Fibres.Finer

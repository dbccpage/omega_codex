import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Tilings.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Tilings.BoxIsTile
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Subquotient.BaseChains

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

variable [NeZero d'] {𝕂 R₀ ι' : Type} [Ring 𝕂] [Algebra ℚ 𝕂] [RamanujanBound.BigLength 𝕂] [Ring R₀] [RamanujanBound.BigLength R₀] {J : Site ↪ Site} {o z z' y y' : Deg K} {l : ℝ} {𝓔 : Y.Sheaf K}
  {flat : Model.Over.Flat fun _ => 𝓔.M} {O : Finer.Over (Y.all.deg K)} {𝕍 : RamanujanBound.GrMod O.deg (FormsAsCovers.GenericFibreTheory.Rational.Spaces 𝕂)} {p c' τ host placing 𝒥 R}
  {α : Finer.Acts N.toOver.all (Finer.fast c') (Finer.slow c') O (Y.all.cox K) y y'} {φ : O.B' →+* ℕ → Y.flat.Fn} {jets : Finer.Jets N.toOver.Ring Y.flat.Fn Y.all}

set_option maxHeartbeats 800000 in
theorem Tiling.tiles {cell m₀ k δ γ} (tilings : ∀ ε > 0, Nonempty (Tiling p c' τ host placing 𝒥 R cell m₀ k δ ε γ))
    (acts : ActsBy (J := J) (side := N.lowSide) z z' l (scale L / r 1) (h.baseComparison₂ U Λ dom) R α φ jets) {near} {Q : Subquotient flat J near} (same : jets.near = near) (mod : Q.IsModule O φ 𝕍)
    (sub : Q.K ≤ Q.N) (legs : AreLegs z z' (h.baseComparison₂ U Λ dom)) (rich : HasUnits X) (pure : Q.IsPure (T := h.baseComparison₂ U Λ dom) (𝒥.plane Λ h dom R)) {𝒲 : Set (Deg K)}
    (good : ∀ c ∈ 𝒲, c + o ∈ Q.good) {a b : Query (Y.all.deg K) 𝒲 → Type} [∀ q, Fintype (a q)] [∀ q, Fintype (b q)] {x : ∀ q, Matrix (a q) (b q) (N.ring host.splits placing.J)}
    (boxes : ∀ q, Q.Boxes (T := h.baseComparison₂ U Λ dom) (𝒥.plane Λ h dom R) (host.sites placing).toLink o q (x q)) {V₀ : RamanujanBound.GrMod (Y.all.deg K) (ModuleCat.{0} R₀)} {κ ρ : ℝ} (κ0 : 0 < κ)
    (gauge : ∀ q : Query _ 𝒲, q.gauge V₀ = κ * (l * (scale L / r 1)) * Mx.rk ((x q).map ((host.splits.loc cell m₀).comp (N.toLocal host.splits placing.J))))
    {𝔸 𝓡} {𝓑 : FormsAsCovers.Period.Boxes (Fld n) (flow D.labels) ι'} {𝒯} {C : Finer.Cover 𝕂 α 𝔸 𝓡 𝓑 𝒯} (whole : C.IsFull) (order : C.order = τ) {ψ} (wide : Profile ψ) {m : ℕ} (m0 : 0 < m)
    (δ0 : 0 < δ) (deep : ∀ v, δ * ((exists_index Λ₀).choose * p.ψ v) ≤ m * (fdeg n * ψ (D.q v))) (light : κ * m * (k / δ) ≤ ρ) {𝓕 : Finset (Query _ 𝒲)} {e}
    (three : ∀ q ∈ 𝓕, κ * (l * (scale L / r 1)) * card (b q ⊕ a q) * γ < e) :
    C.TilesTo ((RamanujanBound.GrMod.twistF O.deg _ o).obj 𝕍) 𝒲 ρ ψ m V₀ (fun G => κ * integral ((M.hosts.banded p.zone).length (cell.slow m₀)) (G <| D.q <| p.graph ·)) 𝓕 e := by
  obtain ⟨l0, l1⟩ := acts.legs.1
  refine whole.tiles l0 l1 m0 wide fun ε ε0 => ?_
  have small (c : ℝ) {ε} (p : 0 < ε) : ∀ᶠ η in nhdsWithin (0 : ℝ) (.Ioi 0), c * η < ε :=
    (((continuous_const_mul c).tendsto' 0 0 (mul_zero _)).eventually_lt_const p).filter_mono nhdsWithin_le_nhds
  obtain ⟨η, η0, one, two⟩ := (eventually_mem_nhdsWithin.and ((small 1 one_pos).and (small κ ε0))).exists
  obtain ⟨t⟩ := tilings η η0
  have ne : t.w * ∑ j ∈ t.J, ∫ v, t.ψ j v ≠ 0 := fun e => by
    have := t.means (φ := fun _ => 1) continuous_const (by simp)
    simp only [mul_one, e, sub_zero, integral_const, probReal_univ, one_smul, abs_one] at this; linarith
  have below (j : t.J) := p.le_of_lifted (t.tile j).profile wide (t.small j j.2).1 deep
  refine ⟨κ * t.w, mul_pos κ0 (t.nonneg.lt_of_ne' (left_ne_zero_of_mul ne)), t.J, inferInstance, (t.ψ ·), fun j q => scale L / r 1 * (∫ v, t.ψ j v) * Mx.rk ((x q).map (t.tile j).ρ) * l,
    fun j q => scale L / r 1 * (∫ v, t.ψ j v) * Mx.rk ((x (targets q)).map (t.tile j).ρ) * l, (Finset.nonempty_of_sum_ne_zero (right_ne_zero_of_mul ne)).to_subtype, ?_, fun q mem => ?_,
    fun G cont le => ?_, fun j => ⟨?_, (t.tile j).profile, (t.tile j).pos, below j⟩⟩
  · grw [← light, ← t.few, Fintype.card_coe]; exact le_of_eq (by ring)
  · refine le_trans ?_ (three q mem).le
    have pos : 0 < κ * (l * (scale L / r 1)) := by positivity
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left (t.ranks (x q)) pos.le).trans_eq (mul_assoc ..).symm)
    refine .trans ((abs_sub_comm ..).trans (congrArg _ ?_)) ((abs_mul ..).trans (congrArg₂ _ (abs_of_pos pos) rfl))
    rw [gauge, mul_sub, Finset.mul_sum, Finset.mul_sum]; exact congrArg _ (Finset.sum_congr rfl fun _ _ => by ring)
  · obtain ⟨G', cont, le, eq, on⟩ := p.exists_clipped δ0 deep cont le
    have (j : t.J) : ∫ v, t.ψ j v * G v = ∫ v, t.ψ j v * G' v := congrArg _ (funext fun v => (em (ψ v = 0)).elim
      (fun e => by rw [((t.tile j).profile.1 v).antisymm' (by simpa [e] using below j v)]; simp) fun e => by rw [eq v e])
    simp only [this, on, Finset.sum_coe_sort t.J fun j => ∫ v, t.ψ j v * G' v]
    grw [mul_assoc, ← mul_sub, abs_mul, abs_of_pos κ0, abs_sub_comm, t.means cont le, two.le]
  refine acts.isTile (even := (𝒥.isLine Λ).2) (sites := rfl) (j := 𝒥.j) (ψ := N.U.ι) (comp := fun _ => rfl) same mod sub legs rich (Finer.hasUnits_atlas A') pure good (t.tile j).reduces
    boxes (t.tile j).pos (fun ε pos => ?_) 𝓕
  obtain ⟨u, unit, a, b, tight, ties⟩ := (t.tile j).thetas pos
  refine ⟨_, unit, a, b, order ▸ tight, fun θ θ0 s unit sec => ?_⟩
  have pos (j) := (Rat.cast_pos (K := ℝ)).2 (N.pos j)
  specialize ties (θ.1 * r 0, θ.2 * r 1) ⟨mul_nonneg θ0.1 (pos 0).le, mul_nonneg θ0.2 (pos 1).le⟩ s unit
    (N.toOver.sec_le (sub_le_sub_right ((scales_flow _ N.pos).poles_eq θ).le _) sec)
  dsimp only at ties
  rw [mul_div_cancel_right₀ _ (pos 0).ne', mul_div_cancel_right₀ _ (pos 1).ne', mul_div_right_comm] at ties; exact ties

end FormsAsCovers.Summit.Prime.Yoneda

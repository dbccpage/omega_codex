import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.FinerCovers.JointAtlas
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Subquotient.JetAction

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Powers FormsAsCovers.Near FormsAsCovers.Near.Diagonal Model Model.Over Closed
open Grand.Limit (Divisors)
open OpHom (ofFEmb)
open scoped Grand.Volume
open FormsAsCovers.Summit.Fibres.Finer (Stage HasLines jetRing)

theorem ext_of_generates {K F E ι : Type} [OpField K] [OpField F] [OpField E] [Consts K F] [Serves K F] {x : ι → F} (h : Laurent.Generates (Sum.elim (emb K F) x)) {f g : F →ₒ E}
    (const : ∀ c, f (emb K F c) = g (emb K F c)) (same : ∀ i, f (x i) = g (x i)) : f = g := DFunLike.ext _ _ <|
  mem_of_generates h (A := f.toRingHom.eqLocus g.toRingHom) const (fun i γ => (f.map_smul' ..).trans ((congrArg _ (same i)).trans (g.map_smul' ..).symm))
    (fun u => Units.inv_unique (u₁ := u.map f.toMonoidHom) (u₂ := u.map g.toMonoidHom))
    (isClosed_eq (AddMonoidHomClass.isometry_of_norm _ f.rank_map).continuous (AddMonoidHomClass.isometry_of_norm _ g.rank_map).continuous)

variable {L : Lin} [World L] [Arith L] {F F' : CoverField L} {P P' P₁ : Type} {d d' : ℕ} [FormsAsCovers.Graph.Meets d P] [FormsAsCovers.Graph.Meets 1 P₁] [Divisors P'] {X : Model P' d'} {W : Counted P}
  {W' : Counted P₁} {𝓣 : F.Two} {𝓣' : F'.Two} {S : Set (Op F.lin)} {S' : Set (Op F'.lin)} {H : W.Holds 𝓣} {H' : W'.Holds 𝓣'} {B : FormsAsCovers.Near.Diagonal.Base 𝓣 S} {B' : FormsAsCovers.Near.Diagonal.Base 𝓣' S'} {A : W.Atlas}
  {A' : W'.Atlas} {r : Fin 2 → ℚ} {Y : X.Over} {i : Op (Far.Const L) →ₒ Y.C} {M : ClosureSquareData i} {pull : (P → ℝ) → P' → ℝ} {f : A.model.Lower X pull} {K : (convex P').Convex}
  [IsCover F] [IsCover F'] {N : FinerBase H' B' A' r Y M} {U : ConstantCompositum (toFn ((marked H).flow r) f Y)} {E : M.CompositumEmbedding U.change} (𝒥 : Joint B N E) (Λ : (thin U.change B).Layout)
  (h : IsBase ((marked H).flow r) B A) (dom : ∀ v, pull (poles ((marked H).flow r) v) ∈ Deg K) (R : (𝒥.finerBaseComparison₂ Λ).Trivial N.flat) {π : (P → ℝ) → P₁ → ℝ} (g : A.model.Lower A'.model π)

namespace Joint

variable (N U) in
theorem serves : Serves N.toOver.C U.F := inferInstanceAs (Serves Y.C U.F)

abbrev stage : Stage (𝒥.finerBaseComparison₂ Λ) := ⟨_, N.flat, N.second, R, (𝒥.isLine Λ).2, N.tidy.thick, N.big, N.base.big⟩

theorem commutes : haveI := serves N U; ∀ y ∈ jetRing (Y := N.toOver) (Y₀ := Y) U.ι N.second R, ∃ z, Yoneda.up U.ι z = y ∧ ∀ᶠ u in atTop, (𝒥.plane Λ h dom R).Commutes (T := h.baseComparison₂ U Λ dom) .univ u z :=
  haveI := serves N U; fun y m => ((𝒥.stage Λ R).commutes (Y₀ := Y) U.ι y m).imp fun _ k => ⟨k.1, k.2.mono fun _ c => { c with }⟩

structure IsLink : Prop where
  hom (s) : g.change.hom ((marked H).hom s) = (marked (H'.restrict 𝒥.le 𝓣)).hom s
  half (j) : π (W.val · (H.half j)) = (W'.val · (H'.half j))

namespace IsLink
variable {𝒥 g} (k : 𝒥.IsLink g)
include k

theorem flowed (s) : g.change.hom (((marked H).flow r).hom s) = ((marked (H'.restrict 𝒥.le 𝓣)).flow r).hom s :=
  (congrArg g.change.hom ((scales_flow H N.pos).hom s)).trans ((k.hom _).trans ((scales_flow (H'.restrict 𝒥.le 𝓣) N.pos).hom s).symm)

theorem poles_eq (v) : π (poles ((marked H).flow r) v) = poles ((marked H').flow r) v := funext fun p => by
  have e (j) := (congrFun (k.half j) p).symm
  rw [(scales_flow H N.pos).poles_eq, (scales_flow H' N.pos).poles_eq]
  obtain ⟨q, l⟩ | l := g.isPull.apply p <;> simp [poles, e, l]

theorem low (v) : π (poles ((marked H).flow r) v) ∈ Deg N.K := k.poles_eq v ▸ N.low v

set_option maxHeartbeats 800000 in
abbrev beside : Fibres.Finer.Beside f g Y where
  F := N.side.F
  change := N.toOver.change
  same a := by
    obtain ⟨a, rfl⟩ := ((marked H).flow r).onto a
    have e : g.change.j (((marked H).flow r).consts a) = ((marked (H'.restrict 𝒥.le 𝓣)).flow r).consts a := (emb W'.K W'.F).injective <| (g.change.const _).symm.trans <|
      (congrArg g.change.hom (((marked H).flow r).hom_const a).symm).trans ((k.flowed _).trans (Marked.hom_const _ a))
    exact (congrArg N.toOver.change.j e).trans (((UltraPower.diag late).comp (UltraPower.diag late)).injective congr($(𝒥.uncovered.j_eq.trans U.j_eq.symm) a))
  lines := by
    suffices ∀ Z' : A'.model.Over, (∃ Z : A'.model.Over, Z.flat = Z') → HasLines ((Hom.refl A'.model).lower.under Z') from this _ N.isFlat
    rintro _ ⟨Z, rfl⟩ K _; exact exists_second ((Hom.refl A'.model).lower.under Z) K

set_option maxHeartbeats 800000 in
theorem beside_tie_eq_tie : k.beside.finerBaseComparison h Λ k.low = 𝒥.finerBaseComparison₂ Λ := by
  have same {D D' : Degrees N.K} {ι ι' : U.F →ₒ N.toOver.Fn} {a a' b b'} (d : ∀ v, (D.deg v).1 = D'.deg v) (e : ι = ι') :
      Thin.Layout.comparisonOfPacking (Y := N.toOver) Λ D (ι := ι) a b = Thin.Layout.comparisonOfPacking (Y := N.toOver) Λ D' (ι := ι') a' b' := by
    obtain ⟨D⟩ := D; obtain ⟨D'⟩ := D'
    obtain rfl : D = D' := LinearMap.ext fun v => Subtype.ext (d v)
    subst e; rfl
  exact same (D := h.degrees g k.low) (ι := (k.beside.square U).ι)
    (b := fun _ _ p l ε z => (h.hasNearSectionPacking_base (k.beside.square U) p l ε z).mono fun _ => .imp fun _ => cleared_under g k.beside.model) k.poles_eq
    (ext_of_generates U.generates (fun a => ((k.beside.square U).const a).trans (𝒥.uncovered.const a).symm) fun s =>
    ((k.beside.square U).same s).trans ((congrArg (N.toOver.embed <| N.toOver.change.hom ·) (k.flowed s)).trans (𝒥.ι_hom s).symm))

theorem stage {p : ∀ T : NearSectionPair (Y := N.toOver) N.K Λ.exchange, Stage T → Prop} (all : ∀ S, p (k.beside.finerBaseComparison h Λ k.low) S) : p _ (𝒥.stage Λ R) :=
  (congrArg (fun T => ∀ S, p T S) (k.beside_tie_eq_tie Λ h)).mp all _

end IsLink
end Joint
end FormsAsCovers.Summit.Prime.Yoneda

import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.FinerBases.Stage
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.SingleCell.ApproximateSections

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Powers FormsAsCovers.Near FormsAsCovers.Near.Diagonal Model Model.Over Closed
open Grand.Limit (Divisors)
open OpHom (ofFEmb)
open scoped Grand.Volume
open FormsAsCovers.Summit.Fibres.Finer (Stage HasLines jetRing)
variable {L : Lin} [World L] [Arith L] {F F' : CoverField L} {P P' P₁ : Type} {d d' : ℕ} [FormsAsCovers.Graph.Meets d P] [FormsAsCovers.Graph.Meets 1 P₁] [Divisors P'] {X : Model P' d'} {W : Counted P}
  {W' : Counted P₁} {𝓣 : F.Two} {𝓣' : F'.Two} {S : Set (Op F.lin)} {S' : Set (Op F'.lin)} {H : W.Holds 𝓣} {H' : W'.Holds 𝓣'} {B : FormsAsCovers.Near.Diagonal.Base 𝓣 S} {B' : FormsAsCovers.Near.Diagonal.Base 𝓣' S'} {A : W.Atlas}
  {A' : W'.Atlas} {r : Fin 2 → ℚ} {Y : X.Over} {i : Op (Far.Const L) →ₒ Y.C} {M : ClosureSquareData i} {pull : (P → ℝ) → P' → ℝ} {f : A.model.Lower X pull} {K : (convex P').Convex}
  [IsCover F] [IsCover F'] {N : FinerBase H' B' A' r Y M} {U : ConstantCompositum (toFn ((marked H).flow r) f Y)} {E : M.CompositumEmbedding U.change} (𝒥 : Joint B N E) (Λ : (thin U.change B).Layout)
  (h : IsBase ((marked H).flow r) B A) (dom : ∀ v, pull (poles ((marked H).flow r) v) ∈ Deg K) (R : (𝒥.finerBaseComparison₂ Λ).Trivial N.flat) {π : (P → ℝ) → P₁ → ℝ} (g : A.model.Lower A'.model π)
namespace Joint

set_option maxHeartbeats 1000000 in
theorem exists_line : ∃ Γ, (𝒥.plane Λ h dom R).IsLine (T := h.baseComparison₂ U Λ dom) Γ := by
  have := serves N U
  exact ⟨NearSectionPair.Trivial.standard (Y := N.toOver) R (𝒥.isLine Λ).2, fun {D _ _} k => Plane.jets_of (T := h.baseComparison₂ U Λ dom) (𝒥.plane Λ h dom R) D.cast_nonneg k.mem k.lies k.poly k.eq,
    fun D _ a b => NearSectionPair.Trivial.jets_of_ratios (Y := N.toOver) R (𝒥.isLine Λ).2 N.base.big D.cast_nonneg a b⟩

end Joint
end FormsAsCovers.Summit.Prime.Yoneda

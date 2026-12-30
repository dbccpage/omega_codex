import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Labels.QuotientReading
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.SingleCell.LineDegrees
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.SingleCell.RoundComparison

set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Prime.Term
open QuaternionForms hiding len img
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Variety Powers Closed
variable {P ι : Type} [Limit.Divisors P] {d : ℕ} [NeZero d] {X : Model P d} {H : (convex P).Convex} {F : Products.Lat.Frame ι X H} {E : Products.Lat.Stage F} {h : Ends.Ready E}
  {ν ν' : Products.Lat.Mult ι} {P₀ : Type} [FormsAsCovers.Graph.Meets 1 P₀] {𝕃 : Lin} [World 𝕃] [Arith 𝕃] {W : Counted P₀} {A : W.Atlas} {pull : (P₀ → ℝ) → P → ℝ} {f : A.model.Lower X pull}
  {𝔽 : CoverField 𝕃} [IsCover 𝔽] {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ] {z : Zone (Weil 𝕃) Γ} {rows shared : Set Site}
  {count : (rows ∪ shared).Countable} {apart : Disjoint rows shared} {inf : rows.Infinite} {J : Job h ν ν'} {κ : Type} [Fintype κ] {θ₀ γ₀ : ℝ} {D steps b N : ℕ} [NeZero N] {n : ι}
  {i : Op (Far.Const 𝕃) →ₒ (E.Y n).C} {home : Yoneda.ClosureSquareData i} {Φ : Floor H f home 𝔽} (T : J.Data z count apart inf κ θ₀ γ₀ D steps b n Φ)

set_option maxHeartbeats 1600000 in
theorem Job.Data.exists_tied {aim : T.bed.AdaptedRay N} {c u v θ} (three : 2 < d) (flat : ∃ Z : X.Over, Z.flat = E.Y n) (fixes : ∀ s, Yoneda.Fixes Φ.B s)
    (div : ∀ k : ℕ, Yoneda.Divides Φ.holds A (1 / (k + 1)) (T.degrees k)) (clears : Φ.baseComparison₃.Clears)
    (tied : Fibres.Finer.IsTiedTo (Φ.sites z count apart inf) (home.inner 𝔽 z count apart) c aim.Ξ.D aim.Θ.𝔹.h u v θ) (ray : Fibres.Finer.FibreRefinement.IsPencilRay Φ.baseComparison₃ aim.Ξ.ray u v) (k : ℕ) :
    ∃ dividingLine : T.V.StandardDividingLine T.degrees, aim.IsTied (home.inner 𝔽 z count apart) dividingLine.line c k u v θ := by
  obtain ⟨Ω, _, ψ, plane, 𝓢, loc, cost, cost', pencils, ⟨within, Ψ, j, comp, val, bounds, ring⟩, germs, line, own⟩ := tied
  obtain ⟨-, x, δ, slow⟩ : Generic.IsPencil (E.Y n).flat (Φ.baseComparison₃.deg (0, 1)) := by simpa [Yoneda.axis] using Φ.base.isPencil Φ.U Φ.Λ Φ.dom (E.Y n).flat 1 one_pos
  have high : Limit.IsConvex (k • J.𝔥 n + Ends.corner F J.g n (Φ.baseComparison₃.legs true) - Φ.baseComparison₃.deg 1).1 := by
    rw [add_sub_assoc]; exact Limit.IsConvex.add ((convex P).Convex.nsmul_mem (J.ample n).2.1.nef k) T.high
  have fit := Fibres.Finer.FibreRefinement.allFit plane (Φ.sites z count apart inf) (Φ.base.hasPencils Φ.U Φ.Λ Φ.dom) pencils (Fibres.Finer.isLeg_deg_fst_and_snd Φ.base Φ.U Φ.Λ Φ.dom) F.big slow high
  have field : Fibres.Finer.FibreRefinement.IsEmbeddedBoundedField plane (Φ.sites z count apart inf) loc _ Ψ j := ⟨within, comp, val, bounds, ring, pencils, clears⟩
  have : Yoneda.IsChain (E.Y n) (J.ω.deg d (J.𝔥 n)) := by rw [J.ω.deg_eq]; exact T.isChain three
  exact ⟨T.V.dividingLineOf flat rfl fixes own within div, ray, fit, Ω, _, ψ, plane, 𝓢, loc, Ψ, j, cost, cost', field, field.agree own _ _,
    germs _ (by rw [← sub_add_cancel (k • J.𝔥 n + _)]; exact high.add (Φ.baseComparison₃.isConvex zero_le_one)) fit⟩

end FormsAsCovers.Summit.Prime.Term

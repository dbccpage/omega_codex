import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Tower.Groups
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.AllCovers.InvariantBoxes

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Laurent Filter Topology Powers Closed MeasureTheory
open Grand (Arith thetaCode HasField Fld)
open FormsAsCovers.Close (flow)
variable {L L' Ω : Lin} [World L] [Arith L] {Z : GaussianFoundations.Flow} {W : Integers.Cover (thetaCode L) Z} {n : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (NumberField.RingOfIntegers (Fld n))]
  [FormsAsCovers.Graph.IsGauss (Fld n)] {Λ : LanglandsGroupTheory.Labels W (Fld n)} [World L'] [GaussianFoundations.Sheaves L'] [Places L'] [Tensor Ω] [Complete Ω] [Products Ω] {R : Realisation (absolute L) L'} {k : SubField Ω}
  {σ : SitedFieldEmbedding (CoverField.closure L).Sq Ω} {D : ℕ → LieCover Λ} {F : CoverField L} (h : LieCover.Exhausts D F) (p : Weight Λ) (H : ContainsCurveConstants R k σ)
include h

theorem _root_.FormsAsCovers.Summit.LieCover.Exhausts.eventually_twist [Grand.Volume.Exact k] {V : Lin} [Tensor V] [Complete V] [Products V] (M : (H.banded p.zone).Rep V) {r m ε}
    (below : (H.banded p.zone).Below r m (‖M.ρ ·‖)) (pos : 0 < ε) :
    ∀ᶠ j in atTop, ∀ g ∈ p.group H (D j), ∀ y : (H.banded p.zone).ring, square F k σ y.1.graph → |‖M.ρ y‖ - ‖(M.twist g).ρ y‖| ≤ ε := by
  obtain ⟨O, near, isOpen, one⟩ := eventually_nhds_iff.1 (below.eventually_twist pos)
  refine (h.eventually_group p H (isOpen.mul_right (t := (H.action p.zone).fixing (square F k σ))) (Set.subset_mul_right _ one)).mono fun j sub g mem y lies => ?_
  obtain ⟨v, small, u, fixes, rfl⟩ := sub mem
  have fix : (H.banded p.zone).act u y = y := Laurent.Op.graph_inj.1 ((Laurent.graph_ofFEmb ..).trans (((H.action p.zone).fixing (square F k σ)).inv_mem fixes lies))
  have e : (H.banded p.zone).act (v * u) y = (H.banded p.zone).act v y := by rw [Banded.act_mul, fix]
  rw [show (M.twist (v * u)).ρ y = (M.twist v).ρ y from congrArg M.ρ (Subtype.ext e)]; exact near v small y

end FormsAsCovers.Summit.Prime

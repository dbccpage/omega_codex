import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankAgreement.TermRays
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Tower.BaseIsCover

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Total
open GaussianFoundations GaussianFoundations.Galois Grand Filter FormsAsCovers.Period FormsAsCovers.Powers FormsAsCovers.Cover.Model Square Total.Core NumberField FormsAsCovers.Summit.Prime FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations.Laurent (Op Products)
open FormsAsCovers.Cover.ClassField (sqMap)
open FormsAsCovers.Period.Over (extra)
open scoped Grand.Volume

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] [FormsAsCovers.Graph.IsGauss (Fld n)] {𝓖 : Grand.Setting L n}
  {𝓗 : Grand.Setting L (FormsAsCovers.Graph.base n)} {S : Surface L n} (T : Total 𝓖 𝓗 S) (full : T.IsFull)

omit [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] [FormsAsCovers.Graph.IsGauss (Fld n)] in
theorem exists_names₂ (χ) : ∃ x, S.HasUnitMatrices le_rfl x χ := ⟨S.unit χ, fun H m => by simpa only [emb_sqMap_refl, InvertibleMatrixClass.matrixClass_rep] using S.isUnits.agrees_rep χ H m⟩

open FormsAsCovers.Near FormsAsCovers.Near.Diagonal FormsAsCovers.Summit.Model FormsAsCovers.Summit.Model.Over in
set_option maxHeartbeats 1600000 in
theorem eventually_further {F : CoverField L} [Summit.Closed.IsCover F] (le : F.field ≤ S.F.field) (𝓣 : F.Two) (names : ∀ χ, ∃ x, S.HasUnitMatrices le x χ) :
    ∀ᶠ A in (T.toBase full).counted.aligned, ∀ {V} {B : FormsAsCovers.Near.Diagonal.Base 𝓣 V} {H : Marked _ (T.toBase full).counted} {ρ} (h : IsBase H B A),
      H.Scales (full.holds.restrict le 𝓣) ρ → (∀ s, Fixes B s) → ∀ {K₀ : (convex _).Convex}, A.model.IsBig K₀ → (∀ v, Yoneda.poles H v ∈ Deg K₀) →
      ∀ {P : Type} [Limit.Divisors P] {d} {X : Model P d} {pull} {f : A.model.Lower X pull} {Y : X.Over} {π : P → T.P},
      (∀ χ, pull (fun p => extra (T.place p.1).2 χ) = fun p => extra (T.place (π p)).2 χ) → ∀ {j : Laurent.OpHom (Op (Grand.Far.Const L)) Y.flat.C} {home : ClosureSquareData j}
        (U : ConstantCompositum (toFn H f Y.flat)) (Λ : (thin U.change B).Layout) {K} (dom : ∀ v, pull (Yoneda.poles H v) ∈ Deg K) (_ : home.CompositumEmbedding U.change) {G : Type} [Group G]
        [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] (_ : Zone (Weil L) G) {rows shared : Set Site}, (rows ∪ shared).Countable → Disjoint rows shared → rows.Infinite →
      ∀ u ∈ Submodule.span ℚ (.range fun i p => extra (T.place (π p)).2 (.single i 1)), ∃ (k : ℕ) (ζ : X.E k), (X.val k · ζ) = u ∧ ∃ x, (h.baseComparison₂ U Λ dom).IsMonomial ζ x := by
  choose x agree using fun q : ℕ →₀ ℚ => names (-q.sum fun i t => t • .single i 1)
  filter_upwards [T.eventually_absorbs_all full le 𝓣 agree] with A absorbs
  intro V B H ρ h scales fixes K₀ big low P _ d X pull f Y π up j home U Λ K dom E G _ _ _ _ _ z rows shared count apart inf u mem
  obtain ⟨q, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 mem
  obtain ⟨D, g, a, tidy⟩ := exists_tidy (Free.sheaf (f.under Y) (inv_pos.2 h.big) K₀)
  obtain ⟨_, γ, b, -⟩ := exists_tidy (Free.sheaf (f.under Y) one_pos K₀)
  obtain ⟨flat⟩ : Nonempty (Model.Over.Flat fun _ => D.M) := nonempty_flat big (fun a => (ENNReal.exists_nat_gt (D.plain.isOver a).finite).imp fun _ l _ => l.le) tidy.thick
  obtain ⟨line, even⟩ := (h.lowPencils U Λ low).isLine (E := D) flat big h.big tidy ((Yoneda.hasSectionRanks_sheaf _ _ K₀).of_iso g a.iso) fun p => by
    rw [(h.lowPencils U Λ low).vol_eq rfl ((Yoneda.hasSectionRanks_sheaf _ one_pos K₀).of_iso γ b.iso) p, mul_comm]; exact mul_inv_cancel_right₀ h.big.ne' _
  obtain ⟨R⟩ := line.nonempty_trivial (h.sites U Λ dom E z count apart inf).order
  obtain ⟨k, ζ, val, mono, -⟩ := h.exists_poles (hosts := home.hosts) (z := z) (x := (x q)⁻¹) scales fixes (by rw [inv_inv]; exact absorbs q) U Λ low R even dom
  refine ⟨k, ζ, val.trans (.trans (congrArg pull (funext fun p => (T.val_square full ..).trans (by simp))) ((up (q.sum fun i t => t • .single i 1)).trans (funext fun p => ?_))), mono⟩
  simp only [Finsupp.sum, map_sum, Finset.sum_apply, map_rat_smul, Pi.smul_apply]

end FormsAsCovers.Summit.Total

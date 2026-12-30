import Gln.GaussianModel.SteinbergRankThree.Generation.Uniformity.Main
import Gln.GaussianModel.SteinbergRankThree.Generation.Transfer.Main
import Gln.GaussianModel.SteinbergRankThree.Frames.ReaderField.Symmetries
import Gln.GaussianModel.SteinbergRankThree.Frames.ReaderField.Equicontinuity
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.FaithfulAction
import Gln.GaussianModel.SteinbergRankThree.Lamination.Diagonals.FrameBoxes

namespace SteinbergRankThree.GenericPointFieldData
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Coordinates Filter Topology
open scoped MatrixGroups

variable [Datum] {Z : GaussianFoundations.Flow} {σ : Scale} {M K : Lin} [Tensor M] [Complete M] [IsRich M] [Tensor K] [ValuedField K] [AdicField σ K]
  {W : Weil Z} {ρ : Action Z M} {j : SitedFieldEmbedding M K} {S₀ : Surface K 𝔾 Lam.Point} (R : GenericPointFieldData W ρ j S₀)

theorem tame (q h) : R.symmetries.Tame (R.gen (q, 0, h)) := by
  refine ⟨R.bounded _, fun ε p => ?_⟩
  obtain ⟨𝒦, c, k⟩ := R.exists_compact_Fr (q, 0, h)
  obtain ⟨C, t⟩ := Presents.tame R.presents R.under (q.1.map j) c
  refine (Eventually.curry (c.mem_prod_nhdsSet_of_forall fun g m => ?_) (p := fun x : Profile 𝔾 × Addrˣ =>
    ∀ s, (R.v.jetGauge (Real.exp s * C) (Real.exp s • x.1)).IsBoundedOnFrames (R.gen (q, s, x.2)) ε)).mono fun β b => ⟨C, fun s => ?_⟩
  · have r : 0 < ε / 3 := by positivity
    filter_upwards [((t g m).jets r).prod_mk (R.eventually_dist_gen q g r)] with x a s
    exact ((a.1 s).jets_near (R.hasValue (q, s, x.2)).field ((dist_comm ..).trans_le (a.2 s))).mono (by linarith)
  · obtain ⟨g, m, e⟩ := k s
    rw [zero_add] at e
    exact (congrArg (Surface.Var.Gauge.IsBoundedOnFrames _ · ε) e).mpr (b.self_of_nhdsSet g m s)

theorem generates : R.symmetries.Generates := by
  refine R.symmetries.generates_of_tame (R.e.boxed R.image_eq (Lam.boxed S₀ R.lam).full)
    (CoordinateGeneration.hasTests_generic_point (fun _ m => R.lam ▸ m) R.e R.v R.const_eq.ge (R.frames_eq.trans R.image_eq).le) (fun w p => ?_) ?_ ?_
  · obtain ⟨T, m, rfl⟩ := S₀.exists_frame p
    obtain ⟨U, c, r, -⟩ := T.exists_copy_on (Set.infinite_univ (α := Site))
    have u : U ∈ S₀.full.frames := ⟨T, m, c⟩
    exact ⟨_, R.under.frames u, (R.e.width_eq u).trans c.width, eq_of_le_of_rk_le le_top (by simp [R.e.space_eq u, r])⟩
  · let s : SL(3, ℝ) := ⟨Matrix.transvection 0 1 1, by simp⟩
    obtain ⟨w⟩ : Nonempty (NumberField.InfinitePlace E) := inferInstance
    refine ⟨_, ⟨G.real fun _ => s, rfl⟩, fun e => ?_⟩
    have := congr((G.realPart $(G.isOpenEmbedding_toGt.injective (e.trans (map_one _).symm)) w).1 0 1)
    rw [G.realPart_real] at this; simp [s, Matrix.transvection] at this
  · rintro _ ⟨g, rfl⟩ n
    obtain ⟨T, ⟨F, -⟩, -⟩ := R.lam ▸ S₀.exists_frame one_pos
    obtain ⟨q, m, k, h⟩ := Presents.exists_act_ne R.presents (R.lam ▸ S₀.subset_full) F.label R.under R.readBy R.basic (g := g) fun e => n (by simp [e])
    exact ⟨_, R.tame ⟨q, m⟩ k, by simpa [gen, reader] using h⟩

end SteinbergRankThree.GenericPointFieldData

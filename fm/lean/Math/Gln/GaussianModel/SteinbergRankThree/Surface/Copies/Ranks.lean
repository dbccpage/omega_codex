import Gln.GaussianModel.SteinbergRankThree.Surface.Copies.ProductIsomorphism
import Gln.GaussianModel.SteinbergRankThree.Surface.Copies.CommonExpression
import Gln.GaussianModel.SteinbergRankThree.Surface.Copies.Ultraproducts
noncomputable section
namespace SteinbergRankThree.Frame
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Maass.Copying SteinbergRankThree.Copying Filter Topology Finset

variable {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] {G : HaarGroup} {P I J ι κ : Type} [MulAction G P] [Finite ι] [Finite κ] {R : Set Site} {ε : ℝ}
  {T U : I → Frame Ω G P} {X Y X' Y' : Ω.Sub ι}

theorem AreCopies.map (h : AreCopies T U R) (j : SitedFieldEmbedding Ω Ω') : AreCopies (fun i => (T i).map j) (fun i => (U i).map j) R :=
  ⟨fun i => (h.copy i).map j, h.left, h.right, h.countable, h.off⟩

theorem IsCopy.single {T U : Frame Ω G P} (h : T.IsCopy U) : AreCopies (fun _ : Unit => T) (fun _ => U) ∅ :=
  { copy _ := h, left := Subsingleton.pairwise, right := Subsingleton.pairwise }

theorem IsCopy.pair {T U T' U' : Frame Ω G P} (h : T.IsCopy U) (h' : T'.IsCopy U') (d : Disjoint T.sites T'.sites) (d' : Disjoint U.sites U'.sites) :
    AreCopies ![T, T'] ![U, U'] ∅ where
  copy := by simp [Fin.forall_fin_two, h, h']
  left := by simp [Pairwise, Fin.forall_fin_two, d, d.symm]
  right := by simp [Pairwise, Fin.forall_fin_two, d', d'.symm]

variable [Complete Ω]

theorem AreCopies.symm (h : AreCopies T U R) : AreCopies U T R := ⟨fun i => (h.copy i).symm, h.right, h.left, h.countable, fun i => (h.off i).symm⟩

variable [IsRich Ω]

theorem AreCopies.diag (h : AreCopies T U R) : AreCopies T T R := ⟨fun _ => .refl _, h.left, h.left, h.countable, fun i => ⟨(h.off i).1, (h.off i).1⟩⟩

theorem AreCopies.move (h : AreCopies T U R) {g : Equiv.Perm Site} (f : ∀ s ∈ R, g s = s) : AreCopies T (fun i => (U i).move g) R :=
  ⟨fun i => (h.copy i).trans (.move _ g), h.left, fun _ _ n => (Set.disjoint_image_iff g.injective).2 (h.right n), h.countable,
    fun i => ⟨(h.off i).1, Site.image_of_fix f ▸ (Set.disjoint_image_iff g.injective).2 (h.off i).2⟩⟩

variable [Fintype I]

omit [Complete Ω] [IsRich Ω] in
theorem AreCopies.exists_move (h : AreCopies T U R) :
    ∃ g : Equiv.Perm Site, (∀ s ∈ R, g s = s) ∧ Separate T (fun i => (U i).move g) ∧ Separate U fun i => (U i).move g := by
  obtain ⟨g, f, d⟩ := exists_copy h.countable (Set.countable_iUnion fun i => (U i).countable)
    (Set.countable_iUnion fun i => (T i).countable.union (U i).countable) (Set.disjoint_iUnion_right.2 fun i => (h.off i).2)
  simp only [Set.image_iUnion, Set.disjoint_iUnion_left, Set.disjoint_iUnion_right, Set.disjoint_union_left] at d
  exact ⟨g, f, fun _ _ _ => (d ..).1, fun _ _ _ => (d ..).2⟩

omit [Complete Ω] [IsRich Ω] in
theorem rk_joint (d : Pairwise fun i j => Disjoint (T i).sites (T j).sites) : rk (joint T) = (∏ i, (T i).unit) * ∏ i, (T i).width ^ 2 := by
  simp only [rk_inf_eq_prod fun i j n => On.indep (T i).on_space (T j).on_space (d n), rk_space, prod_mul_distrib]

namespace Matching
variable (m : Matching T U R)
omit [IsRich Ω]
set_option linter.unusedSectionVars false

theorem indep (s : Same T U R X Y) : Indep X m.all.Q ∧ Indep Y m.all.Q' :=
  ⟨On.indep (s.on Set.subset_union_left fun i _ x => .inr (Set.mem_iUnion_of_mem i (.inl x))) m.all.on_Q m.disjoint,
    On.indep (s.symm.on Set.subset_union_left fun i _ x => .inr (Set.mem_iUnion_of_mem i (.inr x))) m.all.on_Q' m.disjoint⟩

theorem ne_zero : rk m.all.Q ≠ 0 ∧ rk m.all.Q' ≠ 0 :=
  have p := Copying.rk_pos.2 m.all.ne
  ⟨((p.trans_eq (rk_target m.all.iso)).trans_le (rk_mono inf_le_right)).ne', (p.trans_le (rk_mono inf_le_right)).ne'⟩

theorem abs_le (s : Same T U R X Y) :
    |rk (X ⊓ (joint T).pow ι) / rk (joint T) - rk (Y ⊓ (joint U).pow ι) / rk (joint U)| ≤ miss m.all.Θ X Y := by
  have a := m.indep (s.inf (Same.spaces univ).pow)
  have b := m.indep (.spaces univ)
  have := abs_le_miss m.all.iso X Y
  rwa [inf_pow_inf, inf_pow_inf, rk_inf_pow a.1, rk_inf_pow a.2, b.1.rk_inf, b.2.rk_inf, mul_div_mul_right _ _ m.ne_zero.1,
    mul_div_mul_right _ _ m.ne_zero.2] at this

theorem miss_le (s : Same T U R X Y) (s' : Same T U R X' Y') :
    miss m.all.Θ X Y ≤ miss m.all.Θ X' Y' + (dist X X' / rk (joint T) + dist Y Y' / rk (joint U)) := by
  have a := m.indep (s.inf (Same.spaces univ).pow)
  have a' := m.indep (s'.inf (Same.spaces univ).pow)
  have b := m.indep (.spaces univ)
  have := Copying.miss_le m.all.iso X Y X' Y'
  simp only [inf_pow_inf] at this
  rw [dist_inf_pow a.1 a'.1, dist_inf_pow a.2 a'.2, b.1.rk_inf, b.2.rk_inf, mul_div_mul_right _ _ m.ne_zero.1, mul_div_mul_right _ _ m.ne_zero.2] at this
  linarith [div_le_div_of_nonneg_right (dist_inf_right_le X X' ((joint T).pow ι)) (rk_nonneg (joint T)),
    div_le_div_of_nonneg_right (dist_inf_right_le Y Y' ((joint U).pow ι)) (rk_nonneg (joint U))]

end Matching

namespace AreCopies
variable (h : AreCopies T U R)
include h

theorem tendsto_miss (s : Same T U R X Y) : Tendsto (fun m => miss m.all.Θ X Y) (Matching.good T U R) (𝓝 0) := by
  induction s with
  | term i k =>
    exact Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun δ p => ⟨{k}, by simp, δ, p, fun m n => by
      simpa [abs_of_nonneg miss_nonneg] using n i k rfl⟩
  | const o =>
    refine tendsto_const_nhds.congr fun m => (miss_indep m.all.iso (On.indep o m.all.on_Θ ?_).symm).symm
    exact Set.disjoint_union_right.2 ⟨by simp [h.off], (Set.disjoint_union_left.1 m.disjoint).1⟩
  | inf _ _ a b => exact squeeze_zero (fun _ => miss_nonneg) (fun m => miss_inf m.all.iso ..) (by simpa using a.add b)
  | comap f _ a => exact squeeze_zero (fun _ => miss_nonneg) (fun m => miss_comap m.all.iso ..) a
  | map f s a =>
    refine squeeze_zero (fun _ => miss_nonneg) (fun m => ?_) a
    have i := m.indep (s.inf (Same.spaces univ).pow)
    exact miss_map m.all.iso (by rw [inf_pow_inf, inf_pow_inf, map_inf_pow i.1, s.map_inf h.left h.countable fun i => (h.off i).1])
      (by rw [inf_pow_inf, inf_pow_inf, map_inf_pow i.2, s.symm.map_inf h.right h.countable fun i => (h.off i).2])
  | @lim _ _ X Y X' Y' s x y a =>
    refine tendsto_order.2 ⟨fun _ l => .of_forall fun _ => l.trans_le miss_nonneg, fun ε p => ?_⟩
    obtain ⟨n, l⟩ := (((((tendsto_const_nhds (x := X')).dist x).div_const (rk (joint T))).add
      (((tendsto_const_nhds (x := Y')).dist y).div_const (rk (joint U)))).eventually_lt_const (u := ε / 2) (by simpa)).exists
    exact ((a n).eventually_lt_const (half_pos p)).mono fun m e => by linarith [m.miss_le (.lim s x y) (s n)]

theorem exists_exact (a : Separate T U) {𝒰 : Ultrafilter ℕ} (l : (𝒰 : Filter ℕ) ≤ atTop) [Countable J] {ι : J → Type} [∀ j, Finite (ι j)]
    {X Y : ∀ j, (FieldUltrapower 𝒰 Ω).Sub (ι j)} (s : ∀ j, Same (fun i => (T i).map (udiag 𝒰 Ω)) (fun i => (U i).map (udiag 𝒰 Ω)) R (X j) (Y j)) :
    ∃ m : Matching (fun i => (T i).map (udiag 𝒰 Ω)) (fun i => (U i).map (udiag 𝒰 Ω)) R, ∀ j, miss m.all.Θ (X j) (Y j) = 0 := by
  choose E f δ p e using fun j (n : ℕ) => ((h.map _).tendsto_miss (s j)).eventually_le_const (Nat.one_div_pos_of_nat (n := n))
  have := (Set.countable_iUnion fun j => Set.countable_iUnion fun n => (f j n).countable).to_subtype
  obtain ⟨m, near⟩ := (h.map (udiag 𝒰 Ω)).exists_near (E := ⋃ (j) (n), E j n) a fun i => (h.copy i).exact_ultrapower₂ l _
  exact ⟨m, fun j => miss_nonneg.antisymm' (ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat fun n =>
    e j n m (near.mono (Set.subset_iUnion₂ (s := E) j n) (p j n).le))⟩

theorem share_eq (s : Same T U R X Y) : rk (Y ⊓ (joint U).pow ι) / rk (joint U) = rk (X ⊓ (joint T).pow ι) / rk (joint T) := by
  wlog a : Separate T U generalizing T U X Y
  · obtain ⟨g, f, a, b⟩ := h.exists_move
    exact (this (h.symm.diag.move f) (s.symm.diag.move f) b).symm.trans (this (h.move f) (s.move f) a)
  have := h.neBot a
  exact (eq_of_abs_sub_nonpos (ge_of_tendsto' (h.tendsto_miss s) fun m => m.abs_le s)).symm

theorem rk_eq (s : Same T U R X Y) : rk (Y ⊓ (joint U).pow ι) / ∏ i, (U i).unit = rk (X ⊓ (joint T).pow ι) / ∏ i, (T i).unit := by
  simpa only [rk_joint h.left, rk_joint h.right, ← div_div, (h.copy _).width, div_left_inj' (prod_pos fun i _ => pow_pos (T i).width_pos 2).ne']
    using h.share_eq s

theorem excess_inf_joint_eq_of_same (s : Same T U R X Y) (s' : Same T U R X' Y') :
    exc (Y ⊓ (joint U).pow ι) Y' / ∏ i, (U i).unit = exc (X ⊓ (joint T).pow ι) X' / ∏ i, (T i).unit := by
  rw [GaussianFoundations.excess_eq_rank_sub_rank_inf₂, GaussianFoundations.excess_eq_rank_sub_rank_inf₂, sub_div, sub_div, h.rk_eq s, inf_right_comm Y, h.rk_eq (s.inf s'), inf_right_comm]

theorem excess_eq_of_same (s : Same T U R X Y) (s' : Same T U R X' Y') (x : X ≤ (joint T).pow ι) (y : Y ≤ (joint U).pow ι) :
    exc Y Y' / ∏ i, (U i).unit = exc X X' / ∏ i, (T i).unit := by simpa only [inf_eq_left.2 x, inf_eq_left.2 y] using h.excess_inf_joint_eq_of_same s s'

theorem le (s : Same T U R X Y) (s' : Same T U R X' Y') (y : Y ≤ (joint U).pow ι) (l : X ≤ X') : Y ≤ Y' := by
  have := h.excess_inf_joint_eq_of_same s s'
  rwa [inf_eq_left.2 y, excess_eq_zero₂.2 (inf_le_left.trans l), zero_div, div_eq_iff (prod_pos fun i _ => (U i).unit_pos).ne', zero_mul, excess_eq_zero₂] at this

end AreCopies
end SteinbergRankThree.Frame

import Gln.Motives.AbelianVarieties.Flags.LovaszExtension
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace AbelianMotives.Flags
open Filter Topology Set

namespace Boolean
open GaussianFoundations
variable {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] {X X' Y Y' Z W : α}

def Splits (X X' Z : α) : Prop := Z ≤ Z ⊓ X ⊔ Z ⊓ X'

omit [BoundedOrder α] [RankLattice α] in
theorem Splits.symm (h : Splits X X' Z) : Splits X' X Z :=
  le_of_le_of_eq h (sup_comm ..)

omit [BoundedOrder α] [RankLattice α] in
theorem Splits.sup (h : Splits X X' Z) (k : Splits X X' W) : Splits X X' (Z ⊔ W) :=
  sup_le (le_trans h (sup_le_sup (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_left)))
    (le_trans k (sup_le_sup (inf_le_inf_right _ le_sup_right) (inf_le_inf_right _ le_sup_right)))

theorem splits_iff (d : Disjoint X X') : Splits X X' Z ↔ rk Z = rk (Z ⊓ X) + rk (Z ⊓ X') := by
  have e := RankLattice.rk_sup_add_inf (Z ⊓ X) (Z ⊓ X')
  rw [(d.mono inf_le_right inf_le_right).eq_bot, RankLattice.rk_bot, add_zero] at e
  have l : Z ⊓ X ⊔ Z ⊓ X' ≤ Z := sup_le inf_le_left inf_le_left
  rw [← e]
  exact ⟨fun h => congrArg rk (le_antisymm h l), fun h => (eq_of_le_of_rk_le l h.le).ge⟩

theorem Splits.distrib (d : Disjoint X X') (h : Splits X X' Z) (k : Splits X X' W) : (Z ⊔ W) ⊓ X = Z ⊓ X ⊔ W ⊓ X := by
  have := RankLattice.isModular (α := α)
  refine le_antisymm ?_ (sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right))
  have l : Z ⊔ W ≤ Z ⊓ X ⊔ W ⊓ X ⊔ X' :=
    sup_le (le_trans h (sup_le_sup le_sup_left inf_le_right)) (le_trans k (sup_le_sup le_sup_right inf_le_right))
  refine (inf_le_inf_right X l).trans_eq ?_
  rw [sup_inf_assoc_of_le _ (sup_le inf_le_right inf_le_right), d.symm.eq_bot, sup_bot_eq]

theorem Splits.inf (d : Disjoint X X') (h : Splits X X' Z) (k : Splits X X' W) : Splits X X' (Z ⊓ W) := by
  have e := (splits_iff d).1 (h.sup k)
  rw [Splits.distrib d h k, Splits.distrib d.symm h.symm k.symm] at e
  rw [splits_iff d, inf_inf_distrib_right Z W X, inf_inf_distrib_right Z W X']
  linarith [(splits_iff d).1 h, (splits_iff d).1 k, RankLattice.rk_sup_add_inf Z W, RankLattice.rk_sup_add_inf (Z ⊓ X) (W ⊓ X),
    RankLattice.rk_sup_add_inf (Z ⊓ X') (W ⊓ X')]

theorem isClosed_splits (X X' : α) : IsClosed {Z | Splits X X' Z} :=
  isClosed_le continuous_id ((continuous_id.inf continuous_const).sup (continuous_id.inf continuous_const))

structure Central (B : Set α) (X X' : α) : Prop where
  left : X ∈ B
  right : X' ∈ B
  disjoint : Disjoint X X'
  splits : ∀ Z ∈ B, Splits X X' Z

variable {B : Set α}

omit [RankLattice α] in
theorem Central.symm (h : Central B X X') : Central B X' X := ⟨h.right, h.left, h.disjoint.symm, fun Z m => (h.splits Z m).symm⟩

theorem Central.inf (l : IsSublattice B) (h : Central B X X') (k : Central B Y Y') : Central B (X ⊓ Y) (X' ⊔ Y') := by
  refine ⟨l.infClosed h.left k.left, l.supClosed h.right k.right, disjoint_iff.2 ?_, fun Z m => le_trans (h.splits Z m) (sup_le ?_ ?_)⟩
  · rw [inf_comm, ← inf_assoc, Splits.distrib h.disjoint (h.splits _ h.right) (h.splits _ k.right), h.disjoint.symm.eq_bot, bot_sup_eq]
    exact (k.disjoint.symm.mono_left inf_le_left).eq_bot
  · exact le_trans (k.splits _ (l.infClosed m h.left)) (sup_le_sup (inf_assoc ..).le (inf_le_inf inf_le_left le_sup_right))
  · exact le_sup_of_le_right (inf_le_inf_left _ le_sup_left)

theorem Central.exc_eq_of_central (h : Central B X X') (k : Central B Y Y') : exc X' Y' = exc Y X := by
  rw [GaussianFoundations.excess_eq_rank_sub_rank_inf₂, GaussianFoundations.excess_eq_rank_sub_rank_inf₂, (splits_iff k.disjoint).1 (k.splits _ h.right), (splits_iff h.disjoint).1 (h.splits _ k.left), inf_comm Y X']
  ring

theorem Central.dist_eq (h : Central B X X') (k : Central B Y Y') : dist X' Y' = dist X Y := by
  rw [dist_eq_excess_add_excess, dist_eq_excess_add_excess, h.exc_eq_of_central k, k.exc_eq_of_central h, add_comm]

theorem isClosed_central [CompleteSpace α] (c : IsClosed B) : IsClosed {X | ∃ X', Central B X X'} := by
  refine isSeqClosed_iff_isClosed.1 fun u X m t => ?_
  choose v h using m
  have cau : CauchySeq v := Metric.cauchySeq_iff.2 fun ε p => by
    simpa only [fun i j => (h i).dist_eq (h j)] using Metric.cauchySeq_iff.1 t.cauchySeq ε p
  obtain ⟨X', t'⟩ := cauchySeq_tendsto_of_complete cau
  exact ⟨X', c.mem_of_tendsto t (.of_forall fun n => (h n).left), c.mem_of_tendsto t' (.of_forall fun n => (h n).right),
    disjoint_iff_inf_le.2 (le_of_tendsto' (t.inf_nhds t') fun n => (h n).disjoint.le_bot),
    fun Z m => ge_of_tendsto' ((tendsto_const_nhds.inf_nhds t).sup_nhds (tendsto_const_nhds.inf_nhds t')) fun n => (h n).splits Z m⟩

theorem exists_of_splits [CompleteSpace α] {S : Set α} (h : ∀ X ∈ S, ∃ X' ∈ closure S, IsCompl X X' ∧ ∀ Z ∈ S, Splits X X' Z) :
    ∃ B : Set α, IsClosed B ∧ IsSublattice B ∧ ⊥ ∈ B ∧ ⊤ ∈ B ∧ S ⊆ B ∧ (∀ X ∈ B, ∃ X' ∈ B, IsCompl X X') ∧
      ∀ X ∈ B, ∀ Y ∈ B, ∀ Z ∈ B, X ⊓ (Y ⊔ Z) = X ⊓ Y ⊔ X ⊓ Z := by
  let B := ⋂₀ {C : Set α | IsClosed C ∧ IsSublattice C ∧ ⊥ ∈ C ∧ ⊤ ∈ C ∧ S ⊆ C}
  have cl : IsClosed B := isClosed_sInter fun _ m => m.1
  have sub : IsSublattice B := isSublattice_sInter fun _ m => m.2.1
  have bot : ⊥ ∈ B := fun _ m => m.2.2.1
  have top : ⊤ ∈ B := fun _ m => m.2.2.2.1
  have inc : S ⊆ B := fun _ s _ m => m.2.2.2.2 s
  have ends : Central B ⊤ ⊥ := ⟨top, bot, disjoint_bot_right, fun Z _ => le_sup_of_le_left (inf_top_eq Z).ge⟩
  have cen (X : α) (m : X ∈ B) : ∃ X', Central B X X' := by
    refine m _ ⟨isClosed_central cl, ⟨fun _ ⟨_, a⟩ _ ⟨_, b⟩ => ⟨_, (a.symm.inf sub b.symm).symm⟩, fun _ ⟨_, a⟩ _ ⟨_, b⟩ => ⟨_, a.inf sub b⟩⟩,
      ⟨_, ends.symm⟩, ⟨_, ends⟩, fun Y s => ?_⟩
    obtain ⟨Y', m', c, p⟩ := h Y s
    refine ⟨Y', inc s, closure_minimal inc cl m', c.disjoint, fun Z n => n _ ⟨isClosed_splits Y Y',
      ⟨fun _ a _ b => Splits.sup a b, fun _ a _ b => Splits.inf c.disjoint a b⟩, bot_le (α := α), ?_, p⟩⟩
    change ⊤ ≤ ⊤ ⊓ Y ⊔ ⊤ ⊓ Y'
    rw [top_inf_eq, top_inf_eq, c.sup_eq_top]
  refine ⟨B, cl, sub, bot, top, inc, fun X m => ?_, fun X m Y a Z b => ?_⟩
  · obtain ⟨X', c⟩ := cen X m
    exact ⟨X', c.right, c.disjoint, codisjoint_iff_le_sup.2 (le_trans (c.splits _ top) (sup_le_sup inf_le_right inf_le_right))⟩
  · obtain ⟨X', c⟩ := cen X m
    rw [inf_comm X, inf_comm X, inf_comm X]
    exact Splits.distrib c.disjoint (c.splits Y a) (c.splits Z b)

end Boolean

open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second
variable {L : Type*} [CompleteLattice L] [GaussianFoundations.RankLattice L] [CompleteSpace L]

section E
variable {ι : Type} [Fintype ι] {q : (ι → ℝ) → GaussianFoundations.Flag L}
theorem exists_boolean (add : ∀ c c', q (c + c') = (q c + q c')) : ∃ B : Set L, IsClosed B ∧ IsBasisLattice B ∧
    (∀ c t, (q c) t ∈ B) ∧ (∀ X ∈ B, ∃ X' ∈ B, IsCompl X X') ∧ ∀ X ∈ B, ∀ Y ∈ B, ∀ Z ∈ B, X ⊓ (Y ⊔ Z) = X ⊓ Y ⊔ X ⊓ Z := by
  have ad : GaussianFoundations.Flag.Additive q := add
  obtain ⟨B, cl, sub, bot, top, inc, rest⟩ := Boolean.exists_of_splits (S := {X | ∃ c t, q c t = X}) (by
    rintro _ ⟨c, t, rfl⟩
    refine ⟨(q (-c)).above (-t), closure_mono (by rintro _ ⟨s, rfl⟩; exact ⟨-c, s, rfl⟩) ((q (-c)).above_mem_closure _),
      GaussianFoundations.Flag.isCompl_above (ad.add_neg c) t, ?_⟩
    rintro _ ⟨d, s, rfl⟩
    refine (GaussianFoundations.Flag.split_of_pair (ad.add_neg c) ?_ t s).le
    rw [(q c).pair_comm, (q (-c)).pair_comm, ← ad.pair_add, add_neg_cancel, ad.zero, GaussianFoundations.Flag.pair_zero_right])
  exact ⟨B, cl, ⟨sub, bot, top⟩, fun c t => inc ⟨c, t, rfl⟩, rest⟩
end E

end AbelianMotives.Flags

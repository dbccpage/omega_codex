import Gln.GaussianModel.Foundations.Lines.Correspondences.StripUltralimitCost
import Gln.GaussianModel.Foundations.Lines.Correspondences.Defs

noncomputable section
namespace GaussianFoundations.Lines.Corr.Bridge
open Filter Topology ENNReal NNReal
variable {Λ L : Type} [CompleteLattice L] [Legs Λ L] {i j k l : Λ} {P S : Set Λ} {X X' Y Y' Z' E' F V K : L}
  {B : Tripod L k} {B' : Tripod L l} (b : Bridge i j P B B')

def null (X' : L) : Set L := {Y | Lies (insert i P) Y ∧ b.cost P Y X' = 0}

def pre (X' : L) : L := sSup (b.null X')

theorem lies_pre (X' : L) : Lies (insert i P) (b.pre X') := lies_sSup fun _ h => h.1

theorem null_mono (le : Y' ≤ Z') (hY : Lies (insert j P) Y') (hZ : Lies (insert j P) Z') : b.null Y' ⊆ b.null Z' := fun _ h =>
  ⟨h.1, by simpa [h.2, excess_of_le _ le hY hZ] using b.cost_bridgeExcess_le_excess_add_right h.1 hY hZ⟩

theorem pre_mono (le : Y' ≤ Z') (hY : Lies (insert j P) Y') (hZ : Lies (insert j P) Z') : b.pre Y' ≤ b.pre Z' :=
  sSup_le_sSup (b.null_mono le hY hZ)

theorem cost_bridgeExcess_eq_zero (f : FinRank (insert i P) F) (h : Lies (insert j P) X') (le : F ≤ b.pre X') : b.cost P F X' = 0 := by
  have : Nonempty (b.null X') := ⟨⊥, b.null_mono bot_le lies_bot h ⟨lies_bot, by simp [b.cost_bot_eq_unit_mul_rank]⟩⟩
  have d : SupClosed (b.null X') := fun _ x _ y => ⟨x.1.sup y.1, by simpa [x.2, y.2] using b.cost_subadditive_sup_left x.1 y.1 h⟩
  refine eq_zero_of_le B.unit fun η p => ?_
  obtain ⟨Y, lt⟩ := exists_excess_lt _ d.directedOn.directed_val (le.trans_eq (sSup_eq_iSup' _)) (ENNReal.coe_pos.2 p) f (·.2.1)
  grw [b.cost_bridgeExcess_le_excess_add_left f.lies Y.2.1 h, Y.2.2, lt.le, add_zero]

theorem le_pre (hX : Lies (insert i P) X) (h : ∀ F ≤ X, FinRank (insert i P) F → b.cost P F X' = 0) : X ≤ b.pre X' :=
  le_of_finRank _ (fun F le f => le_sSup ⟨f.lies, h F le f⟩) hX

theorem le_of_passive (S : Set Λ) (h : ∀ V, FinRank S V → X ⊓ V ≤ Y) : X ≤ Y := by
  rw [← inf_top_eq X, ← sSup_finRank S ⊤, Legs.inf_sSup _ (directedOn_finRank S ⊤)]
  exact iSup₂_le fun V f => h V f.1

theorem le_pre_of_bridgeExcess_eq_zero_for_cost (le : S ⊆ P) (hX : Lies (insert i (P \ S)) X) (hY : Lies (insert j (P \ S)) Y')
    (h : b.cost (P \ S) X Y' = 0) : X ≤ b.pre Y' :=
  le_of_passive S fun _ f => le_sSup ⟨(hX.mono' (by grind)).inf (f.lies.mono' (by grind)), b.cost_inf_finRank_eq_zero_of_eq_zero le hX hY f h⟩

theorem pre_inf (hY : Lies (insert j P) Y') (hZ : Lies (insert j P) Z') : b.pre Y' ⊓ b.pre Z' ≤ b.pre (Y' ⊓ Z') :=
  b.le_pre ((b.lies_pre _).inf (b.lies_pre _)) fun F le f => by
    simpa [b.cost_bridgeExcess_eq_zero f hY (le.trans inf_le_left), b.cost_bridgeExcess_eq_zero f hZ (le.trans inf_le_right)] using b.cost_subadditive_inf f.lies hY hZ

theorem pre_passive (hY : Lies (insert j P) Y') (hV : Lies P V) : b.pre Y' ⊓ V ≤ b.pre (Y' ⊓ V) :=
  b.le_pre ((b.lies_pre _).inf hV.mono) fun F le f => by
    simpa [b.cost_bridgeExcess_eq_zero f hY (le.trans inf_le_left)] using b.cost_bridgeExcess_inf_le (le.trans inf_le_right) f.lies hY hV

theorem pre_iInf {ι : Type} {Y' : ι → L} (e : FinRank (insert j P) E') (hY : ∀ n, Lies (insert j P) (Y' n)) :
    (⨅ n, b.pre (Y' n)) ⊓ b.pre E' ≤ b.pre (⨅ n, Y' n) := by
  refine b.le_pre ((lies_iInf fun _ => b.lies_pre _).inf (b.lies_pre _)) fun F le f => eq_zero_of_le B'.unit fun η p => ?_
  rw [le_inf_iff, le_iInf_iff] at le
  let s := {Z | Lies (insert j P) Z ∧ b.cost P F Z = 0}
  have d : InfClosed s := fun _ x _ y => ⟨x.1.inf y.1, by simpa [x.2, y.2] using b.cost_subadditive_inf f.lies x.1 y.1⟩
  have : ⨅ Z : s, excess (insert j P) Z.1 (⨅ n, Y' n) < η := by
    rw [← excess_iInf_left _ d.codirectedOn.directed_val ⟨E', e.lies, b.cost_bridgeExcess_eq_zero f e.lies le.2⟩ e (·.2.1) (lies_iInf hY),
      excess_of_le _ _ (lies_iInf (·.2.1)) (lies_iInf hY)]
    · simpa
    · exact le_iInf fun n => iInf_le_of_le ⟨_, hY n, b.cost_bridgeExcess_eq_zero f (hY n) (le.1 n)⟩ le_rfl
  obtain ⟨Z, lt⟩ := iInf_lt_iff.1 this
  grw [b.cost_bridgeExcess_le_excess_add_right f.lies Z.2.1 (lies_iInf hY), Z.2.2, lt.le, add_zero]

theorem pre_span (le : S ⊆ P) (hK : Lies S K) (h : Lies (insert j P) X') : span S K (b.pre X') ≤ b.pre (span S K X') := by
  have z : Lies (insert j (P \ S)) (span S K X') := lies_span hK (h.mono' (by grind))
  rw [pre, sSup_eq_iSup', span_iSup]
  refine iSup_le fun ⟨Y, y⟩ => le_of_finRank (insert i (P \ S)) (fun W m f => ?_) (lies_span hK (y.1.mono' (by grind)))
  exact b.le_pre_of_bridgeExcess_eq_zero_for_cost le f.lies z (b.cost_bridgeExcess_span_eq_zero le hK y.1 z f m
    (b.null_mono (le_span_sup S K X') h ((z.mono' (by grind)).sup (hK.mono' (by grind))) y).2)

theorem rank_le (f : FinRank (insert i P) F) (h : Lies (insert j P) X') (le : F ≤ b.pre X') :
    .ofReal B.unit * rank (insert i P) F ≤ .ofReal B'.unit * rank (insert j P) X' := by
  simpa [b.cost_bot_eq_unit_mul_rank f.lies, b.cost_bridgeExcess_eq_zero f h le] using b.cost_bridgeExcess_le_excess_add_right f.lies h lies_bot

structure Matches (X X' : L) : Prop where
  left : Lies (insert i P) X
  right : Lies (insert j P) X'
  le : X ≤ b.pre X'
  ge : X' ≤ b.symm.pre X

def small (S : Set Λ) : Set L := {E | ∃ E', b.Matches E E' ∧ FinRank (insert i S) E ∧ FinRank (insert j S) E'}

variable {b}

namespace Matches

theorem symm (h : b.Matches X X') : b.symm.Matches X' X := ⟨h.right, h.left, h.ge, h.le⟩

protected theorem iSup {ι : Type} {X X' : ι → L} (h : ∀ n, b.Matches (X n) (X' n)) : b.Matches (⨆ n, X n) (⨆ n, X' n) :=
  have x := lies_iSup fun n => (h n).left
  have y := lies_iSup fun n => (h n).right
  ⟨x, y, iSup_le fun n => (h n).le.trans (b.pre_mono (le_iSup _ n) (h n).right y),
    iSup_le fun n => (h n).ge.trans (b.symm.pre_mono (le_iSup _ n) (h n).left x)⟩

protected theorem sup (x : b.Matches X X') (y : b.Matches Y Y') : b.Matches (X ⊔ Y) (X' ⊔ Y') := by
  rw [sup_eq_iSup, sup_eq_iSup]; exact .iSup (Bool.rec y x)

protected theorem inf (x : b.Matches X X') (y : b.Matches Y Y') : b.Matches (X ⊓ Y) (X' ⊓ Y') :=
  ⟨x.left.inf y.left, x.right.inf y.right, (inf_le_inf x.le y.le).trans (b.pre_inf x.right y.right),
    (inf_le_inf x.ge y.ge).trans (b.symm.pre_inf x.left y.left)⟩

theorem passive (x : b.Matches X X') (h : Lies P V) : b.Matches (X ⊓ V) (X' ⊓ V) :=
  ⟨x.left.inf h.mono, x.right.inf h.mono, (inf_le_inf_right _ x.le).trans (b.pre_passive x.right h),
    (inf_le_inf_right _ x.ge).trans (b.symm.pre_passive x.left h)⟩

protected theorem span (x : b.Matches X X') (le : S ⊆ P) (h : Lies S K) : b.Matches (span S K X) (span S K X') :=
  ⟨lies_span h x.left.mono, lies_span h x.right.mono, (span_mono le_rfl x.le).trans (b.pre_span le h x.right),
    (span_mono le_rfl x.ge).trans (b.symm.pre_span le h x.left)⟩

end Matches

theorem directed_small : DirectedOn (· ≤ ·) (b.small P) :=
  SupClosed.directedOn fun _ ⟨_, x, f, f'⟩ _ ⟨_, y, g, g'⟩ => ⟨_, x.sup y, f.sup g, f'.sup g'⟩

theorem eq_iSup_small (h : X ≤ sSup (b.small ∅)) : X = ⨆ E : b.small P, X ⊓ E := by
  rw [← inf_iSup_directed _ directed_small.directed_val, ← sSup_eq_iSup', left_eq_inf]
  have := b.left; have := b.symm.left
  exact h.trans (sSup_le fun E ⟨E', m, e, e'⟩ => le_of_passive P fun V f => le_sSup ⟨_, m.passive f.lies, e.mul f, e'.mul f⟩)

theorem span_le_small (h : X ≤ sSup (b.small ∅)) (le : S ⊆ P) : span S K X ≤ sSup (b.small ∅) :=
  have := b.left
  span_le (h.trans le_sup_left) (lies_sSup fun _ ⟨_, _, e, _⟩ => e.lies.mono' (by grind))

theorem iInf_le_pre {ι : Type} {X X' : ι → L} (h : ∀ n, b.Matches (X n) (X' n)) (d : ⨅ n, X n ≤ sSup (b.small ∅)) :
    ⨅ n, X n ≤ b.pre (⨅ n, X' n) :=
  (eq_iSup_small d).trans_le (iSup_le fun ⟨_, _, m, _, e⟩ =>
    (inf_le_inf (iInf_mono fun n => (h n).le) m.le).trans (b.pre_iInf e fun n => (h n).right))

theorem Matches.excess_le (x : b.Matches X X') (y : b.Matches Y Y') (d : X ≤ sSup (b.small ∅)) :
    .ofReal B.unit * excess (insert i P) X Y ≤ .ofReal B'.unit * excess (insert j P) X' Y' := by
  rw [eq_iSup_small d, excess_iSup_left (X := fun E : b.small P => X ⊓ E) _
    (directed_small.directed_val.mono_comp _ fun _ _ => inf_le_inf_left X) (fun ⟨_, _, m, _⟩ => x.left.inf m.left) y.left, ENNReal.mul_iSup]
  refine iSup_le fun ⟨E, E', m, e, e'⟩ => ?_
  have z := x.inf m
  have f := e.inf_right x.left
  have h := b.rank_le f z.right z.le
  rw [← excess_add_rank_inf _ _ _ z.left y.left, ← excess_add_rank_inf _ _ _ z.right y.right, mul_add, mul_add] at h
  grw [b.symm.rank_le ((e'.inf_right x.right).inf_left y.right) (z.inf y).left (z.inf y).ge,
    excess_mono _ inf_le_left le_rfl z.right x.right y.right y.right] at h
  exact ENNReal.le_of_add_le_add_right (mul_ne_top ofReal_ne_top (f.inf_left y.left).ne_top) h

variable (b)

def corr : Corr L i j P where
  Rel X X' := b.Matches X X' ∧ X ≤ sSup (b.small ∅) ∧ X' ≤ sSup (b.symm.small ∅)
  ratio := B.unit / B'.unit
  ratio_pos := div_pos B.unit_pos B'.unit_pos
  left_notMem := b.left
  right_notMem := b.symm.left
  lies_left h := h.1.left
  lies_right h := h.1.right
  iSup' h := ⟨.iSup fun n => (h n).1, iSup_le fun n => (h n).2.1, iSup_le fun n => (h n).2.2⟩
  iInf' {ι} n X X' h :=
    have x := (iInf_le X _).trans (h n.some).2.1
    have y := (iInf_le X' _).trans (h n.some).2.2
    ⟨⟨lies_iInf fun n => (h n).1.left, lies_iInf fun n => (h n).1.right, iInf_le_pre (fun n => (h n).1) x,
      iInf_le_pre (fun n => (h n).1.symm) y⟩, x, y⟩
  rel_inf_of_lies h v := ⟨h.1.passive v, inf_le_left.trans h.2.1, inf_le_left.trans h.2.2⟩
  span' h le k := ⟨h.1.span le k, span_le_small h.2.1 le, span_le_small h.2.2 le⟩
  excess' x y := by
    rw [← ENNReal.mul_right_inj (ofReal_pos.2 B'.unit_pos).ne' ofReal_ne_top, ← mul_assoc, ← ofReal_mul B'.unit_pos.le,
      mul_div_cancel₀ _ B'.unit_pos.ne']
    exact (x.1.symm.excess_le y.1.symm x.2.2).antisymm (x.1.excess_le y.1 x.2.1)

theorem cost_corresponds_of_bridgeExcess_eq_zero (x : FinRank {i} X) (y : FinRank {j} X') (h : b.cost ∅ X X' = 0) (h' : b.symm.cost ∅ X' X = 0) : b.corr X X' :=
  have m : b.Matches X X' := ⟨x.lies.mono, y.lies.mono, b.le_pre_of_bridgeExcess_eq_zero_for_cost le_rfl x.lies.mono y.lies.mono (by simpa),
    b.symm.le_pre_of_bridgeExcess_eq_zero_for_cost le_rfl y.lies.mono x.lies.mono (by simpa)⟩
  ⟨m, le_sSup ⟨_, m, by simpa, by simpa⟩, le_sSup ⟨_, m.symm, by simpa, by simpa⟩⟩

end GaussianFoundations.Lines.Corr.Bridge

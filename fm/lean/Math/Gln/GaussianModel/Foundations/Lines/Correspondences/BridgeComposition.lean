import Gln.GaussianModel.Foundations.Lines.Correspondences.Bridge
import Gln.GaussianModel.Foundations.Lines.Correspondences.Basic

noncomputable section
namespace GaussianFoundations.Lines.Corr
open Filter Topology ENNReal NNReal
variable {Λ L : Type} [CompleteLattice L] [Legs Λ L] {i j k l : Λ} {P : Set Λ} {X X' E E' : L} {B : Tripod L k} {B' : Tripod L l}

variable (B B') in
abbrev meet (p : L × ℝ) (X X' : L) : L := p.1 ⊓ (X ⊔ B.m p.2) ⊓ (X' ⊔ B'.m p.2)

namespace Bridge
variable (b : Bridge i j ∅ B B')

def overlap (X X' : L) : ℝ≥0∞ := (b.strips.map fun p => rank {i, k} (meet B B' p X X') / .ofReal p.2).lim

theorem tendsto_overlap (X X' : L) :
    Tendsto (fun p => rank {i, k} (meet B B' p X X') / .ofReal p.2) b.strips (𝓝 (b.overlap X X')) :=
  Ultrafilter.le_nhds_lim (b.strips.map _)

theorem overlap_symm : b.symm.overlap X' X = b.overlap X X' := by
  have := b.pair
  simp only [overlap, symm, meet, show ({j, l} : Set Λ) = {i, k} by grind, inf_right_comm _ (X' ⊔ _)]

include b in
theorem lies_meet {p : L × ℝ} (h : Lies {i, k} p.1) (x : Lies {i} X) (y : Lies {j} X') : Lies {i, k} (meet B B' p X X') := by
  have := b.pair; legs

theorem cost_bridgeExcess_add_overlap (x : Lies {i} X) (y : Lies {j} X') : b.cost ∅ X X' + b.overlap X X' = .ofReal B.unit * rank {i} X := by
  refine tendsto_nhds_unique ((b.tendsto ..).add (b.tendsto_overlap ..)) (tendsto_const_nhds.congr' (b.thin.mono fun p t => ?_))
  have z := b.lies_pull (S := ∅) t.1 y.mono
  have m := b.lies_meet t.1.lies x y
  have h := excess_sup_m (S := ∅) B p.2 b.ne b.aux x.mono lies_bot
  simp only [Set.union_empty, insert_empty_eq, bot_sup_eq] at z h ⊢
  have e : X ⊓ pull B B' p X' ⊔ B.m p.2 = meet B B' p X X' ⊔ B.m p.2 := by
    rw [inf_comm, inf_sup_assoc_of_le _ le_sup_right, inf_comm, ← inf_sup_assoc_of_le _ le_sup_right, meet, proj]; ac_rfl
  rw [← cancel t.1 (_ * _), ← ENNReal.add_div, ← h, excess_split _ X (show B.m p.2 ≤ pull B B' p X' from le_sup_right),
    ← excess_sup_self _ (X := X ⊓ _), e, excess_sup_self _ m,
    excess_of_disjoint _ (t.1.disjoint.mono_left (inf_le_left.trans inf_le_left)) m]

theorem toCorrespondence_iff (x : FinRank {i} X) (y : FinRank {j} X') :
    b.corr X X' ↔ .ofReal B.unit * rank {i} X ≤ b.overlap X X' ∧ .ofReal B'.unit * rank {j} X' ≤ b.overlap X X' := by
  have h := b.cost_bridgeExcess_add_overlap x.lies y.lies
  have h' := b.symm.cost_bridgeExcess_add_overlap y.lies x.lies
  rw [overlap_symm] at h'
  have key {c o r : ℝ≥0∞} (e : c + o = r) (n : r ≠ ∞) (le : r ≤ o) : c = 0 := by
    subst e; exact le_zero_iff.1 (ENNReal.le_of_add_le_add_right (add_ne_top.1 n).2 (by simpa))
  refine ⟨fun ⟨m, _⟩ => ?_, fun le => b.cost_corresponds_of_bridgeExcess_eq_zero x y (key h (mul_ne_top ofReal_ne_top x.ne_top) le.1)
    (key h' (mul_ne_top ofReal_ne_top y.ne_top) le.2)⟩
  rw [← h, ← h', b.cost_bridgeExcess_eq_zero (by simpa) m.right m.le, b.symm.cost_bridgeExcess_eq_zero (by simpa) m.left m.ge]; simp

theorem exists_limit (b : ℝ → Bridge i j ∅ B B') (hi : i ∉ P) (hk : k ∉ P) : ∃ g : Corr L i j P, g.ratio = B.unit / B'.unit ∧
    ∀ {X X'}, FinRank {i} X → FinRank {j} X' → (∀ᶠ w in atTop, (b w).corr X X') → g X X' := by
  let U := (Ultrafilter.of atTop).bind fun w => (b w).strips
  have ev {q : L × ℝ → Prop} (h : ∀ᶠ w in atTop, ∀ᶠ p in (b w).strips, q p) : ∀ᶠ p in U, q p := Ultrafilter.of_le atTop h
  have lim {f : L × ℝ → ℝ≥0∞} {x : ℝ≥0∞} (t : Tendsto f U (𝓝 x)) (h : ∀ᶠ w in atTop, Tendsto f (b w).strips (𝓝 0)) : x = 0 :=
    tendsto_nhds_unique t fun _ m => ev (h.mono fun _ t => t m)
  let c : Bridge i j P B B' := ⟨U, (b 0).ne, hi, hk, (b 0).pair, ev (.of_forall fun w => (b w).thin)⟩
  refine ⟨c.corr, rfl, fun x y h => c.cost_corresponds_of_bridgeExcess_eq_zero x y (lim (c.tendsto ..) (h.mono fun w m => ?_))
    (lim (c.symm.tendsto ..) (h.mono fun w m => ?_))⟩
  · rw [← (b w).cost_bridgeExcess_eq_zero (by simpa using x) m.1.right m.1.le]; exact (b w).tendsto ..
  · rw [← (b w).symm.cost_bridgeExcess_eq_zero (by simpa using y) m.1.left m.1.ge]; exact (b w).symm.tendsto ..

theorem exists_comp {T : Tripod L i} {T' : Tripod L j} (b : Bridge i k ∅ B T) (g : Corr L k j {i}) (r : g.ratio = T'.unit / B.unit)
    (hE : FinRank {k} E) (m : ∀ δ, g (E ⊓ B.m δ) (E' ⊓ T'.m δ)) (s : ∀ᶠ p : L × ℝ in b.strips, p.1 ≤ E ∧ g p.1 (g.image p.1)) :
    ∃ c : Bridge i j ∅ T' T, ∀ {X Y X'}, FinRank {i} X → FinRank {j} X' → Y ≤ E → b.corr X Y → g Y X' → c.corr X X' := by
  have e : g E E' := by simpa [B.flag_m.top, T'.flag_m.top] using m 0
  have ne : i ≠ j := Ne.symm g.right_notMem
  have cut {Z Z' X X'} (le : Z ≤ E) (z : g Z Z') (x : g (E ⊓ X) (E' ⊓ X')) : g (Z ⊓ X) (Z' ⊓ X') := by
    simpa only [← inf_assoc, inf_eq_left.2 le, inf_eq_left.2 ((g.le_iff z e).2 le)] using g.inf z x
  have thin : ∀ᶠ p : L × ℝ in b.strips.map fun p => (g.image p.1, p.2), Thin i T' p ∧ Thin j T p :=
    (b.thin.and s).mono fun p ⟨t, le, z⟩ =>
      ⟨⟨t.1.pos, (g.lies_image _).mono, disjoint_iff.2 ((g.eq_bot_iff (cut le z (m _))).2 t.1.disjoint.eq_bot)⟩,
        t.1.pos, g.lies_image _, disjoint_iff.2 ((g.eq_bot_iff (g.rel_inf_of_lies z (T.lies_m _))).2 t.2.disjoint.eq_bot)⟩
  let c : Bridge i j ∅ T' T := ⟨_, ne, id, id, .inr ⟨rfl, rfl⟩, thin⟩
  refine ⟨c, fun {X Y X'} x x' le h y => ?_⟩
  have hY : Lies {k} Y := h.1.right.mono
  have o : c.overlap X X' = .ofReal g.ratio * b.overlap X Y := by
    refine tendsto_nhds_unique (c.tendsto_overlap ..) (tendsto_map' ?_)
    refine (ENNReal.Tendsto.const_mul (b.tendsto_overlap ..) (.inr ofReal_ne_top)).congr' ((b.thin.and s).mono fun p ⟨t, l, z⟩ => ?_)
    have z₁ := cut l z (g.sup_passive e (m p.2) X)
    rw [sup_comm, sup_comm _ X] at z₁
    have z₂ := cut (inf_le_left.trans l) z₁ (g.sup_passive e (g.inf e y) (T.m p.2))
    have eq := g.excess_eq z₂ g.bot {i} le_rfl (b.lies_meet t.1.lies x.lies hY).mono
    rw [Set.pair_comm j, Set.pair_comm k] at eq
    exact (mul_div_assoc ..).symm.trans (congrArg (· / _) eq.symm)
  rw [b.toCorrespondence_iff x (hE.mono le)] at h
  grw [c.toCorrespondence_iff x x', o]
  constructor
  · grw [← h.1, ← mul_assoc, ← ofReal_mul' B.unit_pos.le, r, div_mul_cancel₀ _ B.unit_pos.ne']
  · grw [← h.2, rank, g.excess_one y g.bot, mul_left_comm]

end Bridge
end GaussianFoundations.Lines.Corr

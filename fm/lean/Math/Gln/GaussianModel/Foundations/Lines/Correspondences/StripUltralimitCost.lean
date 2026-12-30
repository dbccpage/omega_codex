import Gln.GaussianModel.Foundations.Lines.Graph.Main

noncomputable section
namespace GaussianFoundations.Lines.Corr
open Filter Topology ENNReal NNReal
variable {Λ L : Type} [CompleteLattice L] [Legs Λ L] {i j k l : Λ} {P S : Set Λ} {X X' Y Y' Z' V W K : L} {p : L × ℝ}

theorem rank_deg (B : Tripod L k) (δ : ℝ) : rank {k} (B.deg δ) = .ofReal B.unit * .ofReal δ := by
  rw [B.rank_deg, ofReal_mul B.unit_pos.le]

theorem excess_sup_m (B : Tripod L k) (δ : ℝ) (ne : i ≠ k) (hk : k ∉ S) (hX : Lies (insert i S) X) (hY : Lies (insert i S) Y) :
    excess ({i, k} ∪ S) X (Y ⊔ B.m δ) = .ofReal B.unit * excess (insert i S) X Y * .ofReal δ := by
  have := excess_mul (insert i S) {k} (U := {i, k} ∪ S) (X := X) (Y := Y) (V := ⊤) (W := B.m δ) (e := by grind)
  rw [inf_top_eq, corank_of_isCompl {k} (B.isCompl_m δ), rank_deg] at this
  rw [this]; ring

structure Thin (i : Λ) (B : Tripod L k) (p : L × ℝ) : Prop where
  pos : 0 < p.2
  lies : Lies {i, k} p.1
  disjoint : Disjoint p.1 (B.m p.2)

structure Bridge (i j : Λ) (P : Set Λ) (B : Tripod L k) (B' : Tripod L l) where
  strips : Ultrafilter (L × ℝ)
  ne : i ≠ k
  left : i ∉ P
  aux : k ∉ P
  pair : j = i ∧ l = k ∨ j = k ∧ l = i
  thin : ∀ᶠ p in strips, Thin i B p ∧ Thin j B' p

variable {B : Tripod L k} {B' : Tripod L l}

variable (B B') in
abbrev pull (p : L × ℝ) (X' : L) : L := proj p.1 (B'.m p.2) X' ⊔ B.m p.2

theorem Thin.inf_le (t : Thin i B p) (a : X ≤ p.1) (b : Y ≤ p.1) : (X ⊔ B.m p.2) ⊓ (Y ⊔ B.m p.2) ≤ X ⊓ Y ⊔ B.m p.2 := by
  rw [inf_comm, ← inf_sup_assoc_of_le _ le_sup_right]
  exact sup_le_sup_right (le_inf inf_le_right ((inf_le_inf_left _ a).trans (proj_of_le t.disjoint b).le)) _

theorem Thin.pull_inf (t : Thin i B p) (hY : Lies {l}ᶜ Y') (hZ : Lies {l}ᶜ Z') :
    pull B B' p Y' ⊓ pull B B' p Z' ≤ pull B B' p (Y' ⊓ Z') :=
  (t.inf_le proj_le proj_le).trans (by simp only [pull, proj]; rw [← inf_inf_distrib_right, ← Exact.inf_sup {l}ᶜ])

namespace Bridge
variable (b : Bridge i j P B B')

include b in
theorem legs_symm : j ≠ l ∧ j ∉ P ∧ l ∉ P ∧ (i = j ∧ k = l ∨ i = l ∧ k = j) := by
  have := b.ne; have := b.left; have := b.aux; have := b.pair; grind

def symm : Bridge j i P B' B :=
  ⟨b.strips, b.legs_symm.1, b.legs_symm.2.1, b.legs_symm.2.2.1, b.legs_symm.2.2.2, b.thin.mono fun _ => And.symm⟩

def cost (S : Set Λ) (X X' : L) : ℝ≥0∞ := (b.strips.map fun p => excess ({i, k} ∪ S) X (pull B B' p X') / .ofReal p.2).lim

theorem tendsto (S : Set Λ) (X X' : L) :
    Tendsto (fun p => excess ({i, k} ∪ S) X (pull B B' p X') / .ofReal p.2) b.strips (𝓝 (b.cost S X X')) :=
  Ultrafilter.le_nhds_lim (b.strips.map _)

theorem le_of_thin {f g : L × ℝ → ℝ≥0∞} {x y} (hf : Tendsto f b.strips (𝓝 x)) (hg : Tendsto g b.strips (𝓝 y))
    (h : ∀ p, Thin i B p → Thin j B' p → f p ≤ g p) : x ≤ y :=
  le_of_tendsto_of_tendsto hf hg (b.thin.mono fun p t => h p t.1 t.2)

theorem cancel (t : Thin i B p) (x : ℝ≥0∞) : x * .ofReal p.2 / .ofReal p.2 = x :=
  ENNReal.mul_div_cancel_right (by simpa using t.pos) ofReal_ne_top

theorem lies_left (k : Λ) (h : Lies (insert i S) X) : Lies ({i, k} ∪ S) X := h.mono' (by grind)

include b in
theorem lies_pull (t : Thin i B p) (h : Lies (insert j S) X') : Lies ({i, k} ∪ S) (pull B B' p X') :=
  have := b.pair
  (lies_proj (t.lies.mono' (by grind)) ((B'.lies_m _).mono' (by grind)) (h.mono' (by grind))).sup ((B.lies_m _).mono' (by grind))

theorem cost_bridgeExcess_le_excess_add_left (hX : Lies (insert i P) X) (hY : Lies (insert i P) Y) (hZ : Lies (insert j P) Z') :
    b.cost P X Z' ≤ .ofReal B.unit * excess (insert i P) X Y + b.cost P Y Z' := by
  refine b.le_of_thin (b.tendsto ..) ((b.tendsto ..).const_add _) fun p t _ => ?_
  rw [← cancel t (_ * _), ← ENNReal.add_div, ← excess_sup_m B _ b.ne b.aux hX hY]
  have := lies_left k hX; have := lies_left k hY; have := b.lies_pull t hZ
  grw [excess_triangle _ X (Y ⊔ B.m p.2) (pull B B' p Z'), excess_sup_le _ Y (B.m p.2) (pull B B' p Z'),
    excess_of_le _ (show B.m p.2 ≤ pull B B' p Z' from le_sup_right), add_zero]

theorem cost_bridgeExcess_le_excess_add_right (hX : Lies (insert i P) X) (hY : Lies (insert j P) Y') (hZ : Lies (insert j P) Z') :
    b.cost P X Z' ≤ .ofReal B'.unit * excess (insert j P) Y' Z' + b.cost P X Y' := by
  refine b.le_of_thin (b.tendsto ..) ((b.tendsto ..).const_add _) fun p t t' => ?_
  rw [← cancel t (_ * _), ← ENNReal.add_div, ← excess_sup_m B' _ b.symm.ne b.symm.aux hY hZ, add_comm]
  grw [excess_triangle _ X (pull B B' p Y') _ (lies_left k hX) (b.lies_pull t hY) (b.lies_pull t hZ)]
  gcongr (_ + ?_) / _
  have := b.pair; have := lies_left l hY; have := lies_left l hZ; have := t'.lies
  rw [show ({i, k} : Set Λ) = {j, l} by grind, ← excess_sup_self _ (X := Y'), ← sup_assoc]
  refine (excess_sup_sup_le _ _ _ _).trans ((excess_inf_inf_le _ _ _ _).trans (excess_mono _ ?_ le_rfl))
  exact sup_le_sup_right le_sup_left _

theorem cost_subadditive_sup_left (hX : Lies (insert i P) X) (hY : Lies (insert i P) Y) (hZ : Lies (insert j P) Z') :
    b.cost P (X ⊔ Y) Z' ≤ b.cost P X Z' + b.cost P Y Z' := by
  refine b.le_of_thin (b.tendsto ..) ((b.tendsto ..).add (b.tendsto ..)) fun p t _ => ?_
  grw [← ENNReal.add_div, excess_sup_le _ _ _ _ (lies_left k hX) (lies_left k hY) (b.lies_pull t hZ)]

theorem cost_subadditive_inf (hX : Lies (insert i P) X) (hY : Lies (insert j P) Y') (hZ : Lies (insert j P) Z') :
    b.cost P X (Y' ⊓ Z') ≤ b.cost P X Y' + b.cost P X Z' := by
  refine b.le_of_thin (b.tendsto ..) ((b.tendsto ..).add (b.tendsto ..)) fun p t _ => ?_
  have x := lies_left k hX; have y := b.lies_pull t hY; have z := b.lies_pull t hZ; have := b.symm.ne; have := b.symm.aux
  grw [← ENNReal.add_div, ← excess_inf_le _ _ _ _ x y z,
    excess_mono _ le_rfl (t.pull_inf hY.mono hZ.mono) x x (b.lies_pull t (hY.inf hZ)) (y.inf z)]

theorem cost_bridgeExcess_inf_le (le : X ≤ V) (hX : Lies (insert i P) X) (hY : Lies (insert j P) Y') (hV : Lies P V) :
    b.cost P X (Y' ⊓ V) ≤ b.cost P X Y' := by
  refine b.le_of_thin (b.tendsto ..) (b.tendsto ..) fun p t _ => ?_
  have := b.symm.ne; have := b.symm.aux; have := b.left; have := b.aux; have := t.lies
  have h : pull B B' p Y' ⊓ V ≤ pull B B' p V := calc
    _ ≤ (p.1 ⊔ B.m p.2) ⊓ V := inf_le_inf_right _ (sup_le_sup_right proj_le _)
    _ ≤ _ := by rw [Exact.sup_inf {i, k}, inf_comm]; exact sup_le_sup (inf_le_inf_right _ le_sup_left) inf_le_left
  have x := lies_left k hX; have y := b.lies_pull t hY
  rw [← excess_self_inf _ x y]
  gcongr ?_ / _
  refine excess_mono _ le_rfl (le_trans ?_ (t.pull_inf hY.mono hV.mono)) x x (b.lies_pull t (hY.inf hV.mono)) (x.inf y)
  exact le_inf inf_le_right (h.trans' (le_inf inf_le_right (inf_le_left.trans le)))

theorem cost_bot_eq_unit_mul_rank (hX : Lies (insert i P) X) : b.cost P X ⊥ = .ofReal B.unit * rank (insert i P) X :=
  tendsto_nhds_unique (b.tendsto ..) (tendsto_const_nhds.congr' (b.thin.mono fun p t => by
    simp only [pull, proj_of_le t.2.disjoint bot_le, excess_sup_m B _ b.ne b.aux hX lies_bot, cancel t.1]))

theorem cost_inf_finRank_eq_zero_of_eq_zero (le : S ⊆ P) (hX : Lies (insert i (P \ S)) X) (hY : Lies (insert j (P \ S)) Y') (hV : FinRank S V)
    (h : b.cost (P \ S) X Y' = 0) : b.cost P (X ⊓ V) Y' = 0 := by
  rw [← le_zero_iff, ← zero_mul (rank S V), ← h]
  refine b.le_of_thin (b.tendsto ..) (ENNReal.Tendsto.mul_const (b.tendsto ..) (.inr hV.ne_top)) fun p t _ => ?_
  have := b.left; have := b.aux
  rw [excess_mul_rank _ S (by grind) (by grind) (lies_left k hX) (b.lies_pull t hY) hV.lies,
    ENNReal.mul_div_right_comm]

theorem eq_zero_of_le {x : ℝ≥0∞} (u : ℝ) (h : ∀ η : ℝ≥0, 0 < η → x ≤ .ofReal u * η) : x = 0 := by
  by_contra n
  obtain ⟨η, p, lt⟩ := ENNReal.exists_nnreal_pos_mul_lt (ofReal_ne_top (r := u)) n
  exact (h η p).not_gt (by rwa [mul_comm])

theorem cost_bridgeExcess_span_eq_zero (le : S ⊆ P) (hK : Lies S K) (hX : Lies (insert i P) X) (hZ : Lies (insert j (P \ S)) Z')
    (hW : FinRank (insert i (P \ S)) W) (m : W ≤ span S K X) (h : b.cost P X (Z' ⊔ K) = 0) : b.cost (P \ S) W Z' = 0 := by
  have := b.left; have := b.aux; have := b.ne
  refine eq_zero_of_le B.unit fun η pos => ?_
  obtain ⟨C, hC⟩ := span_approx _ m pos (by grind) (hX.mono' (by grind)) hK hW
  rw [← add_zero (_ * _), ← mul_zero (C : ℝ≥0∞), ← h]
  refine b.le_of_thin (b.tendsto ..) ((ENNReal.Tendsto.const_mul (b.tendsto ..) (.inr coe_ne_top)).const_add _) fun p t _ => ?_
  have z := b.lies_pull t hZ; have x := lies_left k hX; have w := lies_left k hW.lies
  have H := hC (T := {k}) (by grind) (B.lies_deg p.2) (z.mono' (by grind))
  rw [show insert i (P \ S) ∪ {k} = {i, k} ∪ P \ S by grind, show insert i (P \ S) ∪ S ∪ {k} = {i, k} ∪ P by grind,
    rank_deg, ← mul_assoc, mul_comm (η : ℝ≥0∞)] at H
  clear hC h
  rw [← cancel t (_ * (η : ℝ≥0∞)), ← mul_div_assoc, ← ENNReal.add_div]
  gcongr ?_ / _
  refine le_trans ?_ (H.trans ?_)
  · rw [← excess_sup_self _ (X := W ⊓ B.deg p.2) (hY := z)]
    refine excess_mono _ ?_ le_rfl w (.sup (by legs) z) z z
    have e := Exact.sup_inf' {k} (B.lies_deg p.2) (B.lies_m p.2) (hW.lies.mono' (by grind))
    rw [(B.isCompl_m _).sup_eq_top, inf_top_eq] at e
    exact e.le.trans (sup_le_sup_left (inf_le_right.trans le_sup_right) _)
  · gcongr _ + _ * ?_
    refine excess_mono _ inf_le_left ?_ (by legs) x ((z.mono' (by grind)).sup (hK.mono' (by grind)))
      (b.lies_pull t ((hZ.mono' (by grind)).sup (hK.mono' (by grind))))
    have := b.symm.left; have := b.symm.aux
    simp only [pull, proj]
    rw [sup_right_comm Z', inf_comm, Exact.inf_mixed Sᶜ (t.lies.mono' (by grind))
      ((hZ.mono' (by grind)).sup ((B'.lies_m _).mono' (by grind))) (by simpa), inf_comm, sup_right_comm]
    exact sup_le_sup_left inf_le_right _

end Bridge
end GaussianFoundations.Lines.Corr

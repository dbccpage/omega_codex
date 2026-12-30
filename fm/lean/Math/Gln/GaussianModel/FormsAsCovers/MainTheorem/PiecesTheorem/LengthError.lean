import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TowerOfCovers

noncomputable section

namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples FormsAsCovers.Labels Lin.Sub Filter Topology Maass
open Ground.Cell (limit)

variable {B : Ground} {J : Type} [Countable J] {𝒮 : Ultrafilter J} {A : B.Tame 𝒮} {n : ℕ} {C : ℝ}

structure AreUnits {R : Type} [Ring R] (d : R) (e : Fin (n + 2) → Fin (n + 2) → R) : Prop where
  mul (i j k l) : e i j * e k l = if j = k then e i l else 0
  sum : ∑ i, e i i = 1
  comm (i j) : Commute d (e i j)

theorem AreUnits.map {R S : Type} [Ring R] [Ring S] {d : R} {e} (h : AreUnits (n := n) d e) (f : R →+* S) : AreUnits (f d) (f <| e · ·) :=
  ⟨fun _ _ _ _ => by rw [← map_mul, h.mul, apply_ite f, map_zero], by rw [← map_sum, h.sum, f.map_one], (h.comm · · |>.map f)⟩

theorem AreUnits.irregularity_eq {N : Lin} [Tensor N] [Complete N] [Products N] {d : Op N} {e} (h : AreUnits (n := n) d e) {X Y : N.Sub Unit} 
    (x : ∀ i j, Keeps (e i j) X) (y : ∀ i j, Keeps (e i j) Y) :
    irregularity (d * (1 - e 0 0)) X Y = (1 - (n + 2 : ℝ)⁻¹) * irregularity d X Y + (n + 2 : ℝ)⁻¹ * (rk Y - rk X) := by
  have inf {p : Op N} (i : p * p = p) {Z} (k : Keeps p Z) : img p Z = Z ⊓ p.range := (le_inf k img_le_range).antisymm fun v ⟨m, r⟩ => by
    obtain ⟨w, e⟩ := Op.mem_range.1 r
    exact mem_img.2 ⟨v (), m, by rw [← e]; exact congr($i w)⟩
  have rk_ker_add_img (a : Op N) Z : rk (Z ⊓ a.ker) + rk (img a Z) = rk Z := by rw [Tuples.rk_img, excess_eq_rank_sub_rank_inf₂]; ring
  have rest {a : Op N} {Z} (k : Keeps a Z) : Keeps (1 - a) Z := keeps_iff.2 fun v m => sub_mem m (keeps_iff.1 k v m)
  have idem i : e i i * e i i = e i i := by simp [h.mul]
  have split i {Z} (k : Keeps (e i i) Z) : rk (img (1 - e i i) Z) + rk (img (e i i) Z) = rk Z := by
    rw [inf (IsIdempotentElem.one_sub (idem i)) (rest k), ← rk_ker_add_img (e i i) Z]; congr 3
    exact le_antisymm (fun v m => let ⟨w, q⟩ := Op.mem_range.1 m; Op.mem_ker.2 (q ▸ congr($(IsIdempotentElem.mul_one_sub_self (idem i)) w)))
      fun v m => Op.mem_range.2 ⟨v (), by simpa using m⟩
  have key {Z} (k : ∀ i j, Keeps (e i j) Z) : rk (img (1 - e 0 0) Z) = (1 - (n + 2 : ℝ)⁻¹) * rk Z := by
    have le i j : rk (img (e i i) Z) ≤ rk (img (e j j) Z) := by
      rw [show e i i = e i j * (e j j * e j i) by simp [h.mul], img_mul, img_mul]
      exact ((le_add_of_nonneg_left (rk_nonneg _)).trans (rk_ker_add_img ..).le).trans (rk_mono ((gc_img _).monotone_l (k j i)))
    have sum (s : Finset _) : rk (img (1 - ∑ i ∈ s, e i i) Z) + s.card * rk (img (e 0 0) Z) = rk Z := by
      induction s using Finset.cons_induction with
      | empty => simp
      | cons i s m ih =>
        have a : e i i * (1 - ∑ i ∈ s, e i i) = e i i ∧ (1 - ∑ i ∈ s, e i i) * e i i = e i i := by simp [mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul, h.mul, m]
        have := split i (Z := img (1 - ∑ i ∈ s, e i i) Z) (by rw [Keeps, ← img_mul, a.1, ← a.2, img_mul]; exact (gc_img _).monotone_l (k i i))
        rw [← img_mul, ← img_mul, sub_mul, one_mul, a.1, (le i 0).antisymm (le 0 i), sub_sub, add_comm _ (e i i)] at this
        rw [Finset.sum_cons, Finset.card_cons]; push_cast; linarith
    specialize sum .univ; simp [h.sum] at sum
    field_simp; linear_combination (n + 2 : ℝ) * split 0 (k 0 0) - sum
  have z i j : Keeps (e i j) (img d Y) := by rw [Keeps, ← img_mul, ← h.comm, img_mul]; exact (gc_img _).monotone_l (y i j)
  have both i j : Keeps (e i j) (img d Y ⊓ X) := ((gc_img _).monotone_l.map_inf_le ..).trans (inf_le_inf (z i j) (x i j))
  have same : img (1 - e 0 0) (img d Y) ⊓ X = img (1 - e 0 0) (img d Y ⊓ X) := by
    rw [inf (IsIdempotentElem.one_sub (idem 0)) (rest (z 0 0)), inf (IsIdempotentElem.one_sub (idem 0)) (rest (both 0 0)), inf_right_comm]
  rw [irregularity, irregularity, (Commute.one_right d).sub_right (h.comm 0 0), img_mul, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, same, key z, key both]; ring

theorem irregularity_nonneg {N : Lin} [Tensor N] [Complete N] [Products N] {d : Op N} {X Y} (sq : d * d = 0) (l : X ≤ Y) (x : Keeps d X) (y : Keeps d Y) : 0 ≤ irregularity d X Y := by
  have a := rk_mono (inf_le_inf_right d.ker (sup_le y l))
  have b := rk_mono (le_inf ((gc_img d).monotone_l (sup_le y l)) (show img d (img d Y ⊔ X) ≤ X by simpa [img_sup, ← img_mul, sq] using! x))
  have e Z := (Tuples.rk_img (a := d) (X := Z)).trans (excess_eq_rank_sub_rank_inf₂ ..)
  rw [irregularity, excess_eq_rank_sub_rank_inf₂]; linarith [rk_sup_add_inf (img d Y) X, e Y, e (img d Y ⊔ X)]

variable (A) in
def Ground.Cell.onOps (c : B.Cell 𝒮) : Op A.L →+* Op c.L := ⟨⟨⟨Op.map (c.emb A).toHom, by simp⟩, by simp⟩, by simp, by simp⟩

theorem length_nonneg {c : B.Cell 𝒮} {X Y : c.Sub} (l : X ≤ Y) : 0 ≤ rk (limit Y) - rk (limit X) := sub_nonneg.2 (rk_mono (Maass.ultralimit_mono₄ (.of_forall l)))

namespace Tuple.IsTrue
variable {V : Tuple A} {c : B.Cell 𝒮} {X Y : c.Sub}

theorem keeps_limit {a} (m : a ∈ V.ops) (l : Lies B.sites a) : V.IsTrue c X → Keeps (c.lim A a) (limit X) | ⟨_, _, d, _, k⟩ => keeps_ultralimitOperator (k a m (l.mono d.subset_compl_right))

theorem cellKoszulLength_nonneg (x : V.IsTrue c X) (y : V.IsTrue c Y) (l : X ≤ Y) : 0 ≤ V.cellKoszulLength c X Y :=
  irregularity_nonneg (op_eq V.d_mem ▸ ((c.onOps A).map_mul ..).symm.trans (by simp [V.d_sq])) (Maass.ultralimit_mono₄ (.of_forall l)) (x.keeps_limit V.d_mem V.d_lies) (y.keeps_limit V.d_mem V.d_lies)

end Tuple.IsTrue

namespace Tuple
variable (V : Tuple A)

structure Loose (C s : ℝ) where
  t (c : B.Cell 𝒮) : c.Sub → c.Sub → ℝ
  bound {c X Y} : V.IsTrue c X → V.IsTrue c Y → X ≤ Y → |t c X Y| ≤ rk (limit Y) - rk (limit X)
  near {c X Y X' Y'} : V.IsTrue c X → V.IsTrue c Y → V.IsTrue c X' → V.IsTrue c Y' → X ≤ Y → X' ≤ Y' →
    t c X Y ≤ t c X' Y' + (dist (limit X) (limit X') + dist (limit Y) (limit Y'))
  add {c X Y Z} : V.IsTrue c X → V.IsTrue c Y → V.IsTrue c Z → X ≤ Y → Y ≤ Z → t c X Y + t c Y Z ≤ t c X Z
  upper (c : B.Cell 𝒮) : ∃ u : _ → _ → ℝ, ∀ ⦃X Y⦄, V.IsTrue c X → V.IsTrue c Y → X ≤ Y → u (limit X) (limit Y) - t c X Y ∈ Set.Icc 0 (C * (V.cellKoszulLength c X Y + s * (rk (limit Y) - rk (limit X)))) ∧
    (∀ Z, V.IsTrue c Z → Y ≤ Z → u (limit X) (limit Z) ≤ u (limit X) (limit Y) + u (limit Y) (limit Z)) ∧
    ∀ X' Y', V.IsTrue c X' → V.IsTrue c Y' → X' ≤ Y' → u (limit X) (limit Y) ≤ u (limit X') (limit Y') + (dist (limit X) (limit X') + dist (limit Y) (limit Y'))
  iso {c X Y} : V.IsTrue c X → V.IsTrue c Y → |t c (X ⊓ Y) X - t c Y (X ⊔ Y)| ≤ C * (V.cellKoszulLength c Y (X ⊔ Y) + s * (rk (limit (X ⊔ Y)) - rk (limit Y)))
  piece {c c' : B.Cell 𝒮} {T U Z Z' x} : c.IsPiece U Z Z' c' → V.IsKernel T x → Disjoint (B.sites ∪ T) U →
    |t c (c.space (A.ι x) ⊓ Z) (c.space (A.ι x) ⊓ Z') - (rk (limit Z') - rk (limit Z)) * t c' ⊥ (c'.space (A.ι x))| ≤
      C * (V.irr x.ker + V.irr ⊤ + s) * (rk (limit Z') - rk (limit Z))
  spectator (c) {T x y z} : V.IsKernel T x → Lies (B.sites ∪ T)ᶜ z → Op.ker y = x.ker ⊓ Op.ker z →
    |t c ⊥ (c.space (A.ι y)) - (1 - ‖z‖) * t c ⊥ (c.space (A.ι x))| ≤ C * (V.irr x.ker + V.irr ⊤ + s) * (1 - ‖z‖)
  twist {I : Type} [Countable I] {𝒰 : Ultrafilter I} (c : B.Cell 𝒰) {π : I → J} (h : 𝒰.map π = 𝒮) (γ : I → B.G) {X : c.Sub} :
    (∀ m, ∀ a ∈ V.ops, ((c.twist γ).along π h).loc m (A.ι a) = (c.along π h).loc m (A.ι a)) →
    V.IsTrue (c.along π h) X → V.IsTrue ((c.twist γ).along π h) X → |t ((c.twist γ).along π h) ⊥ X - t (c.along π h) ⊥ X| ≤ C * (V.cellKoszulLength (c.along π h) ⊥ X + s * rk (limit X))

variable (n) in
structure SharedSiteConstants where
  e : Fin (n + 2) → Fin (n + 2) → Op A.L
  units : AreUnits V.d e
  mem (i j) : e i j ∈ V.ops ∧ Lies B.sites (e i j)
  d_mem : V.d * (1 - e 0 0) ∈ V.ops

namespace SharedSiteConstants
open Ground.Cell (limit)
variable {V} (D : V.SharedSiteConstants n)

abbrev tuple : Tuple A := { V with
  d := V.d * (1 - D.e 0 0), d_mem := D.d_mem, d_lies := (lying _ _).mul_mem V.d_lies (sub_mem (one_mem _) (D.mem 0 0).2)
  d_sq := by rw [((Commute.one_right _).sub_right (D.units.comm 0 0)).symm.mul_mul_mul_comm, V.d_sq, zero_mul] }

theorem isSub_iff {Y} : D.tuple.IsSub Y ↔ V.IsSub Y := exists_congr fun _ => ⟨fun h => ⟨h.1, h.2, h.3, h.4⟩, fun h => ⟨h.1, h.2, h.3, h.4⟩⟩

theorem irr_eq {Y} : V.IsSub Y → D.tuple.irr Y = (1 - (n + 2 : ℝ)⁻¹) * V.irr Y + (n + 2 : ℝ)⁻¹ * rk Y
  | ⟨_, y⟩ => (D.units.irregularity_eq (fun _ _ => img_bot.le) fun i j => y.keeps _ (D.mem i j).1 ((D.mem i j).2.mono y.2.subset_compl_right)).trans (by simp)

theorem cellKoszulLength_tuple_eq {c X Y} (x : V.IsTrue c X) (y : V.IsTrue c Y) :
    D.tuple.cellKoszulLength c X Y = (1 - (n + 2 : ℝ)⁻¹) * V.cellKoszulLength c X Y + (n + 2 : ℝ)⁻¹ * (rk (limit Y) - rk (limit X)) := by
  have k {X} (x : V.IsTrue c X) i j := op_eq (D.mem i j).1 ▸ x.keeps_limit (D.mem i j).1 (D.mem i j).2
  rw [cellKoszulLength, cellKoszulLength, op_eq D.d_mem, op_eq V.d_mem]
  change irregularity (c.onOps A _) _ _ = _
  rw [map_mul, map_sub, _root_.map_one]; exact (D.units.map (c.onOps A)).irregularity_eq (k x) (k y)

theorem le_two {f r : ℝ} (a : 0 ≤ f) (b : 0 ≤ r) : f + (n + 2 : ℝ)⁻¹ * r ≤ 2 * ((1 - (n + 2 : ℝ)⁻¹) * f + (n + 2 : ℝ)⁻¹ * r) := by
  linear_combination 2 * f * (inv_anti₀ two_pos (by simp) : (n + 2 : ℝ)⁻¹ ≤ 2⁻¹) + (n + 2 : ℝ)⁻¹ * b

def test (t : V.Loose C (n + 2 : ℝ)⁻¹) (pos : 0 ≤ C) : D.tuple.Test (C * 4) :=
  have le {c X Y} (x : V.IsTrue c X) (y : V.IsTrue c Y) (l : X ≤ Y) : C * (V.cellKoszulLength c X Y + (n + 2 : ℝ)⁻¹ * (rk (limit Y) - rk (limit X))) ≤ C * 4 * D.tuple.cellKoszulLength c X Y := by
    have := IsTrue.cellKoszulLength_nonneg (V := D.tuple) x y l
    grw [← show (2 : ℝ) ≤ 4 by norm_num, D.cellKoszulLength_tuple_eq x y, mul_assoc, le_two (x.cellKoszulLength_nonneg y l) (length_nonneg l)]
  have irr {T x} (k : D.tuple.IsKernel T x) : C * (V.irr x.ker + V.irr ⊤ + (n + 2 : ℝ)⁻¹) ≤ C * 4 * D.tuple.err x.ker := by
    have key {Y} (y : V.IsSub Y) := D.irr_eq y ▸
      le_two (n := n) (irregularity_nonneg V.d_sq bot_le img_bot.le (y.elim fun _ k => k.keeps _ V.d_mem (V.d_lies.mono k.2.subset_compl_right))) (rk_nonneg Y)
    have a := key (D.isSub_iff.1 ⟨_, k.isSubOn⟩); have b := @key ⊤ ⟨∅, by simp, by simp, Class.top _, by simp [Keeps]⟩
    have top : D.tuple.irr ⊤ ≤ D.tuple.err x.ker := le_sup_right
    linear_combination C * (a + b + 2 * (top + D.tuple.le_err x.ker) + (n + 2 : ℝ)⁻¹ * (rk_nonneg x.ker - (by simp : rk (⊤ : A.L.Sub Unit) = 1)))
  { t with
    upper c := (t.upper c).imp fun _ h _ _ x y l => (h x y l).imp_left (.imp_right (·.trans (le x y l)))
    iso x y := (t.iso x y).trans (le y (IsTrue.lattice x y).2 le_sup_right)
    piece p k d := (t.piece p ⟨k.1, k.2, k.3, k.4⟩ d).trans (mul_le_mul_of_nonneg_right (irr k) (length_nonneg p.le))
    spectator c _ _ _ z k l e := (t.spectator c ⟨k.1, k.2, k.3, k.4⟩ l e).trans (mul_le_mul_of_nonneg_right (irr k) (sub_nonneg.2 (Laurent.rank_le_one z)))
    twist c _ h γ _ e x y := (t.twist c h γ e x y).trans (by simpa using! le .bot x bot_le) }

theorem decide {N ι : Type} {V : N → Tuple A} (D : ∀ l, (V l).SharedSiteConstants n) {t} {a : N → ι → _} {η α k s r} (η0 : 0 ≤ η) (h : Decide A V t a (2 * η) α k s r) : Decide A (D · |>.tuple) t a η α k s r := by
  intro I κ _ _ l 𝒰 c π e X Y Z Z' R T U m h₁ h₂ h₃ true h₅ h₆ h₇ pos size reg cU sub rel
  have le : η * m ≤ 2 * η * m := by nlinarith
  refine h l c π e X Y Z Z' R T U m h₁ h₂ ⟨h₃.1, h₃.2.1, show _ ≤ _ by linarith [show m ≤ η from h₃.2.2]⟩ true h₅ h₆ h₇ pos size (le_trans ?_ ((mul_le_mul_of_nonneg_left reg zero_le_two).trans_eq (by ring))) cU sub
    ⟨rel.1, rel.2, rel.3.trans le, rel.4.trans le, rel.5.trans le, rel.6.trans le, fun i => (rel.7 i).imp fun _ x => ⟨x.1.trans le, x.2⟩⟩
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ => ?_
  obtain ⟨x, y, o⟩ := true i
  have := length_nonneg (c := c.along _ (e i)) o
  rw [(D _).cellKoszulLength_tuple_eq x y]; exact (le_add_of_nonneg_right (by positivity)).trans (le_two (IsTrue.cellKoszulLength_nonneg (V := V _) x y o) this)

end SharedSiteConstants

end Tuple
end FormsAsCovers.Summit.Prime

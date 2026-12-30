import Gln.GaussianModel.RationalPoints.Construction.Transport.Chain.SurfaceSections
import Gln.GaussianModel.RationalPoints.Construction.Transport.Chain.LineFamilies

noncomputable section
namespace GaussianFoundations.Points.Construction.Transport
open Filter Finset Lin.Sub Fam
variable {k : Type} [Field k] [Ground k] [Uncountable k] {L : Lin} [Module k L.M] [Linear k L] [Ranked L] [Complete L] {ι J : Type} [Finite ι]
  [Finite J] {Y Y' : (Fam (J → M k) L).Sub ι} {φ : Fin 3 → ℝ → ℝ} {γ δ E : Fin 3 → ℝ} {v v' : J → ℤ}

structure Counts (v v' : J → ℤ) (Y Y' : (Fam (J → M k) L).Sub ι) (γ : Fin 3 → ℝ) (φ : Fin 3 → ℝ → ℝ) : Prop where
  le : Y ≤ Y'
  column : Counted v' Y Y' (γ 1 + γ 2) (φ 0)
  row : Counted v Y Y' (γ 0 + γ 2) (φ 1)
  graph : Counted (v' - v) Y Y' (γ 0 + γ 1) (φ 2)

namespace Net
variable (n : Net J) (Y Y')

def sect (S S' T : Finset (M k)) : (Fam (J → M k) L).Sub (n.Index k × ι) :=
  n.all Y' ⊓ (S.inf (fun q => n.curve Y (0, 1) (q, 0)) ⊓ S'.inf (fun q => n.curve Y (1, 0) (0, q)) ⊓ T.inf fun q => n.curve Y (-1, 1) (-q, 0))

variable (γ) in
def deficit : ℝ := (rk Y' - rk Y) * volume (n.a + γ 0) (n.a + γ 1) (γ 2) -
  (rk (n.all Y') - rk (n.all Y) - (n.b - n.a) * (count n.v Y' n.a - count n.v Y n.a))

variable {n Y Y'} {N K : (Fam (J → M k) L).Sub (n.Index k × ι)} {S S' T : Finset (M k)} {q : M k}

theorem sect_le {s : M k × M k} (h : s.1 ∈ S ∨ s.2 ∈ S' ∨ -(s.1 + s.2) ∈ T) : n.sect Y Y' S S' T ≤ n.lies Y s := by
  rcases h with h | h | h <;> refine inf_le_right.trans ?_
  · exact inf_le_left.trans (inf_le_left.trans (by simpa using le_on.1 (Finset.inf_le (f := fun q => n.curve Y (0, 1) (q, 0)) h) s.2))
  · exact inf_le_left.trans (inf_le_right.trans (by simpa using le_on.1 (Finset.inf_le (f := fun q => n.curve Y (1, 0) (0, q)) h) s.1))
  · exact inf_le_right.trans (by simpa using le_on.1 (Finset.inf_le (f := fun q => n.curve Y (-1, 1) (-q, 0)) h) s.2)

theorem sect_mem {P : Class L} [P.HasScalars k] (closed : P.Closed) (y : P.fam _ Y) (y' : P.fam _ Y') : P.fam _ (n.sect Y Y' S S' T) := by
  refine Class.inf _ (all_mem closed y') (Class.inf _ (Class.inf _ ?_ ?_) ?_) <;> exact Class.finsetInf _ fun _ _ => on_mem closed y

theorem rk_le_on {d : ℤ × ℤ} {c : M k × M k} {t g φ y} (h : Counted t Y Y' g φ) (le : Y ≤ Y') (hi : N ≤ n.all Y') (ne : ∀ u ∈ S, ∀ u' ∈ T, q + u + u' ≠ 0)
    (lo : ∀ s, s ∈ S ∨ -(q + s) ∈ T → N ≤ n.lies Y (c.1 + d.1 • s, c.2 + d.2 • s)) (e : d.1 • n.v + d.2 • n.v' = t)
    (width : (d.1 ^ 2 * n.a + d.2 ^ 2 * n.b - (#S + #T) + g : ℝ) = y) (eq : N ⊓ n.curve Y d c = K) : rk N ≤ rk K + ((rk Y' - rk Y) * max y 0 + φ y) := by
  let U := T.map ((Equiv.addLeft q).trans (.neg _)).symm.toEmbedding
  have mem {s} : s ∈ U ↔ -(q + s) ∈ T := mem_map_equiv
  have disj : Disjoint S U := disjoint_left.2 fun s a b => ne s a _ (mem.1 b) (add_neg_cancel _)
  have := excess_curve_le₂ (S := S.disjUnion U disj) le hi (fun s m => lo s (by rwa [mem_disjUnion, mem] at m)) e fun b => h b _
  rw [excess_eq_rank_sub_rank_inf₂, eq, card_disjUnion, card_map] at this
  push_cast at this; rw [width] at this; linarith

section
variable [DecidableEq (M k)] (h : Counts n.v n.v' Y Y' γ φ)
include h

theorem column_le (i l : ℕ) (good : ∀ u ∈ S', u ∈ tors k ∨ ∃ l n, u ∈ marks k l n) {y} (e : (n.b - (#S' + l) + (γ 1 + γ 2) : ℝ) = y) :
    rk (K ⊓ n.sect Y Y' (marks k 0 i) S' (marks k 2 l)) ≤ rk (K ⊓ n.sect Y Y' (marks k 0 (i + 1)) S' (marks k 2 l)) + ((rk Y' - rk Y) * max y 0 + φ 0 y) :=
  rk_le_on (d := (0, 1)) (c := (mark k 0 i, 0)) (q := mark k 0 i) (S := S') (T := marks k 2 l) h.column h.le (inf_le_right.trans inf_le_left)
    (fun u m _ => mark_add_ne (good u m)) (fun s m => inf_le_right.trans (sect_le (.inr (by simpa using m)))) (by simp) (by simpa using e)
    (by simp only [sect, marks_succ, inf_insert]; ac_rfl)

theorem row_le (l : ℕ) (Z : Finset (M k)) (ne : ∀ u ∈ S ∪ Z, ∀ u' ∈ marks k 2 l, q + u + u' ≠ 0) (lo : ∀ s ∈ Z, K ≤ n.lies Y (s, q)) {y}
    (e : (n.a - (#(S ∪ Z) + l) + (γ 0 + γ 2) : ℝ) = y) :
    rk (K ⊓ n.sect Y Y' S S' (marks k 2 l)) ≤ rk (K ⊓ n.sect Y Y' S (insert q S') (marks k 2 l)) + ((rk Y' - rk Y) * max y 0 + φ 1 y) := by
  refine rk_le_on (d := (1, 0)) (c := (0, q)) h.row h.le (inf_le_right.trans inf_le_left) ne (fun s m => ?_) (by simp) (by simpa using e)
    (by simp only [sect, inf_insert]; ac_rfl)
  simp only [one_smul, zero_add, zero_smul, add_zero]
  rcases mem_union.symm.or .rfl |>.2 m with (m | m) | m
  exacts [inf_le_right.trans (sect_le (.inl m)), inf_le_left.trans (lo s m), inf_le_right.trans (sect_le (.inr (.inr (add_comm q s ▸ m))))]

theorem rk_kernel_le (t : ∀ i, Tail (φ i) (δ i) (E i)) {i j l a b : ℕ} {Z Z₁ : Finset (M k)} (sub : ↑Z ⊆ (tors k : Set (M k)))
    (sub' : ↑Z₁ ⊆ (tors k : Set (M k))) (ha : a ≤ #Z) (hb : b ≤ #Z₁)
    (x : n.a - (i + l) + (γ 0 + γ 2) ≤ a) (y : n.b - (j + l) + (γ 1 + γ 2) ≤ b) (lo : ∀ s ∈ Z, ∀ u ∈ Z₁, K ≤ n.lies Y (s, u)) :
    rk (K ⊓ n.sect Y Y' (marks k 0 i) (marks k 1 j) (marks k 2 l)) ≤ rk (n.all Y) + (a * δ 0 + b * δ 1 + E 0 + E 1) := by
  have off {Z : Finset (M k)} {i n} (s : ↑Z ⊆ (tors k : Set (M k))) : Disjoint (marks k i n) Z := disjoint_left.2 fun _ a b => notMem_poles (s b) (marks_subset a)
  have disj {Z' i n} (s : Z' ⊆ Z₁) : Disjoint (marks k i n) Z' := off fun _ m => sub' (s m)
  have rows (Z') (s : Z' ⊆ Z₁) : rk (K ⊓ n.sect Y Y' (marks k 0 i) (marks k 1 j) (marks k 2 l)) ≤
      rk (K ⊓ n.sect Y Y' (marks k 0 i) (marks k 1 j ∪ Z') (marks k 2 l)) + #Z' * δ 1 := by
    induction Z' using Finset.induction with
    | empty => simp
    | insert q Z' new ih =>
      rw [insert_subset_iff] at s
      have := row_le (K := K) (q := q) (S := marks k 0 i) (S' := marks k 1 j ∪ Z') h l Z (fun u m u' m' => ?_) (fun u m => lo u m q s.1) rfl
      · rw [max_eq_right (by rw [card_union_of_disjoint (off sub), card_marks]; push_cast; linarith [(Nat.cast_le (α := ℝ)).2 ha])] at this
        grw [(t 1).le] at this
        rw [union_insert, card_insert_of_notMem new]; push_cast; linarith [ih s.2]
      · rcases mem_union.1 m with m | m
        · obtain ⟨_, rfl⟩ := exists_mark m; exact add_comm q _ ▸ mark_add_ne (.inl (sub' s.1)) m'
        · exact fun e => notMem_poles (eq_neg_of_add_eq_zero_right e ▸ neg_mem (add_mem (sub' s.1) (sub m))) (marks_subset m')
  obtain ⟨Z', s, rfl⟩ := exists_subset_card_eq hb
  refine sub_le_iff_le_add.1 (le_rk_all (marks_mono (i := 1)) (fun _ => card_marks) fun m => ⟨K ⊓ n.sect Y Y' (marks k 0 (i + (a + m))) (marks k 1 (j + m) ∪ Z') (marks k 2 l),
    ?_, fun u o _ => inf_le_right.trans (sect_le (.inr (.inl (mem_union_left _ (marks_mono (by omega) o)))))⟩)
  have := exhaust (t 0) (t 1) (fun i' j' => rk (K ⊓ n.sect Y Y' (marks k 0 (i + i')) (marks k 1 (j + j') ∪ Z') (marks k 2 l))) (r := rk Y' - rk Y) a m (sub_nonpos.2 y) x
    (fun i' j' => column_le h _ l (fun u m => (mem_union.1 m).symm.imp (fun m => sub' (s m)) fun m => ⟨_, _, m⟩)
      (by rw [card_union_of_disjoint (disj s), card_marks]; push_cast; ring)) fun i' j' => by
      simp only [← add_assoc j, marks_succ, insert_union]
      exact row_le h l ∅ (fun u m _ => mark_add_ne (.inr ⟨_, _, by simpa using m⟩)) (by simp) (by simp; ring)
  simp only [add_zero] at this; linarith [rows Z' s]

end
end Net

open Net in
theorem Counts.exists_sect (h : Counts v v' Y Y' γ φ) (t : ∀ i, Tail (φ i) (δ i) (E i)) {D ε : ℝ} (pos : 0 < ε)
    (start : ∃ᶠ a in atTop, ∃ b ≥ a, deficit Y Y' γ ⟨v, v', a, b⟩ ≤ D) (e e' : ℤ) (l a b : ℕ)
    (x : e + γ 0 + (γ 2 - l) ∈ Set.Icc (0 : ℝ) a) (y : e' + γ 1 + (γ 2 - l) ∈ Set.Icc (0 : ℝ) b) :
    ∃ A B i j : ℕ, A = e + i ∧ B = e' + j ∧ ∀ Z Z' : Finset (M k), ↑Z ⊆ (tors k : Set (M k)) → ↑Z' ⊆ (tors k : Set (M k)) → a ≤ #Z → b ≤ #Z' →
      let n : Net J := ⟨v, v', A, B⟩
      (rk Y' - rk Y) * volume (e + γ 0) (e' + γ 1) (γ 2 - l) - (D + 2 * (E 0 + E 1) + ε) - (a * δ 0 + b * δ 1) ≤
        exc (n.sect Y Y' (marks k 0 i) (marks k 1 j) (marks k 2 l)) (Curve.cut (n.funs k) (Z ×ˢ Z') (n.fibre Y)) := by
  classical
  obtain ⟨c, i, j, hi, hj⟩ : ∃ c i j : ℕ, c = e + i ∧ c = e' + j := ⟨e.toNat + e'.toNat, (-e).toNat + e'.toNat, e.toNat + (-e').toNat, by omega, by omega⟩
  have hi' : (c : ℝ) = e + i := mod_cast hi
  have hj' : (c : ℝ) = e' + j := mod_cast hj
  rw [← map_add_atTop_eq_nat c, frequently_map] at start
  obtain ⟨m, ⟨B, ge, start⟩, down, p⟩ := (start.and_eventually ((descend (t 0) (t 1) (t 2) (rk Y' - rk Y) y.1 x.1 i j l pos).and (eventually_gt_atTop 0))).exists
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ge
  refine ⟨m + c, m + c + d, i + m, d + (j + m), by omega, by omega, fun Z Z' sub sub' ha hb => ?_⟩
  intro n
  have na : (n.a : ℝ) = m + c := Nat.cast_add ..
  have nb : (n.b : ℝ) = m + c + d := by simp [n]
  change Counts n.v n.v' _ _ _ _ at h
  have ker := rk_kernel_le (K := Curve.cut (n.funs k) (Z ×ˢ Z') (n.fibre Y)) (i := i + m) (j := d + (j + m)) (l := l) h t sub sub' ha hb
    (by push_cast; linarith [x.2]) (by push_cast; linarith [y.2]) fun s a u b => Curve.le_cut.1 le_rfl _ (mem_product.2 ⟨a, b⟩)
  let R i j l := rk (⊤ ⊓ n.sect Y Y' (marks k 0 i) (marks k 1 j) (marks k 2 l))
  have rows := run_le_mul (R 0 · 0) (c := count n.v Y' n.a - count n.v Y n.a) d fun j => by
    have := excess_curve_le₂ (N := n.sect Y Y' ∅ (marks k 1 j) ∅) (d := (1, 0)) (c := (0, mark k 1 j)) (S := ∅) (t := n.v) (K := count n.v Y' n.a - count n.v Y n.a)
      h.le inf_le_left (by simp) (by simp) fun {_ w} b => by
        replace b : IsBasis w (n.a : ℤ) := by simpa using b
        simp [Curve.cut, rk_Γ _ _ b (Nat.add_pos_left p c)]
    rw [excess_eq_rank_sub_rank_inf₂, sub_le_iff_le_add'] at this
    convert this using 3 <;> simp [R, sect, marks_succ, inf_assoc, inf_comm (n.curve _ _ _)]
  replace down := down (fun i j l => R i (d + j) l) (n.a + γ 0) (n.a + γ 1) (γ 2) (by linarith) (by linarith) (by ring)
    (fun i j l => column_le h i l (fun u m => .inr ⟨_, _, m⟩) (by simp only [card_marks, Nat.cast_add]; linarith))
    (fun i j l => by
      simp only [R, ← add_assoc d, marks_succ]
      exact row_le h l ∅ (fun u m _ => mark_add_ne (.inr ⟨_, _, by simpa using m⟩)) (by simp) (by simp only [union_empty, card_marks]; ring))
    fun l => rk_le_on (d := (-1, 1)) (c := (-mark k 2 l, 0)) (q := 0) (S := marks k 1 d) (T := ∅) h.graph h.le (inf_le_right.trans inf_le_left) (by simp)
      (fun s m => inf_le_right.trans (sect_le (.inr (.inl (by simpa using m))))) (by simp [neg_add_eq_sub]) (by simp only [card_marks, card_empty]; push_cast; linarith)
      (by simp only [sect, marks_succ, inf_insert]; ac_rfl)
  change deficit Y Y' γ n ≤ D at start
  rw [deficit, show (n.b - n.a : ℝ) = d by linarith] at start
  rw [show R 0 0 0 = rk (n.all Y') by simp [R, sect]] at rows
  simp only [R, top_inf_eq, add_zero] at down rows
  rw [excess_eq_rank_sub_rank_inf₂, inf_comm]; linarith

theorem Counts.le_deficit (h : Counts v v' Y Y' γ φ) (t : ∀ i, Tail (φ i) (δ i) (E i)) (pos : 0 ≤ γ 2) {D : ℝ}
    (start : ∃ᶠ a in atTop, ∃ b ≥ a, Net.deficit Y Y' γ ⟨v, v', a, b⟩ ≤ D) : -(2 * (rk Y' - rk Y) + 3 * (E 0 + E 1)) ≤ D := le_of_forall_pos_le_add fun ε small => by
  have t' i : Tail (φ i) (E i) (E i) := { t i with le y := (le_total 0 y).elim (fun l => by simpa using (t i).up 1 l) fun l => by simpa using (t i).down 1 l }
  have (i : Fin 3) : ∃ e : ℤ, e + γ i + (γ 2 - ⌊γ 2⌋₊) ∈ Set.Icc (0 : ℝ) (1 : ℕ) := ⟨-⌊γ i + (γ 2 - ⌊γ 2⌋₊)⌋, by
    push_cast; constructor <;> linarith [Int.floor_le (γ i + (γ 2 - ⌊γ 2⌋₊)), Int.lt_floor_add_one (γ i + (γ 2 - ⌊γ 2⌋₊))]⟩
  choose e m using this
  obtain ⟨A, B, i, j, -, -, large⟩ := h.exists_sect t' small start _ _ _ 1 1 (m 0) (m 1)
  replace large := (large {0} {0} (by simp) (by simp) le_rfl le_rfl).trans (show _ ≤ rk Y' - rk Y by
    rw [singleton_product_singleton, Curve.cut, inf_singleton]
    exact ((excess_mono₃ (inf_le_left.trans (Net.all_le (0, 0))) le_rfl).trans (excess_scalarComap_le ..)).trans (by simp only [Net.fibre, Emb.excess_hom_eq, excess_of_ge₂ h.le, le_rfl]))
  have vol : -1 ≤ volume (e 0 + γ 0) (e 1 + γ 1) (γ 2 - ⌊γ 2⌋₊) := by
    rw [volume]; nlinarith only [mul_nonneg (m 0).1 (m 1).1, Nat.floor_le pos, Nat.lt_floor_add_one (γ 2)]
  rw [Nat.cast_one] at large
  linarith [mul_le_mul_of_nonneg_left vol (sub_nonneg.2 (rk_mono h.le))]

end GaussianFoundations.Points.Construction.Transport

import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Cells.SubquotientBrackets

noncomputable section

namespace FormsAsCovers.Summit.Prime.Pairs
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Filter Topology Maass Matrix Lin.Sub FormsAsCovers.Labels FormsAsCovers.Tuples
open FormsAsCovers.Tuples.Stable (box mem_box)
open Ground.Cell (limit)
open Robustness.Values (grow gc_grow grow_img)
open scoped ENNReal

variable {K K' ι κ J : Type} [OpField K] [OpField K'] [Fintype ι] [DecidableEq ι] [Fintype κ] {η δ : ℝ}

abbrev ideals (x : ι → K) := Submodule.pi .univ (QuaternionForms.img <| x ·)

theorem ideals_eq (x : ι → K) : ideals x = Mx.img (diagonal x) := by ext; simp [Mx.img, QuaternionForms.mem_img, dvd_def, funext_iff, mulVec_diagonal, Classical.skolem, eq_comm]

structure Relates (side : ι → Bool) (x y : ι → K) (a : J → ι → K) (R : Submodule Kᵐᵒᵖ (ι → K)) (η : ℝ) : Prop where
  fg : R.FG
  le : ideals x ≤ R ∧ R ≤ ideals y
  total (k) : Rk (ideals y) (R ⊔ ideals fun l => if side l = k then x l else y l) ≤ .ofReal η
  single (k) : Rk (R ⊓ ideals fun l => if side l = k then x l else y l) (ideals x) ≤ .ofReal η
  keeps (j) : Rk (R.map (Mx.lin (diagonal (a j)))) R ≤ .ofReal η

theorem Relates.map {side x y} {a : J → ι → K} {R} (h : Relates side x y a R η) (φ : K →+* K') : Relates side (φ <| x ·) (φ <| y ·) (φ <| a · ·) (grow φ R) η := by
  have eq {U V : Submodule Kᵐᵒᵖ (ι → K)} (u : U.FG) (v : V.FG) : Rk (grow φ U) (grow φ V) = Rk U V := (ENNReal.toReal_eq_toReal_iff' (Rk.ne_top _ _) (Rk.ne_top _ _)).1 (Robustness.Values.ex_grow φ u v)
  have id (x : ι → K) : ideals (φ <| x ·) = grow φ (ideals x) := by rw [ideals_eq, ideals_eq, grow_img, diagonal_map φ.map_zero]
  have fg (x : ι → K) : (ideals x).FG := ideals_eq x ▸ Mx.fg_img _
  have up {U : Submodule Kᵐᵒᵖ (ι → K)} (u : U.FG) : (grow φ U).FG := by obtain ⟨M, rfl⟩ := Mx.exists_eq_img u; rw [grow_img]; exact Mx.fg_img _
  have mono := (gc_grow (α := ι) φ).monotone_l
  refine ⟨up h.fg, by rw [id, id]; exact ⟨mono h.le.1, mono h.le.2⟩, fun k => ?_, fun k => ?_, fun j => ?_⟩
  · simp only [← apply_ite φ]; rw [id, id, ← (gc_grow φ).l_sup, eq (fg _) (h.fg.sup (fg _))]; exact h.total k
  · simp only [← apply_ite φ]; rw [id, id]
    have l := h.single k; have n := fg fun l => if side l = k then x l else y l
    generalize (ideals fun l => if side l = k then x l else y l) = N at l n
    have inf := saturated_iff_fg.1 ((saturated_iff_fg.2 h.fg).inf (saturated_iff_fg.2 n))
    refine (Rk.mono_left (saturated_iff_fg.2 (up inf) (le_zero_iff.1 (ENNReal.le_of_add_le_add_left (Rk.ne_top (grow φ R) (grow φ R ⊓ grow φ N)) ?_)))).trans ((eq inf (fg _)).trans_le l)
    rw [Rk.add_of_le inf_le_left (mono.map_inf_le ..), Rk.self_inf, eq h.fg inf, eq h.fg n, Rk.self_inf, add_zero]
  rw [← diagonal_map φ.map_zero, ← Weak.Cone.grow_lin, eq (h.fg.map _) h.fg]; exact h.keeps j

section
variable {L : Lin} [Tensor L] [Complete L] [Products L]

def columns (R : L.Sub ι) : Submodule (Op L)ᵐᵒᵖ (ι → Op L) :=
  ⟨⟨⟨{t | ∀ v, (t · v) ∈ R}, fun p q v => add_mem (p v) (q v)⟩, fun _ => zero_mem R⟩, fun c _ p v => p (c.unop v)⟩

theorem columns_inf (R S : L.Sub ι) : columns (R ⊓ S) = columns R ⊓ columns S := Submodule.ext fun _ => forall_and

theorem columns_null (A : Matrix κ ι (Op L)) : columns (Op.null A) = (Mx.lin A).ker := Submodule.ext fun t => (forall_congr' fun _ => Op.mem_null).trans <| by
  simp [funext_iff, mulVec, dotProduct, DFunLike.ext_iff, forall_comm (α := L.M)]

theorem mem_ideal {x t : Op L} (i : x * x = x) : t ∈ QuaternionForms.img x ↔ ∀ v, (fun _ : Unit => t v) ∈ x.range := QuaternionForms.mem_img.trans
  ⟨by rintro ⟨t, rfl⟩ v; simp, fun k => ⟨t, DFunLike.ext _ _ fun v => by
    obtain ⟨w, e⟩ : ∃ w, x w = t v := by simpa using k v
    change t v = x (t v); rw [← e]; exact (DFunLike.congr_fun i w).symm⟩⟩

theorem columns_box {x : ι → Op L} (i : ∀ l, x l * x l = x l) : columns (box (x · |>.range)) = ideals x := Submodule.ext fun t => by
  simp only [Submodule.mem_pi, Set.mem_univ, true_implies, mem_ideal (i _)]; exact (forall_congr' fun _ => mem_box).trans forall_comm

theorem Rk_columns_le (R : L.Sub ι) : Rk (columns R) ⊥ ≤ .ofReal (rk R) := by
  suffices ∀ (s : Finset ι) (R : L.Sub ι), (∀ v ∈ R, ∀ i ∉ s, v i = 0) → Rk (columns R) ⊥ ≤ .ofReal (rk R) from this .univ R (by simp)
  intro s
  induction s using Finset.cons_induction with
  | empty => exact fun R k => (Rk.eq_zero (show columns R ≤ ⊥ from fun t m => funext fun i => DFunLike.ext _ _ fun v => k _ (m v) i (by simp))).trans_le bot_le
  | cons i s _ ih =>
    intro R k
    let f : Mat ι Unit := .pull fun _ => i
    obtain ⟨x, idem, e⟩ := exists_idem (R.map f)
    rw [← rk_exact f R, ENNReal.ofReal_add (rk_nonneg _) (rk_nonneg _), add_comm, ← Rk.add_of_le (inf_le_left (b := (LinearMap.proj i).ker)) bot_le, Rk.self_inf, ← Rk.map_bot]
    refine add_le_add ((Rk.mono_left ((Submodule.map_le_iff_le_comap (q := QuaternionForms.img x)).2 fun t m => (mem_ideal idem).2 fun v => e ▸ mem_map.2 ⟨_, m v, by simp [f]⟩)).trans (by simp [← e]))
      ((Rk.mono_left ?_).trans (ih _ fun v m j n => if o : j = i then by simpa [o, f, funext_iff] using (mem_inf.1 m).2 else k v m.1 j (by simp [o, n])))
    exact fun t m v => mem_inf.2 ⟨m.1 v, by simp [f, show t i = 0 from m.2]⟩

theorem Rk_columns (R S : L.Sub ι) : Rk (columns R) (columns S) = .ofReal (exc R S) := by
  have eq (R : L.Sub ι) : Rk (columns R) ⊥ = .ofReal (rk R) := by
    obtain ⟨A, rfl⟩ := Op.exists_null R
    let Γ := Op.null fun k => Sum.elim (A k) fun l => if k = l then -1 else 0
    have r v w : Γ.Rel v w ↔ (fun k => ∑ i, A k i (v i)) = w := by simp [Γ, Lin.Sub.Rel, DFunLike.ite_apply, add_neg_eq_zero, funext_iff]
    have h := (rk_map_fst_add Γ).trans (rk_map_snd_add Γ).symm
    rw [show Γ.map .fst = ⊤ by ext; rw [mem_map_fst]; simp [r], show Γ.comap .inl = Op.null A by ext v; simpa [Lin.Sub.Rel, funext_iff] using r v 0, rk_top,
      show Γ.comap .inr = ⊥ by ext v; simpa [Lin.Sub.Rel, funext_iff, eq_comm (a := (0 : L.M))] using r 0 v, rk_bot, add_zero] at h
    refine (Rk_columns_le _).antisymm (ENNReal.le_of_add_le_add_left (ENNReal.ofReal_ne_top (r := rk (Γ.map .snd))) ?_)
    rw [← ENNReal.ofReal_add (rk_nonneg _) (rk_nonneg _), ← h]
    grw [← Rk_columns_le, ← Rk.mono_left (show Mx.img (.of A) ≤ columns (Γ.map .snd) by
      rintro _ ⟨t, rfl⟩ v; exact mem_map_snd.2 ⟨(t · v), (r _ _).2 (by simp [mulVec, dotProduct])⟩), Mx.img, Rk.range_left, Submodule.comap_bot, show columns (Op.null A) = _ from columns_null (.of A), Rk.add_of_le le_top bot_le]
    simp
  rw [← Rk.self_inf, ← columns_inf, ENNReal.eq_sub_of_add_eq (Rk.ne_top _ _) (Rk.add_of_le ((columns_inf R S).trans_le inf_le_left) bot_le), eq, eq, excess_eq_rank_sub_rank_inf₂, ENNReal.ofReal_sub _ (rk_nonneg _)]

end

theorem _root_.FormsAsCovers.Summit.Prime.Matches.sides {L : Lin} [Ranked L] {a : J → κ ⊕ κ → Op L} {X Y R} (h : Matches a η X Y R) (k) : letI N := box fun l => if l.isLeft = k then X l else Y l
    exc (box Y) (R ⊔ N) ≤ η ∧ exc (R ⊓ N) (box X) ≤ η := by
  have key {ν : Type} [Fintype ν] (f : Mat (κ ⊕ κ) ν) {A B : L.Sub _} {C D : L.Sub ν} (l : exc C D ≤ η) (x : ∀ v ∈ A, f.app v ∈ C ∧ (f.app v ∈ D → v ∈ B)) : exc A B ≤ η := by
    grw [← l, ← excess_mono₃ (show A.map f ≤ C by rintro _ ⟨v, m, rfl⟩; exact (x v m).1) le_rfl, ← excess_comap_le₄ f,
      ← excess_mono₃ (show A ≤ (A.map f).comap f from fun v m => ⟨v, m, rfl⟩) le_rfl, ← show exc A (A ⊓ D.comap f) = exc A (D.comap f) by simp [excess_eq_rank_sub_rank_inf₂]]
    exact excess_mono₃ le_rfl fun v m => (x v m.1).2 m.2
  cases k
  all_goals refine ⟨?_, ?_⟩
  · refine key .snd h.onto fun v m => ⟨by simpa using fun i => mem_box.1 m (.inr i), fun ⟨w, n, e⟩ => mem_sup.2 ⟨w, n, v - w, mem_box.2 (Sum.rec (mem_box.1 (sub_mem m (h.high n)) <| .inl ·) fun i => ?_), by simp⟩⟩
    simp [show w (.inr i) = v (.inr i) by simpa using congrFun e i]
  · refine key .fst h.injective fun v m => ⟨mem_comap.2 ?_, fun n => mem_box.2 (Sum.rec (by simpa using n) (mem_box.1 m.2 <| .inr ·))⟩
    convert sub_mem (show v ∈ R from m.1) (h.low (x := Sum.elim 0 (v ∘ .inr)) (mem_box.2 (Sum.rec (by simp) (mem_box.1 m.2 <| .inr ·)))); ext (i | i) <;> simp
  · refine key .fst h.total fun v m => ⟨by simpa using fun i => mem_box.1 m (.inl i), fun ⟨w, n, e⟩ => mem_sup.2 ⟨w, n, v - w, mem_box.2 (Sum.rec (fun i => ?_) (mem_box.1 (sub_mem m (h.high n)) <| .inr ·)), by simp⟩⟩
    simp [show w (.inl i) = v (.inl i) by simpa using congrFun e i]
  · refine key .snd h.single fun v m => ⟨mem_comap.2 ?_, fun n => mem_box.2 (Sum.rec (mem_box.1 m.2 <| .inl ·) (by simpa using n))⟩
    convert sub_mem (show v ∈ R from m.1) (h.low (x := Sum.elim (v ∘ .inl) 0) (mem_box.2 (Sum.rec (mem_box.1 m.2 <| .inl ·) (by simp)))); ext (i | i) <;> simp

open Inner.Folding in
theorem eventually_relates [DecidableEq κ] [Finite J] {B : Ground} [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] {c : B.Cell tripleUltrafilter} {a : J → κ ⊕ κ → ∀ m, Op (c.Λ m).L} {X Y : κ ⊕ κ → c.Sub}
    {R : c.Sub (κ ⊕ κ)} (h : Matches (N := c.L) (ultralimitOperator <| a · ·) η (limit <| X ·) (limit <| Y ·) (limit R)) (le : ∀ l, X l ≤ Y l) (lt : η < δ) :
    ∀ᶠ m in hyperfilter ℕ, Relates Sum.isLeft (fun l => proj (X l) m) (fun l => proj (Y l) m) (a · · m) (columns (box (X · m) ⊔ R m ⊓ box (Y · m))) δ := by
  have boxes (X : κ ⊕ κ → c.Sub) : ulim (hyperfilter ℕ) (fun m => box (X · m)) = box (limit <| X ·) := by simp [FormsAsCovers.Tuples.Stable.box]
  have same : ulim (hyperfilter ℕ) (fun m => box (X · m) ⊔ R m ⊓ box (Y · m)) = limit R := by rw [ultralimit_sup, ultralimit_inf, boxes, boxes, inf_eq_left.2 h.high, sup_eq_right.2 h.low]
  have late {A B : c.Sub (κ ⊕ κ)} (l : exc (ulim (hyperfilter ℕ) A) (ulim (hyperfilter ℕ) B) ≤ η) : ∀ᶠ m in hyperfilter ℕ, Rk (columns (A m)) (columns (B m)) ≤ .ofReal δ :=
    ((tendsto_exc_ultralimit _ A B).eventually_le_const (l.trans_lt lt)).mono fun _ k => (Rk_columns ..).trans_le (ENNReal.ofReal_le_ofReal k)
  let S : c.Sub (κ ⊕ κ) := fun m => box (X · m) ⊔ R m ⊓ box (Y · m); let N k (l : κ ⊕ κ) := if l.isLeft = k then X l else Y l
  have side k : (limit <| N k ·) = fun l => if l.isLeft = k then limit (X l) else limit (Y l) := funext fun _ => apply_ite ..
  let graph {L : Lin} (a : κ ⊕ κ → Op L) : L.Sub ((κ ⊕ κ) ⊕ (κ ⊕ κ)) := inter fun i => (a i).graph.comap (.prod (.pull fun _ => i) (.pull fun _ => i))
  have mem {L : Lin} (a : κ ⊕ κ → Op L) (R : L.Sub _) v : v ∈ (graph a).relPreimage R ↔ (fun l => a l (v l)) ∈ R := by
    have r (X : κ ⊕ κ → L.Sub ((κ ⊕ κ) ⊕ (κ ⊕ κ))) v w : (inter X).Rel v w ↔ ∀ i, (X i).Rel v w := mem_inter
    simp [-Sum.forall, graph, r, unit_fun_eq, ← funext_iff]
  filter_upwards [eventually_all.2 fun k => late (A := fun m => box (Y · m)) (B := fun m => S m ⊔ box (N k · m)) (by rw [ultralimit_sup, same, boxes, boxes, side]; exact (h.sides k).1),
    eventually_all.2 fun k => late (A := fun m => S m ⊓ box (N k · m)) (B := fun m => box (X · m)) (by rw [ultralimit_inf, same, boxes, boxes, side]; exact (h.sides k).2),
    eventually_all.2 fun j => late (A := S) (B := fun m => (graph (a j · m)).relPreimage (S m)) (by
      obtain ⟨T, l, k⟩ := h.commutes j
      rw [ultralimit_relPreimage, same, show ulim (hyperfilter ℕ) (fun m => graph (a j · m)) = graph (ultralimitOperator <| a j ·) by simp [graph, graph_ultralimitOperator]]
      exact (excess_mono₃ le_rfl fun v n => (mem ..).2 (k v n)).trans l)] with m total single keeps
  have eq (X : κ ⊕ κ → c.Sub) : ideals (fun l => proj (X l) m) = columns (box (X · m)) := by rw [← columns_box fun l => (proj_spec (X l) m).1]; simp only [proj_spec]
  have mono {A B : (c.Λ m).L.Sub (κ ⊕ κ)} (l : A ≤ B) : columns A ≤ columns B := fun _ k v => l (k v)
  have low : box (X · m) ≤ box (Y · m) := fun _ k => mem_box.2 fun l => le l m (mem_box.1 k l)
  have ite k : (fun l : κ ⊕ κ => if l.isLeft = k then proj (X l) m else proj (Y l) m) = fun l => proj (N k l) m := funext fun _ => (apply_ite (proj · m) ..).symm
  refine ⟨?_, by rw [eq, eq]; exact ⟨mono le_sup_left, mono (sup_le low inf_le_right)⟩, fun k => ?_, fun k => by rw [ite, eq, eq, ← columns_inf]; exact single k,
    fun j => (Rk.map_left ..).trans_le ((Rk.anti_right fun t n v => by simpa [mulVec_diagonal] using (mem ..).1 ((show ∀ v, _ ∈ _ from n) v)).trans (keeps j))⟩
  · obtain ⟨A, e⟩ := Op.exists_null (S m)
    exact saturated_iff_fg.1 ((congrArg columns e).symm.trans (columns_null (.of A)) ▸ saturated_bot.comap _)
  rw [ite, eq, eq]
  refine (Rk.triangle _ (columns (S m ⊔ box (N k · m))) _).trans ((add_le_add (total k) (ENNReal.le_of_add_le_add_right
    (Rk.ne_top (columns (S m) ⊔ columns (box (N k · m))) (columns (box (N k · m)))) ?_)).trans_eq (add_zero _))
  rw [Rk.add_of_le (sup_le (mono le_sup_left) (mono le_sup_right)) le_sup_right, Rk.sup_self, Rk_columns, Rk_columns, zero_add]; simp [exc]

end FormsAsCovers.Summit.Prime.Pairs

import Gln.GaussianModel.MaassForms.Variety.Hull.Basic
import Gln.GaussianModel.MaassForms.RichFields.Cancellation

noncomputable section

namespace SteinbergRankThree.Descent.Copy

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} {𝒟 : Set (Ω.Sub Unit)} {O K X Y B C : Ω.Sub Unit} {η δ : ℝ} {S P : Set Site}

theorem exc_sup_eq_mul (x : On Pᶜ X) (y : On Pᶜ Y) (o : On P K) : exc X (Y ⊔ K) = exc ⊤ K * exc X Y := by
  simpa [sup_comm] using congr(($(Maass.sys_mul (Class.top _) o x y)).rank).symm

theorem excess_top_sup_eq_sub₂ (X Y : Ω.Sub Unit) : exc ⊤ (X ⊔ Y) = exc ⊤ Y - exc X Y := by simp [exc]

theorem excess_top_inf (X Y : Ω.Sub Unit) : exc ⊤ (X ⊓ Y) = exc ⊤ X + exc X Y := by simp [excess_eq_rank_sub_rank_inf₂]

theorem inf_sup_off (x : On Pᶜ X) (y : On Pᶜ Y) (o : On P K) : (X ⊔ K) ⊓ (Y ⊔ K) ≤ X ⊓ Y ⊔ K := by
  have a := excess_top_sup_eq_sub₂ ((X ⊔ K) ⊓ (Y ⊔ K)) (X ⊓ Y ⊔ K)
  have b : exc (X ⊔ K) (Y ⊔ K) = exc X (Y ⊔ K) := by rw [exc, sup_assoc, sup_of_le_right (le_sup_right : K ≤ Y ⊔ K)]; rfl
  rw [sup_of_le_left (by order), excess_top_inf, b, exc_sup_eq_mul x y o, exc_sup_eq_mul (Class.top _) x o, exc_sup_eq_mul (Class.top _) (Class.inf _ x y) o,
    excess_top_inf] at a
  exact excess_eq_zero₂.1 (by linarith)

structure Probe (k : SubField Ω) (P : Set Site) (η : ℝ) (O K : Ω.Sub Unit) : Prop where
  const : k O
  le : O ≤ K
  on_O : On P O
  on_K : On P K
  pos : 0 < exc ⊤ K
  full : (1 - η) * exc ⊤ O ≤ rawHull k (exc ⊤ O / exc ⊤ K) ⊤ K

structure Sections (η : ℝ) (O K Y C : Ω.Sub Unit) : Prop where
  many : exc ⊤ C ≤ exc ⊤ O * (exc ⊤ Y + η)
  near : exc C (Y ⊔ K) ≤ η * exc ⊤ K

namespace Probe

variable (p : Probe k P η O K)
include p

theorem size_pos : 0 < exc ⊤ O := p.pos.trans_le (excess_mono₃ le_rfl p.le)

theorem excess_top_mul_excess_sup_le (c : k C) : exc ⊤ O * exc ⊤ (C ⊔ K) ≤ exc ⊤ K * (exc ⊤ C + η * exc ⊤ O) := by
  have a := p.pos
  have := p.full.trans (rawHull_le (div_pos p.size_pos a).le c)
  field_simp at this
  rw [excess_top_sup_eq_sub₂]; linarith

theorem excess_top_mul_sub_le_excess (c : k C) (y : On Pᶜ Y) (h : exc C (Y ⊔ K) ≤ η * exc ⊤ K) : exc ⊤ O * (exc ⊤ Y - 2 * η) ≤ exc ⊤ C := by
  have a : exc ⊤ (C ⊔ (Y ⊔ K)) ≤ exc ⊤ (C ⊔ K) := excess_mono₃ le_rfl (by order)
  rw [excess_top_sup_eq_sub₂, exc_sup_eq_mul (Class.top _) y p.on_K] at a
  exact le_of_mul_le_mul_left (by nlinarith [p.excess_top_mul_excess_sup_le c, p.size_pos]) p.pos

variable (c : k C) (s : Sections η O K Y C)
include c s

theorem generate : exc ⊤ (C ⊔ K) ≤ exc ⊤ K * (exc ⊤ Y + 2 * η) := le_of_mul_le_mul_left (by nlinarith [p.excess_top_mul_excess_sup_le c, p.pos, s.many]) p.size_pos

variable (y : On Pᶜ Y)
include y

theorem dist_le : dist (C ⊔ K) (Y ⊔ K) ≤ 4 * η * exc ⊤ K := by
  have a := excess_top_sup_eq_sub₂ (C ⊔ K) (Y ⊔ K)
  have b := excess_top_sup_eq_sub₂ (Y ⊔ K) (C ⊔ K)
  rw [show C ⊔ K ⊔ (Y ⊔ K) = C ⊔ (Y ⊔ K) by order] at a
  rw [show Y ⊔ K ⊔ (C ⊔ K) = C ⊔ (Y ⊔ K) by order] at b
  linarith [dist_eq_excess_add_excess (C ⊔ K) (Y ⊔ K), excess_top_sup_eq_sub₂ C (Y ⊔ K), s.near, p.generate c s, exc_sup_eq_mul (Class.top _) y p.on_K]

theorem excess_sections_le₈ (b : k B) (o : On Pᶜ B) : exc B C ≤ exc ⊤ O * (exc B Y + 3 * η) := by
  have := p.excess_top_mul_sub_le_excess (k.sup b c) (Class.sup _ o y) (le_trans (by simpa [sup_assoc] using excess_sup_sup B C B (Y ⊔ K)) s.near)
  rw [excess_top_sup_eq_sub₂, excess_top_sup_eq_sub₂] at this
  linarith [s.many]

theorem le_excess_sections₂ (l : O ≤ C) (b : k B) (o : On Pᶜ B) : exc ⊤ O * (exc B Y - 2 * η) ≤ exc B C := by
  have := p.excess_top_mul_sub_le_excess (k.inf (k.sup b p.const) c) (Class.inf _ o y) (by
    grw [excess_mono₃ le_rfl (inf_sup_off o y p.on_K), excess_inf_inf, excess_eq_zero₂.2 (sup_le_sup_left p.le B), s.near, zero_add])
  have e : exc (B ⊔ O) C = exc B C := by rw [exc, sup_assoc, sup_of_le_right l]; rfl
  rw [excess_top_inf, excess_top_inf, exc_sup_eq_mul (Class.top _) o p.on_O, e] at this
  linarith

end Probe

structure HasValues (k : SubField Ω) (𝒟 : Set (Ω.Sub Unit)) (Y : Ω.Sub Unit) : Prop where
  const {V} : V ∈ 𝒟 → k V
  top : ⊤ ∈ 𝒟
  inf : InfClosed 𝒟
  value (C : Fin 3 → Ω.Sub Unit) : (∀ i, k (C i)) → ∃ V ∈ 𝒟, ∀ i, exc (C i) V = exc (C i) Y

theorem exists_disjoint_seq {p : ℕ → Set Site → Prop} (s : S.Countable) (h : ∀ n U, U.Countable → S ⊆ U → ∃ P, P.Countable ∧ Disjoint P U ∧ p n P) :
    ∃ P : ℕ → Set Site, Pairwise (Function.onFun Disjoint P) ∧ ∀ n, (P n).Countable ∧ Disjoint (P n) S ∧ p n (P n) := by
  choose! P c d h using h
  let U (n : ℕ) : Set Site := n.rec S fun n U => U ∪ P n U
  have m : Monotone U := monotone_nat_of_le_succ fun _ => Set.subset_union_left
  have l (n) : S ⊆ U n := m n.zero_le
  have u (n) : (U n).Countable := n.rec s fun n u => u.union (c n _ u (l n))
  exact ⟨fun n => P n (U n), (pairwise_disjoint_on _).2 fun i j lt => (d j _ (u j) (l j)).symm.mono_left (Set.subset_union_right.trans (m lt)),
    fun n => ⟨c n _ (u n) (l n), (d n _ (u n) (l n)).mono_right (l n), h n _ (u n) (l n)⟩⟩

variable [Complete Ω]

theorem HasValues.exists_inf (h : HasValues k 𝒟 Y) (o : k O) (l : O ≤ Y) (r : ℕ) :
    ∃ V ∈ 𝒟, O ≤ V ∧ exc ⊤ V ≤ rawHull k r ⊤ Y ∧ r * exc V Y ≤ exc ⊤ O := by
  obtain ⟨M, m⟩ : ∃ M, IsMinimiser k r ⊤ Y M := ⟨_, isMinimiser k.top r.cast_nonneg Y⟩
  have (i : ℕ) : ∃ V ∈ 𝒟, O ≤ V ∧ exc M V ≤ i * exc M Y ∧ i * exc V Y ≤ exc ⊤ V := by
    induction i with
    | zero => exact ⟨⊤, h.top, by simp [excess_eq_rank_sub_rank_inf₂]⟩
    | succ i ih =>
      obtain ⟨V, v, le, a, b⟩ := ih
      obtain ⟨W, w, e⟩ := h.value ![O, M, V] (by simp [Fin.forall_fin_succ, o, m.mem, h.const v])
      have c : exc M W = exc M Y := e 1
      have d : exc V W = exc V Y := e 2
      refine ⟨_, h.inf v w, le_inf le (excess_eq_zero₂.1 ((e 0).trans (excess_eq_zero₂.2 l))), ?_, ?_⟩ <;> push_cast
      · linarith [excess_inf_le₂ M V W]
      · grw [show exc (V ⊓ W) Y ≤ exc V Y from excess_mono₃ inf_le_left le_rfl, excess_top_inf]; linarith
  obtain ⟨V, v, le, a, b⟩ := this r
  exact ⟨V, v, le, by linarith [m.eq, excess_triangle₄ ⊤ M V], b.trans (excess_mono₃ le_rfl le)⟩

theorem exists_limit (r : k.Rich) (le : k ≤ F) (old : F ≤ old k) {K D : ℕ → Ω.Sub Unit} {P : ℕ → Set Site} {η : ℕ → ℝ} {y : ℝ} (s : S.Countable)
    (t : Tendsto η atTop (𝓝 0)) (dj : Pairwise (Function.onFun Disjoint P)) (p : ∀ n, (P n).Countable) (ds : ∀ n, Disjoint (P n) S)
    (fk : ∀ n, F (K n)) (fd : ∀ n, F (D n)) (ok : ∀ n, On (P n) (K n)) (od : ∀ n, On (S ∪ P n) (D n)) (pos : ∀ n, 0 < exc ⊤ (K n))
    (hi : ∀ n, exc ⊤ (D n ⊔ K n) ≤ exc ⊤ (K n) * (y + 2 * η n))
    (lo : Pairwise fun i j => exc ⊤ (K i) * exc ⊤ (K j) * (y - η i - η j) ≤ exc ⊤ (D i ⊔ D j ⊔ (K i ⊔ K j))) :
    ∃ Y, F Y ∧ On S Y ∧ exc ⊤ Y = y ∧ ∀ n, exc (D n) (Y ⊔ K n) ≤ η n * exc ⊤ (K n) := by
  obtain ⟨R, dr, h⟩ := exists_disjoint_seq (p := fun n R => ∃ c : Cancel (P n) (K n) ⊤, c.In k.toClass ∧ c.new = R)
    (s.union (Set.countable_iUnion p)) fun n U u _ =>
      have ⟨c, a, b⟩ := r.exists_cancel (old (fk n)) k.top (Ne.lt_top fun e => by simpa [e] using pos n) (p n) (ok n) (Class.top _) u
      ⟨_, c.countable, b, c, a, rfl⟩
  choose _ du c mem e using h
  obtain rfl := funext e
  simp only [Set.disjoint_union_right, Set.disjoint_iUnion_right] at du
  let W n := (c n).down (D n)
  let Q n := P n ∪ (c n).new
  have dq : Pairwise fun i j => Disjoint (Q i) (Q j) := fun i j n =>
    ((dj n).union_right ((du j).2 i).symm).union_left (((du i).2 j).union_right (dr n))
  have sq n : Disjoint (Q n) S := (ds n).union_left (du n).1
  have off n : On (c n).newᶜ (D n) := On.compl (od n) ((du n).1.union_right ((du n).2 n))
  have off' {i j} (n : i ≠ j) : On (Q i)ᶜ (D j) := On.compl (od j) ((sq i).union_right ((dq n).mono_right Set.subset_union_left))
  have top n : exc ⊤ (K n) * exc ⊤ (W n) = exc ⊤ (D n ⊔ K n) := by
    rw [(c n).excess_down_right_eq_div (Class.top _) (off n), ← excess_of_ge₂ le_top, mul_div_cancel₀ _ (pos n).ne']; simp
  replace hi n : exc ⊤ (W n) ≤ y + 2 * η n := le_of_mul_le_mul_left ((top n).trans_le (hi n)) (pos n)
  replace lo {i j} (n : i ≠ j) : y - η i - η j ≤ exc ⊤ (W i ⊔ W j) := by
    refine le_of_mul_le_mul_left ((lo n).trans_eq ?_) (mul_pos (pos i) (pos j))
    rw [excess_top_sup_eq_sub₂ (W i), (c i).excess_down_down_eq_div_mul (c j) (dq n) (off i) (off' n.symm) (off j) (off' n), ← excess_of_ge₂ le_top, ← excess_of_ge₂ le_top, mul_sub,
      mul_div_cancel₀ _ (mul_pos (pos i) (pos j)).ne', mul_assoc, top, ← exc_sup_eq_mul (Class.top _) (Class.sup _ (off' n)
        (On.compl (On.inl (ok j)) (dq n))) (On.inl (ok i))]
    simp only [Lin.Sub.pow_unit, inf_top_eq]
    rw [sup_right_comm (D j), ← excess_top_sup_eq_sub₂, sup_assoc, sup_assoc]
  have near {i j} (n : i ≠ j) : dist (W i) (W j) ≤ 4 * η i + 4 * η j := by
    linarith [dist_eq_excess_add_excess (W i) (W j), lo n, lo n.symm, hi i, hi j, excess_top_sup_eq_sub₂ (W i) (W j), excess_top_sup_eq_sub₂ (W j) (W i)]
  obtain ⟨Y, w⟩ := cauchySeq_tendsto_of_complete (u := W) <| Metric.cauchySeq_iff.2 fun ε e =>
    (eventually_atTop.1 (t.eventually_lt_const (show 0 < ε / 8 by positivity))).imp fun N h i a j b => by
      obtain rfl | n := eq_or_ne i j
      exacts [by simpa, by linarith [near n, h i a, h j b]]
  have par (a : ℕ) : On (S ∪ ⋃ n, Q (2 * n + a)) Y := Class.Closed.of_tendsto (On.closed _)
    (w.comp (tendsto_atTop_mono (g := fun n => 2 * n + a) (fun n => by dsimp; omega) tendsto_id)) <| .of_forall fun n =>
      have l := (Set.subset_iUnion (fun n => Q (2 * n + a)) n).trans (Set.subset_union_right (s := S))
      have l' := Set.subset_union_left.trans l
      (c _).on_down_of_subset (On.mono (od _) (Set.union_subset Set.subset_union_left l')) l' (Set.subset_union_right.trans l)
  have o : On S Y := by
    have := On.inter (par 0) (par 1)
    rwa [← Set.union_inter_distrib_left, (Set.disjoint_iUnion_left.2 fun i => Set.disjoint_iUnion_right.2 fun j => dq (by omega)).inter_eq,
      Set.union_empty] at this
  have cont : Continuous fun X : Ω.Sub Unit => exc ⊤ X := by fun_prop
  replace hi : exc ⊤ Y ≤ y := by simpa using le_of_tendsto_of_tendsto' ((cont.tendsto _).comp w) ((t.const_mul 2).const_add y) hi
  replace lo n : y - η n ≤ exc ⊤ Y - exc (W n) Y := by
    simpa [excess_top_sup_eq_sub₂] using le_of_tendsto_of_tendsto (t.const_sub (y - η n)) ((cont.tendsto _).comp ((tendsto_const_nhds (x := W n)).sup_nhds w))
      ((eventually_gt_atTop n).mono fun _ l => lo l.ne)
  refine ⟨Y, F.closed.of_tendsto w (.of_forall fun n => ((mem n).mono le).down (fk n) (fd n)), o, hi.antisymm ?_, fun n => ?_⟩
  · simpa using le_of_tendsto' (t.const_sub y) fun n => (lo n).trans (sub_le_self _ (exc_nonneg ..))
  · have := (c n).excess_down_left_eq_div (off n) (On.compl o (sq n))
    simp only [Lin.Sub.pow_unit, inf_top_eq, ← excess_of_ge₂ (le_top (a := K n))] at this
    rw [← div_le_iff₀ (pos n), ← this]; linarith [lo n]

end SteinbergRankThree.Descent.Copy

import Gln.GaussianModel.SteinbergForms.Descent.Transport.Mixing.StagePieces
import Gln.GaussianModel.SteinbergForms.Descent.Transport.Defs

noncomputable section

namespace SteinbergForms.Descent.Transport
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Finset Filter
open GaussianFoundations.Laurent (Op)
open RamanujanBound.Pigeon (pre img mem_pre mem_img excess_img_operator)

variable {L : Lin} [Tensor L] {α : Type} [Fintype α] {S Z Z' P : Set Site} {B Γ : L.Sub Unit} {r ε : ℝ}

theorem excess_relImage₂ (x : Op L) (X Y : L.Sub Unit) : exc (x.graph.relImage X) Y = exc X (pre x Y) := by
  rw [← excess_img_operator]; congr 1; ext v; simp [mem_img, Laurent.unit_fun_eq]

structure Stage.Fits (s : Stage B S Z) (m : Bool → Mean L α P Z') (b : α → L.Sub Unit) : Prop where
  value : s.value = (m true).of b
  priv {ι : Type} [Finite ι] {X : α → L.Sub ι} (c) : (∀ a, On P (X a)) →
    On (s.sites ∪ Z)ᶜ ((m c).of X) ∧ ∀ v ∈ (m c).of X, (fun a => s.rem c (v a)) ∈ (m c).of X

theorem excess_preimage_sub_le {π : Bool → Op L} {C T : L.Sub Unit} {b : Bool → L.Sub Unit} (i : ∀ c, π c * π c = π c) (range : ∀ c, (π c).range = C) (l : C ≤ T)
    (keep : ∀ c, ∀ v ∈ b c, (fun a => π c (v a)) ∈ b c) (indep : ∀ c, Indep (b c) C) (near : ∀ c, exc Γ (b c ⊔ (π c).ker) ≤ ε) :
    exc (Γ ⊔ T) (pre (π true - π false) (b true)) ≤ 2 * ε + exc (b false) (b true) * rk C + (rk T - rk C - rk ((π true).ker ⊓ (π false).ker ⊓ T)) := by
  have a (c) : exc Γ (pre (π c) (b true)) ≤ ε + exc (b c) (b true) * rk C := by
    rw [← excess_img_operator, ← excess_inf_pow₃ (indep c) (indep true), pow_unit_eq]
    refine (excess_triangle₄ _ (b c ⊓ C) _).trans (add_le_add (excess_img_operator.trans_le (le_trans (excess_mono₃ le_rfl ?_) (near c))) (excess_mono₃ le_rfl inf_le_left))
    exact sup_le (fun v h => mem_pre.2 ⟨keep c v h, range c ▸ Op.mem_range.2 ⟨_, rfl⟩⟩) fun v h => by simp [Op.mem_ker.1 h]
  have u : pre (π true) (b true) ⊓ pre (π false) (b true) ≤ pre (π true - π false) (b true) := fun v h =>
    mem_pre.2 (sub_mem (H := b true) (mem_pre.1 h.1) (mem_pre.1 h.2))
  have w : C ⊔ (π true).ker ⊓ (π false).ker ⊓ T ≤ pre (π true - π false) (b true) :=
    sup_le (fun v h => by simp [fun c => (Op.mem_range_idem (i c)).1 ((range c).ge h)]) fun v => by simp +contextual
  have z : C ⊓ ((π true).ker ⊓ (π false).ker ⊓ T) = ⊥ := le_bot_iff.1 fun v h => funext fun _ =>
    ((Op.mem_range_idem (i true)).1 ((range true).ge h.1)).symm.trans (Op.mem_ker.1 h.2.1.1)
  have k := rk_sup_add_inf C ((π true).ker ⊓ (π false).ker ⊓ T)
  have t := (excess_mono₃ (le_refl T) w).trans_eq (excess_of_ge₂ (sup_le l inf_le_right))
  have a' := a true
  rw [z, rk_bot] at k; rw [excess_self₃] at a'
  linarith [excess_sup_le₂ Γ T (pre (π true - π false) (b true)), (excess_mono₃ (le_refl Γ) u).trans (excess_inf_le₂ ..), a false]

theorem Mean.keeps (m : Mean L α P Z') {N : α → L.Sub Unit} {C : L.Sub Unit} (n : ∀ a, On Z' (N a)) (o : On Z' C) (compl : ∀ a, IsCompl (N a) C) :
    ∃ π : Op L, π * π = π ∧ π.range = C ∧ π.ker = m.of N ∧ (∀ {Q : Class L}, Q C → Q (m.of N) → Q π.graph) ∧ ∀ {ι : Type} [Finite ι] {X : α → L.Sub ι},
      (∀ a, On (P ∪ Z') (X a) ∧ Indep (X a) (N a) ∧ Indep (X a) C) → ∀ v ∈ m.of X, (fun a => π (v a)) ∈ m.of X := by
  have n' (a) : On (P ∪ Z') (N a) := On.inr (n a)
  have o' : On (P ∪ Z') C := On.inr o
  have c : IsCompl (m.of N) C := m.of_const o ▸ .of_eq (by simp only [← m.of_inf, (compl _).inf_eq_bot, m.of_const (On _).bot])
    (by simp only [← m.of_sup n' fun _ => o', (compl _).sup_eq_top, m.of_const (On _).top])
  obtain ⟨π, i, r, k⟩ := Op.exists_proj c.symm
  refine ⟨π, i, r, k, fun {Q} a b => ?_, fun {ι _ X} x v h => ?_⟩
  · convert Q.inf (Q.comap (f := .snd) a) (Q.comap (f := .fst - .snd) b)
    ext v; simp [← r, ← k, mem_op_graph, -Op.mem_range, Op.mem_range_idem i, sub_eq_zero]; grind [Op.idem_apply i]
  have o (a) := (x a).1
  have pow (Y : α → L.Sub Unit) : m.of (fun a => (Y a).pow ι) = (m.of Y).pow ι := by simp only [Mean.of, m.Q.mix_pow, Lax.map_pow]
  rw [← funext fun a => eq_split (compl a) (x a).2.1 (x a).2.2, m.of_sup (fun _ => by in_class) fun _ => by in_class, m.of_inf, m.of_inf, pow, pow,
    m.of_const ‹_›, ← r, ← k] at h
  obtain ⟨u, p, w, q, rfl⟩ := Lin.Sub.mem_sup.1 h
  simpa [fun a => Op.mem_ker.1 (mem_pow.1 p.2 a), fun a => (Op.mem_range_idem i).1 (mem_pow.1 q.2 a)] using q.1

variable [Complete L] [IsRich L]

theorem shared_stage {b N : α → L.Sub Unit} {T : ℕ → L.Sub Unit} {q} (s : Finset α) (cZ : Z.Countable) (cP : P.Countable) (sub : S ⊆ Z) (d : Disjoint P Z)
    (oB : On S B) (ob : ∀ a, On S (b a)) (oN : ∀ a, On (Z ∪ P)ᶜ (N a)) (oT : ∀ j, On (Z ∪ P)ᶜ (T j)) (oΓ : On (S ∪ (Z ∪ P)ᶜ) Γ) (mono : Monotone T)
    (top : T q = ⊤) (pos : 0 < r) (rN : ∀ a, 1 - rk (N a) = r) (far : ∀ a, T 0 ⊔ N a = ⊤) (rT : r ≤ rk (T 0)) (room : r + rk (T 0) ≤ rk (s.inf N))
    (values : ∀ a, exc Γ (b a ⊔ N a) ≤ ε * r) (leading : ∑ j ∈ range q, exc (B ⊓ T (j + 1)) (Γ ⊔ T j) ≤ ε * r) (ε0 : 0 ≤ ε)
    (chinese : ∀ a ∉ s, (1 - ε) * r ≤ exc (s.inf N) (N a)) : ∀ᶠ Z' in shared P, ∀ m : Bool → Mean L α P Z',
      (∀ a ∈ s, (m true).Q a = ⊥) → (∀ a ∉ s, (m false).Q a = ⊥) → exc ((m false).of b) ((m true).of b) ≤ ε →
      rk (T 0) - r - rk ((m true).of N ⊓ (m false).of N ⊓ T 0) ≤ 2 * ε * r → ∃ s : Stage B S Z, s.err = 6 * ε ∧ s.Fits m b := by
  have c := cZ.union cP
  obtain ⟨C, oC, lC, rC, k⟩ := exists_general_off c (oT 0) oN pos.le rT
  simp [exc.eq_1 (T 0), far, rN] at k
  have compl (a) : IsCompl (N a) C := .symm <| .of_eq (rk_eq_zero.1 (by linarith [excess_eq_rank_sub_rank_inf₂ C (N a), k a]))
    (eq_of_le_of_rk_le le_top (by have := k a; rw [exc] at this; simp; linarith [rN a]))
  obtain ⟨D, oD, lD, rD, onto⟩ := exists_general_off (N := s.inf N) (X := (Option.elim · (T 0) N)) c (by in_class) (Option.rec (oT 0) oN) pos.le (by linarith)
  simp only [Option.forall, Option.elim] at onto
  obtain ⟨E, oE, lE, cE⟩ := exists_compl_off c (oT 0) oD <| rk_eq_zero.1 <| by
    rw [inf_comm]; linarith [excess_eq_rank_sub_rank_inf₂ D (T 0), onto.1.trans (min_eq_left (by linarith [rk_le_rk_add_excess (s.inf N) (T 0)]))]
  have up {X : L.Sub Unit} (o : On (S ∪ (Z ∪ P)ᶜ) X) : On ((Z ∪ P) \ S)ᶜ X := On.mono o (by sites)
  obtain ⟨G, oG, mG, inf, sup, near⟩ := exists_chain (T := (T · ⊓ E)) (c.mono Set.sdiff_subset) (up (On.inl oB)) (up ((On _).sup oΓ (On.inr (oT 0))))
    (fun j => up (On.inr ((On _).inf (oT j) oE))) (mono.inf monotone_const)
  replace near := (near q).trans <| le_trans (sum_le_sum fun j _ => excess_mono₃ (inf_le_inf_left _ inf_le_left) (by
    rw [sup_assoc, inf_comm, ← sup_inf_assoc_of_le _ (mono j.zero_le), cE.sup_eq_top, top_inf_eq])) leading
  obtain ⟨U, cU, dU, uT, uC, uD, uG⟩ : ∃ U : Set Site, U.Countable ∧ Disjoint U (Z ∪ P) ∧ (∀ j, On U (T j ⊓ E)) ∧ On U C ∧ On U D ∧ ∀ j, On (U ∪ S) (G j) := by
    choose A cA oA using fun j => exists_on (((T j ⊓ E).prod (G j)).prod (C.prod D))
    have o (j) := (mem_of_prod (On.mono (oA j) (Set.subset_iUnion A j))).imp mem_of_prod mem_of_prod
    exact ⟨(⋃ j, A j) ∩ (Z ∪ P)ᶜ, (Set.countable_iUnion cA).mono Set.inter_subset_left, disjoint_compl_left.mono_left Set.inter_subset_right,
      fun j => On.inter (o j).1.1 ((On _).inf (oT j) oE), On.inter (o 0).2.1 oC, On.inter (o 0).2.2 oD,
      fun j => On.mono (On.inter (o j).1.2 (oG j)) (by clear * -; generalize ⋃ j, A j = A; grind)⟩
  filter_upwards [show ∀ᶠ Z' in shared P, U ∪ Z ⊆ Z' from ⟨_, by clear * - dU d; sites, cU.union cZ, fun _ => id⟩,
    eventually_all.2 fun a => shared_on (P := P) (On.mono (oN a) (by simp)), shared_on (P := P) (On.mono oΓ (by clear * - sub d; sites))]
    with Z' big zN zΓ m left right same diag
  choose π idem range ker mem keep using fun c => (m c).keeps zN (On.mono (On.inl uC) big) compl
  have keep' (c) {ι : Type} [Finite ι] {X : α → L.Sub ι} (x : ∀ a, On (Z ∪ P) (X a)) := keep c fun a =>
    ⟨On.mono (x a) (by clear * - big; sites), On.indep_compl (x a) (oN a), On.indep_compl (x a) oC⟩
  have zN' (a) : On (P ∪ Z') (N a) := On.inr (zN a)
  have zb (a) : On (P ∪ Z') (b a) := On.inr (On.mono (On.inr (On.mono (ob a) sub)) big)
  have zD := On.mono (On.inl uD) big
  have val (c) : On (S ∪ (U ∪ Z)ᶜ) ((m c).of b) :=
    On.mono ((m c).on_of (S := (U ∪ Z) \ S) (Set.sdiff_subset.trans big) fun a => On.mono (ob a) (by clear * -; grind)) (by clear * -; grind)
  refine ⟨⟨U, 6 * ε, q, (T · ⊓ E), G, C, D, (m true).of b, π, cU, dU.mono_right Set.subset_union_left, uT, uG, uC, uD, val _,
    fun c => mem c (On.mono oC (by simp)) ((m c).on_of (Set.subset_union_right.trans big) fun a => On.mono (oN a) (by simp)), rC ▸ pos,
    mono.inf monotone_const, mG, by simp [top], cE.inf_eq_bot, inf, sup, fun c => (range c).le, by simpa [top], (rD.trans rC.symm).le, ?_, ?_⟩, rfl, rfl,
    fun c x => ⟨(m c).on_of big fun a => On.mono (x a) (by clear * - dU d; sites), keep' c fun a => On.inr (x a)⟩⟩
  · have a := (m false).excess_mean_le (c := 0) (fun _ => On.inr zD) zN' fun a h => (excess_eq_zero₂.2 (lD.trans (inf_le (not_imp_comm.1 (right a) h)))).le
    rw [(m false).of_const zD, ← ker] at a
    replace a := excess_eq_zero₂.1 (a.antisymm (exc_nonneg ..))
    have e : D ⊓ pre (π true - π false) ⊥ = D ⊓ (π true).ker := Lin.Sub.ext fun v => and_congr_right fun h => by simp [Op.mem_ker.1 (a h), funext_iff]
    have l : rk (D ⊓ (m true).of N) ≤ ε * r := by
      rw [← (m true).of_const zD, ← Mean.of_inf, Mean.rk_of _ fun a => (On _).inf (On.inr zD) (zN' a)]
      exact Partition.mean_le _ fun a h => by
        linarith only [excess_eq_rank_sub_rank_inf₂ D (N a), rD, (le_min (by linarith only [mul_nonneg ε0 pos.le]) (chinese a (mt (left a) h))).trans (onto.2 a).ge]
    rw [← excess_bot₂ (relImage ..), excess_relImage₂, excess_eq_rank_sub_rank_inf₂, e, ker, rC, rD]; linarith only [l, mul_nonneg ε0 pos.le]
  · have := excess_preimage_sub_le (Γ := Γ) (b := fun c => (m c).of b) idem range lC (fun c => keep' c fun a => On.inl (On.mono (ob a) sub))
      (fun c => On.indep (val c) uC (by clear * - dU sub; sites)) fun c => by
        rw [ker, ← (m c).of_sup zb zN', ← (m c).of_const zΓ]; exact (m c).excess_mean_le (fun _ => On.inr zΓ) (fun a => (On _).sup (zb a) (zN' a)) fun a _ => values a
    rw [ker, ker, rC] at this
    rw [excess_relImage₂, rC]
    linarith only [excess_triangle₄ (G q) (Γ ⊔ T 0) (pre (π true - π false) ((m true).of b)), this, near, diag, mul_le_mul_of_nonneg_right same pos.le]

end SteinbergForms.Descent.Transport

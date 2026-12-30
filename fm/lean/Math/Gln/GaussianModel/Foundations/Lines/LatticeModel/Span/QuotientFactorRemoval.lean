import Gln.GaussianModel.Foundations.Galois.LinearAlgebra
import Gln.GaussianModel.Foundations.Sites.Main

namespace GaussianFoundations.Lines.Span
open Lin.Sub Filter Topology Equiv
variable {Ω : Lin} [Tensor Ω] {ι κ : Type} [Finite ι] [Finite κ] {R S : Set Site}

theorem exists_copy (u : S.Countable → S = ∅) {A : Set Site} (c : A.Countable) (l : A ⊆ S) :
    ∃ g : Perm Site, (∀ s ∉ S, g s = s) ∧ Disjoint A (g '' A) := by
  by_cases h : S.Countable
  · exact ⟨1, fun _ _ => rfl, by simp [Set.subset_eq_empty l (u h)]⟩
  have i : (S \ A).Infinite := fun f => h ((f.countable.union c).mono (by simp))
  obtain ⟨n, hn⟩ := Set.countable_iff_exists_injective.1 c
  let v (a : A) := i.natEmbedding _ (n a)
  let e : A ⊕ A ↪ Site := ⟨Sum.elim Subtype.val (Subtype.val ∘ v),
    Subtype.val_injective.sumElim (Subtype.val_injective.comp ((i.natEmbedding _).injective.comp hn))
      fun a b e => (v b).2.2 ((congrArg (· ∈ A) e).mp a.2)⟩
  refine ⟨Perm.viaEmbedding (sumComm A A) e, fun s n => Perm.viaEmbedding_apply_of_notMem _ _ _ ?_, Set.disjoint_right.2 ?_⟩
  · rintro ⟨a | a, rfl⟩; exacts [n (l a.2), n (v a).2.1]
  · rintro _ ⟨a, m, rfl⟩ k
    exact (v ⟨a, m⟩).2.2 ((congrArg (· ∈ A) (Perm.viaEmbedding_apply (sumComm A A) e (.inl ⟨a, m⟩))).mp k)

variable (R S) in
structure IsControl (c : ∀ {κ : Type} [Finite κ], Ω.Sub (ι × κ) → Ω.Sub κ → Prop) : Prop where
  sites {κ : Type} [Finite κ] {Y} {K : Ω.Sub κ} : c Y K → On (R ∪ S) Y ∧ On S K
  self {κ : Type} [Finite κ] {K : Ω.Sub κ} : On S K → c (K.right ι) K
  sup {κ : Type} [Finite κ] {Y Y'} {K K' : Ω.Sub κ} : c Y K → c Y' K' → c (Y ⊔ Y') (K ⊔ K')
  inf {κ : Type} [Finite κ] {Y Y'} {K K' : Ω.Sub κ} : c Y K → c Y' K' → c (Y ⊓ Y') (K ⊓ K')
  map {κ κ' : Type} [Finite κ] [Finite κ'] (f : Mat κ κ') {Y K} : c Y K → c (Y.map (f.right ι)) (K.map f)
  comap {κ κ' : Type} [Finite κ] [Finite κ'] (f : Mat κ κ') {Y K} : c Y K → c (Y.comap (f.right ι)) (K.comap f)
  copy {κ : Type} [Finite κ] {g : Perm Site} {Y} {K : Ω.Sub κ} : (∀ s ∉ S, g s = s) → c Y K → c (perm g Y) (perm g K)
  limit {Y : ℕ → Ω.Sub (ι × Unit)} {K : ℕ → Ω.Sub Unit} {W} : (∀ n, c (Y n) (K n)) → Tendsto Y atTop (𝓝 W) →
    Tendsto (fun n => rk (K n)) atTop (𝓝 0) → c W ⊥

noncomputable def defect (s : ℝ) (Y : Ω.Sub (ι × Unit)) (K : Ω.Sub Unit) : ℝ := Nat.card ι - rk Y - s * (1 - rk K)

namespace IsControl
variable {c : ∀ {κ : Type} [Finite κ], Ω.Sub (ι × κ) → Ω.Sub κ → Prop} (h : IsControl R S c) (u : S.Countable → S = ∅)
include h

theorem exists_slope : ∃ s ≥ 0, (∀ {Y K}, c Y K → 0 ≤ defect s Y K) ∧ ∀ η > 0, ∃ Y K, c Y K ∧ defect s Y K < η * (1 - rk K) := by
  let A := {s | ∀ Y K, c Y K → 0 ≤ defect s Y K}
  have z : 0 ∈ A := fun Y _ _ => by simpa [defect] using rk_le_card Y
  have b : BddAbove A := ⟨Nat.card ι, fun s m => by simpa [defect, rk_bot] using m _ _ (h.self (Class.bot _))⟩
  have cl : IsClosed A := by
    simp only [A, Set.ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_le continuous_const (by unfold defect; fun_prop)
  refine ⟨sSup A, le_csSup b z, cl.csSup_mem ⟨_, z⟩ b _ _, fun η p => ?_⟩
  by_contra! n
  have : sSup A + η ≤ sSup A := le_csSup b fun Y K m => by have := n Y K m; simp only [defect] at this ⊢; linarith
  linarith

include u

theorem exists_small {s ε : ℝ} (pos : ∀ {Y K}, c Y K → 0 ≤ defect s Y K) (best : ∀ η > 0, ∃ Y K, c Y K ∧ defect s Y K < η * (1 - rk K))
    (p : 0 < ε) (l : ε ≤ 1) : ∃ Y K, c Y K ∧ defect s Y K ≤ ε ∧ rk K ≤ ε := by
  by_contra! n
  obtain ⟨Y₀, K₀, m₀, d₀⟩ := best (ε ^ 2 / 2) (by positivity)
  have k : rk K₀ < 1 := sub_pos.1 (pos_of_mul_pos_right ((pos m₀).trans_lt d₀) (by positivity))
  have z := rk_nonneg K₀
  have key (i : ℕ) : ∃ Y K, c Y K ∧ ε < rk K ∧ rk K ≤ rk K₀ ∧ rk K ≤ rk K₀ ^ i ∧ defect s Y K * rk K ≤ ε ^ 2 / 2 * (1 - rk K) := by
    induction i with
    | zero =>
      exact ⟨_, _, m₀, n _ _ m₀ (by nlinarith [mul_nonneg (sq_nonneg ε) z]), le_rfl, by simpa using k.le,
        (mul_le_of_le_one_right (pos m₀) k.le).trans d₀.le⟩
    | succ i ih =>
      obtain ⟨Y, K, m, a, b, b', d⟩ := ih
      obtain ⟨A, sub, cA, o⟩ := On.exists_countable (h.sites m).2
      obtain ⟨g, f, dis⟩ := exists_copy u cA sub
      have m' := h.inf m (h.copy f m)
      have r : rk (K ⊓ perm g K) = rk K * rk K := by simpa using (On.indep o (On.image o g) dis).rk_inf
      have e : defect s (Y ⊓ perm g Y) (K ⊓ perm g K) ≤ 2 * defect s Y K := by
        have := pos (h.sup m (h.copy f m))
        have a := rk_sup_add_inf Y (perm g Y); have b := rk_sup_add_inf K (perm g K)
        simp only [defect, Emb.rk_eq] at this a b ⊢
        linear_combination this - a + s * b
      have z' := rk_nonneg K
      refine ⟨_, _, m', n _ _ m' (e.trans (le_of_mul_le_mul_right ?_ p)), by nlinarith, by rw [r, pow_succ]; gcongr, ?_⟩
      · nlinarith [pos m, mul_nonneg (sq_nonneg ε) z']
      · grw [r, e]; nlinarith [mul_nonneg (sq_nonneg ε) (sq_nonneg (1 - rk K)), mul_le_mul_of_nonneg_right d z']
  obtain ⟨i, hi⟩ := exists_pow_lt_of_lt_one p k
  obtain ⟨_, _, -, a, -, b, -⟩ := key i
  linarith

variable [Complete Ω] (d : Disjoint R S)
include d

theorem exists_unit : ∃ W : Ω.Sub ι, On R W ∧ c (W.left Unit) ⊥ ∧ ∀ {Y K}, c Y K → Y ≤ W.left Unit ⊔ K.right ι := by
  obtain ⟨s, hs, pos, best⟩ := h.exists_slope
  choose Y K m a b using fun n : ℕ => h.exists_small u (ε := (1 / 2) ^ n) pos best (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
  have t : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have near (i k n) (hi : n ≤ i) (hk : n ≤ k) : exc (Y i) (Y k) ≤ (1 + s) * (1 / 2) ^ n := by
    have p := pos (h.sup (m i) (m k))
    have a := (a k).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk)
    have b := (b i).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) hi)
    simp only [defect, exc] at p a ⊢
    nlinarith [rk_sup_le (K i) (K k)]
  obtain ⟨W', lim⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0 (s := Y) _
    (fun i k n hi hk => add_le_add (near i k n hi hk) (near k i n hk hi)) (by simpa using (t.const_mul (1 + s)).add (t.const_mul (1 + s))))
  have tK := squeeze_zero (fun _ => rk_nonneg _) b t
  have w := h.limit m lim tK
  have r := le_of_tendsto_of_tendsto' ((((continuous_rk.tendsto _).comp lim).const_sub (Nat.card ι : ℝ)).sub ((tK.const_sub 1).const_mul s)) t a
  obtain ⟨W, o, rfl⟩ : ∃ W : Ω.Sub ι, On (R ∪ S) W ∧ W.left Unit = W' :=
    ⟨W'.comap (.pull Prod.fst), Class.comap _ (h.sites w).1, by ext; simp [Unique.forall_iff]⟩
  replace r : Nat.card ι - rk W - s ≤ 0 := by simpa using r
  have oW : On R W := by
    obtain ⟨A, sub, cA, o⟩ := On.exists_countable o
    obtain ⟨g, f, dis⟩ := exists_copy u (cA.mono Set.inter_subset_left) Set.inter_subset_right
    refine On.of_copy (S := R) (T := A ∩ S) (On.mono o fun s m => (sub m).imp_right (⟨m, ·⟩)) (fun s m => f s (d.notMem_of_mem_left m)) dis ?_
    have p := pos (h.sup (h.copy f w) w)
    replace p : s ≤ Nat.card ι - rk (perm g W ⊔ W) := by simpa [defect, ← left_sup, rk_bot] using p
    exact eq_of_le_of_rk_le (right_eq_sup.1 (eq_of_le_of_rk_le le_sup_right (by linarith))) (by simp)
  refine ⟨W, oW, w, fun {Y K} m => left_eq_sup.1 (eq_of_le_of_rk_le le_sup_left ?_)⟩
  have p := pos (h.sup (h.sup w (h.self (h.sites m).2)) m)
  simp only [defect, bot_sup_eq, sup_idem] at p
  rw [rk_left_sup_right (On.indep oW (h.sites m).2 d), Nat.card_unique (α := Unit), Nat.cast_one]
  nlinarith [rk_le_one K]

theorem exists_span : ∃ W : Ω.Sub ι, On R W ∧ c (W.left Unit) ⊥ ∧ ∀ {Y K}, c Y K → Y ≤ W.left κ ⊔ K.right ι := by
  classical
  obtain ⟨W, o, w, unit⟩ := h.exists_unit u d
  have := Fintype.ofFinite κ
  let p (k : κ) : Mat κ Unit := .pull fun _ => k
  have all : c (W.left κ) ⊥ := by
    have (s : Finset κ) : c (s.inf fun k => (W.left Unit).comap ((p k).right ι)) (s.inf fun k => ker (p k)) := by
      induction s using Finset.induction with
      | empty => simpa using h.self (κ := κ) (Class.top _)
      | insert k s _ ih => simpa using h.inf (h.comap (p k) w) ih
    convert this .univ <;> ext <;> simp [p, funext_iff]
  refine ⟨W, o, w, fun {Y K} m => ?_⟩
  let N := W.left κ ⊔ K.right ι
  replace m : c (N ⊔ Y) K := by simpa using h.sup (h.sup all (h.self (h.sites m).2)) m
  suffices ∀ s : Finset κ, ∀ y ∈ N ⊔ Y, (∀ i, ∀ k ∉ s, y (i, k) = 0) → y ∈ N from fun y m => this .univ y (le_sup_right (a := N) m) (by simp)
  intro s
  induction s using Finset.induction with
  | empty => intro y _ z; convert zero_mem N; exact funext fun _ => z _ _ (by simp)
  | insert k s _ ih =>
    intro y hy z
    let C : Ω.Sub κ := (insert k s)ᶜ.inf fun k => ker (p k)
    have mC {x} : x ∈ C ↔ ∀ l ∉ insert k s, x l = 0 := by simp [C, p, funext_iff, -Finset.compl_insert]
    have := unit (h.map (p k) (h.inf m (h.self (K := C) (by unfold C; in_class))))
      (mem_map_of_mem _ (x := y) ⟨hy, mem_right.2 fun i => mC.2 (z i)⟩)
    rw [right_map] at this
    obtain ⟨a, ha, _, ⟨b, hb, rfl⟩, e⟩ := mem_sup.1 this
    replace hb := mem_right.1 hb
    let a' (q : ι × κ) := if q.2 = k then a (q.1, ()) else 0
    have n : a' + b ∈ N := mem_sup.2 ⟨_, mem_left.2 fun l => by by_cases e : l = k <;> simp [a', e, mem_left.1 ha], _,
      mem_right.2 fun i => (hb i).1, rfl⟩
    refine sub_add_cancel y (a' + b) ▸ add_mem (ih _ (sub_mem hy (le_sup_left (b := Y) n)) fun i l hl => ?_) n
    by_cases q : l = k
    · simpa [a', p, q, sub_eq_zero] using (congrFun e (i, ())).symm
    · have : l ∉ insert k s := by simp [q, hl]
      simp [a', q, z i l this, mC.1 (hb i).2 l this]

end IsControl
end GaussianFoundations.Lines.Span

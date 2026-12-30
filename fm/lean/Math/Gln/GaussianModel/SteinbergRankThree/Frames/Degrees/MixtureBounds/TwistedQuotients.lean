import Gln.GaussianModel.SteinbergRankThree.Frames.Degrees.MixtureBounds.Submodularity

noncomputable section

namespace SteinbergRankThree.Twisted
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hulls Hodge Hodge.Variety Finset

variable {Ω : Lin} [Tensor Ω] {V : Variety Ω} {W K C W' K' C' U U' N : Ω.Sub Unit} {S T : Set Site} {θ : ℝ}

variable (V) in
structure Twist (S : Set Site) (W K C : Ω.Sub Unit) : Prop where
  finite : V.Finite (sys W K)
  const : V.const C
  le : C ≤ W
  exc_complement : exc C K = rk C
  excess_eq_rank_complement : exc W K = rk C
  on_W : On S W
  on_K : On S K
  on_C : On S C

variable (V) in
structure Good (W K C U : Ω.Sub Unit) : Prop where
  le : U ≤ C
  field : V.field U
  tame : Tame V (sys W (U ⊔ K))

namespace Twist
variable (t : Twist V S W K C)
include t

theorem const_W : V.const W := (Sys.over_sys.1 t.finite.over).1
theorem field_K : V.field K := (Sys.over_sys.1 t.finite.over).2.1
theorem pos : 0 < rk C := t.excess_eq_rank_complement ▸ (Sys.over_sys.1 t.finite.over).2.2

theorem copy (g : Equiv.Perm Site) : Twist V (g '' S) (perm g W) (perm g K) (perm g C) :=
  ⟨by simpa using t.finite, V.const.perm_mem _ t.const, (perm g).mono t.le, by simpa using t.exc_complement, by simpa using t.excess_eq_rank_complement, On.image t.on_W g,
    On.image t.on_K g, On.image t.on_C g⟩

theorem sys_mul (s : Twist V T W' K' C') (d : Disjoint S T) : sys W K * sys W' K' = sys (W ⊓ W') (K ⊔ K') :=
  sys_mul_of_disjoint d t.on_W t.on_K s.on_W s.on_K

theorem rk_inf (d : Disjoint T S) (u : On T U) : rk (U ⊓ C) = rk U * rk C := (On.indep u t.on_C d).rk_inf

theorem mul (s : Twist V T W' K' C') (d : Disjoint S T) : Twist V (S ∪ T) (W ⊓ W') (K ⊔ K') (C ⊓ C') where
  finite := t.sys_mul s d ▸ t.finite.mul s.finite
  const := Class.inf _ t.const s.const
  le := inf_le_inf t.le s.le
  exc_complement := by rw [excess_inf_sup_of_on_compl₂ t.on_C t.on_K (On.compl s.on_C d) (On.compl s.on_K d), t.exc_complement, s.exc_complement, s.rk_inf d t.on_C]
  excess_eq_rank_complement := by rw [excess_inf_sup_of_on_compl₂ t.on_W t.on_K (On.compl s.on_W d) (On.compl s.on_K d), t.excess_eq_rank_complement, s.excess_eq_rank_complement, s.rk_inf d t.on_C]
  on_W := Class.inf _ (On.inl t.on_W) (On.inr s.on_W)
  on_K := Class.sup _ (On.inl t.on_K) (On.inr s.on_K)
  on_C := Class.inf _ (On.inl t.on_C) (On.inr s.on_C)

theorem exc_eq_rk_of_le (l : U ≤ C) : exc U K = rk U := by
  linarith [excess_eq_rank_sub_rank_inf₂ U K, excess_eq_rank_sub_rank_inf₂ C K, t.exc_complement, rk_mono (inf_le_inf_right K l), rk_nonneg (U ⊓ K)]

theorem excess_sup_eq_rank_sub (l : U ≤ C) : exc W (U ⊔ K) = rk C - rk U := by rw [sup_comm, exc_sup_eq_sub_of_le (l.trans t.le), t.excess_eq_rank_complement, t.exc_eq_rk_of_le l]

theorem inf_sup (l : U ≤ C) (l' : U' ≤ C) : U ⊓ U' ⊔ K = (U ⊔ K) ⊓ (U' ⊔ K) := eq_of_le_of_rk_le (by order) <| by
  have h {U} (l : U ≤ C) : rk (U ⊔ K) - rk K = rk U := t.exc_eq_rk_of_le l
  have := rk_sup_add_inf (U ⊔ K) (U' ⊔ K)
  rw [← sup_sup_distrib_right] at this
  linarith [h l, h l', h (sup_le l l'), h (inf_le_left (b := U').trans l), rk_sup_add_inf U U']

theorem sup_eq : C ⊔ W ⊓ K = W := eq_of_le_of_rk_le (sup_le t.le inf_le_left) <| by
  have : rk (C ⊔ W ⊓ K) - rk (W ⊓ K) = exc C K := excess_inf_right_of_le₂ t.le K
  linarith [t.exc_complement, t.excess_eq_rank_complement, excess_eq_rank_sub_rank_inf₂ W K]

end Twist

variable [Complete Ω] {ξ : V.Cl}

theorem twist_const (n : V.const N) (z : N ≠ ⊥) (o : On S N) : Twist V S N ⊥ N :=
  ⟨.const (Sys.over_const n z), n, le_rfl, excess_bot₂ _, excess_bot₂ _, o, Class.bot _, o⟩

def surplus (ξ : V.Cl) (θ : ℝ) (W K U : Ω.Sub Unit) : ℝ := ξ ⬝ V.chern (sys W (U ⊔ K)) - exc W (U ⊔ K) * (ξ ⬝ V.cls (sys W K) + θ)

theorem surplus_perm (g) : surplus ξ θ (perm g W) (perm g K) (perm g U) = surplus ξ θ W K U := by
  simp only [surplus, ← Hom.map_sup, sys_perm, Emb.excess_hom_eq]

theorem Good.copy (u : Good V W K C U) (g) : Good V (perm g W) (perm g K) (perm g C) (perm g U) :=
  ⟨(perm g).mono u.le, V.field.perm_mem _ u.field, by simpa only [← Hom.map_sup, sys_perm] using u.tame⟩

namespace Twist
variable (t : Twist V S W K C)
include t

theorem good_top : Good V W K C C := ⟨le_rfl, V.le t.const, tame_sys.2 ⟨t.const_W, Class.sup _ (V.le t.const) t.field_K, by simp [t.excess_sup_eq_rank_sub]⟩⟩

theorem good_bot : Good V W K C ⊥ := ⟨bot_le, Class.bot _, tame (by simpa using t.finite)⟩

theorem sup_inf (n : Nef ξ) (θ) (u : Good V W K C U) (u' : Good V W K C U') : Good V W K C (U ⊔ U') ∧ Good V W K C (U ⊓ U') ∧
    surplus ξ θ W K (U ⊔ U') + surplus ξ θ W K (U ⊓ U') ≤ surplus ξ θ W K U + surplus ξ θ W K U' := by
  have l := sup_le u.le u'.le
  have l' := inf_le_left (b := U').trans u.le
  have e : exc W (U ⊔ U' ⊔ K) + exc W (U ⊓ U' ⊔ K) = exc W (U ⊔ K) + exc W (U' ⊔ K) := by
    linarith [t.excess_sup_eq_rank_sub l, t.excess_sup_eq_rank_sub l', t.excess_sup_eq_rank_sub u.le, t.excess_sup_eq_rank_sub u'.le, rk_sup_add_inf U U']
  have h := u.tame.sup_inf u'.tame
  rw [← t.inf_sup u.le u'.le, ← sup_sup_distrib_right] at h
  have ⟨a, b, c⟩ := h e
  refine ⟨⟨l, Class.sup _ u.field u'.field, a⟩, ⟨l', Class.inf _ u.field u'.field, b⟩, ?_⟩
  replace c := n.dot_le c
  simp only [dot_add, surplus] at c ⊢
  linear_combination c - (ξ ⬝ V.cls (sys W K) + θ) * e

theorem good_mul (s : Twist V T W' K' C') (d : Disjoint S T) (n : Nef ξ) (θ) (u : Good V W K C U) (o : On S U) :
    Good V (W ⊓ W') (K ⊔ K') (C ⊓ C') (U ⊓ C') ∧ surplus ξ θ (W ⊓ W') (K ⊔ K') (U ⊓ C') ≤ surplus ξ θ W K U * rk C' := by
  have m := t.mul s d
  have l := inf_le_inf_right C' u.le
  have f : V.field (U ⊓ C') := Class.inf _ u.field (V.le s.const)
  have e := sys_mul_of_disjoint d t.on_W (Class.sup _ o t.on_K) s.on_W s.on_K
  have r : exc (W ⊓ W') (U ⊓ C' ⊔ (K ⊔ K')) = exc W (U ⊔ K) * rk C' := by
    rw [m.excess_sup_eq_rank_sub l, t.excess_sup_eq_rank_sub u.le, s.rk_inf d o, s.rk_inf d t.on_C, sub_mul]
  have ⟨a, b⟩ := u.tame.mul s.finite
  rw [e] at a b
  have ⟨a, c⟩ := a.congr (Class.sup _ f m.field_K) <| eq_of_le_of_rk_le (inf_le_inf_left _ (by order)) <| by
    have := congrArg Sys.rank e
    simp only [Sys.rank_mul, Sys.rank_sys, s.excess_eq_rank_complement, ← r] at this
    simp only [excess_eq_rank_sub_rank_inf₂] at this; linarith
  refine ⟨⟨l, f, a⟩, ?_⟩
  replace c := n.dot_le (c.trans_eq b)
  simp only [dot_add, dot_smul, Sys.rank_sys, s.excess_eq_rank_complement, surplus, r, ← t.sys_mul s d, cls_mul t.finite s.finite] at c ⊢
  linarith

end Twist

theorem tame_mix {α : Type} [Fintype α] {Q : Partition Ω α} {A : α → Ω.Sub Unit} (q : Q.In V.const.toClass) (o : Q.In (On Sᶜ)) (n : V.const N)
    (oN : On S N) (oA : ∀ a, On S (A a)) (x : ∀ a, Tame V (sys N (A a))) :
    Tame V (sys N (Q.mix A)) ∧ V.chern (sys N (Q.mix A)) ≤ ∑ a, rk (Q a) • V.chern (sys N (A a)) := by
  classical
  let M (s : Finset α) := Q.mix fun a => if a ∈ s then A a else ⊤
  have off (s : Finset α) (a) : Q.Off (if a ∈ s then A a else ⊤) := by split; exacts [o.off_compl (oA a), Class.top _]
  have r (s) : exc N (M s) = ∑ a ∈ s, rk (Q a) * exc N (A a) := by
    simp [M, Q.excess_mix_right (o.off_compl oN) (off s), apply_ite (exc N), excess_eq_zero₂.2 (le_top (a := N))]
  have one (a) : Tame V (sys N (M {a})) ∧ V.chern (sys N (M {a})) = rk (Q a) • V.chern (sys N (A a)) := by
    have m (P : Class Ω) (b) : P (if b = a then ⊥ else ⊤ : Ω.Sub Unit) := by split; exacts [Class.bot _, Class.top _]
    let E := Q.mix fun b => (if b = a then ⊥ else ⊤ : Ω.Sub Unit)
    have e : sys N (A a) * sys ⊤ E = sys N (M {a}) := by
      rw [Maass.sys_mul oN (oA a) (Class.top _) (o.mix (m _)), inf_top_eq, sup_comm, ← Q.mix_sup_const (m _) (o.off_compl (oA a))]
      congr 2; ext1 b; split <;> simp [*]
    have k : exc ⊤ E = rk (Q a) := by simp [E, Q.excess_mix_right (Class.top _) (m _), apply_ite (exc ⊤)]
    obtain z | p := (rk_nonneg (Q a)).eq_or_lt
    · refine ⟨tame_sys.2 ⟨n, (q.mono V.le).mix fun b => ?_, by simp [r, ← z]⟩, by simp [chern, r, ← z]⟩
      split; exacts [(tame_sys.1 (x b)).2.1, Class.top _]
    have c : (sys ⊤ E).Over V.const V.const := Sys.over_sys.2 ⟨Class.top _, q.mix (m _), k ▸ p⟩
    simpa [e, cls_const c, k] using (x a).mul (.const c)
  suffices ∀ s, Tame V (sys N (M s)) ∧ V.chern (sys N (M s)) ≤ ∑ a ∈ s, rk (Q a) • V.chern (sys N (A a)) by simpa [M] using this univ
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨tame_sys.2 ⟨n, by simp [M], by simp [r]⟩, by simp [chern, r]⟩
  | insert a s m ih =>
    have i : M {a} ⊓ M s = M (insert a s) := (Q.mix_inf ..).symm.trans (Q.mix_congr fun b _ => by by_cases b = a <;> simp [*])
    have u : M {a} ⊔ M s = M ∅ := (Q.mix_sup (off _) (off _)).symm.trans (Q.mix_congr fun b _ => by by_cases b = a <;> simp [*])
    have ⟨_, t, h⟩ := (one a).1.sup_inf ih.1 (by simp [i, u, r, m])
    rw [sum_insert m, ← i, ← (one a).2]
    exact ⟨t, (le_add_of_nonneg_left (chern_nonneg _)).trans (h.trans (add_le_add le_rfl ih.2))⟩

end SteinbergRankThree.Twisted

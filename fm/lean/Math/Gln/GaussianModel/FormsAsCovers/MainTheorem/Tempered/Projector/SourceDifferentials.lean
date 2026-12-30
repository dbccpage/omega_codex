import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Smoothing.SourceOrders

noncomputable section

namespace FormsAsCovers.Summit.Tempered.Leaf

open Infinity Infinity.Newton Infinity.Tail Finset Matrix

variable {n : ℕ} {κ : Type} {d j l : ℤ} {V W : κ → Forms n} {B : FormOperator n}

def made (W : κ → Forms n) : Submodule ℂ (κ → Forms n) where
  carrier := {V | ∃ A ∈ ops n, A • W = V}
  zero_mem' := ⟨0, zero_mem _, zero_smul ..⟩
  add_mem' := by rintro _ _ ⟨_, a, rfl⟩ ⟨_, b, rfl⟩; exact ⟨_, add_mem a b, add_smul ..⟩
  smul_mem' c := by rintro _ ⟨_, a, rfl⟩; exact ⟨_, Subalgebra.smul_mem _ a c, rfl⟩

theorem made_op (h : V ∈ made W) (b : B ∈ ops n) : B • V ∈ made W := let ⟨_, a, e⟩ := h; ⟨_, mul_mem b a, e ▸ mul_smul ..⟩

inductive Ordered (W : κ → Forms n) (l : ℤ) : (κ → Forms n) → Prop
  | of {B : FormOperator n} {V : κ → Forms n} : Deg (-l) B → V ∈ made W → Ordered W l (B • V)
  | zero : Ordered W l 0
  | add {U V : κ → Forms n} : Ordered W l U → Ordered W l V → Ordered W l (U + V)

theorem Ordered.base (t : V ∈ made W) (_ : j ≤ 0) : Ordered W j V := .of Deg.one.mono t

theorem Ordered.op (v : Ordered W l V) (b : Deg d B) (h : j + d ≤ l := by omega) : Ordered W j (B • V) := by
  induction v with
  | of a t => rw [← mul_smul]; exact .of (b.mul a) t
  | zero => rw [smul_zero]; exact .zero
  | add _ _ p q => rw [smul_add]; exact p.add q

theorem many (t : V ∈ made W) (g : ∀ i x (s : Finset _), s.card < d → V i x s = 0) (h : j ≤ d + 2 - 2 * n) : Ordered W j V := by
  let u (q : Bool × Option (Fin n)) := wedgeOp q.1 (cov q.2)
  let v (q : Bool × Option (Fin n)) := contractOp q.1 (vec q.2)
  have mem (q) : v q ∈ ops n := by
    have m := contractOp_timesG_mem q.1 (dualP_mem_invariants (n := n))
    obtain ⟨e, _ | i⟩ := q; exact m
    convert sub_mem (IsGen.contract e (.inl i)).mem (mul_mem (βC_mem i e) m) using 1
    exact FormOperator.ext fun W x _ => by simp [v, contractOp_apply, vec, mate, sub_smul, mul_smul, smul_sum, -Fintype.sum_sum_type]
  have dual (q r) : ac (u q) (v r) = if q = r then 1 else 0 := by
    obtain ⟨e, i⟩ := q; obtain ⟨f, k⟩ := r
    refine (ac_clOp true false e f (cov i) (vec k) (if i = k then 1 else 0) fun _ x m => ?_).trans (by by_cases h : i = k <;> simp [h])
    have s (k : Fin n) : (vec (some k) · x) = Sum.elim (Pi.single k 1) 0 - beta x k • (mate true · x) := by
      ext (_ | _) <;> simp [vec, dualFrame_inl, Pi.single_apply, beta_apply]
    have a : cov (n := n) none = kept true ∧ vec (n := n) none = mate true := ⟨rfl, rfl⟩
    cases i <;> cases k <;> simp [s, a, cov_some, kept_true, mate_true, pi_tau m, Pi.single_apply, eq_comm]
  have (F : Finset (Bool × Option (Fin n))) : ∀ (j d : ℤ) (A : FormOperator n) (V : κ → Forms n), A ∈ ops n → (∀ q ∈ F, ∃ s : ℂ, A * u q = s • (u q * A)) →
      V ∈ made W → (∀ i x (s : Finset _), s.card < d → V i x s = 0) → j ≤ d + F.card - 4 * n → Ordered W j (A • V) := by
    induction F using Finset.induction with
    | empty =>
      intro j d A V a _ t g h
      by_cases o : j ≤ 0; exact .base (made_op t a) o
      obtain rfl : V = 0 := funext fun i => Forms.ext fun x _ => funext fun s => g i x s (by have := s.card_le_univ; simp at this h; omega)
      rw [smul_zero]; exact .zero
    | insert q F m p =>
      intro j d A V a c t g h
      rw [card_insert_of_notMem m] at h
      obtain ⟨s, e⟩ := c q (mem_insert_self ..)
      have c (z : ℂ) (r) (o : r ∈ F) : ∃ s : ℂ, z • (A * v q) * u r = s • (u r * z • (A * v q)) := by
        obtain ⟨s, e⟩ := c r (mem_insert_of_mem o)
        refine ⟨-s, ?_⟩
        rw [smul_mul_assoc, mul_assoc, eq_neg_of_add_eq_zero_right ((dual r q).trans (ite_eq_right (ne_of_mem_of_not_mem o m))), mul_neg, ← mul_assoc, e]
        simp only [smul_mul_assoc, mul_smul_comm, mul_assoc]; module
      have a (z : ℂ) := Subalgebra.smul_mem _ (mul_mem a (mem q)) z
      convert ((p (j - 1) d _ V (a s) (c s) t g (by omega)).op (j := j) (deg_cov q.1 q.2)).add
        (p j (d + 1) _ (u q • V) (a 1) (c 1) (made_op t (deg_cov ..).mem) (fun i x s o => ?_) (by omega)) using 1
      · rw [← mul_smul, ← mul_smul, ← add_smul, one_smul, mul_smul_comm, ← mul_assoc, ← smul_mul_assoc, ← e, mul_assoc, mul_assoc, ← mul_add, ← ac, dual]
        simp
      change wedgeOp _ _ _ x s = 0
      rw [wedgeOp_apply, Finset.sum_apply]
      refine sum_eq_zero fun b _ => ?_
      by_cases y : idx q.1 b ∈ s
      · simp [ExteriorFockSpace.wedge_apply, g i x (s.erase _) (by have := card_erase_lt_of_mem y; omega : (#(s.erase (idx q.1 b)) : ℤ) < d)]
      · simp [ExteriorFockSpace.wedge_apply, y]
  exact this univ j d 1 V (one_mem _) (fun _ _ => ⟨1, by simp⟩) t g (by simp; omega)

theorem source_order {k : ℕ} {W : κ → Forms (k + 2)} (s : ∀ i, Capelli.Slides (W i))
    (g : ∀ i, IsDegree (2 * k + 2) (W i)) : Ordered W 2 ((d₁ : FormOperator (k + 2)) • W) ∧ Ordered W 2 ((d₂ : FormOperator (k + 2)) • W) := by
  have t : W ∈ made W := ⟨1, one_mem _, one_smul ..⟩
  have o (e : Bool) : (Capelli.weyl (n := k + 2) e).IsSource W := ⟨funext fun i => ((s i).isSource e).eu,
    funext fun i => ((s i).isSource e).dw, funext fun i => ((s i).isSource e).dσ, funext fun i => ((s i).isSource e).ισ⟩
  have w (e : Bool) := (Capelli.within_ops e).mono (show ops (k + 2) ≤ Capelli.keeper _ (made W) from fun _ b _ w => made_op w b)
  have key {e V} (m : V ∈ Capelli.order (Capelli.weyl (n := k + 2) e).orderOneOperators (made W) 1) : Ordered W 2 ((part (2 * k + 3) : FormOperator (k + 2)) • V) := by
    induction m using Submodule.span_induction with
    | mem _ m =>
      obtain ⟨B, y, V, t, rfl⟩ := m; obtain ⟨w, b, e⟩ := of_mem_orderOneOperators y (2 * k + 3)
      rw [← mul_smul, e, mul_smul]
      exact (Leaf.many (j := 2 - w) (d := 2 * k + 3 + 1 - w) (made_op t part_mem) (fun i x s h => (part_apply ..).trans (ite_eq_right h.ne)) (by omega)).op b
    | zero => rw [smul_zero]; exact .zero
    | add _ _ _ _ p q => rw [smul_add]; exact p.add q
    | smul c _ _ p => rw [smul_comm]; exact p.op (.const c)
  have same {V : κ → Forms (k + 2)} (g : ∀ i, IsDegree (2 * k + 2 + 1) (V i)) : V = (part (2 * k + 3) : FormOperator (k + 2)) • V :=
    funext fun i => Forms.ext fun x _ => funext fun s => .trans (by split_ifs; exacts [rfl, g i x s (by omega)]) (part_apply ..).symm
  have a (e : Bool) := key ((o e).del_mem (w e) t); have b (e : Bool) := key ((o e).theta_mem (w e) t)
  simp only [Capelli.weyl_del, Capelli.weyl_theta] at a b
  rw [same (V := (d₁ : FormOperator (k + 2)) • W) fun i => (g i).d₁, same (V := (d₂ : FormOperator (k + 2)) • W) fun i => (g i).d₂, d₁, d₂, add_smul, sub_smul, smul_add, smul_sub,
    sub_eq_add_neg]
  exact ⟨(a _).add (b _), (a _).add ((b _).op Deg.one.neg)⟩

end FormsAsCovers.Summit.Tempered.Leaf

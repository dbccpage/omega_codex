import Gln.GaussianModel.SteinbergForms.Canonical.Forms.RationalLineBundles

noncomputable section
namespace SteinbergForms.Canonical.Forms
open Matrix Finset Filter Topology GaussianFoundations GaussianFoundations.Laurent
open Fintype (card)

set_option linter.unusedSectionVars false

variable {m : ℕ} {A a b ι : Type} [Ring A] [Sited A] [Filtered A] [Space A m] [Constants A] [Common A] [Spanning A] [NeZero m] [Fintype a] [Fintype b] [Fintype ι]
  {v w : Width} {q : (R A)ˣ} {L M : Len m A}

theorem exists_packed {s : Matrix a b A} (h : ∀ i j, s i j ∈ sec q w) : ∃ N : ℕ, ∃ x ∈ sec q w, ∀ (L : Len m A) v, L.len (fun _ => v) s = N * L.row v fun _ : Unit => x := by
  classical
  obtain ⟨I, _, _, ⟨i⟩, ⟨j⟩⟩ : ∃ (I : Type) (_ : Fintype I), Nonempty I ∧ Nonempty (a ↪ I) ∧ Nonempty (b ↪ I) :=
    ⟨Option (a ⊕ b), inferInstance, inferInstance, ⟨.trans .inl .some⟩, ⟨.trans .inr .some⟩⟩
  let X : Matrix (I × Unit) a A := of fun x k => if x.1 = i k then 1 else 0
  let Y : Matrix b (I × Unit) A := of fun k y => if y.1 = j k then 1 else 0
  obtain ⟨e, he, u, -, far⟩ := exists_units A I Set.countable_empty (X * (s * Y))
  refine ⟨card I, ∑ x, ∑ y, (X * (s * Y)) (x, ()) (y, ()) * e x y, sum_mem fun x _ => dot_sec (fun y => ?_) (he x), fun L v =>
    .trans (le_antisymm (L.sub (i ·, ()) (j ·, ()) (by simp [mul_apply, X, Y])) (L.le X Y (fun _ _ => ?_) rfl)) (u.pack L (const_form <| he · ·) (fun _ => v) far)⟩
  · simp only [mul_apply, Finset.mul_sum]; exact sum_mem fun _ _ => sum_mem fun _ _ => by dsimp [X, Y]; split_ifs <;> simp [h]
  · dsimp [Y]; split <;> simp [Filtered.one_mem]

def across (b : Type) [DecidableEq b] (t : ι → A) : Matrix b (ι × b) A := of fun i j => if i = j.2 then t j.1 else 0

def Len.Part (L : Len m A) : Prop := ∃ c : ℕ, ∀ {a b k : Type} [Fintype a] [Fintype b] [Fintype k] {u v} {h : Matrix a b A} {C : Matrix b k A},
  Maps u v C → h * C = 0 → L.null v h - L.len u C ≤ c * (ℓ.null v h - ℓ.len u C)

theorem Len.Part.onto (h : L.Part) {x : b → A} (k : ∀ i, x i ∈ form w) (l : vol m (v + w) ≤ ℓ.row v x) : vol m (v + w) ≤ L.row v x := by
  obtain ⟨c, h⟩ := h
  simpa [Len.null] using (h (h := (0 : Matrix Unit Unit A)) (C := of fun _ => x) (u := fun _ => v) (v := fun _ => v + w) (fun _ i => widen (k i)) (by simp)).trans
    (mul_nonpos_of_nonneg_of_nonpos c.cast_nonneg (by simpa [Len.null]))

variable (hL : L.Part) (hM : M.Part)
  (even : ∀ {q w} {x : A}, x ∈ sec q w → ∃ g ≥ 0, ∀ v, (L.row v fun _ : Unit => x) ≤ vol m (v + w) * g ∧ vol m v * g ≤ M.row v fun _ : Unit => x) (p : ∀ k, 0 < v k)
include hL hM even p

theorem exists_growth {δ κ : ℝ} (d : 0 < δ) (big : 1 < κ) : ∃ N : ℕ, ∃ c > (N : ℝ), ∀ F : Sheaf A ∅, ∃ G : Sheaf A ∅, card G.b = N * card F.b ∧
    c * (L.null (fun _ => v) F.J - κ * M.null (fun _ => dg δ + v) F.J) ≤ L.null (fun _ => v) G.J - κ * M.null (fun _ => dg δ + v) G.J := by
  classical
  have V := vol_pos (m := m) p
  obtain ⟨W, wide, gap⟩ := ((eventually_gt_atTop 0).and ((tendsto_vol m v).eventually_lt_const big)).exists
  rw [div_lt_iff₀ (vol_pos (w := dg W) fun _ => wide), ← sub_pos] at gap
  obtain ⟨q, -, dense⟩ := exists_dense A (w := dg W) (by widths) Set.countable_empty
  obtain ⟨ι, _, t, ht, onto⟩ := dense.2 (v := dg δ) fun _ => d
  refine ⟨card ι, _, lt_add_of_pos_right _ (div_pos gap V), fun F => ?_⟩
  choose Q _ k using F.rat
  obtain ⟨e, -, -, f⟩ := Len.Spanned.free Spanning.out p k Set.countable_empty
  choose κ' _ s hs z l using fun n : ℕ => f (1 / (n + 1)) Nat.one_div_pos_of_nat
  obtain ⟨g, far⟩ := exists_apart_copy t fun i : Σ n, F.b × κ' n => s i.1 i.2.1 i.2.2
  obtain ⟨o⟩ : Nonempty ι := Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero fun e => (vol_pos fun _ => add_pos d wide).not_ge (onto.trans ((ℓ.le_source ..).trans (by simp [e]))))
  have maps (b) [DecidableEq b] u : Maps (fun _ => u) (fun _ => u + dg W) (across b (g • t)) := fun _ _ => by dsimp [across]; split; exacts [widen (smul_form g (ht _).2), zero_mem _]
  have comm n : across F.b (g • t) * many ι (s n) = s n * across (κ' n) (g • t) := by ext i j; simpa [across, mul_apply, Fintype.sum_prod_type] using (Sited.commute ((far.apply j.1).symm.apply ⟨n, i, j.2⟩)).symm.eq
  have kills n : many ι F.J * many ι (s n) = 0 := by ext i j; simpa [mul_apply, Fintype.sum_prod_type] using fun _ => congr($(z n) i.2 j.2)
  have maps' n u : Maps (fun _ => u) (fun _ => u + v) (many ι (s n)) := fun _ _ => by dsimp; split; exacts [widen (hs ..).2, zero_mem _]
  refine ⟨⟨⟨fromRows (across F.b (g • t)) (many ι F.J)⟩, (o, F.e), by simpa using Nominal.lies _, Sum.rec (fun _ => ⟨g • q, by simpa using Nominal.lies _, fun _ => ?_⟩)
    fun i => ⟨Q i.2, by simpa using Nominal.lies _, fun _ => by dsimp; split <;> simp [k]⟩⟩, Fintype.card_prod .., ?_⟩
  swap; · dsimp [across]; split; exacts [(smul_sec g (ht _)).1, zero_mem _]
  have eq (L : Len m A) u : L.null (fun _ => u) (fromRows (across F.b (g • t)) (many ι F.J)) = card ι * L.null (fun _ => u) F.J - L.rel (fun _ => u) (across F.b (g • t)) (many ι F.J) := by
    rw [Len.rel, L.copies fun _ => u]; simp [Len.null]; ring
  obtain ⟨c, part⟩ := hL
  let err ε := L.null (fun _ => dg ε + v) F.J - L.null (fun _ => v) F.J + c * (ℓ.null (fun _ => dg ε + v) F.J - ℓ.null (fun _ => v) F.J + ε)
  let G := M.rel (fun _ => dg δ + v) (across F.b (g • t)) (many ι F.J) / vol m (dg W)
  have key (n : ℕ) : let ε : ℝ := 1 / (n + 1)
      L.null (fun _ => v) F.J ≤ vol m (dg ε + v) * G + err ε ∧ L.rel (fun _ => v) (across F.b (g • t)) (many ι F.J) ≤ vol m (dg ε + dg W + v) * G + card ι * err ε := by
    intro ε
    have le : (fun _ : ι × F.b => v) ≤ fun _ => dg ε + v := fun _ _ => by simp; positivity
    obtain ⟨N, x, hx, pack⟩ := exists_packed (hs n)
    obtain ⟨y, -, even⟩ := even hx
    have low : N * y ≤ G := by
      have i := M.sylvester (s n) (maps _ (dg δ))
      have j := M.sub (f := across (κ' n) (g • t)) (g := many (κ' n) (of fun _ : Unit => g • t)) (v := fun _ => dg δ) (u := fun _ => dg δ) (·.1) .swap fun _ _ => rfl
      grw [M.copies fun _ => dg δ, ← Len.row, ← hM.onto (x := g • t) (fun i => smul_form g (ht i).2) (by simpa)] at j
      grw [size_const, ← comm, M.le_rel _ (maps' n _) (kills n), pack, ← M.row_mono (w := dg W) _ (by widths), ← (even _).2] at i
      exact (le_div_iff₀ (vol_pos (w := dg W) fun _ => wide)).2 (by linarith)
    have up u : L.len (fun _ => u) (s n) ≤ vol m (u + v) * G := by have := vol_nonneg m (u + v); grw [pack, (even u).1, ← low, mul_left_comm]
    have i := part (u := fun _ => dg ε) (v := fun _ => dg ε + v) (fun _ _ => widen (hs n ..).2) (z n)
    have j := (L.rel_le (g := across _ (g • t)) (k := many ι F.J) 1 1 1 (.one le) (by simp) (by simp)).trans (L.rel_le_span (across _ (g • t)) (maps' n (dg ε)) (kills n))
    rw [Len.null, L.copies fun _ => dg ε, L.copies fun _ => dg ε + v] at j
    have k := L.null_mono F.J (v := fun _ => v) (v' := fun _ => dg ε + v) fun _ _ => by simp; positivity
    replace i : L.null (fun _ => dg ε + v) F.J - L.len (fun _ => dg ε) (s n) ≤ err ε := by
      dsimp only [err]; linarith [mul_le_mul_of_nonneg_left (show _ ≤ ℓ.len (fun _ => dg ε) (s n) + ε from l n) c.cast_nonneg]
    refine ⟨by linarith [up (dg ε)], ?_⟩
    grw [j, comm, L.right _ (maps _ _), up, ← i]; simp only [Len.null, size_const, Fintype.card_prod]; push_cast; linarith
  have lim {f : ℝ → ℝ} {x} (h : ∀ n : ℕ, x ≤ f (1 / (n + 1))) (c : Continuous f) := ge_of_tendsto' ((c.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat) h
  have i := lim (f := fun ε => vol m (dg ε + v) * G + err ε) (key · |>.1) (by fun_prop)
  have j := lim (f := fun ε => vol m (dg ε + dg W + v) * G + card ι * err ε) (key · |>.2) (by fun_prop)
  simp [err] at i j
  replace i := (sub_le_self _ (mul_nonneg (one_pos.trans big).le (sub_nonneg.2 (M.le_source (fun _ => dg δ + v) F.J)))).trans i
  replace i := mul_le_mul_of_nonneg_left i (div_pos gap V).le
  rw [← mul_assoc, div_mul_cancel₀ _ V.ne', ← Len.null] at i
  have : κ * (vol m (dg W) * G) = κ * _ := congrArg _ (mul_div_cancel₀ _ (vol_pos fun _ => wide).ne')
  dsimp only; rw [eq, eq]; linarith

theorem len_le_len_of_mem_ratio {r : Matrix a b A} {Q : a → (R A)ˣ} (k : ∀ i j, r i j ∈ ratio 1 (Q i)) : M.len (fun _ => v) r ≤ L.len (fun _ => v) r := by
  classical
  obtain _ | ⟨⟨e⟩⟩ := isEmpty_or_nonempty b; simp [Subsingleton.elim r 0]
  by_contra! l
  obtain ⟨δ, d, l⟩ := (small (f := fun t => (1 + t) * M.null (fun _ => dg t + v) r) (g := fun _ => L.null (fun _ => v) r) (by simpa [Len.null])).pos
  obtain ⟨N, c, lt, step⟩ := exists_growth hL hM even p d (lt_add_of_pos_right 1 d)
  have z := N.cast_nonneg.trans_lt lt
  have this (n : ℕ) : ∃ F : Sheaf A ∅, card F.b = N ^ n * card b ∧ c ^ n * (L.null (fun _ => v) r - (1 + δ) * M.null (fun _ => dg δ + v) r) ≤
      L.null (fun _ => v) F.J - (1 + δ) * M.null (fun _ => dg δ + v) F.J := by
    induction n with
    | zero => exact ⟨⟨⟨r⟩, e, by simpa using Nominal.lies _, fun i => ⟨_, by simpa using Nominal.lies _, k i⟩⟩, by simp⟩
    | succ n h => obtain ⟨F, e, h⟩ := h; exact (step F).imp fun _ k => ⟨by rw [k.1, e]; ring, by grw [← k.2, ← h, pow_succ', mul_assoc]⟩
  refine (sub_pos.2 l).not_ge (ge_of_tendsto' (zero_mul (card b * vol m v) ▸
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one z).2 lt)).mul_const _) fun n => ?_)
  obtain ⟨F, e, h⟩ := this n
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀' (by positivity)]
  exact h.trans ((sub_le_self _ (mul_nonneg (by positivity) (sub_nonneg.2 (M.le_source ..)))).trans ((sub_le_self _ (L.nonneg ..)).trans (by simp [e, mul_assoc])))

omit p in
theorem len_le_len_of_mem_ratio₂ {r : Matrix a b A} {Q : a → (R A)ˣ} {q : b → (R A)ˣ} {w : b → Width} (k : ∀ i j, r i j ∈ ratio (q j) (Q i)) (h : ∀ j, IsLine (q j) (w j)) :
    M.len w r ≤ L.len w r := by
  obtain ⟨S, c, on⟩ := exists_lies (r, q)
  rw [lies_prod] at on
  obtain ⟨δ, d, n, off, -, g⟩ := exists_thin h c on.2 0
  obtain ⟨κ, _, t, ht, l⟩ := exists_onto g
  have maps : Maps (fun _ => dg δ) w t := fun _ _ => widen (ht ..).2
  have i := len_le_len_of_mem_ratio hL hM even (v := dg δ) (fun _ => d) (r := r * t) fun i j => sum_mem fun l _ => mul_ratio (twist_ratio (k i l) ((on.1.apply i).apply l) off) (ht l j).1
  obtain ⟨c, part⟩ := hM
  have j := (part (h := (0 : Matrix Unit b A)) maps (by simp)).trans (mul_nonpos_of_nonneg_of_nonpos c.cast_nonneg (by simpa [Len.null] using l))
  rw [Len.null, Len.zero] at j; linarith [M.sylvester r maps, L.right r maps]

end SteinbergForms.Canonical.Forms

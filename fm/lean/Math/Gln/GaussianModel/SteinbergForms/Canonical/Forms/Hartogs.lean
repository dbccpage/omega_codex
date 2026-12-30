import Gln.GaussianModel.SteinbergForms.Canonical.Forms.ToricMonomials

noncomputable section
namespace SteinbergForms.Canonical.Forms.Len
open Matrix Finset Filter GaussianFoundations GaussianFoundations.Laurent

variable {m : ℕ} {A a b d : Type} [Ring A] [Filtered A] (L : Len m A) [Fintype a] [Fintype b] [Fintype d] {w : b → Width} {z : b → A} {u v : Width} {y : A}

def modulo (w : b → Width) (z : b → A) (v : Width) (s : a → Width) (x : a → A) : ℝ :=
  L.len (Sum.elim s (v - w ·)) (of fun _ : Unit => Sum.elim x z) - L.len (v - w ·) (of fun _ : Unit => z)

theorem modulo_le {s : a → Width} {x : a → A} {t : d → Width} {y : d → A} (e : a → d) (h : ∀ i, y (e i) = x i ∧ s i ≤ t (e i)) : L.modulo w z v s x ≤ L.modulo w z v t y :=
  sub_le_sub_right (L.sub id (Sum.map e id) (by simp [h]) (by simp [h])) _

theorem modulo_mul (hz : ∀ i, z i ∈ form (w i)) (hy : y ∈ form u) (c : ∀ i, Commute (z i) y) {s : a → Width} {x : a → A} (hx : ∀ i, x i ∈ form (v - s i)) :
    L.modulo w z (v + u) s (y * x ·) ≤ L.modulo w z v s x ∧
      L.modulo w z v s x + L.modulo w z (v + u) (fun _ : Unit => v) (fun _ => y) ≤ L.rest w z v + L.modulo w z (v + u) s (y * x ·) := by
  classical
  let X := of fun _ : Unit => Sum.elim (fun _ : Unit => y) z
  let C := fromBlocks (of fun _ : Unit => Sum.elim x z) 0 0 (1 : Matrix b b A)
  let t := Sum.elim (Sum.elim s (v - w ·)) (v + u - w ·)
  have k := L.blocks (Sum.elim s (v - w ·)) (v + u - w ·) (of fun _ : Unit => Sum.elim x z) (1 : Matrix b b A) 0
  have i := L.sylvester (u := t) (v := Sum.elim (fun _ => v) (v + u - w ·)) X (C := C) (.blocks (fun _ => Sum.rec hx (widen <| hz ·)) .zero .zero .one)
  have j := L.frobenius (v := t) (u := Sum.elim (v - w ·) (v + u - w ·)) X C (.sub (e := Sum.map .inr id) (by simp [t]))
  have p := (L.blocks (v - w ·) (v + u - w ·) (of fun _ : Unit => z) (1 : Matrix b b A) 0).2
  have diag : Maps (v - w ·) (v + u - w ·) (Matrix.diagonal fun _ => y) := fun _ _ => by rw [diagonal_apply]; split <;> simp [*]
  rw [show C * submatrix (1 : Matrix ((a ⊕ b) ⊕ b) ((a ⊕ b) ⊕ b) A) id (Sum.map Sum.inr id : b ⊕ b → _) = fromBlocks (of fun _ : Unit => z) 0 0 (1 : Matrix b b A) by
    ext (_ | _) (_ | _) <;> rw [mul_apply] <;> simp [C, one_apply]] at j
  have q := L.le (u := Sum.elim (v - w ·) (v + u - w ·)) (v := (v + u - w ·)) (f := of fun _ : Unit => z) (g := X * fromBlocks (of fun _ : Unit => z) 0 0 (1 : Matrix b b A)) 1
    (fromCols (.diagonal fun _ => y) 1) (fun i => Sum.rec (diag i) (Maps.one (u := (v + u - w ·)) le_rfl i))
    (by rw [Matrix.one_mul]; ext _ (_ | _) <;> simp only [mul_apply] <;> simp [X, one_apply, diagonal_apply, (c _).eq])
  have e : L.len t (X * C) = L.len (Sum.elim s (v + u - w ·)) (of fun _ : Unit => Sum.elim (y * x ·) z) := le_antisymm
    (L.le 1 (fromBlocks (fromCols 1 0) 0 (fromCols 0 (.diagonal fun _ => y)) 1)
      (.blocks (fun i => Sum.rec (Maps.one le_rfl i) fun _ => zero_mem _) .zero (fun i => Sum.rec (fun _ => zero_mem _) (diag i)) .one)
      (by rw [Matrix.one_mul]; ext _ ((_ | _) | _) <;> simp only [mul_apply] <;> simp [X, C, one_apply, diagonal_apply, (c _).eq]))
    (L.sub id (Sum.map .inl id) (by simp [mul_apply, X, C, one_apply]) (by simp [t]))
  simp only [one, size, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique] at i k p
  unfold modulo rest; constructor <;> linarith

theorem modulo_two {a c : A} {s t : Width} (p : u ≤ s) (q : u ≤ t) : L.modulo w z v ![u, u] ![a, c] + L.modulo w z v ![s, t] ![c, c] ≤
    L.modulo w z v ![u, s] ![a, c] + L.modulo w z v ![u, t] ![a, c] := by
  classical
  let f := of fun _ : Unit => Sum.elim ![a, c] z
  have maps {s} (p : u ≤ s) : Maps (Sum.elim ![u, u] (v - w ·)) (Sum.elim ![u, s] (v - w ·)) (1 : Matrix _ _ A) := .one (Sum.rec (by simpa) (by simp))
  have := (L.two (f := fromBlocks f 0 f f) (v := Sum.elim (Sum.elim ![u, s] (v - w ·)) (Sum.elim ![u, t] (v - w ·))) (g := f) (u := Sum.elim ![u, u] (v - w ·))
    (s := Sum.elim ![s, t] (v - w ·)) (h := of fun _ : Unit => Sum.elim ![c, c] z) .inl (fromRows 1 (-1)) .inr (Sum.elim ![.inl (.inl 1), .inr (.inl 1)] (.inl <| .inr ·))
    (Sum.rec (maps p) (neg_mem <| maps q · ·)) (by simp [fromBlocks_mul_fromRows]) (by simp [fromBlocks_mul_fromRows]) (by simp [f]) (by simp)).trans <|
      (L.le_left (fromBlocks 1 0 1 1) (by simp [fromBlocks_multiply])).trans (L.blocks _ _ f f 0).1
  unfold modulo; linarith

theorem rest_le {u : a → Width} {y : a → A} (e : b → a) (h : ∀ i, u (e i) = w i ∧ y (e i) = z i) (v) : L.rest u y v ≤ L.rest w z v :=
  sub_le_sub_left (L.sub id e (by simp [h]) (by simp [h])) _

theorem modulo_eq (s : a → Width) (x : a → A) : L.modulo w z v (v - s ·) x = L.rest w z v - L.rest (Sum.elim s w) (Sum.elim x z) v := by
  rw [modulo, rest, rest, sub_sub_sub_cancel_left]; congr 2; ext1 (_ | _) <;> rfl

variable [Sited A] {L} (M : L.Monomials)

theorem Monomials.rest_eq {i : b → _} (h : ∀ j, M.Is (i j) (w j) (z j)) (p : Pairwise fun j l => i j = i l → w j * w l = 0) {l : List b} (n : l.Nodup) (all : ∀ j, j ∈ l) :
    L.rest w z = drop m (l.map w) := by
  classical
  let e := n.getEquivOfForallMemList l all
  rw [show l.map w = .ofFn (w <| e ·) from (List.ofFn_getElem_eq_map ..).symm]
  exact .trans (funext fun v => (L.rest_le e (by simp) v).antisymm (L.rest_le e.symm (by simp) v)) (M.rest (h <| e ·) (p.comp_of_injective e.injective))

abbrev Var (m : ℕ) := Fin 2 × {i : Fin (m + 1) // i ≠ 0}

theorem growth {f : Finset (Var m) → Width → ℝ} {t : ℝ} [NeZero m] (pos : ∀ s v, 0 ≤ f s v)
    (step : ∀ s, ∀ a ∉ s, ∀ v, f (insert a s) (v + Pi.single a.1 t) + f s v ≤ f s (v + Pi.single a.1 t))
    (last : ∀ k : ℕ, f univ v ≤ f univ (v + Pi.single 0 (k * t)) + f univ (v + Pi.single 1 (k * t))) (N : ℕ) :
    f univ v * N ^ (2 * m - 1) ≤ 2 * f ∅ (v + dg ((2 * m - 1 : ℕ) * N * t)) := by
  obtain ⟨g, e⟩ : ∃ g : _ → (Fin 2 → ℕ) → ℝ, ∀ s x, g s x = f s (v + (x · * t)) := ⟨_, fun _ _ => rfl⟩
  have le s a (n : a ∉ s) x : g (insert a s) x ≤ g s x := by
    have k (u : Width) := (le_add_of_nonneg_right (pos ..)).trans (step s a n (u - Pi.single a.1 t))
    simp only [sub_add_cancel] at k; simp only [e, k]
  have sum s a (n : a ∉ s) x N : ∑ k ∈ range N, g (insert a s) (x + Pi.single a.1 (k + 1)) + g s x ≤ g s (x + Pi.single a.1 N) := by
    induction N with
    | zero => simp
    | succ N h =>
      grw [sum_range_succ_comm, add_assoc, h]; simp only [e]
      convert step s a n (v + ((x + Pi.single a.1 N : _ → ℕ) · * t)) using 2 <;> [congr 1; skip] <;> ext k <;> by_cases k = a.1 <;> simp [*] <;> ring
  replace pos s x : 0 ≤ g s x := e s x ▸ pos ..
  have mono s (a : Var m) (n : a ∉ s) x N : g s x ≤ g s (x + Pi.single a.1 N) := (le_add_of_nonneg_left (sum_nonneg fun _ _ => pos ..)).trans (sum s a n x N)
  let a (k : Fin 2) : Var m := (k, ⟨1, by simp [NeZero.ne m]⟩)
  have anti x : Antitone (g · x) := antitone_iff_forall_insert_le.2 fun s a n => le s a n x
  have key k : ∀ s, (∀ j, a j ∉ s) → #sᶜ = k + 2 → ∀ x : Fin 2 → ℕ, (∀ j, (k + 1) * N ≤ x j) → f univ v * N ^ (k + 1) ≤ 2 * g s x := by
    induction k with
    | zero =>
      intro s n _ x l
      have side j : ∑ k ∈ range N, f univ (v + Pi.single j ((k + 1 : ℕ) * t)) ≤ g s x := by
        obtain ⟨y, rfl⟩ := exists_add_of_le (show 0 + Pi.single j N ≤ x from fun k => by have := l k; by_cases k = j <;> simp_all)
        grw [← univ_sum_single y, Fin.sum_univ_two, ← add_assoc, ← mono s (a 1) (n 1), ← mono s (a 0) (n 0), ← sum s (a j) (n j), ← pos s 0, add_zero]
        exact sum_le_sum fun k _ => le_of_eq_of_le (by dsimp only; rw [e]; congr 2; ext i; simp [a, Pi.single_apply]) (anti _ (subset_univ _))
      have := sum_le_sum (s := range N) fun k _ => last (k + 1)
      grw [sum_add_distrib, side, side] at this; simp at this ⊢; linarith
    | succ k h =>
      intro s n c x l
      obtain ⟨b, p, q⟩ := exists_mem_notMem_of_card_lt_card (s := {a 0, a 1}) (t := sᶜ) (card_le_two.trans_lt (by omega))
      obtain ⟨y, rfl⟩ := le_iff_exists_add'.1 (show Pi.single b.1 N ≤ x from fun j => by have := l j; rw [Pi.single_apply]; split <;> grind)
      have := sum_le_sum (s := range N) fun i _ => h (insert b s) (by simp_all [eq_comm]) (by rw [compl_insert, card_erase_of_mem p, c]; rfl) (y + Pi.single b.1 (i + 1)) fun j => by
        have := l j; simp only [Pi.add_apply, Pi.single_apply] at this ⊢; split_ifs at this ⊢ <;> nlinarith
      grw [← sum s b (mem_compl.1 p), ← pos s y, add_zero, Finset.mul_sum, ← this]; simp [pow_succ]; linarith
  obtain ⟨k, n⟩ : ∃ k, 2 * m = k + 2 := ⟨2 * m - 2, by have := NeZero.pos m; omega⟩
  simpa [e, n] using! key k ∅ (by simp) (by simpa) _ fun _ => le_rfl

def Monomials.Corner (c : A) (W : Width) : Prop := ∀ (s : Finset (Var m)) {t} {z : Var m → A}, (∀ j, M.Is j.2 (Pi.single j.1 t) (z j)) → ∀ v,
  L.rest (fun j : s => Pi.single j.1.1 t) (z ·) v ≤ L.modulo (fun j : s => Pi.single j.1.1 t) (z ·) (v + W) (fun _ : Unit => v) fun _ => c

variable {M} {x c : A} {W : Width} (h : M.Corner c W) (hx : x ∈ form W) (hc : c ∈ form W) (pos : 0 ≤ W) [NeZero m]
include h hx hc pos

theorem Monomials.Corner.exists_poles {t : ℝ} (p : 0 ≤ t) : ∃ f : Finset (Var m) → Width → ℝ, (∀ s v, 0 ≤ f s v) ∧
    (∀ s, ∀ a ∉ s, ∀ v, f (insert a s) (v + Pi.single a.1 t) + f s v ≤ f s (v + Pi.single a.1 t)) ∧
    (∀ s v, ∀ k ≥ 0, f s v ≤ f s (v + Pi.single 0 k) + f s (v + Pi.single 1 k)) ∧ ∀ s v, (∀ j ∈ s, (v + W) j.1 ≤ t) → f s v = L.row v ![x, c] - vol m v := by
  classical
  have nef {k t} (p : 0 ≤ t) : 0 ≤ (Pi.single k t : Width) := Pi.single_nonneg.2 p
  obtain ⟨z, is, comm⟩ : ∃ z : Var m → A, (∀ j, M.Is j.2 (Pi.single j.1 t) (z j)) ∧ ∀ j, (∀ i, Commute (z j) (![x, c] i)) ∧ ∀ i, Commute (z j) (z i) := by
    choose z is using fun j : Var m => M.out j.2 (nef (k := j.1) p)
    obtain ⟨g, k⟩ := exists_commuting z ![x, c]
    exact ⟨_, fun j => M.smul (g j) (is j), k⟩
  let w (s : Finset (Var m)) (j : s) : Width := Pi.single j.1.1 t
  let r s := L.rest (w s) (z ·)
  have hz s j : z j.1 ∈ form (w s j) := M.mem (is _)
  have hy i : ![x, c] i ∈ form W := by fin_cases i <;> assumption
  have prime s : Pairwise fun j l => j.1.2.1 = l.1.2.1 → w s j * w s l = 0 := fun j l n e => by ext; simp [w, Pi.single_apply]; grind
  have list s {l : List (Var m)} (n : l.Nodup) (e : ∀ j, j ∈ l ↔ j ∈ s) {k} (u : Fin k → Width) (p : 0 ≤ u) (q : Pairwise (u · * u · = 0)) :
      L.rest (Sum.elim u (w s)) (Sum.elim 1 (z ·)) = drop m (.ofFn u ++ l.map (Pi.single ·.1 t)) :=
    (M.rest_eq (b := Fin k ⊕ s) (w := Sum.elim u (w s)) (z := Sum.elim 1 (z ·)) (i := Sum.elim 0 (·.1.2)) (Sum.rec (M.one <| p ·) (is ·))
      (by rintro (i | i) (j | j) n e; exacts [q (by simpa using n), (j.1.2.2 e.symm).elim, (i.1.2.2 e).elim, prime s (by simpa using n) e])
      (l := .ofFn Sum.inl ++ (l.attachWith (· ∈ s) (e · |>.1)).map Sum.inr)
      ((List.nodup_ofFn.2 Sum.inl_injective).append ((n.pmap (by simp)).map Sum.inr_injective) (by simp [List.Disjoint])) (by simp +contextual [e])).trans <| by
        simp [w, Function.comp_def, List.attach_map_val (f := fun j : Var m => (Pi.single j.1 t : Width))]
  have base s {l : List (Var m)} (n : l.Nodup) (e : ∀ j, j ∈ l ↔ j ∈ s) : r s = drop m (l.map (Pi.single ·.1 t)) :=
    .trans (funext fun v => (L.rest_le (Sum.elim finZeroElim id) (by simp) v).antisymm (L.rest_le .inr (by simp) v)) (list s n e ![] finZeroElim (by simp [Pairwise]))
  have ones s {k} (u : Fin k → Width) (p : 0 ≤ u) (q : Pairwise (u · * u · = 0)) v := (L.modulo_eq (w := w s) (z := (z ·)) (v := v) u 1).trans
    (congrArg₂ (· v - · v) (base s s.nodup_toList (by simp)) (list s s.nodup_toList (by simp) u p q))
  have one s v u (p : 0 ≤ u) : L.modulo (w s) (z ·) (v + u) (fun _ : Unit => v) (fun _ => 1) = r s v := by
    refine .trans (le_antisymm (L.modulo_le 0 (by simp)) (L.modulo_le 0 (by simp))) ((ones s ![u] (by simpa [Pi.le_def] using p) (by simp [Pairwise]) _).trans ?_)
    simp [base s s.nodup_toList, drop]
  let o s v := L.modulo (w s) (z ·) (v + W) (fun _ => v) ![x, c]
  refine ⟨fun s v => o s v - r s v, fun s v => sub_nonneg.2 ((h s is v).trans (L.modulo_le 1 (by simp))), fun s a n v => ?_, fun s v k p => ?_, fun s v l => ?_⟩
  · have e v : r (insert a s) (v + Pi.single a.1 t) = r s (v + Pi.single a.1 t) - r s v := by
      simp [base s s.nodup_toList, base (insert a s) (l := a :: s.toList) (by simp [n, s.nodup_toList]), drop]
    have i s v : o s v = r s (v + W) - L.rest (Sum.elim (fun _ => W) (w s)) (Sum.elim ![x, c] (z ·)) (v + W) := by
      simpa only [add_sub_cancel_right] using L.modulo_eq (w := w s) (z := (z ·)) (v := v + W) (fun _ => W) ![x, c]
    have j := (L.modulo_mul (w := Sum.elim (fun _ => W) (w s)) (z := Sum.elim ![x, c] (z ·)) (v := v + W) (s := fun _ : Unit => v + W) (Sum.rec hy (hz s)) (M.mem (is a))
      (Sum.rec ((comm a).1 · |>.symm) (comm · |>.2 a)) fun _ => one_form).1.trans (sub_le_sub_right (L.le_target (u := fun _ => v + W)
        fun _ => Sum.rec (fun _ => one_form) (Sum.rec (widen <| hy ·) (widen <| hz s ·))) _)
    have k := L.sub (u := (v + W + Pi.single a.1 t - Sum.elim (fun _ => W) (w (insert a s)) ·)) (g := of fun _ : Unit => Sum.elim ![x, c] fun j : ↥(insert a s) => z j)
      (v := Sum.elim (fun _ : Unit => v + W) (v + W + Pi.single a.1 t - Sum.elim (fun _ => W) (w s) ·)) (f := of fun _ : Unit => Sum.elim (fun _ => z a * 1) (Sum.elim ![x, c] (z ·)))
      id (Sum.elim (.inr <| .inl ·) fun j => if h : j.1 ∈ s then .inr (.inr ⟨_, h⟩) else .inl ())
      (by rintro _ (_ | j); rfl; dsimp; split <;> grind) (by rintro (_ | j); rfl; dsimp; split_ifs with h; rfl; simp [w, eq_of_mem_insert_of_notMem j.2 h])
    simp only [i, add_right_comm v _ W, e]; simp only [modulo, size, Fintype.sum_unique] at j; simp only [Len.rest]; linarith
  · have all : (Pi.single 0 k + Pi.single 1 k : Width) = dg k := by simp [funext_iff]
    have lift v u (p : 0 ≤ u) := L.modulo_mul (v := v + W) (s := fun _ => v) (hz s) (one_form p) (by simp) (widen <| hy ·)
    have up a b (e : (Pi.single a k + Pi.single b k : Width) = dg k) : L.modulo (w s) (z ·) (v + dg k + W) ![v, v + Pi.single a k] ![x, c] ≤ o s (v + Pi.single a k) :=
      le_trans (by rw [← e, add_right_comm _ W, add_assoc v (Pi.single a k)]; exact L.modulo_le id (by simpa)) (lift _ _ (nef (k := b) p)).1
    have i := (lift v (dg k) fun _ => p).2
    have j := (L.modulo_mul (v := v + dg k) (s := (v + dg k - ![Pi.single 1 k, Pi.single 0 k] ·)) (x := 1) (hz s) hc (comm · |>.1 1)
      (by simp [one_form (nef p)])).2
    grw [one s _ (dg k) fun _ => p, add_right_comm, L.modulo_le (v := v + dg k + W) (t := ![v, v]) (y := ![x, c]) id (by simp)] at i
    grw [ones s ![Pi.single 1 k, Pi.single 0 k] (fun i => by fin_cases i <;> exact nef p) (by simp [Pairwise, funext_iff]), ← h s is,
      L.modulo_le (t := ![v + Pi.single 0 k, v + Pi.single 1 k]) (y := ![c, c]) id (by simp [← all, add_sub_assoc])] at j
    have e l : drop m (.ofFn ![Pi.single 1 k, Pi.single 0 k] ++ l) (v + dg k) = drop m l (v + dg k) - drop m l (v + Pi.single 1 k) - (drop m l (v + Pi.single 0 k) - drop m l v) := by
      simp [drop, ← all, add_sub_assoc]
    rw [e, ← base s s.nodup_toList (by simp)] at j
    linarith [up 0 1 all, up 1 0 (add_comm _ _ |>.trans all),
      L.modulo_two (w := w s) (z := (z ·)) (v := v + dg k + W) (a := x) (c := c) (u := v) (le_add_of_nonneg_right (nef (k := 0) p)) (le_add_of_nonneg_right (nef (k := 1) p))]
  have zero u (k : ∀ j ∈ s, u j.1 ≤ t) : size m (u - w s ·) = 0 := sum_eq_zero fun j _ => vol_zero (k := j.1.1) (by simpa [w] using k j j.2)
  have none u k : L.len (u - w s ·) (of fun _ : Unit => (z ·)) = 0 := ((L.le_source ..).trans (zero u k).le).antisymm (L.nonneg ..)
  simp only [o, r, modulo, Len.rest, none _ l, none v fun j k => (le_add_of_nonneg_right (pos _)).trans (l j k), sub_zero, sub_left_inj]
  refine le_antisymm ?_ (L.sub id .inl fun _ _ => rfl)
  have i := L.sylvester (u := fun _ => v) (v := Sum.elim (fun _ => v) (v + W - w s ·)) (of fun _ : Unit => Sum.elim ![x, c] (z ·)) (.sub (e := .inl) fun _ => le_rfl)
  grw [← L.sub (f := submatrix (1 : Matrix _ (Fin 2 ⊕ s) A) id Sum.inl) (g := (1 : Matrix (Fin 2) _ A)) (u := fun _ => v) .inl id (by simp [one_apply]), Len.one, size, size, Fintype.sum_sum_type] at i
  refine le_trans (by have := zero _ l; simp only [size, Sum.elim_inl, Sum.elim_inr] at this i; rw [this, add_zero] at i; exact le_of_add_le_add_left i) (L.sub id id ?_)
  simp [mul_apply, one_apply]

theorem Monomials.Corner.big (l : vol m v < L.row v ![x, c]) : ∃ κ > 0, ∃ᶠ t : ℕ in atTop, κ ≤ (L.row (dg t) ![x, c] - vol m (dg t)) / t ^ (2 * m - 1) := by
  have mono v k t (p : 0 ≤ t) : L.row v ![x, c] - vol m v ≤ L.row (v + Pi.single k t) ![x, c] - vol m (v + Pi.single k t) := by
    obtain ⟨f, z, step, -, e⟩ := h.exists_poles hx hc pos p
    grw [← e ∅ _ (by simp), ← e ∅ _ (by simp), ← step ∅ (k, ⟨1, by simp [NeZero.ne m]⟩) (by simp)]; simp [z]
  obtain ⟨t, p, big⟩ := ((eventually_gt_atTop 0).and <| eventually_all.2 fun k => tendsto_natCast_atTop_atTop.eventually_ge_atTop ((v + W) k)).exists
  obtain ⟨f, z, step, last, e⟩ := h.exists_poles hx hc pos t.cast_nonneg
  refine ⟨(L.row v ![x, c] - vol m v) / 2 / (((2 * m - 1 : ℕ) + 1) * t) ^ (2 * m - 1), by have := sub_pos.2 l; positivity,
    (tendsto_id.const_mul_atTop' (r := (2 * m - 1 + 1) * t) (by positivity)).frequently ((eventually_gt_atTop 0).mono fun N n => ?_).frequently⟩
  have g := growth (v := v) z step (fun k => last _ v _ (by positivity)) N
  have room k : 0 ≤ N * t - v k := by have := big k; have := pos k; dsimp at *; nlinarith [Nat.one_le_cast (α := ℝ).2 n, t.cast_nonneg (α := ℝ)]
  grw [e _ _ fun _ _ => big _, e _ _ (by simp), mono (v + _) 0 _ (room 0), mono (v + _ + _) 1 _ (room 1),
    show v + _ + _ + _ = dg (((2 * m - 1 : ℕ) + 1) * t * N) by simp [funext_iff]; constructor <;> ring] at g
  dsimp only [id]; push_cast; rw [mul_pow _ (N : ℝ), mul_comm (_ ^ _), ← div_div _ (_ ^ _)]; gcongr ?_ / _
  rw [le_div_iff₀ (by positivity)]; linarith

end SteinbergForms.Canonical.Forms.Len

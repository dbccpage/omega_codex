import Gln.GaussianModel.SteinbergForms.Canonical.Forms.Limits

noncomputable section
namespace SteinbergForms.Canonical.Forms
open Matrix Finset Filter Topology GaussianFoundations GaussianFoundations.Laurent
open Fintype (card)

set_option linter.unusedSectionVars false

variable {m : ℕ} {A a b ι α K : Type} [Ring A] [Sited A] [Filtered A] [Space A m] [Fintype a] [Fintype b] [Fintype ι] [Fintype α] [Fintype K]
  [DecidableEq α] [DecidableEq K] {S : Set Site} {δ ε : ℝ}

namespace Pencil
variable (v : b → Width) (B : Matrix a b A) (P : a → b → ι → A) (c : ι → A) (C : α → α → ι → A)

def eval : Matrix a b A := of fun r s => B r s + P r s ⬝ᵥ c

def block : Matrix (α × a) (α × b) A := of fun i j => (if i.1 = j.1 then B i.2 j.2 else 0) + P i.2 j.2 ⬝ᵥ C i.1 j.1

def Tri : Prop := ∀ {a b : Type} [Fintype a] [Fintype b] (v : b → Width) (B : Matrix a b A) (P), card α * ℓ.len v (eval B P c) ≤ ℓ.len (v ·.2) (block B P C)

@[simp] def next (L : K × α → ι → A) : Option (K × α) → Option (K × α) → ι → A
  | none, none => c
  | none, some y => L y
  | some _, none => 0
  | some x, some y => if x.1 = y.1 then C x.2 y.2 else 0

variable {c C} {L : K × α → ι → A}

theorem block_next (k l x y r s) : block B P (next c C L) (some (k, x), r) (some (l, y), s) = if k = l then block B P C (x, r) (y, s) else 0 := by
  by_cases k = l <;> simp [block, *]

theorem next_mem {R : Subring A} (p : ∀ i, c i ∈ R) (q : ∀ x y i, C x y i ∈ R) (r : ∀ y i, L y i ∈ R) (x y i) : next c C L x y i ∈ R := by
  cases x <;> cases y <;> simp [*]; split <;> simp [*]

theorem Tri.next (h : Tri c C) (L : K × α → ι → A) : Tri c (next c C L) := fun v B P => by
  classical
  refine le_trans ?_ (ℓ.two (u := v) (g := eval B P c) (s := fun j : K × _ => v j.2.2) (h := of fun i j => if i.1 = j.1 then block B P C i.2 j.2 else 0) (none, ·) _
    (fun i : K × _ => (some (i.1, i.2.1), i.2.2)) (fun i => (some (i.1, i.2.1), i.2.2)) (.sub (e := (none, ·)) fun _ => le_rfl) ?_ ?_ fun _ _ => block_next ..)
  · grw [ℓ.copies (fun j : α × _ => v j.2), ← h]; simp; linarith
  all_goals simp [mul_apply, one_apply, block, eval]

def along (b : Type) [DecidableEq b] (f : α → A) : Matrix b (α × b) A := of fun s j => if s = j.2 then f j.1 else 0

variable [Constants A] [Common A]

theorem step [DecidableEq b] [DecidableEq ι] {v v' : b → Width} {f : α → A} {u w : ι → A} (l : v ≤ v') (narrow : ∀ i s, w i ∈ form (v' s - v s))
    (e : ∀ y i, f y * w i = (u i - c i) * f y) 
    {z : ι → a → R A} (comm : ∀ i x y, z i x.2 * emb (block B P C x y) = emb (block B P C x y) * emb (w i)) :
    size m v' + ℓ.rel (v ·.2) (eval B P u * along b f) (block B P C) + card (Option ι) * ℓ.len (v' ·.2) (block B P C) ≤
      ℓ.len (v' ·.2) (fromRows (along b (Option.elim · 1 fun y : Option ι × α => y.1.elim (f y.2) 0))
        (block B P (next c C fun y : Option ι × α => y.1.elim 0 (Pi.single · (f y.2))))) := by
  classical
  set F := along b (Option.elim · 1 fun y : Option ι × α => y.1.elim (f y.2) 0)
  set T := block B P (next c C fun y : Option ι × α => y.1.elim 0 (Pi.single · (f y.2)))
  let G : Matrix a (Option ι × α × b) A := of fun r j => j.1.elim (-eval B P c r j.2.2) (P r j.2.2) * f j.2.1
  let D : Matrix (Option ι × α × a) (Option ι × α × b) A := of fun i j => if i.1 = j.1 then block B P C i.2 j.2 else 0
  let W (β) [DecidableEq β] : Matrix (Option ι × β) β A := of fun i j => if i.2 = j then i.1.elim (-1) w else 0
  have i := rel_le_gauss (v := (v' ·.2.2)) (u := (v ·.2)) (f := G) (h := D) (g := eval B P u * along b f) (k := block B P C) 1 (W _)
    (of fun i j => if i.2 = j then i.1.elim (-1) (z · j.2) else 0)
    (fun ⟨k, i⟩ j => by
      dsimp [W]; split; swap; exact zero_mem _
      subst i; cases k; exacts [neg_mem (one_form (sub_nonneg.2 (l _))), narrow ..])
    (by rw [Matrix.one_mul]; ext r j; simp only [mul_apply]; rw [Fintype.sum_prod_type]
        simp [G, W, along, mul_assoc, e]; simp [← mul_assoc, ← Finset.sum_mul, ← add_mul, eval, dotProduct, mul_sub])
    (by ext ⟨k, i⟩ j; simp only [mul_apply, map_apply]; rw [Fintype.sum_prod_type (α₁ := Option ι)]; cases k <;> simp [-map_sum, D, W, comm])
  have j := ℓ.two (v := (v' ·.2)) (f := fromRows F (T - T.submatrix id (none, ·) * F)) (u := v') (g := (1 : Matrix b b A)) (s := (v' ·.2.2)) (h := fromRows G D) .inl _
    (.inr ∘ Sum.elim (none, ·) fun i => (some (i.1, i.2.1), i.2.2)) (fun i => (some (i.1, i.2.1), i.2.2)) (.sub (e := (none, ·)) fun _ => le_rfl)
    (fun _ _ => by rw [mul_apply]; simp [one_apply, F, along]) (fun _ _ => by rw [mul_apply]; simp [one_apply, mul_apply, F, along])
    (by rintro (i | i) ⟨k, j⟩; cases k <;> simp [mul_apply, F, along, T, block, G, eval, add_mul]
        simp [mul_apply, F, along, T, block_next, D]; simp [block])
  have k := ℓ.le_left (v := (v' ·.2)) (f := fromRows F T) (g := fromRows F (T - T.submatrix id (none, ·) * F)) (fromBlocks 1 0 (-T.submatrix id (none, ·)) 1)
    (by simp [fromBlocks_mul_fromRows, neg_add_eq_sub])
  have d : ℓ.len (v' ·.2.2) D = _ := ℓ.copies (fun j : α × b => v' j.2) _
  rw [ℓ.one] at j; rw [Len.rel, Len.rel] at i; rw [Len.rel]; linarith

variable (c) in
def Generic (S : Set Site) (ε : ℝ) : Prop := ∀ {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {C : α → α → ι → A},
  (∀ x y i, C x y i ∈ const ⊓ sited A Sᶜ) → Tri c C → ℓ.len (v ·.2) (block B P C) ≤ card α * (ℓ.len v (eval B P c) + ε)

theorem exists_generic {J : Type} [Fintype J] {a b : J → Type} [∀ j, Fintype (a j)] [∀ j, Fintype (b j)] (v : ∀ j, b j → Width) (B : ∀ j, Matrix (a j) (b j) A)
    (P : ∀ j, a j → b j → ι → A) (s : S.Countable) (z : 0 < ε) : ∃ c : ι → A, (∀ i, c i ∈ const ⊓ sited A Sᶜ) ∧ ∀ j, Generic (v j) (B j) (P j) c S ε := by
  let φ (c : ι → ↥(const ⊓ sited A Sᶜ)) := ∑ j, ℓ.len (v j) (eval (B j) (P j) (c ·))
  obtain ⟨c, h⟩ := exists_lt_of_lt_ciSup (sub_lt_self (⨆ c, φ c) z)
  refine ⟨(c ·), (c · |>.2), fun j α _ _ _ C k t => ?_⟩
  obtain ⟨T, d, l⟩ := exists_lies fun p : Σ j, (α × a j) × α × b j => block (B p.1) (P p.1) C p.2.1 p.2.2
  obtain ⟨e, p, u, o, -⟩ := exists_units A α (s.union d) (0 : A)
  have i := le_ciSup (f := φ) ⟨_, Set.forall_mem_range.2 fun _ => sum_le_sum fun _ _ => ℓ.le_source ..⟩
    fun i => ⟨∑ x, ∑ y, C x y i * e x y, sum_mem fun x _ => sum_mem fun y _ => mul_mem (k ..) ⟨p .., ((o.apply x).apply y).mono (by grind)⟩⟩
  have n := single_le_sum (fun j _ => sub_nonneg.2 (t (v j) (B j) (P j))) (mem_univ j)
  have q : ∑ j, ℓ.len (v j ·.2) (block (B j) (P j) C) ≤ card α * ⨆ c, φ c := by
    grw [← i]; refine (Finset.mul_sum ..).ge.trans' (sum_congr rfl fun j _ => ?_).le
    rw [u.pack ℓ (const_form <| p · ·) _ (o.apart (T := T) (lies_pi.2 fun x => lies_pi.2 fun y => l.apply ⟨j, x, y⟩) (by grind))]
    congr 2; ext
    simp only [block, eval, of_apply, add_mul, sum_add_distrib, dotProduct]; congr 1
    · simp [← Finset.mul_sum, u.sum]
    · simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact (sum_congr rfl fun _ _ => sum_comm).trans sum_comm
  rw [sum_sub_distrib, ← Finset.mul_sum] at n
  linarith [mul_le_mul_of_nonneg_left h.le (card α).cast_nonneg]

def Tame (S : Set Site) : Prop := ∃ h : ι → R A, (∀ i, h i ∈ rat) ∧ Lies Sᶜ h ∧ ∀ w, Lies Sᶜ w → (∀ i, Commute (h i) w) →
  ∀ r, ∃ z, ∀ s, SemiconjBy (emb (B r s)) w z ∧ ∀ i, SemiconjBy (emb (P r s i)) w z

theorem semiconj {q : (R A)ˣ} {x : A} {w} (h : Commute (q⁻¹.1 * emb x * (1 : (R A)ˣ)) w) : SemiconjBy (emb x) w (q * w * q⁻¹.1) := by
  simpa [SemiconjBy, mul_assoc] using congr(q.1 * $h.eq)

theorem tame_of {q : (R A)ˣ} {t : ι → A} (h : ∀ i, t i ∈ ratio 1 q) (e : ∀ r s i, P r s i = t i ∨ P r s i = 0) : Tame 0 P ∅ :=
  ⟨_, (mem_ratio.1 <| h ·), by simpa using Nominal.lies _, fun w _ c r => ⟨q * w * q⁻¹.1, fun s => ⟨by simp, fun i => by
    obtain e | e := e r s i <;> simp [e, semiconj (c i)]⟩⟩⟩

theorem special (tame : Tame B P S) {v : b → Width} {u : ι → A} {M : ℕ} (s : S.Countable) (d : 0 ≤ δ) (z : 0 ≤ ε) (p : ∀ i, c i ∈ const ⊓ sited A Sᶜ) (narrow : ∀ i, u i ∈ form (dg δ))
    (off : Lies Sᶜ u) (h : ∀ k ≤ M, Generic (v · + dg (k * δ)) B P c S (ε / (card ι + 2) ^ M)) :
    M * (ℓ.len v (eval B P u) - ℓ.len (v · + dg (M * δ)) (eval B P c) - ε) ≤ size m (v · + dg (M * δ)) := by
  classical
  have maps {α} {f : α → A} (h : ∀ y, f y ∈ const ⊓ sited A Sᶜ) (v : b → Width) : Maps (v ·.2) v (along b f) := fun i j => by
    dsimp [along]; split <;> simp [*, const_form (h _).1]
  have mono {k l : ℕ} (h : k ≤ l) : (v · + dg (k * δ)) ≤ (v · + dg (l * δ)) := fun _ _ => by dsimp; gcongr
  suffices ∀ k ≤ M, ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (C : α → α → ι → A) (f : α → A), card α ≤ (card ι + 2) ^ k ∧
      (∀ x y i, C x y i ∈ const ⊓ sited A Sᶜ) ∧ (∀ y, f y ∈ const ⊓ sited A Sᶜ) ∧ Tri c C ∧
      k * (ℓ.len v (eval B P u) - ℓ.len (v · + dg (M * δ)) (eval B P c) - ε) ≤ ℓ.rel (v ·.2 + dg (k * δ)) (along b f) (block B P C) by
    obtain ⟨α, _, _, C, f, -, -, k, -, l⟩ := this M le_rfl
    exact l.trans ((ℓ.rel_le_len ..).trans (ℓ.le_target (maps k (v · + _))))
  intro k l
  induction k with
  | zero => exact ⟨Empty, inferInstance, inferInstance, 0, 0, by simp, by simp, by simp, fun _ _ _ => by simpa using ℓ.nonneg .., by simpa using ℓ.rel_nonneg ..⟩
  | succ k i =>
    obtain ⟨α, _, _, C, f, n, q, r, t, i⟩ := i (by omega)
    have o : Lies Sᶜ (u - c) := lies_pi.2 fun i => (sited A _).sub_mem (off.apply i) (p i).2
    obtain ⟨H, rat, lies, tame⟩ := tame
    obtain ⟨θ, θc, θ', θf, inv, oθ, oθ', comm⟩ := exists_turn (h := Sum.elim H (Sum.elim (emb <| f ·) fun p : α × α × ι => emb (C p.1 p.2.1 p.2.2)))
      (Sum.rec rat (Sum.rec (Common.const_rat <| r · |>.1) fun _ => Common.const_rat (q ..).1)) s
      (lies_pi.2 (Sum.rec lies.apply (Sum.rec (lies_emb <| r · |>.2) fun _ => lies_emb (q ..).2))) (u - c)
    choose z' hz using fun i => tame _ (lies_emb ((sited A _).mul_mem (mul_mem oθ' (o.apply i)) oθ)) fun j => comm (.inl j) i
    replace θc : θ ∈ const ⊓ sited A Sᶜ := ⟨θc, oθ⟩
    have r' y := mul_mem θc (r y)
    have q' := next_mem (L := fun y : Option ι × α => y.1.elim 0 (Pi.single · (θ * f y.2))) p q (by
      rintro ⟨_ | j, y⟩ i; exact zero_mem _
      dsimp; rw [Pi.single_apply]; split; exacts [r' y, zero_mem _])
    have n' : card (Option (Option ι × α)) ≤ (card ι + 2) ^ (k + 1) := by
      have : 0 < (card ι + 2) ^ k := by positivity
      simp only [Fintype.card_option, Fintype.card_prod, pow_succ]; nlinarith
    refine ⟨_, inferInstance, inferInstance, _, (Option.elim · 1 fun y : Option ι × α => y.1.elim (θ * f y.2) 0), n', q', ?_, t.next _, ?_⟩
    · rintro (_ | ⟨_ | _, y⟩); exacts [one_mem _, r' y, zero_mem _]
    have A₁ := step B P (c := c) (C := C) (f := (θ * f ·)) (u := u) (w := (θ' * (u - c) · * θ)) (z := z') (mono k.le_succ)
      (fun i _ => mul_form (Filtered.mul_mem θf (sub_mem (narrow i) (widen (const_form (p i).1)))) (const_form θc.1) (by simp [add_mul]))
      (fun y i => by rw [mul_assoc θ, ((comm (.inr (.inl y)) i).of_map Common.injective).eq]; simp [← mul_assoc, inv])
      fun i x y => Eq.symm <| show SemiconjBy _ _ _ by
        simp only [block, of_apply, map_add, dotProduct, map_sum]
        exact .add_left (by split; exacts [(hz ..).1, by simp]) (sum_induction _ (SemiconjBy · _ _) (fun _ _ => .add_left) (by simp) fun j _ =>
          map_mul emb (P x.2 y.2 j) _ ▸ ((hz ..).2 j).mul_left (comm (.inr (.inr (x.1, y.1, j))) i))
    have A₂ := ℓ.rel_mul (eval B P u * diagonal fun _ : b => θ) (maps r (v · + dg (k * δ))) (block B P C)
    rw [Matrix.mul_assoc, show diagonal (fun _ : b => θ) * along b f = along b (θ * f ·) by ext; simp [along]] at A₂
    have A₃ := ℓ.le (u := v) (v := (v · + dg (k * δ))) (f := eval B P u * diagonal fun _ : b => θ) (g := eval B P u) 1 (diagonal fun _ => θ')
      (fun i j => by rw [diagonal_apply]; split; exacts [widen θf fun _ => by simp [*]; positivity, zero_mem _]) (by simp [Matrix.mul_assoc, inv])
    have A₄ := h _ l q' (t.next _)
    have A₅ := mul_le_mul_of_nonneg_left (t (v · + dg ((k + 1 : ℕ) * δ)) B P) (card (Option ι)).cast_nonneg
    have A₆ : card (Option (Option ι × α)) * (ε / (card ι + 2) ^ M) ≤ ε := by
      grw [n', Nat.pow_le_pow_right (by omega) l]; push_cast; rw [mul_div_cancel₀ _ (by positivity)]
    have A₇ := ℓ.mono (eval B P c) (mono l)
    have A₈ := ℓ.mono (1 : Matrix b b A) (mono k.le_succ)
    rw [Len.rel]
    simp only [Len.one, Fintype.card_option, Fintype.card_prod, Nat.succ_eq_add_one] at *
    push_cast at *; linarith

end Pencil
open Pencil

variable [Constants A] [Common A]

theorem exists_general {J : Type} [Fintype J] {a b : J → Type} [∀ j, Fintype (a j)] [∀ j, Fintype (b j)] (v : ∀ j, b j → Width) (B : ∀ j, Matrix (a j) (b j) A)
    (P : ∀ j, a j → b j → ι → A) {u : J → ι → A} (M : ℕ) (s : S.Countable) (d : 0 ≤ δ) (z : 0 < ε) (narrow : ∀ j i, u j i ∈ form (dg δ)) (off : Lies Sᶜ u)
    (tame : ∀ j, Tame (B j) (P j) S) : ∃ c : ι → A, (∀ i, c i ∈ const) ∧ Lies Sᶜ c ∧
      ∀ j, M * (ℓ.len (v j) (eval (B j) (P j) (u j)) - ℓ.len (v j · + dg (M * δ)) (eval (B j) (P j) c) - ε) ≤ size m (v j · + dg (M * δ)) :=
  have ⟨c, p, h⟩ := exists_generic (J := J × Fin (M + 1)) (ε := ε / (card ι + 2) ^ M) (fun j s => v j.1 s + dg (j.2.1 * δ)) (B ·.1) (P ·.1) s (by positivity)
  ⟨c, (p · |>.1), lies_pi.2 (p · |>.2), fun j => special _ _ (tame j) s d z.le p (narrow j) (off.apply j) fun k l => h (j, ⟨k, by omega⟩)⟩

variable (A) in
theorem eventually_general {J : Type} [Fintype J] (a : J → Type) {b : J → Type} [∀ j, Fintype (a j)] [∀ j, Fintype (b j)] (v : ∀ j, b j → Width) (z : 0 < ε) :
    ∃ δ > 0, ∀ {ι : Type} [Fintype ι] (B : ∀ j, Matrix (a j) (b j) A) (P : ∀ j, a j → b j → ι → A) {u : J → ι → A} {S : Set Site}, S.Countable →
      (∀ j i, u j i ∈ form (dg δ)) → Lies Sᶜ u → (∀ j, Tame (B j) (P j) S) → ∃ c : ι → A, (∀ i, c i ∈ const) ∧ Lies Sᶜ c ∧
        ∀ j, ℓ.len (v j) (eval (B j) (P j) (u j)) ≤ ℓ.len (v j) (eval (B j) (P j) c) + ε := by
  obtain ⟨M, h⟩ := (eventually_all.2 fun j => (tendsto_natCast_atTop_atTop.atTop_mul_const (half_pos z)).eventually_gt_atTop (size m (v j))).exists
  obtain ⟨δ, d, k⟩ := (eventually_all.2 fun j => small (f := fun δ => size m (v j · + dg (M * δ)))
    (g := fun δ => M * (ε / 2 - (size m (v j · + dg (M * δ)) - size m (v j)))) (by simpa using h j)).pos
  refine ⟨δ, d, fun B P u S s n o t => (exists_general v B P M s d.le (half_pos z) n o t).imp fun c ⟨p, q, l⟩ => ⟨p, q, fun j => ?_⟩⟩
  linarith [lt_of_mul_lt_mul_left ((l j).trans_lt (k j)) M.cast_nonneg,
    ℓ.len_le_len_add_size_sub (v := v j) (v' := (v j · + dg (M * δ))) (eval (B j) (P j) c) fun _ _ => by simp; positivity]

theorem exists_γ {y : ι → A} {e} (hy : ∀ i, y i ∈ ratio 1 e) (u : ι → A) (z : 0 < ε) : ∃ c : ι → A, (∀ i, c i ∈ const) ∧ γ (y ⬝ᵥ u) ≤ γ (y ⬝ᵥ c) + ε := by
  obtain ⟨δ, d, n⟩ := exists_width (of fun p => cond p y u)
  obtain ⟨M, h⟩ := ((tendsto_natCast_atTop_atTop.atTop_mul_const (half_pos z)).eventually_gt_atTop 1).exists
  obtain ⟨t, p, k⟩ := ((eventually_gt_atTop 0).and <| (tendsto_vol m (dg (M * δ))).eventually_lt
    ((((tendsto_vol m (dg (M * δ) + dg δ)).sub_const 1).const_sub (ε / 2)).const_mul (M : ℝ)) (by simpa)).exists
  replace p : 0 < vol m (dg t) := vol_pos fun _ => p
  obtain ⟨c, q, -, l⟩ := exists_general (J := Unit) (a := fun _ => Unit) (b := fun _ => Unit) (fun _ _ => dg t) 0 (fun _ _ _ => y) (u := fun _ => u) M
    Set.countable_empty d (mul_pos p (half_pos z)) (fun _ => n false) (by simpa using Nominal.lies _) fun _ => tame_of _ hy (by simp)
  refine ⟨c, q, ?_⟩
  replace l := l ()
  simp only [eval, Pi.zero_apply, Matrix.zero_apply, zero_add, size_const] at l
  have i := Space.row_le (x := y ⬝ᵥ c) (w := dg δ) (dg t + dg (M * δ)) (sum_mem fun i _ => mul_form (n true i) (const_form (q i)))
  have j : vol m (dg t) ≤ vol m (dg t + dg (M * δ) + dg δ) := vol_mono fun _ => by simp [add_assoc]; positivity
  rw [div_lt_iff₀ p, mul_assoc, sub_mul, sub_mul, div_mul_cancel₀ _ p.ne', ← add_assoc] at k
  have := lt_of_mul_lt_mul_left (l.trans_lt (by simpa using k)) M.cast_nonneg
  refine le_of_mul_le_mul_left ?_ p
  linarith [Space.le_row (dg t) (y ⬝ᵥ u), mul_le_mul_of_nonneg_left (γ_le (y ⬝ᵥ c)) (sub_nonneg.2 j)]

theorem exists_unit {y : ι → A} {v w q} (h : ∀ i, y i ∈ sec q w) (z : 0 < ε) : ∃ c : ι → A, (∀ i, c i ∈ const) ∧ ℓ.row v y ≤ vol m (v + w) * (γ (y ⬝ᵥ c) + ε) := by
  obtain ⟨x, -, u, -, e, l⟩ := Space.solve (v + w) 1 v y
  refine (exists_γ (h · |>.1) u z).imp fun c k => ⟨k.1, ?_⟩
  have := vol_nonneg m (v + w)
  grw [← k.2, ← e, one_mul]
  grw [ℓ.le_target (f := of fun (_ : Unit) (j : Option ι) => j.elim 1 y) (u := fun _ => v + w) fun _ j => by cases j; exacts [one_form, widen (h _).2]] at l
  simpa using l

variable (A) in
theorem exists_const_combinations_row_le {v : Width} (o w : Width) (p : ∀ k, 0 < v k) (z : 0 < ε) : ∃ N, ∀ {ι : Type} [Fintype ι] {s : ι → A} {q}, (∀ i, s i ∈ sec q w) →
    ∃ c : Fin N → ι → A, (∀ l i, c l i ∈ const) ∧ ℓ.row o s ≤ ℓ.row (o + v) (s ⬝ᵥ c ·) + ε := by
  classical
  have V := vol_pos (m := m) p
  obtain ⟨N, n, big⟩ := ((eventually_gt_atTop 0).and <| (tendsto_natCast_atTop_atTop.atTop_mul_const (mul_pos V (half_pos z))).eventually_ge_atTop
    (vol m (o + (w + v)) * vol m (v + w))).exists
  refine ⟨N, fun {ι} _ s Q hs => ?_⟩
  have h i : s i ∈ form w := (hs i).2
  let P (_ : Unit) (l : Fin N) (j : Fin N × ι) : A := if j.1 = l then s j.2 else 0
  have dot r l (c : _ → A) : P r l ⬝ᵥ c = s ⬝ᵥ fun i => c (l, i) := by simp [P, dotProduct, Fintype.sum_prod_type]
  obtain ⟨c, q, gen⟩ := exists_generic (J := Unit) (ε := ε / 2 / (card ι + 1)) (fun _ _ => o + v) (fun _ => 0) (fun _ => P) Set.countable_empty (by positivity)
  refine ⟨fun l i => c (l, i), fun _ _ => (q _).1, ?_⟩
  set t : Fin N → A := fun l => s ⬝ᵥ fun i => c (l, i)
  let part (k : ℕ) (l : Fin N) := if l < k then t l else 0
  obtain ⟨l, k, gap⟩ := exists_le_of_sum_le (f := fun k => ℓ.row v (part (k + 1)) - ℓ.row v (part k)) (g := fun _ => vol m (v + w) / N) (nonempty_range_iff.2 n.ne') (by
    rw [sum_range_sub (ℓ.row v <| part ·), sum_const, card_range, nsmul_eq_mul, mul_div_cancel₀ _ (by positivity)]
    exact (sub_le_self _ (ℓ.nonneg ..)).trans (ℓ.row_le_vol fun l => by simpa [part] using! sum_mem fun i _ => mul_form (h i) (const_form (q _).1)))
  lift l to Fin N using mem_range.1 k
  obtain ⟨y, hy, u, hu, e, full⟩ := Space.solve v (t l) v (part l)
  grw [ℓ.le (f := of fun _ : Unit => part (l + 1)) (v := fun _ => v) (g := of fun (_ : Unit) (j : Option _) => j.elim (t l) (part l)) 1
    (of fun i j => if i = j.getD l then j.elim 1 fun j => if j < l then 1 else 0 else 0) (fun i j => by cases j <;> dsimp <;> split_ifs <;> simp [Filtered.one_mem])
    (by ext _ (_ | j) <;> simp [mul_apply, part]; grind)] at full
  let H i := Q⁻¹.1 * emb (s i) * (1 : (R A)ˣ).1
  obtain ⟨g, far⟩ := exists_apart_copy H (emb y)
  obtain ⟨θ, θc, unit, flip⟩ := Common.flip g⁻¹ (h := g • H) fun i => Common.smul_rat g (hs i).1
  obtain ⟨θ', θf, inv, inv'⟩ := Common.inverse (const_form θc) unit
  have comm i : Commute (H i) (emb (θ * y * θ')) := by
    have e : SemiconjBy (Units.map emb.toMonoidHom ⟨_, _, inv, inv'⟩).1 (g • H i) (H i) := by simpa [SemiconjBy] using flip i
    rw [map_mul, map_mul]; exact ((e.mul_left (Sited.commute (far.apply i).symm)).mul_left e.units_inv_symm_left).symm
  let x (j : Fin N) := (if j = l then y else 0) - if j < l then u j else 0
  have kills : t ⬝ᵥ x = 0 := by simp [x, dotProduct, mul_sub, e, part]
  have tri : Tri c fun _ _ : Unit => c := fun v B P => by simpa using ℓ.sub ((), ·) ((), ·) (by simp [block, eval])
  have up := gen () (next_mem (L := fun i : ι × Unit => Pi.single (l, i.1) θ) q (fun _ _ => q) fun _ _ => by
    rw [Pi.single_apply]; split; exacts [⟨θc, by simpa [mem_sited] using Nominal.lies θ⟩, zero_mem _]) (tri.next _)
  replace up := (ℓ.two (u := fun _ => o) (g := of fun (_ : Unit) i => s i * (θ * y * θ')) (s := fun _ => o + v)
    (h := of fun (i : ι × Unit) (j : ι × Fin N) => if i.1 = j.1 then of (fun _ => t) i.2 j.2 else 0) (none, ·)
    (of fun j i => if j.1 = some (i, ()) then x j.2 * θ' else 0) (some ·, ()) (fun j => (some (j.1, ()), j.2)) (fun j i => by
      dsimp; split; swap; exact zero_mem _
      refine mul_form (w := v) (sub_mem ?_ ?_) θf <;> split <;> simp [*])
    (fun _ i => by
      simp [mul_apply, Fintype.sum_prod_type, block, P, x, mul_assoc])
    (fun i j => by by_cases e : i.1 = j <;> simp [mul_apply, Fintype.sum_prod_type, block, dot, e, ← mul_assoc, ← Finset.sum_mul]; exact congr($kills * θ').trans (zero_mul _))
    fun i j => by by_cases e : i.1 = j.1 <;> simp [block, dot, e, t]).trans up
  rw [ℓ.copies fun _ => o + v] at up
  simp only [eval, dot, Matrix.zero_apply, zero_add, Fintype.card_option, Fintype.card_prod, Fintype.card_unit, mul_one, Nat.cast_succ] at up
  rw [mul_add, mul_div_cancel₀ _ (by positivity)] at up
  have loss := Common.loss (w := w + v) (s := s) (t := (s · * (θ * y * θ'))) (y := θ * y * θ') o Q fun i => ⟨widen (h i) (le_add_of_nonneg_right (p · |>.le)),
    mul_form (h i) (Filtered.mul_mem (Filtered.mul_mem (const_form θc) hy) θf), (map_mul ..).trans (semiconj (comm i))⟩
  have low := mul_le_mul_of_nonneg_left (γ_mul_le θ' (θ * y * θ') θ) (vol_nonneg m (o + (w + v)))
  rw [show θ' * (θ * y * θ') * θ = y by rw [mul_assoc, mul_assoc, inv', mul_one, ← mul_assoc, inv', one_mul]] at low
  have : vol m (o + (w + v)) * (1 - γ y) ≤ ε / 2 := by
    have : vol m v * (1 - γ y) ≤ vol m (v + w) / N := by linarith
    rw [le_div_iff₀ (by positivity)] at this
    refine le_of_mul_le_mul_left ?_ (mul_pos V (Nat.cast_pos.2 n)); linarith [mul_le_mul_of_nonneg_left this (vol_nonneg m (o + (w + v)))]
  linarith

end SteinbergForms.Canonical.Forms

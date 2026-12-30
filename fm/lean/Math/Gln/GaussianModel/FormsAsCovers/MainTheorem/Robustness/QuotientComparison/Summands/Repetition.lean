import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.DestabilisingCell

namespace FormsAsCovers.Summit.Prime

open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples FormsAsCovers.Labels Lin.Sub Filter Topology Maass
open GaussianFoundations.TestsBoundedBy (even odd spare)
open GaussianFoundations.Galois (SitedFieldEmbedding)
open GaussianFoundations.Nullstellensatz (SeparablyClosed)
open FormsAsCovers.Tuples.Stable (box mem_box)
open Ground.Cell (limit)
open Ground.Cell (limit)

variable {L : Lin} {ι κ ν : Type} [Fintype κ] [Fintype ν] {n : ℕ} {η α m₀ : ℝ}

variable (n) in
noncomputable def repeated (R : L.Sub (κ ⊕ κ)) : L.Sub (κ × Fin n ⊕ κ × Fin n) := inter fun t : Fin n => R.comap (.pull (Sum.map (·, t) (·, t)))

theorem mem_repeated {R : L.Sub (κ ⊕ κ)} {v} : v ∈ repeated n R ↔ ∀ t, (fun l => v (Sum.map (·, t) (·, t) l)) ∈ R := by simp [repeated]

theorem excess_le_mul_of_copies [Ranked L] (f : Fin n → ν → κ) {A B : L.Sub κ} {C D : L.Sub ν} (l : exc C D ≤ η) (x : ∀ v ∈ A, (∀ t, (v <| f t ·) ∈ C) ∧ ((∀ t, (v <| f t ·) ∈ D) → v ∈ B)) : exc A B ≤ n * η := by
  induction n generalizing A with
  | zero => exact (excess_mono₃ le_rfl fun v m => (x v m).2 nofun : exc A B ≤ exc A A).trans (by simp [exc])
  | succ n ih =>
    have rest := ih (A := A ⊓ D.comap (.pull (f 0))) (f ·.succ) fun v m => ⟨fun _ => (x v m.1).1 _, fun k => (x v m.1).2 (Fin.cases (by simpa using (show v ∈ D.comap _ from m.2)) k)⟩
    have first : exc A (A ⊓ D.comap (.pull (f 0))) ≤ η := (show _ = exc A (D.comap (.pull (f 0))) by simp [excess_eq_rank_sub_rank_inf₂]).trans_le
      ((excess_mono₃ (show A ≤ C.comap (.pull (f 0)) from fun v m => by simpa using (x v m).1 0) le_rfl).trans ((excess_comap_le₄ ..).trans l))
    push_cast; linarith only [first, rest, excess_triangle₄ A (A ⊓ D.comap (.pull (f 0))) B]

variable (n) in
theorem Matches.repeated [Ranked L] {a : ι → κ ⊕ κ → Op L} {X Y R} (h : Matches a η X Y R) :
    letI p := Sum.map (Prod.fst : κ × Fin n → κ) Prod.fst; Matches (a · <| p ·) (n * η) (X <| p ·) (Y <| p ·) (repeated n R) where
  low v m := mem_repeated.2 fun t => h.low (mem_box.2 (Sum.rec (mem_box.1 m <| .inl ⟨·, t⟩) (mem_box.1 m <| .inr ⟨·, t⟩)))
  high v m := mem_box.2 (Sum.rec (fun l => mem_box.1 (h.high (mem_repeated.1 m l.2)) (.inl l.1)) fun l => mem_box.1 (h.high (mem_repeated.1 m l.2)) (.inr l.1))
  total := excess_le_mul_of_copies (fun t l => (l, t)) h.total fun v m => ⟨fun t => mem_box.2 (mem_box.1 m ⟨·, t⟩), fun k => by
    choose w i e using k
    refine ⟨Sum.elim (fun l => w l.2 (.inl l.1)) fun l => w l.2 (.inr l.1), mem_repeated.2 fun t => Set.mem_of_eq_of_mem (funext (Sum.rec (fun _ => rfl) fun _ => rfl)) (i t), funext fun l => ?_⟩
    simpa using congrFun (e l.2) l.1⟩
  onto := excess_le_mul_of_copies (fun t l => (l, t)) h.onto fun v m => ⟨fun t => mem_box.2 (mem_box.1 m ⟨·, t⟩), fun k => by
    choose w i e using k
    refine ⟨Sum.elim (fun l => w l.2 (.inl l.1)) fun l => w l.2 (.inr l.1), mem_repeated.2 fun t => Set.mem_of_eq_of_mem (funext (Sum.rec (fun _ => rfl) fun _ => rfl)) (i t), funext fun l => ?_⟩
    simpa using congrFun (e l.2) l.1⟩
  injective := excess_le_mul_of_copies (fun t l => (l, t)) h.injective fun v m =>
    ⟨fun t => mem_comap.2 (by convert mem_repeated.1 (mem_comap.1 m) t with (i | i) <;> simp), fun k => mem_box.2 fun l => mem_box.1 (k l.2) l.1⟩
  single := excess_le_mul_of_copies (fun t l => (l, t)) h.single fun v m =>
    ⟨fun t => mem_comap.2 (by convert mem_repeated.1 (mem_comap.1 m) t with (i | i) <;> simp), fun k => mem_box.2 fun l => mem_box.1 (k l.2) l.1⟩
  commutes i := let ⟨S, l, k⟩ := h.commutes i
    ⟨Prime.repeated n S, excess_le_mul_of_copies (fun t => Sum.map (·, t) (·, t)) l fun _ m => ⟨mem_repeated.1 m, mem_repeated.2⟩,
      fun v m => mem_repeated.2 fun t => by simpa [Function.comp_def, ← Function.id_def] using k _ (mem_repeated.1 m t)⟩

variable {B : Ground} {J : Type} [Countable J] {𝒮 : Ultrafilter J} (A : B.Tame 𝒮)

omit [Countable J] in
theorem Ground.Cell.Within.along {I : Type} {𝒰 : Ultrafilter I} {c : B.Cell 𝒰} {π : I → J} {r} (k : c.Within r) (e : 𝒰.map π = 𝒮) : (c.along π e).Within r := by
  subst e
  refine ⟨k.1.imp fun _ => .imp_right fun k m => ?_, fun m a => k.2 m (B.pull π a)⟩
  obtain ⟨ν, i, u, v, ρ, few, box, odd, sum⟩ := k m
  exact ⟨ν, i, u, v, ρ.comp (B.pull π), few, ⟨fun g _ _ e => box.smul g (funext fun i => congrFun e (π i)), fun k => box.const fun _ => k _, fun a => box.rank (B.pull π a),
    fun a _ _ p k => box.spans (a.map (B.pull π)) p k⟩, odd, fun a => sum (B.pull π a)⟩

def DecideAt {N ι : Type} (V : N → Tuple A) (t : N → ∀ c : B.Cell 𝒮, c.Sub → c.Sub → ℝ) (a : N → ι → Op A.L) (η α : ℝ) (k : ℕ) (s : Finset N) (r : ℝ)
    (m₀ : ℝ) : Prop :=
  ∀ {I κ : Type} [Countable I] [Fintype κ] (n : κ ⊕ κ → N) {𝒰 : Ultrafilter I} (c : B.Cell 𝒰) (π : κ ⊕ κ → I → J) (h : ∀ l, 𝒰.map (π l) = 𝒮) (X Y Z Z' : κ ⊕ κ → c.Sub)
    (R : c.Sub (κ ⊕ κ)) (T U : Set Site) (m : ℝ), letI c' l := c.along (π l) (h l)
    Fintype.card κ ≤ k → (∀ l, n l ∈ s) → c.Within r ∧ 1 ≤ r * m ∧ m ∈ Set.Icc (m₀ / 2) m₀ → (∀ l, (V (n l)).IsTrue (c' l) (X l) ∧ (V (n l)).IsTrue (c' l) (Y l) ∧ X l ≤ Y l) →
    T.Countable → Disjoint B.sites T → (∀ l, c.IsSub T (Z l) ∧ c.IsSub T (Z' l) ∧ limit (Y l) ≤ limit (Z' l) ∧ limit (Y l) ⊓ limit (Z l) ≤ limit (X l) ∧ exc (limit (Z' l)) (limit (Z l)) ≤ m) →
    0 < m → ∑ l, (rk (limit (Y l)) - rk (limit (X l))) ≤ 2 * m → ∑ l, (V (n l)).cellKoszulLength (c' l) (X l) (Y l) ≤ 2 * η * m →
    U.Countable → c.IsSub U R → Matches (fun i l => (c' l).lim A (a (n l) i)) (η * m) (limit <| X ·) (limit <| Y ·) (limit R) →
    ∑ l, t (n (.inr l)) (c' (.inr l)) (X (.inr l)) (Y (.inr l)) ≤ ∑ l, t (n (.inl l)) (c' (.inl l)) (X (.inl l)) (Y (.inl l)) + α * m

variable {A} in
theorem DecideAt.decide {N : Type} {V : N → Tuple A} {t} {a : N → ι → Op A.L} {k s r} (h : DecideAt A V t a η α (k * ⌊m₀ * r⌋₊) s r m₀) (small : η ≤ m₀ / 2) : Decide A V t a η α k s r := by
  rintro I κ _ _ e 𝒰 c π on X Y Z Z' R T U m few mem ⟨within, big, (le : m ≤ η)⟩ good cT dT above pos size reg cU sub rel
  have m0 : 0 < m₀ := by linarith only [pos, le, small]
  obtain ⟨n, many, high, low⟩ : ∃ n ≤ ⌊m₀ * r⌋₊, n * m ≤ m₀ ∧ m₀ < (n + 1) * m := ⟨⌊m₀ / m⌋₊, Nat.floor_mono ((div_le_iff₀ pos).2 (by nlinarith only [big, m0])),
    (le_div_iff₀ pos).1 (Nat.floor_le (by positivity)), (div_lt_iff₀ pos).1 (Nat.lt_floor_add_one _)⟩
  have more : m ≤ n * m := by linarith only [low, le, small]
  have n0 : (0 : ℝ) < n := pos_of_mul_pos_left (pos.trans_le more) pos.le
  let p := Sum.map (Prod.fst : κ × Fin n → κ) (Prod.fst : κ × Fin n → κ)
  have one (f : κ → ℝ) : ∑ l : κ × Fin n, f l.1 = n * ∑ l, f l := by simp [Fintype.sum_prod_type_right]
  have two (f : κ ⊕ κ → ℝ) {x y} (l : ∑ l, f l ≤ x) (e : n * x = y) : ∑ l, f (p l) ≤ y := by
    grw [← e, ← l, Fintype.sum_sum_type, Fintype.sum_sum_type f, mul_add, ← one, ← one]; rfl
  have := h (e <| p ·) c (π <| p ·) (on <| p ·) (X <| p ·) (Y <| p ·) (Z <| p ·) (Z' <| p ·) (repeated n <| R ·) T U (n * m) (by simpa using Nat.mul_le_mul few many) (mem <| p ·)
    ⟨within, big.trans (mul_le_mul_of_nonneg_left more (pos_of_mul_pos_left (one_pos.trans_le big) pos.le).le), by linarith only [low, le, small], high⟩ (good <| p ·) cT dT
    (fun l => (above (p l)).imp_right (.imp_right (.imp_right (.imp_right (·.trans more))))) (mul_pos n0 pos) (two _ size (by ring)) (two _ reg (by ring)) cU
    ⟨fun m => (On _).inter fun _ => (On _).comap (sub.lies m), fun m _ l v k => mem_repeated.2 fun t => sub.keeps m l _ (mem_repeated.1 k t)⟩
    (by rw [mul_left_comm, show limit (repeated n <| R ·) = repeated n (limit R) by simp [repeated, limit]]; exact rel.repeated n)
  refine le_of_mul_le_mul_left ?_ n0
  rw [mul_add, ← one, ← one, mul_left_comm]; exact this

variable {A} in
theorem Decide.sum {N ι' : Type} {V : N → Tuple A} {t : ν → _} {a : ν → N → ι → Op A.L} {k s r} (h : ∀ p, Decide A V (t p) (a p) η α k s r) {e : ι' → ν × ι} (onto : Function.Surjective e) :
    Decide A V (fun n c X Y => ∑ p, t p n c X Y) (fun n i => a (e i).1 n (e i).2) η (Fintype.card ν * α) k s r := by
  intro I κ _ _ n 𝒰 c π on X Y Z Z' R T U m few mem within good cT dT above pos size reg cU sub rel
  have := Finset.sum_le_sum (s := .univ) fun p _ => h p n c π on X Y Z Z' R T U m few mem within good cT dT above pos size reg cU sub
    { rel with commutes := fun i => by obtain ⟨j, eq⟩ := onto (p, i); simpa only [eq] using rel.commutes j }
  rwa [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, Finset.sum_comm, Finset.sum_comm (s := (.univ : Finset ν))] at this

end FormsAsCovers.Summit.Prime

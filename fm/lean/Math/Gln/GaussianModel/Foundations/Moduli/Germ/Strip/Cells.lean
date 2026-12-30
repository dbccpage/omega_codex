import Gln.GaussianModel.Foundations.Moduli.Germ.Strip.Plane

noncomputable section
namespace GaussianFoundations.Moduli.Germ.Strip
open Set
variable {α : Type} [Lattice α] [BoundedOrder α] [RankLattice α] {N t a b δ δ' ε η : ℝ} {lies : Set (Fin 4) → α → Prop}
  {e : Fin 4 → Fin 4 → ℝ → α} {U : Set (Fin 4 → ℝ)}

def graded (A A' B B' Y : α) : α := Y ⊓ (A' ⊔ A ⊓ B) ⊔ (A' ⊔ B')

theorem exc_inf_sup_le_sub {E E' Z : α} (l : E' ≤ E) (z : E' ≤ Z) (Y Y' : α) : exc (Y ⊓ E ⊔ Z) (Y' ⊓ E ⊔ Z) ≤ exc (Y ⊓ E) Y' - exc (Y ⊓ E') Y' := by
  have h₁ := excess_sup_le₂ (Y ⊓ E) Z (Y' ⊓ E ⊔ Z)
  have h₂ := excess_mono₃ (le_refl (Y ⊓ E)) (show Y ⊓ E ⊓ Y' ⊔ Y ⊓ E' ≤ Y' ⊓ E ⊔ Z by order)
  have h₃ := rk_sup_add_inf (Y ⊓ E ⊓ Y') (Y ⊓ E')
  rw [excess_eq_zero₂.2 (le_sup_right (b := Z))] at h₁
  rw [excess_of_ge₂ (show Y ⊓ E ⊓ Y' ⊔ Y ⊓ E' ≤ Y ⊓ E by order)] at h₂
  rw [show Y ⊓ E ⊓ Y' ⊓ (Y ⊓ E') = Y ⊓ E' ⊓ Y' by order] at h₃
  rw [excess_eq_rank_sub_rank_inf₂ _ Y', excess_eq_rank_sub_rank_inf₂ _ Y']; linarith

open Finset in
theorem sum_graded {A B : ℕ → α} (a : Antitone A) (b : Antitone B) (n n' : ℕ) (Y Y' : α) : ∑ i ∈ range n, ∑ j ∈ range n',
    exc (graded (A i) (A (i + 1)) (B j) (B (j + 1)) Y) (graded (A i) (A (i + 1)) (B j) (B (j + 1)) Y') ≤ exc Y Y' := by
  refine ((sum_le_sum fun i _ => ?_).trans_eq (sum_range_sub' (fun i => exc (Y ⊓ A i) Y') n)).trans
    ((sub_le_self _ (exc_nonneg ..)).trans (excess_mono₃ inf_le_left le_rfl))
  refine ((sum_le_sum fun j _ => ?_).trans_eq (sum_range_sub' (fun j => exc (Y ⊓ (A (i + 1) ⊔ A i ⊓ B j)) Y') n')).trans ?_
  · have := b j.le_succ
    exact exc_inf_sup_le_sub (sup_le_sup_left (inf_le_inf_left _ this) _) (by order) ..
  · have : A (i + 1) ≤ A i := a i.le_succ
    exact sub_le_sub (excess_mono₃ (by order) le_rfl) (excess_mono₃ (by order) le_rfl)

def waste (ε η : ℝ) : ℝ := (1 + η / ε) * (1 + (η + η ^ 2) / ε) * (1 + η)

def Tile (η Δ : ℝ) (v : ℝ × ℝ) (a δ b δ' : ℝ) : Prop := v.1 ≤ a ∧ v.2 ≤ b ∧ v.1 + v.2 + η ≤ a + b ∧ a + δ + (b + δ') ≤ v.1 + v.2 + η + Δ

theorem exists_tiling {I I' : Cuts} {j : ℝ} (h : I.Beyond j ε) (h' : I'.Beyond j ε) (hε : 0 < ε) (hη : 0 < η) (fine : I.δ + I'.δ ≤ η ^ 3) :
    ∃ S : Finset (ℝ × ℝ), S.card * (η * (η ^ 2 * (1 + η))) ≤ waste ε η * (I.n * I.δ * (I'.n * I'.δ)) ∧ (∀ v ∈ S, j - η ≤ v.1 ∧ j - η ≤ v.2) ∧
      ∀ i ∈ Finset.range I.n, ∀ k ∈ Finset.range I'.n, ∃ v ∈ S, Tile η (η ^ 2 * (1 + η)) v (I.w + i * I.δ) I.δ (I'.w + k * I'.δ) I'.δ := by
  have p := h.pos; have p' := h'.pos
  refine ⟨(Finset.range ⌈I.n * I.δ / η⌉₊ ×ˢ Finset.range ⌈(I'.n * I'.δ + η) / η ^ 2⌉₊).image fun v : ℕ × ℕ => (I.w + v.1 * η, I'.w + v.2 * η ^ 2 - η),
    ?_, Finset.forall_mem_image.2 fun v _ => ?_, fun i m k m' => ?_⟩
  · have count {l r s : ℝ} (long : ε ≤ l) (p : 0 ≤ r) (q : 0 < s) : ⌈(l + r) / s⌉₊ ≤ l * (1 + (r + s) / ε) / s := by
      refine (Nat.ceil_lt_add_one (div_nonneg (by linarith) q.le)).le.trans ?_
      field_simp; nlinarith
    have := count h.long le_rfl hη
    rw [add_zero, zero_add] at this
    grw [Finset.card_image_le]
    simp only [Finset.card_product, Finset.card_range, Nat.cast_mul]
    grw [this, count h'.long hη.le (pow_pos hη 2)]
    apply le_of_eq; unfold waste; field_simp
  · have : 0 ≤ v.1 * η ∧ 0 ≤ v.2 * η ^ 2 := by constructor <;> positivity
    constructor <;> dsimp only <;> linarith [h.far, h'.far]
  · have floor {r s : ℝ} (p : 0 ≤ r) (q : 0 < s) : ∃ n : ℕ, n * s ≤ r ∧ r < (n + 1) * s :=
      ⟨⌊r / s⌋₊, (le_div_iff₀ q).1 (Nat.floor_le (by positivity)), (div_lt_iff₀ q).1 (Nat.lt_floor_add_one _)⟩
    obtain ⟨a, a₁, a₂⟩ := floor (r := i * I.δ) (by positivity) hη
    obtain ⟨b, b₁, b₂⟩ := floor (r := i * I.δ - a * η + k * I'.δ) (add_nonneg (sub_nonneg.2 a₁) (by positivity)) (pow_pos hη 2)
    rw [Finset.mem_range] at m m'
    have : i * I.δ < I.n * I.δ ∧ k * I'.δ < I'.n * I'.δ := by constructor <;> gcongr
    refine ⟨_, Finset.mem_image_of_mem _ (a := (a, b)) ?_, ?_, ?_, ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_range, Nat.lt_ceil, lt_div_iff₀ hη, lt_div_iff₀ (pow_pos hη 2)]; constructor <;> linarith
    all_goals dsimp only; linarith

variable [CompleteSpace α]

variable (N e) in
def cell (a δ b δ' : ℝ) : α → α := graded (order N e 3 0 a) (order N e 3 0 (a + δ)) (order N e 2 1 b) (order N e 2 1 (b + δ'))

open Finset in
theorem sum_cell {I I' : Cuts} (p : 0 < I.δ) (p' : 0 < I'.δ) {β : Type} {S : Finset β} {τ : ℕ → ℕ → β} {Y Y' : β → α} {C : ℝ}
    (m : ∀ i ∈ range I.n, ∀ j ∈ range I'.n, τ i j ∈ S) (h : ∀ v ∈ S, exc (Y v) (Y' v) ≤ C) : ∑ i ∈ range I.n, ∑ j ∈ range I'.n,
      exc (cell N e (I.w + i * I.δ) I.δ (I'.w + j * I'.δ) I'.δ (Y (τ i j))) (cell N e (I.w + i * I.δ) I.δ (I'.w + j * I'.δ) I'.δ (Y' (τ i j))) ≤
        S.card * C := by
  let f (i j : ℕ) v := exc (cell N e (I.w + i * I.δ) I.δ (I'.w + j * I'.δ) I'.δ (Y v)) (cell N e (I.w + i * I.δ) I.δ (I'.w + j * I'.δ) I'.δ (Y' v))
  refine (sum_le_sum fun i a => sum_le_sum fun j b => single_le_sum (f := f i j) (fun _ _ => exc_nonneg ..) (m i a j b)).trans ?_
  simp only [sum_comm (t := S)]
  refine (sum_le_card_nsmul _ _ C fun v m => le_trans ?_ (h v m)).trans_eq (by simp)
  simpa [f, cell, add_mul, add_assoc] using sum_graded (A := fun i => order N e 3 0 (I.w + i * I.δ)) (B := fun j => order N e 2 1 (I'.w + j * I'.δ))
    (fun _ _ _ => order_anti (by gcongr)) (fun _ _ _ => order_anti (by gcongr)) I.n I'.n (Y v) (Y' v)

variable (F : IsFamily N lies e) (pos : 0 < N)
include F pos

theorem order_eq {q} (hq : q = id ∨ q = ![0, 1, 1, 0]) (l : t ≤ N) :
    order N e 3 0 t = event N (tree e q) {p | t ≤ p 3 + p 0} ∧ order N e 2 1 t = event N (tree e q) {p | t ≤ p 2 + p 1} := by
  obtain rfl | rfl := hq
  · exact ⟨rfl, rfl⟩
  have h (U : Set (Fin 4 → ℝ)) (h : U = {p | t ≤ p 3 + p 0} ∨ U = {p | t ≤ p 2 + p 1}) : event N (tree e id) U = event N (tree e ![0, 1, 1, 0]) U := by
    have u : IsUpperSet U := by obtain rfl | rfl := h <;> exact upper_sum ..
    have a p q m := move F pos p q 3 0 U U m u (by obtain rfl | rfl := h <;> coords)
    have b p q m := move F pos p q 2 1 U U m u (by clear a; obtain rfl | rfl := h <;> coords)
    exact ((a _ ![0, 1, 2, 0] (by decide)).trans (b _ _ (by decide))).antisymm ((b _ ![0, 1, 2, 0] (by decide)).trans (a _ _ (by decide)))
  exact ⟨h _ (.inl rfl), h _ (.inr rfl)⟩

variable (hδ : 0 ≤ δ) (hδ' : 0 ≤ δ') (la : a + δ ≤ N) (lb : b + δ' ≤ N)
include hδ hδ' la lb

theorem cell_le {q} (hq : q = id ∨ q = ![0, 1, 1, 0]) (u : IsUpperSet U) {f g : ℝ → α} (i j : Fin 4)
    (h : ∀ c ∈ U, 0 ≤ c 3 → 0 ≤ c 2 → c 3 + c 0 ∈ Ico a (a + δ) → c 2 + c 1 ∈ Ico b (b + δ') →
      ∃ r ∈ Icc 0 t, tree e q i (c i) ≤ f r ∧ tree e q j (c j) ≤ g (t - r)) :
    cell N e a δ b δ' (event N (tree e q) U) ≤ plus (fun r => (f r ⊔ order N e 3 0 (a + δ)) ⊓ order N e 3 0 a)
      (fun r => (g r ⊔ order N e 2 1 (b + δ')) ⊓ order N e 2 1 b) t ⊔ (order N e 3 0 (a + δ) ⊔ order N e 2 1 (b + δ')) := by
  have T := isTree F pos q (by obtain rfl | rfl := hq <;> decide)
  refine sup_le ?_ le_sup_right
  rw [(order_eq F pos hq la).1, (order_eq F pos hq lb).2, (order_eq F pos hq (t := a) (by linarith)).1, (order_eq F pos hq (t := b) (by linarith)).2,
    T.inter (upper_sum ..) (upper_sum ..), event_union, T.inter u ((upper_sum ..).union ((upper_sum ..).inter (upper_sum ..)))]
  refine event_le fun c m k W w => ?_
  obtain p | p := le_or_gt (a + δ) (c 3 + c 0)
  · exact le_sup_of_le_right (le_sup_of_le_left (le_event p k w))
  obtain p' | p' := le_or_gt (b + δ') (c 2 + c 1)
  · exact le_sup_of_le_right (le_sup_of_le_right (le_event p' k w))
  obtain ⟨m₀, m | m⟩ := m
  · exact (p.not_ge m).elim
  obtain ⟨r, n, l, l'⟩ := h c m₀ (k 3).1 (k 2).1 ⟨m.1, p⟩ ⟨m.2, p'⟩
  exact le_sup_of_le_left ((Flag.le_lub _ ⟨r, n⟩).trans' (le_inf (le_inf (le_sup_of_le_left ((w i).trans l)) (le_event m.1 k w))
    (le_inf (le_sup_of_le_left ((w j).trans l')) (le_event m.2 k w))))

theorem le_cell (u : IsUpperSet U) (ta : t ≤ a) (tb : t ≤ b) (h : ∀ c : Fin 4 → ℝ, a ≤ c 3 + c 0 → b ≤ c 2 + c 1 → c 3 + c 2 < t → c ∈ U) :
    area t * δ * δ' / (24 * N ^ 4) ≤ exc (cell N e a δ b δ' (event N (tree e id) U)) (order N e 3 0 (a + δ) ⊔ order N e 2 1 (b + δ')) := by
  have T := isTree F pos id
  have v := u.inter ((upper_sum 3 0 a).inter (upper_sum 2 1 b))
  have := T.le_excess_of_isUpperSet coords_cell (le_max_right t 0) t a hδ b hδ' v ((upper_sum 3 0 (a + δ)).union (upper_sum 2 1 (b + δ'))) (by clear h u v; coords)
    fun p => by specialize h p; clear u v; coords
  rw [area_of_nonpos (t := t - _) (by simp), sub_zero, ← event_union, ← T.inter u ((upper_sum ..).inter (upper_sum ..)),
    ← T.inter (upper_sum ..) (upper_sum ..)] at this
  exact this.trans (excess_mono₃ (le_sup_of_le_left (inf_le_inf_left _ le_sup_right)) le_rfl)

end GaussianFoundations.Moduli.Germ.Strip

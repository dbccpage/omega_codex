import Gln.GaussianModel.Foundations.LinearAlgebra.Lattice

noncomputable section
namespace GaussianFoundations.Moduli.Tripod
open Set

def tri (u : ℝ) : ℝ := max u 0 ^ 2 / 2

theorem tri_of_nonneg {u : ℝ} (h : 0 ≤ u) : tri u = u ^ 2 / 2 := by simp [tri, h]
theorem tri_of_nonpos {u : ℝ} (h : u ≤ 0) : tri u = 0 := by simp [tri, h]
@[simp] theorem tri_zero : tri 0 = 0 := tri_of_nonpos le_rfl
theorem tri_nonneg (u) : 0 ≤ tri u := by unfold tri; positivity
theorem le_tri (u v : ℝ) : tri u + max u 0 * (v - u) ≤ tri v := by
  unfold tri; rcases max_cases u 0 with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases max_cases v 0 with ⟨c, d⟩ | ⟨c, d⟩ <;> rw [a, c] <;> nlinarith [sq_nonneg (v - u)]
theorem tri_le (u v : ℝ) : tri v ≤ tri u + max u 0 * (v - u) + (v - u) ^ 2 / 2 := by
  unfold tri; rcases max_cases u 0 with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases max_cases v 0 with ⟨c, d⟩ | ⟨c, d⟩ <;> rw [a, c] <;> nlinarith [sq_nonneg (v - u)]
theorem tri_le_add {u v h : ℝ} (l : u ≤ 1) (p : 0 ≤ h) (k : u ≤ v + h) : tri u ≤ tri v + h := by
  nlinarith [le_tri u v, le_max_right u 0, max_le l zero_le_one]
theorem max_min {c : ℝ} (p : 0 ≤ c) (u) : max (min c u) 0 = max u 0 - max (u - c) 0 := by grind

variable {n : ℕ} {s t a c h : ℝ}
local notation "η" => ((n : ℝ)⁻¹)

def grid (n : ℕ) : Finset ℝ := (Finset.range (n + 1)).image fun i : ℕ => i * (n : ℝ)⁻¹

theorem mem_grid : s ∈ grid n ↔ ∃ i ≤ n, i * η = s := by simp [grid]
theorem grid_mem (m : s ∈ grid n) : s ∈ Icc 0 1 := by
  obtain ⟨i, l, rfl⟩ := mem_grid.1 m; exact ⟨by positivity, mul_inv_le_one_of_le₀ (mod_cast l) (by simp)⟩
theorem zero_mem_grid : 0 ∈ grid n := mem_grid.2 ⟨0, by simp⟩
theorem sub_mem_grid (p : 0 < n) (m : s ∈ grid n) : 1 - s ∈ grid n := by
  obtain ⟨i, l, rfl⟩ := mem_grid.1 m; exact mem_grid.2 ⟨n - i, by omega, by rw [Nat.cast_sub l]; field_simp⟩
theorem exists_grid_le (p : 0 < n) (m : t ∈ Icc 0 1) : ∃ s ∈ grid n, s ≤ t ∧ t ≤ s + η :=
  ⟨_, mem_grid.2 ⟨⌊t * n⌋₊, Nat.floor_le_of_le (mul_le_of_le_one_left (by simp) m.2), rfl⟩,
    (mul_inv_le_iff₀ (by simpa)).2 (Nat.floor_le (mul_nonneg m.1 (by simp))),
    by rw [← add_one_mul, le_mul_inv_iff₀ (by simpa)]; exact (Nat.lt_floor_add_one _).le⟩
theorem exists_le_grid (p : 0 < n) (m : t ∈ Icc 0 1) : ∃ s ∈ grid n, t ≤ s ∧ s ≤ t + η :=
  let ⟨s, g, a, b⟩ := exists_grid_le p (Icc.one_sub_mem m); ⟨_, sub_mem_grid p g, by linarith, by linarith⟩

theorem grid_le (p : 0 < n) (f : ℝ → ℝ) (K : ℝ) (h : ∀ s ∈ grid n, s + η ∈ grid n → f (s + η) ≤ f s + K * η ^ 2) : f 1 ≤ f 0 + K * η := by
  have (i : ℕ) (l : i ≤ n) : f (i * η) ≤ f 0 + K * η * (i * η) := by
    induction i with | zero => simp | succ i ih
    have := h _ (mem_grid.2 ⟨i, by omega, rfl⟩) (mem_grid.2 ⟨_, l, by simp [add_mul]⟩)
    rw [Nat.cast_succ, add_one_mul]; linarith [ih (by omega)]
  simpa [p.ne'] using this n le_rfl

variable {α β γ : Type} [Lattice α] [BoundedOrder α] [RankLattice α] [Lattice β] [BoundedOrder β] [RankLattice β]
  [Lattice γ] [BoundedOrder γ] [RankLattice γ]

variable (α n) in
structure Leg where
  (A x m : ℝ → α)
  mono : Monotone A
  anti_x : Antitone x
  anti_m : Antitone m
  A_one : A 1 = ⊤
  x_zero : x 0 = ⊤
  m_zero : m 0 = ⊤
  near {t : ℝ} : t ≤ 1 → ∀ a c, |rk (A t ⊓ x a ⊓ m c) - max (t - max a 0 - max c 0) 0| ≤ (n : ℝ)⁻¹ ^ 2

attribute [simp] Leg.A_one Leg.x_zero Leg.m_zero

variable (n) in
structure IsScale (y : ℝ → α) : Prop where
  mono : Monotone y
  one : y 1 = ⊤
  near : ∀ s ∈ Icc 0 1, |rk (y s) - s| ≤ (n : ℝ)⁻¹ ^ 2

namespace Leg
variable (U : Leg n α)

abbrev swap : Leg n α :=
  ⟨U.A, U.m, U.x, U.mono, U.anti_m, U.anti_x, U.A_one, U.m_zero, U.x_zero, fun l a c => by rw [inf_right_comm, sub_right_comm]; exact U.near l ..⟩

theorem rk_A (l : t ≤ 1) : |rk (U.A t) - max t 0| ≤ η ^ 2 := by simpa using U.near l 0 0
theorem rk_m (l : c ≤ 1) : |rk (U.m c) - (1 - max c 0)| ≤ η ^ 2 := by simpa [l] using U.near le_rfl 0 c
theorem rk_A_x (l : t ≤ 1) (p : 0 ≤ a) : |rk (U.A t ⊓ U.x a) - max (t - a) 0| ≤ η ^ 2 := by simpa [p] using U.near l a 0
theorem scale_A : IsScale n U.A := ⟨U.mono, U.A_one, fun s m => by simpa [m.1] using U.rk_A m.2⟩
theorem scale_m : IsScale n fun s => U.m (1 - s) :=
  ⟨fun _ _ l => U.anti_m (by linarith), by simp, fun s m => by simpa [m.2] using U.rk_m (sub_le_self 1 m.1)⟩

theorem sq_le : η ^ 2 ≤ η := pow_le_of_le_one (by simp) n.cast_inv_le_one (by simp)

include U in
theorem rk_le (b : α) : rk b ≤ 2 := by
  have := (abs_le.1 (U.rk_A le_rfl)).2; rw [U.A_one, max_eq_left zero_le_one] at this
  linarith [rk_mono (le_top (a := b)), sq_le (n := n), n.cast_inv_le_one (α := ℝ)]

end Leg

variable (n α β γ) in
structure Plane where
  pos : 0 < n
  U : Leg n α
  V : Leg n β
  l : BoundedLatticeHom α γ
  r : BoundedLatticeHom β γ
  rk_inf (a : α) (b : β) : rk (l a ⊓ r b) = rk a * rk b

variable (n) in
def stair (y z : ℝ → γ) (t : ℝ) : γ := (grid n).inf fun s => (y s ⊔ z (t - s)) ⊓ (z s ⊔ y (t - s))

section
omit [RankLattice γ]
variable {y z : ℝ → γ}

theorem stair_comm : stair n y z = stair n z y := funext fun _ => by simp only [stair, inf_comm]
theorem stair_le (m : s ∈ grid n) : stair n y z t ≤ y s ⊔ z (t - s) := (Finset.inf_le m).trans inf_le_left

theorem box_le (h : Monotone y ∧ Monotone z ∨ Antitone y ∧ Antitone z) (a s t) : y a ⊓ z (t - a) ≤ y s ⊔ z (t - s) := by
  rcases h with h | h <;> rcases le_total a s with l | l <;>
    first | exact inf_le_left.trans (le_sup_of_le_left (h.1 l)) | exact inf_le_right.trans (le_sup_of_le_right (h.2 (by linarith)))

theorem le_stair (h : Monotone y ∧ Monotone z ∨ Antitone y ∧ Antitone z) (a t) : y a ⊓ z (t - a) ≤ stair n y z t :=
  Finset.le_inf fun s _ => le_inf (box_le h ..) (by simpa [sup_comm] using box_le h a (t - s) t)

end

namespace Plane
variable (P : Plane n α β γ) {Y : γ}

abbrev flip : Plane n β α γ := ⟨P.pos, P.V, P.U, P.r, P.l, fun a b => by rw [inf_comm, P.rk_inf, mul_comm]⟩
abbrev swap : Plane n α β γ := { P with U := P.U.swap, V := P.V.swap }

def R : ℝ → γ := stair n (fun s => P.l (P.U.A s)) fun s => P.r (P.V.A s)
def X : ℝ → γ := stair n (fun s => P.l (P.U.x s)) fun s => P.r (P.V.x s)
def M : ℝ → γ := stair n (fun s => P.l (P.U.m s)) fun s => P.r (P.V.m s)

@[simp] theorem flip_R : P.flip.R = P.R := stair_comm
@[simp] theorem flip_X : P.flip.X = P.X := stair_comm
@[simp] theorem flip_M : P.flip.M = P.M := stair_comm
@[simp] theorem swap_R : P.swap.R = P.R := rfl
@[simp] theorem swap_X : P.swap.X = P.M := rfl
@[simp] theorem swap_M : P.swap.M = P.X := rfl

theorem l_mono : Monotone P.l := OrderHomClass.mono _
theorem r_mono : Monotone P.r := OrderHomClass.mono _
theorem mono_R : Monotone P.R := fun _ _ l => by
  unfold R stair; exact Finset.inf_mono_fun fun s _ => by dsimp only; grw [P.r_mono (P.V.mono (sub_le_sub_right l s)), P.l_mono (P.U.mono (sub_le_sub_right l s))]
theorem anti_X : Antitone P.X := fun _ _ l => by
  unfold X stair; exact Finset.inf_mono_fun fun s _ => by dsimp only; grw [P.r_mono (P.V.anti_x (sub_le_sub_right l s)), P.l_mono (P.U.anti_x (sub_le_sub_right l s))]
theorem anti_M : Antitone P.M := P.swap.anti_X
theorem le_R (s t) : P.l (P.U.A s) ⊓ P.r (P.V.A (t - s)) ≤ P.R t := le_stair (.inl ⟨P.l_mono.comp P.U.mono, P.r_mono.comp P.V.mono⟩) ..
theorem le_X (s t) : P.l (P.U.x s) ⊓ P.r (P.V.x (t - s)) ≤ P.X t :=
  le_stair (.inr ⟨P.l_mono.comp_antitone P.U.anti_x, P.r_mono.comp_antitone P.V.anti_x⟩) ..

theorem rk_l (a) : rk (P.l a) = rk a * rk (⊤ : β) := by simpa using P.rk_inf a ⊤
theorem rk_l_le (a) : rk (P.l a) ≤ 2 * rk a := by grw [rk_l, P.V.rk_le, mul_comm]; simp
theorem rk_sup (a b) : rk (P.l a ⊔ P.r b) = rk a * rk (⊤ : β) + rk b * rk (⊤ : α) - rk a * rk b := by
  linarith [rk_sup_add_inf (P.l a) (P.r b), P.rk_inf a b, P.rk_l a, (P.flip.rk_l b : rk (P.r b) = _)]

theorem distrib (a b b') : (P.l a ⊔ P.r b) ⊓ (P.l a ⊔ P.r b') = P.l a ⊔ P.r (b ⊓ b') := by
  refine (eq_of_le_of_rk_le (by rw [map_inf]; exact sup_inf_le) ?_).symm
  have := rk_sup_add_inf (P.l a ⊔ P.r b) (P.l a ⊔ P.r b')
  rw [← sup_sup_distrib_left, ← map_sup] at this; simp only [rk_sup] at this ⊢
  linear_combination this - (rk (⊤ : α) - rk a) * rk_sup_add_inf b b'

theorem inf_l_le {a b} (h : Y ≤ P.l a ⊔ P.r b) (a') : Y ⊓ P.l a' ≤ P.l (a' ⊓ a) ⊔ P.r b := by
  have := P.flip.distrib b a' a; dsimp only at this; rw [sup_comm, ← this]; order

theorem rk_le_of_layers {y} (sc : IsScale n y) (Φ : ℝ → ℝ) (h : ∀ s ∈ grid n, s + η ∈ grid n →
    ∃ b, exc (Y ⊓ P.l (y (s + η))) (P.l (y s) ⊔ P.r b) ≤ 4 * η ^ 2 ∧ η * (rk b - η ^ 2) ≤ Φ (s + η) - Φ s + η ^ 2) :
    rk Y ≤ Φ 1 - Φ 0 + 12 * η := by
  have p : 0 ≤ η := by simp
  have := grid_le P.pos (fun s => rk (Y ⊓ P.l (y s)) - Φ s) 10 fun s m m' => by
    obtain ⟨b, u, v⟩ := h s m m'; have l := P.l_mono (sc.mono (le_add_of_nonneg_right p (a := s)))
    have d := (abs_le.1 (sc.near _ (grid_mem m))).1; have d' := (abs_le.1 (sc.near _ (grid_mem m'))).2
    generalize y (s + η) = a at *; generalize y s = a' at *
    have e := excess_triangle₄ (Y ⊓ P.l a) ((P.l a' ⊔ P.r b) ⊓ P.l a) (P.l a')
    have f := rk_sup_add_inf (P.l a' ⊔ P.r b) (P.l a)
    grw [excess_inf_le₂ _ _ (P.l a), excess_eq_zero₂.2 inf_le_right, excess_of_ge₂ (le_inf le_sup_left l), excess_eq_rank_sub_rank_inf₂ _ (P.l a'), inf_assoc Y, inf_eq_right.2 l] at e
    rw [sup_right_comm, sup_eq_right.2 l] at f; simp only [rk_sup, rk_l] at e f
    nlinarith [mul_le_mul_of_nonneg_right (show rk a - rk a' ≤ η + 2 * η ^ 2 by linarith) (rk_nonneg b),
      mul_le_mul_of_nonneg_left (P.V.rk_le b) (sq_nonneg η), mul_le_mul_of_nonneg_left (Leg.sq_le (n := n)) p]
  simp only [sc.one, map_top, inf_top_eq] at this
  linarith [rk_mono (inf_le_right : Y ⊓ P.l (y 0) ≤ _), P.rk_l_le (y 0), (abs_le.1 (sc.near 0 (by simp))).2, Leg.sq_le (n := n)]

theorem le_rk_of_layers {y} (sc : IsScale n y) (Φ : ℝ → ℝ) (h : ∀ s ∈ Icc 0 1, s + η ∈ Icc 0 1 →
    ∃ b, P.l (y (s + η)) ⊓ P.r b ≤ Y ∧ Φ (s + η) - Φ s ≤ η * (rk b + η ^ 2) + η ^ 2) : Φ 1 - Φ 0 - 12 * η ≤ rk Y := by
  have p : 0 ≤ η := by simp
  have := grid_le P.pos (fun s => Φ s - rk (Y ⊓ P.l (y s))) 12 fun s m m' => by
    obtain ⟨b, u, v⟩ := h s (grid_mem m) (grid_mem m'); have l := P.l_mono (sc.mono (le_add_of_nonneg_right p (a := s)))
    have d := (abs_le.1 (sc.near _ (grid_mem m))).2; have d' := (abs_le.1 (sc.near _ (grid_mem m'))).1
    generalize y (s + η) = a at *; generalize y s = a' at *
    have e := excess_mono₃ (le_inf u inf_le_left) (le_refl (P.l a'))
    rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, inf_right_comm, inf_assoc Y, inf_eq_right.2 l, rk_inf, rk_inf] at e
    nlinarith [mul_le_mul_of_nonneg_right (show η - 2 * η ^ 2 ≤ rk a - rk a' by linarith) (rk_nonneg b), sq_nonneg η,
      mul_le_mul_of_nonneg_left (P.V.rk_le b) (sq_nonneg η), mul_le_mul_of_nonneg_left (Leg.sq_le (n := n)) p]
  simp only [sc.one, map_top, inf_top_eq] at this; linarith [rk_nonneg (Y ⊓ P.l (y 0))]

theorem rk_R_inf_le (l : t ≤ 1) (p : 0 ≤ c) : rk (P.R t ⊓ P.r (P.V.A c)) ≤ tri t - tri (t - c) + 12 * η := by
  refine (P.rk_le_of_layers P.U.scale_A (fun s => tri (t - s - c) - tri (t - s)) fun s m _ => ⟨P.V.A (min c (t - s)), ?_, ?_⟩).trans ?_
  · rw [excess_eq_zero₂.2]; · positivity
    have : P.R t ≤ _ := stair_le m
    rw [P.V.mono.map_inf, ← distrib]; order
  · have := (abs_le.1 (P.V.rk_A (t := min c (t - s)) (min_le_of_right_le (by linarith [(grid_mem m).1])))).2; rw [max_min p] at this
    linear_combination η * this + tri_le (t - s) (t - (s + η)) + le_tri (t - s - c) (t - (s + η) - c) + sq_nonneg η / 2
  · rw [tri_of_nonpos (by linarith), tri_of_nonpos (by linarith)]; simp

theorem le_rk_low (l : t ≤ 1) (p : 0 ≤ c) (h : ∀ s ∈ Icc 0 t, P.l (P.U.A s) ⊓ P.r (P.V.A (t - s)) ≤ Y) :
    tri t - tri (t - c) - 12 * η ≤ rk (Y ⊓ P.r (P.V.A c)) := by
  refine le_trans ?_ (P.le_rk_of_layers P.U.scale_A (fun s => tri (t - s - c) - tri (t - s)) fun s _ m => ?_)
  · rw [tri_of_nonpos (u := t - 1 - c) (by linarith), tri_of_nonpos (u := t - 1) (by linarith)]; simp
  obtain ⟨b, u, v⟩ : ∃ b, P.l (P.U.A (s + η)) ⊓ P.r b ≤ Y ⊓ P.r (P.V.A c) ∧ -η ^ 2 ≤ rk b - max (min c (t - (s + η))) 0 := by
    rcases le_total (s + η) t with k | k
    · refine ⟨_, ?_, (abs_le.1 (P.V.rk_A (min_le_of_right_le (by linarith [m.1])))).1⟩
      have := h _ ⟨m.1, k⟩; rw [P.V.mono.map_inf, map_inf]; order
    · exact ⟨⊥, by simp, by simp [rk_bot, k]⟩
  rw [max_min p] at v
  exact ⟨b, u, by linear_combination η * v + tri_le (t - (s + η)) (t - s) + le_tri (t - (s + η) - c) (t - s - c) + sq_nonneg η / 2⟩

theorem rk_R_le (l : t ≤ 1) : rk (P.R t) ≤ tri t + 12 * η := by simpa [tri_of_nonpos (sub_nonpos.2 l)] using P.rk_R_inf_le l zero_le_one

theorem tri_le_rk (l : t ≤ 1) (h : ∀ s ∈ Icc 0 t, P.l (P.U.A s) ⊓ P.r (P.V.A (t - s)) ≤ Y) : tri t - 12 * η ≤ rk Y := by
  simpa [tri_of_nonpos (sub_nonpos.2 l)] using P.le_rk_low l zero_le_one h

theorem le_rk_R (l : t ≤ 1) : tri t - 12 * η ≤ rk (P.R t) := P.tri_le_rk l fun _ _ => P.le_R ..

theorem rk_M_sup_le (l : c ≤ 1) (p : 0 ≤ h) : rk (P.M c ⊔ P.r (P.V.m h)) ≤ 1 - tri c + tri (c - h) + 12 * η := by
  refine (P.rk_le_of_layers P.U.scale_m (fun s => s - tri (c - (1 - s)) + tri (c - (1 - s) - h))
    fun s m _ => ⟨P.V.m (min h (c - (1 - s))), ?_, ?_⟩).trans ?_
  · rw [excess_eq_zero₂.2]; · positivity
    have : P.M c ≤ _ := stair_le (sub_mem_grid P.pos m)
    rw [P.V.anti_m.map_inf, map_sup]; order
  · have := (abs_le.1 (P.V.rk_m (c := min h (c - (1 - s))) (min_le_of_right_le (by linarith [(grid_mem m).2])))).2; rw [max_min p] at this
    linear_combination η * this + tri_le (c - (1 - s)) (c - (1 - (s + η))) + le_tri (c - (1 - s) - h) (c - (1 - (s + η)) - h) + sq_nonneg η / 2
  · rw [tri_of_nonpos (u := c - (1 - 0)) (by linarith), tri_of_nonpos (u := c - (1 - 0) - h) (by linarith)]; simp

theorem le_rk_high (l : c ∈ Icc 0 1) (p : 0 ≤ h) (k : ∀ s ∈ Icc 0 c, P.l (P.U.m s) ⊓ P.r (P.V.m (c - s)) ≤ Y) (k' : P.r (P.V.m h) ≤ Y) :
    1 - tri c + tri (c - h) - 12 * η ≤ rk Y := by
  refine le_trans ?_ (P.le_rk_of_layers P.U.scale_m (fun s => s - tri (c - (1 - s)) + tri (c - (1 - s) - h))
    fun s _ m => ⟨P.V.m (min h (c - (1 - (s + η)))), ?_, ?_⟩)
  · rw [tri_of_nonpos (u := c - (1 - 0)) (by linarith [l.2]), tri_of_nonpos (u := c - (1 - 0) - h) (by linarith [l.2])]; simp
  · rcases min_choice h (c - (1 - (s + η))) with e | e <;> rw [e]
    · exact inf_le_right.trans k'
    rcases le_total (1 - (s + η)) c with u | u
    · exact k _ ⟨sub_nonneg.2 m.2, u⟩
    · exact inf_le_left.trans ((P.l_mono (P.U.anti_m u)).trans (by simpa using k c ⟨l.1, le_rfl⟩))
  · have := (abs_le.1 (P.V.rk_m (c := min h (c - (1 - (s + η)))) (min_le_of_right_le (by linarith [m.2, l.2])))).1; rw [max_min p] at this
    linear_combination η * this + tri_le (c - (1 - (s + η))) (c - (1 - s)) + le_tri (c - (1 - (s + η)) - h) (c - (1 - s) - h) + sq_nonneg η / 2

theorem rk_M_le (l : c ∈ Icc 0 1) : rk (P.M c) ≤ 1 - tri c + 12 * η := (rk_mono le_sup_left).trans (by simpa using P.rk_M_sup_le l.2 l.1)

theorem sub_tri_le_rk (l : c ∈ Icc 0 1) (k : ∀ s ∈ Icc 0 c, P.l (P.U.m s) ⊓ P.r (P.V.m (c - s)) ≤ Y) : 1 - tri c - 12 * η ≤ rk Y := by
  simpa using P.le_rk_high l l.1 k (by simpa using k 0 ⟨le_rfl, l.1⟩)

theorem rk_band_inf_le (l : t ≤ 1) (h) : rk (P.R t ⊓ P.X (t - h) ⊓ (P.M t ⊔ P.r (P.V.m h))) ≤ 12 * η := by
  refine (P.rk_le_of_layers P.U.scale_A 0 fun s m m' =>
    ⟨P.V.A (t - s) ⊓ P.V.x (t - h - (s + η)) ⊓ P.V.m (min h (t - (s + η))), ?_, ?_⟩).trans (by simp)
  · generalize s + η = u at *
    have a : P.R t ≤ _ := stair_le m
    have b := P.inf_l_le (Y := P.X (t - h)) (stair_le m') (P.U.A u)
    have c := P.inf_l_le (Y := P.M t ⊔ P.r (P.V.m h)) (a := P.U.m u) (b := P.V.m (min h (t - u)))
      (by have : P.M t ≤ _ := stair_le m'; rw [P.V.anti_m.map_inf, map_sup]; order) (P.U.A u)
    have x := (abs_le.1 (P.U.rk_A_x (grid_mem m').2 (grid_mem m').1)).2; have y := (abs_le.1 (P.U.swap.rk_A_x (grid_mem m').2 (grid_mem m').1)).2
    simp only [sub_self, max_self] at x y
    have key {Y Z : γ} {j} (h : Y ≤ P.l j ⊔ Z) : exc Y Z ≤ 2 * rk j := by
      grw [h, excess_sup_le₂, excess_self₃, add_zero, excess_le_rk₂, rk_l_le]
    refine (key (j := P.U.A u ⊓ P.U.x u ⊔ P.U.A u ⊓ P.U.m u) ?_).trans (by grw [rk_sup_le]; linarith)
    rw [← sup_assoc, ← map_sup, ← distrib, ← distrib, map_sup, map_sup]; order
  · have := (abs_le.1 (P.V.near (t := t - s) (by linarith [(grid_mem m).1]) (t - h - (s + η)) (min h (t - (s + η))))).2
    have p : 0 ≤ η := by simp
    have k : max (t - s - max (t - h - (s + η)) 0 - max (min h (t - (s + η))) 0) 0 ≤ η := by clear this; generalize η = e at *; grind
    simp only [Pi.zero_apply]; linear_combination η * this + η * k

theorem rk_R_X (l : t ≤ 1) : rk (P.R t ⊓ P.X t) ≤ 12 * η := by simpa using P.rk_band_inf_le l 0

theorem rank_band_le₂ (l : t ≤ 1) (m : a ∈ Icc 0 t) (c) : rk (P.R t ⊓ P.X a ⊓ P.M c) ≤ (t - a) * max (t - c) 0 + 36 * η := by
  wlog k : c ≤ t generalizing c
  · grw [P.anti_M (le_of_not_ge k), this t le_rfl]; simp [le_of_not_ge k]
  have p := sub_nonneg.2 m.2; have u := P.rk_band_inf_le l (t - a); have v := P.rk_M_sup_le (k.trans l) p
  have w := P.le_rk_high (Y := P.M t ⊔ P.r (P.V.m (t - a))) ⟨m.1.trans m.2, l⟩ p (fun _ _ => le_sup_of_le_left (P.swap.le_X ..)) le_sup_right
  have e : exc (P.R t ⊓ P.X a ⊓ P.M c) (P.M t ⊔ P.r (P.V.m (t - a))) ≤ exc (P.M c ⊔ P.r (P.V.m (t - a))) _ := excess_mono₃ (by order) le_rfl
  rw [excess_of_ge₂ (sup_le_sup_right (P.anti_M k) _), excess_eq_rank_sub_rank_inf₂] at e; rw [sub_sub_cancel] at u w
  have f := rk_mono (inf_le_inf_right (P.M t ⊔ P.r (P.V.m (t - a))) (inf_le_left : P.R t ⊓ P.X a ⊓ P.M c ≤ _))
  rw [tri_of_nonneg m.1, tri_of_nonneg (m.1.trans m.2)] at w; rw [max_eq_left (sub_nonneg.2 k)]
  linarith [tri_le c (c - (t - a)), mul_le_mul_of_nonneg_left (le_max_left c 0) p]

end Plane
end GaussianFoundations.Moduli.Tripod

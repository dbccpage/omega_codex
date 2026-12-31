import Mathlib

noncomputable section
namespace SteinbergRankThree.Isogeny.Leading
open Filter Topology fwdDiff

variable {M κ G : Type*} [AddCommMonoid M] {d e : M → ℝ} {x y p q : M}

def IsAffine (d : M → ℝ) (x : M) : Prop := ∀ a, d (a + x + x) + d a = 2 * d (a + x)

@[simp] def mixed : List M → (M → ℝ) → ℝ
  | [], d => d 0
  | x :: l, d => mixed l (Δ_[x] d)

theorem diff_comm (x y) (d : M → ℝ) : Δ_[x] (Δ_[y] d) = Δ_[y] (Δ_[x] d) := by ext a; simp only [fwdDiff, add_right_comm a x]; ring

theorem mixed_map {N : Type*} [AddCommMonoid N] (f : N →+ M) (l : List N) (d : M → ℝ) : mixed (l.map f) d = mixed l (d <| f ·) := by
  induction l generalizing d with
  | nil => simp
  | cons k l i => exact (i _).trans (congrArg _ (funext fun _ => by simp [fwdDiff]))

theorem mixed_congr {N : Type*} [AddCommMonoid N] (S : AddSubmonoid (M × N)) {e : N → ℝ} (h : ∀ x ∈ S, d x.1 = e x.2) (l : List S) :
    mixed (l.map (·.1.1)) d = mixed (l.map (·.1.2)) e := (mixed_map (.comp (.fst ..) S.subtype) ..).trans
  ((congrArg _ (funext fun x : S => h x x.2)).trans (mixed_map (.comp (.snd ..) S.subtype) ..).symm)

theorem mixed_smul (l) (c : ℝ) (d : M → ℝ) : mixed l (c • d) = c * mixed l d := by induction l generalizing d <;> simp [*]

theorem mixed_steps [DecidableEq κ] (E F : κ → M) (d : Finset κ → M → ℝ) (h : ∀ S, ∀ k ∉ S, Δ_[E k] (d S) = Δ_[F k] (d (insert k S))) {l : List κ}
    (n : l.Nodup) : mixed (l.map E) (d ∅) = mixed (l.map F) (d l.toFinset) := by
  induction l generalizing d with
  | nil => simp
  | cons k l i =>
    refine (i (fun S => Δ_[E k] (d S)) (fun S j m => by rw [diff_comm, h S j m, diff_comm]) n.of_cons).trans ?_
    rw [h _ k (by simpa using n.notMem)]; simp

namespace IsAffine

theorem sub (h : IsAffine d x) (k : IsAffine e x) : IsAffine (d - e) x := fun a => by simp only [Pi.sub_apply]; linarith [h a, k a]

theorem diff (h : IsAffine d x) (y) : IsAffine (Δ_[y] d) x := sub (fun a => by simpa only [add_right_comm _ y] using h (a + y)) h

theorem line (h : IsAffine d x) (a) (k : ℕ) : d (a + k • x) = d a + k * Δ_[x] d a := by
  induction k generalizing a with
  | zero => simp
  | succ k i => rw [succ_nsmul', ← add_assoc, i]; simp only [fwdDiff]; push_cast; linear_combination k * h a

theorem plane (h : IsAffine d x) (g : IsAffine d y) (a) (k : ℕ) :
    d (a + k • (x + y)) = d a + k * (Δ_[x] d a + Δ_[y] d a) + k ^ 2 * Δ_[x] (Δ_[y] d) a := by
  rw [smul_add, ← add_assoc, g.line, h.line, (h.diff y).line]; ring

theorem mixed_nsmul {E : κ → M} (h : ∀ k, IsAffine d (E k)) (l : List κ) (n : ℕ) : mixed (l.map (n • E ·)) d = n ^ l.length * mixed (l.map E) d := by
  induction l generalizing d with
  | nil => simp
  | cons k l i =>
    have : Δ_[n • E k] d = (n : ℝ) • Δ_[E k] d := funext fun a => sub_eq_iff_eq_add'.2 ((h k).line a n)
    simp only [List.map_cons, mixed, this, mixed_smul, i fun j => (h j).diff _, List.length_cons]; ring

theorem tendsto {l : List M} (h : ∀ x ∈ l, IsAffine d x) : Tendsto (fun k : ℕ => d (k • l.sum) / k ^ l.length) atTop (𝓝 (mixed l d)) := by
  induction l generalizing d with
  | nil => simp
  | cons x l i =>
    rw [List.forall_mem_cons] at h
    have := ((i h.2).div_atTop tendsto_natCast_atTop_atTop).add (i fun y m => (h.2 y m).diff x)
    rw [zero_add] at this
    refine this.congr' ((eventually_gt_atTop 0).mono fun k _ => ?_)
    simp only [List.sum_cons, add_comm x, smul_add, h.1.line, List.length_cons, pow_succ]; field_simp

theorem parallelogram (P : IsAffine d p) (Q : IsAffine d q) (X : IsAffine d x) (Y : IsAffine d y) (h : ∀ a, d (a + (p + q)) = d (a + 2 • (x + y))) :
    Δ_[p] d + Δ_[q] d = (2 : ℝ) • (Δ_[x] d + Δ_[y] d) := by
  ext a
  have u : d (a + 1 • (p + q)) = d (a + 2 • (x + y)) := by rw [one_smul, h]
  have v : d (a + 2 • (p + q)) = d (a + (2 + 2) • (x + y)) := by rw [two_nsmul (p + q), ← add_assoc a, h, add_right_comm a, h, add_assoc a, add_smul]
  rw [P.plane Q, X.plane Y] at u v
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast at u v; linarith

theorem segre (A : IsAffine d x) (B : IsAffine d y) (C : IsAffine e x) (D : IsAffine e y)
    (h : ∀ a, e (a + 2 • (x + y) + 2 • (x + y)) - e a = 2 * (d (a + 2 • (x + y) + 2 • (x + y)) - d (a + 2 • (x + y)))) (a) :
    Δ_[x] (Δ_[y] e) a = Δ_[x] (Δ_[y] d) a ∧ Δ_[x] e a + Δ_[y] e a = Δ_[x] d a + Δ_[y] d a + 2 * Δ_[x] (Δ_[y] d) a := by
  have u := h a
  have v := h (a + 1 • (x + y))
  simp only [add_assoc a, ← add_smul, A.plane B, C.plane D] at u v
  push_cast at u v; constructor <;> linarith

end IsAffine

variable [CommGroup G]

def determinant (y : Fin 2 → Fin 2 → G) (B : G → G → ℝ) : ℝ :=
  let polar (a b) (f : G → ℝ) := f (y 0 a * y 1 b) - f (y 0 a) - f (y 1 b)
  polar 0 0 (polar 1 1 <| B ·) - polar 0 1 (polar 1 0 <| B ·)

theorem determinant_eq (d : ℕ → ℕ → M → ℝ) (θ : G → M) (y : Fin 2 → Fin 2 → G) (B : G → G → ℝ) (A : ∀ m n u, IsAffine (d m n) (θ u))
    (P : ∀ m n u v a, d m n (a + (θ (u * v) + θ (u / v))) = d m n (a + 2 • (θ u + θ v)))
    (S : ∀ n a, let μ := 2 • (θ (y 0 0) + θ (y 0 1)); d 1 n (a + μ + μ) - d 1 n a = 2 * (d 0 n (a + μ + μ) - d 0 n (a + μ)))
    (T : ∀ n a, let μ := 2 • (θ (y 1 0) + θ (y 1 1)); d n 1 (a + μ + μ) - d n 1 a = 2 * (d n 0 (a + μ + μ) - d n 0 (a + μ)))
    (E : ∀ u v, B u v = mixed [θ u, θ v] (d 1 1 - d 1 0 - (d 0 1 - d 0 0)))
    (Z : ∀ s ∈ ({1, -1} : Finset ℤ), B (y 0 0 * y 1 0 ^ s) (y 0 1 * y 1 1 ^ s) = 0 ∧ B (y 0 0 * y 1 1 ^ s) (y 0 1 * y 1 0 ^ (-s)) = 0) :
    determinant y B = -4 * mixed [θ (y 0 0), θ (y 0 1), θ (y 1 0), θ (y 1 1)] (d 0 0) := by
  have D (u) := ((A 1 1 u).sub (A 1 0 u)).sub ((A 0 1 u).sub (A 0 0 u))
  have c (u v) : B u v = B v u := by simp only [E, mixed]; rw [diff_comm]
  have l (u v w) : B (u * v) w + B (u / v) w = 2 * (B u w + B v w) := by
    have := congrArg (Δ_[θ w] · 0) ((D (u * v)).parallelogram (D (u / v)) (D u) (D v) fun a => by simp only [Pi.sub_apply, P])
    simpa only [E, mixed, fwdDiff_add, fwdDiff_const_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using this
  have r (u v w) : B w (u * v) + B w (u / v) = 2 * (B w u + B w v) := by simpa only [c w] using l u v w
  have f (u v s t) := And.intro (l u v (s * t)) <| And.intro (l u v (s / t)) <| And.intro (r s t u) <| And.intro (r s t v) (r s t (u * v))
  trans -(2 * B (y 0 0) (y 0 1) + 2 * B (y 1 0) (y 1 1) + ∑ a, ∑ b, B (y 0 a) (y 1 b))
  · simp [determinant, ← div_eq_mul_inv] at Z ⊢
    linarith [f (y 0 0) (y 1 0) (y 0 1) (y 1 1), f (y 0 0) (y 1 1) (y 0 1) (y 1 0), c (y 1 0) (y 1 1), c (y 1 0) (y 0 1), c (y 1 1) (y 0 1)]
  have s (n) := IsAffine.segre (A _ _ _) (A _ _ _) (A _ _ _) (A _ _ _) (S n)
  have t (n) := IsAffine.segre (A _ _ _) (A _ _ _) (A _ _ _) (A _ _ _) (T n)
  have s' (a) := congrArg₂ (· - ·) (s 1 a).2 (s 0 a).2
  simp only [Fin.sum_univ_two, E]
  generalize θ (y 0 0) = a, θ (y 0 1) = b, θ (y 1 0) = u, θ (y 1 1) = v at s t s' ⊢
  linear_combination (norm := skip) -2 * ((s 1 0).1 - (s 0 0).1 + (t 1 0).1 - (t 0 0).1) - (s' u + s' v - 2 * s' 0) -
    2 * ((t 0 (a + b)).2 - (t 0 a).2 - (t 0 b).2 + (t 0 0).2)
  simp only [mixed, fwdDiff, Pi.sub_apply, zero_add]
  simp only [add_comm (G := M), add_left_comm (G := M)]; ring

end SteinbergRankThree.Isogeny.Leading

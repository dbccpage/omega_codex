import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Measure.Defs

noncomputable section
namespace GaussianTensorProducts.Product.Transfer
open Grand Grand.Toric Grand.Place FormsAsCovers.Graph Filter Topology
open Chow (of)

variable {E E' : Type} [AddCommGroup E] [AddCommGroup E'] {m d : ℕ} {x y x' y' w q : Chow E} {P : Val E → ℝ}

def IsFree (x : Chow E) : Prop := ∃ P, IsPolytope P ∧ 0 ≤ P ∧ of P = x

def NestedPolytopeClasses (x y : Chow E) : Prop := ∃ P P', IsPolytope P ∧ IsPolytope P' ∧ P ≤ P' ∧ of P = x ∧ of P' = y

def top (Y : Numbers E m) (x : Chow E) : ℝ := Y.num (x ^ m)

theorem top_smul (Y : Numbers E m) (c : ℝ) (x) : top Y (c • x) = c ^ m * top Y x := by simp [top, smul_pow]

theorem free_of (p : IsPolytope P) : IsFree (of P) := exists_nonneg p

namespace IsFree

protected theorem zero : IsFree (0 : Chow E) := by simpa using free_of (E := E) .zero

protected theorem add : IsFree x → IsFree y → IsFree (x + y) := by
  rintro ⟨_, p, -, rfl⟩ ⟨_, q, -, rfl⟩; exact Chow.of_add p.toric q.toric ▸ free_of (p.add q)

protected theorem sum {ι : Type*} {s : Finset ι} {x : ι → Chow E} (h : ∀ i, IsFree (x i)) : IsFree (∑ i ∈ s, x i) :=
  Finset.sum_induction _ _ (fun _ _ => .add) .zero fun i _ => h i

theorem nat (t : ℕ) : IsFree x → IsFree ((t : ℝ) • x) := by
  rintro ⟨_, p, -, rfl⟩; exact Chow.of_natCast_smul p.toric t ▸ free_of (p.natCast_smul t)

theorem rat [Module ℚ E] {t : ℚ} (z : 0 < t) : IsFree x → IsFree ((t : ℝ) • x) := by
  rintro ⟨_, p, -, rfl⟩; exact Chow.of_ratCast_smul p.toric t ▸ free_of (p.ratCast_smul z.le)

protected theorem map (f : E →+ E') : IsFree x → IsFree (Chow.map f x) := by
  rintro ⟨_, p, -, rfl⟩; exact Chow.map_of f p.toric ▸ free_of (p.comp f)

protected theorem nef : IsFree x → x ∈ nef E | ⟨_, p, _, e⟩ => e ▸ of_mem_nef p

theorem le_add : IsFree x → IsFree y → NestedPolytopeClasses x (x + y) := by
  rintro ⟨_, p, -, rfl⟩ ⟨_, q, z, rfl⟩
  exact ⟨_, _, p, p.add q, le_add_of_nonneg_right z, rfl, Chow.of_add p.toric q.toric⟩

protected theorem le (h : IsFree x) : NestedPolytopeClasses x x := by simpa using h.le_add .zero

theorem zero_le (h : IsFree x) : NestedPolytopeClasses 0 x := by simpa using IsFree.zero.le_add h

theorem mul_nonneg (h : IsFree x) (Y : Numbers E m) (n : y ∈ nef E) : 0 ≤ Y.num (x * y) := let ⟨_, p, _, e⟩ := h; e ▸ num_nonneg' Y p n

theorem mul_le (h : IsFree w) (Y : Numbers E m) (u : Place.Under x y) : Y.num (w * x) ≤ Y.num (w * y) := let ⟨_, p, _, e⟩ := h; e ▸ u.le' Y p

theorem top_nonneg [NeZero m] (h : IsFree x) (Y : Numbers E m) : 0 ≤ top Y x := by
  rw [top, ← mul_pow_sub_one (NeZero.ne m)]; exact h.mul_nonneg Y (pow_mem h.nef _)

end IsFree

macro "free" : tactic => `(tactic| (repeat' with_reducible first
  | assumption | exact IsFree.zero | apply IsFree.add | apply IsFree.nat | apply IsFree.rat | apply IsFree.map | apply free_of))

namespace NestedPolytopeClasses

theorem left : NestedPolytopeClasses x y → IsFree x | ⟨_, _, p, _, _, e, _⟩ => e ▸ free_of p
theorem right : NestedPolytopeClasses x y → IsFree y | ⟨_, _, _, p, _, _, e⟩ => e ▸ free_of p

protected theorem add : NestedPolytopeClasses x y → NestedPolytopeClasses x' y' → NestedPolytopeClasses (x + x') (y + y') := by
  rintro ⟨_, _, p, q, l, rfl, rfl⟩ ⟨_, _, p', q', l', rfl, rfl⟩
  exact ⟨_, _, p.add p', q.add q', add_le_add l l', Chow.of_add p.toric p'.toric, Chow.of_add q.toric q'.toric⟩

theorem nat (t : ℕ) : NestedPolytopeClasses x y → NestedPolytopeClasses ((t : ℝ) • x) ((t : ℝ) • y) := by
  rintro ⟨_, _, p, q, l, rfl, rfl⟩
  exact ⟨_, _, p.natCast_smul t, q.natCast_smul t, smul_le_smul_of_nonneg_left l (by simp), Chow.of_natCast_smul p.toric t, Chow.of_natCast_smul q.toric t⟩

protected theorem map (f : E →+ E') : NestedPolytopeClasses x y → NestedPolytopeClasses (Chow.map f x) (Chow.map f y) := by
  rintro ⟨_, _, p, q, l, rfl, rfl⟩
  exact ⟨_, _, p.comp f, q.comp f, fun _ => l _, (Chow.map_of f p.toric).symm, (Chow.map_of f q.toric).symm⟩

theorem top_le (h : NestedPolytopeClasses x y) (Y : Numbers E m) : top Y x ≤ top Y y := by
  obtain ⟨_, _, p, q, l, rfl, rfl⟩ := h
  simpa [top] using Y.prod_mono (s := .range m) (fun _ _ => p) (fun _ _ => q) fun _ _ => l

theorem mul_pow_le (h : NestedPolytopeClasses x y) (f : IsFree w) (Y : Numbers E m) (k : ℕ) : Y.num (w * x ^ k) ≤ Y.num (w * y ^ k) := by
  obtain ⟨⟨P, Q, p, q, l, rfl, rfl⟩, R, r, -, rfl⟩ := h, f
  simpa [Fin.prod_univ_succ] using Y.prod_mono (s := .univ) (F := Fin.cons R fun _ : Fin k => P) (F' := Fin.cons R fun _ => Q)
    (fun i _ => i.cases r fun _ => p) (fun i _ => i.cases r fun _ => q) fun i _ => i.cases le_rfl fun _ => l

theorem mul_le (h : NestedPolytopeClasses x y) (Y : Numbers E m) (u : Place.Under x' y') : Y.num ((y - x) * x') ≤ Y.num ((y - x) * y') := by
  obtain ⟨_, _, p, q, l, rfl, rfl⟩ := h
  exact Chow.of_sub q.toric p.toric ▸ u.le Y (sub_nonneg.2 l)

theorem le_top_sub (h : NestedPolytopeClasses x y) (Y : Numbers E (d + 1)) (f : IsFree w) : Y.num ((y - x) * w ^ d) ≤ top Y (y + w) - top Y (x + w) := by
  refine (h.mul_le Y ((Under.right h.left.nef f.nef).pow d)).trans ?_
  rw [← add_sub_add_right_eq_sub y x w, sub_mul, map_sub, top, top, pow_succ', pow_succ']
  exact sub_le_sub_right ((h.add f.le).mul_pow_le (h.right.add f) Y d) _

theorem top_sub_le (h : NestedPolytopeClasses x y) (Y : Numbers E (d + 1)) : top Y y - top Y x ≤ (d + 1) * Y.num ((y - x) * (x + y) ^ d) := by
  obtain ⟨w, u, e⟩ := (Under.right h.left.nef h.right.nef).pow_sub (.left h.left.nef h.right.nef) d
  rw [top, top, ← map_sub, e]
  exact (h.mul_le Y u).trans_eq (by rw [mul_smul_comm, map_nsmul]; simp)

end NestedPolytopeClasses

theorem IsFree.le_top (a : IsFree x) (b : IsFree y) (Y : Numbers E (d + 1)) : Y.num (x * y ^ d) ≤ top Y (x + y) := by
  have := a.zero_le.le_top_sub Y b
  rw [sub_zero, zero_add] at this; linarith [b.top_nonneg Y]

theorem NestedPolytopeClasses.top_sub_le_mul (h : NestedPolytopeClasses x y) (k : NestedPolytopeClasses y w) (f : IsFree q) (Y : Numbers E (d + 1)) {M : ℝ} (z : 0 ≤ M)
    (small : ∀ H, IsFree H → Y.num ((y - x) * H ^ d) ≤ M * Y.num (q * H ^ d)) : top Y y - top Y x ≤ M * ((d + 1) * 2 ^ d * top Y (q + w)) := by
  grw [h.top_sub_le, small _ (h.left.add h.right), (h.add h.right.le).mul_pow_le f, (k.add k).mul_pow_le f, ← f.le_top k.right]
  rw [← two_smul ℝ w, smul_pow, mul_smul_comm, map_smul, smul_eq_mul]; linarith

theorem tendsto_pow (Λ : Chow E →ₗ[ℝ] ℝ) (x y : Chow E) (k : ℕ) : Tendsto (fun t : ℕ => Λ (((t : ℝ) • x + y) ^ k) / t ^ k) atTop (𝓝 (Λ (x ^ k))) := by
  have c : Continuous fun t : ℝ => Λ ((x + t • y) ^ k) := by
    simp only [add_pow, map_sum, smul_pow, mul_smul_comm, smul_mul_assoc, map_smul]; fun_prop
  refine ((c.tendsto' 0 _ (by simp)).comp tendsto_inv_atTop_nhds_zero_nat).congr' ((eventually_ne_atTop 0).mono fun n o => ?_)
  dsimp only [Function.comp_apply]
  rw [div_eq_inv_mul, ← inv_pow, ← smul_eq_mul (_ ^ k), ← map_smul, ← smul_pow, smul_add, inv_smul_smul₀ (by simpa)]

def times (Y : Numbers E m) {a b : ℕ} (e : m = a + b) (f : IsFree w) : Numbers E a where
  num := Y.num ∘ₗ LinearMap.mulRight ℝ (w ^ b)
  graded D h := by
    obtain ⟨P, -, -, rfl⟩ := f
    simpa [Fin.prod_univ_add] using Y.graded (Fin.append D fun _ : Fin b => P) (by omega)
  nonneg z p := by simpa [mul_assoc] using num_nonneg Y z (mul_mem (prod_mem (t := .univ) fun i _ => of_mem_nef (p i)) (pow_mem f.nef b))

@[simp] theorem times_num (Y : Numbers E m) {a b : ℕ} (e : m = a + b) (f : IsFree w) (x) : (times Y e f).num x = Y.num (x * w ^ b) := rfl

end GaussianTensorProducts.Product.Transfer

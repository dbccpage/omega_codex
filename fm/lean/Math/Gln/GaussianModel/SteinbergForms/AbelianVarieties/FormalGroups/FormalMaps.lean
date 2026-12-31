import Gln.GaussianModel.SteinbergForms.AbelianVarieties.FormalGroupLaw

noncomputable section
namespace SteinbergForms.Abelian
open MvPowerSeries

variable {σ ι κ : Type} {R S : Type*} [CommRing R] [CommRing S] {n m : ℕ} {f g : MvPowerSeries ι R}

variable (ι R) in
def deep (n : ℕ) : Ideal (MvPowerSeries ι R) where
  carrier := {f | n ≤ f.order}
  zero_mem' := by simp
  add_mem' a b := (le_min a b).trans min_order_le_add
  smul_mem' _ _ a := (le_add_left a).trans le_order_mul

theorem mem_deep_iff : f ∈ deep ι R n ↔ n ≤ f.order := .rfl

theorem mem_deep : f ∈ deep ι R n ↔ ∀ d : ι →₀ ℕ, d.degree < n → coeff d f = 0 :=
  ⟨fun h _ l => coeff_of_lt_order (lt_of_lt_of_le (mod_cast l) h), nat_le_order⟩

theorem deep_anti (h : m ≤ n) : deep ι R n ≤ deep ι R m := fun _ a => le_trans (mod_cast h) (mem_deep_iff.1 a)
@[simp] theorem deep_zero : deep ι R 0 = ⊤ := by ext; simp [mem_deep]
@[simp] theorem mem_deep_one : f ∈ deep ι R 1 ↔ constantCoeff f = 0 := one_le_order_iff_constCoeff_eq_zero

theorem mul_mem_deep (a : f ∈ deep ι R n) (b : g ∈ deep ι R m) : f * g ∈ deep ι R (n + m) :=
  le_trans (by push_cast; exact add_le_add a b) le_order_mul

theorem pow_mem_deep (a : f ∈ deep ι R n) (k : ℕ) : f ^ k ∈ deep ι R (n * k) := by
  induction k with
  | zero => simp
  | succ k h => rw [pow_succ]; exact mul_mem_deep h a

theorem map_mem_deep (j : R →+* S) (a : f ∈ deep ι R n) : f.map j ∈ deep ι S n := le_trans a (le_order_map j)

theorem eq_of_deep (h : ∀ n, f - g ∈ deep ι R n) : f = g := by
  ext d; simpa [sub_eq_zero] using mem_deep.1 (h (d.degree + 1)) d (by simp)

theorem degree_lt_two {d : ι →₀ ℕ} (h : d.degree < 2) : d = 0 ∨ ∃ i, d = .single i 1 := by
  obtain h | h : d.degree = 0 ∨ d.degree = 1 := by omega
  · exact .inl ((Finsupp.degree_eq_zero_iff d).1 h)
  · exact .inr ((Finsupp.sum_eq_one_iff d).1 h)

theorem mem_deep_two : f ∈ deep ι R 2 ↔ constantCoeff f = 0 ∧ ∀ i, coeff (.single i 1) f = 0 := by
  refine mem_deep.trans ⟨fun h => ⟨h 0 (by simp), fun i => h _ (by simp)⟩, fun h d l => ?_⟩
  obtain rfl | ⟨i, rfl⟩ := degree_lt_two l
  exacts [h.1, h.2 i]

theorem exists_limit {x : ℕ → MvPowerSeries ι R} (h : ∀ n, x (n + 1) - x n ∈ deep ι R n) : ∃ w, ∀ n, w - x n ∈ deep ι R n := by
  have c {m n} (l : m ≤ n) : x n - x m ∈ deep ι R m := by
    induction n, l using Nat.le_induction with
    | base => simp
    | succ n l k => simpa using add_mem (deep_anti l (h n)) k
  let w : MvPowerSeries ι R := fun d => coeff d (x (d.degree + 1))
  refine ⟨w, fun n => mem_deep.2 fun d l => ?_⟩
  have := mem_deep.1 (c l) d (by simp)
  rw [map_sub, sub_eq_zero] at this ⊢; exact this.symm

theorem mem_span_pow {s : Finset ι} : f ∈ Ideal.span ((X · ^ n) '' (s : Set ι)) ↔ ∀ d : ι →₀ ℕ, (∀ i ∈ s, d i < n) → coeff d f = 0 := by
  classical
  induction s using Finset.induction generalizing f with
  | empty => simp [MvPowerSeries.ext_iff]
  | insert i s _ ih =>
    simp only [Finset.coe_insert, Set.image_insert_eq, Ideal.span_insert, Submodule.mem_sup, Ideal.mem_span_singleton, X_pow_dvd_iff, ih,
      Finset.forall_mem_insert]
    refine ⟨by rintro ⟨a, ha, b, hb, rfl⟩ d l; simp [ha d l.1, hb d l.2], fun h => ?_⟩
    obtain ⟨a, e⟩ : ∃ a : MvPowerSeries ι R, ∀ d, coeff d a = if d i < n then 0 else coeff d f := ⟨_, fun _ => rfl⟩
    exact ⟨a, by simp +contextual [e], f - a, fun d l => by rw [map_sub, e]; split_ifs with k; exacts [by simp [h d ⟨k, l⟩], sub_self _], by ring⟩

theorem mem_span_X {s : Finset ι} : f ∈ Ideal.span (X '' (s : Set ι)) ↔ ∀ d : ι →₀ ℕ, (∀ i ∈ s, d i = 0) → coeff d f = 0 := by
  simpa using mem_span_pow (f := f) (s := s) (n := 1)

theorem deep_one [Finite ι] : deep ι R 1 = .span (.range X) := by
  cases nonempty_fintype ι
  ext f; rw [← Set.image_univ, ← Finset.coe_univ, mem_span_X, mem_deep]; simp [Finsupp.degree_eq_sum]

theorem exponent_induction {P : (ι →₀ ℕ) → Prop} (zero : P 0) (step : ∀ d i, P d → P (d + .single i 1)) (d) : P d := by
  induction d using Finsupp.induction₂ with
  | zero => exact zero
  | add_single i k d a b h =>
    clear a b
    induction k with
    | zero => simpa
    | succ k h => simpa [add_assoc] using step _ i h

namespace Germ

def pow (q : ℕ) [NeZero q] : Germ ι ι R := ⟨fun i => X i ^ q, by simp [NeZero.ne q]⟩

@[simp] theorem pow_apply (q : ℕ) [NeZero q] (i) : (pow q : Germ ι ι R) i = X i ^ q := rfl
@[simp] protected theorem map_pow (j : R →+* S) (q : ℕ) [NeZero q] : (pow q : Germ ι ι R).map j = pow q := by ext1; simp

def mono (x : Germ σ ι R) (d : ι →₀ ℕ) : MvPowerSeries σ R := d.prod fun i k => x i ^ k

@[simp] theorem mono_zero (x : Germ σ ι R) : x.mono 0 = 1 := rfl
@[simp] theorem mono_single (x : Germ σ ι R) (i k) : x.mono (.single i k) = x i ^ k := by simp [mono]
@[simp] theorem mono_add (x : Germ σ ι R) (d e) : x.mono (d + e) = x.mono d * x.mono e := Finsupp.prod_add_index' (by simp) (by simp [pow_add])

theorem mono_mem_deep {x : Germ σ ι R} (h : ∀ i, x i ∈ deep σ R n) (d) : x.mono d ∈ deep σ R (n * d.degree) := by
  induction d using exponent_induction with
  | zero => simp
  | step d i k => simpa [mul_add] using mul_mem_deep k (h i)

theorem mono_deep (x : Germ σ ι R) (d) : x.mono d ∈ deep σ R d.degree := by simpa using mono_mem_deep (x := x) (n := 1) (by simp) d

theorem mono_sub_mem {x y : Germ σ ι R} (h : ∀ i, x i - y i ∈ deep σ R (n + 1)) (d) : x.mono d - y.mono d ∈ deep σ R (n + d.degree) := by
  induction d using exponent_induction with
  | zero => simp
  | step d i k =>
    have := add_mem (mul_mem_deep k (mem_deep_one.2 (x.constantCoeff_apply i))) (deep_anti (by omega) (mul_mem_deep (y.mono_deep d) (h i)))
    convert this using 1
    · simp [add_assoc]
    · simp; ring

section
variable [Finite ι]

theorem pow_pull (q : ℕ) [NeZero q] (f : MvPowerSeries ι R) : (pow q).pull f = expand q (NeZero.ne q) f := rfl

theorem pow_comp_pow (q r : ℕ) [NeZero q] [NeZero r] : (pow q : Germ ι ι R).comp (pow r) = pow (r * q) := by ext1; simp [pow_mul]

theorem coeff_pull (x : Germ σ ι R) (f e) :
    coeff e (x.pull f) = ∑ d ∈ (Finsupp.finite_of_degree_le e.degree).toFinset, coeff d f * coeff e (x.mono d) := by
  rw [pull_eq, coeff_subst x.hasSubst]
  refine finsum_eq_sum_of_support_subset _ fun d h => ?_
  contrapose h
  have := mem_deep.1 (x.mono_deep d) e (by simpa using h)
  simp [← mono.eq_1, this]

theorem pull_mem_deep {x : Germ σ ι R} (h : ∀ i, x i ∈ deep σ R n) (a : f ∈ deep ι R m) : x.pull f ∈ deep σ R (n * m) := by
  refine mem_deep.2 fun e l => (coeff_pull ..).trans (Finset.sum_eq_zero fun d _ => ?_)
  obtain k | k := lt_or_ge d.degree m
  · simp [mem_deep.1 a d k]
  · simp [mem_deep.1 (mono_mem_deep h d) e (l.trans_le (by gcongr))]

theorem pull_deep (x : Germ σ ι R) (a : f ∈ deep ι R m) : x.pull f ∈ deep σ R m := by simpa using pull_mem_deep (x := x) (n := 1) (by simp) a

theorem pull_sub_mem {x y : Germ σ ι R} (h : ∀ i, x i - y i ∈ deep σ R (n + 1)) (a : f ∈ deep ι R m) : x.pull f - y.pull f ∈ deep σ R (n + m) := by
  refine mem_deep.2 fun e l => ?_
  rw [map_sub, coeff_pull, coeff_pull, sub_eq_zero]
  refine Finset.sum_congr rfl fun d _ => ?_
  obtain k | k := lt_or_ge d.degree m
  · simp [mem_deep.1 a d k]
  · rw [sub_eq_zero.1 ((map_sub ..).symm.trans (mem_deep.1 (mono_sub_mem h d) e (by omega)))]

end

theorem jacobian_apply (x : Germ σ ι R) (i k) : jacobian x i k = coeff (.single k 1) (x i) := rfl
@[simp] theorem jacobian_map (j : R →+* S) (x : Germ σ ι R) : jacobian (x.map j) = (jacobian x).map j := rfl
@[simp] theorem jacobian_zero : jacobian (0 : Germ σ ι R) = 0 := rfl

theorem jacobian_proj [DecidableEq σ] (p : ι → σ) (i k) : jacobian (proj p : Germ σ ι R) i k = if p i = k then 1 else 0 := by
  simp [jacobian_apply, coeff_index_single_X, eq_comm]

@[simp] theorem jacobian_id [DecidableEq ι] : jacobian (.id : Germ ι ι R) = 1 := by ext; simp [jacobian_proj, Matrix.one_apply]

variable [Fintype ι]

@[simp] theorem jacobian_ofMatrix (P : Matrix κ ι R) : jacobian (ofMatrix P) = P := by
  classical
  ext; simp [jacobian_apply, ofMatrix_apply, coeff_index_single_X]

@[simp] theorem map_ofMatrix (j : R →+* S) (P : Matrix κ ι R) : (ofMatrix P).map j = ofMatrix (P.map j) := by
  ext1; simp [ofMatrix_apply, smul_eq_C_mul]

theorem ofMatrix_comp_apply (P : Matrix κ ι R) (x : Germ σ ι R) (k) : (ofMatrix P).comp x k = ∑ i, P k i • x i := by simp [ofMatrix_apply]

theorem ofMatrix_comp [Fintype σ] (P : Matrix κ ι R) (Q : Matrix ι σ R) : (ofMatrix P).comp (ofMatrix Q) = ofMatrix (P * Q) := by
  ext1; rw [ofMatrix_comp_apply]; simp only [ofMatrix_apply, Finset.smul_sum, Matrix.mul_apply, Finset.sum_smul, smul_smul]; exact Finset.sum_comm

@[simp] theorem ofMatrix_one [DecidableEq ι] : ofMatrix (1 : Matrix ι ι R) = .id := by ext1; simp [ofMatrix_apply, Matrix.one_apply]

theorem sub_linear_mem (x : Germ ι κ R) (k) : x k - ofMatrix (jacobian x) k ∈ deep ι R 2 :=
  mem_deep_two.2 ⟨by simp, fun i => by rw [map_sub, ← jacobian_apply, ← jacobian_apply, jacobian_ofMatrix, sub_self]⟩

theorem comp_sub_mem (z : Germ ι κ R) {x y : Germ σ ι R} (h : ∀ i, x i - y i ∈ deep σ R (n + 1)) (k) :
    x.pull (z k) - y.pull (z k) - ∑ i, jacobian z k i • (x i - y i) ∈ deep σ R (n + 2) := by
  convert pull_sub_mem h (z.sub_linear_mem k) using 1
  simp [ofMatrix_apply, smul_sub]; ring

@[simp] theorem jacobian_comp (y : Germ ι κ R) (x : Germ σ ι R) : jacobian (y.comp x) = jacobian y * jacobian x := by
  ext k j
  simpa [sub_eq_zero, Matrix.mul_apply, jacobian_apply] using (mem_deep_two.1 (y.comp_sub_mem (x := x) (y := 0) (n := 0) (by simp) k)).2 j

variable [DecidableEq ι]

theorem sub_mem_of_comp {z : Germ ι ι R} (u : IsUnit (jacobian z)) {x y : Germ σ ι R} (h : ∀ i, z.comp x i - z.comp y i ∈ deep σ R n) (i) :
    x i - y i ∈ deep σ R n := by
  obtain _ | n := n
  · simp
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    obtain ⟨Q, e⟩ := u.exists_left_inv
    have a k : ∑ i, jacobian z k i • (x i - y i) ∈ deep σ R (n + 2) := by
      simpa using sub_mem (h k) (z.comp_sub_mem (fun i => ih i fun i => deep_anti (by omega) (h i)) k)
    convert Submodule.sum_mem (t := .univ) _ fun k _ => Submodule.smul_of_tower_mem _ (Q i k) (a k) using 1
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]; simp [← Finset.sum_smul, ← Matrix.mul_apply, e, Matrix.one_apply]

theorem comp_cancel {z : Germ ι ι R} (u : IsUnit (jacobian z)) {x y : Germ σ ι R} (h : z.comp x = z.comp y) : x = y :=
  ext fun i => eq_of_deep fun _ => sub_mem_of_comp u (by rw [h]; simp) i

theorem exists_inverse {z : Germ ι ι R} (u : IsUnit (jacobian z)) : ∃ w : Germ ι ι R, z.comp w = .id ∧ w.comp z = .id := by
  obtain ⟨Q, e⟩ := u.exists_right_inv
  let step (x : Germ ι ι R) : Germ ι ι R := ⟨fun i => x i - ∑ k, Q i k • (x.pull (z k) - X k), by simp⟩
  let x n := step^[n] 0
  have s n i : x (n + 1) i - x n i = -∑ k, Q i k • ((x n).pull (z k) - X k) := by
    simp only [x, Function.iterate_succ_apply']; exact sub_sub_cancel_left ..
  have t {n} (h : ∀ k, (x n).pull (z k) - X k ∈ deep ι R (n + 1)) i : x (n + 1) i - x n i ∈ deep ι R (n + 1) :=
    s n i ▸ neg_mem (sum_mem fun k _ => Submodule.smul_of_tower_mem _ _ (h k))
  have a n : ∀ k, (x n).pull (z k) - X k ∈ deep ι R (n + 1) := by
    induction n with
    | zero => simp
    | succ n h =>
      intro k
      convert z.comp_sub_mem (t h) k using 1
      simp only [s, smul_neg, Finset.sum_neg_distrib, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]; simp [← Finset.sum_smul, ← Matrix.mul_apply, e, Matrix.one_apply]
  have c {m n} (l : m ≤ n) i : x n i - x m i ∈ deep ι R (m + 1) := by
    induction n, l using Nat.le_induction with
    | base => simp
    | succ n l h => simpa using add_mem (deep_anti (by omega) (t (a n) i)) h
  let w : Germ ι ι R := ⟨fun i d => coeff d (x d.degree i), fun i => rfl⟩
  have b n i : w i - x n i ∈ deep ι R (n + 1) := mem_deep.2 fun d l => by
    have := mem_deep.1 (c (Nat.le_of_lt_succ l) i) d (by simp)
    rw [map_sub, sub_eq_zero] at this ⊢; exact this.symm
  have r : z.comp w = .id := ext fun k => eq_of_deep fun n => deep_anti n.le_succ <| by
    simpa using add_mem (pull_sub_mem (b n) (mem_deep_one.2 (z.constantCoeff_apply k))) (a n k)
  exact ⟨w, r, comp_cancel u (by rw [← comp_assoc, r]; simp)⟩

def inv (z : Germ ι ι R) : Germ ι ι R := @Classical.epsilon _ ⟨0⟩ fun w => z.comp w = .id ∧ w.comp z = .id

theorem comp_inv {z : Germ ι ι R} (u : IsUnit (jacobian z)) : z.comp z.inv = .id := (Classical.epsilon_spec (exists_inverse u)).1
theorem inv_comp {z : Germ ι ι R} (u : IsUnit (jacobian z)) : z.inv.comp z = .id := (Classical.epsilon_spec (exists_inverse u)).2

theorem isUnit_inv {z : Germ ι ι R} (u : IsUnit (jacobian z)) : IsUnit (jacobian z.inv) :=
  .of_mul_eq_one (jacobian z) (by rw [← jacobian_comp, inv_comp u, jacobian_id])

theorem map_inv {z : Germ ι ι R} (u : IsUnit (jacobian z)) (j : R →+* S) : z.inv.map j = (z.map j).inv := by
  have v : IsUnit (jacobian (z.map j)) := u.map j.mapMatrix
  exact comp_cancel v (by rw [← map_comp, comp_inv u, comp_inv v, map_proj])

end Germ
end SteinbergForms.Abelian

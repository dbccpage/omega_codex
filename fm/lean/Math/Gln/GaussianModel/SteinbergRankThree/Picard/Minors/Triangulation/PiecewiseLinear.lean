import Gln.GaussianModel.SteinbergRankThree.Picard.Minors.Triangulation.Basic

noncomputable section

namespace SteinbergRankThree.Picard.Minors

open Half Vertex Function

variable [Datum] {ι ι' : Type} {α : Type*} {f g : Pt ι → ℝ} {F : α → Pt ι → ℝ} {S : Finset α} {x y z : Pt ι}

namespace IsPiecewiseLinear

protected theorem congr (h : IsPiecewiseLinear f) (e : ∀ z, f z = g z) : IsPiecewiseLinear g := funext e ▸ h

protected theorem const (c : ℚ) : IsPiecewiseLinear fun _ : Pt ι => c := by simpa using IsPiecewiseLinear.one.smul c

protected theorem zero : IsPiecewiseLinear fun _ : Pt ι => 0 := by simpa using IsPiecewiseLinear.const 0

protected theorem mul (h : IsPiecewiseLinear f) {c : ℝ} (r : ∃ q : ℚ, c = q) : IsPiecewiseLinear fun z => c * f z := let ⟨q, e⟩ := r; e ▸ h.smul q

protected theorem neg (h : IsPiecewiseLinear f) : IsPiecewiseLinear fun z => -f z := by simpa using h.smul (-1)

protected theorem sub (h : IsPiecewiseLinear f) (k : IsPiecewiseLinear g) : IsPiecewiseLinear fun z => f z - g z := h.add k.neg

protected theorem inf (h : IsPiecewiseLinear f) (k : IsPiecewiseLinear g) : IsPiecewiseLinear fun z => f z ⊓ g z := by simpa [max_neg_neg] using (h.neg.sup k.neg).neg

protected theorem abs (h : IsPiecewiseLinear f) : IsPiecewiseLinear fun z => |f z| := h.sup h.neg

protected theorem sum (h : ∀ a ∈ S, IsPiecewiseLinear (F a)) : IsPiecewiseLinear fun z => ∑ a ∈ S, F a z :=
  (Finset.sum_induction F IsPiecewiseLinear (fun _ _ => .add) .zero h).congr (by simp)

protected theorem sup' (n : S.Nonempty) (h : ∀ a ∈ S, IsPiecewiseLinear (F a)) : IsPiecewiseLinear fun z => S.sup' n (F · z) :=
  (Finset.sup'_induction (p := IsPiecewiseLinear) n F (fun _ h _ => h.sup) h).congr (by simp)

protected theorem inf' (n : S.Nonempty) (h : ∀ a ∈ S, IsPiecewiseLinear (F a)) : IsPiecewiseLinear fun z => S.inf' n (F · z) :=
  (Finset.inf'_induction (p := IsPiecewiseLinear) n F (fun _ h _ => h.inf) h).congr (by simp)

protected theorem subst (h : IsPiecewiseLinear f) (φ : Pt ι' → Pt ι) (k : ∀ i u, IsPiecewiseLinear (φ · i u)) : IsPiecewiseLinear fun z => f (φ z) := by
  induction h with
  | one => exact .one
  | coord => apply k
  | smul c _ h => exact h.smul c
  | add _ _ a b => exact a.add b
  | sup _ _ a b => exact a.sup b

protected theorem comp (h : IsPiecewiseLinear f) (e : ι → ι') : IsPiecewiseLinear fun z => f (z ∘ e) := h.subst _ fun _ _ => .coord ..

theorem comp_smul (h : IsPiecewiseLinear f) (γ : ι → Γ) : IsPiecewiseLinear fun z => f (γ • z) := h.subst _ fun _ _ => .coord ..

theorem exists_rat (h : IsPiecewiseLinear f) (z) : ∃ q : ℚ, f z = q := by
  induction h with
  | one => exact ⟨1, by simp⟩
  | coord => apply Pos.exists_rat
  | smul c _ h => obtain ⟨q, e⟩ := h; exact ⟨c * q, by simp [e]⟩
  | add _ _ a b => obtain ⟨p, a⟩ := a; obtain ⟨q, b⟩ := b; exact ⟨p + q, by simp [a, b]⟩
  | sup _ _ a b => obtain ⟨p, a⟩ := a; obtain ⟨q, b⟩ := b; exact ⟨p ⊔ q, by simp [a, b]⟩

end IsPiecewiseLinear

theorem affine_combination (h : f ∈ affines ι) {c : α → ℝ} {x : α → Pt ι} (e : ∀ i u, z i u = ∑ a ∈ S, c a * x a i u) : f z = ∑ a ∈ S, c a * f (x a) := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨i, b, -, rfl⟩ := h
    simp only [Pos.log, e, Finset.mul_sum, mul_finsum, mul_left_comm (c _)]
    exact finsum_sum_comm _ _ fun a _ => (x a i).finite.subset fun _ n => right_ne_zero_of_mul (right_ne_zero_of_mul n)
  | zero => simp
  | add _ _ _ _ a b => simp [a, b, mul_add, Finset.sum_add_distrib]
  | smul _ _ _ a => simp [a, Finset.mul_sum, mul_left_comm]

namespace Mesh

variable (M : Mesh ι)

theorem sum_cell (z) : ∑ x ∈ M.cell z, M.hat x z = 1 := by simpa [M.sum] using (M.finsum_cell z 1).symm

theorem linear_iff : M.Linear f ↔ ∀ z, f z = ∑ x ∈ M.cell z, M.hat x z * f x := by simp only [Linear, finsum_cell]

def meshLinearFunctions : Submodule ℝ (Pt ι → ℝ) where
  carrier := {f | M.Linear f}
  zero_mem' := by simp [Linear]
  add_mem' h k := M.linear_iff.2 fun z => by simp [mul_add, Finset.sum_add_distrib, ← M.linear_iff.1 h z, ← M.linear_iff.1 k z]
  smul_mem' c _ h z := by simp [mul_left_comm _ c, ← mul_finsum, ← h z]

@[simp] theorem mem_linears : f ∈ M.meshLinearFunctions ↔ M.Linear f := .rfl

open Classical in
theorem hat_vertex (h : M.hat y z ≠ 0) (x) : M.hat x y = if x = y then 1 else 0 := by
  obtain ⟨w, e⟩ := M.fills z (fun x => if x = y then 1 else 0) (fun _ => by dsimp; positivity) (by simpa)
    ((finsum_eq_single _ y (by simp)).trans (by simp))
  obtain rfl : w = y := by ext i u; rw [← M.coord w, finsum_eq_single _ y] <;> simp +contextual [e]
  simp [e, apply_ite]

namespace Linear

variable {M}

protected theorem congr (h : M.Linear f) (e : ∀ z, f z = g z) : M.Linear g := funext e ▸ h

protected theorem const (c : ℝ) : M.Linear fun _ => c := fun z => by rw [← finsum_mul, M.sum, one_mul]

protected theorem coord (i u) : M.Linear fun z => z i u := fun z => (M.coord z i u).symm

protected theorem affine (h : f ∈ affines ι) : M.Linear f := M.linear_iff.2 fun z => affine_combination h fun i u => M.linear_iff.1 (.coord i u) z

protected theorem hat (x) : M.Linear (M.hat x) := M.linear_iff.2 fun z => by
  classical
  rw [Finset.sum_congr rfl fun y m => by rw [M.hat_vertex (M.mem_cell.1 m)]]; simp +contextual

protected theorem add (h : M.Linear f) (k : M.Linear g) : M.Linear fun z => f z + g z := M.meshLinearFunctions.add_mem h k

protected theorem neg (h : M.Linear f) : M.Linear fun z => -f z := M.meshLinearFunctions.neg_mem h

protected theorem sub (h : M.Linear f) (k : M.Linear g) : M.Linear fun z => f z - g z := M.meshLinearFunctions.sub_mem h k

protected theorem mul (h : M.Linear f) (c : ℝ) : M.Linear fun z => c * f z := M.meshLinearFunctions.smul_mem c h

theorem mul_const (h : M.Linear f) (c : ℝ) : M.Linear fun z => f z * c := (h.mul c).congr fun _ => mul_comm ..

protected theorem sum (h : ∀ a ∈ S, M.Linear (F a)) : M.Linear fun z => ∑ a ∈ S, F a z := Linear.congr (M.meshLinearFunctions.sum_mem h) (by simp)

theorem of_local (h : ∀ z : Pt ι, ∃ g, M.Linear g ∧ ∀ x : Pt ι, (∀ i u, x i u ≠ 0 → z i u ≠ 0) → f x = g x) : M.Linear f := M.linear_iff.2 fun z => by
  obtain ⟨g, l, e⟩ := h z
  rw [e z (by simp), M.linear_iff.1 l]
  exact Finset.sum_congr rfl fun x m => by rw [e x fun _ _ n => (M.pos_of_hat (M.mem_cell.1 m) n).ne']

protected theorem finsum (h : ∀ a, M.Linear (F a)) (k : ∀ z, (support (F · z)).Finite) : M.Linear fun z => ∑ᶠ a, F a z := M.linear_iff.2 fun z => by
  simp only [mul_finsum]
  exact (finsum_congr fun a => M.linear_iff.1 (h a) z).trans (finsum_sum_comm _ _ fun x _ => (k x).subset fun _ => right_ne_zero_of_mul)

theorem eq_zero (h : M.Linear f) (p : ∀ x, 0 ≤ f x) (e : f z = 0) (n : M.hat x z ≠ 0) : f x = 0 :=
  eq_zero_of_ne_zero_of_mul_left_eq_zero n <|
    (Finset.sum_eq_zero_iff_of_nonneg fun x _ => mul_nonneg (M.nonneg x z) (p x)).1 (M.linear_iff.1 h z ▸ e) x (M.mem_cell.2 n)

theorem le_of_sup (h : M.Linear g) (k : M.Linear fun z => f z ⊔ g z) (l : f z ≤ g z) (n : M.hat x z ≠ 0) : f x ≤ g x := by
  simpa [sub_eq_zero] using (k.sub h).eq_zero (by simp) (by simp [l]) n

end Linear

end Mesh

end SteinbergRankThree.Picard.Minors

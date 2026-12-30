import Mathlib

noncomputable section
namespace GaussianFoundations.Points
variable {σ τ G G' : Type} [AddCommGroup G] [AddCommGroup G']

@[ext] structure Herm (σ : Type) where
  entry : σ → σ → GaussianInt
  star_eq (j l) : star (entry j l) = entry l j

namespace Herm
attribute [simp] star_eq

instance : CoeFun (Herm σ) fun _ => σ → σ → GaussianInt := ⟨entry⟩
instance instZero : Zero (Herm σ) := ⟨0, by simp⟩
instance instAdd : Add (Herm σ) := ⟨fun N N' => ⟨N.1 + N'.1, by simp⟩⟩
instance instNeg : Neg (Herm σ) := ⟨fun N => ⟨-N.1, by simp⟩⟩
instance instSub : Sub (Herm σ) := ⟨fun N N' => ⟨N.1 - N'.1, by simp⟩⟩
instance instSMulNat : SMul ℕ (Herm σ) := ⟨fun n N => ⟨n • N.1, by simp⟩⟩
instance instSMulInt : SMul ℤ (Herm σ) := ⟨fun n N => ⟨n • N.1, by simp⟩⟩
instance instAddCommGroup : AddCommGroup (Herm σ) :=
  Function.Injective.addCommGroup entry (fun _ _ => Herm.ext) rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl

def square (a : σ → GaussianInt) : Herm σ := ⟨fun j l => star (a j) * a l, by simp [mul_comm]⟩

open Classical in
def diag : (σ → ℤ) →+ Herm σ := .mk' (fun d => ⟨fun j l => if j = l then d j else 0, fun j l => by by_cases h : j = l <;> simp [h, eq_comm (a := l)]⟩)
  fun d e => Herm.ext <| funext₂ fun j l => by
    have q (N N' : Herm σ) : (N + N') j l = N j l + N' j l := rfl
    by_cases h : j = l <;> simp only [q] <;> simp [h]

instance instOne : One (Herm σ) := ⟨diag 1⟩

section
variable (N N' : Herm σ) (j l : σ)
@[simp] theorem zero_apply : (0 : Herm σ) j l = 0 := rfl
@[simp] theorem add_apply : (N + N') j l = N j l + N' j l := rfl
@[simp] theorem neg_apply : (-N) j l = -N j l := rfl
@[simp] theorem sub_apply : (N - N') j l = N j l - N' j l := rfl
@[simp] theorem nsmul_apply (n : ℕ) : (n • N) j l = n * N j l := nsmul_eq_mul n (N j l)
@[simp] theorem zsmul_apply (n : ℤ) : (n • N) j l = n * N j l := zsmul_eq_mul (N j l) n
@[simp] theorem sq_apply (a : σ → GaussianInt) : square a j l = star (a j) * a l := rfl
@[simp] theorem diag_apply [DecidableEq σ] (d : σ → ℤ) : diag d j l = if j = l then (d j : GaussianInt) else 0 := by simp [diag]
@[simp] theorem one_apply [DecidableEq σ] : (1 : Herm σ) j l = if j = l then 1 else 0 := (diag_apply j l 1).trans (by simp)
@[simp] theorem sum_apply {α : Type*} (s : Finset α) (N : α → Herm σ) : (∑ a ∈ s, N a) j l = ∑ a ∈ s, N a j l :=
  map_sum (AddMonoidHom.mk' (fun N : Herm σ => N j l) fun _ _ => rfl) N s
end

theorem ext' {N N' : Herm σ} (h : ∀ j l, N j l = N' j l) : N = N' := Herm.ext (funext₂ h)
@[simp] theorem sq_zero : square (0 : σ → GaussianInt) = 0 := ext' (by simp)
@[simp] theorem sq_neg (a : σ → GaussianInt) : square (-a) = square a := ext' (by simp)
theorem sq_smul (c : GaussianInt) (a : σ → GaussianInt) : square (c • a) = c.norm • square a := ext' fun j l => by simp [Zsqrtd.norm_eq_mul_conj]; ring
theorem sq_add_sq (a b : σ → GaussianInt) : square (a + b) + square (a - b) = 2 • square a + 2 • square b := ext' fun j l => by simp; ring

theorem diag_eq [Fintype σ] [DecidableEq σ] (d : σ → ℤ) : diag d = ∑ j, d j • square (Pi.single j 1) := ext' fun j l => by
  simp [Pi.single_apply, apply_ite star]; split <;> simp [*]
theorem one_eq [Fintype σ] [DecidableEq σ] : (1 : Herm σ) = ∑ j, square (Pi.single j 1) := (diag_eq 1).trans (by simp)

def pull [Finite τ] (A : τ → σ → GaussianInt) : Herm τ →+ Herm σ :=
  have := Fintype.ofFinite τ
  .mk' (fun N => ⟨fun j l => ∑ᶠ (a) (b), star (A a j) * N a b * A b l, fun j l => by
    simp only [finsum_eq_sum_of_fintype, star_sum]; rw [Finset.sum_comm]; congr! 2; simp; ring⟩)
    fun N N' => ext' fun j l => by simp [finsum_eq_sum_of_fintype, mul_add, add_mul, Finset.sum_add_distrib]

theorem pull_apply [Fintype τ] (A : τ → σ → GaussianInt) (N j l) : pull A N j l = ∑ a, ∑ b, star (A a j) * N a b * A b l := by
  simp [pull, finsum_eq_sum_of_fintype]

theorem pull_sq [Fintype τ] (A : τ → σ → GaussianInt) (a) : pull A (square a) = square (∑ b, a b • A b) := ext' fun j l => by
  simp only [pull_apply, sq_apply, Finset.sum_apply, star_sum, Finset.sum_mul_sum]; congr! 2; simp; ring

open Classical in
def push [Finite τ] (e : τ → σ) : Herm τ →+ Herm σ := pull fun a => Pi.single (e a) 1

theorem push_eq [Finite τ] [DecidableEq σ] (e : τ → σ) : push e = pull fun a => Pi.single (e a) 1 := by rw [push]; congr!
theorem push_apply [Finite τ] {e : τ → σ} (h : e.Injective) (N j l) : push e N (e j) (e l) = N j l := by
  classical
  have := Fintype.ofFinite τ
  simp [push_eq, pull_apply, Pi.single_apply, apply_ite star, h.eq_iff]
theorem push_apply_eq_zero [Finite τ] {e : τ → σ} {j l} (h : j ∉ Set.range e ∨ l ∉ Set.range e) (N) : push e N j l = 0 := by
  classical
  have := Fintype.ofFinite τ
  obtain h | h := h <;> simp only [Set.mem_range, not_exists] at h <;> simp [push_eq, pull_apply, h]

inductive Effective : Herm σ → Prop
  | zero : Effective 0
  | add_sq {N} (a) : Effective N → Effective (N + square a)

namespace Effective
variable {N N' : Herm σ}
attribute [simp] zero

@[simp] protected theorem square (a : σ → GaussianInt) : Effective (square a) := by simpa using zero.add_sq a
protected theorem add (h : Effective N) (h' : Effective N') : Effective (N + N') := by
  induction h' with
  | zero => simpa
  | add_sq a _ h => rw [← add_assoc]; exact h.add_sq a
protected theorem sum {α : Type*} {s : Finset α} {N : α → Herm σ} (h : ∀ a ∈ s, Effective (N a)) : Effective (∑ a ∈ s, N a) :=
  Finset.sum_induction _ _ (fun _ _ => .add) .zero h
protected theorem nsmul (h : Effective N) (n : ℕ) : Effective (n • N) := by simpa using Effective.sum (s := .range n) fun _ _ => h
protected theorem pull [Finite σ] (h : Effective N) (A : σ → τ → GaussianInt) : Effective (pull A N) := by
  have := Fintype.ofFinite σ
  induction h with
  | zero => simp
  | add_sq a _ h => rw [map_add, pull_sq]; exact h.add_sq _
@[simp] protected theorem one [Finite σ] : Effective (1 : Herm σ) := by
  classical
  have := Fintype.ofFinite σ
  rw [one_eq]; exact .sum (by simp)
theorem exists_sum (h : Effective N) : ∃ (n : ℕ) (a : Fin n → σ → GaussianInt), N = ∑ l, square (a l) := by
  induction h with
  | zero => exact ⟨0, 0, by simp⟩
  | add_sq a _ h => obtain ⟨n, b, rfl⟩ := h; exact ⟨n + 1, Fin.cons a b, by simp [Fin.sum_univ_succ, add_comm]⟩

end Effective

section
variable [DecidableEq σ] (j l : σ) (c : GaussianInt)

def cell : Herm σ := square (Pi.single j 1 + Pi.single l c) - square (Pi.single j 1) - square (Pi.single l c)

theorem cell_apply (a b) : cell j l c a b = (if a = j then if b = l then c else 0 else 0) + if b = j then if a = l then star c else 0 else 0 := by
  simp only [cell, sub_apply, sq_apply, Pi.add_apply, Pi.single_apply]; split_ifs <;> simp <;> ring

theorem cell_swap : cell l j (star c) = cell j l c := ext' fun a b => by simp only [cell_apply, star_star]; split_ifs <;> ring

theorem cell_eq : cell j l c = c.re • cell j l 1 + c.im • cell j l ⟨0, 1⟩ := ext' fun a b => by
  simp only [cell_apply, add_apply, zsmul_apply]; split_ifs <;> ext <;> simp [mul_two]

theorem sum_cell [Fintype σ] (c : σ → σ → GaussianInt) (a b) : (∑ j, ∑ l, cell j l (c j l)) a b = c a b + star (c b a) := by
  simp [cell_apply, Finset.sum_add_distrib]

end

variable [Finite σ]

theorem exists_cells {σ : Type} [Fintype σ] [DecidableEq σ] (N : Herm σ) :
    ∃ c : σ → σ → GaussianInt, (∀ j l, c j l = N j l ∨ c j l = 0) ∧ N = diag (fun j => (N j j).re) + ∑ j, ∑ l, cell j l (c j l) := by
  obtain ⟨_, -⟩ := exists_wellFoundedLT σ
  refine ⟨fun j l => if j < l then N j l else 0, fun _ _ => ite_eq_or_eq .., ext' fun a b => ?_⟩
  rw [add_apply, sum_cell, diag_apply]
  obtain h | rfl | h := lt_trichotomy a b
  · simp [h, h.ne, h.not_gt]
  · have := congrArg Zsqrtd.im (N.star_eq a a)
    rw [Zsqrtd.im_star] at this
    ext <;> simp; omega
  · simp [h, h.ne', h.not_gt]

@[elab_as_elim] theorem induction {p : Herm σ → Prop} (zero : p 0) (add : ∀ N a, p N → p (N + square a)) (sub : ∀ N a, p N → p (N - square a)) (N) : p N := by
  classical
  have := Fintype.ofFinite σ
  obtain ⟨c, -, e⟩ := N.exists_cells
  have s (a) : square a ∈ AddSubgroup.closure (.range (square (σ := σ))) := AddSubgroup.subset_closure ⟨a, rfl⟩
  have m : N ∈ AddSubgroup.closure (.range square) := by
    rw [e, diag_eq]
    exact add_mem (sum_mem fun _ _ => zsmul_mem (s _) _) (sum_mem fun _ _ => sum_mem fun _ _ => sub_mem (sub_mem (s _) (s _)) (s _))
  clear e
  induction m using AddSubgroup.closure_induction_right with
  | zero => exact zero
  | add_right _ _ _ m h => obtain ⟨a, rfl⟩ := m; exact add _ _ h
  | add_neg_cancel _ _ _ m h => obtain ⟨a, rfl⟩ := m; exact sub_eq_add_neg (G := Herm σ) .. ▸ sub _ _ h

theorem hom_ext {f g : Herm σ →+ G} (h : ∀ a, f (square a) = g (square a)) : f = g := by
  refine AddMonoidHom.ext fun N => ?_
  induction N using induction <;> simp [*]

theorem exists_sq_le (a : σ → GaussianInt) : ∃ n : ℕ, Effective (n • 1 - square a) := by
  classical
  have := Fintype.ofFinite σ
  induction a using Pi.single_induction with
  | zero => exact ⟨0, by simp⟩
  | add a b h h' =>
    obtain ⟨⟨m, h⟩, n, h'⟩ := And.intro h h'
    refine ⟨2 * (m + n), ?_⟩
    convert ((h.add h').nsmul 2).add_sq (a - b) using 1
    linear_combination (norm := module) -sq_add_sq a b
  | single j c =>
    refine ⟨c.norm.toNat, ?_⟩
    convert Effective.sum (s := Finset.univ.erase j) fun l _ => Effective.square (Pi.single l c) using 1
    rw [Finset.sum_erase_eq_sub (by simp), ← natCast_zsmul, Int.toNat_of_nonneg c.norm_nonneg, one_eq, Finset.smul_sum]
    simp [← sq_smul, ← Pi.single_smul]

theorem eventually_effective (N : Herm σ) : ∀ᶠ n : ℕ in Filter.atTop, Effective (n • 1 + N) := by
  obtain ⟨m, h⟩ : ∃ m : ℕ, Effective (m • 1 + N) := by
    induction N using induction with
    | zero => exact ⟨0, by simp⟩
    | add N a h => exact h.imp fun m h => add_assoc (G := Herm σ) .. ▸ h.add_sq a
    | sub N a h =>
      obtain ⟨⟨m, h⟩, n, h'⟩ := And.intro h (exists_sq_le a)
      exact ⟨m + n, by convert h.add h' using 1; module⟩
  filter_upwards [Filter.eventually_ge_atTop m] with n l
  obtain ⟨n, rfl⟩ := exists_add_of_le l
  convert h.add (Effective.one.nsmul n) using 1; module

variable (σ) in
theorem exists_effective : ∃ C : ℕ, ∀ (N : Herm σ) (r : ℕ), (∀ j l, ‖(N j l : ℂ)‖ ≤ r) → ∀ n ≥ r * C, Effective (n • 1 + N) := by
  classical
  have := Fintype.ofFinite σ
  have key (B : Herm σ) : ∃ C : ℕ, ∀ (r : ℕ) (z : ℤ), |(z : ℝ)| ≤ r → Effective ((r * C) • 1 + z • B) := by
    obtain ⟨C, h, h'⟩ := ((eventually_effective B).and (eventually_effective (-B))).exists
    refine ⟨C, fun r z l => ?_⟩
    obtain ⟨m, rfl | rfl⟩ := z.eq_nat_or_neg <;> obtain ⟨s, rfl⟩ := exists_add_of_le (show m ≤ r by simpa using l)
    · convert (h.nsmul m).add (Effective.one.nsmul (s * C)) using 1; module
    · convert (h'.nsmul m).add (Effective.one.nsmul (s * C)) using 1; module
  choose C key using key
  refine ⟨∑ j, C (square (Pi.single j 1)) + ∑ j, ∑ l, (C (cell j l 1) + C (cell j l ⟨0, 1⟩)), fun N r b n l => ?_⟩
  obtain ⟨s, rfl⟩ := exists_add_of_le l
  obtain ⟨c, z, e⟩ := N.exists_cells
  have b' (j l) : ‖(c j l : ℂ)‖ ≤ r := by obtain z | z := z j l <;> simp [z, b]
  have d := Effective.sum (s := .univ) fun j _ => key (square (Pi.single j 1)) r (N j j).re (by simpa using (Complex.abs_re_le_norm _).trans (b j j))
  have o := Effective.sum (s := .univ) fun j _ => Effective.sum (s := .univ) fun l _ =>
    (key (cell j l 1) r (c j l).re (by simpa using (Complex.abs_re_le_norm _).trans (b' j l))).add
      (key (cell j l ⟨0, 1⟩) r (c j l).im (by simpa using (Complex.abs_im_le_norm _).trans (b' j l)))
  convert (d.add o).add (Effective.one.nsmul s) using 1
  conv_lhs => rw [e]
  simp only [diag_eq, cell_eq _ _ (c _ _), Finset.sum_add_distrib, mul_add, Finset.mul_sum, add_smul, Finset.sum_smul]; abel

theorem exists_matrix {σ : Type} [Fintype σ] (d : Herm σ →+ ℝ) :
    ∃ H : Matrix σ σ ℂ, H.IsHermitian ∧ ∀ N, (d N : ℂ) = ∑ j, ∑ l, (N j l : ℂ) * H j l := by
  classical
  let H (j l : σ) : ℂ := ⟨d (cell j l 1) / 2, -d (cell j l ⟨0, 1⟩) / 2⟩
  have e (j l c) : d (cell j l c) = c.re * d (cell j l 1) + c.im * d (cell j l ⟨0, 1⟩) := by rw [cell_eq]; simp
  have s (j l) : star (H l j) = H j l := by
    simp only [H, ← cell_swap l j 1, ← cell_swap l j ⟨0, 1⟩, e j l (star _)]; simp [Complex.ext_iff, neg_div]
  refine ⟨.of H, Matrix.ext s, fun N => ?_⟩
  have t : N + N = ∑ j, ∑ l, cell j l (N j l) := ext' fun a b => by rw [sum_cell]; simp
  have c (j l) : (d (cell j l (N j l)) : ℂ) = N j l * H j l + N l j * H l j := by
    rw [e, ← s l j, ← N.star_eq j l, GaussianInt.toComplex_star]; apply Complex.ext <;> simp [H] <;> ring
  have := congrArg (fun N => (d N : ℂ)) t
  simp only [map_add, map_sum, Complex.ofReal_sum, Complex.ofReal_add, c, Finset.sum_add_distrib] at this
  rw [Finset.sum_comm (f := fun j l => (N l j : ℂ) * H l j)] at this
  simp only [Matrix.of_apply]; linear_combination this / 2

theorem exists_lift {G : Type*} [AddCommGroup G] (q : (σ → GaussianInt) → G) (cube : ∀ a b c, q (a + b) + q (a + c) + q (b + c) = q a + q b + q c + q (a + b + c))
    (turn : ∀ a, q ((⟨0, 1⟩ : GaussianInt) • a) = q a) (two : ∀ a, q (a + (⟨0, 1⟩ : GaussianInt) • a) = q a + q a) :
    ∃ f : Herm σ →+ G, ∀ a, f (square a) = q a := by
  have := Fintype.ofFinite σ
  obtain ⟨_, -⟩ := exists_wellFoundedLT σ
  obtain ⟨B, e⟩ : ∃ B : _ → _ →+ G, ∀ a b, B a b = q (a + b) - q a - q b :=
    ⟨fun a => .mk' (fun b => q (a + b) - q a - q b) fun b c => by rw [← add_assoc]; linear_combination (norm := module) -cube a b c, fun _ _ => rfl⟩
  have comm (a b) : B a b = B b a := by rw [e, e, add_comm, sub_right_comm]
  have zero : q 0 = 0 := by simpa using e 0 0
  have split (c : GaussianInt) (a : σ → GaussianInt) : c • a = c.re • a + c.im • (⟨0, 1⟩ : GaussianInt) • a := by ext <;> simp
  have ii (a : σ → GaussianInt) : (⟨0, 1⟩ : GaussianInt) • (⟨0, 1⟩ : GaussianInt) • a = -a := by ext <;> simp
  generalize (⟨0, 1⟩ : GaussianInt) = i at *
  have self (a) : B a a = 2 • q a := by
    have h := e a (-a)
    rw [map_neg, add_neg_cancel, zero, ← ii, turn, turn] at h; linear_combination (norm := module) -h
  have adj (c : GaussianInt) (a b) : B (c • a) b = B a (star c • b) := by
    have h : B (i • b) (i • i • a) = B b (i • a) := by simp only [e, ← smul_add, turn]
    rw [ii, map_neg, comm] at h
    rw [comm, split c, split (star c)]; simp only [map_add, map_zsmul, ← h, comm b a]; simp
  have norm (c : GaussianInt) (a) : q (c • a) = (star c * c).re • q a := by
    have z (n : ℤ) (a) : q (n • a) = (n * n) • q a := by
      have h (n : ℤ) : q ((n + 1) • a) = q (n • a) + (2 * n + 1) • q a := by
        have h := e a (n • a)
        rw [map_zsmul, self] at h
        rw [add_smul, one_smul, add_comm]; linear_combination (norm := module) -h
      induction n with
      | zero => simp [zero]
      | succ n ih => rw [h, ih]; module
      | pred n ih => have := h (-n - 1); rw [sub_add_cancel] at this; linear_combination (norm := module) ih - this
    have o : B (i • a) a = 0 := by rw [comm, e, two, turn]; abel
    have h := e (c.re • a) (c.im • i • a)
    rw [map_zsmul, comm, map_zsmul, o, ← split, z, z, turn] at h
    simp only [Zsqrtd.re_mul, Zsqrtd.re_star, Zsqrtd.im_star]; linear_combination (norm := module) -h
  have sum (v : σ → σ → GaussianInt) (s : Finset σ) : q (∑ j ∈ s, v j) = ∑ j ∈ s, (q (v j) + ∑ l ∈ s with l < j, B (v j) (v l)) := by
    induction s using Finset.induction_on_max with
    | empty => simpa
    | insert j s lt ih =>
      have n : j ∉ s := fun m => (lt j m).false
      have h := e (v j) (∑ j ∈ s, v j)
      rw [map_sum] at h
      rw [Finset.sum_insert n, Finset.sum_insert n, Finset.sum_congr rfl (g := fun j => q (v j) + ∑ l ∈ s with l < j, B (v j) (v l)) (s₁ := s)
        fun l m => by simp [Finset.filter_insert, (lt l m).not_gt], ← ih]
      simp only [Finset.filter_insert, lt_irrefl, ite_false, Finset.filter_true_of_mem lt, h]; abel
  refine ⟨.mk' (fun N => ∑ j, ((N j j).re • q (Pi.single j 1) + ∑ l with l < j, B (Pi.single j 1) (N j l • Pi.single l 1))) fun N N' => ?_, fun a => ?_⟩
  · simp only [add_apply, Zsqrtd.re_add, add_smul, map_add, Finset.sum_add_distrib]; abel
  · have h := sum (fun j => a j • Pi.single j 1) .univ
    rw [show ∑ j, a j • Pi.single j 1 = a by ext1; simp [Pi.single_apply]] at h
    simp only [h, AddMonoidHom.mk'_apply, sq_apply, norm, adj, mul_smul]

end Herm
end GaussianFoundations.Points

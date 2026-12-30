import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Complex.TaylorSeries

noncomputable section
namespace SteinbergForms.Abelian
open MvPowerSeries Filter Topology
open scoped ComplexOrder ComplexConjugate Real
set_option linter.unusedSectionVars false

variable {ι : Type} [Fintype ι] {F G : MvPowerSeries ι ℂ} {n : ℕ} {r t : ℝ}

namespace Majorant

def low (n : ℕ) : Finset (ι →₀ ℕ) := (Finsupp.finite_of_degree_le n).toFinset

@[simp] theorem mem_low {d : ι →₀ ℕ} : d ∈ low n ↔ d.degree ≤ n := by simp [low]

def size (n : ℕ) (r : ℝ) (F : MvPowerSeries ι ℂ) : ℝ := ∑ d ∈ low n, ‖coeff d F‖ * r ^ d.degree

theorem size_nonneg (p : 0 ≤ r) : 0 ≤ size n r F := by unfold size; positivity

theorem size_add (p : 0 ≤ r) : size n r (F + G) ≤ size n r F + size n r G := by
  simp only [size, ← Finset.sum_add_distrib, ← add_mul, map_add]; gcongr; exact norm_add_le ..

theorem size_mul (p : 0 ≤ r) : size n r (F * G) ≤ size n r F * size n r G := by
  classical
  simp only [size]; rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine (Finset.sum_le_sum fun d m => ?_).trans (Finset.sum_fiberwise_le_sum_of_sum_fiber_nonneg (g := fun x => x.1 + x.2) fun _ _ => by positivity)
  rw [coeff_mul]; grw [norm_sum_le]; rw [Finset.sum_mul]
  refine (Finset.sum_congr ?_ fun x k => ?_).le
  · ext x; simp; rintro rfl; simp at m; omega
  · rw [← (Finset.mem_filter.1 k).2, map_add, norm_mul]; ring

theorem size_le (p : 0 ≤ r) (q : 0 ≤ t) (l : t ≤ 1) (m : ℕ) : size n (t * r) F ≤ size m (t * r) F + t ^ (m + 1) * size n r F := by
  rw [size, ← Finset.sum_filter_add_sum_filter_not _ (·.degree ≤ m), size, size, Finset.mul_sum]
  refine add_le_add (Finset.sum_le_sum_of_subset_of_nonneg (fun d => by simp) fun _ _ _ => by positivity)
    ((Finset.sum_le_sum fun d k => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) fun _ _ _ => by positivity))
  rw [mul_pow, mul_left_comm]; exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one q l (not_le.1 (Finset.mem_filter.1 k).2)) (by positivity)

variable {α : Type*} [Fintype α] {F : α → MvPowerSeries ι ℂ}

theorem exists_bound (m : G ∈ Algebra.adjoin ℂ (Set.range F)) (b : ℝ) : ∃ c, ∀ n r, 0 ≤ r → ∑ i, size n r (F i) ≤ b → size n r G ≤ c := by
  classical
  induction m using Algebra.adjoin_induction with
  | mem G m => obtain ⟨i, rfl⟩ := m; exact ⟨b, fun n r p => (Finset.single_le_sum (f := (size n r <| F ·)) (fun _ _ => size_nonneg p) (Finset.mem_univ i)).trans⟩
  | algebraMap c => exact ⟨‖c‖, by simp [size, MvPowerSeries.algebraMap_apply, coeff_C, apply_ite]⟩
  | add _ _ _ _ u v => obtain ⟨c, u⟩ := u; obtain ⟨d, v⟩ := v; exact ⟨c + d, fun n r p l => (size_add p).trans (add_le_add (u n r p l) (v n r p l))⟩
  | mul _ _ _ _ u v =>
    obtain ⟨c, u⟩ := u; obtain ⟨d, v⟩ := v
    exact ⟨c * d, fun n r p l => (size_mul p).trans (mul_le_mul (u n r p l) (v n r p l) (size_nonneg p) ((size_nonneg p).trans (u n r p l)))⟩

theorem summable (h : ∀ i, ∃ G ∈ Algebra.adjoin ℂ (Set.range F), ∀ d, coeff d G = 2 ^ d.degree * coeff d (F i)) (i) (z : ι → ℂ) :
    Summable fun d : ι →₀ ℕ => coeff d (F i) * ∏ i, z i ^ d i := by
  choose G m e using h
  let s (n r) := ∑ i, size n r (F i)
  have mono {n r t} (p : 0 ≤ r) (l : r ≤ t) : s n r ≤ s n t := by simp only [s, size]; gcongr
  have cut {n r t} (p : 0 ≤ r) (q : 0 ≤ t) (l : t ≤ 1) (m) : s n (t * r) ≤ s m (t * r) + t ^ (m + 1) * s n r := by
    simp only [s, Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun _ _ => size_le p q l m
  have step (j : ℕ) (b) : ∃ c, ∀ n r, 0 ≤ r → s n r ≤ b → s n (2 ^ j * r) ≤ c := by
    induction j with
    | zero => exact ⟨b, by simp⟩
    | succ j ih =>
      obtain ⟨c, u⟩ := ih
      choose d v using fun i => exists_bound (m i) c
      refine ⟨∑ i, d i, fun n r p l => Finset.sum_le_sum fun i _ => (v i n _ (by positivity) (u n r p l)).trans_eq' (Finset.sum_congr rfl fun d _ => ?_)⟩
      simp [e, pow_succ, mul_pow]; ring
  have small (n) : ∀ᶠ j : ℕ in atTop, s n (2⁻¹ ^ j) ≤ s 0 1 + 1 := by
    filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually_ge_atTop (s n 1)] with j l
    have p : (0 : ℝ) ≤ 2⁻¹ ^ j := by positivity
    have q : (2⁻¹ : ℝ) ^ j ≤ 1 := pow_le_one₀ (by simp) (by norm_num)
    have := cut (n := n) zero_le_one p q 0
    rw [mul_one, zero_add, pow_one] at this
    exact this.trans (add_le_add (mono p q) (by rwa [inv_pow, inv_mul_le_one₀ (by positivity)]))
  obtain ⟨c, u⟩ := step 2 (s 0 1 + 2)
  obtain ⟨m, l⟩ := pow_unbounded_of_one_lt c one_lt_two
  obtain ⟨j, v⟩ := eventually_atTop.1 (small m)
  have near (n) : s n (2⁻¹ ^ j) ≤ s 0 1 + 2 := by
    obtain ⟨k, a, b⟩ := ((small n).and (eventually_ge_atTop j)).exists
    refine Nat.decreasingInduction' (P := fun j => s n (2⁻¹ ^ j) ≤ s 0 1 + 2) (fun k _ b ih => ?_) b (by linarith)
    have x := cut (n := n) (t := 2⁻¹) (r := 2 ^ 2 * 2⁻¹ ^ (k + 1)) (by positivity) (by simp) (by norm_num) m
    grw [u n _ (by positivity) ih, l] at x
    rw [show (2⁻¹ : ℝ) * (2 ^ 2 * 2⁻¹ ^ (k + 1)) = 2⁻¹ ^ k by ring, show (2⁻¹ : ℝ) ^ (m + 1) * 2 ^ m = 2⁻¹ by simp [pow_succ']] at x
    linarith [v k b]
  obtain ⟨k, l⟩ := pow_unbounded_of_one_lt ‖z‖ one_lt_two
  obtain ⟨c, u⟩ := step (k + j) (s 0 1 + 2)
  refine .of_norm (summable_of_sum_le (c := c) (fun _ => norm_nonneg _) fun t => le_trans ?_ ((mono (norm_nonneg z) (by simpa [pow_add] using l.le)).trans
    (u (t.sup (·.degree)) _ (by positivity) (near _))))
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => size_nonneg (norm_nonneg z)) (Finset.mem_univ i))
  refine (Finset.sum_le_sum fun d _ => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg (fun d m => mem_low.2 (Finset.le_sup m)) fun _ _ _ => by positivity)
  rw [norm_mul, norm_prod, Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum]; simp only [norm_pow]; gcongr; exact norm_le_pi_norm ..

end Majorant

theorem HasTaylor.coeff_double {f : (ι → ℂ) → ℂ} (a : HasTaylor f F) (b : HasTaylor (fun z => f (2 • z)) G) (d) : coeff d G = 2 ^ d.degree * coeff d F := by
  have : HasTaylor (fun z => f (2 • z)) fun d => 2 ^ d.degree * coeff d F := fun z => by
    convert a (2 • z) using 2 with d
    change 2 ^ d.degree * coeff d F * _ = _
    simp [mul_pow, Finset.prod_mul_distrib, Finsupp.degree_eq_sum, Finset.prod_pow_eq_pow_sum]; ring
  rw [← b.taylor_eq, this.taylor_eq]; rfl

end SteinbergForms.Abelian

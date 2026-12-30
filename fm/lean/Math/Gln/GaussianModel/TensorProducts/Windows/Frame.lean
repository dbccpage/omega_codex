import Gln.GaussianModel.TensorProducts.Windows.Dual

noncomputable section
namespace GaussianTensorProducts.Window
open Grand Grand.𝔸 Finset Filter Topology FormsAsCovers.Boundary
open FormsAsCovers.Boundary.Bars (slack)
open scoped RealInnerProductSpace Matrix

variable {n j r : ℕ} {δ ε R : ℝ} {v l : Fin n → Euc (Fin n)} {a : Fin n → ℝ} {w : Euc (Fin n)} {k : Fin n}

variable (n) in
def skew : ℝ := 3 * (4 * (n + 1)) ^ n

theorem skew_pos : 0 < skew n := by unfold skew; positivity

variable (n) in
structure Small (δ ε : ℝ) : Prop where
  δ_pos : 0 < δ
  δ_lt : δ < slack n
  δ_solve : solver (Fin n)ᵒᵈ * δ < 1 / 5
  δ_det : ∀ A : (Fin n)ᵒᵈ → (Fin n)ᵒᵈ → ℝ, (∀ i, Row δ i (A i)) → |(Matrix.of A).det - 1| < 1 / 64
  δ_reduce : ∀ {l : Fin n → Euc (Fin n)} {s : Fin n → Prop} {X : Set (Euc (Fin n))}, X.Nonempty → (∀ k, s k → CoRow δ k (l k)) →
    (∀ k, s k → ∀ ξ ∈ X, ∀ m : ℤ, ξ - m • l k ∈ X) → ∃ ξ ∈ X, ∀ k, s k → |ξ k| ≤ 3 / 5
  nonneg : 0 ≤ ε
  lt : ε < slack n
  solve : solver (Fin n) * (2 * n + 2) * ε < δ / 2
  skew : (n + 1) ^ 2 * skew n * ε < 1 / 20
  det : ∀ A : Fin n → Fin n → ℝ, (∀ i, Row ε i (A i)) → |(Matrix.of A).det - 1| < 1 / 64
  reduce : ∀ {l : Fin n → Euc (Fin n)} {s : Fin n → Prop} {X : Set (Euc (Fin n))}, X.Nonempty → (∀ k, s k → Row ε k (l k)) →
    (∀ k, s k → ∀ ξ ∈ X, ∀ m : ℤ, ξ - m • l k ∈ X) → ∃ ξ ∈ X, ∀ k, s k → |ξ k| ≤ 3 / 5

theorem Row.near {i : Fin n} (h : Row ε k a) (l : k ≤ i) : |a i - if i = k then 1 else 0| ≤ ε := by
  split_ifs with e
  exacts [e ▸ h.diag, (sub_zero (a i)).symm ▸ h.high (l.lt_of_ne' e)]

theorem eventually_mul_lt (C : ℝ) (p : 0 < R) : ∀ᶠ ε in 𝓝 0, C * ε < R := ((continuous_const_mul C).tendsto' 0 0 (mul_zero C)).eventually_lt_const p

variable (n) in
theorem exists_small : ∃ δ, ∀ᶠ ε in 𝓝 0, 0 ≤ ε → Small n δ ε := by
  have s := eventually_lt_nhds (Bars.slack_pos n)
  obtain ⟨δ, p, a, b, c, d⟩ := (s.and ((eventually_mul_lt (solver (Fin n)ᵒᵈ) (R := 1 / 5) (by simp)).and
    ((eventually_det (Fin n)ᵒᵈ (δ := 1 / 64) (by simp)).and (eventually_reduce n id)))).exists_gt
  refine ⟨δ, ?_⟩
  filter_upwards [s, eventually_mul_lt (solver (Fin n) * (2 * n + 2)) (half_pos p), eventually_mul_lt ((n + 1) ^ 2 * skew n) (R := 1 / 20) (by simp),
    eventually_det (Fin n) (δ := 1 / 64) (by simp), eventually_reduce n Fin.rev] with ε e f g h i z
  exact ⟨p, a, b, c, fun ne row => d ne fun k m i => ⟨(row k m).le (OrderDual.toDual i), (row k m).near⟩, z, e, f, g, h,
    fun ne row => i ne fun k m i => ⟨(row k m).le i, fun l => (row k m).near (Fin.rev_le_rev.1 l)⟩⟩

theorem sum_smul_apply : (∑ i, a i • v i) k = ∑ i, a i * v i k := by simp

theorem inner_comb : ⟪w, ∑ i, a i • v i⟫ = ∑ i, a i * ⟪w, v i⟫ := by simp only [inner_sum, real_inner_smul_right]

theorem abs_sum_le (h : ∀ i, |a i| ≤ R) : |∑ i, a i| ≤ n * R := (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun i _ => h i).trans (by simp))

theorem norm_le_of_abs (h : ∀ i, |w i| ≤ R) : ‖w‖ ≤ n * R := (Test.norm_le_sum_abs w).trans ((sum_le_sum fun i _ => h i).trans (by simp))

theorem abs_le_norm (w : Euc (Fin n)) (i) : |w i| ≤ ‖w‖ := PiLp.norm_apply_le w i

def Rows (ε : ℝ) (j : ℕ) (v : Fin n → Euc (Fin n)) : Prop := ∀ i : Fin n, i < j → Row ε i (v i)

namespace Rows
variable (h : Rows ε j v) (s : Small n δ ε)

def flag : Bars.Flag n j where
  t i := vec (v i) fun k => if k = i then 1 else 0
  int _ := mem_lattice_one.2 fun k => by change ite _ _ _ ∈ _; split <;> simp
  abs_le l := (h _ l).le
  high l k := ((h _ l).near k).trans (by linarith [s.lt, s.nonneg])
  residue := by simp

theorem sum_eq (z : ∀ i : Fin n, j ≤ i → a i = 0) (k) : ∑ i, a i * (h.flag s).mat i k = (∑ i, a i • v i) k :=
  (sum_congr rfl fun i _ => by by_cases! l : i.1 < j; exacts [by simp [Bars.Flag.mat, l, flag], by simp [z i l]]).trans sum_smul_apply.symm

include h s

theorem coef_le (z : ∀ i : Fin n, j ≤ i → a i = 0) (b : ∀ k, |(∑ i, a i • v i) k| ≤ R) (i) : |a i| ≤ skew n * R :=
  (h.flag s).coef_le (fun k => h.sum_eq s z k ▸ b k) i

theorem near (z : ∀ i : Fin n, j ≤ i → a i = 0) (top : ∀ i > k, a i = 0) (b : ∀ i, |a i| ≤ R) : |(∑ i, a i • v i) k - a k| ≤ n * (R * ε) := by
  rw [show (∑ i, a i • v i) k - a k = ∑ i, a i * (v i k - if k = i then 1 else 0) by simp [mul_sub]]
  refine abs_sum_le fun i => ?_
  have p := (abs_nonneg _).trans (b i)
  by_cases e : a i = 0
  · simpa [e] using mul_nonneg p s.nonneg
  rw [abs_mul]
  exact mul_le_mul (b i) ((h i (not_le.1 (mt (z i) e))).near (not_lt.1 (mt (top i) e))) (abs_nonneg _) p

theorem near' (z : ∀ i : Fin n, j ≤ i → a i = 0) (top : ∀ i > k, a i = 0) (b : ∀ k, |(∑ i, a i • v i) k| ≤ R) : |(∑ i, a i • v i) k - a k| ≤ R / 20 := by
  have : n * (skew n * ε) ≤ 1 / 20 := by nlinarith [s.skew, mul_nonneg (mul_nonneg (skew_pos (n := n)).le s.nonneg) (by positivity : (0 : ℝ) ≤ n ^ 2 + n + 1)]
  exact (h.near s z top (h.coef_le s z b)).trans (by nlinarith [(abs_nonneg _).trans (b k)])

theorem eq_zero (z : ∀ i : Fin n, j ≤ i → a i = 0) (int : ∀ i : Fin n, i < j → ∃ m : ℤ, a i = m) (b : ∀ k, |(∑ i, a i • v i) k| ≤ 2 / 3) (k) : a k = 0 := by
  induction k using WellFoundedGT.induction with | _ k ih
  refine (le_or_gt j k).elim (z k) fun l => ?_
  obtain ⟨m, e⟩ := int k l
  have : |a k| < 1 := by have := abs_le.1 (h.near' s z ih b); have := abs_le.1 (b k); exact abs_lt.2 ⟨by linarith, by linarith⟩
  rw [e] at this ⊢
  exact_mod_cast Int.abs_lt_one_iff.1 (mod_cast this)

theorem split (w : Euc (Fin n)) : ∃ a : Fin n → ℝ, (∀ i : Fin n, j ≤ i → a i = 0) ∧ (∀ i, |a i| ≤ skew n * ‖w‖) ∧ ∀ k : Fin n, k < j → (∑ i, a i • v i) k = w k := by
  let a (i : Fin n) := if i < j then (h.flag s).co (vec w 0) i else 0
  have z (i : Fin n) (l : j ≤ i) : a i = 0 := by simp [a, l.not_gt]
  refine ⟨a, z, fun i => le_trans (by dsimp only [a]; split <;> simp) ((h.flag s).co_le (vec w 0) i), fun k l => ?_⟩
  refine (h.sum_eq s z k).symm.trans (.trans (sum_congr rfl fun i _ => ?_) ((h.flag s).real_eq (vec w 0) k).symm)
  by_cases e : i.1 < j
  exacts [by simp [a, e], by simp [Bars.Flag.mat, e, show k ≠ i by omega]]

end Rows

structure Frame (δ ε : ℝ) (j : ℕ) (v l : Fin n → Euc (Fin n)) : Prop where
  small : Small n δ ε
  rows : Rows ε j v
  row (k : Fin n) : j ≤ k → CoRow δ k (l k)
  pair (k : Fin n) : j ≤ k → ∀ i ≤ k, ⟪l k, v i⟫ = if i = k then 1 else 0

def filled (j : ℕ) (l : Fin n → Euc (Fin n)) (k : Fin n) : Fin n → ℝ := if j ≤ k then l k else Pi.single k 1

namespace Frame
variable (f : Frame δ ε j v l)
include f

theorem top (h : j ≤ k) (z : ∀ i > k, a i = 0) : ⟪l k, ∑ i, a i • v i⟫ = a k := by
  rw [inner_comb, Fintype.sum_eq_single k fun i ne => (le_or_gt i k).elim (fun l => by simp [f.pair k h i l, ne]) fun l => by simp [z i l]]
  simp [f.pair k h k le_rfl]

theorem zero (h : j ≤ r) (z : ∀ k : Fin n, r ≤ k → ⟪l k, ∑ i, a i • v i⟫ = 0) (k : Fin n) (le : r ≤ k) : a k = 0 := by
  induction k using WellFoundedGT.induction with | _ k ih
  exact (f.top (h.trans le) fun i lt => ih i lt (by omega)).symm.trans (z k le)

theorem kill (h : j ≤ r) (z : ∀ k : Fin n, r ≤ k → a k = 0) (le : r ≤ k) : ⟪l k, ∑ i, a i • v i⟫ = 0 :=
  (f.top (h.trans le) fun i lt => z i (by omega)).trans (z k le)

theorem row_filled (k : Fin n) : CoRow δ k (.toLp 2 (filled j l k)) := by
  unfold filled; split
  · exact f.row k ‹_›
  have := f.small.δ_pos.le
  exact ⟨fun i => by simp only [Pi.single_apply]; split <;> simp, by simpa, fun {i} (l : i.ofDual < k) => by simpa [l.ne]⟩

theorem det : |(Matrix.of fun i k => v i k).det - 1| ≤ 1 / 16 := by
  let T (i k : Fin n) : ℝ := if i < j ∧ k < j then v i k else if k = i then 1 else 0
  let U : Matrix (Fin n) (Fin n) ℝ := .of fun i k => if j ≤ i then filled j l k ⬝ᵥ v i else if i = k then 1 else 0
  have val {i k : Fin n} (le : j ≤ k → i ≤ k) : filled j l k ⬝ᵥ v i = if j ≤ k then if i = k then 1 else 0 else v i k := by
    unfold filled; split; exacts [(inner_eq_dot ..).symm.trans (f.pair k ‹_› i (le ‹_›)), by simp]
  have a : |(Matrix.of (filled j l)).det - 1| < _ := f.small.δ_det _ f.row_filled
  have b := f.small.det T fun i => by
    have z := f.small.nonneg
    refine ⟨fun k => ?_, ?_, fun {k} l => ?_⟩ <;> dsimp only [T] <;> split <;> rename_i h
    exacts [(f.rows i h.1).le k, by split <;> simp, (f.rows i h.1).diag, by simpa, (f.rows i h.1).high l, by simpa [l.ne']]
  have u {i k} (le : i ≤ k) : U i k = if i = k then 1 else 0 := by simp only [U, Matrix.of_apply, val fun _ => le]; grind only
  have e : (Matrix.of fun i k => v i k) * (Matrix.of (filled j l))ᵀ = .of T * U := by
    ext i k
    refine (dotProduct_comm (v i) (filled j l k)).trans ?_
    by_cases! h : j ≤ i
    · simp [Matrix.mul_apply, T, h.not_gt, U, h, -mul_ite]
    rw [val (by omega), Matrix.mul_apply, Fintype.sum_eq_single k fun m ne => by simp only [T, U, Matrix.of_apply]; grind only]
    simp only [T, U, Matrix.of_apply]; grind only
  replace e := congrArg Matrix.det e
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_of_isLowerTriangular U fun i k (l : i < k) => by simp [u l.le, l.ne]] at e
  simp only [u le_rfl, ite_true, prod_const_one, mul_one] at e
  rw [abs_lt] at a b
  exact abs_le.2 ⟨by nlinarith, by nlinarith⟩

theorem bijective : Function.Bijective (Fintype.linearCombination ℝ v) := by
  have : IsUnit (Matrix.of fun i k => v i k) := (Matrix.isUnit_iff_isUnit_det _).2 (Ne.isUnit fun e => by have := f.det; norm_num [e] at this)
  convert (WithLp.toLp_bijective 2).comp ⟨Matrix.vecMul_injective_iff_isUnit.2 this, Matrix.vecMul_surjective_iff_isUnit.2 this⟩
  ext; simp [Fintype.linearCombination_apply, Matrix.vecMul, dotProduct]

def co : Euc (Fin n) ≃L[ℝ] Fin n → ℝ := (LinearEquiv.ofBijective _ f.bijective).symm.toContinuousLinearEquiv

theorem sum_co (w) : ∑ i, f.co w i • v i = w := f.co.symm_apply_apply w

theorem co_sum (a : Fin n → ℝ) : f.co (∑ i, a i • v i) = a := f.co.apply_symm_apply a

theorem co_self (i) : f.co (v i) = Pi.single i 1 := by simpa using f.co_sum (Pi.single i 1)

theorem exists_covector (i) : ∃ ξ, ∀ w, ⟪ξ, w⟫ = f.co w i :=
  ⟨_, fun _ => InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (y := .proj i ∘L f.co.toContinuousLinearMap)⟩

theorem co_eq_zero (int : ∀ k : Fin n, j ≤ k → ∃ m : ℤ, ⟪l k, w⟫ = m) (b : n * (skew n * ‖w‖ * ε) ≤ 1 / 10) (h : ∀ k : Fin n, j ≤ k → |w k| ≤ 7 / 10) :
    ∀ k : Fin n, j ≤ k → f.co w k = 0 := f.zero le_rfl fun k le => by
  obtain ⟨a, z, bound, e⟩ := f.rows.split f.small w
  have short (i) : |(w - ∑ i, a i • v i) i| ≤ 4 / 5 := by
    rw [PiLp.sub_apply]
    by_cases! l : i.1 < j
    · rw [e i l]; norm_num
    have := f.rows.near (k := i) f.small z (fun m _ => z m (by omega)) bound
    rw [z i l, sub_zero] at this
    linarith [abs_sub (w i) ((∑ i, a i • v i) i), h i l]
  have val (i : Fin n) : filled j l i ⬝ᵥ ⇑(w - ∑ i, a i • v i) = if j ≤ i then ⟪l i, w⟫ else 0 := by
    unfold filled; split
    · rw [← inner_eq_dot, inner_sub_right, f.kill le_rfl z ‹_›, sub_zero]
    rw [single_dotProduct, PiLp.sub_apply, e i (by omega)]; simp
  have ints (i : Fin n) : ∃ m : ℤ, filled j l i ⬝ᵥ ⇑(w - ∑ i, a i • v i) = m := by rw [val]; split; exacts [int i ‹_›, ⟨0, by simp⟩]
  simpa [le, f.sum_co] using (val k).symm.trans (solve_int (ι := (Fin n)ᵒᵈ) (A := filled j l) (w := ⇑(w - ∑ i, a i • v i)) (r := OrderDual.toDual k) (B := 1)
    (fun i _ => f.row_filled i) (fun i => (short i).trans (by norm_num)) (by simpa using f.small.δ_solve) fun i _ => ⟨short i, ints i⟩).1

theorem mem_cell {x : Fin n → 𝔸} : x ∈ cell v r ↔ x ∈ integralVectors₃ n ∧ (∀ i, f.co (real x) i ∈ Set.Ico 0 1) ∧ ∀ i : Fin n, r ≤ i → f.co (real x) i = 0 :=
  and_congr_right' ⟨fun ⟨a, b, c, e⟩ => by rw [← e, f.co_sum]; exact ⟨b, c⟩, fun h => ⟨_, h.1, h.2, f.sum_co _⟩⟩

theorem measurable_co (i) : Measurable fun x : Fin n → 𝔸 => f.co (real x) i := ((continuous_apply i).comp (f.co.continuous.comp continuous_real)).measurable

theorem measurableSet_cell (r) : MeasurableSet (cell v r) := by
  rw [show cell v r = {x | _} from Set.ext fun _ => f.mem_cell]
  exact Bars.isClopen_integralPoints.2.measurableSet.inter (measurableSet_setOfPred.2 (.and (.forall fun i => measurableSet_Ico.mem.comp (f.measurable_co i))
    (.forall fun i => measurable_const.imp ((f.measurable_co i).eq_const 0))))

end Frame
end GaussianTensorProducts.Window

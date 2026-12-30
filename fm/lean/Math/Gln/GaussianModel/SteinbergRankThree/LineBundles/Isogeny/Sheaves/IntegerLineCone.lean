import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.AbstractChains.Defs
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.InnerProductSpace.Positive
noncomputable section
namespace SteinbergRankThree.Isogeny.Sheaf
open Matrix Filter Topology
open scoped NNReal
variable {ν : Type} [Fintype ν]

theorem eq_sum_of_parallelogram [DecidableEq ν] {q : (ν → ℤ) → ℝ} (h : ∀ s t, q (s + t) + q (s - t) = 2 * q s + 2 * q t) (s : ν → ℤ) :
    q s = ∑ i, ∑ j, (q (Pi.single i 1 + Pi.single j 1) - q (Pi.single i 1 - Pi.single j 1)) / 4 * (s j * s i) := by
  have z : q 0 = 0 := by have := h 0 0; simp only [add_zero, sub_self] at this; linarith
  have n (t) : q (-t) = q t := by have := h 0 t; simp only [zero_add, zero_sub] at this; linarith
  let b (t : ν → ℤ) : (ν → ℤ) →+ ℝ := .mk' (fun s => (q (s + t) - q (s - t)) / 4) fun x y => by
    have e := n (x + t - y); have e' := n (x - t - y)
    have a := h (x + t) y; have b := h (y + t) x; have c := h (x - t) y; have d := h (y - t) x
    ring_nf at a b c d e e' ⊢; linarith
  have c (s t) : b t s = b s t := by simp [b, add_comm s, ← n (s - t)]
  have e (t) : b t s = ∑ i, b t (Pi.single i 1) * s i := by
    conv_lhs => rw [pi_eq_sum_univ' s]
    simp only [map_sum, map_zsmul]; simp [mul_comm]
  rw [show q s = b s s by have := h s s; simp only [b, AddMonoidHom.mk'_apply, sub_self] at this ⊢; linarith, e]
  exact Finset.sum_congr rfl fun i _ => by rw [c, e, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by rw [c, mul_assoc]; rfl

variable (ν) in
def squares : Submodule ℝ≥0 (Matrix ν ν ℝ) := .span _ (.range fun s : ν → ℤ => vecMulVec (fun i => (s i : ℝ)) fun i => s i)

omit [Fintype ν] in
theorem smul_mem_squares {t : ℝ} (p : 0 ≤ t) (s : ν → ℤ) : t • vecMulVec (fun i => (s i : ℝ)) (fun i => (s i : ℝ)) ∈ squares ν :=
  (squares ν).smul_mem (.mk t p) (Submodule.subset_span ⟨s, rfl⟩)

theorem mem_closure_squares {A : Matrix ν ν ℝ} (h : A.PosSemidef) : A ∈ closure (squares ν : Set (Matrix ν ν ℝ)) := by
  obtain ⟨m, v, rfl⟩ := posSemidef_iff_eq_sum_vecMulVec.1 h
  refine (squares ν).toAddSubmonoid.topologicalClosure.sum_mem fun k _ => ?_
  have t (a : ℝ) : Tendsto (fun n : ℝ => n⁻¹ * ⌈n * a⌉) atTop (𝓝 a) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using tendsto_inv_atTop_zero.const_add a) ?_ ?_ <;>
      filter_upwards [eventually_gt_atTop 0] with n p
    · exact (le_inv_mul_iff₀ p).2 (Int.le_ceil _)
    · rw [inv_mul_le_iff₀ p, mul_add, mul_inv_cancel₀ p.ne']; exact (Int.ceil_lt_add_one _).le
  refine mem_closure_of_tendsto (b := atTop) ?_ (.of_forall fun n : ℝ => smul_mem_squares (sq_nonneg n⁻¹) fun i => ⌈n * v k i⌉)
  exact tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ((t _).mul (t _)).congr fun n => by simp [vecMulVec_apply]; ring

theorem exists_sub_smul_one [DecidableEq ν] {A : Matrix ν ν ℝ} (h : A.PosDef) : ∃ δ > (0 : ℝ), (A - δ • 1).PosSemidef := by
  obtain ⟨δ, p, l⟩ := (eventually_all.2 fun i => eventually_le_nhds (h.eigenvalues_pos i)).exists_gt
  refine ⟨δ, p, ?_⟩
  rw [← Algebra.algebraMap_eq_smul_one]
  open MatrixOrder in exact algebraMap_le_of_le_spectrum (by simpa [h.1.spectrum_real_eq_range_eigenvalues] using l) h.1

theorem mem_squares {A : Matrix ν ν ℝ} (h : A.PosDef) : A ∈ squares ν := by
  classical
  cases isEmpty_or_nonempty ν; · rw [Subsingleton.elim A 0]; exact zero_mem _
  obtain ⟨δ, p, k⟩ := exists_sub_smul_one h
  have : ∀ᶠ C in 𝓝 (A - δ • 1), ∀ i j, |(A - δ • 1 - C) i j| < δ / Fintype.card ν := eventually_all.2 fun i => eventually_all.2 fun j =>
    ContinuousAt.eventually_lt (((continuous_const.sub continuous_id).matrix_elem i j).abs.continuousAt) continuousAt_const (by simp; positivity)
  obtain ⟨C, m, l⟩ := ((mem_closure_iff_frequently.1 (mem_closure_squares k)).and_eventually this).exists
  have s (i j) : C j i = C i j := by
    clear l; induction m using Submodule.span_induction with
    | mem _ h => obtain ⟨s, rfl⟩ := h; exact mul_comm ..
    | _ => simp [*]
  convert add_mem m (sum_mem (t := .univ) fun i _ => sum_mem (t := .univ) fun j _ => add_mem
    (smul_mem_squares (t := (δ / Fintype.card ν + (A - δ • 1 - C) i j) / 4) (by linarith [abs_lt.1 (l i j)]) (Pi.single i 1 + Pi.single j 1))
    (smul_mem_squares (t := (δ / Fintype.card ν - (A - δ • 1 - C) i j) / 4) (by linarith [abs_lt.1 (l i j)]) (Pi.single i 1 - Pi.single j 1)))
  ext a b
  have e (t E x y x' y' : ℝ) : (t + E) / 4 * ((x + y) * (x' + y')) + (t - E) / 4 * ((x - y) * (x' - y')) =
    t / 2 * x * x' + t / 2 * y * y' + E / 2 * x * y' + E / 2 * x' * y := by ring
  have u : A b a = A a b := h.1.apply a b
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, Pi.add_apply, Pi.sub_apply, Int.cast_add, Int.cast_sub, e]
  by_cases c : a = b <;> simp [Finset.sum_add_distrib, Pi.single_apply, one_apply, c, eq_comm (a := b), u, s a b] <;> field_simp <;> ring

variable {M M' Z : Cls ν}

theorem pos_induction (z : Z.Pos) {p : Cls ν → Prop} (line : ∀ f (s : ν → ℤ), p (.line f fun i => s i))
    (add : ∀ Z Z', p Z → p Z' → p (Z + Z')) (smul : ∀ t > (0 : ℝ), ∀ Z, p Z → p (t • Z)) : p Z := by
  have o : p 0 := by convert line true 0; ext f; cases f <;> simp [Cls.line, vecMulVec_apply]
  rw [← Finset.univ_sum_single Z]
  refine Finset.sum_induction _ _ add o fun f _ => Submodule.span_induction (p := fun A _ => p (Pi.single f A)) ?_ (by simpa) ?_ ?_ (mem_squares (z f))
  · rintro _ ⟨s, rfl⟩; exact line f s
  · intro A B _ _ a b; rw [Pi.single_add]; exact add _ _ a b
  · intro t A _ a; rcases eq_zero_or_pos t with rfl | h; · simpa
    rw [Pi.single_smul]; exact smul t h _ a

@[simps] def against (Z : Cls ν) : Cls ν →ₗ[ℝ] ℝ where
  toFun M := M.deg Z
  map_add' _ _ := by simp only [Cls.deg, Pi.add_apply, Matrix.add_mul, trace_add, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Cls.deg, mul_add]

theorem deg_swap (M Z : Cls ν) : M.deg Z = Z.deg M := by simp only [Cls.deg, trace_mul_comm (M _)]

theorem deg_line_eq (M : Cls ν) (f) (s : ν → ℝ) : M.deg (.line f s) = ∑ i, ∑ j, M f i j * (s j * s i) := by
  cases f <;> simp [Cls.deg, Cls.line, trace, mul_apply, vecMulVec_apply]

theorem deg_le_of_lines (z : Z.Nonneg) (h : ∀ f (s : ν → ℤ), M.deg (.line f fun i => s i) ≤ M'.deg (.line f fun i => s i)) : M.deg Z ≤ M'.deg Z := by
  refine Finset.sum_le_sum fun f _ => ?_
  refine closure_minimal (t := {A : Matrix ν ν ℝ | (M f * A).trace ≤ (M' f * A).trace}) (fun A m => ?_)
    (isClosed_le (by fun_prop) (by fun_prop)) (mem_closure_squares (z f))
  induction m using Submodule.span_induction with
  | mem _ m => obtain ⟨s, rfl⟩ := m; have := h f s; cases f <;> simpa [Cls.deg, Cls.line] using this
  | zero => simp
  | add _ _ _ _ a b => simpa [Matrix.mul_add] using add_le_add a b
  | smul t _ _ a => simpa [NNReal.smul_def] using mul_le_mul_of_nonneg_left a t.coe_nonneg

theorem entry_eq [DecidableEq ν] {f} (h : (M f).IsSymm) (i j) : M f i j =
    (M.deg (.line f fun k => ((Pi.single i 1 + Pi.single j 1 : ν → ℤ) k : ℤ)) - M.deg (.line f fun k => ((Pi.single i 1 - Pi.single j 1 : ν → ℤ) k : ℤ))) / 4 := by
  simp [deg_line_eq, Pi.single_apply, mul_add, mul_sub, Finset.sum_add_distrib, h.apply i j]; ring

theorem ext_lines (m : ∀ f, (M f).IsSymm) (m' : ∀ f, (M' f).IsSymm)
    (h : ∀ f (s : ν → ℤ), M.deg (.line f fun i => s i) = M'.deg (.line f fun i => s i)) : M = M' := by
  classical ext f i j; rw [entry_eq (m f), entry_eq (m' f), h, h]

theorem exists_pos_sub (z : Z.Pos) (f) (s : ν → ℝ) : ∃ t > (0 : ℝ), (Z - t • Cls.line f s).Pos := by
  classical
  obtain ⟨δ, p, h⟩ := exists_sub_smul_one (z f)
  obtain ⟨t, q, l⟩ := exists_pos_mul_lt p (s ⬝ᵥ s)
  refine ⟨t, q, fun g => ?_⟩
  rcases ne_or_eq g f with n | rfl; · simpa [Cls.line, n] using z g
  simp only [Cls.line, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same]
  refine .of_dotProduct_mulVec_pos ((z g).1.sub (by ext; simp [vecMulVec_apply, mul_comm])) fun x n => ?_
  have a := h.dotProduct_mulVec_nonneg x
  have b : (s ⬝ᵥ x) * (s ⬝ᵥ x) ≤ (s ⬝ᵥ s) * (x ⬝ᵥ x) := by simpa [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq .univ s x
  have c : 0 < x ⬝ᵥ x := by simpa using dotProduct_star_self_pos_iff.2 n
  simp [sub_mulVec, smul_mulVec, vecMulVec_mulVec, dotProduct_comm x s] at a ⊢; nlinarith

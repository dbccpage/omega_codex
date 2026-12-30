import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.AbstractChains.FinitelyAdditiveMeans
import Mathlib.Topology.Instances.Matrix
import Mathlib.MeasureTheory.SpecificCodomains.Pi
noncomputable section
namespace SteinbergRankThree.Isogeny.Gaussian
open MeasureTheory ProbabilityTheory Matrix Asymptotics
set_option linter.unusedSectionVars false
variable {ι κ α : Type} [Fintype ι] [Fintype κ] [Fintype α]

theorem charFunDual_mulVec [DecidableEq α] (A : Matrix α ι ℝ) (L : StrongDual ℝ (α → ℝ)) : let l i := L fun j => if i = j then 1 else 0
    charFunDual ((gauss ι).map (A *ᵥ ·)) L = Complex.exp (-(l ⬝ᵥ (A * Aᵀ) *ᵥ l : ℝ) / 2) := by
  intro l
  have e x : L (A *ᵥ x) = (l ᵥ* A) ⬝ᵥ x := by
    rw [← dotProduct_mulVec, dotProduct_comm]; exact L.toLinearMap.pi_apply_eq_sum_univ _
  rw [charFunDual_apply, integral_map (Continuous.aemeasurable (by fun_prop)) (by fun_prop), ← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose]
  simp only [e, dotProduct, Complex.ofReal_sum, Finset.sum_mul, ← Finset.sum_neg_distrib, Finset.sum_div, Complex.exp_sum]
  rw [integral_fintype_prod_eq_prod fun i (x : ℝ) => Complex.exp (((l ᵥ* A) i * x : ℝ) * .I)]
  congr! 1 with i
  simpa [charFun_apply_real, sq, neg_div] using charFun_gaussianReal (μ := 0) (v := 1) ((l ᵥ* A) i)

theorem preserving [DecidableEq α] {A : Matrix α ι ℝ} (h : A * Aᵀ = 1) : MeasurePreserving (A *ᵥ ·) (gauss ι) (gauss α) :=
  ⟨Continuous.measurable (by fun_prop), Measure.ext_of_charFunDual (funext fun L => (charFunDual_mulVec A L).trans
    (by simpa [h] using (charFunDual_mulVec (1 : Matrix α α ℝ) L).symm))⟩

theorem integral_comp {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {P : Measure X} {P' : Measure Y} {u : X → Y} {φ : Y → ℝ}
    (h : MeasurePreserving u P P') (m : AEStronglyMeasurable φ P') : ∫ x, φ (u x) ∂P = ∫ y, φ y ∂P' := by
  rw [← h.map_eq] at m ⊢; exact (integral_map h.aemeasurable m).symm

def mat (x : κ × α → ℝ) : Matrix κ α ℝ := .of fun i j => x (i, j)

@[fun_prop] theorem continuous_mat : Continuous (mat (κ := κ) (α := α)) := continuous_matrix fun _ _ => continuous_apply _

theorem mat_smul (t : ℝ) (x : κ × α → ℝ) : mat (t • x) = t • mat x := rfl

theorem preserving_mulVec {s : α → ℝ} (h : s ⬝ᵥ s = 1) : MeasurePreserving (mat · *ᵥ s) (gauss (κ × α)) (gauss κ) := by
  classical
  convert preserving (A := .of fun i (p : κ × α) => if p.1 = i then s p.2 else 0) ?_ using 2 with x
  · ext i; simp [mulVec, dotProduct, Fintype.sum_prod_type, mat, mul_comm]
  · ext i j; simp [Matrix.mul_apply, Fintype.sum_prod_type, one_apply, ← h, dotProduct, eq_comm]

theorem integral_rotate [DecidableEq α] {O : Matrix α α ℝ} (h : Oᵀ * O = 1) {φ : Matrix κ α ℝ → ℝ} (c : Continuous φ) :
    ∫ x, φ (mat x * O) ∂gauss _ = ∫ x, φ (mat x) ∂gauss _ := by
  classical
  refine .trans ?_ (integral_comp (preserving (A := .of fun q p : κ × α => if p.1 = q.1 then O p.2 q.2 else 0) ?_)
    (c.comp continuous_mat).aestronglyMeasurable)
  · congr 1; ext x; refine congrArg φ ?_
    ext i j; simp [mulVec, dotProduct, Fintype.sum_prod_type, mat, mul_comm, Matrix.mul_apply]
  · ext ⟨i, a⟩ ⟨j, b⟩
    have := congrFun₂ h a b
    simp [Matrix.mul_apply, one_apply] at this
    simp [Matrix.mul_apply, Fintype.sum_prod_type, one_apply, this, ite_and, eq_comm]

theorem exists_unit (s : ι → ℝ) : s = 0 ∨ ∃ (t : ℝ) (u : ι → ℝ), u ⬝ᵥ u = 1 ∧ s = t • u := by
  refine or_iff_not_imp_left.2 fun n => ?_
  have p : 0 < s ⬝ᵥ s := (Finset.sum_nonneg fun i _ => mul_self_nonneg (s i)).lt_of_ne' (mt dotProduct_self_eq_zero.1 n)
  refine ⟨√(s ⬝ᵥ s), _, ?_, (smul_inv_smul₀ (by positivity) s).symm⟩
  simp [← mul_assoc, ← mul_inv, p.le, p.ne']

theorem integrable_growth : Integrable growth (gauss ι) := by
  have : MemLp id (8 : ℕ) (gauss ι) := .of_eval fun i =>
    (memLp_id_gaussianReal' _ (by simp)).comp_measurePreserving (measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i)
  exact (((memLp_const (1 : ℝ)).add this.norm).integrable_norm_pow (by simp)).congr (.of_forall fun x => Even.pow_abs (by decide) _)

theorem integrable {φ : (ι → ℝ) → ℝ} (t : Tame growth φ) (m : AEStronglyMeasurable φ (gauss ι)) : Integrable φ (gauss ι) :=
  let ⟨C, h⟩ := t.bounded one_le_growth
  (integrable_growth.const_mul C).mono' m (.of_forall h)

variable (ι) in
def mean : Mean (growth (E := ι → ℝ)) := (Mean.exists_integral (gauss ι) one_le_growth integrable_growth).choose

theorem has {φ : (ι → ℝ) → ℝ} (t : Tame growth φ) (m : AEStronglyMeasurable φ (gauss ι)) : (mean ι).Has φ (∫ x, φ x ∂gauss ι) :=
  ⟨t, (Mean.exists_integral (gauss ι) one_le_growth integrable_growth).choose_spec φ (integrable t m)⟩

theorem has_of_smul {φ : (ι → ℝ) → ℝ} (n : ℕ) (c : Continuous φ) (h : ∀ (t : ℝ) x, φ (t • x) = t ^ n * φ x) (l : n ≤ 8 := by norm_num) :
    (mean ι).Has φ (∫ x, φ x ∂gauss ι) := has (.of_smul n c h l) c.aestronglyMeasurable

theorem le_integral {φ ψ : (ι → ℝ) → ℝ} {a : ℝ} (h : (mean ι).Has φ a) (i : Integrable ψ (gauss ι)) (l : ∀ x, φ x ≤ ψ x) :
    a ≤ ∫ x, ψ x ∂gauss ι := by
  obtain ⟨C, k⟩ := h.1.bounded one_le_growth
  have j : Integrable (fun x => min (ψ x) (C * growth x)) (gauss ι) := i.inf (integrable_growth.const_mul C)
  have b x := le_min (l x) (abs_le.1 (k x)).2
  exact (h.le (has (.of_le ((isBigO_refl _ _).const_mul_left C) fun x => abs_le.2 ⟨(abs_le.1 (k x)).1.trans (b x), min_le_right ..⟩) j.1) b).trans
    (integral_mono j i fun _ => min_le_left ..)

def moment (n : ℕ) : ℝ := ∫ x, x ^ n ∂gaussianReal 0 1

theorem moments : moment 2 = 1 ∧ moment 4 = 3 := by
  have m n : moment n = iteratedDeriv n (fun t : ℝ => (1 + 0 * t + 0 * t ^ 2 + 0 * t ^ 3) * Real.exp (t ^ 2 / 2)) 0 := by
    simpa [mgf_fun_id_gaussianReal, moment] using (iteratedDeriv_mgf_zero (X := fun x => x) (μ := gaussianReal 0 1) (by simp) n).symm
  have D (a b c d : ℝ) : deriv (fun t : ℝ => (a + b * t + c * t ^ 2 + d * t ^ 3) * Real.exp (t ^ 2 / 2)) =
      fun t => (b + (a + 2 * c) * t + (b + 3 * d) * t ^ 2 + c * t ^ 3 + d * t ^ 4) * Real.exp (t ^ 2 / 2) := by
    ext t
    refine ((((((hasDerivAt_id' t).const_mul b).const_add a).fun_add ((hasDerivAt_pow 2 t).const_mul c)).fun_add
      ((hasDerivAt_pow 3 t).const_mul d)).fun_mul ((hasDerivAt_pow 2 t).div_const 2).exp).deriv.trans ?_
    norm_num; ring
  have D' (a b c : ℝ) : deriv (fun t : ℝ => (a + b * t + c * t ^ 2 + 0 * t ^ 3) * Real.exp (t ^ 2 / 2)) =
      fun t => (b + (a + 2 * c) * t + b * t ^ 2 + c * t ^ 3) * Real.exp (t ^ 2 / 2) := by rw [D]; simp
  simp only [m, iteratedDeriv_succ', iteratedDeriv_zero, D']
  rw [D]; norm_num

theorem has_pow (a : ι → ℝ) (q : ℕ) (p : q ≠ 0) (l : q ≤ 4) : (mean ι).Has (fun x => (a ⬝ᵥ x) ^ (2 * q)) ((a ⬝ᵥ a) ^ q * moment (2 * q)) := by
  obtain rfl | ⟨t, u, h, rfl⟩ := exists_unit a
  · simpa [p] using (mean ι).const 0
  have e : ∫ x, (u ⬝ᵥ x) ^ (2 * q) ∂gauss ι = moment (2 * q) :=
    integral_comp (φ := (· ^ (2 * q))) ((measurePreserving_eval (fun _ : Unit => gaussianReal 0 1) ()).comp
      (preserving (A := .of fun _ => u) (Matrix.ext fun _ _ => h))) (by fun_prop)
  convert (has_of_smul (φ := fun x => (u ⬝ᵥ x) ^ (2 * q)) (2 * q) (by fun_prop) (by simp [mul_pow]) (by omega)).mul (t ^ (2 * q)) using 1
  · simp [mul_pow]
  · simp [e, h, ← sq, ← pow_mul]

theorem wick₂ (a b : ι → ℝ) : (mean ι).Has (fun x => a ⬝ᵥ x * b ⬝ᵥ x) (a ⬝ᵥ b) := by
  have H (a : ι → ℝ) := has_pow a 1 (by simp) (by simp)
  convert ((H (a + b)).sub (H (a - b))).mul 4⁻¹ using 1
  · ext; simp; ring
  · simp [moments.1, dotProduct_comm b a]; ring

theorem wick₄ (a b c d : ι → ℝ) :
    (mean ι).Has (fun x => a ⬝ᵥ x * b ⬝ᵥ x * (c ⬝ᵥ x * d ⬝ᵥ x)) (a ⬝ᵥ b * c ⬝ᵥ d + a ⬝ᵥ c * b ⬝ᵥ d + a ⬝ᵥ d * b ⬝ᵥ c) := by
  have H (a : ι → ℝ) := has_pow a 2 (by simp) (by simp)
  have H (a : ι → ℝ) := (H (a + d)).sub (H (a - d))
  have H (a : ι → ℝ) := (H (a + c)).sub (H (a - c))
  convert ((H (a + b)).sub (H (a - b))).mul 192⁻¹ using 1
  · ext; simp only [add_dotProduct, sub_dotProduct]; ring
  · simp only [Nat.reduceMul, moments.2, add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub, dotProduct_comm b a, dotProduct_comm c a,
      dotProduct_comm d a, dotProduct_comm c b, dotProduct_comm d b, dotProduct_comm d c]
    ring

theorem length_le (A : Matrix κ ι ℝ) (h : (A * Aᵀ).trace = 1) (q : ℕ) (p : q ≠ 0) (l : q ≤ 4) :
    Integrable (fun x => (A *ᵥ x ⬝ᵥ A *ᵥ x) ^ q) (gauss ι) ∧ ∫ x, (A *ᵥ x ⬝ᵥ A *ᵥ x) ^ q ∂gauss ι ∈ Set.Icc 1 (moment (2 * q)) := by
  have h : ∑ i, A i ⬝ᵥ A i = 1 := h
  have H := has_of_smul (φ := fun x => (A *ᵥ x ⬝ᵥ A *ᵥ x) ^ q) (2 * q) (by fun_prop) (fun t x => by simp [mulVec_smul]; ring) (by omega)
  have n {β : Type} [Fintype β] (s : β → ℝ) : 0 ≤ s ⬝ᵥ s := Finset.sum_nonneg fun i _ => mul_self_nonneg (s i)
  refine ⟨integrable H.1 (Continuous.aestronglyMeasurable (by fun_prop)), ?_, ?_⟩
  · have K : (mean ι).Has (fun x => A *ᵥ x ⬝ᵥ A *ᵥ x) 1 := h ▸ .sum _ fun i => wick₂ (A i) (A i)
    simpa using (((mean ι).const 1).add ((K.sub ((mean ι).const 1)).mul q)).le H fun x => one_add_mul_sub_le_pow (by linarith [n (A *ᵥ x)]) q
  have e i : ∃ u : ι → ℝ, (A i ⬝ᵥ A i) * (u ⬝ᵥ u) ^ q = A i ⬝ᵥ A i ∧ ∀ x, (A i ⬝ᵥ A i) * (u ⬝ᵥ x) ^ 2 = (A i ⬝ᵥ x) * (A i ⬝ᵥ x) := by
    obtain e | ⟨t, u, h, e⟩ := exists_unit (A i)
    · simp [e]
    · exact ⟨u, by simp [h], fun x => by simp [e, h]; ring⟩
  choose u e e' using e
  refine (H.le (.sum .univ fun i => (has_pow (u i) q p l).mul (A i ⬝ᵥ A i)) fun x => ?_).trans (by simp [← mul_assoc, e, ← Finset.sum_mul, h])
  have := (convexOn_pow (𝕜 := ℝ) q).map_sum_le (p := fun i => (u i ⬝ᵥ x) ^ 2) (fun i _ => n (A i)) h fun i _ => sq_nonneg (u i ⬝ᵥ x)
  simp only [smul_eq_mul, e', ← pow_mul] at this
  exact this

variable [DecidableEq κ] [DecidableEq α]

theorem conj_apply (X : Matrix α α ℝ) (x : κ × α → ℝ) (i j) :
    (mat x * X * (mat x)ᵀ) i j = ∑ a, ∑ b, X a b * (Pi.single (i, a) 1 ⬝ᵥ x * Pi.single (j, b) 1 ⬝ᵥ x) := by
  rw [Finset.sum_comm]
  simp only [Matrix.mul_apply, Finset.sum_mul, single_dotProduct, mat, of_apply, transpose_apply]
  congr! 2; ring

theorem has_entry (X : Matrix α α ℝ) (i j : κ) : (mean (κ × α)).Has (fun x => (mat x * X * (mat x)ᵀ) i j) ((1 : Matrix κ κ ℝ) i j * X.trace) := by
  simp only [conj_apply]
  convert Mean.Has.sum .univ fun a => .sum .univ fun b => (wick₂ (Pi.single (i, a) 1) (Pi.single (j, b) 1)).mul (X a b)
  simp [Pi.single_apply, ite_and, one_apply, trace, eq_comm]

theorem has_entries (X Y : Matrix α α ℝ) (i j k l : κ) : let δ : Matrix κ κ ℝ := 1
    (mean (κ × α)).Has (fun x => (mat x * X * (mat x)ᵀ) i j * (mat x * Y * (mat x)ᵀ) k l)
      (δ i j * δ k l * (X.trace * Y.trace) + δ i k * δ j l * (X * Yᵀ).trace + δ i l * δ j k * (X * Y).trace) := by
  intro δ
  have e (i j : κ) (a b : α) : Pi.single (i, a) 1 ⬝ᵥ Pi.single (j, b) 1 = if a = b then δ i j else 0 := by
    rw [single_dotProduct]; by_cases a = b <;> simp [Pi.single_apply, δ, one_apply, *]
  clear_value δ
  convert Mean.Has.sum .univ fun a => .sum .univ fun b => .sum .univ fun c => .sum .univ fun d =>
    (wick₄ (Pi.single (i, a) 1) (Pi.single (j, b) 1) (Pi.single (k, c) 1) (Pi.single (l, d) 1)).mul (X a b * Y c d) using 1
  · ext x
    simp only [conj_apply, Finset.sum_mul]
    simp only [Finset.mul_sum]
    congr! 4; ring
  · simp only [e, mul_add, Finset.sum_add_distrib]
    simp [trace, Matrix.mul_apply, ← Finset.sum_mul, ← Finset.mul_sum]
    ring

theorem wick (B : Matrix κ κ ℝ →ₗ[ℝ] Matrix κ κ ℝ →ₗ[ℝ] ℝ) (X Y : Matrix α α ℝ) :
    (mean (κ × α)).Has (fun x => B (mat x * X * (mat x)ᵀ) (mat x * Y * (mat x)ᵀ)) (B 1 1 * (X.trace * Y.trace) +
      (∑ i, ∑ j, B (single i j 1) (single i j 1)) * (X * Yᵀ).trace + (∑ i, ∑ j, B (single i j 1) (single j i 1)) * (X * Y).trace) := by
  have s (U : Matrix κ κ ℝ) : U = ∑ i, ∑ j, U i j • single i j 1 := by simpa using matrix_eq_sum_single U
  have e U V : B U V = ∑ i, ∑ j, ∑ k, ∑ l, B (single i j 1) (single k l 1) * (U i j * V k l) := by
    conv_lhs => rw [s U]; simp only [map_sum, LinearMap.sum_apply]; rw [s V]
    simp only [map_sum, map_smul, LinearMap.smul_apply, smul_eq_mul]
    congr! 4; ring
  convert Mean.Has.sum .univ fun i => .sum .univ fun j => .sum .univ fun k => .sum .univ fun l =>
    (has_entries X Y i j k l).mul (B (single i j 1) (single k l 1)) using 1
  · exact funext fun _ => e ..
  · rw [e 1 1]
    simp [mul_add, Finset.sum_add_distrib, one_apply, Finset.sum_mul]

end SteinbergRankThree.Isogeny.Gaussian

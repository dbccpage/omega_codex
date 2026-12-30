import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.IntervalsDualSums

noncomputable section
namespace AutomorphicGLn.Converse
open AutomorphicGLn.Statement MvPolynomial ComplexConjugate Finset

variable {k : Type} [Field k]

def lin (I : Finset (Power k)) (u : Power k → ℂ) : Poly k := ∑ n ∈ I, C (u n) * X n

def len (I : Finset (Power k)) (u : Power k → ℂ) : ℝ := √(∑ n ∈ I, ‖u n‖ ^ 2)

section
variable (I : Finset (Power k)) (u a : Power k → ℂ)

@[simp] theorem eval_lin : eval a (lin I u) = ∑ n ∈ I, u n * a n := by simp [lin]

theorem lin_smul (c : ℂ) : lin I (c • u) = C c * lin I u := by simp [lin, mul_sum, mul_assoc]

theorem len_nonneg : 0 ≤ len I u := Real.sqrt_nonneg _

theorem len_sq : len I u ^ 2 = ∑ n ∈ I, ‖u n‖ ^ 2 := Real.sq_sqrt (by positivity)

theorem len_eq_norm : len I u = ‖WithLp.toLp 2 fun n : I => u n‖ := by
  rw [EuclideanSpace.norm_eq, len, ← sum_coe_sort]

theorem len_smul (c : ℂ) : len I (c • u) = ‖c‖ * len I u := by simp only [len_eq_norm, ← norm_smul]; rfl

theorem len_add_le : len I (u + a) ≤ len I u + len I a := by
  simp only [len_eq_norm]; exact norm_add_le (WithLp.toLp 2 fun n : I => u n) (.toLp 2 fun n => a n)

theorem len_sub_le : len I (u - a) ≤ len I u + len I a := by
  simp only [len_eq_norm]; exact norm_sub_le (WithLp.toLp 2 fun n : I => u n) (.toLp 2 fun n => a n)

theorem len_sum_le {ι : Type} (s : Finset ι) (u : ι → Power k → ℂ) : len I (∑ i ∈ s, u i) ≤ ∑ i ∈ s, len I (u i) :=
  le_sum_of_subadditive (len I) (by simp [len]) (len_add_le I) s u

theorem sum_norm_mul_le_len : ∑ n ∈ I, ‖u n * a n‖ ≤ len I u * len I a := by
  simp only [norm_mul]; exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

theorem norm_eval_lin_le : ‖eval a (lin I u)‖ ≤ len I u * len I a := by
  grw [eval_lin, norm_sum_le, sum_norm_mul_le_len]

variable {I} in
theorem norm_le_len {n : Power k} (h : n ∈ I) : ‖u n‖ ≤ len I u :=
  Real.le_sqrt_of_sq_le (single_le_sum (f := fun n => ‖u n‖ ^ 2) (fun _ _ => by positivity) h)

end

variable [NumberField k]

def conjPoly : Poly k →+* Poly k := eval₂Hom (C.comp conj) fun n => X (conjPower n)

@[simp] theorem conjPoly_C (a : ℂ) : conjPoly (C a : Poly k) = C (conj a) := by simp [conjPoly]

@[simp] theorem conjPoly_X (n : Power k) : conjPoly (X n) = X (conjPower n) := by simp [conjPoly]

variable (F : Forms k) (K N : ℕ) (ex : Finset ℕ)

def IsOrthogonal (Y x : ℝ) (u : Power k → ℂ) : Prop :=
  ∀ τ ∈ F.small K Y, ∀ φ : Polynomial ℂ, φ.natDegree ≤ Y →
    ∑ n ∈ bin k K ex x, u n * shift (F.seq τ) (1 / 2) n * φ.eval (deg n : ℂ) = 0

def perp (S : Finset F.Form) (I : Finset (Power k)) (U : F.Form → ℝ → Power k → ℂ) (u : Power k → ℂ) : Power k → ℂ :=
  u - ∑ τ ∈ S, ∑ n ∈ I, (u n * shift (F.seq τ) (1 / 2) n) • U τ (deg n)

def IsDualSum (B Y₀ T : ℝ) (τ : F.Form) (ξ : ℝ) (g : Poly k) : Prop :=
  ∃ Y x U, IsDual F K ex B Y x U ∧ Y₀ ≤ Y ∧ Y ^ B ≤ T ∧ τ ∈ F.small K Y ∧ ξ ∈ Set.Icc x (x + 1 / (4 * K)) ∧
    g = lin (bin k K ex x) (U τ ξ)

structure IsUnitNarrow (θ D y : ℝ) (b : Poly k) : Prop where
  narrow : IsNarrow F K N θ D y b
  hecke : IsHecke ex (y + 1 / 3) b
  moderate (m) : ‖(normal b).coeff m‖ ≤ Real.exp (4 * K ^ 2 * D)
  square : ‖gauss (normal b * normal (conjPoly b))‖ ≤ 1

def IsNarrowOfSize (θ D y R : ℝ) (b : Poly k) : Prop :=
  0 ≤ R ∧ ∃ b₀, IsUnitNarrow F K N ex θ D y b₀ ∧ b = C (R : ℂ) * b₀

end AutomorphicGLn.Converse

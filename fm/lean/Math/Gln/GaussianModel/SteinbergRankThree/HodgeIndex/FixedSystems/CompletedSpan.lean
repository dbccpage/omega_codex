import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.LorentzForms
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section

namespace SteinbergRankThree.Hodge.Fixed
open Filter Topology UniformSpace
open scoped RealInnerProductSpace

theorem tendsto_floor {t : ℝ} (p : 0 ≤ t) : Tendsto (fun n : ℕ => (⌊t * n⌋₊ : ℝ) / n) atTop (𝓝 t) :=
  (tendsto_nat_floor_mul_div_atTop p).comp tendsto_natCast_atTop_atTop

structure Pairing (M : Type) [CommMonoid M] where
  app : M → M → ℝ
  comm (X Y) : app X Y = app Y X
  mul (X Y Z) : app X (Y * Z) = app X Y + app X Z
  index (X Y) : app X X * app Y Y ≤ app X Y ^ 2

namespace Pairing
variable {M : Type} [CommMonoid M] (I : Pairing M)

theorem one (X) : I.app X 1 = 0 := by simpa using I.mul X 1 1

theorem pow (X Y) (n : ℕ) : I.app X (Y ^ n) = n * I.app X Y := by induction n <;> simp [*, one, pow_succ, mul, add_mul]

theorem prod (X) (s : Finset M) (f : M → M) : I.app X (∏ a ∈ s, f a) = ∑ a ∈ s, I.app X (f a) := by
  induction s using Finset.cons_induction <;> simp [*, one, mul]

def form : (M →₀ ℝ) →ₗ[ℝ] (M →₀ ℝ) →ₗ[ℝ] ℝ := Finsupp.linearCombination ℝ fun X => Finsupp.linearCombination ℝ (I.app X)

@[simp] theorem form_single (X Y) : I.form (.single X 1) (.single Y 1) = I.app X Y := by simp [form]

theorem form_eq (a b) : I.form a b = ∑ X ∈ a.support, ∑ Y ∈ b.support, a X * b Y * I.app X Y := by
  simp [form, Finsupp.linearCombination_apply, Finsupp.sum, Finset.mul_sum, mul_assoc]

theorem form_comm (a b) : I.form a b = I.form b a := by
  rw [form_eq, form_eq, Finset.sum_comm]
  congr! 3; exacts [mul_comm .., I.comm ..]

theorem index_of_nonneg {a b : M →₀ ℝ} (p : 0 ≤ a) (q : 0 ≤ b) : I.form a a * I.form b b ≤ I.form a b ^ 2 := by
  let W (a : M →₀ ℝ) (n : ℕ) := ∏ X ∈ a.support, X ^ ⌊a X * n⌋₊
  have t {a b} (p : 0 ≤ a) (q : 0 ≤ b) : Tendsto (fun n => I.app (W b n) (W a n) / n ^ 2) atTop (𝓝 (I.form a b)) := by
    rw [form_eq]
    refine (tendsto_finsetSum _ fun X _ => tendsto_finsetSum _ fun Y _ => ((tendsto_floor (p X)).mul (tendsto_floor (q Y))).mul_const _).congr fun n => ?_
    rw [prod, Finset.sum_div]
    congr! 1 with X
    rw [pow, I.comm _ X, prod, Finset.mul_sum, Finset.sum_div]
    congr! 1; rw [pow]; ring
  refine le_of_tendsto_of_tendsto' ((t p p).mul (t q q)) ((t p q).pow 2) fun n => ?_
  rw [div_pow, div_mul_div_comm, ← sq, mul_comm]
  gcongr; exact I.index ..

variable {H : M} (big : 0 < I.app H H) (nonneg : ∀ X Y, 0 ≤ I.app X Y)
include big nonneg

theorem form_index (a) : I.app H H * I.form a a ≤ I.form (.single H 1) a ^ 2 := by
  rw [← form_single] at *
  have p : 0 ≤ Finsupp.single H (1 : ℝ) := by simp
  generalize Finsupp.single H (1 : ℝ) = h at *
  have n {a b} (p : 0 ≤ a) (q : 0 ≤ b) : 0 ≤ I.form a b := by
    rw [form_eq]; exact Finset.sum_nonneg fun X _ => Finset.sum_nonneg fun Y _ => mul_nonneg (mul_nonneg (p X) (q Y)) (nonneg X Y)
  obtain ⟨u, z, lo, pos⟩ : ∃ u, 0 ≤ u ∧ (∀ X, h X + |a X| = u X) ∧ 0 < I.form u u := by
    have q : 0 ≤ a.mapRange abs abs_zero := fun X => by simp
    refine ⟨_, add_nonneg p q, by simp, ?_⟩
    simp only [map_add, LinearMap.add_apply]; linarith [n p q, n q p, n q q]
  have d : 0 < I.form u h ^ 2 := (mul_pos pos big).trans_le (I.index_of_nonneg z p)
  have k := I.index_of_nonneg z (b := (|I.form u h| + |I.form u a|) • u + (I.form u h • a - I.form u a • h)) fun X => by
    have := neg_abs_le (I.form u h * a X)
    have q : 0 ≤ h X := p X
    rw [abs_mul] at this
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, ← lo]
    nlinarith [le_abs_self (I.form u a), abs_nonneg (I.form u h), mul_nonneg (abs_nonneg (I.form u a)) (abs_nonneg (a X))]
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, I.form_comm a u,
    I.form_comm h u, I.form_comm a h] at k
  have : I.form u h ^ 2 * I.form a a + I.form u a ^ 2 * I.form h h ≤ 2 * I.form u h * I.form u a * I.form h a :=
    le_of_mul_le_mul_left (by linarith) pos
  refine le_of_mul_le_mul_left ?_ d
  linarith [mul_le_mul_of_nonneg_left this big.le, sq_nonneg (I.form u a * I.form h h - I.form u h * I.form h a)]

theorem exists_space : ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E) (_ : CompleteSpace E) (_ : LorentzAxis E) (f : M → E),
    (∀ X Y, f X ⬝ f Y = I.app X Y) ∧ Dense (Submodule.span ℝ (Set.range f) : Set E) ∧ ∃ t > (0 : ℝ), axis = t • f H := by
  obtain ⟨t, p, e⟩ : ∃ t > 0, t ^ 2 * I.app H H = 1 := ⟨(√(I.app H H))⁻¹, by positivity, by simp [big.le, big.ne']⟩
  let h := Finsupp.single H (1 : ℝ)
  have hh : I.form h h = I.app H H := I.form_single ..
  let c : PreInnerProductSpace.Core ℝ (M →₀ ℝ) :=
    { inner a b := 2 * t ^ 2 * I.form h a * I.form h b - I.form a b
      conj_inner_symm a b := by simp only [conj_trivial, I.form_comm a b]; ring
      re_inner_nonneg a := by
        have := mul_le_mul_of_nonneg_left (I.form_index big nonneg a) (sq_nonneg t)
        rw [← mul_assoc, e] at this
        simp only [RCLike.re_to_real]; linarith [sq_nonneg (t * I.form h a)]
      add_left a b c := by simp only [map_add, LinearMap.add_apply]; ring
      smul_left a b r := by simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, conj_trivial]; ring }
  let _ : SeminormedAddCommGroup (M →₀ ℝ) := InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℝ) (c := c)
  let _ : InnerProductSpace ℝ (M →₀ ℝ) := .ofCore c
  let j : (M →₀ ℝ) →L[ℝ] Completion (M →₀ ℝ) := Completion.toComplL
  have i (a b) : ⟪j a, j b⟫ = 2 * t ^ 2 * I.form h a * I.form h b - I.form a b := Completion.inner_coe a b
  have x (a) : ⟪t • j h, j a⟫ = t * I.form h a := by rw [real_inner_smul_left, i, hh]; linear_combination 2 * t * I.form h a * e
  let l : LorentzAxis (Completion (M →₀ ℝ)) := ⟨t • j h, by
    rw [norm_eq_sqrt_real_inner, real_inner_smul_right, x, hh, ← mul_assoc, ← sq, e, Real.sqrt_one]⟩
  refine ⟨Completion (M →₀ ℝ), inferInstance, inferInstance, inferInstance, l, fun X => j (.single X 1), fun X Y => ?_, ?_, t, p, rfl⟩
  · rw [dot_eq, show axis = t • j h from rfl, x, x, i, I.form_single X]; ring
  · refine Dense.mono ?_ Completion.denseRange_coe
    rintro _ ⟨a, rfl⟩
    change j a ∈ Submodule.span ℝ _
    induction a using Finsupp.induction_linear with
    | zero => simp
    | add a b x y => exact map_add j a b ▸ add_mem x y
    | single X r => rw [← Finsupp.smul_single_one, map_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨X, rfl⟩)

end Pairing
end SteinbergRankThree.Hodge.Fixed

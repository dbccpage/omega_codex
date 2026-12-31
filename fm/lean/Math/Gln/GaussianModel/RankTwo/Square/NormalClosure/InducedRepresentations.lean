import Gln.GaussianModel.RankTwo.Square.NormalClosure.ProfilePullback
import Gln.GaussianModel.Foundations.Zeros.HarmonicAnalysis.TestFunctions

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Zeros Filter Topology MeasureTheory Set
open scoped ContDiff Convolution

theorem contDiff_of_map_add {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] {M : ℝ → A} (c : Continuous M) (one : M 0 = 1)
    (add : ∀ s t, M (s + t) = M s * M t) : ContDiff ℝ ∞ M := by
  let b (n : ℕ) : ContDiffBump (0 : ℝ) := ⟨1 / (n + 1) / 2, 1 / (n + 1), by positivity, half_lt_self (by positivity)⟩
  obtain ⟨n, u, e⟩ := ((ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume) (φ := b) tendsto_one_div_add_atTop_nhds_zero_nat c 0).eventually
    (Units.isOpen.eventually_mem (by simp [one]))).exists
  convert ((b n).hasCompactSupport_normed.contDiff_convolution_left (μ := volume) (n := ⊤) (.lsmul ℝ ℝ) ((b n).contDiff_normed (μ := volume))
    c.locallyIntegrable).mul (contDiff_const (c := (↑u⁻¹ : A))) with t
  rw [Units.eq_mul_inv_iff_mul_eq, e, convolution_def, convolution_def, ← integral_const_mul_of_integrable]
  · simp [sub_eq_add_neg, add]
  · exact (b n).hasCompactSupport_normed.convolutionExists_left _ (b n).continuous_normed c.locallyIntegrable 0

namespace Integers.Theta.Over
variable {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} (O : Θ.Over) (σ : URep posFlow) {z u : O.Z}

instance : O.part.S.FiniteIndex := ⟨O.part.index ▸ Module.finrank_pos.ne'⟩
instance : Fintype (O.Z ⧸ O.part.S) := .ofFinite _

theorem phase_mem_S (m : z ∈ O.part.S) : O.Z.phase z ∈ O.part.S := mul_mem (O.real_mem_S _) m

open Classical in
def block (z : O.Z) : Matrix σ.ι σ.ι ℂ := if z ∈ O.part.S then σ.hom (posFlow.of (O.proj (O.Z.phase z))) else 0

theorem block_mul (m : u ∈ O.part.S) : O.block σ (z * u) = O.block σ z * O.block σ u := by
  by_cases n : z ∈ O.part.S <;> simp [block, mul_mem_cancel_right m, m, n, O.proj_mul, O.phase_mem_S, posFlow.of_add]

theorem block_inv : O.block σ z⁻¹ = star (O.block σ z) := by
  by_cases n : z ∈ O.part.S <;> simp [block, n, O.proj_inv, O.phase_mem_S, posFlow.of_neg, σ.unitary]

theorem block_out {a b : O.Z ⧸ O.part.S} (n : a ≠ (z * b.out : O.Z)) : O.block σ (a.out⁻¹ * z * b.out) = 0 :=
  ite_eq_right (by rwa [mul_assoc, ← QuotientGroup.eq, QuotientGroup.out_eq'])

open Classical in
theorem block_real (t) (a b : O.Z ⧸ O.part.S) : O.block σ (a.out⁻¹ * O.Z.real t * b.out) = if a = b then 1 else 0 := by
  split_ifs with e
  · rw [e, ← O.Z.real_comm]; simp [block, O.real_mem_S, Flow.phase_apply, Flow.real_neg]
  · exact O.block_out σ (by rwa [O.Z.real_comm, QuotientGroup.mk_mul_of_mem _ (O.real_mem_S t), QuotientGroup.out_eq'])

open Classical in
def induced : URep O.Z :=
  let f z : Matrix ((O.Z ⧸ O.part.S) × σ.ι) ((O.Z ⧸ O.part.S) × σ.ι) ℂ := .of fun a b => O.block σ (a.1.out⁻¹ * z * b.1.out) a.2 b.2
  have real t : f (O.Z.real t) = 1 := by ext ⟨a, i⟩ ⟨b, j⟩; by_cases e : a = b <;> simp [f, block_real, e, Matrix.one_apply]
  { ι := (O.Z ⧸ O.part.S) × σ.ι
    hom := ⟨⟨f, by simpa using real 0⟩, fun z u => by
      ext a b
      simp only [f, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
      simp only [← Matrix.mul_apply]
      rw [Fintype.sum_eq_single ((u * b.1.out : O.Z) : O.Z ⧸ O.part.S) fun c n => by simp [O.block_out σ n],
        ← O.block_mul σ (by rw [mul_assoc, ← QuotientGroup.eq, QuotientGroup.out_eq'])]
      simp [mul_assoc]⟩
    continuous := by
      have : Continuous (O.block σ) := .if (by simp [O.isClopen_S.frontier_eq]) (σ.continuous.comp (by fun_prop)) continuous_const
      exact continuous_matrix fun a b => (this.comp (by fun_prop)).matrix_elem _ _
    unitary z := by ext a b; simpa [f, mul_assoc] using congrFun₂ (O.block_inv σ (z := b.1.out⁻¹ * z * a.1.out)) a.2 b.2
    real := real }

theorem induced_char (z) : (O.induced σ).char z = ∑ a : O.Z ⧸ O.part.S, (O.block σ (a.out⁻¹ * z * a.out)).trace := Fintype.sum_prod_type _

theorem block_mem (M) : (fun z => (M * O.block σ z).trace) ∈ polys O.Z := by
  have k i j : (O.block σ · i j) ∈ polys O.Z := by
    let a : O.Z ⧸ O.part.S := default
    let τ := O.induced σ
    refine ⟨τ, τ.hom a.out⁻¹ * .single (show τ.ι from (a, j)) (show τ.ι from (a, i)) 1 * τ.hom a.out, funext fun z => ?_⟩
    rw [URep.coeff, mul_assoc, Matrix.trace_mul_cycle, ← map_mul, ← map_mul, Matrix.trace_mul_single, MulOpposite.op_one, one_smul]
    exact congrArg (O.block σ · i j) (by group)
  convert sum_mem (t := .univ) fun i _ => sum_mem (t := .univ) fun j _ => (polys O.Z).smul_mem (k j i) (M i j)
  simp [Matrix.trace, Matrix.mul_apply]

open scoped Matrix.Norms.Frobenius in
theorem pull_mem_tests_of_comp_mem {φ : Posn → ℝ} (m : φ ∘ posFlow.out ∈ flowTestFunctions posFlow) : O.pull φ ∈ flowTestFunctions O.Z := by
  suffices ∀ f ∈ flowTestFunctions posFlow, O.pull (f ∘ posFlow.of) ∈ flowTestFunctions O.Z from this _ m
  refine fun f m => Submodule.span_induction ?_ (O.pull_zero ▸ zero_mem _ : O.pull 0 ∈ _) (fun _ _ _ _ a b => O.pull_add ▸ add_mem a b)
    (fun c _ _ a => O.pull_smul ▸ Submodule.smul_mem _ c a) m
  rintro _ ⟨ψ, σ, M, d, k, rfl⟩
  let N t := σ.hom (posFlow.of (O.proj (O.Z.real t)))
  have n : ContDiff ℝ ∞ N := contDiff_of_map_add (σ.continuous.comp (by fun_prop)) (by simp [N]) fun s t => by
    simp [N, O.Z.real_add, O.proj_mul, O.real_mem_S, posFlow.of_add]
  convert sum_mem (t := .univ) fun i _ => sum_mem (t := .univ) fun j _ => flowTestFunctions.re_mem (φ := fun t => ψ t • N t i j)
    (d.smul ((Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap.contDiff.comp n)) k.smul_right (O.block_mem σ ((classDeg : ℂ) • M * .single i j 1))
  ext z
  have e (B : Matrix σ.ι σ.ι ℂ) : ∑ i, ∑ j, N (O.Z.pos z) i j * (M * Matrix.single i j 1 * B).trace = (M * N (O.Z.pos z) * B).trace := by
    conv_rhs => rw [Matrix.matrix_eq_sum_single (N _)]
    simp [Finset.mul_sum, Finset.sum_mul, Matrix.trace_mul_cycle M, Matrix.trace_mul_single, mul_comm]
  simp only [Finset.sum_apply, ← Complex.re_sum, smul_mul_assoc, Matrix.trace_smul, mul_smul_comm, ← Finset.smul_sum, e]
  by_cases s : z ∈ O.part.S; swap; simp [pull, block, s]
  rw [block, ite_eq_left s, mul_assoc, ← map_mul, ← posFlow.of_add, ← O.proj_mul (O.real_mem_S _) (O.phase_mem_S s)]
  simp [O.pull_of_mem s, O.proj_fst s, mul_left_comm]

end RankTwoForms.Integers.Theta.Over

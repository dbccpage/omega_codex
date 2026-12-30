import Gln.GaussianModel.SteinbergForms.TrueCovers.Infinity.CayleyOnFactor
import Gln.GaussianModel.SteinbergForms.Automorphic.StandardLFunction.TestFunctions
import Gln.GaussianModel.FiniteCovers.CuspForms.DerivativesAtInfinity
import Gln.GaussianModel.RankTwo.Automorphic.StandardLFunction.Casimir

noncomputable section
namespace SteinbergForms.Actual.Infinity
open NumberField GaussianFoundations.Ideles Analysis.Standard Cayley ComplexConjugate
open Automorphic.Tate (psi)
open Automorphic.Vectors (embAt)
open ComplexEmbedding (conjugate)
open scoped Classical

variable [Datum] {σ τ : F →+* ℂ}

def value (σ : F →+* ℂ) : Adele F →+* ℂ := (embAt σ).toRingHom.comp arch

def complexExtendByZero (σ : F →+* ℂ) (z : ℂ) : Adele F := withArch (FiniteCoverTheory.Statement.atEmbedding σ z) 0

theorem value_apply (r) : value σ r = embAt σ (arch r) := rfl
theorem value_conjugate (r) : value (conjugate σ) r = conj (value σ r) := Automorphic.Vectors.embAt_conjugate ..
theorem continuous_value : Continuous (value σ) := (embAt σ).toLinearMap.continuous_of_finiteDimensional.comp continuous_arch
theorem conjugate_ne (σ : F →+* ℂ) : conjugate σ ≠ σ := IsTotallyComplex.complexEmbedding_not_isReal σ

theorem value_singleAdele (z) : value τ (complexExtendByZero σ z) = (if τ = σ then z else 0) + if τ = conjugate σ then conj z else 0 := by
  simp [value_apply, complexExtendByZero, FiniteCoverTheory.Forms.embAt_atEmbedding]

@[simp] theorem eval_place_singleAdele_eq_zero (v : Place F) (z) : ev v (complexExtendByZero σ z) = 0 := by simp [complexExtendByZero]
theorem mul_complexExtendByZero (r z) : r * complexExtendByZero σ z = complexExtendByZero σ (value σ r * z) := Adele.ext (by simp [complexExtendByZero, value_apply, FiniteCoverTheory.Forms.mul_atEmbedding]) (by simp)

theorem additiveChar_singleAdele (z) : (psi (complexExtendByZero σ z) : ℂ) = (2 * Real.pi * Complex.I * (2 * z.re)).exp := by
  have this (τ) : embAt τ (FiniteCoverTheory.Statement.atEmbedding σ z) = _ := .trans (by simp [value_apply, complexExtendByZero]) (value_singleAdele (σ := σ) (τ := τ) z)
  rw [complexExtendByZero, Automorphic.Tate.psi_withArch, Real.fourierChar_apply]; push_cast
  simp [Automorphic.Vectors.tr_eq_sum_embAt, this, Finset.sum_add_distrib, Complex.add_conj, mul_right_comm]

def height (x : AlgebraAdeles) : ℝ := mixedEmbedding.norm (arch (reducedNorm₂ x))

theorem prod_value (x : AlgebraAdeles) : ∏ σ, value σ (reducedNorm₂ x) = height x := by
  rw [height, ← Automorphic.Standard.prod_norm_embAt, Complex.ofReal_prod]
  simp only [← Finset.prod_fiberwise (ι := F →+* ℂ) .univ InfinitePlace.mk]
  refine Fintype.prod_congr _ _ fun w => ?_
  have : ({σ | .mk σ = w} : Finset _) = {w.embedding, conjugate w.embedding} := Finset.ext fun σ => by
    simpa [eq_comm] using InfinitePlace.mk_eq_iff (φ := w.embedding) (ψ := σ)
  simp only [this, Finset.prod_pair (conjugate_ne _).symm, ← value_apply, value_conjugate, Complex.mul_conj', Complex.norm_conj, sq]

theorem size_eq_height {g : AlgebraAdelesˣ} (h : ∀ v, ‖ev v (reducedNorm₂ g.1)‖ = 1) : size g = height g := by simp [size, inorm_eq, h, height]

structure Factor (σ : F →+* ℂ) extends Corner n ℂ AlgebraAdeles where
  mat_algebraMap (r) : mat (algebraMap (Adele F) _ r) = algebraMap _ _ (value σ r)
  emb_mat (x) : emb (mat x) = complexExtendByZero σ 1 • x

theorem exists_factor (e : Mat ℂ →ₙ+* AlgebraAdeles) (h : ∀ z, e (algebraMap ℂ _ z) = algebraMap _ _ (complexExtendByZero σ z)) : ∃ c : Factor σ, c.emb = e := by
  let := σ.toAlgebra
  let p : AlgebraAdeles →+* Alg D ℂ := Alg.map ⟨value σ, fun a => (congrArg _ (arch_algebraMap a)).trans (Automorphic.Vectors.embAt_embedding σ a)⟩
  have coords (x i) : Alg.coords (p x) i = value σ (Alg.coords x i) := Alg.repr_map ..
  have scalar (r) : p (algebraMap (Adele F) _ r) = algebraMap _ _ (value σ r) := Alg.map_algebraMap ..
  have comm (z) : p (e (algebraMap ℂ _ z)) = algebraMap _ _ z := by rw [h, scalar, value_singleAdele]; simp [(conjugate_ne σ).symm]
  let ρ : Mat ℂ →ₐ[ℂ] Alg D ℂ :=
    { toFun A := p (e A), map_one' := by simpa using comm 1, map_mul' := by simp, map_zero' := by simp, map_add' := by simp, commutes' := comm }
  have := (Alg.basis D ℂ).repr.toEquiv.nontrivial
  obtain ⟨E, eq⟩ : ∃ E : Mat ℂ ≃ₐ[ℂ] Alg D ℂ, ∀ A, p (e A) = E A := ⟨.ofBijective ρ ⟨ρ.toRingHom.injective,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := ρ.toLinearMap) (by simp [Module.finrank_matrix, sq])).1 ρ.toRingHom.injective⟩, fun _ => rfl⟩
  have entry (A i) : Alg.coords (e A) i = complexExtendByZero σ (Alg.coords (E A) i) := by
    conv_lhs => rw [← one_mul A, map_mul, ← map_one (algebraMap ℂ (Mat ℂ)), h, ← Algebra.smul_def]
    rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm, mul_complexExtendByZero, mul_one, ← coords, eq]
  have back (x) : e (E.symm (p x)) = complexExtendByZero σ 1 • x := Alg.coords.injective <| funext fun i => by
    rw [entry, E.apply_symm_apply, coords, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm, mul_complexExtendByZero, mul_one]
  have cont : Continuous (complexExtendByZero σ) := continuous_withArch (LinearMap.continuous_of_finiteDimensional (𝕜 := ℝ) ⟨⟨FiniteCoverTheory.Statement.atEmbedding σ, FiniteCoverTheory.Forms.atEmbedding_add⟩,
    fun c z => by simp only [RingHom.id_apply, Algebra.smul_def, FiniteCoverTheory.Forms.mul_atEmbedding, AlgHom.commutes]⟩) continuous_const
  refine ⟨⟨⟨e, E.symm.toRingHom.comp p, by simp [eq], fun x A => ?_, ?_,
    (IsModuleTopology.continuous_of_linearMap E.symm.toLinearMap).comp (Alg.continuous_map continuous_value)⟩, by simp [scalar], back⟩, rfl⟩
  · have a := back (e A); have b := back (x * e A)
    simp only [map_mul p, map_mul E.symm, eq, E.symm_apply_apply] at a b
    exact (congrArg _ a).trans ((mul_smul_comm ..).trans b.symm)
  · exact (Alg.coords (B := D) (R := Adele F)).comp_continuous_iff.1 <| continuous_pi fun i => (cont.comp ((continuous_apply i).comp
      ((Alg.coords (B := D) (R := ℂ)).toLinearMap ∘ₗ E.toLinearMap).continuous_of_finiteDimensional)).congr fun A => (entry A i).symm

namespace Factor
variable (c : Factor σ) {f : Frame}

theorem det_mat (x) : (c.mat x).det = value σ (reducedNorm₂ x) := det_eq_reducedNorm₂ _ _ c.mat_algebraMap x
theorem emb_eq (A) : c.emb A = complexExtendByZero σ 1 • c.emb A := by rw [← c.emb_mat, c.mat_emb]

theorem reducedTrace_embedding (A) : trd (c.emb A) = complexExtendByZero σ A.trace := by
  rw [emb_eq, map_smul, smul_eq_mul, mul_comm, mul_complexExtendByZero, ← trace_eq_reducedTrace₂ _ _ c.mat_algebraMap, c.mat_emb, mul_one]

theorem emb_mem (N A) : c.emb A ∈ lattice f N := by
  rw [emb_eq]; exact ⟨mem_order.2 fun v h => by rw [mat_smul, eval_place_singleAdele_eq_zero, zero_smul]; exact zero_mem _, by simp⟩

theorem unit_mem (y) : c.unit y ∈ core f :=
  have k (y) : (c.unit y).1 ∈ order f := add_mem (one_mem _) (c.emb_mem 0 _).1
  ⟨k y, k y⁻¹⟩

theorem map_reducedNorm_unit_eq_one {R : Type} [CommRing R] (φ : Adele F →+* R) (z : φ (complexExtendByZero σ 1) = 0) (y) : φ (reducedNorm₂ (c.unit y).1) = 1 := by
  let := (φ.comp (algebraMap F _)).toAlgebra
  refine (reducedNorm_map₃ (⟨φ, fun _ => rfl⟩ : Adele F →ₐ[F] R) _).symm.trans ?_
  rw [c.val_unit, emb_eq]; simp [z]

theorem value_unit (y) : value τ (reducedNorm₂ (c.unit y).1) = (if τ = σ then y.1.det else 1) * if τ = conjugate σ then conj y.1.det else 1 := by
  obtain rfl | a := eq_or_ne τ σ
  · simp [← c.det_mat, (conjugate_ne τ).symm]
  obtain rfl | b := eq_or_ne τ (conjugate σ)
  · simp [value_conjugate, ← c.det_mat, a]
  · simpa [a, b] using c.map_reducedNorm_unit_eq_one (value τ) (by simp [value_singleAdele, a, b]) y

theorem size_unit (y) : size (c.unit y) = ‖y.1.det‖ ^ 2 := Complex.ofReal_injective <| by
  rw [size_eq_height fun v => by rw [c.map_reducedNorm_unit_eq_one _ (eval_place_singleAdele_eq_zero ..), norm_one], ← prod_value]
  simp only [value_unit, Finset.prod_mul_distrib]; simp [Complex.mul_conj']

theorem exists_mat : ∃ p : Inf → Mat ℂ, Continuous p ∧ ∀ x, c.mat x = p (comp arch (x - 1)) := by
  have := (embAt σ).toLinearMap.continuous_of_finiteDimensional
  refine ⟨fun u => 1 + ∑ i, embAt σ (u i) • c.mat (Alg.basis D _ i), .const_add (continuous_finsetSum _ fun i _ => (this.comp (continuous_apply i)).smul continuous_const) 1,
    fun x => eq_add_of_sub_eq' ?_⟩
  conv_lhs => rw [← map_one c.mat, ← map_sub, ← (Alg.basis D _).sum_repr (x - 1)]
  simp only [map_sum, Alg.hom_smul _ _ c.mat_algebraMap]; rfl

variable {c} {φ : AlgebraAdelesˣ → ℂ} {e : Fin n → ℂ} (h : Statement.HasExponents c.emb φ e)
include h

theorem twist_value (ne : τ ≠ σ) : Statement.HasExponents c.emb (fun g => value τ (reducedNorm₂ g.1) * φ g) e := by
  have k : Shifts (fun z : ℂ => if τ = conjugate σ then conj z else 1) 0 := by split; exacts [shifts_conj, shifts_one]
  simpa only [mul_comm, add_zero] using c.twist h k (χ := fun g => value τ (reducedNorm₂ g.1)) fun g y => by
    simp only [Units.val_mul, map_mul, value_unit, ne, ite_false, one_mul]

theorem twist_size (s : ℂ) : Statement.HasExponents c.emb (fun g => φ g * (size g : ℂ) ^ s) (e · + s) := c.twist h (shifts_norm s) fun g y => by
  rw [map_mul, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (size_pos _).le (size_pos _).le, size_unit, Complex.finrank_real_complex]

theorem translate (x) : Statement.HasExponents c.emb (fun g => φ (x * g)) e := c.hasExponents_iff.2 fun g =>
  (c.hasExponents_iff.1 h (x * g)).congr (.of_forall fun _ => by simp only [Statement.around, mul_assoc])

end Factor
end SteinbergForms.Actual.Infinity

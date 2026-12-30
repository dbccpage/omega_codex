import Gln.GaussianModel.RationalPoints.Duality.CompactOperators
import Gln.GaussianModel.RationalPoints.Duality.SeparatingTestFunctions
import Gln.GaussianModel.RationalPoints.Duality.CupProduct

noncomputable section
namespace GaussianFoundations.Points.UnitaryFlowRepresentation
open Zeros ComplexConjugate Submodule Set
open scoped InnerProductSpace Matrix
variable {Z : Flow} {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {R : UnitaryFlowRepresentation Z H} {S : Spectrum Z}
  {cls : X → H} {Ω : X → X → X → X → ℂ} {ι κ : Type} {ψ : Z → ℝ}

def gram (u v : ι → H) : Matrix ι ι ℂ := .of fun j l => ⟪u j, v l⟫_ℂ

variable [Fintype κ]

theorem gram_mix (x y : Matrix κ ι ℂ) (u v : κ → H) : gram (mix xᵀ u) (mix yᵀ v) = xᴴ * gram u v * y := by
  ext j l
  simp only [gram, Matrix.of_apply, Matrix.mul_apply]
  rw [mix_apply yᵀ, inner_sum]
  simp [mix_apply, inner_smul_right, sum_inner, inner_smul_left, mul_comm, Finset.mul_sum, mul_left_comm]

variable [Fintype ι]

theorem Hodge.trace_le (h : R.Hodge S cls Ω) (m : ψ ∈ flowTestFunctions Z) (p : 0 ≤ ψ) (P : κ → X) (D : Matrix κ κ ℂ) :
    2 * (gram (R.op ψ ∘ cls ∘ P) (cls ∘ P) * D).trace.re ≤
      traceSq S.τ ψ + 2 * (gram (cls ∘ P) (cls ∘ P) * (Dᴴ * gram (cls ∘ P) (cls ∘ P)) * D).trace.re := by
  have a := h.nonneg P P (fun j l => D l j) m p
  have e : ∑ j, ∑ l, ∑ k, ∑ m, D l j * conj (D m k) * (⟪cls (P j), cls (P k)⟫_ℂ * ⟪cls (P m), cls (P l)⟫_ℂ) =
      (gram (cls ∘ P) (cls ∘ P) * (Dᴴ * gram (cls ∘ P) (cls ∘ P)) * D).trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    congr! 4
    simp [gram]; ring
  have b := h.nonneg_zero P P (fun j l => Complex.I * D l j)
    (x := (gram (cls ∘ P) (cls ∘ P) * (Dᴴ * gram (cls ∘ P) (cls ∘ P)) * D).trace - ∑ j, ∑ l, ∑ k, ∑ m, D l j * D m k * Ω (P j) (P k) (P l) (P m)) (by
      simp only [← e, ← Finset.sum_sub_distrib, map_mul, Complex.conj_I]
      congr! 4
      ring_nf; simp; ring)
  rw [e, show ∑ j, ∑ l, D l j * ⟪R.op ψ (cls (P j)), cls (P l)⟫_ℂ = (gram (R.op ψ ∘ cls ∘ P) (cls ∘ P) * D).trace by
    simp [Matrix.trace, Matrix.mul_apply, gram, mul_comm]] at a
  rw [Complex.sub_re] at b
  linarith

variable [CompleteSpace H]

theorem Hodge.bessel (h : R.Hodge S cls Ω) (i : R.Imitates cls) : R.Bessel S := by
  classical
  intro ψ m p ι _ u o
  obtain ⟨C, dense, i⟩ := i
  have b := flowTestFunctions.isBdd m
  have key (x : (ι → H) × (ι → H)) : 2 * (gram (R.opL b ∘ x.1) x.2).trace.re ≤ traceSq S.τ ψ + 2 * (gram x.1 x.1 * gram x.2 x.2).trace.re := by
    have d := dense_pi (univ : Set ι) fun _ _ => dense
    refine (d.prod d).induction (P := fun x => 2 * (gram (R.opL b ∘ x.1) x.2).trace.re ≤ traceSq S.τ ψ + 2 * (gram x.1 x.1 * gram x.2 x.2).trace.re) ?_
      (isClosed_le (by simp only [gram, Matrix.trace, Matrix.diag, Matrix.of_apply, Function.comp]; fun_prop)
        (by simp only [gram, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply]; fun_prop)) x
    rintro ⟨u, v⟩ ⟨hu, hv⟩
    obtain ⟨s, sub, sp⟩ := subset_span_finite_of_subset_span (R := ℂ) (s := C) (t := Finset.univ.image (Sum.elim u v))
      (by simpa [range_subset_iff] using And.intro hu hv)
    obtain ⟨n, w, e⟩ := s.finite_toSet.fin_embedding
    simp only [← e, Finset.coe_image, Finset.coe_univ, image_univ, range_subset_iff, SetLike.mem_coe, mem_span_range_iff_exists_fun] at sub sp
    choose c hc using sp
    obtain ⟨x, rfl⟩ : ∃ x : Matrix _ ι ℂ, mix xᵀ w = u := ⟨.of fun k j => c (.inl j) k, funext fun j => (mix_apply ..).trans (hc (.inl j))⟩
    obtain ⟨y, rfl⟩ : ∃ y : Matrix _ ι ℂ, mix yᵀ w = v := ⟨.of fun k j => c (.inr j) k, funext fun j => (mix_apply ..).trans (hc (.inr j))⟩
    obtain ⟨P, same⟩ := i n w sub
    have le := h.trace_le m p P (y * xᴴ)
    rw [show gram (cls ∘ P) (cls ∘ P) = gram w w by ext j l; simpa [gram] using same 1 j l,
      show gram (R.op ψ ∘ cls ∘ P) (cls ∘ P) = gram (R.opL b ∘ w) w by ext; simp [gram, R.op_inner b, same]] at le
    simp only [show R.opL b ∘ mix xᵀ w = mix xᵀ (R.opL b ∘ w) by ext; simp [-opL_apply, mix_apply], gram_mix, Matrix.mul_assoc,
      Matrix.trace_mul_comm xᴴ]
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc] using le
  have := key (u, fun j => ((2⁻¹ : ℝ) : ℂ) • R.op ψ (u j))
  rw [show gram u u = 1 from Matrix.ext (orthonormal_iff_ite.1 o), one_mul] at this
  simp only [gram, Matrix.trace, Matrix.diag, Matrix.of_apply, Function.comp, opL_apply, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    ← Finset.mul_sum, Complex.re_ofReal_mul, Complex.re_sum, show ∀ v : H, (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ)] at this
  linarith

namespace Bessel
variable (B : R.Bessel S) {σ : URep Z} (h : σ.Irreducible) {t : ℝ} {k k' : ℕ}
include B h

theorem family_le {u : ι → H} (f : R.Family σ t k u) : k ≤ weight σ t * S.m σ.char t := by
  have := peak S h t (a := k) (b := k * σ.dim / 2) fun ψ m p => by
    have : ∑ j, 2 * (⟪R.op ψ (u j), u j⟫_ℂ).re ≤ ∑ j, (‖R.op ψ (u j)‖ ^ 2 + 1) := Finset.sum_le_sum fun j _ => by
      have := sq_nonneg ‖R.op ψ (u j) - u j‖
      rw [norm_sub_sq (𝕜 := ℂ), f.1.1, RCLike.re_to_complex] at this
      linarith
    rw [← Finset.mul_sum, f.trace_op (flowTestFunctions.isBdd m), Finset.sum_add_distrib, Finset.sum_const, nsmul_one, Finset.card_univ, f.card] at this
    linarith [B m p f.1]
  exact le_of_mul_le_mul_right (by linarith) (Nat.cast_pos.2 h.dim_pos)

theorem finite (t) : ∃ k : ℕ, R.mult σ t = k := Cardinal.lt_aleph0.1 <| not_le.1 fun le => by
  obtain ⟨k, lt⟩ := exists_nat_gt (weight σ t * S.m σ.char t)
  obtain ⟨u, f, -⟩ := exists_family (k := k) h (Cardinal.natCast_le_aleph0.trans le)
  exact lt.not_ge (B.family_le h f)

theorem add_le (e : R.mult σ t = k) (e' : R.mult σ.bar (-t) = k') : k + k' ≤ 2 * S.m σ.char t := by
  obtain ⟨ι, _, n, u, two, f, -⟩ := exists_family_pair h e e'
  rify at two
  exact le_of_mul_le_mul_left (a := (weight σ t : ℝ)) (by linarith [B.family_le h f]) (by unfold weight; positivity)

end Bessel
end GaussianFoundations.Points.UnitaryFlowRepresentation

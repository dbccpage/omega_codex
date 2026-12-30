import Gln.GaussianModel.Foundations.Zeros.Margin.Long

noncomputable section
namespace GaussianFoundations.Zeros
open MeasureTheory Matrix ComplexConjugate
open Complex (I)
open scoped ComplexOrder
variable {Z : Flow} {σ ρ : URep Z} {S : Spectrum Z}

namespace Margins

def poly (σ : URep Z) (P : Matrix σ.ι σ.ι ℂ) : Z → ℂ := ∑ q : σ.ι × σ.ι, (σ.dim * P q.1 q.2) • star (σ.hom · q.1 q.2)

theorem poly_mem (P) : poly σ P ∈ polys Z := sum_mem fun _ _ => SMulMemClass.smul_mem _ (star_mem (σ.entry_mem ..))

private theorem mean_poly_apply (P i j) :
    ρ.mean (poly σ P) i j = ∑ q : σ.ι × σ.ι, σ.dim * P q.1 q.2 * ∫ g, ρ.hom g i j * conj (σ.hom g q.1 q.2) ∂haar Z := by
  simp only [← integral_const_mul]
  rw [← integral_finsetSum _ fun _ _ => integrable_haar (by fun_prop)]
  simp [URep.mean_apply, poly, Finset.sum_mul, mul_assoc, mul_comm (ρ.hom _ i j)]

theorem mean_poly (h : σ.Irreducible) (P) : σ.mean (poly σ P) = P := by
  ext; simp [mean_poly_apply, h.schur, Fintype.sum_prod_type, ite_and, ← div_eq_mul_inv, h.dim_pos.ne']

theorem mean_poly_ne (h : σ.Irreducible) (k : ρ.Irreducible) (n : ρ.char ≠ σ.char) (P) : ρ.mean (poly σ P) = 0 := by
  ext; simp [mean_poly_apply, k.schur_ne h n]

theorem mean_star (p) : ρ.mean (star p) = (ρ.bar.mean p).map conj := by ext; simp [URep.mean, ← integral_conj]

theorem mean_star_poly_ne (h : σ.Irreducible) (k : ρ.Irreducible) (n : ρ.char ≠ star σ.char) (P) : ρ.mean (star (poly σ P)) = 0 := by
  rw [mean_star, mean_poly_ne h k.bar fun e => n (by simp [← e])]; simp

open scoped Classical in
theorem exists_nat (H : ThetaNonneg S.τ) (h : σ.Irreducible) (t : ℝ) (P Q) (p : IsStarProjection Q)
    (e : P + (if t = -t then σ.mean (star (poly σ P)) else 0) = Q) :
    ∃ n : ℕ, Finset.card {(σ.char, t), (star σ.char, -t)} * (S.m σ.char t * Q.trace.re) / 2 = n := by
  obtain ⟨C, le⟩ := polys.bdd (poly_mem P)
  obtain ⟨f, a⟩ := exists_approaches ![t, -t, 0] ![poly σ P, star (poly σ P), fun _ => (2 * C : ℝ)]
    (fun k => by fin_cases k; exacts [poly_mem P, star_mem (poly_mem P), (polys Z).algebraMap_mem _]) fun z => by
      have l : ‖Complex.exp (-(t * Z.pos z * I)) * poly σ P z‖ ≤ C := by simpa [Complex.norm_exp] using le z
      have := Complex.zero_le_real.2 (show 0 ≤ 2 * (Complex.exp (-(t * Z.pos z * I)) * poly σ P z).re + 2 * C by
        linarith [abs_le.1 ((Complex.abs_re_le_norm _).trans l)])
      rw [Complex.ofReal_add, ← Complex.add_conj] at this
      simpa [Fin.sum_univ_three, ← Complex.exp_conj] using this
  by_cases one : σ.char = 1 ∧ t = 0
  · exact ⟨0, by simp [one, show S.m 1 0 = 0 from not_not.1 fun n => zero_notMem_zetaZeros (ordinates_one S ⟨1, by simp, n⟩)]⟩
  have const {ρ : URep Z} (i : ρ.Irreducible) {s : ℝ} (n : ¬ (ρ.char = 1 ∧ s = 0)) (c) : (if s = 0 then ρ.mean (fun _ => c) else 0) = 0 :=
    ite_eq_right_iff.2 fun e => i.mean_one (fun k => n ⟨k, e⟩) c
  simp only [Fin.sum_univ_three] at a
  have := Approaches.exists_nat (c := fun ρ s => (if s = t then ρ.mean (poly σ P) else 0) + (if s = -t then ρ.mean (star (poly σ P)) else 0) +
    if s = 0 then ρ.mean fun _ => (2 * C : ℝ) else 0) a H (σ := σ) (t := t)
  simp only [↓reduceIte, mean_poly h, e, const h one, add_zero] at this
  refine this p fun ρ i s n x y => ?_
  rw [const i fun e => zero_notMem_zetaZeros (ordinates_one S ⟨_, by simpa using e.1, e.2 ▸ n⟩),
    ite_eq_right_iff.2 fun e => mean_poly_ne h i (by simpa [e] using x) P,
    ite_eq_right_iff.2 fun e => mean_star_poly_ne h i (by simpa [e] using y) P]
  simp

section
variable {ι : Type} [Fintype ι]

def proj (v : ι → ℂ) : Matrix ι ι ℂ := (star v ⬝ᵥ v)⁻¹ • vecMulVec v (star v)

theorem isStarProjection_proj (v : ι → ℂ) : IsStarProjection (proj v) :=
  ⟨by simp [IsIdempotentElem, proj, vecMulVec_mul_vecMulVec, smul_smul]; congr 1; field_simp,
    by rw [IsSelfAdjoint, proj, star_smul, star_inv₀, ← star_dotProduct, star_eq_conjTranspose]; simp⟩

theorem trace_proj {v : ι → ℂ} (n : v ≠ 0) : (proj v).trace = 1 := by simp [proj, dotProduct_comm v, n]

end

section
variable (h : σ.Irreducible) {U : Matrix σ.ι σ.ι ℂ} (u : Uᴴ * U = 1) (e : ∀ z, (σ.hom z).map conj = U * σ.hom z * Uᴴ)
include h u e

theorem mean_star_proj (r : ℝ) (v) : σ.mean (star (poly σ (r • proj v))) = r • proj (star (U *ᵥ v)) := by
  have key (P) : σ.bar.mean (poly σ P) = U * P * Uᴴ := by
    have := polys.continuous (poly_mem P)
    conv_rhs => rw [← mean_poly h P]
    change matrixIntegral₂ _ (fun g : Z.ker => poly σ P g • (σ.hom g).map conj) = U * matrixIntegral₂ _ (fun g : Z.ker => poly σ P g • σ.hom g) * _
    rw [mul_matrixIntegral (integrable_entries (by fun_prop)), matrixIntegral_mul (integrable_entries (by fun_prop))]; simp [e]
  have : U * (r • proj v) * Uᴴ = r • proj (U *ᵥ v) := by simp [proj, mul_vecMulVec, vecMulVec_mul, star_mulVec, dotProduct_mulVec, u]
  rw [mean_star, key, this]
  ext; simp [proj, vecMulVec_apply, dotProduct]

theorem exists_vector : ∃ v ≠ 0, star (U *ᵥ v) = v ∨ U *ᵥ v ⬝ᵥ v = 0 := by
  have c (z) : (σ.hom z).map conj * U = U * σ.hom z := by simp [e, mul_assoc, u]
  have d (z) : σ.hom z * U.map conj = U.map conj * (σ.hom z).map conj := by simpa [Function.comp_def] using congr($(c z).map conj)
  obtain ⟨a, k⟩ := h.2 (U.map conj * U) fun z => by rw [commute_iff_eq, mul_assoc, ← c, ← mul_assoc, ← d, mul_assoc]
  obtain ⟨v, n⟩ : ∃ v : σ.ι → ℂ, v ≠ 0 := have := h.1; exists_ne 0
  have s (w) : star (U *ᵥ star w) = U.map conj *ᵥ w := by ext; simp [mulVec, dotProduct]
  have J : star (U *ᵥ star (U *ᵥ v)) = a • v := by simp [s, k, smul_mulVec]
  by_cases z : U *ᵥ v ⬝ᵥ v = 0
  · exact ⟨v, n, .inr z⟩
  obtain rfl : a = 1 := (mul_eq_right₀ z).1 <| by
    have := congr($J ⬝ᵥ U *ᵥ v)
    rw [star_mulVec, star_star, ← dotProduct_mulVec, mulVec_mulVec, u] at this
    simpa [dotProduct_comm v] using this.symm
  by_cases w : star (U *ᵥ v) = -v
  · exact ⟨I • v, by simpa, .inl (by simp [mulVec_smul, w])⟩
  · exact ⟨star (U *ᵥ v) + v, by simpa [add_eq_zero_iff_eq_neg], .inl (by simp [mulVec_add, J, add_comm])⟩

theorem even_of_fixed (H : ThetaNonneg S.τ) (c : star σ.char = σ.char) {v} (n : v ≠ 0) (f : star (U *ᵥ v) = v) : ∃ n : ℕ, S.m σ.char 0 = 2 * n := by
  refine (exists_nat H h 0 ((2⁻¹ : ℝ) • proj v) _ (isStarProjection_proj v) ?_).imp fun k l => ?_
  · rw [mean_star_proj h u e, f]; simp; module
  · simp [c, trace_proj n] at l; linarith

end
end Margins

open Margins

theorem Spectrum.integral_of_thetaNonneg (H : ThetaNonneg S.τ) : S.Integral := fun χ t => by
  classical
  by_cases z : S.m χ t = 0
  · exact ⟨0, by simpa⟩
  obtain ⟨σ, h : σ.Irreducible, rfl⟩ := S.irr z
  by_cases c : (σ.char, t) = (star σ.char, -t)
  swap
  · obtain ⟨v, n⟩ : ∃ v : σ.ι → ℂ, v ≠ 0 := have := h.1; exists_ne 0
    simpa [Finset.card_pair c, trace_proj n] using exists_nat H h t (proj v) _ (isStarProjection_proj v)
      (add_eq_left.2 (ite_eq_right_iff.2 fun e => mean_star_poly_ne h h (fun k => c (Prod.ext k e)) _))
  obtain rfl : t = 0 := by linarith [(Prod.mk.inj c).2]
  replace c := (Prod.mk.inj c).1.symm
  obtain ⟨U, u, e⟩ := h.bar.exists_unitary h (σ.bar_char.trans c)
  obtain ⟨v, n, f | o⟩ := exists_vector h u e
  · obtain ⟨k, l⟩ := even_of_fixed h u e H c n f
    exact ⟨2 * k, by simpa⟩
  have n' : star (U *ᵥ v) ≠ 0 := star_ne_zero.2 fun k => n (by simpa [u] using congr(Uᴴ *ᵥ $k))
  have := exists_nat H h 0 ((1 : ℝ) • proj v) _ ((isStarProjection_proj (star (U *ᵥ v))).add (isStarProjection_proj v)
    (by simp [proj, vecMulVec_mul_vecMulVec, o])) (by rw [mean_star_proj h u e]; simp [add_comm])
  simpa [c, trace_proj n, trace_proj n', one_add_one_eq_two] using this

theorem Spectrum.even_of_thetaNonneg (H : ThetaNonneg S.τ) (h : σ.Irreducible) (real : ∀ z i j, (σ.hom z i j).im = 0) :
    ∃ n : ℕ, S.m σ.char 0 = 2 * n := by
  have := h.1
  simp only [← Complex.conj_eq_iff_im] at real
  exact even_of_fixed h (U := 1) (by simp) (fun z => by ext; simp [real]) H (by ext; simp [URep.char, Matrix.trace, real]) one_ne_zero (by simp)

end GaussianFoundations.Zeros

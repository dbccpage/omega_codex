import Gln.GaussianModel.QuaternionForms.Cone.WeightTwoForms.LocalTerms
import Gln.GaussianModel.QuaternionForms.Cone.ExplicitFormula.LocalTerms

noncomputable section
namespace QuaternionForms.Cone
open GaussianFoundations Zeros LFun Statement Motives.Conductors MeasureTheory Set Filter Forms
variable {Z : Flow} {κ : Measure Z} {σ : URep Z} {a : ℝ → ℂ} {θ : ℕ → Z} {c : ℕ → ℂ} {N : ℕ}

def HasForm (κ : Measure Z) (c : ℕ → ℂ) : Prop := ∃ (σ : URep Z) (θ : ℕ → Z), 0 < σ.dim ∧ CrossesAt κ σ θ ∧
  ∀ᶠ q : ℕ in atTop, q.Prime → ∀ z ∈ (σ.hom (θ q)).charpoly.roots, z + z⁻¹ = c q / √q

open scoped Matrix.Norms.L2Operator in
theorem add_star_eq {ι : Type} [Fintype ι] [DecidableEq ι] {U : Matrix ι ι ℂ} (u : U ∈ unitary _) {t : ℂ} (h : ∀ z ∈ U.charpoly.roots, z + z⁻¹ = t) :
    U + star U = t • 1 := by
  have := isStarNormal_of_mem_unitary u
  have e := cfc_congr (a := U) (f := fun z : ℂ => z + star z) (g := fun _ => t) fun z m => by
    rw [← h z ((Polynomial.mem_roots U.charpoly_monic.ne_zero).2 (Matrix.mem_spectrum_iff_isRoot_charpoly.1 m)),
      Complex.inv_eq_conj (spectrum.norm_eq_one_of_unitary u m)]; rfl
  rwa [cfc_add .., cfc_id' .., cfc_star_id .., cfc_const .., Algebra.algebraMap_eq_smul_one] at e

theorem HasForm.exists_even {S} (f : HasForm κ c) (h : IsCrossing κ S) (w : WeightTwo c N) : ∃ (σ : URep Z) (a : ℝ → ℂ), 0 < σ.dim ∧ IsTerms κ σ a ∧
    Forms.Even (a + star a) ∧ ∀ᶠ q in atTop, q.Prime → ∀ s : ℂ, 1 < s.re → factorAt (a + star a) q s = (euler c N q s)⁻¹ ^ σ.dim := by
  obtain ⟨σ, θ, d, cr, roots⟩ := f
  obtain ⟨a, t⟩ := h.exists_terms σ
  obtain ⟨r, n, -, F⟩ := t.formula
  refine ⟨σ, a, d, t, even_add_star (completes_product F), ?_⟩
  filter_upwards [roots, t.large h.full cr, eventually_gt_atTop N] with q roots e l hq s p
  have u : σ.hom (θ q) ∈ Matrix.unitaryGroup _ ℂ := Matrix.mem_unitaryGroup_iff.2 (by simp [← σ.unitary, ← map_mul])
  replace e := e hq
  simp only [URep.char, map_pow] at e
  generalize σ.hom (θ q) = U at *
  rw [factorAt_unitary (U := .fromBlocks U 0 0 (star U)) _ hq (fun j l => ?_) (by linarith), inv_pow]
  · rw [← Matrix.fromBlocks_one, sub_eq_add_neg, ← neg_smul, Matrix.fromBlocks_smul, Matrix.fromBlocks_add]
    simp only [smul_zero, add_zero, Matrix.det_fromBlocks_zero₂₁, ← Matrix.det_mul]
    rw [show (1 + -(q : ℂ) ^ (-s) • U) * (1 + -(q : ℂ) ^ (-s) • star U) = euler c N q s • 1 by
      simp only [mul_add, add_mul, smul_mul_smul_comm, u.2, one_mul, mul_one, euler, Nat.not_dvd_of_pos_of_lt w.pos l, ite_false]
      linear_combination (norm := module) -(q : ℂ) ^ (-s) • add_star_eq u (roots hq)]
    simp [URep.dim]
  · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose (Matrix.fromBlocks U 0 0 (star U)), Matrix.fromBlocks_conjTranspose]
    simp [Matrix.fromBlocks_multiply, ← Matrix.star_eq_conjTranspose, u.1, u.2]
  · simp [e j l, Matrix.fromBlocks_diagonal_pow, Matrix.trace, ← star_pow]

end QuaternionForms.Cone

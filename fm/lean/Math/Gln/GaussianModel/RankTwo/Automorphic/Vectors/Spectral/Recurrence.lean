import Gln.GaussianModel.RankTwo.Automorphic.Vectors.WhittakerDecay
import Gln.GaussianModel.RankTwo.Automorphic.Vectors.Spectral.AtkinOperator

noncomputable section
namespace Automorphic.Vectors
open NumberField MeasureTheory Topology GaussianFoundations.Ideles RankTwoForms.Statement ComplexConjugate
open Matrix.GeneralLinearGroup (map upperRightHom)
open mixedEmbedding (mixedSpace)
open scoped ContDiff Matrix.Norms.Operator Classical
variable {F : Type} [Field F] [NumberField F] {f : Eigenform F} {𝔫 : Ideal (𝓞 F)} {v : Place F} {φ : Fn F} {g : GA F}
  {t : (v.adicCompletion F)ˣ} {x : v.adicCompletion F}

def IsTriangularLastEntryMax (g : GAt v) : Prop := g.1 1 0 = 0 ∧ ∀ j, ‖g.1 0 j‖ ≤ ‖g.1 1 1‖

theorem eventually_exists_isTriangularLastEntryMax (v : Place F) : ∀ᶠ g in low v, ∃ k ∈ localLevel v ⊤, IsTriangularLastEntryMax (map (ev v) (g * localGL v k)) := by
  filter_upwards [Filter.preimage_mem_comap (Iic_mem_nhds one_pos)] with g (l : ‖(map (ev v) g).1 0‖ / ‖(map (ev v) g).1 1‖ ≤ 1)
  simp only [map_mul, ev_localGL]
  generalize map (ev v) g = g at l
  obtain ⟨k, m, z⟩ := iwasawa_local g
  have row (g : GAt v) {k} (m : k ∈ localLevel v ⊤) (i) : ‖(g * k).1 i‖ ≤ ‖g.1 i‖ := (pi_norm_le_iff_of_nonempty _).2 fun j =>
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonempty (f := fun a => g.1 i a * k.1 a j) Finset.univ_nonempty fun a _ =>
      (norm_mul_le_of_le (norm_le_pi_norm ..) ((mem_localLevel_top.1 m).1 a j)).trans_eq (mul_one _)
  rw [div_le_one (norm_pos_iff.2 fun e => g.det_ne_zero (Matrix.det_eq_zero_of_row_eq_zero 1 (congrFun e)))] at l
  have := row (g * k) (inv_mem m) 1
  rw [mul_inv_cancel_right] at this
  refine ⟨k, m, z, fun j => ?_⟩
  grw [norm_le_pi_norm ((g * k).1 0), row g m, l, this, pi_norm_le_iff_of_nonempty, Fin.forall_fin_two, z]; simp

theorem IsTriangularLastEntryMax.shift {g : GAt v} (s : IsTriangularLastEntryMax g) (l : ‖t.1‖ ≤ 1) : IsTriangularLastEntryMax (diagonalGL t 1 * g) :=
  ⟨by simp [Matrix.vecMul, dotProduct, s.1], fun j => by simpa [Matrix.vecMul, dotProduct] using norm_mul_le_of_le l (s.2 j)⟩

theorem IsTriangularLastEntryMax.swap {g : GAt v} (s : IsTriangularLastEntryMax g) (a : ‖t.1‖ ≤ 1) (b : ‖x‖ ≤ 1) :
    ∃ z, ‖z‖ ≤ 1 ∧ g * (diagonalGL t 1 * upperRightHom x) = upperRightHom z * (diagonalGL t 1 * g) := by
  have n : g.1 1 1 ≠ 0 := fun e => g.det_ne_zero (by simp [Matrix.det_fin_two, e, s.1])
  have this (j : Fin 2) : ‖g.1 0 j / g.1 1 1‖ ≤ 1 := by grw [norm_div, s.2 j, div_self_le_one]
  refine ⟨g.1 0 0 / g.1 1 1 * t * x + g.1 0 1 / g.1 1 1 * (1 - t), ?_, Units.ext (Matrix.ext fun i j => ?_)⟩
  · simp only [← mem_integers] at *
    exact add_mem (mul_mem (mul_mem (this 0) a) b) (mul_mem (this 1) (sub_mem (one_mem _) a))
  · fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, s.1] <;> grind

theorem Eigen.whittaker_mul_localGL_eq_diagonal_mul (e : Eigen f 𝔫 φ) (s : IsTriangularLastEntryMax (map (ev v) g)) (a : ‖t.1‖ ≤ 1) (b : ‖x‖ ≤ 1) :
    W φ (g * localGL v (diagonalGL t 1 * upperRightHom x)) = W φ (diagonalGL (atFin v t) 1 * g) := by
  obtain ⟨z, l, h⟩ := s.swap a b
  rw [show g * localGL v (diagonalGL t 1 * upperRightHom x) = localGL v (upperRightHom z) * (localGL v (diagonalGL t 1) * g) from
    GA.ext_at v (by simp) (by simpa only [map_mul, ev_localGL]) (by simp +contextual), localGL_upper, e.W_upper, Tate.psi_adeleAt l, localGL_diagonal]
  simp

theorem Eigen.units (e : Eigen f 𝔫 φ) (n : ¬v.asIdeal ∣ 𝔫) :
    ∀ᶠ g in low v, ∀ u : (v.adicCompletion F)ˣ, ‖u.1‖ = 1 → W φ (diagonalGL (atFin v u) 1 * g) = W φ g := by
  have inv (g) {k} (m : k ∈ localLevel v ⊤) : W φ (g * localGL v k) = W φ g := by simp only [W_apply, ← mul_assoc, e.spherical n m]
  filter_upwards [eventually_exists_isTriangularLastEntryMax v] with g ⟨k, m, s⟩ u l
  rw [← inv _ m, mul_assoc, ← e.whittaker_mul_localGL_eq_diagonal_mul s l.le (x := 0) (by simp), AddChar.map_zero_eq_one, mul_one,
    inv _ (by simp [mem_localLevel_top, diagonalGL_inv, l, -Valued.toNormedField.norm_le_one_iff]), inv _ m]

theorem exists_recurrence (n : 𝔫 ≠ ⊥) (d : v.asIdeal ∣ 𝔫) (M : Submodule ℂ (Fn F)) [FiniteDimensional ℂ ↥(M ⊓ eigen f 𝔫)]
    (stable : ∀ k, ∀ φ ∈ M, rightBy (localGL v k) φ ∈ M) :
    ∃ P : Polynomial ℂ, P ≠ 0 ∧ ∀ φ ∈ M, Eigen f 𝔫 φ → ∀ᶠ g in low v, P.aeval (leftBy (diagonalGL (primeIdele v) 1)) (W φ) g = 0 := by
  obtain ⟨ϖ, u, p⟩ : ∃ ϖ : (v.adicCompletion F)ˣ, ‖ϖ.1‖ = (pnorm v : ℝ)⁻¹ ∧ primeIdele v = atFin v ϖ := ⟨.mk0 _ _, norm_uniformiser v, rfl⟩
  have l := (norm_lt_one_iff.2 u.le).le
  obtain ⟨ι, _, _, x, int, keeps⟩ := exists_atkin_operator_preserves_eigen (f := f) n d u
  obtain ⟨U, shift⟩ : ∃ U : Module.End ℂ ↥(M ⊓ eigen f 𝔫), ∀ φ g, IsTriangularLastEntryMax (map (ev v) g) → W (U φ).1 g = W φ.1 (diagonalGL (atFin v ϖ) 1 * g) := by
    refine ⟨((Fintype.card ι : ℂ)⁻¹ • ∑ i, (rightBy (localGL v (diagonalGL ϖ 1 * upperRightHom (x i)))).toLinearMap).restrict fun φ m => ?_, fun φ g s => ?_⟩
    · rw [LinearMap.smul_apply, LinearMap.sum_apply]
      exact Submodule.smul_mem _ _ ⟨M.sum_mem fun _ _ => stable _ _ m.1, keeps _ m.2⟩
    · simp only [LinearMap.coe_restrict_apply, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum, ContinuousLinearMap.coe_coe, W_rightBy,
        BoundedContinuousFunction.coe_smul, BoundedContinuousFunction.sum_apply, rightBy_apply, Eigen.whittaker_mul_localGL_eq_diagonal_mul φ.2.2 s l (int _)]
      simp
  obtain ⟨P, ne, zero⟩ := (Algebra.IsIntegral.isIntegral (R := ℂ) U).isAlgebraic
  refine ⟨P, ne, fun φ m e => (eventually_exists_isTriangularLastEntryMax v).mono ?_⟩
  rintro g ⟨k, i, s⟩
  let ψ : ↥(M ⊓ eigen f 𝔫) := ⟨_, stable k⁻¹ φ m, e.translate (mem_congruence.1 (localGL_mem (inv_mem i))).2⟩
  have (n : ℕ) : (leftBy (diagonalGL (primeIdele v) 1) ^ n) (W φ) g = W ((U ^ n) ψ).1 (g * localGL v k) := by
    induction n generalizing g with
    | zero => simp [ψ, W_rightBy]
    | succ n ih =>
    rw [pow_succ', pow_succ', Module.End.mul_apply, shift _ _ s, ← mul_assoc, ← p, ← ih]; · rfl
    rw [p, ← map_one (atFin v), ← localGL_diagonal, mul_assoc, map_mul, ev_localGL]; exact s.shift l
  trans W (P.aeval U ψ).1 (g * localGL v k)
  · simp only [Polynomial.aeval_eq_sum_range]; simp [← this]
  · simp [zero]

end Automorphic.Vectors

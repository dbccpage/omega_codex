import Gln.GaussianModel.RankTwo.Automorphic.Vectors.HeckeRecursion
import Gln.GaussianModel.RankTwo.Automorphic.Measure.Poisson.MajorantEnvelope

noncomputable section
namespace Automorphic.Vectors
open NumberField MeasureTheory Topology GaussianFoundations.Ideles RankTwoForms.Statement ComplexConjugate Tate
open Matrix.GeneralLinearGroup (map upperRightHom)
open mixedEmbedding (mixedSpace)
open scoped ContDiff Matrix.Norms.Operator Classical
variable {F : Type} [Field F] [NumberField F] {f : Eigenform F} {S T : Finset (Place F)} {φ φ' : Fn F} {Ω : Set (GA F)} {𝔫 : Ideal (𝓞 F)}

def low (v : Place F) : Filter (GA F) := .comap (fun g => ‖fun j => ev v (g.1 0 j)‖ / ‖fun j => ev v (g.1 1 j)‖) (𝓝 0)

theorem tr_eq_sum_embAt (x : mixedSpace F) : tr x = ∑ σ, embAt σ x := by
  have : Complex.ofRealCLM.1 ∘ₗ (tr (F := F)).1 = ∑ σ, (embAt σ).toLinearMap := (mixedEmbedding.latticeBasis F).ext fun i => by
    rw [mixedEmbedding.latticeBasis_apply]; generalize integralBasis F i = a
    simpa [tr_embedding] using (trace_eq_sum_embeddings (K := ℚ) ℂ (x := a)).trans
      (Fintype.sum_equiv (RingHom.equivRatAlgHom F ℂ) (fun σ => σ a) _ fun _ => rfl).symm
  simpa using congr($this x)

theorem sq_norm_le_tr (y : mixedSpace F) : ‖y‖ ^ 2 ≤ tr (y * star y) := by
  have e : tr (y * star y) = ∑ w, ‖y.1 w‖ ^ 2 + 2 * ∑ w, ‖y.2 w‖ ^ 2 := by simp [tr_apply, Complex.sq_norm, Complex.normSq_apply, sq (y.1 _)]
  have a : 0 ≤ ∑ w, ‖y.1 w‖ ^ 2 := by positivity
  have b : 0 ≤ ∑ w, ‖y.2 w‖ ^ 2 := by positivity
  rw [← Real.le_sqrt (norm_nonneg _) (by linarith), norm_prod_le_iff]
  constructor <;> refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun w => Real.le_sqrt_of_sq_le ?_
  · linarith [Finset.single_le_sum (fun w _ => sq_nonneg ‖y.1 w‖) (Finset.mem_univ w)]
  · linarith [Finset.single_le_sum (fun w _ => sq_nonneg ‖y.2 w‖) (Finset.mem_univ w)]

theorem stretch_mul_le (g h : GA F) : stretch (g * h) ≤ stretch g * stretch h := by
  simp only [stretch, mul_inv_rev, map_mul, Units.val_mul]
  grw [norm_mul_le, norm_mul_le]; apply le_of_eq; ring

theorem Eigen.W_der_upper (e : Eigen f 𝔫 φ) (s : Smooth φ) (x : mixedSpace F) (y : Idele F) :
    W (der !![0, x; 0, 0] φ) (diagonalGL y 1) = 2 * Real.pi * Complex.I * tr (arch y.1 * x) * W φ (diagonalGL y 1) := by
  have a := s.whittaker.hasDerivAt (c := fun t => upperRightHom (t • x)) (t := 0) (X := !![0, x; 0, 0])
    (by simpa [hasDerivAt_const] using (hasDerivAt_id' (0 : ℝ)).smul_const x) (diagonalGL y 1)
  have b (t : ℝ) : W φ (diagonalGL y 1 * archGL (upperRightHom (t • x))) = Real.fourierChar (t * tr (arch y.1 * x)) * W φ (diagonalGL y 1) := by
    rw [archGL_upper, torus_mul_upper, e.W_upper, psi_integral (by simp [mem_integral])]; simp
  simp only [b, zero_smul, AddChar.map_zero_eq_one, map_one, mul_one, s.der_W] at a
  rw [a.unique (((Real.hasDerivAt_fourierChar _).scomp (0 : ℝ) (hasDerivAt_mul_const _)).mul_const _)]
  simp [mul_comm]

namespace IsVector
variable (m : IsVector f S φ)
include m

theorem whittaker_lieE (σ : F →+* ℂ) (y : Idele F) : W (lieE σ φ) (diagonalGL y 1) = 2 * Real.pi * Complex.I * embAt σ (arch y.1) * W φ (diagonalGL y 1) := by
  refine Fintype.linearIndependent_iffₛ.1 (independent_embAt F) (fun σ => W (lieE σ φ) (diagonalGL y 1))
    (fun σ => 2 * Real.pi * Complex.I * embAt σ (arch y.1) * W φ (diagonalGL y 1)) (LinearMap.ext fun x => ?_) σ
  have a (σ) : W (lie σ ((!![0, x; 0, 0] : Mat F).map (embAt σ)) φ) = embAt σ x • W (lieE σ φ) := by
    rw [show (!![0, x; 0, 0] : Mat F).map (embAt σ) = embAt σ x • !![0, 1; 0, 0] by simp [← Matrix.ext_iff], (lie σ).map_smul, LinearMap.smul_apply, W.map_smul, lieE]
  obtain ⟨𝔫, -, -, e⟩ := m.level
  have := e.W_der_upper m.smooth x y
  rw [der_eq_sum, LinearMap.sum_apply, map_sum, BoundedContinuousFunction.sum_apply, tr_eq_sum_embAt, Finset.mul_sum, Finset.sum_mul] at this
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply, smul_eq_mul]
  refine (Finset.sum_congr rfl fun σ _ => ?_).trans (this.trans (Finset.sum_congr rfl fun σ _ => ?_))
  · rw [a, BoundedContinuousFunction.smul_apply, smul_eq_mul, mul_comm]
  · rw [map_mul]; ring

theorem pow_mul_W_le (n : ℕ) : ∃ C ≥ 0, ∀ h y, ‖arch y.1‖ ^ n * ‖W φ (diagonalGL y 1 * h)‖ ≤ C * stretch h ^ n := by
  refine (norm_iteratedRightDeriv_le φ n).imp fun K ⟨p, l⟩ => ⟨p, fun h y => ?_⟩
  obtain ⟨𝔪, -, e⟩ := m.exists_level (isCompact_singleton (x := h))
  set X : Mat F := !![0, star (arch y.1); 0, 0]
  have (n : ℕ) : Eigen f 𝔪 (iteratedRightDerivative (.replicate n X) (rightBy h φ)) ∧
      (‖arch y.1‖ ^ 2) ^ n * ‖W φ (diagonalGL y 1 * h)‖ ≤ ‖W (iteratedRightDerivative (.replicate n X) (rightBy h φ)) (diagonalGL y 1)‖ := by
    induction n with
    | zero => exact ⟨e h rfl, by simp [W_rightBy]⟩
    | succ n ih =>
    have s := (m.smooth.right h).smooth_iteratedRightDerivative (.replicate n X)
    refine ⟨ih.1.der s X, ?_⟩
    rw [List.replicate_succ, iteratedRightDeriv_cons, ih.1.W_der_upper s, norm_mul, norm_mul, pow_succ', mul_assoc, Complex.norm_real]
    exact mul_le_mul (((sq_norm_le_tr _).trans (le_abs_self _)).trans (le_mul_of_one_le_left (abs_nonneg _)
      (by simp; linarith [Real.two_le_pi, le_abs_self Real.pi]))) ih.2 (by positivity) (by positivity)
  have a : ‖ad h⁻¹ X‖ ≤ ‖arch y.1‖ * stretch h := by
    grw [ad, norm_mul₃_le, show ‖X‖ ≤ ‖arch y.1‖ by simpa [X] using norm_mat_le X, stretch, inv_inv]; apply le_of_eq; ring
  have := (this n).2
  grw [W_le (iteratedRightDerivative _ _), m.smooth.iteratedRightDeriv_rightBy, norm_rightBy, l _ (by simp), List.map_replicate, List.map_replicate, List.prod_replicate, a] at this
  exact le_of_mul_le_mul_left (by linear_combination this) (pow_pos (norm_pos_iff.2 (y.isUnit.map arch).ne_zero) n)

theorem le_envelope_arch (c : IsCompact Ω) :
    ∃ N ≠ 0, ∀ B, ∃ C ≥ 0, ∀ k ∈ Ω, ∀ y u, ‖W φ (diagonalGL y 1 * k * archGL u)‖ ≤ C * stretch (archGL u) ^ B * envelope N B y.1 := by
  obtain ⟨𝔪, n, e⟩ := m.exists_level c
  obtain ⟨N, z, small⟩ := exists_nat_mul_le (fun _ : Unit => (different F)⁻¹.1) n
  obtain ⟨R, _, r⟩ := (c.image continuous_stretch).isBounded.exists_pos_norm_le
  refine ⟨N, z, fun B => ?_⟩
  obtain ⟨C, _, l⟩ := m.pow_mul_W_le B
  refine ⟨2 ^ (B - 1) * (‖φ‖ + C) * R ^ B, by positivity, fun k i y u => ?_⟩
  have := one_le_stretch (archGL u)
  obtain w | w := eq_or_ne (W φ (diagonalGL y 1 * k * archGL u)) 0
  · rw [w, norm_zero]; exact mul_nonneg (by positivity) envelope_nonneg
  have q : Eigen f 𝔪 (rightBy (k * archGL u) φ) := by simpa [← rightBy_mul] using (e k i).translate (h := k * archGL u * k⁻¹) (by simp)
  rw [mul_assoc] at w ⊢
  rw [envelope, ite_eq_left (mem_integral.2 fun v => ?_), le_mul_inv_iff₀ (by positivity)]
  · have a := one_le_stretch (k * archGL u)
    have b : stretch (k * archGL u) ≤ R * stretch (archGL u) := by grw [stretch_mul_le, ← r _ ⟨k, i, rfl⟩, ← Real.le_norm_self]
    grw [add_pow_le zero_le_one (norm_nonneg _), mul_assoc _ (R ^ B), ← mul_pow, ← b, one_pow]
    linear_combination 2 ^ (B - 1) * (l (k * archGL u) y + W_le φ (diagonalGL y 1 * (k * archGL u)) + ‖φ‖ * one_le_pow₀ (n := B) a)
  · have := q.W_support n (y := y) (by rwa [W_rightBy]) v
    grw [← this, ← small () v]
    simp only [Units.val_mul, map_mul, norm_mul, ev_inv, norm_inv, map_natCast]
    have := norm_ev_pos v (different F)
    apply le_of_eq; field_simp

theorem le_envelope (c : IsCompact Ω) : ∃ N ≠ 0, ∀ B, ∃ C ≥ 0, ∀ k ∈ Ω, ∀ y, ‖W φ (diagonalGL y 1 * k)‖ ≤ C * envelope N B y.1 :=
  (m.le_envelope_arch c).imp fun _ ⟨n, h⟩ => ⟨n, fun B => (h B).imp fun _ ⟨p, l⟩ => ⟨p, fun k i y => by simpa [stretch] using l k i y 1⟩⟩

theorem sum_le (c : IsCompact Ω) {A : ℝ} (l : 1 ≤ A) : ∃ C ≥ 0, ∃ n : ℕ, ∀ k ∈ Ω, ∀ y u (s : Finset Fˣ),
    ∑ a ∈ s, ‖W φ (diagonalGL (diag a * y) 1 * k * archGL u)‖ ≤ C * stretch (archGL u) ^ n * inorm y ^ (-A) := by
  obtain ⟨N, n, h⟩ := m.le_envelope_arch c
  obtain ⟨B, K, _, b⟩ := (sum_envelope_decay (F := F) n l).exists
  obtain ⟨C, _, h⟩ := h B
  refine ⟨C * K, by positivity, B, fun k i y u s => (Finset.sum_le_sum fun a _ => h k i _ u).trans ?_⟩
  have := one_le_stretch (archGL u)
  rw [← Finset.mul_sum, mul_right_comm C K, mul_assoc _ K]
  gcongr
  simpa only [Finset.sum_map, Function.Embedding.coeFn_mk, Units.val_mul, diag_val, mul_comm y.1] using b y (s.map ⟨_, Units.val_injective⟩) (by simp)

theorem tsum_le (c : IsCompact Ω) {A : ℝ} (l : 1 ≤ A) : ∃ C ≥ 0, ∃ n : ℕ, ∀ k ∈ Ω, ∀ y u,
    ∑' a : Fˣ, ‖W φ (diagonalGL (diag a * y) 1 * k * archGL u)‖ ≤ C * stretch (archGL u) ^ n * inorm y ^ (-A) :=
  have ⟨C, p, n, h⟩ := m.sum_le c l
  ⟨C, p, n, fun k i y u => Real.tsum_le_of_sum_le (fun _ => norm_nonneg _) (h k i y u)⟩

theorem mode_zero (g : GA F) : mode (fun x => φ (upperRightHom x * g)) (0 : F) = 0 := by
  simpa only [mode, map_zero, zero_mul, neg_zero, AddChar.map_zero_eq_one, Circle.coe_one, mul_one, constTerm] using m.cuspidal g

omit m [NumberField F] in
theorem _root_.Automorphic.Vectors.hasSum_units {c : F → ℂ} (z : c 0 = 0) {s} : HasSum (fun a : Fˣ => c a) s ↔ HasSum c s :=
  Units.val_injective.hasSum_iff fun a n => by rwa [by_contra fun z : a ≠ 0 => n ⟨.mk0 a z, rfl⟩]

theorem hasSum (g) : HasSum (fun a : Fˣ => W φ (diagonalGL (diag a) 1 * g)) (φ g) := by
  obtain ⟨C, -, n, h⟩ := m.sum_le (isCompact_singleton (x := g)) le_rfl
  have := (summable_of_sum_le (fun _ => norm_nonneg _) (h g rfl 1 1)).of_norm
  simp only [map_one, mul_one, Summable, ← m.mode_eq, hasSum_units (m.mode_zero g)] at this ⊢
  simpa only [mul_zero, AddChar.map_zero_eq_one, Circle.coe_one, mul_one, one_mul] using (m.periodic g).hasSum (continuous_along φ g) this 0

theorem parseval (m' : IsVector f T φ') (g) : HasSum (fun a : Fˣ => W φ (diagonalGL (diag a) 1 * g) * conj (W φ' (diagonalGL (diag a) 1 * g)))
    (constTerm (fun g => φ g * conj (φ' g)) g) := by
  have := (m.periodic g).parseval (m'.periodic g) (continuous_along φ g) (continuous_along φ' g)
  rw [← hasSum_units (by rw [m.mode_zero, zero_mul])] at this
  simpa only [m.mode_eq, m'.mode_eq, constTerm] using this

theorem decay_arch (c : IsCompact Ω) {A : ℝ} (l : 0 ≤ A) : ∃ C ≥ 0, ∃ n : ℕ, ∀ k ∈ Ω, ∀ x y u,
    ‖φ (upperRightHom x * diagonalGL y 1 * k * archGL u)‖ ≤ C * stretch (archGL u) ^ n * inorm y ^ (-A) := by
  obtain ⟨C, p, n, h⟩ := m.tsum_le c (le_add_of_nonneg_left l)
  refine ⟨max C ‖φ‖, by positivity, n, fun k i x y u => ?_⟩
  have s := one_le_stretch (archGL u)
  have p := inorm_pos y
  obtain b | b := le_total (inorm y) 1
  · grw [← Real.one_le_rpow_of_pos_of_le_one_of_nonpos p b (neg_nonpos.2 l), ← s, φ.norm_coe_le_norm]; simp
  have := m.hasSum (upperRightHom x * diagonalGL y 1 * k * archGL u)
  grw [← this.tsum_eq, norm_tsum_le_tsum_norm this.summable.norm, ← le_max_left, ← Real.rpow_le_rpow_of_exponent_le b (show -(A + 1) ≤ -A by linarith), ← h k i]
  refine (tsum_congr fun a => ?_).le
  simp only [← mul_assoc, torus_mul_upper]
  simp only [mul_assoc (upperRightHom _), m.W_upper, diagonalGL_mul, mul_one, norm_mul, Circle.norm_coe, one_mul]

theorem decay (c : IsCompact Ω) {A : ℝ} (l : 0 ≤ A) : ∃ C ≥ 0, ∀ k ∈ Ω, ∀ x y, ‖φ (upperRightHom x * diagonalGL y 1 * k)‖ ≤ C * inorm y ^ (-A) :=
  (m.decay_arch c l).imp fun _ ⟨p, _, h⟩ => ⟨p, fun k i x y => by simpa [stretch] using h k i x y 1⟩

end IsVector

end Automorphic.Vectors

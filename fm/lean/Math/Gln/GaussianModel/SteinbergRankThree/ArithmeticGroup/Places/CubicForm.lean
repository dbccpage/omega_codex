import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.ChevalleyWarning
import Mathlib.Topology.Algebra.Valued.LocallyCompact
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.ComputeDegree
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.Combinatorics.Pigeonhole

noncomputable section

namespace SteinbergRankThree.Places

variable {K V W ι : Type} [NontriviallyNormedField K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [Fintype ι] [DecidableEq ι]

theorem exists_orthogonal [ProperSpace K] [Nonempty ι] {N : (ι → K) → ℝ} (c : Continuous N) (h : ∀ (t : K) x, N (t • x) = ‖t‖ ^ 3 * N x) (p : ∀ x ≠ 0, 0 < N x) :
    ∃ x : ι → ι → K, (∀ i, x i ≠ 0) ∧ ∀ (t : ι → K) j, N (t j • x j) ≤ N (∑ i, t i • x i) := by
  have z : N 0 = 0 := by simpa using h 0 0
  have n (x) : 0 ≤ N x := (eq_or_ne x 0).elim (· ▸ z.ge) fun k => (p x k).le
  obtain ⟨ε, e, l⟩ := (isCompact_sphere (0 : ι → K) 1).exists_forall_le' c.continuousOn fun x m => p x (by rintro rfl; simp at m)
  have b (r) : IsCompact {x | N x ≤ r} := (isCompact_closedBall 0 (max 1 (r / ε))).of_isClosed_subset (isClosed_le c continuous_const) fun x m => by
    rw [mem_closedBall_zero_iff, le_max_iff, or_iff_not_imp_left, not_le]
    intro g
    obtain ⟨i, (k : ‖x i‖ = ‖x‖)⟩ := (IsGreatest.pi_norm x).1
    have := l ((x i)⁻¹ • x) (by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, k]; field_simp)
    rw [h, norm_inv, k, inv_pow, le_inv_mul_iff₀ (by positivity)] at this
    exact (le_self_pow₀ g.le three_ne_zero).trans ((le_div_iff₀ e).2 (this.trans m))
  obtain ⟨x, (d : (Matrix.of x).det = 1), m⟩ := ContinuousOn.exists_isMinOn' (f := fun x : ι → ι → K => ∑ i, N (x i)) (s := {x | (Matrix.of x).det = 1})
    (by fun_prop) (isClosed_eq continuous_id.matrix_det continuous_const) (x₀ := (1 : Matrix ι ι K)) Matrix.det_one <|
    Filter.mem_inf_of_left <| Filter.mem_cocompact.2 ⟨_, isCompact_univ_pi fun _ => b (∑ i, N ((1 : Matrix ι ι K) i)), fun x k =>
      show (_ : ℝ) ≤ _ from le_of_not_ge fun g => k fun i _ => (Finset.single_le_sum (fun i _ => n (x i)) (Finset.mem_univ i)).trans g⟩
  refine ⟨x, fun i k => one_ne_zero (d.symm.trans (Matrix.det_eq_zero_of_row_eq_zero i (congrFun k))), fun t j => ?_⟩
  obtain k | k := eq_or_ne (t j) 0
  · simp [k, z, n]
  have := isMinOn_iff.1 m (Function.update x j ((t j)⁻¹ • ∑ i, t i • x i)) <| (Matrix.det_updateRow_smul (.of x) j _ _).trans <| by
    erw [Matrix.det_updateRow_sum (.of x) j t]; simp [d, k]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self,
    Finset.sum_congr rfl fun i m => congrArg N (Function.update_of_ne (Finset.ne_of_mem_erase m) _ x), add_le_add_iff_right] at this
  rwa [h, norm_inv, inv_pow, le_inv_mul_iff₀ (by positivity), ← h] at this

def IsCubic (f : V → K) : Prop := ∃ T : V →ₗ[K] V →ₗ[K] V →ₗ[K] K, ∀ x, f x = T x x x

variable {f g : V → K}

theorem IsCubic.comp (h : IsCubic f) (l : W →ₗ[K] V) : IsCubic fun x => f (l x) :=
  h.elim fun T e => ⟨(T.compl₁₂ l l).compr₂ l.dualMap, fun _ => e _⟩

theorem IsCubic.add (h : IsCubic f) (k : IsCubic g) : IsCubic fun x => f x + g x :=
  h.elim fun T a => k.elim fun S b => ⟨T + S, by simp [a, b]⟩

theorem isCubic_cube (a : K) : IsCubic fun t : K => a * t ^ 3 :=
  ⟨a • (LinearMap.mul K K).compr₂ (LinearMap.mul K K), fun t => by simp [pow_three']⟩

theorem IsCubic.smul (h : IsCubic f) (t : K) (x) : f (t • x) = t ^ 3 * f x := h.elim fun T e => by simp [e]; ring

variable [IsUltrametricDist K] [ProperSpace K]

open Polynomial in
theorem hensel_norm_cube_le_of_cubic_rootless {b c d : K} (h : ∀ t, t ^ 3 + b * t ^ 2 + c * t + d ≠ 0) : ‖b‖ ^ 3 ≤ ‖d‖ := by
  obtain ⟨P, e⟩ : ∃ P : K[X], P = X ^ 3 + C b * X ^ 2 + C c * X + C d := ⟨_, rfl⟩
  have n : P.natDegree = 3 := by rw [e]; compute_degree!
  have m : P.Monic := by rw [e]; monicity!
  have : Fact (Irreducible P) := ⟨irreducible_of_degree_le_three_of_not_isRoot (by simp [n]) (by simpa [e] using h)⟩
  have := m.finite_adjoinRoot
  have k := spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow K (AdjoinRoot P) (AdjoinRoot.root P)
  rw [spectralNorm, AdjoinRoot.minpoly_root m.ne_zero, m.leadingCoeff, inv_one, map_one, mul_one, n] at k
  have l := (le_ciSup (spectralValueTerms_bddAbove P) 2).trans_eq k
  rw [spectralValueTerms, n, e] at l
  norm_num at l
  rw [one_div, Real.le_rpow_inv_iff_of_pos (by simp) (by simp) (by simp)] at l
  exact_mod_cast l

open scoped NormedField Valued in
open MvPolynomial in
theorem exists_residual_zero (c : Fin 4 → Fin 4 → Fin 4 → K) (h : ∀ i j k, ‖c i j k‖ ≤ 1) :
    ∃ t : Fin 4 → K, (∃ j, ‖t j‖ = 1) ∧ ‖∑ i, ∑ j, ∑ k, c i j k * t i * t j * t k‖ < 1 := by
  classical
  let : (Valued.v (R := K)).RankOne := inferInstanceAs (NormedField.valuation (K := K)).RankOne
  have o : IsCompact (𝒪[K] : Set K) := by convert isCompact_closedBall (0 : K) 1; exact Set.ext fun _ => Valued.integer.mem_iff.trans mem_closedBall_zero_iff.symm
  have : Finite 𝓀[K] := (Valued.integer.compactSpace_iff_completeSpace_and_isDiscreteValuationRing_and_finite_residueField.1 (isCompact_iff_compactSpace.1 o)).2.2
  have := Fintype.ofFinite 𝓀[K]
  let d (i j k) : 𝒪[K] := ⟨c i j k, Valued.integer.mem_iff.2 (h i j k)⟩
  let P : MvPolynomial (Fin 4) 𝓀[K] := ∑ i, ∑ j, ∑ k, C (IsLocalRing.residue _ (d i j k)) * X i * X j * X k
  have g : P.IsHomogeneous 3 := .sum _ _ _ fun i _ => .sum _ _ _ fun j _ => .sum _ _ _ fun k _ =>
    ((isHomogeneous_C_mul_X _ i).mul (isHomogeneous_X _ j)).mul (isHomogeneous_X _ k)
  have w := char_dvd_card_solutions (ringChar 𝓀[K]) (f := P) (g.totalDegree_le.trans_lt (by simp))
  let z : {x // eval x P = 0} := ⟨0, by simp [P]⟩
  obtain ⟨⟨x, e⟩, n⟩ := Fintype.exists_ne_of_one_lt_card
    ((CharP.prime_ringChar 𝓀[K]).one_lt.trans_le (Nat.le_of_dvd (Fintype.card_pos_iff.2 ⟨z⟩) w)) z
  obtain ⟨t, rfl⟩ := (IsLocalRing.residue_surjective (R := 𝒪[K])).comp_left x
  obtain ⟨j, n⟩ := Function.ne_iff.1 (Subtype.coe_ne_coe.2 n)
  have u (a : 𝒪[K]) := (IsLocalRing.residue_ne_zero_iff_isUnit a).trans Valued.integer.isUnit_iff_norm_eq_one
  refine ⟨fun i => t i, ⟨j, (u _).1 n⟩, ?_⟩
  have : ‖((∑ i, ∑ j, ∑ k, d i j k * t i * t j * t k : 𝒪[K]) : K)‖ < 1 :=
    (Valued.integer.norm_le_one (∑ i, ∑ j, ∑ k, d i j k * t i * t j * t k)).lt_of_ne fun k => (u _).2 k (.trans (by simp [P]) e)
  simpa using this

namespace IsCubic

variable (h : IsCubic f) (a : ∀ x, f x = 0 → x = 0)
include h a

theorem exists_lt (x : Fin 4 → V) {r : K} (n : r ≠ 0) (l : ∀ i, ‖f (x i)‖ ≤ ‖r‖) : ∃ t : Fin 4 → K, (∃ j, ‖t j‖ = 1) ∧ ‖f (∑ i, t i • x i)‖ < ‖r‖ := by
  obtain ⟨T, e⟩ := h
  let Q (x y) := T x x y + T x y x + T y x x
  have ex (t : K) (x y) : f (t • x + y) = f x * t ^ 3 + Q x y * t ^ 2 + Q y x * t + f y := by simp [e, Q]; ring
  have cube (x y) : ‖Q x y‖ ^ 3 ≤ ‖f x‖ ^ 2 * ‖f y‖ := by
    obtain rfl | n := eq_or_ne x 0
    · simp [Q, e]
    replace n : f x ≠ 0 := mt (a x) n
    by_cases! d : ∃ t : K, y = t • x
    · obtain ⟨t, rfl⟩ := d
      rw [← norm_pow, show Q x (t • x) ^ 3 = (27 : ℕ) * (f x ^ 2 * f (t • x)) by simp [Q, e]; ring, norm_mul, norm_mul, norm_pow]
      exact mul_le_of_le_one_left (by positivity) (IsUltrametricDist.norm_natCast_le_one K 27)
    have := hensel_norm_cube_le_of_cubic_rootless (b := Q x y / f x) (c := Q y x / f x) (d := f y / f x) fun t z => d (-t) <| by
      rw [neg_smul]; refine eq_neg_of_add_eq_zero_right (a _ ?_)
      field_simp at z; rw [ex]; linear_combination z
    rw [norm_div, norm_div] at this; field_simp at this; exact this
  have q {x y} (u : ‖f x‖ ≤ ‖r‖) (v : ‖f y‖ ≤ ‖r‖) : ‖Q x y‖ ≤ ‖r‖ :=
    le_of_pow_le_pow_left₀ three_ne_zero (by simp) ((cube x y).trans (by rw [pow_succ _ 2]; gcongr))
  have add {u v : K} (a : ‖u‖ ≤ ‖r‖) (b : ‖v‖ ≤ ‖r‖) : ‖u + v‖ ≤ ‖r‖ := (IsUltrametricDist.norm_add_le_max u v).trans (max_le a b)
  have s (i j) : ‖f (x i + x j)‖ ≤ ‖r‖ := by
    rw [← one_smul K (x i), ex]; simpa using add (add (add (l i) (q (l i) (l j))) (q (l j) (l i))) (l j)
  let c (i j k : Fin 4) := if i = j then if j = k then f (x i) else Q (x i) (x k) else
    if i < j ∧ j < k then Q (x i + x j) (x k) + -(Q (x i) (x k) + Q (x j) (x k)) else 0
  obtain ⟨t, j, b⟩ := exists_residual_zero (fun i j k => r⁻¹ * c i j k) fun i j k => by
    rw [norm_mul, norm_inv, inv_mul_le_one₀ (by positivity)]
    simp only [c]; split_ifs
    exacts [l i, q (l i) (l k), add (q (s i j) (l k)) ((norm_neg _).trans_le (add (q (l i) (l k)) (q (l j) (l k)))), by simp]
  simp only [mul_assoc r⁻¹, ← Finset.mul_sum _ _ r⁻¹] at b
  rw [norm_mul, norm_inv, inv_mul_lt_one₀ (by positivity)] at b
  refine ⟨t, j, (congrArg norm ?_).trans_lt b⟩
  simp [Fin.sum_univ_four, c, Q, e]; ring

omit h a in
theorem exists_zero {f : (ι → K) → K} (h : IsCubic f) (c : Continuous f) (n : 9 < Fintype.card ι) {π : K} (p : π ≠ 0)
    (d : ∀ y : K, y ≠ 0 → ∃ n : ℤ, ‖y‖ = ‖π‖ ^ n) : ∃ x, f x = 0 ∧ x ≠ 0 := by
  by_contra! a
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨x, z, o⟩ := exists_orthogonal c.norm (by simp [h.smul]) fun x n => norm_pos_iff.2 (mt (a x) n)
  choose m e using fun i => d _ (mt (a _) (z i))
  obtain ⟨r, l⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card (n := 3) (fun i => (m i : ZMod 3)) n
  obtain ⟨σ, s⟩ := Function.Embedding.exists_of_card_le_finset (α := Fin 4) l
  obtain ⟨r, rfl⟩ := ZMod.intCast_surjective r
  have q (i) : ∃ u : K, ‖f (u • x (σ i))‖ = ‖π ^ r‖ := by
    obtain ⟨k, b⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub ..).1 (Finset.mem_filter.1 (s ⟨i, rfl⟩)).2
    refine ⟨π ^ k, ?_⟩
    rw [h.smul, norm_mul, e, ← norm_zpow, ← norm_mul, ← zpow_natCast, ← zpow_mul', ← zpow_add₀ p, ← b, sub_add_cancel]
  choose u k using q
  obtain ⟨t, ⟨j, one⟩, l⟩ := h.exists_lt a _ (zpow_ne_zero r p) fun i => (k i).le
  have := o (Function.extend σ (t * u) 0) (σ j)
  rw [← Fintype.sum_of_injective σ σ.injective (fun i => t i • u i • x (σ i)) _ (fun i n => by simp [Function.extend_apply' _ _ _ n])
    (by simp [σ.injective.extend_apply, mul_smul]), σ.injective.extend_apply, Pi.mul_apply, mul_smul, h.smul, norm_mul, norm_pow, one, k] at this
  linarith

end IsCubic

end SteinbergRankThree.Places

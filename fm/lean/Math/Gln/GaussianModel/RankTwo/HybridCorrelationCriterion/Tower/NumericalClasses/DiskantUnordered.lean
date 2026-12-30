import Gln.GaussianModel.MaassForms.Variety.Roof.Main
import Gln.GaussianModel.MaassForms.Variety.IntersectionForm.Main

noncomputable section
namespace RankTwoForms.Hybrid.DiskantInequality
open GaussianFoundations.Galois hiding power
open GaussianFoundations Maass Maass.Varieties Maass.Roofs Filter Topology Finset

theorem exists_weights {d i : ℕ} (l : i ≤ d) : ∃ w : Fin (d + 1) → ℝ, ∀ {A : Type} [CommRing A] [Algebra ℝ A] (a b : A),
    a ^ (d - i) * b ^ i = ∑ k, w k • (a + (k + 1 : ℝ) • b) ^ d := by
  obtain ⟨w, e⟩ := (Matrix.vecMul_surjective_iff_isUnit (A := .vandermonde fun k : Fin (d + 1) => (k + 1 : ℝ))).2
    ((Matrix.isUnit_iff_isUnit_det _).2 (Matrix.det_vandermonde_ne_zero_iff.2 fun _ _ h => Fin.ext (by simpa using h)).isUnit)
    (Pi.single ⟨i, by omega⟩ (d.choose i : ℝ)⁻¹)
  refine ⟨w, fun a b => ?_⟩
  have (j : Fin (d + 1)) : ∑ k, w k * (k + 1 : ℝ) ^ j.1 = _ := congr($e j)
  calc _ = ∑ j : Fin (d + 1), (∑ k, w k * (k + 1 : ℝ) ^ j.1) • (d.choose j : ℝ) • (a ^ (d - j) * b ^ j.1) := by
        simp [this, Pi.single_apply, (Nat.choose_pos l).ne']
    _ = _ := by
      simp only [sum_smul, add_comm a, add_pow _ a, sum_range, smul_sum]
      rw [sum_comm]; congr! 2
      simp only [Algebra.smul_def, map_mul, map_pow, map_natCast, mul_pow]; ring

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] [Nonempty ι] {𝓕 : Varieties Ω ι}
  {ξ η : 𝓕.Cl} {r s c T : ℝ}

local notation "d" => Fintype.card ι

theorem le_power_add (x : Nef ξ) (y : Nef η) (r0 : 0 ≤ r) (s0 : 0 ≤ s) (h : r ^ d * power η ≤ power ξ) :
    (r + s) ^ d * power η ≤ power (ξ + s • η) := by
  have := y.vol_nonneg
  have root {t : ℝ} (p : 0 ≤ t) : (t ^ d * 𝓕.vol η) ^ (d : ℝ)⁻¹ = t * 𝓕.vol η ^ (d : ℝ)⁻¹ := by
    rw [Real.mul_rpow (by positivity) this, Real.pow_rpow_inv_natCast p Fintype.card_ne_zero]
  rw [power_eq, power_eq, mul_left_comm, mul_le_mul_iff_right₀ (by positivity)] at h ⊢
  have m := minkowski x (y.smul s0)
  rw [volume_eq_vol x, volume_eq_vol (y.smul s0), volume_eq_vol (x.add (y.smul s0)), vol_smul, root s0] at m
  rw [← Real.rpow_le_rpow_iff (z := (d : ℝ)⁻¹) (by positivity) (x.add (y.smul s0)).vol_nonneg (by positivity), root (by positivity),
    add_mul, ← root r0]
  exact le_trans (by gcongr) m

theorem power_add_le (s0 : 0 ≤ s) (h : ∀ i ≤ d, 𝓕.inter ((ξ : 𝓕.Chow) ^ i * (η : 𝓕.Chow) ^ (d - i)) < c) : power (ξ + s • η) ≤ (1 + s) ^ d * c := by
  rw [power, Cl.coe_add, add_pow, add_pow, map_sum, sum_mul]
  refine sum_le_sum fun i m => ?_
  rw [← nsmul_eq_mul', Cl.coe_smul, smul_pow, mul_smul_comm, map_nsmul, map_smul, nsmul_eq_mul, smul_eq_mul]
  grw [h i (mem_range_succ_iff.1 m)]; apply le_of_eq; ring

variable (Ω ι) in
theorem exists_along_le : ∃ K ≥ 0, ∀ {𝓕 : Varieties Ω ι} {ξ η : 𝓕.Cl} {r E : ℝ}, Nef ξ → Nef η → 0 ≤ E → E ≤ r → r ≤ 1 →
    (r - E) ^ d * power η ≤ power ξ → (∀ s ≥ (1 : ℝ), power (ξ + s • η) ≤ (r + s) ^ d * ((1 + E) * power η)) →
      along ξ η ≤ ((r - E) ^ (d - 1) + K * E) * power η := by
  obtain ⟨w, e⟩ := exists_weights (Fintype.card_pos (α := ι))
  let M : ℝ := (d + 2) ^ d + d * (d + 2) ^ (d - 1)
  refine ⟨(∑ k, |w k|) * M, by positivity, fun {𝓕 ξ η r E} x y e0 er r1 lo hi => ?_⟩
  have p := power_nonneg y
  have (k : Fin (d + 1)) : w k * (power (ξ + (k + 1 : ℝ) • η) - (r - E + (k + 1)) ^ d * power η) ≤ |w k| * (M * E * power η) := by
    have k0 : (0 : ℝ) ≤ k := by positivity
    have kd : (k : ℝ) ≤ d := mod_cast k.is_le
    refine mul_le_mul (le_abs_self _) ?_ (sub_nonneg.2 (le_power_add x y (by linarith) (by positivity) lo)) (abs_nonneg _)
    have a : (r + (k + 1)) ^ d - (r - E + (k + 1)) ^ d ≤ E * d * (d + 2) ^ (d - 1) := (le_abs_self _).trans <| (abs_pow_sub_pow_le ..).trans <| by
      gcongr <;> simp only [max_le_iff, abs_le] <;> and_intros <;> linarith
    have b : (r + (k + 1)) ^ d ≤ (d + 2) ^ d := pow_le_pow_left₀ (by linarith) (by linarith) _
    linear_combination hi (k + 1) (by linarith) + power η * a + E * power η * b
  have := sum_le_sum (s := univ) fun k _ => this k
  have a : along ξ η = ∑ k, w k * power (ξ + (k + 1 : ℝ) • η) := by simpa [along_apply, power] using congr(𝓕.inter $(e (ξ : 𝓕.Chow) η))
  have b : (r - E) ^ (d - 1) = ∑ k, w k * (r - E + (k + 1)) ^ d := by simpa using e (r - E) 1
  simp only [mul_sub, sum_sub_distrib, ← mul_assoc, ← sum_mul, ← a, ← b] at this
  linarith

def Close {A : Type} [CommRing A] (f : A → ℝ) (m : ℕ) (e : ℝ) (a b : A) : Prop :=
  (1 - e) * f (b ^ m) < f (a ^ m) ∧ ∀ i ≤ m, f (a ^ i * b ^ (m - i)) < (1 + e) * f (b ^ m)

variable (𝓕) in
theorem exists_close (t0 : 0 ≤ T) (t1 : T < 1) : ∃ e > 0, ∀ {ξ η : 𝓕.Cl}, Nef ξ → Nef η → Close 𝓕.inter d e ξ η →
    ∀ c : 𝓕.Chow, Moving c → T * 𝓕.inter (η * c) ≤ 𝓕.inter (ξ * c) := by
  obtain ⟨K, k0, near⟩ := exists_along_le Ω ι
  obtain ⟨ρ, ρ0, hρ⟩ : ∃ ρ > (0 : ℝ), T + 2 * ρ = 1 := ⟨(1 - T) / 2, by linarith, by ring⟩
  obtain ⟨L, l0, hL⟩ : ∃ L > (0 : ℝ), ρ ^ (d - 1) * L = T * K + 1 := ⟨(T * K + 1) / ρ ^ (d - 1), by positivity, by field_simp⟩
  obtain ⟨e, e0, he⟩ : ∃ e > (0 : ℝ), e * Real.exp L = ρ := ⟨ρ / Real.exp L, by positivity, by field_simp⟩
  refine ⟨e, e0, fun {ξ η} x y ⟨lo, hi⟩ c m => ?_⟩
  have bounds (t : ℝ) (m : t ∈ Set.Icc 0 1) : e ≤ e * Real.exp (t * L) ∧ ρ ≤ 1 - t * T - e * Real.exp (t * L) :=
    ⟨le_mul_of_one_le_right e0.le (Real.one_le_exp (mul_nonneg m.1 l0.le)), by
      linear_combination hρ + he + T * m.2 + e * Real.exp_le_exp.2 (mul_le_of_le_one_left l0.le m.2)⟩
  have p : 0 < e * power η := by have := hi 0 (by omega); simp at this; unfold power; linarith
  have p0 := power_nonneg y
  obtain ⟨⟨Y, ry, rfl⟩, X, rx, cx⟩ := And.intro x.exists_cls (y.smul t0).exists_cls
  suffices h : ∀ ε > 0, Reaches 𝓕 ε X Y by simpa [cx] using inter_le_of_reaches h rx ry m
  intro ε pos
  obtain ⟨δ, d0, d1, d2, small⟩ : ∃ δ > 0, δ < ε ∧ δ < e * power η ∧
      ∀ i ≤ d, 𝓕.inter (((𝓕.cls Y + δ • 𝓕.rulings : 𝓕.Cl) : 𝓕.Chow) ^ i * (η : 𝓕.Chow) ^ (d - i)) < (1 + e) * power η :=
    exists_small ((small_lt pos).and ((small_lt p).and ((Set.finite_Iic d).eventually_all.2 fun i l =>
      small_lt (by simpa [power] using hi i l) (continuous_inter ..))))
  refine one_mul Y ▸ ((flow (φ := fun t => (1 - t * T - e * Real.exp (t * L)) ^ d * power η) ry rx .one
    (fun t => ((((hasDerivAt_mul_const T).const_sub 1).fun_sub ((hasDerivAt_mul_const L).exp.const_mul e)).fun_pow _).mul_const _) (by fun_prop)
    (fun t m => mul_pos (pow_pos (ρ0.trans_le (bounds t m).2) _) (pos_of_mul_pos_right p e0.le)) ?_ d0 fun t m => ?_).mono d1.le le_rfl).reaches rx.over
  · have := (bounds 0 (by simp)).2
    simp only [zero_mul, Real.exp_zero, mul_one, sub_zero] at this ⊢
    exact (mul_le_mul_of_nonneg_right (pow_le_of_le_one (by linarith) (by linarith) Fintype.card_ne_zero) p0).trans lo.le
  obtain ⟨b, b'⟩ := bounds t m
  have tt := mul_nonneg m.1 t0
  have n := x.add (𝓕.nef_rulings.smul d0.le)
  filter_upwards [y.up, n.up, lift_power η, (Set.finite_Iic d).eventually_all.2 fun i _ =>
    inter_up (((𝓕.cls Y + δ • 𝓕.rulings : 𝓕.Cl) : 𝓕.Chow) ^ i * (η : 𝓕.Chow) ^ (d - i))] with k y' n' eq same ζ z l big
  have := near (r := 1 - t * T) z y' (e0.le.trans b) (by linarith) (by linarith) (eq ▸ big) fun s o => by
    have s0 : 0 ≤ s - t * T := by linarith
    refine (power_mono (z.add (y'.smul (by linarith))) (n'.add (y'.smul s0)) ((add_le_add l le_rfl).trans_eq ?_)).trans
      ((power_add_le s0 fun i l => lt_of_eq_of_lt (by simpa only [map_mul, map_pow, upChow_coe] using same i l) (small i l)).trans ?_)
    · simp only [cls_one, cx, map_add, map_smul, map_sub, map_zero]; module
    · rw [eq, show 1 - t * T + s = 1 + (s - t * T) by ring]; gcongr
  have a : T * K + 1 ≤ (1 - t * T - e * Real.exp (t * L)) ^ (d - 1) * L := by rw [← hL]; gcongr
  have o : (1 : ℝ) ≤ d := mod_cast Fintype.card_pos
  simp only [cls_one, cx, zero_sub, map_neg, map_smul, smul_eq_mul]
  rw [eq] at this
  linear_combination d * T * this + e * Real.exp (t * L) * power η * ((d : ℝ) * a + o) + power η * b + d2

end RankTwoForms.Hybrid.DiskantInequality

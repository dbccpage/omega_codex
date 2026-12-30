import Gln.GaussianModel.MaassForms.Automorphic.LSeries.Fourier
import Gln.GaussianModel.MaassForms.Automorphic.LSeries.Farey

noncomputable section
namespace Maass.Automorphic.Series
open Statement Filter Topology Set
open UpperHalfPlane hiding I
open Complex (I)
open scoped MatrixGroups
variable {f : ℍ → ℂ} {M : ℕ}

structure Invariant (M : ℕ) (f : ℍ → ℂ) : Prop where
  continuous : Continuous f
  eq (a b c d : ℤ) (z w : ℍ) : a * d - b * c = 1 → (M : ℤ) ∣ c → (M : ℤ) ∣ d - 1 → (w : ℂ) * (c * z + d) = a * z + b → f w = f z

theorem Invariant.of_gamma0 (c : Continuous f) (h : ∀ γ ∈ CongruenceSubgroup.Gamma0 M, ∀ z : ℍ, f (γ • z) = f z) : Invariant M f := by
  refine ⟨c, fun a b c d z w e u _ k => ?_⟩
  let γ : SL(2, ℤ) := ⟨!![a, b; c, d], by simpa⟩
  rw [← h γ (CongruenceSubgroup.Gamma0_mem.2 ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).2 u)) z]
  congr 1; ext
  rw [coe_specialLinearGroup_apply]
  exact eq_div_of_mul_eq (denom_ne_zero γ z) k

namespace Invariant

theorem isPeriodic (h : Invariant M f) : IsPeriodic f := ⟨h.continuous, fun z => by apply h.eq 1 1 0 1 <;> simp [add_comm]⟩

theorem difference (h : Invariant M f) {p : ℕ} (n : p ≠ 0) : Invariant (M * p ^ 2) ((fun z => f ((p : ℝ)⁻¹ +ᵥ z)) - f) := by
  refine ⟨by have := h.continuous; fun_prop, ?_⟩
  rintro a b _ d z w e ⟨c, rfl⟩ ⟨v, u⟩ k
  obtain rfl := eq_add_of_sub_eq u
  obtain ⟨u, rfl⟩ : ∃ u, a = M * p ^ 2 * u + 1 := ⟨b * c - a * v, by push_cast at e; linear_combination e⟩
  refine congrArg₂ (· - ·) ?_ (h.eq _ _ _ _ z w e (by simp [mul_assoc]) (by simp [mul_assoc]) k)
  push_cast at e k
  refine h.eq (M * p ^ 2 * u + 1 + M * p * c) (b + M * p * (v - u) - M * c) (M * (p ^ 2 * c)) (M * (p ^ 2 * v - p * c) + 1) _ _
    (by linear_combination e) (by simp) (by simp) ?_
  push_cast [coe_vadd]; field_simp; linear_combination (p : ℂ) * k

theorem exists_sieved_coeff (h : Invariant M f) (z : M ≠ 0) (s : Finset ℕ) : ∃ L ≠ 0, ∃ g C, Invariant L g ∧ ∀ n : ℤ, ∃ θ : ℂ, ‖θ‖ ≤ C ∧
    (θ = 0 ↔ ∃ p ∈ s, p.Prime ∧ (p : ℤ) ∣ n) ∧ ∀ y, coeff g n y = θ * coeff f n y := by
  induction s using Finset.induction with
  | empty => exact ⟨M, z, f, 1, h, fun _ => ⟨1, by simp⟩⟩
  | insert p s _ i =>
    by_cases P : ¬p.Prime
    · simpa only [Finset.exists_mem_insert, P, false_and, false_or] using i
    rw [not_not] at P
    obtain ⟨L, z, g, C, h, k⟩ := i
    refine ⟨_, by simp [z, P.ne_zero], _, (1 + 1) * C, h.difference P.ne_zero, fun n => ?_⟩
    obtain ⟨θ, u, v, w⟩ := k n
    refine ⟨(ex (n / p) - 1) * θ, norm_mul_le_of_le (norm_sub_le_of_le (by simp) (by simp)) u,
      by simp [v, sub_eq_zero, ex_div_eq_one P.ne_zero, P], fun y => ?_⟩
    have c := h.continuous
    rw [coeff_sub (by fun_prop) c, h.isPeriodic.coeff_shift, w, div_eq_mul_inv]; ring

theorem near (h : Invariant M f) {a b c d : ℤ} (e : a * d - b * c = 1) (u : (c : ZMod M) = 0) (v : (d : ZMod M) = 1) (n : c ≠ 0) {X : ℝ} (p : 0 < X)
    (t x : ℝ) : f (ofComplex (-(d / X : ℝ) / (c / X : ℝ) - 1 / ((c / X : ℝ) ^ 2 * ((t + x * X ^ 2 : ℝ) + I)))) =
      f (pt (t * (X ^ 2)⁻¹ + (a / c + x)) (X ^ 2)⁻¹) := by
  have k (r : ℝ) : r + I ≠ 0 := fun e => by simpa using congr($(e).im)
  refine h.eq d (-b) (-c) a _ _ (by linarith) ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).1 (by simpa))
    ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).1 (by simpa [u, v, sub_eq_zero] using congrArg (Int.cast (R := ZMod M)) e)) ?_
  rw [ofComplex_apply_of_im_pos, coe_pt (by positivity)]
  · have : (X : ℂ) ≠ 0 := by simpa using p.ne'
    have k := k (t + X ^ 2 * x)
    replace e : (a * d - b * c : ℂ) = 1 := mod_cast e
    have n : (c : ℂ) ≠ 0 := by simpa
    push_cast at k ⊢
    rw [show (b : ℂ) = (a * d - 1) / c by field_simp; linear_combination -e]
    field_simp; ring
  · have k := Complex.normSq_pos.2 (k (t + x * X ^ 2))
    have : (c / X : ℝ) ≠ 0 := by positivity
    generalize (c / X : ℝ) = r, (d / X : ℝ) = s, t + x * X ^ 2 = w at *
    rw [← Complex.ofReal_pow]; simp [-Complex.ofReal_pow, neg_div]; positivity

theorem oscillates_on_low_horocycle (h : Invariant M f) (m : M ≠ 0) {x x' Y : ℝ} (l : 0 < Y) (n : f (pt x Y) ≠ f (pt x' Y)) :
    ∃ t, ∃ c > 0, ∀ᶠ y in 𝓝[>] 0, c ≤ ∫ x in (0 : ℝ)..1, ‖f (pt (t * y + x) y) - f (pt (-t * y + x) y)‖ ^ 2 := by
  have C := h.continuous
  obtain ⟨ξ, t, rfl, rfl⟩ : ∃ ξ t, x = ξ - t * Y ∧ x' = ξ - -t * Y := ⟨(x + x') / 2, (x' - x) / 2 / Y, by field_simp; ring, by field_simp; ring⟩
  obtain ⟨α, a, e⟩ : ∃ α > 0, α ^ 2 = 1 / (Y * (1 + t ^ 2)) := ⟨√(1 / (Y * (1 + t ^ 2))), by positivity, Real.sq_sqrt (by positivity)⟩
  let P (t : ℝ) (p : ℝ × ℝ × ℝ) : ℂ := -p.2.1 / p.1 - 1 / (p.1 ^ 2 * ((t + p.2.2 : ℝ) + I))
  have T (t : ℝ) (e : α ^ 2 = 1 / (Y * (1 + t ^ 2))) : Tendsto (fun p => f (ofComplex (P t p))) (𝓝 (α, -ξ * α, 0)) (𝓝 (f (pt (ξ - t * Y) Y))) := by
    have k : t + I ≠ 0 := fun e => by simpa using congr($(e).im)
    have z : (α : ℂ) ≠ 0 := by simpa using a.ne'
    have u : P t (α, -ξ * α, 0) = pt (ξ - t * Y) Y := by
      field_simp at e
      replace e : (α ^ 2 * Y * (1 + t ^ 2) : ℂ) = 1 := mod_cast e
      simp only [P, coe_pt l, add_zero]; push_cast; field_simp; linear_combination e - α ^ 2 * Y * Complex.I_sq
    have v : ContinuousAt (P t) (α, -ξ * α, 0) := by fun_prop (disch := simp [k, a.ne'])
    have w := ofComplex.continuousAt (x := pt (ξ - t * Y) Y) (by simp [ofComplex, im_pos])
    exact (C.tendsto _).comp (Tendsto.comp (by simpa using w.tendsto) (u ▸ v.tendsto))
  obtain ⟨r, r0, r1⟩ := exists_between (pow_pos (norm_sub_pos_iff.2 n) 2)
  obtain ⟨ε, ⟨k, u, v⟩, (p : 0 < ε)⟩ := ((((eventually_closedBall_subset ((((T t e).sub (T (-t) (by simpa using e))).norm.pow 2).eventually_const_le r1)).and
    ((ge_mem_nhds a).and ((show Continuous fun ε => ε * (α + ε) ^ 2 by fun_prop).tendsto' 0 0 (by simp) |>.eventually_le_const one_pos))).filter_mono
      (nhdsWithin_le_nhds (s := Ioi 0))).and self_mem_nhdsWithin).exists
  obtain ⟨ρ, o, w⟩ := exists_primitive m a p (-ξ * α)
  refine ⟨t, ρ * ε * r, by positivity, ?_⟩
  suffices ∀ᶠ X : ℝ in atTop, ρ * ε * r ≤ ∫ x in (0 : ℝ)..1, ‖f (pt (t * (X ^ 2)⁻¹ + x) (X ^ 2)⁻¹) - f (pt (-t * (X ^ 2)⁻¹ + x) (X ^ 2)⁻¹)‖ ^ 2 by
    filter_upwards [(Real.tendsto_sqrt_atTop.comp tendsto_inv_nhdsGT_zero).eventually this, self_mem_nhdsWithin] with y k (p : 0 < y)
    simpa [p.le] using k
  filter_upwards [w, eventually_gt_atTop 0] with X ⟨s, c, w⟩ x
  have z q (i : q ∈ s) : (0 : ℝ) < q.1 := (mul_pos a x).trans_le (w q i).2.2.2.1.1
  refine le_trans (by grw [← c]; exact le_of_eq (by field_simp)) (farey (s := s) (h := ε / X ^ 2) (r := r) (by fun_prop) (fun _ => by positivity)
    (by positivity) (fun q i => (w q i).1) (fun q i q' j => ?_) fun q i A B e y j => ?_)
  · obtain ⟨-, -, -, A, B⟩ := w q i
    obtain ⟨-, -, -, A', B'⟩ := w q' j
    refine ⟨(Int.cast_lt (R := ℝ)).1 (by push_cast; nlinarith [A.1, B.2, B'.1]), ?_⟩
    have := z q' j
    grw [A.2, A'.2, ← v]; exact le_of_eq (by field_simp)
  · obtain ⟨-, c, d, U, V⟩ := w q i
    have n : q.1 ≠ 0 := mod_cast (z q i).ne'
    rw [← h.near e c d n x, ← h.near e c d n x]
    have b {c β : ℝ} (i : c ∈ Ico (β * X) ((β + ε) * X)) : dist (c / X) β ≤ ε :=
      abs_le.2 ⟨by linarith [(le_div_iff₀ x).2 i.1], by linarith [(div_lt_iff₀ x).2 i.2]⟩
    refine k (a := (q.1 / X, q.2 / X, y * X ^ 2)) (max_le (b U) (max_le (b V) ?_))
    simpa [abs_of_pos j.1] using (le_div_iff₀ (by positivity)).1 j.2

end Invariant
end Maass.Automorphic.Series

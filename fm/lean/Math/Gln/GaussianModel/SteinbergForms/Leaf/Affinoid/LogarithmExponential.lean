import Gln.GaussianModel.SteinbergForms.Leaf.Affinoid.UniformLimits
import Gln.GaussianModel.SteinbergForms.Leaf.RootsOfUnity

noncomputable section

namespace SteinbergForms.Leaf

open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl Coef)
open Filter
open scoped NNReal Topology

variable [SteinbergRankThree.Datum] {K : Type} [NontriviallyNormedField K] [NormedAlgebra ℚ_[ℓ] K] [InC K] {r ε : ℝ}

namespace Rigid

open Roots

theorem sq_lt : (ℓ : ℝ)⁻¹ ^ 2 < (ℓ : ℝ)⁻¹ := pow_lt_self_of_lt_one₀ (inv_pos.2 ell_gt_zero) ell_inv_lt one_lt_two

variable (K) in
theorem eventually_small (h : r < 1) (p : 0 < ε) : ∀ᶠ j : ℕ in atTop, ∀ x : Roots K, ‖x 1 - 1‖ ≤ r → ‖x (ℓ ^ j) - 1‖ ≤ ε ∧ ‖log x - x.slope j‖ ≤ ε := by
  have o := ell_gt_zero
  obtain ⟨i, l⟩ := exists_pow_lt_of_lt_one (inv_pos.2 o) h
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ell_inv_lt
  filter_upwards [eventually_ge_atTop i, (t.mul_const (ℓ ^ i : ℝ)).eventually_lt_const (u := min ε (ℓ : ℝ)⁻¹) (by rw [zero_mul]; positivity),
    (t.mul_const (ℓ * (ℓ ^ i) ^ 2 : ℝ)).eventually_le_const (u := ε) (by simpa)] with j a b c x k
  have f : ‖x (ℓ ^ i) - 1‖ ≤ (ℓ : ℝ)⁻¹ := le_of_not_gt fun g => l.not_gt <| g.trans_le <| by
    rw [← mul_one (_ ^ i), x.norm_steps i (.inl (by simpa using g.le))]
    exact (pow_le_pow_of_le_one (norm_nonneg _) (x.norm_apply_sub_one_lt 1).le (Nat.lt_pow_self ell_prime.one_lt).le).trans (by gcongr)
  have g : ‖x (ℓ ^ j) - 1‖ ≤ (ℓ : ℝ)⁻¹ ^ j * ℓ ^ i := by
    grw [← pow_sub_mul_pow _ a, x.norm_apply_mul_le f, x.norm_apply_sub_one_lt, pow_sub₀ _ (by simp) a]; simp
  have b := lt_min_iff.1 (g.trans_lt b)
  refine ⟨b.1.le, ?_⟩
  have := norm_log_sub_le (x := (ℓ ^ j : ℚ_[ℓ]) • x) (by simpa using b.2)
  simp only [map_smul, Roots.smul_apply, mul_one, Algebra.smul_def, map_pow, map_natCast] at this
  rw [Roots.slope, sub_div' (pow_ne_zero _ cast_ell_ne), mul_comm, norm_div, norm_pow, Roots.norm_ell]
  grw [this, g, ← c]; apply le_of_eq; field_simp

theorem exists_apply_le (h : r < 1) (a : ℚ_[ℓ]) : ∃ q < 1, ∀ x : Roots K, ‖x‖ ≤ r → ‖x a - 1‖ ≤ q := by
  obtain rfl | o := eq_or_ne a 0; · exact ⟨0, by simp⟩
  refine ⟨max (max r 0 ^ ‖a‖⁻¹) (ℓ : ℝ)⁻¹, max_lt (Real.rpow_lt_one (by simp) (by simpa) (by simpa)) ell_inv_lt, fun x l => ?_⟩
  have := (a • x).max_norm
  rw [Roots.norm_smul o, Roots.smul_apply, mul_one] at this
  exact (le_max_left ..).trans (this.trans_le (by gcongr; exact le_max_of_le_left l))

theorem apply_eq {x y : Roots K} {a b} (h : x b = y b) (l : ‖a‖ ≤ ‖b‖) : x a = y a := by
  simpa [div_eq_one_iff_eq] using eq_one_mono (x := x - y) (by simp [h]) l

theorem apply_eq_of_log {x y : Roots K} {a} (h : log x = log y) (l : ‖x a - y a‖ < (ℓ : ℝ)⁻¹) : x a = y a := by
  have e : ‖(a • (x - y)) 1 - 1‖ = ‖x a - y a‖ := by rw [Roots.smul_apply, mul_one, norm_sub_apply]
  rw [← sub_eq_zero, ← norm_eq_zero, ← e, ← norm_log (e ▸ l)]; simp [h]

end Rigid

namespace Roots

theorem exists_exp (c : Cl) : ∃ x : Roots Cl, log x = c ∧ ∀ a, ‖a‖ * ‖c‖ < (ℓ : ℝ)⁻¹ → ‖x a - 1‖ = ‖a‖ * ‖c‖ := by
  obtain rfl | o := eq_or_ne c 0; · exact ⟨0, by simp⟩
  have p := norm_pos_iff.2 o
  obtain ⟨k, l, u⟩ := exists_mem_Ioc_zpow (div_pos (inv_pos.2 ell_gt_zero) p) ell_gt
  obtain ⟨b, n⟩ : ∃ b : ℚ_[ℓ], ‖b‖ = (ℓ : ℝ) ^ k := ⟨ℓ ^ (-k), by simp⟩
  have z : 0 < ‖b‖ := n ▸ zpow_pos ell_gt_zero k
  rw [lt_div_iff₀ p, ← n, ← norm_smul] at l
  obtain ⟨x, e, h⟩ := exists_log l
  have e : log (b⁻¹ • x) = c := by simp [e, norm_pos_iff.1 z]
  refine ⟨_, e, fun a s => ?_⟩
  have : ‖a‖ ≤ ‖b‖ := n ▸ (Padic.norm_le_pow_iff_norm_lt_pow_add_one a k).2 (((lt_div_iff₀ p).2 s).trans_le u)
  have := norm_log (x := a • b⁻¹ • x) ((x.norm_mono (b := 1) (by simpa [inv_mul_le_one₀ z])).trans_lt (h ▸ l))
  rw [map_smul, e, norm_smul] at this; simp [this]

def exp (c : Cl) : Roots Cl := (exists_exp c).choose

@[simp] theorem log_exp (c : Cl) : log (exp c) = c := (exists_exp c).choose_spec.1

theorem norm_exp {c : Cl} {a} (h : ‖a‖ * ‖c‖ < (ℓ : ℝ)⁻¹) : ‖exp c a - 1‖ = ‖a‖ * ‖c‖ := (exists_exp c).choose_spec.2 a h

@[simp] theorem exp_zero : exp 0 = 0 := ext fun a => by simpa [sub_eq_zero] using norm_exp (c := 0) (a := a) (by simpa using ell_prime.pos)

end Roots

namespace Rigid

open Roots

variable {S : Type} {𝕜 : Coef} {Y : Set S} {A : Subalgebra 𝕜.int (S → Cl)} {w : S → Roots Cl}

theorem exists_nat_near {a : ℚ_[ℓ]} (h : ‖a‖ ≤ 1) (j : ℕ) : ∃ k < ℓ ^ j, ‖a - (k : ℕ)‖ ≤ ‖(ℓ : ℚ_[ℓ]) ^ j‖ := by
  obtain ⟨a, rfl⟩ : ∃ b : ℤ_[ℓ], b = a := ⟨⟨a, h⟩, rfl⟩
  exact ⟨_, a.appr_lt j, by simpa [PadicInt.norm_def, -PadicInt.padic_norm_e_of_padicInt] using (PadicInt.norm_le_pow_iff_mem_span_pow _ j).2 (a.appr_spec j)⟩

theorem apply_mem (m : (w · 1) ∈ hull Y A) (h : r < 1) (l : ∀ z ∈ Y, ‖w z 1 - 1‖ ≤ r) {a} (b : ‖a‖ ≤ 1) : (w · a) ∈ hull Y A := of_near fun ε p => by
  obtain ⟨j, h⟩ := (eventually_small Cl h (ε := ε) p).exists
  obtain ⟨k, -, e⟩ := exists_nat_near b j
  refine ⟨_, pow_mem m k, fun z m => le_trans (α := ℝ) (le_of_eq ?_) (((w z).norm_mono e).trans (h _ (l z m)).1)⟩
  show ‖w z a - w z 1 ^ k‖ = _
  rw [← apply_nat_mul, mul_one, ← mul_one ‖_ - 1‖, ← (w z).norm_apply k, ← norm_mul, sub_one_mul, ← apply_add, sub_add_cancel]

theorem log_mem (m : (w · 1) ∈ hull Y A) (h : r < 1) (l : ∀ z ∈ Y, ‖w z 1 - 1‖ ≤ r) : (fun z => log (w z)) ∈ hull Y A := of_near fun ε p => by
  obtain ⟨j, h⟩ := (eventually_small Cl h (ε := ε) p).exists
  refine ⟨_, mul_mem (sub_mem (pow_mem m (ℓ ^ j)) (one_mem _)) (const_hull (c := (ℓ ^ j)⁻¹) (inv_mem (pow_mem (natCast_mem ..) _))), fun z m => ?_⟩
  simpa [← NNReal.coe_le_coe, Roots.slope, ← apply_nat_mul, div_eq_mul_inv] using (h _ (l z m)).2

theorem exp_mem (m : (fun z => log (w z)) ∈ hull Y A) (l : ∀ z ∈ Y, ‖w z 1 - 1‖ ≤ (ℓ : ℝ)⁻¹ ^ 2) : (w · 1) ∈ hull Y A := by
  have o := ell_gt_zero
  have le (k) : (ℓ : ℝ)⁻¹ ^ (k + 2) ≤ (ℓ : ℝ)⁻¹ ^ 2 := pow_le_pow_of_le_one (by positivity) ell_inv_lt.le (by simp)
  have H (k) : ∃ v : S → Roots Cl, (v · 1) ∈ hull Y A ∧ ∀ z ∈ Y, ‖w z 1 - v z 1‖ ≤ (ℓ : ℝ)⁻¹ ^ (k + 2) := by
    induction k with
    | zero => exact ⟨0, one_mem (hull Y A), l⟩
    | succ k H =>
    obtain ⟨v, a, b⟩ := H
    have L := log_mem a (sq_lt.trans ell_inv_lt) fun z m => by simpa using norm_sub_le' (l z m) ((b z m).trans (le k))
    simp only [← norm_sub_apply] at b
    have s (z m) := ((b z m).trans (le k)).trans_lt sq_lt
    choose! u e using fun z (m : z ∈ Y) => exists_apply_one (c := 1 + log (w z - v z)) (by
      rw [add_sub_cancel_left, norm_log (s z m)]; exact (s z m).trans ell_inv_lt)
    refine ⟨v + u, near_congr (mul_mem a (add_mem (one_mem _) (sub_mem m L))) fun z m => by simp [e z m], fun z m => ?_⟩
    rw [← norm_sub_apply, Pi.add_apply, ← sub_sub, norm_sub_apply, e z m, ← sub_sub, norm_sub_rev]
    grw [norm_log_sub_le (s z m), b z m, sq]; nth_grw 1 [le k]; apply le_of_eq; rw [pow_succ _ (k + 2)]; field_simp
  refine of_near fun ε p => ?_
  obtain ⟨k, e⟩ := exists_pow_lt_of_lt_one (NNReal.coe_pos.2 p) ell_inv_lt
  obtain ⟨v, a, b⟩ := H k
  exact ⟨_, a, fun z m => (b z m).trans ((pow_le_pow_of_le_one (by positivity) ell_inv_lt.le (by simp)).trans e.le)⟩

end Rigid

end SteinbergForms.Leaf

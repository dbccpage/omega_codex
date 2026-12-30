import Gln.GaussianModel.MaassForms.Line.Sites.VanishingOrders

noncomputable section
namespace Maass.Line
open Polynomial Finset IsUltrametricDist
variable {ℓ : ℕ} [Fact ℓ.Prime] {E : Type} [NormedField E] [IsUltrametricDist E] {a b c : Fin 2 → ℚ} {j r : ℤ} {t : ℝ} {n m : (Fin 2 → ℚ) →₀ ℕ}

theorem radius_pos (j : ℤ) : 0 < (ℓ : ℝ) ^ j := zpow_pos prime_pos j

variable (ℓ) in
open Classical in
def zerosIn (b : Fin 2 → ℚ) (j : ℤ) (n : (Fin 2 → ℚ) →₀ ℕ) : ℕ := (n.filter (· - b ∈ disc ℓ j)).degree

theorem zerosIn_add : zerosIn ℓ b j (n + m) = zerosIn ℓ b j n + zerosIn ℓ b j m := by simp [zerosIn, Finsupp.filter_add]

@[gcongr] theorem zerosIn_mono (l : j ≤ r) (h : n ≤ m) : zerosIn ℓ b j n ≤ zerosIn ℓ b r m := Finsupp.degree_mono fun a => by
  by_cases d : a - b ∈ disc ℓ j
  · simpa [d, disc_mono l d] using h a
  · simp [d]

theorem le_zerosIn : n b ≤ zerosIn ℓ b j n := le_trans (by simp) (Finsupp.le_degree b _)

theorem norm_coeff_div_le {f u : PowerSeries E} {ρ : ℝ} (p : 0 < ρ) (z : u.coeff 0 ≠ 0) (l : ∀ s, ‖u.coeff s‖ * ρ ^ s ≤ ‖u.coeff 0‖) {s : ℕ}
    (h : ∀ v ≤ s, ‖(f * u).coeff v‖ * ρ ^ v ≤ t * ‖u.coeff 0‖) : ‖f.coeff s‖ * ρ ^ s ≤ t := by
  have z := norm_pos_iff.2 z
  have t0 : 0 ≤ t := nonneg_of_mul_nonneg_left (le_trans (by positivity) (h s le_rfl)) z
  induction s using Nat.strong_induction_on with | _ s ih
  have e : f.coeff s * u.coeff 0 = (f * u).coeff s + -∑ v ∈ range s, f.coeff v * u.coeff (s - v) := by
    rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ]; simp
  have : ‖f.coeff s * u.coeff 0‖ ≤ t * ‖u.coeff 0‖ / ρ ^ s := by
    grw [e, norm_add_le_max, norm_neg]
    refine max_le ((le_div_iff₀ (by positivity)).2 (h s le_rfl)) (norm_sum_le_of_forall_le_of_nonneg (by positivity) fun v m => ?_)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (mem_range_le m)
    grw [le_div_iff₀ (by positivity), ← l d, ← ih v (mem_range.1 m) fun x q => h x (by omega)]
    apply le_of_eq; simp; ring
  rw [le_div_iff₀ (by positivity), norm_mul, mul_right_comm] at this
  exact le_of_mul_le_mul_right this z

namespace Quadratic
variable [CharZero E] (F : Quadratic ℓ E) {h : E[X]}

@[irreducible] def gauss (b : Fin 2 → ℚ) (j : ℤ) : AbsoluteValue E[X] ℝ :=
  have := gaussNorm_isAbsoluteValue (v := NormedField.toAbsoluteValue E) isNonarchimedean_norm (radius_pos (ℓ := ℓ) j)
  (IsAbsoluteValue.toAbsoluteValue (gaussNorm (NormedField.toAbsoluteValue E) ((ℓ : ℝ) ^ j))).comp
    (f := (taylorAlgHom (F.pos b)).toRingHom) (taylor_injective _)

theorem gauss_eq : F.gauss b j h = (taylor (F.pos b) h).gaussNorm (NormedField.toAbsoluteValue E) ((ℓ : ℝ) ^ j) := by unfold gauss; rfl

theorem le_gauss (b j h s) : ‖(taylor (F.pos b) h).coeff s‖ * ((ℓ : ℝ) ^ j) ^ s ≤ F.gauss b j h :=
  F.gauss_eq ▸ le_gaussNorm (NormedField.toAbsoluteValue E) _ (radius_pos j).le s

theorem coeff_le_gauss (b h s) : ‖(taylor (F.pos b) h).coeff s‖ ≤ F.gauss b 0 h := by simpa using F.le_gauss b 0 h s

theorem gauss_le (l : ∀ s, ‖(taylor (F.pos b) h).coeff s‖ * ((ℓ : ℝ) ^ j) ^ s ≤ t) : F.gauss b j h ≤ t := by
  obtain ⟨s, e⟩ := exists_eq_gaussNorm (NormedField.toAbsoluteValue E) ((ℓ : ℝ) ^ j) (taylor (F.pos b) h)
  rw [gauss_eq, e]; exact l s

theorem gauss_add_le (g h) : F.gauss b j (g + h) ≤ max (F.gauss b j g) (F.gauss b j h) := by
  simp only [gauss_eq, map_add]; exact isNonarchimedean_gaussNorm (NormedField.toAbsoluteValue E) isNonarchimedean_norm (radius_pos j).le _ _

theorem gauss_sum_le {I : Type*} {s : Finset I} {h : I → E[X]} (p : 0 ≤ t) (l : ∀ u ∈ s, F.gauss b j (h u) ≤ t) : F.gauss b j (∑ u ∈ s, h u) ≤ t :=
  sum_induction _ (F.gauss b j · ≤ t) (fun _ _ x y => (F.gauss_add_le _ _).trans (max_le x y)) (by simpa) l

@[simp] theorem gauss_C (z : E) : F.gauss b j (C z) = ‖z‖ := by rw [gauss_eq, taylor_C, gaussNorm_C]; rfl

@[simp] theorem gauss_smul (z : E) : F.gauss b j (z • h) = ‖z‖ * F.gauss b j h := by simp [smul_eq_C_mul]

theorem gauss_taylor : F.gauss b j (taylor (F.pos c) h) = F.gauss (b + c) j h := by simp only [gauss_eq, taylor_taylor, map_add]

@[simp] theorem gauss_X_sub_C (z : E) : F.gauss b j (X - C z) = max ((ℓ : ℝ) ^ j) ‖F.pos b - z‖ := by
  have e : taylor (F.pos b) (X - C z) = X + C (F.pos b - z) := by simp [add_sub_assoc]
  refine le_antisymm (F.gauss_le fun s => ?_) (max_le ?_ ?_)
  · rcases s with _ | _ | s <;> simp [e, coeff_X]
  · exact le_trans (by simp) (F.le_gauss b j _ 1)
  · exact le_trans (by simp) (F.le_gauss b j _ 0)

theorem gauss_mono (l : j ≤ r) (d : b - c ∈ disc ℓ r) : F.gauss b j h ≤ F.gauss c r h := by
  conv_lhs => rw [← sum_taylor_eq h (F.pos c)]
  refine F.gauss_sum_le (by positivity) fun s _ => le_trans ?_ (F.le_gauss c r h s)
  rw [map_mul, map_pow, gauss_C, gauss_X_sub_C]
  gcongr; exact max_le (zpow_le_zpow_right₀ one_lt_prime.le l) (F.norm_pos_sub_le.2 d)

theorem gauss_succ_le {d : ℕ} (l : h.natDegree ≤ d) : F.gauss b (j + 1) h ≤ ℓ ^ d * F.gauss b j h := F.gauss_le fun s => by
  obtain q | q := le_or_gt s d
  · grw [← F.le_gauss b j h s, ← pow_le_pow_right₀ one_lt_prime.le q, zpow_add_one₀ prime_pos.ne']
    apply le_of_eq; ring
  · rw [coeff_eq_zero_of_natDegree_lt (by simp; omega), norm_zero, zero_mul]; positivity

theorem schwarz {s : ℕ} (e : ℕ) (q : j + e = r) (d : b - a ∈ disc ℓ j) (z : (X - C (F.pos a)) ^ s ∣ h) : (ℓ ^ e) ^ s * F.gauss b j h ≤ F.gauss b r h := by
  obtain ⟨g, rfl⟩ := z
  simp only [map_mul, map_pow, gauss_X_sub_C, max_eq_left (F.norm_pos_sub_le.2 d)]
  grw [← le_max_left, F.gauss_mono (b := b) (c := b) (j := j) (r := r) (by omega) (by simp), ← q, zpow_add₀ prime_pos.ne', zpow_natCast]
  apply le_of_eq; ring

theorem gauss_zeros (n) : F.gauss b j (F.zeros n) = ∏ a ∈ n.support, max ((ℓ : ℝ) ^ j) ‖F.pos b - F.pos a‖ ^ n a := by
  simp [zeros, Finsupp.prod]

theorem gauss_zeros_eq_pow (e : ∀ a, n a ≠ 0 → max ((ℓ : ℝ) ^ j) ‖F.pos b - F.pos a‖ = t) : F.gauss b j (F.zeros n) = t ^ n.degree := by
  rw [gauss_zeros, Finsupp.degree_apply, ← prod_pow_eq_pow_sum]
  exact prod_congr rfl fun a m => by rw [e a (by simpa using m)]

theorem max_norm_congr (d : a - c ∈ disc ℓ j) : max ((ℓ : ℝ) ^ j) ‖F.pos a‖ = max ((ℓ : ℝ) ^ j) ‖F.pos c‖ := by
  have {a c} (d : a - c ∈ disc ℓ j) : max ((ℓ : ℝ) ^ j) ‖F.pos a‖ ≤ max ((ℓ : ℝ) ^ j) ‖F.pos c‖ := max_le (le_max_left ..) (by
    grw [← sub_add_cancel (F.pos a) (F.pos c), norm_add_le_max, F.norm_pos_sub_le.2 d])
  exact (this d).antisymm (this (sub_mem_comm_iff.1 d))

theorem gauss_zeros_of_disc (d : ∀ a, n a ≠ 0 → a - c ∈ disc ℓ j) : F.gauss b j (F.zeros n) = max ((ℓ : ℝ) ^ j) ‖F.pos b - F.pos c‖ ^ n.degree :=
  F.gauss_zeros_eq_pow fun a m => by simp only [← map_sub]; exact (F.max_norm_congr (by simpa using d a m)).symm

theorem gauss_zeros_eq_eval (d : ∀ a, n a ≠ 0 → a - b ∉ disc ℓ j) : F.gauss b j (F.zeros n) = ‖(F.zeros n).eval (F.pos b)‖ := by
  rw [gauss_zeros, eval_zeros, Finsupp.prod, norm_prod]
  refine prod_congr rfl fun a m => ?_
  rw [norm_pow, norm_sub_rev, max_eq_right (not_le.1 (mt F.norm_pos_sub_le.1 (d a (by simpa using m)))).le]

theorem gauss_zeros_le (e : ℕ) (q : j + e = r) (b n) : F.gauss b r (F.zeros n) ≤ (ℓ ^ e) ^ zerosIn ℓ b r n * F.gauss b j (F.zeros n) := by
  classical
  induction n using Finsupp.induction_linear with
  | zero => simp [zerosIn, Finsupp.filter_zero]
  | add n m x y => grw [zeros_add, map_mul, map_mul, x, y, zerosIn_add]; apply le_of_eq; ring
  | single a s =>
    simp only [zeros_single, map_pow, gauss_X_sub_C, zerosIn, norm_sub_rev (F.pos b)]
    by_cases d : a - b ∈ disc ℓ r
    · rw [Finsupp.filter_single_of_pos _ (by exact d), Finsupp.degree_single, ← mul_pow, max_eq_left (F.norm_pos_sub_le.2 d)]
      grw [← le_max_left, ← q, zpow_add₀ prime_pos.ne', mul_comm, zpow_natCast]
    · rw [Finsupp.filter_single_of_neg _ (by exact d), max_eq_right (not_le.1 (mt F.norm_pos_sub_le.1 d)).le]
      grw [← le_max_right]; simp

end Quadratic
end Maass.Line

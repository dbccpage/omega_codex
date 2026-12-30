import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Building.Chamber
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Building.LogarithmicFormSizes
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Building.AmpleWeights

noncomputable section
namespace SteinbergRankThree.Half
open scoped NNReal MatrixGroups Matrix
open Function Set Filter

variable [Datum] {𝕜 : Coef} {x y z : Hs} (γ : GL (Fin 3) ℚ_[ℓ]) {b c : ℚ_[ℓ]}

open Hs

@[fun_prop] theorem isInv_peak : IsInv 𝕜 peak := by unfold peak; is_fn
@[fun_prop] theorem isInv_spike : IsInv 𝕜 decayingWeightFunction := by unfold decayingWeightFunction; is_fn

namespace Hs

def bump (b c : ℚ_[ℓ]) (z : Hs) : Cl := (z.vec 0 * z.vec 1 * z.form ![1, 1, 0] * z.form ![0, 1, 1] * z.form ![1, b, c])⁻¹

theorem peak_eq : peak = bump 0 ℓ := by ext; simp [peak, bump, form_apply, Fin.sum_univ_three, Algebra.smul_def]
theorem decayingWeightFunction_eq : decayingWeightFunction = bump 1 1 := by ext; simp [decayingWeightFunction, bump, form_apply, Fin.sum_univ_three]
theorem nnnorm_ell_padic : ‖(ℓ : ℚ_[ℓ])‖₊ = (ℓ : ℝ≥0)⁻¹ := NNReal.eq (by simp)

theorem peak_unit : ‖(ℓ - 0 + 1 : ℚ_[ℓ])‖₊ = 1 := by
  have l := nnnorm_ell_padic ▸ inv_lt_one_of_one_lt₀ one_lt_ell
  rw [IsUltrametricDist.nnnorm_add_eq_max_of_nnnorm_ne_nnnorm] <;> simp [l.le, l.ne]

theorem isFn_bump : IsFn 𝕜 (bump b c) := by unfold bump; simp only [← form_single]; is_fn

theorem exists_bump_eq (h : ‖c - b + 1‖₊ = 1) : ∃ δ, ∀ z, ‖bump b c z‖₊ = ‖logForm 1 z‖₊ * ‖logForm δ z‖₊ := by
  have d : !![1, 1, 0; 0, 1, 1; 1, b, c].det = c - b + 1 := by simp [Matrix.det_fin_three]
  obtain ⟨δ, e⟩ := !![1, 1, 0; 0, 1, 1; 1, b, c].isUnit_iff_isUnit_det.2 (d ▸ (nnnorm_pos.1 (h ▸ one_pos)).isUnit)
  refine ⟨δ, fun z => ?_⟩
  rw [logForm_one, nnnorm_logForm, e, d, h, Fin.prod_univ_three]
  change _ = _ * (1 / (‖z.form ![1, 1, 0]‖₊ * ‖z.form ![0, 1, 1]‖₊ * ‖z.form ![1, b, c]‖₊))
  simp only [bump, nnnorm_inv, nnnorm_mul]; ring

theorem bump_le (h : ‖c - b + 1‖₊ = 1) (z) : ‖bump b c z‖₊ ≤ canon z ^ 2 := by
  obtain ⟨δ, e⟩ := exists_bump_eq h
  grw [e, logForm_le, logForm_le, sq]

theorem finitelyManyUpToPow_slash_bump (h : ‖c - b + 1‖₊ = 1) (R) : FinitelyManyUpToPow (region Hs R) fun γ z => ‖slash 2 γ (bump b c) z‖₊ := by
  obtain ⟨δ, e⟩ := exists_bump_eq h
  convert ((hasSubexponentialMultiplicity_logForm R).comp (1 * ·)).mul ((hasSubexponentialMultiplicity_logForm R).comp (δ * ·)) using 3 with γ z
  simp only [← slash_logForm, nnnorm_slash, e]; ring

theorem bump_decay (h : ‖c - b + 1‖₊ = 1) (l : ‖c‖₊ ≤ 1) (n : c ≠ 0) (z) : (‖bump b c z‖₊ / canon z ^ 2) ^ 3 * height z ≤ ‖c‖₊⁻¹ := by
  obtain ⟨δ, e⟩ := exists_bump_eq h
  have ratio (γ) : ∃ u, 0 < u ∧ u ≤ 1 ∧ ‖logForm γ z‖₊ = u * canon z :=
    ⟨_, div_pos (logForm_pos γ z) (canon_pos z), div_le_one_of_le₀ (logForm_le ..) zero_le, by simp⟩
  obtain ⟨⟨u, u₀, u₁, eu⟩, v, v₀, v₁, ev⟩ := And.intro (ratio 1) (ratio δ)
  have o := logForm_mul_le z
  simp only [eu, mul_div_cancel_right₀ _ (canon_ne_zero z)] at o
  have x₀ := z.vec_pos 0; have y₀ := z.vec_pos 1; have := canon_pos z; have := nnnorm_pos.2 n
  have q : v * (‖z.form ![1, 1, 0]‖₊ * ‖z.form ![0, 1, 1]‖₊ * ‖z.form ![1, b, c]‖₊) / u = ‖z.vec 0‖₊ * ‖z.vec 1‖₊ := by
    have a := congrArg (·⁻¹) (e z); have k := congrArg (·⁻¹) eu
    simp only [bump, logForm_one, nnnorm_inv, nnnorm_mul, inv_inv, ev] at a k
    rw [k] at a ⊢; field_simp at a ⊢; linear_combination a
  have key (i j k) : u ^ 2 * v * (‖![(1 : ℚ_[ℓ]), 1, 0] i‖₊ * ‖z.vec i‖₊ * (‖![(0 : ℚ_[ℓ]), 1, 1] j‖₊ * ‖z.vec j‖₊) * (‖![1, b, c] k‖₊ * ‖z.vec k‖₊)) /
      (‖z.vec 0‖₊ * ‖z.vec 1‖₊) ≤ 1 := by
    grw [div_le_one (by positivity), ← q, ← o ![1, 1, 0] i, ← o ![0, 1, 1] j, ← o ![1, b, c] k]; exact le_of_eq (by field_simp)
  have up (i) : u ^ 2 * v * ‖z.vec i‖₊ ≤ 1 := by
    fin_cases i
    · exact le_of_eq_of_le (by simp; field_simp) (key 0 1 0)
    · exact le_of_eq_of_le (by simp; field_simp) (key 1 1 0)
    · grw [u₁, v₁]; simp
  have down (i) : u ^ 2 * v * ‖c‖₊ ≤ ‖z.vec i‖₊ := by
    rw [← div_le_one (z.vec_pos i)]; fin_cases i
    · exact le_of_eq_of_le (by simp; field_simp) (key 1 2 2)
    · exact le_of_eq_of_le (by simp; field_simp) (key 0 2 2)
    · grw [u₁, v₁, l]; simp
  have H : height z ≤ (u * (u ^ 2 * v * ‖c‖₊))⁻¹ := by
    refine height_le_iff.2 ⟨fun i => ?_, fun a => pi_nnnorm_le_iff.2 fun i => ?_⟩
    · rw [← one_div, le_div_iff₀ (by positivity)]; exact le_of_eq_of_le (by ring) (mul_le_one' (mul_le_one' u₁ l) (up i))
    · grw [le_inv_mul_iff₀ (by positivity), ← o a i, down i, mul_right_comm, mul_assoc]
  grw [H, e, eu, ev]
  exact le_of_eq_of_le (by field_simp) (mul_le_of_le_one_left' (pow_le_one' v₁ 2))

theorem le_mul_rpow {t w K : ℝ≥0} {n : ℕ} (p : n ≠ 0) (q : 0 < w) (h : (t / w) ^ n ≤ K) : t ≤ w * K ^ (n : ℝ)⁻¹ := by
  rwa [← div_le_iff₀' q, NNReal.le_rpow_inv_iff (by positivity), NNReal.rpow_natCast]

end Hs

@[fun_prop] theorem isFn_peak : IsFn 𝕜 peak := peak_eq ▸ isFn_bump
@[fun_prop] theorem isFn_spike : IsFn 𝕜 decayingWeightFunction := decayingWeightFunction_eq ▸ isFn_bump
@[simp] theorem peak_ne_zero (z) : peak z ≠ 0 := by simp [peak_eq, bump]
@[simp] theorem spike_ne_zero (z) : decayingWeightFunction z ≠ 0 := by simp [decayingWeightFunction_eq, bump]
theorem peak_le (z) : ‖peak z‖₊ ≤ canon z ^ 2 := peak_eq ▸ bump_le peak_unit z
theorem spike_le (z) : ‖decayingWeightFunction z‖₊ ≤ canon z ^ 2 := decayingWeightFunction_eq ▸ bump_le (by simp) z
theorem slash_peak_le (z) : ‖slash 2 γ peak z‖₊ ≤ canon z ^ 2 := by grw [nnnorm_slash, peak_le]; simp

theorem nnnorm_peak (h : z ∈ chamber) : ‖peak z‖₊ = canon z ^ 2 := by
  refine (peak_le z).antisymm ((inv_le_inv₀ (by simp) (by simp)).1 ?_)
  simp only [peak, canon_of_mem_chamber h, nnnorm_inv, inv_pow, inv_inv, nnnorm_mul]
  grw [IsUltrametricDist.nnnorm_add_le_max, IsUltrametricDist.nnnorm_add_le_max, IsUltrametricDist.nnnorm_add_le_max]
  exact le_of_eq (by simp [h.2]; ring)

theorem nnnorm_spike (h : z ∈ region Hs 0) : ‖decayingWeightFunction z‖₊ = 1 := by
  refine le_antisymm (by simpa [canon_of_mem_region h] using spike_le z) ((inv_le_one₀ (by simp)).1 ?_)
  simp only [decayingWeightFunction, nnnorm_inv, inv_inv, nnnorm_mul]
  repeat grw [IsUltrametricDist.nnnorm_add_le_max]
  simp [nnnorm_vec_eq_one h]

theorem peak_pow_mul_height (z) : (‖peak z‖₊ / canon z ^ 2) ^ 3 * height z ≤ ℓ := by
  simpa [peak_eq, nnnorm_ell_padic] using bump_decay peak_unit (IsUltrametricDist.nnnorm_natCast_le_one ..) (mod_cast NeZero.ne ℓ) z

theorem decayingWeightFunction_pow_mul_height (z) : (‖decayingWeightFunction z‖₊ / canon z ^ 2) ^ 3 * height z ≤ 1 := by
  simpa [decayingWeightFunction_eq] using bump_decay (b := 1) (c := 1) (by simp) (by simp) (by simp) z

theorem peak_decay : ∃ c > (0 : ℝ), ∀ z, ‖peak z‖₊ ≤ canon z ^ 2 * (1 ⊓ ℓ / height z) ^ c :=
  ⟨(3 : ℕ)⁻¹, by simp, fun z => le_mul_rpow three_ne_zero (by simp)
    (le_inf (pow_le_one' (div_le_one_of_le₀ (peak_le z) zero_le) _) ((le_div_iff₀ (height_pos z)).2 (peak_pow_mul_height z)))⟩

theorem spike_decay : ∃ c > (0 : ℝ), ∀ z, ‖decayingWeightFunction z‖₊ ≤ canon z ^ 2 * (height z)⁻¹ ^ c :=
  ⟨(3 : ℕ)⁻¹, by simp, fun z => le_mul_rpow three_ne_zero (by simp) ((NNReal.le_inv_iff_mul_le (height_pos z).ne').2 (decayingWeightFunction_pow_mul_height z))⟩

theorem peak_pow_mul_spread (y z) : (‖slash 2 γ peak y‖₊ / canon y ^ 2 * (‖slash 2 γ peak z‖₊ / canon z ^ 2)) ^ 6 * spread y z ≤ ℓ ^ 4 := by
  grw [nnnorm_slash_div, nnnorm_slash_div, ← spread_smul γ y, spread_le_height]
  convert pow_le_pow_left' (mul_le_mul' (peak_pow_mul_height (γ • y)) (peak_pow_mul_height (γ • z))) 2 using 1 <;> ring

theorem isPeak_slash : ∃ C, ∀ γ, IsPeak (canon ^ 2) C (slash 2 γ peak) := by
  refine ⟨6, fun γ => ⟨isFn_peak.slash 2 γ, isInv_peak.slash 2 γ, fun z => by simp [slash, γ.det_ne_zero], slash_peak_le γ, fun y z => ?_⟩⟩
  grw [height_le_spread y z, ← mul_assoc, Pi.pow_apply, Pi.pow_apply, peak_pow_mul_spread, mul_pow]
  exact mul_le_mul' (pow_le_pow_right' one_lt_ell.le (by simp)) (le_self_pow (one_le_height y) (by simp))

theorem finite_peaks (R) {ε : ℝ≥0} (p : 0 < ε) : ((fun γ (z : region Hs R) => ‖slash 2 γ peak z‖₊) ''
    {γ | ∃ z ∈ region Hs R, ε ≤ ‖slash 2 γ peak z‖₊}).Finite :=
  FinitelyManyUpToPow.finite (ρ := fun γ z => ‖slash 2 γ peak z‖₊) (C := ((ℓ ^ R) ^ 3) ^ 2) (peak_eq ▸ finitelyManyUpToPow_slash_bump peak_unit R)
    (fun γ z r => by grw [slash_peak_le, canon_le, mem_region_iff_height.1 r]) p

theorem exists_finset_peaks {α : Type*} (γ : α → GL (Fin 3) ℚ_[ℓ]) (k : α → ℕ) (m R : ℕ) : ∃ s : Finset α, ∀ a, ∀ z ∈ region Hs R,
    ∃ b ∈ s, (ℓ : ℝ≥0)⁻¹ ^ k a * ‖slash 2 (γ a) peak z‖₊ ^ m ≤ (ℓ : ℝ≥0)⁻¹ ^ k b * ‖slash 2 (γ b) peak z‖₊ ^ m :=
  peak_eq ▸ ((FinitelyManyUpToPow.ell k).mul (((finitelyManyUpToPow_slash_bump peak_unit R).comp γ).pow m)).exists_le

theorem ample_canon : Ample (canon ^ 2) := by
  obtain ⟨C, p⟩ := isPeak_slash
  refine ample_iff.2 ((eventually_ge_atTop C).mono fun D l R => ?_)
  obtain ⟨s, h⟩ := (peak_eq ▸ finitelyManyUpToPow_slash_bump peak_unit R).exists_le
  refine ⟨_, s.finite_toSet.image (slash 2 · peak), forall_mem_image.2 fun γ _ => (p γ).mono l, fun z r => ?_⟩
  obtain ⟨γ, c⟩ := exists_smul_mem_chamber z
  obtain ⟨δ, m, l⟩ := h γ.toGL z r
  exact ⟨_, ⟨δ, m, rfl⟩, (slash_peak_le δ z).antisymm (by simpa [nnnorm_slash γ.toGL, ← sl_smul, nnnorm_peak c] using l)⟩

theorem exists_centre : ∃ c > (0 : ℝ), ∃ K : ℝ≥0, ∀ (n) (γ : Fin n → GL (Fin 3) ℚ_[ℓ]), ∃ x, ∀ z,
    ∏ i, ‖slash 2 (γ i) peak z‖₊ ≤ (canon z ^ 2 * (1 ⊓ K / spread x z) ^ c) ^ n := by
  refine ⟨(12 : ℕ)⁻¹, by simp, 2 ^ 6 * ℓ ^ 4, fun n γ => ?_⟩
  obtain rfl | p := eq_or_ne n 0
  · simp
  obtain ⟨F, e⟩ : ∃ F : Hs → ℝ≥0, ∀ z, F z ^ n = ∏ i, ‖slash 2 (γ i) peak z‖₊ / canon z ^ 2 := ⟨_, fun _ => NNReal.rpow_inv_natCast_pow _ p⟩
  have o (z) : F z ≤ 1 := (pow_le_one_iff p).1 (e z ▸ Finset.prod_le_one fun i _ => div_le_one_of_le₀ (slash_peak_le ..) zero_le)
  have s (x z) : (F x * F z) ^ 6 * spread x z ≤ ℓ ^ 4 := by
    refine le_of_pow_le_pow_left₀ p zero_le ?_
    rw [mul_pow, pow_right_comm, mul_pow, e, e]
    simpa only [Finset.prod_mul_distrib, Finset.prod_pow, Fin.prod_const, pow_right_comm _ n] using
      Finset.prod_le_prod (s := .univ) fun i _ => peak_pow_mul_spread (γ i) x z
  have b := le_ciSup ⟨1, forall_mem_range.2 o⟩
  obtain ⟨x, h⟩ : ∃ x, ⨆ z, F z ≤ 2 * F x := by
    obtain q | q := eq_or_ne (⨆ z, F z) 0
    · simp only [q, zero_le, exists_const]
    · exact (exists_lt_of_lt_ciSup (NNReal.half_lt_self q)).imp fun _ h => (div_le_iff₀' two_pos).1 h.le
  refine ⟨x, fun z => le_of_eq_of_le (b := (F z * canon z ^ 2) ^ n) (by simp [mul_pow, e]) (pow_le_pow_left' (le_mul_rpow (by simp) (by simp) ?_) n)⟩
  rw [mul_div_cancel_right₀ _ (by simp)]
  refine le_inf (pow_le_one' (o z) _) ?_
  grw [le_div_iff₀ (spread_pos x z), ← s x z, ← mul_assoc, ← mul_pow, ← mul_assoc, ← h, ← b z]; exact le_of_eq (by ring)

end SteinbergRankThree.Half

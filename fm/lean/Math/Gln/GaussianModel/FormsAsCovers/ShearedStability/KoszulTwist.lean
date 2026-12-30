import Gln.GaussianModel.FormsAsCovers.ShearedStability.Slopes
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Polynomial.FieldDivision

noncomputable section
namespace FormsAsCovers.Shear
open CategoryTheory Limits Real Set RamanujanBound RamanujanBound.Slicing RamanujanBound.Descent

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] [IsTriangulated D] {σ : Stability D} {F : D ⥤ D} [F.CommShift ℤ] [F.IsTriangulated] {A B E : D} {d n : ℕ} {θ β C K : ℝ}

variable (F) in
def VanishesAfterFibres : ℕ → D → Prop
  | 0, E => IsZero E
  | d + 1, E => ∃ K, IsExt E (F.obj E) K ∧ VanishesAfterFibres d K

variable (F) in
theorem ext_iterate (t : IsExt A E B) (k : ℕ) : IsExt (F.obj^[k] A) (F.obj^[k] E) (F.obj^[k] B) := by
  induction k generalizing A E B with
  | zero => exact t
  | succ k ih => exact ih (t.map F)

namespace VanishesAfterFibres

theorem rk_le (h : VanishesAfterFibres F d E) (a : ∀ k ≤ d, σ.above (θ - π / 2) (F.obj^[k + 1] E)) : σ.rk θ E ≤ d * σ.rk θ (F.obj E) := by
  induction d generalizing E θ with
  | zero => simpa [σ.mass_zero h] using σ.rk_le_mass θ E
  | succ d ih =>
    obtain ⟨K, t, h⟩ := h
    grw [σ.rk_le₁ t θ, ih (θ := θ - π) h fun k l => (ext_iterate F t (k + 1)).above₃ (a k (by omega)) (a (k + 1) (by omega)).mono,
      σ.rk_le₃ (t.map F), σ.rk_of_above (θ := θ - π) (E := F.obj (F.obj E)) (a 1 (by omega)), sub_add_cancel]
    push_cast; linarith

theorem below (h : VanishesAfterFibres F (d + 1) E) (a : ∀ k < d, σ.below (θ + π) (F.obj^[k] E)) (b : σ.below θ (F.obj^[d] E)) : σ.below θ (F.obj^[d + 1] E) := by
  induction d generalizing E with
  | zero => obtain ⟨K, t, z⟩ := h; exact t.below₂ b (.zero z)
  | succ d ih =>
    obtain ⟨K, t, h⟩ := h
    exact (ext_iterate F t (d + 1)).below₂ b (ih h (fun k l => (ext_iterate F t k).below₃ (a k (by omega)) (a (k + 1) (by omega)))
      ((ext_iterate F t d).below₃ (a d (by omega)) b))

open Polynomial in
theorem exists_combination {ι : Type} [Fintype ι] (deg : ι → ℕ) {p : ι → ℝ} (h : ∑ i, p i ≠ 0) (q : ι → ℝ) (l : d ≤ n) :
    ∃ c : ℕ → ℝ, ∀ u : ℕ → ℝ, (fwdDiff 1)^[d + 1] u = 0 → ∑ i, q i * u (deg i) = ∑ k ∈ .range (n + 1), c k * ∑ i, p i * u (deg i + k) := by
  let P (p : ι → ℝ) : ℝ[X] := ∑ i, p i • X ^ deg i
  obtain ⟨a, b, e⟩ : IsCoprime ((X - Polynomial.C (1 : ℝ)) ^ (d + 1)) (P p) :=
    .pow_left ((irreducible_X_sub_C 1).coprime_iff_not_dvd.2 (by rw [dvd_iff_isRoot]; simpa [P, eval_finsetSum] using h))
  have m := (monic_X_sub_C (1 : ℝ)).pow (d + 1)
  have dm : ((X - Polynomial.C (1 : ℝ) : ℝ[X]) ^ (d + 1)).natDegree = d + 1 := by rw [natDegree_pow, natDegree_X_sub_C, mul_one]
  obtain ⟨c, w, lt, e⟩ : ∃ c w : ℝ[X], c.natDegree < n + 1 ∧ P q = c * P p + w * (X - Polynomial.C (1 : ℝ)) ^ (d + 1) :=
    ⟨_, P q * a + P q * b /ₘ (X - Polynomial.C (1 : ℝ)) ^ (d + 1) * P p, (natDegree_modByMonic_lt (P q * b) m fun k => by rw [k] at dm; simp at dm).trans_le (by omega),
      by linear_combination -P q * e - P p * modByMonic_add_div (P q * b) ((X - Polynomial.C (1 : ℝ)) ^ (d + 1))⟩
  refine ⟨c.coeff, fun u z => ?_⟩
  let T : Module.End ℝ (ℕ → ℝ) := .funLeft ℝ ℝ (· + 1)
  have pow k (u : ℕ → ℝ) j : (T ^ k) u j = u (k + j) := by
    induction k generalizing u with
    | zero => simp
    | succ k ih => rw [pow_succ, Module.End.mul_apply, ih, add_right_comm]; rfl
  replace z : ((T - 1) ^ (d + 1)) u = 0 := (Module.End.pow_apply ..).trans z
  simp only [Finset.mul_sum, mul_left_comm (c.coeff _)]
  rw [Finset.sum_comm]
  simpa [z, P, pow, aeval_eq_sum_range' lt, Finset.mul_sum] using congrArg (aeval T · u 0) e

theorem fwdDiff_eq (h : VanishesAfterFibres F d E) {ζ : D → ℝ} (add : TriAdditive ζ) : (fwdDiff 1)^[d] (fun k => ζ (F.obj^[k] E)) = 0 := by
  induction d generalizing E with
  | zero => exact funext fun k => add.zero (Function.Iterate.rec IsZero h (fun _ => F.map_isZero) k)
  | succ d ih =>
    obtain ⟨K, t, h⟩ := h
    exact (congrArg _ (funext fun k => sub_eq_of_eq_add' (add (ext_iterate F t k)))).trans (ih h)

end VanishesAfterFibres

theorem abs_rank_sub_rk (h : σ.Between (-(π / 2)) (π / 2 + β) E) (p : 0 ≤ β) : |rank σ E - σ.rk 0 E| ≤ β * σ.mass E := by
  rw [rank_additive σ (σ.isExt (π / 2) E), ← σ.rk_lo (a := π / 2) E, σ.rk_eq_proj (h.1.between_lo (π / 2)).mono, ← rank_eq_proj, add_sub_cancel_left]
  grw [← σ.mass_hi_le (π / 2) E]
  simpa [rank] using (Complex.abs_re_le_norm _).trans (σ.norm_Z_sub_le (θ := π / 2) (w := β) (h.2.between_hi (π / 2)).mono)

theorem strict_rank_iterate_twist (dies : ∀ E, VanishesAfterFibres F (d + 1) E) (low : ∀ k ≤ n + d + 1, σ.Lowers σ.toSlicing F.obj^[k] (π / 4))
    (up : σ.Raises σ.toSlicing F.obj 0) (mass : ∀ k ≤ n, ∀ E, σ.mass (F.obj^[k] E) ≤ K * σ.mass E)
    (charge : ∀ E, ‖σ.Z E‖ ≤ C * ∑ k ∈ .range (n + 1), |rank σ (F.obj^[k] E)|) (hC : 0 < C) (hK : 0 ≤ K) (hβ : β ∈ Icc 0 (1 / 5))
    (small : C * (n + 1) * (d + 1) ^ n * (2 * K + 1) * β ≤ 1 / 8) : Strict σ (fun E => rank σ (F.obj^[n] E)) β := by
  intro E b
  obtain ⟨β₀, β₁⟩ := hβ
  have m := σ.mass_nonneg E
  have a k (l : k ≤ n + d + 1) : σ.above (-(π / 2)) (F.obj^[k] E) := (low k l b.1).mono
  have near k (l : k ≤ n) : |rank σ (F.obj^[k] E) - σ.rk 0 (F.obj^[k] E)| ≤ β * (K * σ.mass E) := by
    grw [abs_rank_sub_rk ⟨a k (by omega), Function.Iterate.rec (σ.below (π / 2 + β)) b.2 (fun _ h => (up h).mono) k⟩ β₀, mass k l]
  have grows j : ∀ k, k + j = n → σ.rk 0 (F.obj^[k] E) ≤ (d + 1) ^ j * σ.rk 0 (F.obj^[n] E) := by
    induction j with
    | zero => rintro k rfl; simp
    | succ j ih =>
      intro k e
      grw [(dies _).rk_le fun i l => by rw [← Function.iterate_add_apply]; exact (a _ (by omega)).mono, ← Function.iterate_succ_apply' F.obj,
        ih (k + 1) (by omega), pow_succ', mul_assoc, Nat.cast_succ]
  have one : (1 : ℝ) ≤ d + 1 := by simp
  have each k (l : k ∈ Finset.range (n + 1)) : |rank σ (F.obj^[k] E)| ≤ (d + 1) ^ n * (rank σ (F.obj^[n] E) + 2 * β * K * σ.mass E) := by
    rw [Finset.mem_range_succ_iff] at l
    have g := grows (n - k) k (by omega)
    grw [pow_le_pow_right₀ one (n.sub_le k)] at g
    · have := abs_le.1 (near k l)
      have : |rank σ (F.obj^[k] E)| ≤ σ.rk 0 (F.obj^[k] E) + β * (K * σ.mass E) := by
        rw [abs_le]; constructor <;> linarith [σ.rk_nonneg 0 (F.obj^[k] E)]
      nlinarith [(abs_le.1 (near n le_rfl)).1, one_le_pow₀ (n := n) one, show 0 ≤ β * (K * σ.mass E) by positivity]
    · simp
  have z := (charge E).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_card_nsmul _ _ _ each) hC.le)
  rw [Finset.card_range, nsmul_eq_mul, Nat.cast_succ] at z
  have := pi_gt_three; have := pi_lt_d2
  have wide : σ.mass E / 8 ≤ ‖σ.Z E‖ := by
    nlinarith [σ.mass_mul_cos_le (θ := 1 / 2) (w := 13 / 10) b.mono (by angles), one_sub_sq_div_two_le_cos (x := 13 / 10), σ.proj_le (1 / 2) E]
  refine le_of_mul_le_mul_left (a := C * (n + 1) * (d + 1) ^ n) ?_ (by positivity)
  linarith [mul_le_mul_of_nonneg_right small m]

end FormsAsCovers.Shear

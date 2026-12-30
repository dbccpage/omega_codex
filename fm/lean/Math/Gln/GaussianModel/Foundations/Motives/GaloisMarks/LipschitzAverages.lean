import Gln.GaussianModel.Foundations.Motives.GaloisMarks.Defs
import Gln.GaussianModel.Foundations.Motives.Averages.Basic

noncomputable section
namespace GaussianFoundations.Motives
open GaussianFoundations.Flag MeasureTheory Set Filter Real
open Integers (PrimePlace placesOver window primesIn weight_pos)
variable {ι ℓ ℓ' P ξ ξ' M : ℝ} {p : Nat.Primes}

namespace Marks

def weights (ℓ P : ℝ) : Nat.Primes →₀ ℝ := .indicator (primesIn ℓ P) fun p _ => log p / p

theorem weights_apply : weights ℓ P p = if P ≤ log p ∧ log p < P + ℓ then log p / p else 0 := by classical simp [weights, Finsupp.indicator_apply]
theorem weights_nonneg (ℓ P p) : 0 ≤ weights ℓ P p := by rw [weights_apply]; split_ifs; exacts [(weight_pos p).le, le_rfl]
theorem support_weights : (weights ℓ P).support = primesIn ℓ P := by ext p; simp [weights_apply, (weight_pos p).ne']
theorem weights_of_mem (h : p ∈ primesIn ℓ P) : weights ℓ P p = log p / p := Finsupp.indicator_of_mem h _

theorem degree_weights : (weights ℓ P).degree = ∑ p ∈ primesIn ℓ P, log p / p :=
  Finset.sum_congr support_weights fun _ => weights_of_mem

theorem weights_add (h : 0 ≤ ℓ) (h' : 0 ≤ ℓ') (P) : weights (ℓ + ℓ') P = weights ℓ P + weights ℓ' (P + ℓ) := by
  ext p; simp only [Finsupp.add_apply, weights_apply]; grind

theorem degree_eq {u : Nat.Primes →₀ ℝ} {S} (h : u.support ⊆ S) : u.degree = ∑ p ∈ S, u p := Finset.sum_subset h (by simp)
theorem degree_nonneg {u : Nat.Primes →₀ ℝ} (h : ∀ p, 0 ≤ u p) : 0 ≤ u.degree := Finset.sum_nonneg fun p _ => h p

@[simp] theorem degree_smul (c : ℝ) (u : Nat.Primes →₀ ℝ) : (c • u).degree = c * u.degree := by
  rw [degree_eq Finsupp.support_smul, degree_eq le_rfl, Finset.mul_sum]; rfl

theorem abs_weights_sub (h : ξ ≤ ξ') (ℓ p) : |weights ℓ ξ p - weights ℓ ξ' p| ≤ weights (ξ' - ξ) ξ p + weights (ξ' - ξ) (ξ + ℓ) p := by
  have := weight_pos p; simp only [weights_apply]; grind

def Weighs (M : ℝ) : Prop := ∀ ⦃ℓ P ξ⦄, 0 ≤ ℓ → ξ ≤ P → |(weights ℓ P).degree - ℓ| ≤ M * exp (-ξ / 4)

theorem Weighs.mono {N} (h : Weighs M) (l : M ≤ N) : Weighs N := fun _ _ _ a b => (h a b).trans (by gcongr)

theorem exists_weighs [PrimeWeights] : ∃ M > 0, Weighs M :=
  PrimeWeights.sum_primesIn.imp fun _ ⟨c, h⟩ => ⟨c, fun ℓ P _ a b => degree_weights ▸ (h ℓ a P).trans (by gcongr)⟩

end Marks
open Marks

theorem windowLoads_eq : windowLoads ι ξ = (weights ι ξ).degree⁻¹ • weights ι ξ := by
  classical
  ext p; rw [degree_weights]; simp [windowLoads, weights, Finsupp.indicator_apply, div_eq_inv_mul _ (Finset.sum ..)]

theorem windowLoads_apply : windowLoads ι ξ p = if ξ ≤ log p ∧ log p < ξ + ι then log p / p / ∑ q ∈ primesIn ι ξ, log q / q else 0 := by
  classical simp [windowLoads, Finsupp.indicator_apply]

theorem windowLoads_nonneg (ι ξ p) : 0 ≤ windowLoads ι ξ p := by
  rw [windowLoads_eq]; exact mul_nonneg (inv_nonneg.2 (degree_nonneg (weights_nonneg _ _))) (weights_nonneg ..)

theorem support_windowLoads : (windowLoads ι ξ).support = primesIn ι ξ :=
  (Finsupp.support_indicator_subset ..).antisymm fun p h => by
    rw [Finsupp.mem_support_iff, Finsupp.indicator_of_mem h]
    exact (div_pos (weight_pos p) (Finset.sum_pos (fun q _ => weight_pos q) ⟨p, h⟩)).ne'

theorem degree_windowLoads_le (ι ξ) : (windowLoads ι ξ).degree ≤ 1 := by rw [windowLoads_eq, degree_smul]; exact inv_mul_le_one

theorem degree_windowLoads (h : (primesIn ι ξ).Nonempty) : (windowLoads ι ξ).degree = 1 := by
  rw [windowLoads_eq, degree_smul, degree_weights]; exact inv_mul_cancel₀ (Finset.sum_pos (fun q _ => weight_pos q) h).ne'

theorem eventually_degree_windowLoads [PrimeWeights] (h : 0 < ι) : ∀ᶠ ξ in atTop, (windowLoads ι ξ).degree = 1 :=
  ((PrimeWeights.tendsto_sum h.le).eventually_ne h.ne').mono fun _ n => degree_windowLoads (Finset.nonempty_of_sum_ne_zero n)

theorem _root_.Filter.Eventually.far {Q : ℝ → Prop} (h : ∀ᶠ ξ in atTop, Q ξ) : ∀ᶠ j in atTop, ∀ ξ, Far j ξ → Q ξ :=
  ((tendsto_pow_atTop four_ne_zero).comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually (eventually_forall_ge_atTop.2 h)

theorem Marks.Weighs.near (h : Weighs M) (i : 0 < ι) (l : ξ ≤ ξ') : ∃ u : Nat.Primes →₀ ℝ,
    u.degree ≤ M * exp (-ξ / 4) / ι ∧ ∀ p, |windowLoads ι ξ' p - ι⁻¹ * weights ι ξ' p| ≤ u p := by
  refine ⟨|(weights ι ξ').degree⁻¹ - ι⁻¹| • weights ι ξ', ?_, fun p => by simp [windowLoads_eq, ← sub_mul, abs_of_nonneg (weights_nonneg ..)]⟩
  grw [← h i.le l, degree_smul]
  obtain e | e := (degree_nonneg (weights_nonneg ι ξ')).eq_or_lt
  · rw [← e, mul_zero]; positivity
  · rw [inv_sub_inv e.ne' i.ne', abs_div, abs_of_pos (mul_pos e i), abs_sub_comm]; field_simp; rfl

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {m : PrimePlace L → L.SubspaceFlag} {u w w' : Nat.Primes →₀ ℝ} {s s' b : ℝ}

theorem avg_windowLoads (h : IsMarks D m) (ι ξ x) : Avg D (windowLoads ι ξ) (exp x) m := ⟨windowLoads_nonneg _ _, exp_pos _, h⟩

theorem Marks.smul_le_shift {y : L.SubspaceFlag} (h : y.LawSupportedIn (Icc (-b) b)) {c d e : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (l : |c - d| ≤ e) :
    c • y ≤ (d • y).shift (e * b) := by
  rw [← excess_nonpos_iff, excess, smul_eq _ hc, smul_eq _ hd, integral_joint_comp_self _ _ _ fun p => max (p.1 - p.2 - e * b) 0]
  refine integral_nonpos_of_ae (Eventually.mono h fun x hx => max_le ?_ le_rfl)
  rw [← sub_mul, Pi.zero_apply, sub_nonpos]; exact (le_abs_self _).trans (abs_mul _ x ▸ mul_le_mul l (abs_le.2 hx) (abs_nonneg _) ((abs_nonneg _).trans l))

variable [Averages L]

theorem Avg.d2_loads (h : Avg D w s m) (k : Avg D w' s' m) (p : 0 ≤ b) (n : ∀ ω, ‖m ω‖ ≤ b) (l : ∀ p, |w p - w' p| ≤ u p) :
    d2 (average D w s m) (average D w' s' m) ≤ (u.degree + 2 * (|s - s'| / s) * w'.degree) * b := by
  classical
  set S := w.support ∪ w'.support ∪ u.support
  have sub : w.support ⊆ S ∧ w'.support ⊆ S ∧ u.support ⊆ S := by grind
  have hs := h.pos
  have a := (h.d2_smul_le_sum k sub.1 sub.2.1).trans <| Finset.sum_le_sum (g := fun p => (s * u p + |s - s'| * w' p) * b) fun q _ => by
    refine (integral_mono_of_nonneg (.of_forall fun _ => d2_nonneg ..) (integrable_const ((s * u q + |s - s'| * w' q) * b))
      (.of_forall fun v => ?_)).trans (by simp)
    dsimp only
    grw [d2_smul_smul _ (mul_nonneg hs.le (h.nonneg q)) (mul_nonneg k.pos.le (k.nonneg q)), n, abs_sub_le _ (s * w' q), ← mul_sub, ← sub_mul,
      abs_mul, abs_mul, l, abs_of_pos hs, abs_of_nonneg (k.nonneg q)]
  rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← degree_eq sub.2.2, ← degree_eq sub.2.1] at a
  refine le_of_mul_le_mul_left ?_ hs
  grw [← d2_smul _ _ hs.le, d2_triangle _ (s' • average D w' s' m), a, d2_smul_smul _ k.pos.le hs.le, k.norm_le,
    k.integral_le (fun ω => (m ω).norm_nonneg) (.of_forall n), abs_sub_comm s']
  apply le_of_eq; field_simp; ring

theorem Avg.shift_loads (h : Avg D w s m) (k : Avg D w' s' m) (n : ∀ ω, (m ω).LawSupportedIn (Icc (-b) b)) (l : ∀ p, |w p - w' p| ≤ u p) (τ) :
    average D w s m τ ≤ average D w' s' m (τ - (u.degree + 2 * (|s - s'| / s) * w'.degree) * b) := by
  classical
  set S := w.support ∪ w'.support ∪ u.support
  have sub : w.support ⊆ S ∧ w'.support ⊆ S ∧ u.support ⊆ S := by grind
  have hs := h.pos
  have a := h.smul_le_shift k sub.1 sub.2.1 (c := fun p => (s * u p + |s - s'| * w' p) * b) fun q _ => .of_forall fun v =>
    Marks.smul_le_shift (n _) (mul_nonneg hs.le (h.nonneg q)) (mul_nonneg k.pos.le (k.nonneg q)) <| by
      grw [abs_sub_le _ (s * w' q), ← mul_sub, ← sub_mul, abs_mul, abs_mul, l, abs_of_pos hs, abs_of_nonneg (k.nonneg q)]
  rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← degree_eq sub.2.2, ← degree_eq sub.2.1] at a
  have c := Marks.smul_le_shift (mul_neg w'.degree b ▸ k.average_lawSupportedIn (.of_forall n)) k.pos.le hs.le (abs_sub_comm ..).le
  have := (le_def.1 a (s * τ)).trans ((shift_apply ..).trans_le (le_def.1 c _))
  rw [shift_apply, Flag.smul_apply _ hs, Flag.smul_apply _ hs] at this
  convert this using 2 <;> field_simp; ring

theorem lipschitz_windowLoads [PrimeWeights] (i : ι ∈ Ioc 0 (1 / 2)) : ∃ C, ∀ (m : PrimePlace L → L.SubspaceFlag) (b t ξ ξ' : ℝ), IsMarks D m → 0 ≤ b →
    (∀ ω, ‖m ω‖ ≤ b) → ξ ≤ ξ' → d2 (average D (windowLoads ι ξ') (exp (ξ' - t)) m) (average D (windowLoads ι ξ) (exp (ξ - t)) m) ≤
      (3 / ι * (ξ' - ξ) + C * exp (-ξ / 4)) * b := by
  obtain ⟨M, -, h⟩ := exists_weighs
  refine ⟨4 * M / ι, fun m b t ξ ξ' k p n l => ?_⟩
  obtain ⟨u, a, hu⟩ := h.near i.1 l
  obtain ⟨u', a', hu'⟩ := h.near i.1 (le_refl ξ)
  obtain ⟨i, j⟩ := i
  have d := sub_nonneg.2 l
  refine ((avg_windowLoads k ι ξ' _).d2_loads (avg_windowLoads k ι ξ _) p n
    (u := u + u' + ι⁻¹ • (weights (ξ' - ξ) ξ + weights (ξ' - ξ) (ξ + ι))) fun q => ?_).trans ?_
  · have := mul_le_mul_of_nonneg_left (abs_weights_sub l ι q) (abs_nonneg ι⁻¹)
    rw [← abs_mul, abs_of_pos (inv_pos.2 i), mul_sub] at this
    have x := hu q; have y := hu' q
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, abs_le] at *; constructor <;> linarith
  · have e : |exp (ξ' - t) - exp (ξ - t)| / exp (ξ' - t) ≤ ξ' - ξ := by
      rw [abs_of_nonneg (by simpa), sub_div, ← exp_sub, ← exp_sub, sub_self, exp_zero]; linarith [add_one_le_exp (ξ - t - (ξ' - t))]
    have x := (abs_le.1 (h d (le_refl ξ))).2; have y := (abs_le.1 (h d (le_add_of_nonneg_right (a := ξ) i.le))).2
    simp only [map_add, degree_smul]
    grw [degree_windowLoads_le, e, a, a']; gcongr ?_ * b; field_simp; rw [neg_div] at x y; nlinarith

end GaussianFoundations.Motives

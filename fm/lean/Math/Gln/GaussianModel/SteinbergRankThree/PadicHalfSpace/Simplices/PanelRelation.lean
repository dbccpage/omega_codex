import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Simplices.Units
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Polynomial.UniqueFactorization

noncomputable section
namespace SteinbergRankThree.Half
open scoped NNReal MatrixGroups Pointwise Matrix
open Set Hs

variable [Datum]

namespace Vertex

variable {u v : Vertex} {θ η : Hs → Cl} {d : Vertex → ℤ} {s t : GL (Fin 3) ℚ_[ℓ]}

def tension (s : GL (Fin 3) ℚ_[ℓ]) (m : Vertex → ℝ) : ℝ := ∑ i, m (corner (s * side i) 1) - ℓ * m (corner s 0) - m (corner s 2)

theorem tension_smul (s m) : tension 1 (fun v => m (s • v)) = tension s m := by simp only [tension, smul_corner, one_mul, mul_one]

theorem tension_congr (a : corner s 0 = corner t 0) (b : corner s 2 = corner t 2) (m) : tension s m = tension t m := by
  simp only [tension, ← finsum_chambers, a, b]

def HasHarmonicLogNorm (θ : Hs → Cl) : Prop := (∀ z, θ z ≠ 0) ∧ tension 1 (fun v => Real.logb ℓ ‖θ (pt v)‖) = 0

theorem hasHarmonicLogNorm_const {c : Cl} (n : c ≠ 0) : HasHarmonicLogNorm fun _ => c := ⟨fun _ => n, by simp [tension]; ring⟩

theorem HasHarmonicLogNorm.mul_iff (h : HasHarmonicLogNorm θ) : (HasHarmonicLogNorm fun z => θ z * η z) ↔ HasHarmonicLogNorm η := by
  simp only [HasHarmonicLogNorm, mul_ne_zero_iff_left (h.1 _)]
  refine and_congr_right fun n => Eq.congr_left ?_
  have := h.2
  simp only [tension, norm_mul, Real.logb_mul (norm_ne_zero_iff.2 (h.1 _)) (norm_ne_zero_iff.2 (n _)), Finset.sum_add_distrib] at this ⊢
  linarith

theorem HasOrders.hasHarmonicLogNorm_iff (h : HasOrders θ d) : HasHarmonicLogNorm θ ↔ tension 1 (fun v => -d v) = 0 := by simp [HasHarmonicLogNorm, h.ne_zero, h.logb]

theorem hasHarmonicLogNorm_line {b c : ℚ_[ℓ]} (n : ![b, 0, c] ≠ 0) : HasHarmonicLogNorm (·.form ![b, 0, c]) := by
  have e (k) {i} (h : i ≠ 2) : ‖b • (pt (corner 1 k)).vec i + c • 1‖ = ‖b‖ * ‖(pt (corner 1 k)).vec i‖ ⊔ ‖c‖ := by
    have o := orth_of_mem (pt_corner_mem 1 k) (b • Pi.single i 1 + c • Pi.single 2 1)
    simp only [← NNReal.coe_le_coe] at o
    exact le_antisymm ((IsUltrametricDist.norm_add_le_max ..).trans (by simp [norm_smul])) (max_le (by simpa [h] using o i) (by simpa [h] using o 2))
  have q {y z : Hs} {i j} : Real.logb ℓ ‖y.vec i‖ = Real.logb ℓ ‖z.vec j‖ → ‖y.vec i‖ = ‖z.vec j‖ :=
    Real.logb_injOn_pos one_lt_real (by simp) (by simp)
  have x : ‖(pt (corner 1 1)).vec 0‖ = ‖(pt (corner 1 2)).vec 0‖ := q (by simp [logb_vec_corner])
  have y : ‖(pt (corner 1 1)).vec 1‖ = ‖(pt (corner 1 0)).vec 0‖ := q (by simp [logb_vec_corner])
  have f (a) : ‖(pt (corner (side (some a)) 1)).form ![b, 0, c]‖ = ‖b • (pt (corner 1 1)).vec 1 + c • 1‖ := by
    rw [corner_eq_smul, ← coe_nnnorm, spread_eq_one.1 (spread_pt_smul ..)]
    simp [vec_smul, factor, form_apply, val_side, Fin.sum_univ_three]
  refine ⟨fun _ => form_eq_zero.not.2 n, ?_⟩
  simp only [tension, one_mul, Fintype.sum_option, f]
  simp [form_apply, Fin.sum_univ_three, e, x, y]

theorem hasHarmonicLogNorm_form {a} (n : a ≠ 0) : HasHarmonicLogNorm (·.form a) := by
  obtain ⟨m, b, k, l, e⟩ : ∃ (m : Matrix (Fin 3) (Fin 3) ℚ_[ℓ]) (b : _), ((∀ i j, ‖m i j‖ ≤ 1) ∧ ‖m.det‖ = 1) ∧
      ((‖m 0 2‖ < 1 ∧ ‖m 1 2‖ < 1) ∧ m 2 = ![0, 0, 1]) ∧ ![b, 0, a 2] ᵥ* m = a := by
    have c {x y : ℚ_[ℓ]} (l : ‖x‖ ≤ ‖y‖) : ‖x‖ / ‖y‖ ≤ 1 ∧ y * (x / y) = x :=
      ⟨div_le_one_of_le₀ l (by simp), mul_div_cancel_of_imp' fun e => by simpa [e] using l⟩
    rcases le_total ‖a 1‖ ‖a 0‖ with l | l <;>
      [use !![1, a 1 / a 0, 0; 0, 1, 0; 0, 0, 1], a 0; use !![a 0 / a 1, 1, 0; 1, 0, 0; 0, 0, 1], a 1] <;>
      simp [Fin.forall_fin_succ, Matrix.det_fin_three, c l, funext_iff]
  obtain ⟨s, rfl⟩ : ∃ s : GL (Fin 3) ℚ_[ℓ], s.1 = m := ⟨.mkOfDetNeZero m (norm_ne_zero_iff.1 (by simp [k.2])), rfl⟩
  have k := mem_maximalAt.2 k
  have z : ![b, 0, a 2] ≠ 0 := fun z => n (by rw [← e, z, Matrix.zero_vecMul])
  obtain ⟨d, h⟩ := exists_hasOrders_form z
  rw [((h.comp_smul s).congr (η := (·.form a)) fun z => by rw [form_smul, e]; simp [factor, l.2, form_apply, Fin.sum_univ_three]).hasHarmonicLogNorm_iff,
    tension_smul s fun v => -d v, tension_congr (by simp [corner_zero, (mem_maximalAt_iff_origin.1 k).1]) ((corner_two_iff k).2 l.1)]
  exact h.hasHarmonicLogNorm_iff.1 (hasHarmonicLogNorm_line z)

open MvPolynomial

theorem polynomial_ext {P Q : MvPolynomial (Fin 2) Cl} (h : ∀ z : Hs, eval (coord z) P = eval (coord z) Q) : P = Q := by
  obtain ⟨p, e⟩ := (Polynomial.Bivariate.equivMvPolynomial Cl).surjective (P - Q)
  obtain ⟨z, -, -, -, l⟩ := exists_orth p one_ne_zero one_ne_zero
  have k : Polynomial.evalEvalRingHom (z.vec 0) (z.vec 1) = (eval (coord z)).comp (Polynomial.Bivariate.equivMvPolynomial Cl).toRingHom := by
    ext <;> simp [coord_eq]
  have k : p.evalEval (z.vec 0) (z.vec 1) = 0 := by simpa [e, h] using RingHom.congr_fun k p
  rw [← sub_eq_zero, ← e, show p = 0 by ext j i; simpa [k] using l i j, map_zero]

def slackPolynomials : Submonoid (MvPolynomial (Fin 2) Cl) where
  carrier := {Q | ∀ P, P ∣ Q → HasHarmonicLogNorm fun z => eval (coord z) P}
  one_mem' P h := by
    obtain ⟨c, u, rfl⟩ := isUnit_iff_eq_C_of_isReduced.1 (isUnit_of_dvd_one h)
    simpa using hasHarmonicLogNorm_const u.ne_zero
  mul_mem' a b P h := by
    obtain ⟨P, Q, p, q, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul h
    simpa using (a P p).mul_iff.2 (b Q q)

theorem exists_slack_form {a} (n : a ≠ 0) : ∃ Q ∈ slackPolynomials, ∀ z : Hs, eval (coord z) Q = z.form a := by
  obtain ⟨L, l, e⟩ : ∃ L : MvPolynomial (Fin 2) Cl, L.totalDegree ≤ 1 ∧ ∀ z : Hs, eval (coord z) L = z.form a :=
    ⟨∑ i, a i • ![X 0, X 1, 1] i, totalDegree_finsetSum_le fun i _ => (totalDegree_smul_le ..).trans (by fin_cases i <;> simp),
      by simp [Fin.sum_univ_three, form_apply, Algebra.smul_def, coord_eq]⟩
  refine ⟨L, ?_, e⟩
  rintro P ⟨Q, rfl⟩
  have h := hasHarmonicLogNorm_form n
  simp only [← e, map_mul] at h
  obtain ⟨p, q⟩ := mul_ne_zero_iff.1 (h.1 (pt origin))
  rw [totalDegree_mul_of_isDomain (ne_zero_of_map p) (ne_zero_of_map q)] at l
  obtain k | k : P.totalDegree = 0 ∨ Q.totalDegree = 0 := by omega
  · rw [totalDegree_eq_zero_iff_eq_C.1 k] at p ⊢; simpa using hasHarmonicLogNorm_const p
  · refine (HasHarmonicLogNorm.mul_iff (θ := fun z => eval (coord z) Q) ?_).1 (by simpa only [mul_comm] using h)
    rw [totalDegree_eq_zero_iff_eq_C.1 k] at q ⊢; simpa using hasHarmonicLogNorm_const q

theorem exists_slack_mul {𝕜} (h : IsFn 𝕜 θ) : ∃ Q ∈ slackPolynomials, ∃ P, ∀ z : Hs, eval (coord z) P = eval (coord z) Q * θ z := by
  induction h using IsFn.induction with
  | const c => exact ⟨1, one_mem _, C c, by simp⟩
  | coord i => exact ⟨1, one_mem _, X i, by simp⟩
  | wall _ h =>
    obtain ⟨a, h : _ = _, rfl⟩ := h
    have n : a ≠ 0 := by rintro rfl; simp at h
    obtain ⟨Q, m, e⟩ := exists_slack_form n
    exact ⟨Q, m, 1, by simp [e, n]⟩
  | add f g _ _ a b =>
    obtain ⟨⟨Q, m, P, a⟩, S, n, R, b⟩ := And.intro a b
    exact ⟨_, mul_mem m n, P * S + Q * R, fun z => by simp [a, b]; ring⟩
  | mul f g _ _ a b =>
    obtain ⟨⟨Q, m, P, a⟩, S, n, R, b⟩ := And.intro a b
    exact ⟨_, mul_mem m n, P * R, fun z => by simp [a, b]; ring⟩

theorem HasOrders.slack (h : HasOrders θ d) : HasHarmonicLogNorm θ := by
  obtain ⟨⟨Q, m, P, a⟩, S, n, R, b⟩ := And.intro (exists_slack_mul h.isFn) (exists_slack_mul h.isInv)
  have := mul_mem m n P ⟨R, polynomial_ext fun z => by have := h.ne_zero z; simp only [map_mul, a, b]; field_simp⟩
  exact (m Q dvd_rfl).mul_iff.1 (by simpa only [a] using this)

theorem finsum_divisor (h : d ∈ divisors) (s) : ∑ᶠ w ∈ {w | IsChamber (corner s 2) (corner s 0) w}, d w = ℓ * d (corner s 0) + d (corner s 2) := by
  obtain ⟨θ, h⟩ := comp_smul_mem_divisors s h
  have := (tension_smul s fun v => -d v).symm.trans (h.hasHarmonicLogNorm_iff.1 h.slack)
  rw [tension, Finset.sum_neg_distrib] at this
  rw [finsum_chambers, ← Int.cast_inj (α := ℝ)]; push_cast; linarith

theorem exists_divisor_iff (h : IsSimplex {u, v}) (n : u ≠ v) (m : Vertex → ℤ) (a : m u = 0) (b : m v = 0) :
    (∃ d ∈ divisors, ∀ w, IsSimplex {u, v, w} → d w = m w) ↔ ∑ᶠ w ∈ {w | IsChamber u v w}, m w = 0 := by
  refine ⟨fun ⟨d, k, e⟩ => ?_, exists_divisor_of_sum h n m a b⟩
  rw [← e _ (h.mono (by grind))] at a b
  rw [← finsum_mem_congr (s := {w | IsChamber u v w}) rfl fun w c => e w c.1]
  revert a b
  exact h.edge_induction_on_standard_panel (fun u v k a b => by simpa only [isChamber_comm (u := u)] using k b a) (fun s a b => by rw [finsum_divisor k, a, b]; simp) n

end Vertex
end SteinbergRankThree.Half

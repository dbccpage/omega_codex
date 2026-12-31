import Gln.GaussianModel.Foundations.Motives.Reductions.Curve

noncomputable section
namespace GaussianFoundations.Motives.GaloisCurveConstruction
open Places Rules MeasureTheory Filter Topology Set Metric
open Integers (locDist le_locDist log_prime_pos)
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} (D : PrimeDivisors L Nat.Primes) (K : ℕ → (Z → ℝ) → L.Sub Unit) (p : Nat.Primes) (v : L.Place)

def Crosses (θ : Z) : Prop := ∀ (w : ℕ) (ψ α : Z → ℝ), IsOpenProfile ψ → IsOpenProfile α → mass ψ < w → ∀ h > 0,
  (∀ z, 0 < α z → α z + h / Z.exp z ≤ ψ (z * θ⁻¹)) → ReductionLE v (h * Real.log p / p * D.ord p v) (K w ψ) (K w α)

def Separates : Prop := ∀ (w : ℕ) (ξ : ℝ) (φ ψ : Z → ℝ), IsOpenProfile φ → IsOpenProfile ψ → mass (φ ⊔ ψ) < w →
  φ ⊓ ψ = 0 → (∀ z, 0 < (φ ⊔ ψ) z → Z.pos z ∈ Ioo ξ (ξ + Real.log p)) → val v (K w φ) ⊔ val v (K w ψ) = ⊤

def IsPeriod (u : Z) : Prop := ∀ (w : ℕ) ψ, IsOpenProfile ψ → mass ψ < w → val v (K w (Z.shift u ψ)) = val v (K w ψ)

variable {D K p v} {u θ : Z} (s : Separates K p v) (rank : ∀ {w : ℕ} {ψ}, IsOpenProfile ψ → mass ψ < w → rk (K w ψ) = 1 - mass ψ / w)
include s rank

theorem Separates.eq_one_of_le (l : |Z.pos u| < Real.log p) {c : ℝ} (c0 : 0 < c) (h : ∀ α, IsOpenProfile α → (∀ z, 0 < α z → -1 ≤ Z.pos z ∧ α z = 1) →
    ∀ w : ℕ, c * mass α < w → val v (K w (c • Z.shift u α)) ≤ val v (K w α)) : u = 1 := by
  by_contra n
  obtain ⟨r, r0, r1, r2, r3⟩ : ∃ r > 0, r < 1 ∧ r < dist u 1 / 2 ∧ r < (Real.log p - |Z.pos u|) / 2 := by
    simpa using exists_between (lt_min one_pos (lt_min (half_pos (dist_pos.2 n)) (half_pos (sub_pos.2 l))))
  have near {z y : Z} (m : dist z y < r) := abs_lt.1 ((Z.abs_pos_sub_le z y).trans_lt m)
  let α := constIndicatorProfile 1 (ball (1 : Z) r)
  have a z : α z = if dist z 1 < r then 1 else 0 := by simp [α, constIndicatorProfile, indicator]
  have b z : (c • Z.shift u α) z = if dist z u < r then c else 0 := by simp [Flow.shift, a, ← dist_mul_right (z * u⁻¹) 1 u]
  have o : IsOpenProfile α := Local.isOpenProfile_constIndicatorProfile_Icc (a := -r) (b := r) zero_le_one isOpen_ball fun z m => by simpa using (near m).imp le_of_lt le_of_lt
  have m : 0 < mass α := by
    simpa [mass, α, constIndicatorProfile, integral_indicator measurableSet_ball, Measure.real, ENNReal.toReal_pos_iff] using ⟨measure_ball_pos volume (1 : Z) r0, measure_ball_lt_top⟩
  obtain ⟨w, k⟩ := exists_nat_gt (max (mass α) (max (c * mass α) (mass (c • Z.shift u α ⊔ α))))
  simp only [max_lt_iff] at k
  have := s w (min (Z.pos u) 0 - r) _ _ ((o.shift u).smul c0.le) o k.2.2 (funext fun z => ?_) fun z q => ?_
  · rw [sup_eq_right.2 (h α o (fun z q => ?_) w k.2.1)] at this
    · simpa [rank o k.1, m.ne', (m.trans k.1).ne'] using congrArg rk this
    · have := @near z 1; grind [Z.pos_one]
  · rw [Pi.inf_apply, Pi.zero_apply, a, b]; grind [dist_triangle_left u 1 z]
  · rw [Pi.sup_apply, a, b] at q
    have := @near z 1; have := @near z u; grind [Z.pos_one]

theorem Separates.eq_one (l : |Z.pos u| < Real.log p) (h : IsPeriod K v u) : u = 1 :=
  s.eq_one_of_le rank l one_pos fun α o _ w m => by rw [one_smul, h w α o (by simpa using m)]

theorem Separates.eq_frob (c : Crosses D K p v θ) (e : Z.pos u = Z.pos θ) (h : IsPeriod K v u) : θ = u := by
  refine inv_mul_eq_one.1 (s.eq_one_of_le rank (by simpa [e] using log_prime_pos p) two_pos fun α o k w m => ?_)
  have o' := (o.shift θ⁻¹).smul zero_le_two
  have := (le_locDist ..).trans_eq (c w _ α o' o (by simpa using m) _ (Real.exp_pos (-1)) fun z q => ?_)
  · rw [← h w _ o' (by simpa using m), dist_eq_two_mul_excess, Spec.rk_eq, ← (val v).rk_eq (K w (_ • _)), ← h w _ o' (by simpa using m)] at this
    convert excess_eq_zero₂.1 ((exc_nonneg (val v (K w (Z.shift u ((2 : ℝ) • Z.shift θ⁻¹ α)))) (val v (K w α))).antisymm' (by linarith)) using 3
    ext; simp [Flow.shift, mul_assoc]
  have := div_le_one_of_le₀ (Real.exp_le_exp.2 (k z q).1) (Real.exp_pos _).le
  simp [Flow.shift, (k z q).2, Flow.exp]; linarith

end GaussianFoundations.Motives.GaloisCurveConstruction

import Gln.Reciprocity.FontaineMazur.DeRham.Algebraic.Poles.CommonPoles
import Gln.Reciprocity.FontaineMazur.DeRham.Algebraic.Poles.PolesOfPowers
import Gln.Reciprocity.FontaineMazur.DeRham.Algebraic.SmallTraceModel.Existence

open Filter FontaineMazurTheory.Traces FontaineMazurTheory.Traces.Size

namespace FontaineMazurTheory.DeRham.Algebraic

theorem common_denominator (R : Rep) (d : ℕ) : ∃ B, IsModerate B ∧ ∀ᶠ ω in atTop, ∀ s : Stage R d ω,
    ∃ Δ, Δ ≠ 0 ∧ Bounded Δ (B s.S) (B s.S) ∧
      ∀ q, R.Good q → q ≤ s.L ^ ω → s.HasDenominator (s.θ Δ * (s.frob q ^ 1).trace) 0 := by
  obtain ⟨B, mB, common⟩ := common_poles R d (T := fun S => S * ((R.r * S ^ 9 + S) * R.r)) (by moderate)
  refine ⟨fun S => 2 * (4 * S) ^ 2 + B S, by moderate, ?_⟩
  filter_upwards [common, prime_powers R d (B := fun S => B S + S * ((R.r * S ^ 9 + S) * R.r)) (by moderate)]
    with ω common powers s
  obtain ⟨Δ, Δ0, hΔ, typical⟩ := common s
  obtain ⟨δ, δ0, hδ, conductor⟩ := s.exists_conductor
  have := s.two_le_S
  refine ⟨δ * Δ, mul_ne_zero δ0 Δ0, hδ.mul hΔ, fun q good le => ?_⟩
  rw [map_mul, mul_assoc]
  refine conductor ((s.isFraction good le le_rfl).poly_mul hΔ) ?_
  rw [pow_one, ← smul_eq_mul, ← Matrix.trace_smul]
  refine FreeOrder.isRegular_trace (c := s.S ^ 9) (J := R.r * s.S ^ 9 + s.S) (by omega) fun k lt => ?_
  have ge : s.S ≤ (R.r * s.S ^ 9 + s.S) * (k + 1) := (Nat.le_mul_of_pos_right _ k.succ_pos).trans' (by omega)
  have range : s.S * ((R.r * s.S ^ 9 + s.S) * (k + 1)) ≤ s.S * ((R.r * s.S ^ 9 + s.S) * R.r) := by gcongr; omega
  rw [smul_pow, Matrix.trace_smul, smul_eq_mul, ← pow_sub_one_mul (by omega) (s.θ Δ), ← map_pow, mul_assoc]
  exact (powers s (hΔ.mono (by omega) (by omega)) good le ge (by omega) fun x ge le =>
    (typical x ge (by omega)).mono (by omega) le_rfl).poly_mul _

theorem eventually_isRegular {R : Rep} (d : ℕ) {q j : ℕ} (good : R.Good q) (hj : 1 ≤ j) :
    ∀ᶠ ω in atTop, ∀ s : Stage R d ω, s.IsRegular (s.frob q ^ j).trace := by
  obtain ⟨B, mB, common⟩ := common_denominator R d
  obtain ⟨J, mJ, hJ⟩ : ∃ J, IsModerate J ∧ ∀ S, J S = R.r * (S ^ 9 + B S) + S := ⟨_, by moderate, fun _ => rfl⟩
  obtain ⟨h, mh, typical⟩ := typical_of_common_denominator R d (X := fun S => S * (j * (J S * R.r))) (by moderate) mB
  filter_upwards [common, typical, eventually_gt_atTop q,
    prime_powers R d (B := fun S => B S + h S + S * (j * (J S * R.r))) (by moderate)] with ω common typical qω powers s
  obtain ⟨Δ, Δ0, hΔ, small⟩ := common s
  have := s.large; have := hJ s.S
  have le : q ≤ s.L ^ ω := calc
    q ≤ s.S := by omega
    _ ≤ s.L := (Nat.le_self_pow (by omega) _).trans s.pow_le
    _ ≤ _ := Nat.le_self_pow (by omega) _
  refine FreeOrder.isRegular_trace (c := s.S ^ 9 + B s.S) (J := J s.S) (by omega) fun k lt => ?_
  have ge : s.S ≤ j * (J s.S * (k + 1)) :=
    (Nat.le_mul_of_pos_left _ hj).trans' ((Nat.le_mul_of_pos_right _ k.succ_pos).trans' (by omega))
  have range : s.S * (j * (J s.S * (k + 1))) ≤ s.S * (j * (J s.S * R.r)) := by gcongr; omega
  obtain ⟨g, g0, deg, mem⟩ := powers s (hΔ.mono (by omega) (by omega)) good le ge (by omega) fun x ge le =>
    (typical s hΔ small x ge (by omega)).mono (by omega) (by omega)
  exact ⟨g * Δ, mul_ne_zero g0 Δ0, by grw [MvPolynomial.degreeOf_mul_le, deg, hΔ.1], by rwa [map_mul, mul_assoc, ← pow_mul]⟩

theorem isAlgebraic_trace {R : Rep} {O : Size.Order ℤ_[R.ℓ]} {C : ℕ} (sizes : ∀ x, R.SizesLE O x ((x + 2) ^ C))
    (q j : ℕ) (good : R.Good q) (hj : 1 ≤ j) : IsAlgebraic ℤ (R.trace q j) := by
  by_contra h
  obtain ⟨d, stages⟩ := exists_stage sizes good hj h
  obtain ⟨ω, ⟨s, pole⟩, regular⟩ := (stages.and_eventually (eventually_isRegular d good hj)).exists
  exact (regular s).ne_one pole

end FontaineMazurTheory.DeRham.Algebraic

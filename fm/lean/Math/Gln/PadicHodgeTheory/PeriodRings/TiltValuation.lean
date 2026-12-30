import Gln.PadicHodgeTheory.PeriodRings.FontaineTheta

open WittVector NNReal
noncomputable section
namespace PeriodRingTheory

variable (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [Fact (¬ IsUnit (p : R))]
  (C : Type) [NormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [CharZero C]
  [Algebra R C] [IsC p R C]

def TiltFractionField₅ (_C : Type) : Type := FractionRing (PreTilt R p)

instance : Field (TiltFractionField₅ p R C) :=
  haveI := isDomain_tilt (p := p) (R := R) C
  inferInstanceAs (Field (FractionRing (PreTilt R p)))

instance : Algebra (PreTilt R p) (TiltFractionField₅ p R C) :=
  haveI := isDomain_tilt (p := p) (R := R) C
  inferInstanceAs (Algebra _ (FractionRing (PreTilt R p)))

theorem exists_tiltValuation : ∃ v : Valuation (TiltFractionField₅ p R C) ℝ≥0, v.Integers (PreTilt R p) ∧
    ∀ x, v (algebraMap _ _ x) = ‖sharp p R C x‖₊ := by
  have := isDomain_tilt (p := p) (R := R) C
  have : IsFractionRing (PreTilt R p) (TiltFractionField₅ p R C) :=
    inferInstanceAs (IsFractionRing _ (FractionRing (PreTilt R p)))
  let w : Valuation (PreTilt R p) ℝ≥0 :=
    { toFun x := ‖sharp p R C x‖₊
      map_zero' := by simp [sharp_eq_zero]
      map_one' := by simp
      map_mul' := by simp
      map_add_le_max' := norm_sharp_add_le }
  have hw : nonZeroDivisors (PreTilt R p) ≤ w.supp.primeCompl := fun x hx h =>
    nonZeroDivisors.ne_zero hx (sharp_eq_zero.1 (nnnorm_eq_zero.1 h))
  have e := w.extendToLocalization_apply_map_apply hw (TiltFractionField₅ p R C)
  refine ⟨w.extendToLocalization hw _, ⟨IsFractionRing.injective _ _, fun x => ?_, fun x hx => ?_⟩, e⟩
  · exact (e x).trans_le (norm_theta_le _)
  · obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := PreTilt R p) x
    have hb0 : w b ≠ 0 := hw hb
    rw [map_div₀, e, e, div_le_one hb0.bot_lt] at hx
    obtain ⟨c, rfl⟩ := dvd_of_norm_sharp_le (C := C) hx
    exact ⟨c, by rw [map_mul, mul_div_cancel_left₀ _ (by simpa using nonZeroDivisors.ne_zero hb)]⟩

end PeriodRingTheory

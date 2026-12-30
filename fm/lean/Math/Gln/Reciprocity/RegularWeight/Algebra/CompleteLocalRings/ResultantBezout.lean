import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeightedPoints.Statement

open LocalLiftingRing (Cf OE)
open FramedDeformation (Trc)

noncomputable section
namespace WeightedShifting
namespace ResultantBezoutIdentity

theorem dvd_of_norm {p : ℕ} [Fact p.Prime] (E' : Cf p) (a₂ : ℕ) (r : OE E')
    (hr : ‖(p : AutomorphyLiftingStatement.Ql p)‖ ^ a₂ ≤ ‖(r : AutomorphyLiftingStatement.Ql p)‖) : ∃ u : OE E', (p : OE E') ^ a₂ = r * u := by
  have hp0 : (0 : ℝ) < ‖(p : AutomorphyLiftingStatement.Ql p)‖ ^ a₂ := by
    apply pow_pos; rw [norm_pos_iff]; exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hr0 : (r : AutomorphyLiftingStatement.Ql p) ≠ 0 := by
    intro h; rw [h, norm_zero] at hr; linarith
  have hmem : (p : AutomorphyLiftingStatement.Ql p) ^ a₂ / (r : AutomorphyLiftingStatement.Ql p) ∈ OE E' := by
    refine Subring.mem_inf.2 ⟨?_, ?_⟩
    · exact E'.div_mem (pow_mem (E'.natCast_mem p) a₂) (Subring.mem_inf.1 r.2).1
    · show _ ∈ AutomorphyLiftingStatement.Ol p
      rw [Valuation.mem_valuationSubring_iff, PadicAlgCl.valuation_def, ← NNReal.coe_le_coe,
        coe_nnnorm, NNReal.coe_one, norm_div, norm_pow]
      exact div_le_one_of_le₀ hr (norm_nonneg _)
  refine ⟨⟨_, hmem⟩, ?_⟩
  apply Subtype.ext
  show ((p : OE E') ^ a₂ : AutomorphyLiftingStatement.Ql p) = (r : AutomorphyLiftingStatement.Ql p) * ((p : AutomorphyLiftingStatement.Ql p) ^ a₂ / r)
  rw [mul_div_cancel₀ _ hr0]
  norm_cast

end ResultantBezoutIdentity

theorem resultantBezoutPrimePower_holds : ResultantBezoutPrimePower := by
  intro p _ E' K m a₂ P₁ P₂ r h1 h2 hd1 hd2 hres hr
  obtain ⟨u, hu⟩ := ResultantBezoutIdentity.dvd_of_norm E' a₂ r hr
  rcases Nat.eq_zero_or_pos m with hm | hm
  · refine ⟨Polynomial.C ((p : Trc E' K) ^ a₂), 0, ?_⟩
    rw [Polynomial.eq_one_of_monic_natDegree_zero h1 (hd1.trans hm)]; ring
  · obtain ⟨A, B, -, -, e⟩ :=
      Polynomial.exists_mul_add_mul_eq_C_resultant P₁ P₂ hd1.le hd2.le (Or.inl hm.ne')
    refine ⟨Polynomial.C (NormFunctor.mkT E' K u) * A, Polynomial.C (NormFunctor.mkT E' K u) * B, ?_⟩
    have hpu : (p : Trc E' K) ^ a₂ = NormFunctor.mkT E' K r * NormFunctor.mkT E' K u := by
      rw [← map_mul, ← hu]; simp
    rw [hpu, hres, map_mul, ← e]; ring

end WeightedShifting

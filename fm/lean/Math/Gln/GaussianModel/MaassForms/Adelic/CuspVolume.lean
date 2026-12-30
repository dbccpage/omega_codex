import Gln.GaussianModel.MaassForms.Adelic.HaarMeasure

noncomputable section
namespace Maass.Adelic
open Filter Topology MeasureTheory Set
variable {ℓ : ℕ} [Fact ℓ.Prime]

theorem volume_alt : ∃ c, ∀ t > 0, volume.real {x : Edges ℓ | t ≤ alt x.out} ≤ c / t := by
  obtain ⟨c, z, h⟩ := AdelicHaarMeasure.volume_cusp (ℓ := ℓ)
  refine ⟨(ℓ + 1) * c, fun t p => ENNReal.toReal_le_of_le_ofReal (by positivity) ?_⟩
  have e : ∀ x : Edges ℓ, alt (endOf false x).out = alt x.out := QuotientGroup.forall_mk.2 fun g => by
    obtain ⟨γ, e⟩ := QuotientGroup.mk_out_eq_mul (Γv ℓ false.toInt) g
    rw [endOf_mk, e, alt_out, alt_mul g γ.2]
  have := (measurePreserving_endOf (ℓ := ℓ) false).measure_preimage (s := {x | t ≤ alt x.out})
    ((AdelicHaarMeasure.continuous_alt_out le_rfl).measurable measurableSet_Ici).nullMeasurableSet
  simp only [preimage_ofPred_eq, e] at this
  rw [this, mul_div_assoc, ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul' (by norm_cast) (h t p)

theorem integrable_alt {s : ℝ} (h : s < 1) : Integrable fun x : Edges ℓ => alt x.out ^ s := by
  obtain ⟨c, v⟩ := volume_alt (ℓ := ℓ)
  have m := (AdelicHaarMeasure.continuous_alt_out (Γe_le (ℓ := ℓ) false)).measurable
  let S (n : ℕ) := {x : Edges ℓ | alt x.out ∈ Ico (2 ^ n) (2 ^ (n + 1))}
  let q : ℝ := 2 ^ max s 0
  have b n x (i : x ∈ S n) : ‖alt x.out ^ s‖ ≤ q ^ (n + 1) := by
    have := AdelicHaarMeasure.alt_gt x.out
    rw [Real.norm_of_nonneg (by positivity), Real.rpow_pow_comm zero_le_two]
    exact (Real.rpow_le_rpow_of_exponent_le (one_le_alt _) (le_max_left s 0)).trans (Real.rpow_le_rpow this.le i.2.le (le_max_right ..))
  have l : q / 2 < 1 := (div_lt_one two_pos).2 (Real.rpow_lt_self_of_one_lt one_lt_two (max_lt h one_pos))
  rw [← integrableOn_univ, ← (iUnion_eq_univ_iff (f := S)).2 fun x => exists_nat_pow_near (one_le_alt _) one_lt_two]
  refine integrableOn_iUnion_of_summable_integral_norm (fun n => .of_bound (measure_lt_top ..) (m.pow_const s).aestronglyMeasurable _
    (ae_restrict_of_forall_mem (m measurableSet_Ico) (b n))) <|
    ((summable_geometric_of_lt_one (by positivity) l).mul_left (q * c)).of_norm_bounded fun n => ?_
  grw [norm_setIntegral_le_of_norm_le_const (measure_lt_top ..) fun x i => (norm_norm _).trans_le (b n x i),
    (measureReal_mono (s₁ := S n) fun x i => i.1).trans (v (2 ^ n) (by positivity))]
  exact le_of_eq (by rw [div_pow]; ring)

end Maass.Adelic

import Mathlib

open MeasureTheory

namespace LocalLanglandsTheory.HaarMeasureProducts

theorem integral_pi_smul {G : Type} [MeasurableSpace G] (ν : Measure G) [SigmaFinite ν] {r : ℝ} (hr : 0 ≤ r) (j : ℕ) (f : (Fin j → G) → ℂ) :
    ∫ c, f c ∂Measure.pi (fun _ : Fin j => ENNReal.ofReal r • ν) = ((r ^ j : ℝ) : ℂ) * ∫ c, f c ∂Measure.pi fun _ : Fin j => ν := by
  have : SigmaFinite (ENNReal.ofReal r • ν) := inferInstanceAs (SigmaFinite (r.toNNReal • ν))
  have e : Measure.pi (fun _ : Fin j => ENNReal.ofReal r • ν) = ENNReal.ofReal r ^ j • Measure.pi fun _ : Fin j => ν :=
    Measure.pi_eq fun s _ => by simp [Finset.prod_mul_distrib]
  rw [e, integral_smul_measure, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr, Complex.real_smul]

theorem integral_pi_one {G : Type} [MeasurableSpace G] (ν : Measure G) (g : (Fin 1 → G) → ℂ) :
    ∫ x, g x ∂Measure.pi (fun _ : Fin 1 => ν) = ∫ z, g ![z] ∂ν := by
  rw [← (measurePreserving_funUnique ν (Fin 1)).integral_comp' fun z => g ![z]]
  refine congrArg _ (funext fun x => congrArg g (funext fun i => ?_))
  rw [Subsingleton.elim i 0]
  rfl

theorem integral_column {F : Type} [NormedField F] [ProperSpace F] [MeasurableSpace F] [BorelSpace F] {j : ℕ}
    (ν : Measure (Fin j → F)) [ν.IsAddHaarMeasure] (hν : ν {x | ‖x‖ ≤ 1} = 1)
    {m : MeasurableSpace (Fin j → Fin 1 → F)} [BorelSpace (Fin j → Fin 1 → F)] (μ : Measure (Fin j → Fin 1 → F)) [μ.IsAddHaarMeasure]
    (hμ : μ {y | ∀ a b, ‖y a b‖ ≤ 1} = 1) (f : (Fin j → F) → ℂ) : ∫ y, f (fun a => y a 0) ∂μ = ∫ c, f c ∂ν := by
  let e : (Fin j → Fin 1 → F) ≃+ (Fin j → F) :=
    { toFun := fun y a => y a 0
      invFun := fun c a _ => c a
      left_inv := fun y => funext fun a => funext fun b => congrArg (y a) (Subsingleton.elim _ _)
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  have c : Continuous e := continuous_pi fun a => (continuous_apply 0).comp (continuous_apply a)
  have c' : Continuous e.symm := continuous_pi fun a => continuous_pi fun _ => continuous_apply a
  have := e.isAddHaarMeasure_map μ c c'
  have emb : MeasurableEmbedding e := (⟨e.toEquiv, c, c'⟩ : _ ≃ₜ _).measurableEmbedding
  have one : μ.map e {x | ‖x‖ ≤ 1} = 1 := by
    rw [emb.map_apply, ← hμ]
    refine congrArg μ (Set.ext fun y => (pi_norm_le_iff_of_nonneg zero_le_one).trans (forall_congr' fun a => ⟨fun h b => ?_, fun h => h 0⟩))
    rw [Subsingleton.elim b 0]
    exact h
  have k := Measure.isAddLeftInvariant_eq_smul (μ.map e) ν
  generalize Measure.addHaarScalarFactor (μ.map e) ν = t at k
  have t1 : t = 1 := by
    rw [k, Measure.smul_apply, hν] at one
    simpa using one
  rw [t1, one_smul] at k
  rw [← k, emb.integral_map]
  rfl

theorem box_eq {F : Type} [NormedField F] (j : ℕ) : {y : Fin j → Fin 1 → F | ∀ a b, ‖y a b‖ ≤ 1} = Metric.closedBall 0 1 := Set.ext fun y => by
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  exact forall_congr' fun a => (pi_norm_le_iff_of_nonneg zero_le_one).symm

theorem rpow_eq {r : ℝ} (hr : 0 ≤ r) : r ^ (-1 / 2 : ℝ) = (√r)⁻¹ := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hr, neg_div]

end LocalLanglandsTheory.HaarMeasureProducts

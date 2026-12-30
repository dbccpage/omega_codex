import Gln.Motives.AbelianVarieties.Shtukas.PrimesAndReadings.SpacesOfReadings
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory.Chart
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory ProbabilityTheory Set

theorem ext_of_quadrants {μ ν : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    (h : ∀ s t, μ (Ici s ×ˢ Ici t) = ν (Ici s ×ˢ Ici t)) (u : μ univ = ν univ) : μ = ν := by
  have sp : IsCountablySpanning (range (Ici : ℝ → Set ℝ)) := ⟨fun n => Ici (-(n : ℝ)), fun n => ⟨_, rfl⟩,
    eq_univ_of_forall fun x => let ⟨n, hn⟩ := exists_nat_ge (-x); mem_iUnion.2 ⟨n, neg_le.1 hn⟩⟩
  refine ext_of_generate_finite _ (generateFrom_eq_prod (borel_eq_generateFrom_Ici ℝ).symm
    (borel_eq_generateFrom_Ici ℝ).symm sp sp).symm (isPiSystem_Ici.prod isPiSystem_Ici) ?_ u
  rintro _ ⟨_, ⟨s, rfl⟩, _, ⟨t, rfl⟩, rfl⟩
  exact h s t

variable {L : Type*} [CompleteLattice L] [GaussianFoundations.RankLattice L] [CompleteSpace L]

theorem displ_of_tails {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ] (one : GaussianFoundations.rk (⊤ : L) = 1)
    {y z : GaussianFoundations.Flag L} {f g : α → ℝ} (hf : Measurable f) (hg : Measurable g)
    (h : ∀ s t, GaussianFoundations.rk (y s ⊓ z t) = μ.real ({a | s ≤ f a} ∩ {a | t ≤ g a})) :
    differenceLaw y z = μ.map fun a => g a - f a := by
  exact AbelianMotives.Flags.displ_of_tails hf hg h

theorem integral_displ_id (y z : GaussianFoundations.Flag L) : ∫ t, t ∂differenceLaw y z = GaussianFoundations.Flag.mean z - GaussianFoundations.Flag.mean y := by
  exact differenceLaw_mean y z

theorem integral_displ_sq (y z : GaussianFoundations.Flag L) : ∫ t, t ^ 2 ∂differenceLaw y z = dist y z ^ 2 := by
  exact displ_second (FlagTightness.tight y) (FlagTightness.tight z)

theorem integral_sq_gaussian (v : NNReal) : ∫ t, t ^ 2 ∂gaussianReal 0 v = v := by
  have := variance_fun_id_gaussianReal (μ := 0) (v := v)
  rw [variance_eq_integral (by fun_prop)] at this
  simpa using this

theorem map_dot_gaussian {ι : Type} [Fintype ι] (v : ι → NNReal) (c : ι → ℝ) :
    (Measure.pi fun k => gaussianReal 0 (v k)).map (c ⬝ᵥ ·) = gaussianReal 0 (∑ k, c k ^ 2 * v k).toNNReal := by
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_apply_real, integral_map (by fun_prop) (by fun_prop), charFun_gaussianReal,
    Real.coe_toNNReal _ (by positivity)]
  have e (g : ι → ℝ) : Complex.exp (t * (c ⬝ᵥ g : ℝ) * Complex.I) = ∏ k, Complex.exp ((t * c k : ℝ) * g k * Complex.I) := by
    rw [← Complex.exp_sum]; simp [dotProduct, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  simp only [e]
  rw [integral_fintype_prod_eq_prod (fun k (x : ℝ) => Complex.exp ((t * c k : ℝ) * x * Complex.I))]
  simp only [← charFun_apply_real, charFun_gaussianReal, ← Complex.exp_sum]
  congr 1
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, Finset.sum_neg_distrib, Complex.ofReal_sum, Finset.sum_mul,
    Finset.sum_div]
  exact congrArg _ (Finset.sum_congr rfl fun k _ => by push_cast; ring)

end ShtukaTheory.Chart

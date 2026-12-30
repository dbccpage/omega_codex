import Gln.GaussianModel.RankTwo.Points.RandomPoints.EqualMeans
import Gln.GaussianModel.RankTwo.Points.RandomPoints.SmallNumbers.Main

noncomputable section
namespace RankTwoForms.Points.Mirror
open GaussianFoundations Maass Lattices Planes Filter Topology MeasureTheory Real Weight
open scoped MatrixGroups

section
variable {I P : Type} [MeasurableSpace P] {n : ℕ}

theorem pow_ofMeasure (μ : Measure P) [IsProbabilityMeasure μ] {f : (Fin n → P) → ℝ} (m : Measurable f) (b : Bdd f) :
    (ofMeasure μ).pow n f = ∫ z, f z ∂.pi fun _ => μ := by
  induction n with
  | zero => simpa [integral_unique] using! congrArg f (Subsingleton.elim ..)
  | succ n h =>
    have c : Measurable fun z : P × (Fin n → P) => f (Fin.cons z.1 z.2) := m.comp (measurable_pi_iff.2 (Fin.cases measurable_fst fun _ => measurable_snd.eval))
    rw [← (measurePreserving_piFinSuccAbove (fun _ => μ) 0).symm.integral_comp']
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_zero, Fin.consEquiv, Equiv.coe_fn_mk, pow_succ_apply]
    have i := (b.comp _).integrable (μ := μ.prod (.pi fun _ => μ)) c.aestronglyMeasurable
    exact (Weight.congr _ fun z => h (c.comp measurable_prodMk_left) (b.comp _)).trans ((ofMeasure_apply i.integral_prod_left).trans (integral_prod _ i).symm)

theorem ae_pow_of_typical {𝒰 : Ultrafilter I} {μ : I → Measure P} [∀ i, IsProbabilityMeasure (μ i)] {Q : (I → Fin n → P) → Prop}
    (h : ∀ᶠ z in typical 𝒰 fun i => .pi fun _ => μ i, Q z) : ∀ᶠ z in ((loeb 𝒰 μ).pow n).ae, Q fun i k => z k i := by
  refine (Weight.ae_iff _).2 ((le_of_forall_pos_le_add fun ε e => ?_).antisymm (by simp))
  obtain ⟨B, b, h⟩ := h (.ofReal ε) (by positivity)
  refine le_trans ?_ (le_of_tendsto (((isLimit_ultralimit 𝒰 fun i => ofMeasure (μ i)).pow n).tendsto_prob fun i z => z ∈ toMeasurable (.pi fun _ => μ i) (B i)) (b.mono fun i b => ?_))
  · exact ((loeb 𝒰 μ).pow n).prob_mono (t := {z | ∀ᶠ i in 𝒰, (z · i) ∈ toMeasurable (.pi fun _ => μ i) (B i)})
      fun z n => (not_not.1 (mt (h (fun i k => z k i) ∘ Ultrafilter.eventually_not.2) n)).mono fun _ k => subset_toMeasurable _ _ k
  have m := measurableSet_toMeasurable (.pi fun _ => μ i) (B i)
  refine ((pow_ofMeasure _ (measurable_one.indicator m) ((Bdd.const 1).indicator _)).trans (integral_indicator_one m)).trans_le ?_
  simpa [Measure.real] using ENNReal.toReal_le_of_le_ofReal e.le b

theorem isLimit_congr {P : Type} {𝒰 : Ultrafilter I} {μ ν : I → Weight P} [∀ i, (ν i).IsMean] {w} (h : IsLimit 𝒰 μ w) (e : μ =ᶠ[𝒰] ν) : IsLimit 𝒰 ν w :=
  ⟨‹_›, fun t b => (h.tendsto t b).congr' (e.mono fun _ e => by simp only [e])⟩

end

def std (k : ℤ) : Measure G := standard (exp (k ^ 2))

instance (k) : IsProbabilityMeasure (std k) := isProbability_box (by positivity) (by positivity)

theorem randomLaw_std (j : ℤ) : RandomLaw fun p => std (⌊log p⌋ + j) := fun J ε e => by
  have t := tendsto_atTop_add_const_right _ j (tendsto_floor_atTop.comp RankTwoForms.tendsto_log_prime)
  filter_upwards [(tendsto_intCast_atTop_atTop.comp t).eventually ((eventually_standard (2 * J) e).and (eventually_ge_atTop (|(j : ℝ)| + 1)))] with p ⟨h, l⟩
  simp only [Function.comp, Int.cast_add] at l
  have z := J.cast_nonneg (α := ℝ)
  simpa [std] using h (p.asIdeal ^ J) (pow_ne_zero _ p.ideal.ne_bot) (by
    rw [← log_le_iff_le_exp (by simp [RankTwoForms.prime_pos p])]; simp; nlinarith [Int.lt_floor_add_one (log p), neg_abs_le (j : ℝ)]) 1 (by simp; nlinarith [abs_nonneg (j : ℝ)])

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} (Y : Coordinate W) (F : Far W)

def IsLevel (k : F.I → ℤ) : Prop := ∃ j, ∀ᶠ i in F.𝒰, k i = ⌊log (F.p i)⌋ + j

theorem isLevel_floor : IsLevel F fun i => ⌊log (F.p i)⌋ := ⟨0, by simp⟩

abbrev point (γ : G) (g : F.I → G) : F.Pt := fun i => (g i * γ, 0)

def HasStandard : Prop := ∀ k, IsLevel F k → ∀ γ, F.IsRandom Y.toRules ((loeb F.𝒰 fun i => std (k i)).map (point F (ofInt γ)))

theorem typical_hasStandard : ∀ᶠ F in typicalFar W, HasStandard Y F := by
  obtain ⟨σ⟩ := nonempty_smallNumbers W
  have r j γ : RandomBasis fun p => (ofMeasure (std (⌊log p⌋ + j))).map (· * ofInt γ * toLine p) := by
    have _ k : IsProbabilityMeasure ((std k).map (· * ofInt γ)) := ⟨by simp [Measure.map_apply (measurable_mul_const _)]⟩
    have r : RandomLaw fun p => (std (⌊log p⌋ + j)).map (· * ofInt γ) := fun J ε e => (randomLaw_std j J ε e).mono fun _ h => h.mul_ofInt γ
    refine ⟨inferInstance, fun _ => .map _ (by fun_prop), fun J o ε e => (r.basis.near J o ε e).mono fun p h f k => le_of_eq_of_le ?_ (h f k)⟩
    have m := k.measurable
    simp only [Weight.map_apply]
    rw [ofMeasure_apply, ofMeasure_apply, integral_map (by fun_prop) (Measurable.aestronglyMeasurable (by fun_prop))] <;>
      exact Bdd.integrable ⟨1, fun _ => k.abs_le _⟩ (Measurable.aestronglyMeasurable (by fun_prop))
  filter_upwards [eventually_countable_forall.2 fun j => eventually_countable_forall.2 fun γ =>
    ((r j γ).typical σ (scattered Y)).and ((r j γ).data_eq σ (scattered Y))] with F h k ⟨j, e⟩ γ
  have l : IsLimit F.𝒰 (fun i => (ofMeasure (std (⌊log (F.p i)⌋ + j))).map (· * ofInt γ * toLine (F.p i))) _ :=
    isLimit_congr ((isLimit_ultralimit F.𝒰 fun i => .ofMeasure (std (k i))).map fun i g => g * ofInt γ * toLine (F.p i)) (e.mono fun _ e => by simp only [e])
  refine ⟨inferInstance, fun Φ m b => .trans ?_ (((h j γ).1 _ l).apply Φ m b)⟩
  simpa only [Weight.map_apply, Far.translate_one, mul_inv_cancel_right] using
    (Weight.congr_ae _ (((h j γ).2 _ l).mono fun _ e => congrArg Φ (e 1)) (b.comp _) (b.comp _)).symm

end RankTwoForms.Points.Mirror

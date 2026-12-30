import Gln.GaussianModel.Foundations.SlidingFunctions.Averages.Basic

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Box
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real
open Integers (PrimePlace placesOver window primesIn weight_pos)
variable {Z : Flow} {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β} {a b ι ξ P : ℝ}

section
variable {f g : α → ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem mean_mono (l : ∀ᵐ x ∂μ, f x ≤ g x) (h : BddReal f := by fun_prop) (k : BddReal g := by fun_prop) : ∫ x, f x ∂μ ≤ ∫ x, g x ∂μ :=
  integral_mono_ae h.integrable k.integrable l

theorem mean_le (g : α → ℝ) (l : ∀ᵐ x ∂μ, f x ≤ g x) (e : ∫ x, g x ∂μ ≤ a) (h : BddReal f := by fun_prop) (k : BddReal g := by fun_prop) :
    ∫ x, f x ∂μ ≤ a := (mean_mono l h k).trans e

theorem mean_add (h : BddReal f) (k : BddReal g) : ∫ x, f x + g x ∂μ = ∫ x, f x ∂μ + ∫ x, g x ∂μ := integral_add h.integrable k.integrable

theorem mean_sub (h : BddReal f) (k : BddReal g) : ∫ x, f x - g x ∂μ = ∫ x, f x ∂μ - ∫ x, g x ∂μ := integral_sub h.integrable k.integrable

theorem mean_swap {f : α → β → ℝ} (h : BddReal fun x : α × β => f x.1 x.2) : ∫ x, ∫ y, f x y ∂ν ∂μ = ∫ y, ∫ x, f x y ∂μ ∂ν :=
  integral_integral_swap h.integrable

theorem abs_mean_sub (h : BddReal f) (a) : |∫ x, f x ∂μ - μ.real univ * a| ≤ ∫ x, |f x - a| ∂μ := by
  simpa [mean_sub h (.const a)] using abs_integral_le_integral_abs (μ := μ) (f := (f · - a))

theorem tendsto_mean {F : ℝ → α → ℝ} (h : BddReal fun x : ℝ × α => F x.1 x.2) (t : ∀ x, Tendsto (F · x) atTop (𝓝 (f x))) :
    Tendsto (fun i => ∫ x, F i x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) :=
  tendsto_integral_filter_of_norm_le_const (.of_forall fun _ => (h.1.comp measurable_prodMk_left).aestronglyMeasurable)
    (h.2.imp fun _ h => .of_forall fun i => .of_forall fun x => h (i, x)) (.of_forall t)

end

scoped macro "linear" l:(Lean.Parser.Tactic.location)? : tactic => `(tactic| simp (disch := fun_prop) only
  [Box.mean_add, Box.mean_sub, integral_const_mul, integral_mul_const, integral_div, integral_const, probReal_univ, smul_eq_mul, one_mul] $[$l]?)

theorem mean_translate (f : Z → ℝ) (u ξ) : ∫ z in unitBand Z ξ, f (z * u) = ∫ z in unitBand Z (ξ + Z.pos u), f z := by
  rw [← (measurePreserving_mul_right volume u).setIntegral_preimage_emb (measurableEmbedding_mulRight u) f]
  congr 2; ext; simp [unitBand, Z.pos_mul, add_right_comm]

theorem worst_share {f : Z → ℝ} {k : ℕ} (h : BddReal f) (p : 0 < k) (b0 : 0 ≤ b)
    (l : ∀ E ⊆ unitBand Z ξ, MeasurableSet E → ∫ z in E, f z ≤ a + b * volume.real E ^ 2) : ∫ z in unitBand Z ξ, max (f z) 0 ≤ k * a + b / k := by
  have (i) (o : i ≤ k) : ∫ z in Z.pos ⁻¹' Ico ξ (ξ + i / k), max (f z) 0 ≤ i * (a + b * (1 / k) ^ 2) := by
    induction i with
    | zero => simp
    | succ i ih =>
    have x : ξ ≤ ξ + i / k := by simp; positivity
    have y : ξ + i / k ≤ ξ + (i + 1) / k := by gcongr; simp
    have z : ξ + (i + 1) / k ≤ ξ + 1 := by gcongr; exact div_le_one_of_le₀ (mod_cast o) (by simp)
    have I : IntegrableOn (fun z => max (f z) 0) (unitBand Z ξ) := BddReal.integrable (by fun_prop)
    have m := measurableSet_le (measurable_const (a := 0)) h.1
    rw [Nat.cast_succ, ← Ico_union_Ico_eq_Ico x y, preimage_union, setIntegral_union (Ico_disjoint_Ico_same.preimage _) (Z.measurable_pos measurableSet_Ico)
      (I.mono_set (preimage_mono (Ico_subset_Ico le_rfl (y.trans z)))) (I.mono_set (preimage_mono (Ico_subset_Ico x z))), add_one_mul]
    refine add_le_add (ih (by omega)) (le_trans (le_of_eq ?_) ((l _ (inter_subset_left.trans (preimage_mono (Ico_subset_Ico x z)))
      ((Z.measurable_pos measurableSet_Ico).inter m)).trans ?_))
    · rw [← setIntegral_indicator m]; congr 1; ext; simp [indicator_apply, max_def']
    · gcongr
      refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((measure_mono inter_subset_left).trans ?_)
      simp [Z.volume_preimage_pos, add_div]
  convert this k le_rfl using 1
  · simp [p.ne', unitBand]
  · field_simp

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {f : PrimePlace L → ℝ}

theorem ae_window (D : PrimeDivisors L Nat.Primes) (ι P) : ∀ᵐ ω ∂window D ι P, log ω.1 ∈ Ico P (P + ι) := by
  rw [window_eq_restrict]; exact ae_restrict_mem (measurableSet_prime fun p => log p ∈ Ico P (P + ι))

theorem window_ae {Q : PrimePlace L → Prop} (h : ∀ p, ∀ᵐ v ∂placesOver D p, Q (p, v)) : ∀ᵐ ω ∂window D ι P, Q ω := by
  rw [window_eq_restrict]; exact ae_restrict_of_ae (ae_weights.2 h)

theorem mass_le (D : PrimeDivisors L Nat.Primes) (P) : (window D 1 P).real univ ≤ 4 := ENNReal.toReal_mono (b := 4) (by simp) (window_one_le D P)

theorem tendsto_mass (D : PrimeDivisors L Nat.Primes) : Tendsto (fun P => (window D 1 P).real univ) atTop (𝓝 1) := by
  simpa using! (ENNReal.tendsto_toReal (by simp)).comp (PrimeWeights.tendsto_window D zero_le_one)

theorem window_le (h : BddReal f) (l : ∀ p ∈ primesIn 1 P, ∫ v, f (p, v) ∂placesOver D p ≤ a) : ∫ ω, f ω ∂window D 1 P ≤ (window D 1 P).real univ * a := by
  have n := Marks.weights_nonneg 1 P
  rw [window_eq_loads, loads_real_univ n, integral_loads n Marks.support_weights.le h.integrable, Marks.degree_eq Marks.support_weights.le, Finset.sum_mul]
  exact Finset.sum_le_sum fun p m => mul_le_mul_of_nonneg_left (l p m) (n p)

theorem thick_pos {ω : PrimePlace L} (o : 0 < D.ord ω.1 ω.2) (h : 0 < a) (ξ) : 0 < D.thick a ξ ω := by
  have := Integers.log_prime_pos ω.1
  unfold PrimeDivisors.thick; positivity

theorem bddReal_window {G : α → PrimePlace L → ℝ} {P : α → ℝ} (h : BddReal fun x : α × _ => G x.1 x.2) (k : Measurable P) :
    BddReal fun x => ∫ ω, G x ω ∂window D 1 (P x) := by
  refine ⟨?_, h.2.elim fun B b => ⟨|B| * 4, fun x => ?_⟩⟩
  · have m : MeasurableSet {x : α × PrimePlace L | log x.2.1 ∈ Ico (P x.1) (P x.1 + 1)} :=
      measurableSet_setOfPred.2 (by simp only [mem_Ico]; fun_prop)
    convert ((h.1.indicator m).stronglyMeasurable.integral_prod_right' (ν := weights D)).measurable using 2 with x
    rw [window_eq_restrict, ← integral_indicator (measurableSet_prime fun p => log p ∈ Ico (P x) (P x + 1))]; rfl
  · grw [← mass_le D (P x)]; exact norm_integral_le_of_norm_le_const (f := G x) (.of_forall fun ω => (b (x, ω)).trans (le_abs_self B))

theorem fubini (T : Frobenius D Z) {G : Z → PrimePlace L → ℝ} (h : BddReal fun x : Z × _ => G x.1 x.2) (s : ∀ z ∉ unitBand Z a, ∀ ω, G z ω = 0) (ξ) :
    ∫ w in unitBand Z ξ, ∫ ω, G (w * (T.θ ω)⁻¹) ω ∂weights D = ∫ z in unitBand Z a, ∫ ω, G z ω ∂window D 1 (ξ - Z.pos z) := by
  classical
  let H := {x : Z × PrimePlace L | x.1 * T.θ x.2 ∈ unitBand Z ξ}.indicator fun x => G x.1 x.2
  have b : BddReal H := h.indicator ((band_measurableSet Z ξ).preimage (by fun_prop))
  calc _ = ∫ w in unitBand Z ξ, ∫ ω, G (w * (T.θ ω)⁻¹) ω ∂window D 2 (ξ - a - 1) := by
        refine setIntegral_congr_fun (band_measurableSet ..) fun w m => ?_
        rw [window_eq_restrict, setIntegral_eq_integral_of_forall_compl_eq_zero fun ω n => s _ ?_ _]
        simp [unitBand, Z.pos_mul, T.pos_θ] at m n ⊢; grind
    _ = ∫ z in unitBand Z a, ∫ ω, H (z, ω) ∂window D 2 (ξ - a - 1) := by
        rw [mean_swap (f := fun w ω => G (w * (T.θ ω)⁻¹) ω) (h.comp (g := fun x : Z × PrimePlace L => (x.1 * (T.θ x.2)⁻¹, x.2)) (by fun_prop)), mean_swap (f := fun z ω => H (z, ω)) b]
        congr 1; ext ω
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := unitBand Z a) fun z n => by simp [H, s z n], ← integral_indicator (band_measurableSet ..),
          ← integral_mul_right_eq_self _ (T.θ ω)]
        simp [H, indicator_apply]
    _ = _ := by
        refine setIntegral_congr_fun (band_measurableSet ..) fun z m => ?_
        have this (a b) := measurableSet_prime (L := L) fun p => log p ∈ Ico a b
        rw [window_eq_restrict, window_eq_restrict, ← integral_indicator (this ..), ← integral_indicator (this ..)]
        congr 1; ext ω
        simp only [H, indicator_apply, unitBand, Z.pos_mul, T.pos_θ, mem_preimage, mem_Ico, mem_ofPred_eq] at m ⊢; clear * - m; grind

end GaussianFoundations.SlidingFunctions.Box

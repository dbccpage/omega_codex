import Gln.Reciprocity.FontaineMazur.WeilPairing.Defs

open Complex Filter MeasureTheory Set
open scoped FourierTransform SchwartzMap ContDiff

namespace FontaineMazurTheory.Weil.Zeta

structure Mixture where
  c : ℝ → ℂ
  s : ℝ → ℂ
  measurable_c : Measurable c
  measurable_s : Measurable s
  re_eq : ∀ t, (s t).re = 2
  integrable : ∀ n : ℕ, Integrable fun t => ‖c t‖ * ‖s t‖ ^ n

namespace Mixture

structure Gives (M : Mixture) (k : ℂ → ℂ) (y : ℂ) : Prop where
  integrable : Integrable fun t => M.c t * k (M.s t)
  eq : ∫ t, M.c t * k (M.s t) = y

variable {M : Mixture} {k l : ℂ → ℂ} {y z : ℂ}

theorem Gives.add (hk : M.Gives k y) (hl : M.Gives l z) : M.Gives (fun s => k s + l s) (y + z) := by
  constructor <;> simp only [mul_add]
  · exact hk.1.add hl.1
  · rw [integral_add hk.1 hl.1, hk.2, hl.2]

theorem Gives.sub (hk : M.Gives k y) (hl : M.Gives l z) : M.Gives (fun s => k s - l s) (y - z) := by
  constructor <;> simp only [mul_sub]
  · exact hk.1.sub hl.1
  · rw [integral_sub hk.1 hl.1, hk.2, hl.2]

theorem Gives.const_mul (hk : M.Gives k y) (a : ℂ) : M.Gives (fun s => a * k s) (a * y) := by
  constructor <;> simp only [mul_left_comm _ a]
  · exact hk.1.const_mul a
  · rw [integral_const_mul, hk.2]

theorem Gives.congr (hk : M.Gives k y) (h : ∀ s : ℂ, s.re = 2 → k s = l s) (eq : y = z) :
    M.Gives l z := by
  constructor <;> simp only [← h _ (M.re_eq _)]
  exacts [hk.1, hk.2.trans eq]

theorem Gives.unique (hk : M.Gives k y) (hl : M.Gives l z) (h : ∀ s : ℂ, s.re = 2 → k s = l s) :
    y = z := (hk.congr h rfl).2.symm.trans hl.2

theorem Gives.integral {X : Type} [MeasurableSpace X] {ν : Measure X} [SFinite ν] {k : ℂ → X → ℂ}
    {y : X → ℂ} (h : ∀ x, M.Gives (k · x) (y x)) (hk : Measurable fun p : ℂ × X => k p.1 p.2)
    {g : X → ℝ} (hg : Integrable g ν) (n : ℕ)
    (le : ∀ᵐ x ∂ν, ∀ s : ℂ, s.re = 2 → ‖k s x‖ ≤ ‖s‖ ^ n * g x) :
    M.Gives (fun s => ∫ x, k s x ∂ν) (∫ x, y x ∂ν) ∧ Integrable y ν := by
  have both : Integrable (Function.uncurry fun t x => M.c t * k (M.s t) x) (volume.prod ν) := by
    refine ((M.integrable n).mul_prod hg).mono' ((M.measurable_c.comp measurable_fst).mul
      (hk.comp (M.measurable_s.prodMap measurable_id))).aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae le] with p hp
    simp only [Function.uncurry, norm_mul, mul_assoc]
    grw [hp _ (M.re_eq _)]
  refine ⟨⟨?_, ?_⟩, both.integral_prod_right.congr (.of_forall fun x => (h x).2)⟩ <;>
    simp only [← integral_const_mul]
  · exact both.integral_prod_left
  · rw [integral_integral_swap both]
    exact integral_congr_ae (.of_forall fun x => (h x).2)

theorem Gives.tsum {k : ℂ → ℕ → ℂ} {y : ℕ → ℂ} (h : ∀ x, M.Gives (k · x) (y x))
    (hk : ∀ n, Measurable (k · n)) {g : ℕ → ℝ} (hg : Summable g)
    (le : ∀ x, ∀ s : ℂ, s.re = 2 → ‖k s x‖ ≤ g x) :
    M.Gives (fun s => ∑' x, k s x) (∑' x, y x) := by
  have count (f : ℕ → ℂ) : ∫ n, f n ∂.count = ∑' n, f n := by
    simpa [Measure.count] using integral_sum_dirac (c := fun _ : ℕ => 1) (x := id) (f := f) (by simp)
  exact (Gives.integral h (measurable_from_prod_countable_left hk) (integrable_count_iff.2 hg.norm) 0
    (.of_forall (by simpa using le))).1.congr (fun _ _ => count _) (count _)

end Mixture

theorem exists_mixture {H : ℝ → ℝ} (hH : IsTest H) :
    ∃ M : Mixture, ∀ v : ℝ, M.Gives (fun s => exp (-s * v)) (H v) := by
  have support : HasCompactSupport fun v : ℝ => ((Real.exp (2 * v) * H v : ℝ) : ℂ) :=
    (hH.hasCompactSupport.mul_left (f := fun v => Real.exp (2 * v))).comp_left ofReal_zero
  have smooth := hH.contDiff
  let G : 𝓢(ℝ, ℂ) := support.toSchwartzMap
    (ofRealCLM.contDiff.comp (f := fun v => Real.exp (2 * v) * H v) (by fun_prop))
  obtain ⟨c, hc⟩ : ∃ c : 𝓢(ℝ, ℂ), 𝓕 c = G := ⟨𝓕⁻ G, by simp⟩
  refine ⟨⟨c, fun t => 2 + 2 * Real.pi * t * I, c.continuous.measurable, by fun_prop, by simp,
    fun n => ?_⟩, fun v => ⟨?_, ?_⟩⟩
  · have growth : (fun t : ℝ => (2 + 2 * Real.pi * t * I) ^ n).HasTemperateGrowth := by fun_prop
    refine ((SchwartzMap.smulLeftCLM ℂ (fun t : ℝ => (2 + 2 * Real.pi * t * I) ^ n) c).integrable
      (μ := volume)).norm.congr (.of_forall fun t => ?_)
    simp only [SchwartzMap.smulLeftCLM_apply_apply growth, norm_smul, norm_pow, mul_comm ‖c t‖]
  · exact c.integrable.mul_bdd (c := Real.exp (-2 * v)) (by fun_prop)
      (.of_forall fun t => by simp [norm_exp])
  · have : 𝓕 (c : ℝ → ℂ) v = (Real.exp (2 * v) * H v : ℝ) := congr($hc v)
    rw [Real.fourier_real_eq_integral_exp_smul, ofReal_mul] at this
    refine mul_left_cancel₀ (a := (Real.exp (2 * v) : ℂ)) (by simp) ?_
    rw [← this, ← integral_const_mul]
    congr with t
    rw [mul_left_comm, ofReal_exp, ← exp_add, smul_eq_mul, mul_comm]
    congr 2
    push_cast
    ring

end FontaineMazurTheory.Weil.Zeta

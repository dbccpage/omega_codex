import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.Defs

noncomputable section
namespace AbelianMotives.ClassicalResults₂.SiegelFamily
open Complex UnitAddTorus MeasureTheory
open scoped Real

namespace ThetaSeriesBasis
variable {g d : ℕ}

lemma exists_coeff (m : Fin g → ℤ) : ∃ Λ : C(UnitAddTorus (Fin g), ℂ) →L[ℂ] ℂ,
    ∀ n, Λ (mFourier n) = if m = n then 1 else 0 :=
  ⟨(innerSL ℂ (mFourierLp 2 m)).comp
    (ContinuousMap.toLp 2 (Measure.pi fun _ : Fin g => (AddCircle.haarAddCircle : Measure UnitAddCircle)) ℂ),
    fun n => orthonormal_iff_ite.mp orthonormal_mFourier m n⟩

lemma summable_prod (f : ℤ → ℝ) (hf : Summable f) (h0 : ∀ n, 0 ≤ f n) :
    ∀ g : ℕ, Summable fun N : Fin g → ℤ => ∏ i, f (N i)
  | 0 => .of_finite
  | g + 1 => by
    rw [← (Fin.consEquiv fun _ : Fin (g + 1) => ℤ).summable_iff]
    refine (hf.mul_of_nonneg (summable_prod f hf h0 g) h0 fun N => Finset.prod_nonneg fun i _ => h0 _).congr fun x => ?_
    simp [Fin.consEquiv, Fin.prod_univ_succ]

lemma summable_gauss {δ : ℝ} (hδ : 0 < δ) : Summable fun n : ℤ => Real.exp (-δ * (n : ℝ) ^ 2) := by
  have h : Summable fun n : ℕ => Real.exp (-δ * (n : ℝ) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun n => ?_)
      (Real.summable_exp_nat_mul_iff.mpr (neg_lt_zero.mpr hδ))
    have : (n : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero n
    exact Real.exp_le_exp.mpr (by nlinarith)
  exact .of_nat_of_neg (by simpa using h) (by simpa using h)

lemma exists_lower (Y : Fin g → Fin g → ℝ) (hY : ∀ a : Fin g → ℝ, a ≠ 0 → 0 < ∑ i, ∑ j, a i * Y i j * a j) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a : Fin g → ℝ, δ * ∑ i, a i ^ 2 ≤ ∑ i, ∑ j, a i * Y i j * a j := by
  obtain ⟨ε, hε, h⟩ := (isCompact_sphere (0 : Fin g → ℝ) 1).exists_forall_le'
    (f := fun a => ∑ i, ∑ j, a i * Y i j * a j) (by fun_prop) (a := 0)
    (fun a ha => hY a (by rintro rfl; simp at ha))
  refine ⟨ε / (g + 1), by positivity, fun a => ?_⟩
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  have hn : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have h1 := h (‖a‖⁻¹ • a) (by simp [norm_smul, hn.ne'])
  have h2 : ∑ i, ∑ j, a i * Y i j * a j = ‖a‖ ^ 2 * ∑ i, ∑ j, (‖a‖⁻¹ • a) i * Y i j * (‖a‖⁻¹ • a) j := by
    simp only [Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    field_simp
  have h3 : ∑ i, a i ^ 2 ≤ g * ‖a‖ ^ 2 := by
    calc ∑ i, a i ^ 2 ≤ ∑ _i : Fin g, ‖a‖ ^ 2 := Finset.sum_le_sum fun i _ => by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm a i) 2
      _ = g * ‖a‖ ^ 2 := by simp
  rw [h2]
  calc ε / (g + 1) * ∑ i, a i ^ 2 ≤ ε / (g + 1) * ((g + 1) * ‖a‖ ^ 2) := by
        gcongr
        nlinarith [sq_nonneg ‖a‖]
    _ = ‖a‖ ^ 2 * ε := by field_simp
    _ ≤ _ := by gcongr

def coef (d : ℕ) (τ : sym g) (N : Fin g → ℤ) : ℂ := exp (π * I / d * ∑ i, ∑ j, (N i : ℂ) * τ.1 i j * N j)

lemma norm_coef (τ : sym g) (N : Fin g → ℤ) :
    ‖coef d τ N‖ = Real.exp (-(π / d * ∑ i, ∑ j, (N i : ℝ) * (τ.1 i j).im * N j)) := by
  rw [coef, norm_exp]
  congr 1
  have : (π * I / d : ℂ) = ((π / d : ℝ) : ℂ) * I := by push_cast; ring
  rw [this, mul_assoc, re_ofReal_mul, I_mul_re]
  simp [im_sum]

lemma summable_coef (hd : 0 < d) {τ : sym g} (hτ : τ ∈ siegel g) : Summable fun N => ‖coef d τ N‖ := by
  obtain ⟨δ, hδ, h⟩ := exists_lower (fun i j => (τ.1 i j).im) hτ
  have hp : 0 < π / d := by positivity
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun N => ?_)
    (summable_prod _ (summable_gauss (mul_pos hp hδ)) (fun _ => (Real.exp_pos _).le) g)
  rw [norm_coef, ← Real.exp_sum, ← Finset.mul_sum]
  refine Real.exp_le_exp.mpr ?_
  have := mul_le_mul_of_nonneg_left (h fun i => N i) hp.le
  linarith

def levelFrequency (c : Fin g → Fin d) (ν : Fin g → ℤ) : Fin g → ℤ := fun i => d * ν i + (c i : ℕ)

lemma frequency_inj {c c' : Fin g → Fin d} {ν ν' : Fin g → ℤ} (h : levelFrequency c ν = levelFrequency c' ν') : c = c' ∧ ν = ν' := by
  have key (i) : c i = c' i ∧ ν i = ν' i := by
    have h1 : (d : ℤ) * ν i + (c i : ℕ) = d * ν' i + (c' i : ℕ) := congrFun h i
    have h2 : ((c i : ℕ) : ℤ) < d := by exact_mod_cast (c i).2
    have h3 : ((c' i : ℕ) : ℤ) < d := by exact_mod_cast (c' i).2
    have h4 : (0 : ℤ) ≤ (c i : ℕ) := Int.natCast_nonneg _
    have h5 : (0 : ℤ) ≤ (c' i : ℕ) := Int.natCast_nonneg _
    have h6 : ν i = ν' i := by
      rcases lt_trichotomy (ν i) (ν' i) with h7 | h7 | h7
      · nlinarith [Int.add_one_le_of_lt h7]
      · exact h7
      · nlinarith [Int.add_one_le_of_lt h7]
    rw [h6] at h1
    exact ⟨Fin.ext (by exact_mod_cast add_left_cancel h1), h6⟩
  exact ⟨funext fun i => (key i).1, funext fun i => (key i).2⟩

lemma thetaSeries_real_eq_fourierSeries (hd : 0 < d) (c : Fin g → Fin d) (τ : sym g) (x : Fin g → ℝ) :
    classicalThetaSeries d c τ (fun i => x i) = ∑' ν, coef d τ (levelFrequency c ν) * mFourier (levelFrequency c ν) fun i => (x i : UnitAddCircle) := by
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  refine tsum_congr fun ν => ?_
  simp only [coef, mFourier, ContinuousMap.coe_mk, fourier_coe_apply, ← exp_sum, ← exp_add, Finset.mul_sum, levelFrequency]
  congr 2
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    push_cast
    field_simp
  · refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    field_simp

lemma summable_series (hd : 0 < d) {τ : sym g} (hτ : τ ∈ siegel g) (c : Fin g → Fin d) :
    Summable fun ν => coef d τ (levelFrequency c ν) • mFourier (levelFrequency c ν) := by
  refine Summable.of_norm ?_
  simp only [norm_smul, mFourier_norm, mul_one]
  exact (summable_coef hd hτ).comp_injective fun ν ν' h => (frequency_inj h).2

lemma indep (hd : 0 < d) {τ : sym g} (hτ : τ ∈ siegel g) (u : Fin g → ℂ) :
    LinearIndependent ℂ fun (c : Fin g → Fin d) z => classicalThetaSeries d c τ (z + u) := by
  rw [Fintype.linearIndependent_iff]
  intro k hk c₀
  have h0 : ∑ c, k c • ∑' ν, coef d τ (levelFrequency c ν) • mFourier (levelFrequency c ν) = 0 := by
    ext y
    have : ∀ i, ∃ x : ℝ, (x : UnitAddCircle) = y i := fun i => QuotientAddGroup.mk_surjective (y i)
    choose x hx using this
    obtain rfl : y = fun i => (x i : UnitAddCircle) := funext fun i => (hx i).symm
    have h1 := congrFun hk ((fun i => (x i : ℂ)) - u)
    simp only [Finset.sum_apply, Pi.smul_apply, sub_add_cancel, Pi.zero_apply, thetaSeries_real_eq_fourierSeries hd] at h1
    rw [ContinuousMap.zero_apply, ← h1, ContinuousMap.sum_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [ContinuousMap.smul_apply, ← ContinuousMap.tsum_apply (summable_series hd hτ c)]
    rfl
  obtain ⟨Λ, hΛ⟩ := exists_coeff (levelFrequency c₀ 0)
  have h2 := congrArg Λ h0
  rw [map_sum, map_zero, Finset.sum_eq_single c₀, map_smul, Λ.map_tsum (summable_series hd hτ c₀),
    tsum_eq_single 0, map_smul, hΛ, if_pos rfl] at h2
  · simpa [coef] using h2
  · intro ν hν
    rw [map_smul, hΛ, if_neg fun h => hν (frequency_inj h).2.symm, smul_zero]
  · intro c _ hc
    rw [map_smul, Λ.map_tsum (summable_series hd hτ c)]
    have : ∀ ν, Λ (coef d τ (levelFrequency c ν) • mFourier (levelFrequency c ν)) = 0 := fun ν => by
      rw [map_smul, hΛ, if_neg fun h => hc (frequency_inj h).1.symm, smul_zero]
    simp only [this, tsum_zero, smul_zero]
  · simp

lemma card_le (hF : AppellHumbert₂.StFourier) (hd : 0 < d) {τ : sym g} {u : Fin g → ℂ} {ι : Type} [Fintype ι]
    (f : ι → (Fin g → ℂ) → ℂ) (hf : ∀ i, IsClassicalThetaFunction d τ u (f i)) (hi : LinearIndependent ℂ f) : Fintype.card ι ≤ d ^ g := by
  refine hF g d _ τ.1 (fun j => exp (-(π * I * d * τ.1 j j) - 2 * π * I * d * u j)) (f ∘ (Fintype.equivFin ι).symm) hd
    (fun _ => exp_ne_zero _) (fun i => (hf _).diff) (fun i => (hf _).one) (fun i j z => ?_)
    (hi.comp _ (Equiv.injective _))
  rw [Function.comp, (hf _).tau, ← exp_add]
  congr 2
  ring

end ThetaSeriesBasis
open ThetaSeriesBasis

theorem basis : AppellHumbertInputs → StSeries → StBasis := by
  intro hA hS g d τ u hd hτ
  refine ⟨indep hd hτ u, fun f hf => ?_⟩
  have : f ∈ Submodule.span ℂ (Set.range fun (c : Fin g → Fin d) z => classicalThetaSeries d c τ (z + u)) := by
    by_contra h
    have h1 := card_le hA.2.2.2.2.2.1 hd (τ := τ) (u := u) _ (fun o => ?_) ((indep hd hτ u).option h)
    · simp at h1
    · cases o with
      | none => exact hf
      | some c => exact (((hS g).2.2 d c hd).2 τ hτ).2 u
  obtain ⟨k, hk⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp this
  exact ⟨k, fun z => by simp [← hk]⟩

end AbelianMotives.ClassicalResults₂.SiegelFamily

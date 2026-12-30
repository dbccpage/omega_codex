import Gln.GaussianModel.Foundations.Zeros.HarmonicAnalysis.PeterWeyl

noncomputable section
namespace RankTwoForms.Arithmetic.Sampling
open GaussianFoundations GaussianFoundations.Zeros Filter Topology MeasureTheory ComplexConjugate

variable {Z : Flow} {α I E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def mean (s : Finset α) (β : α → ℝ) (θ : α → Z.ker) (f : Z.ker → E) (g : Z.ker) : E := ∑ p ∈ s, β p • ∫ k, f (k * θ p * k⁻¹ * g) ∂haar Z

section
variable (s : Finset α) (β : α → ℝ) (θ : α → Z.ker) {f f' : Z.ker → E}

@[fun_prop] theorem continuous_classMean (c : Continuous f) : Continuous (mean s β θ f) :=
  continuous_finsetSum _ fun _ _ => .const_smul (continuous_mean (by fun_prop)) _

theorem norm_mean_sub_le (c : Continuous f) (c' : Continuous f') {ε} (h : ∀ g, ‖f g - f' g‖ ≤ ε) (g) :
    ‖mean s β θ f g - mean s β θ f' g‖ ≤ (∑ p ∈ s, |β p|) * ε := by
  rw [mean, mean, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine norm_sum_le_of_le _ fun p _ => ?_
  rw [← smul_sub, norm_smul, ← integral_sub (integrable_haar (by fun_prop)) (integrable_haar (by fun_prop))]
  exact mul_le_mul_of_nonneg_left ((norm_integral_le_of_norm_le_const (.of_forall fun _ => h _)).trans (by simp)) (norm_nonneg _)

theorem map_mean [CompleteSpace E] {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'] (A : E →L[ℝ] E') (c : Continuous f) (g) :
    A (mean s β θ f g) = mean s β θ (fun k => A (f k)) g := by
  simp only [mean, map_sum, map_smul]
  exact Finset.sum_congr rfl fun p _ => by rw [A.integral_comp_comm (integrable_haar (by fun_prop))]

theorem mean_sum {ι : Type} [Fintype ι] (a : ι → ℂ) {f : ι → Z.ker → ℂ} (c : ∀ i, Continuous (f i)) (g) :
    mean s β θ (fun k => ∑ i, a i * f i k) g = ∑ i, a i * mean s β θ (f i) g := by
  simp only [mean, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [integral_finsetSum _ fun i _ => integrable_haar (by fun_prop)]
  simp only [integral_const_mul, Finset.smul_sum, mul_smul_comm]

def scalar (χ : Z → ℂ) : ℂ := (∑ p ∈ s, β p * χ (θ p)) / χ 1

theorem mean_entry {σ : URep Z} (h : σ.Irreducible) (i j g) : mean s β θ (fun k => σ.hom k i j) g = scalar s β θ σ.char * σ.hom g i j := by
  rw [scalar, Finset.sum_div, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  have e := congr(($(h.average (σ.hom (θ p))) * σ.hom g) i j)
  have := σ.continuous
  rw [URep.average, matrixIntegral_mul (integrable_entries (by fun_prop)), matrixIntegral_apply] at e
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, e]
  simp [URep.char, mul_div_assoc, mul_assoc]
end

theorem integral_norm_sq {ι : Type} [Fintype ι] (a : ι → ℂ) {f : ι → Z.ker → ℂ} (c : ∀ i, Continuous (f i)) :
    (∫ g, ‖∑ i, a i * f i g‖ ^ 2 ∂haar Z : ℝ) = ∑ i, ∑ j, a i * conj (a j) * ∫ g, f i g * conj (f j g) ∂haar Z := by
  simp only [← integral_complex_ofReal, Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul_sum, ← Fintype.sum_prod_type', ← integral_const_mul]
  rw [integral_finsetSum _ fun i _ => integrable_haar (by fun_prop)]
  simp only [map_mul, mul_mul_mul_comm]

variable {A : Type} [Fintype A] {l : Filter I} {s : I → A → Finset α} {β : I → A → α → ℝ} {θ : α → Z.ker} {r : I → ℝ}
  (small : ∀ σ : URep Z, σ.Irreducible → ∀ᶠ n in l, ∑ c, ‖scalar (s n c) (β n c) θ σ.char‖ ^ 2 ≤ r n)
include small

theorem integral_mean_poly {f : Z → ℂ} (m : f ∈ polys Z) :
    ∀ᶠ n in l, ∑ c, ∫ g, ‖mean (s n c) (β n c) θ (f ·) g‖ ^ 2 ∂haar Z ≤ r n * ∫ g, ‖f g‖ ^ 2 ∂haar Z := by
  obtain ⟨d, a, e, rfl⟩ := Submodule.mem_span_set'.1 (polys.mem_span m)
  choose σ irr u v eq using fun i => (e i).2
  filter_upwards [eventually_all.2 fun i => small _ (irr i)] with n h
  have c i : Continuous fun g : Z.ker => (σ i).hom g (u i) (v i) := ((σ i).continuous_entry ..).comp continuous_subtype_val
  simp only [← eq, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mean_sum _ _ _ _ c, mean_entry _ _ _ (irr _), ← mul_assoc]
  let μ i : ℝ := √(r n - ∑ c, ‖scalar (s n c) (β n c) θ (σ i).char‖ ^ 2)
  refine (le_add_of_nonneg_right (b := ∫ g, ‖∑ i, a i * μ i * (σ i).hom g (u i) (v i)‖ ^ 2 ∂haar Z) (by positivity)).trans_eq
    (Complex.ofReal_injective ?_)
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sum, integral_norm_sq _ c, Finset.mul_sum, Finset.sum_comm (γ := A), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  obtain ne | e := ne_or_eq (σ i).char (σ j).char
  · simp [(irr i).schur_ne (irr j) ne]
  have : r n = μ i * μ j + ∑ c, ‖scalar (s n c) (β n c) θ (σ i).char‖ ^ 2 := by
    simp only [μ, ← e]
    rw [Real.mul_self_sqrt (sub_nonneg.2 (h i)), sub_add_cancel]
  rw [this]
  simp only [← e, map_mul, Complex.conj_ofReal, Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj',
    add_mul, Finset.sum_mul]
  exact (add_comm ..).trans (congrArg₂ _ (by ring) (Finset.sum_congr rfl fun _ _ => by ring))

theorem integral_mean_le {C} (bdd : ∀ n c, ∑ p ∈ s n c, |β n c p| ≤ C) {f : Z.ker → ℂ} (c : Continuous f) {ε : ℝ} (pos : 0 < ε) (R : ℝ) :
    ∀ᶠ n in l, r n ∈ Set.Icc 0 R → ∑ c, ∫ g, ‖mean (s n c) (β n c) θ f g‖ ^ 2 ∂haar Z ≤ r n * ∫ g, ‖f g‖ ^ 2 ∂haar Z + ε := by
  have near {f f' : Z.ker → ℂ} (c : Continuous f) (c' : Continuous f') {δ C : ℝ} (pos : 0 < δ) (h : ∀ g, ‖f g - f' g‖ ≤ C * δ) :
      ∫ g, ‖f g‖ ^ 2 ∂haar Z ≤ (1 + δ) * (∫ g, ‖f' g‖ ^ 2 ∂haar Z + C ^ 2 * δ) := by
    refine (integral_mono (g := fun g => (1 + δ) * (‖f' g‖ ^ 2 + C ^ 2 * δ)) (integrable_haar (by fun_prop)) (integrable_haar (by fun_prop))
      fun g => ?_).trans_eq ?_
    · refine (pow_le_pow_left₀ (norm_nonneg _) ((norm_le_insert' _ (f' g)).trans (add_le_add le_rfl (h g))) 2).trans ?_
      linarith [mul_nonneg pos.le (sq_nonneg (‖f' g‖ - C))]
    · rw [integral_const_mul, integral_add (integrable_haar (by fun_prop)) (integrable_const _)]; simp
  set M := ∫ g, ‖f g‖ ^ 2 ∂haar Z
  have : 0 ≤ M := by positivity
  obtain ⟨δ, p, lt⟩ := ((Continuous.tendsto' (f := fun δ : ℝ => R * (δ * ((2 + δ) * M + (1 + δ) ^ 2)) + Fintype.card A * ((1 + δ) * C ^ 2 * δ)) (by fun_prop) 0 0
    (by simp)).eventually_lt_const pos).exists_gt
  obtain ⟨q, m, h⟩ := polys.dense c p
  have c' : Continuous fun g : Z.ker => q g := (polys.continuous m).comp continuous_subtype_val
  filter_upwards [integral_mean_poly small m] with n le ⟨_, k⟩
  grw [Finset.sum_le_sum fun i _ => near (continuous_classMean (s n i) (β n i) θ c) (continuous_classMean (s n i) (β n i) θ c') p
    fun g => (norm_mean_sub_le _ _ _ c c' h g).trans (mul_le_mul_of_nonneg_right (bdd n i) p.le), ← Finset.mul_sum, Finset.sum_add_distrib, le,
    near (C := 1) c' c p fun g => by simpa [norm_sub_rev] using h g, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  linarith [mul_le_mul_of_nonneg_right k (by positivity : 0 ≤ δ * ((2 + δ) * M + (1 + δ) ^ 2))]

theorem sum_sq_le {C R} (bdd : ∀ n c, ∑ p ∈ s n c, |β n c p| ≤ C) {d} {F : Z.ker → EuclideanSpace ℝ (Fin d)} (c : Continuous F) {χ : Z.ker → ℝ}
    (c' : Continuous χ) (ne : χ 1 ≠ 0) (one : ∀ g, ‖F g‖ ≤ χ g) {ε : ℝ} (pos : 0 < ε) : ∀ᶠ n in l, r n ∈ Set.Icc 0 R → ∀ a : A → ℝ, 0 ≤ a →
      (∀ c, ∃ k, ∀ g, a c * χ (k * g) ≤ ‖mean (s n c) (β n c) θ F g‖) → ∑ c, a c ^ 2 ≤ r n + ε := by
  have q : 0 < ∫ g, χ g ^ 2 ∂haar Z :=
    (c'.fun_pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero (.of_compactSpace _) (fun _ => sq_nonneg _) (pow_ne_zero 2 ne)
  obtain ⟨δ, p, lt⟩ := exists_pos_mul_lt (mul_pos pos q) d
  let P (i : Fin d) := Complex.ofRealCLM.comp (EuclideanSpace.proj i)
  have sum {F : Z.ker → EuclideanSpace ℝ (Fin d)} (c : Continuous F) : ∑ i, ∫ g, ‖P i (F g)‖ ^ 2 ∂haar Z = ∫ g, ‖F g‖ ^ 2 ∂haar Z := by
    rw [← integral_finsetSum _ fun i _ => integrable_haar (by fun_prop)]
    simp [P, EuclideanSpace.norm_sq_eq]
  filter_upwards [eventually_all.2 fun i => integral_mean_le small bdd ((P i).continuous.comp c) p R] with n h le a z no
  have k := Finset.sum_comm.trans_le (Finset.sum_le_sum (s := .univ) fun i _ => h i le)
  simp only [Function.comp_def, ← map_mean _ _ _ _ c, Finset.sum_add_distrib, ← Finset.mul_sum, sum c, sum (continuous_classMean _ _ _ c),
    Fin.sum_const, nsmul_eq_mul] at k
  have mono {f f' : Z.ker → ℝ} (c : Continuous f) (c' : Continuous f') (n : ∀ g, 0 ≤ f g) (l : ∀ g, f g ≤ f' g) :
      ∫ g, f g ^ 2 ∂haar Z ≤ ∫ g, f' g ^ 2 ∂haar Z :=
    integral_mono (integrable_haar (c.fun_pow 2)) (integrable_haar (c'.fun_pow 2)) fun g => pow_le_pow_left₀ (n g) (l g) 2
  have := le.1
  grw [mono c.norm c' (by simp) one] at k
  refine le_of_mul_le_mul_right ((Finset.sum_mul ..).trans_le ((Finset.sum_le_sum fun i _ => ?_).trans (k.trans (by linarith)))) q
  obtain ⟨τ, no⟩ := no i
  simpa only [mul_pow, integral_const_mul, integral_mul_left_eq_self (χ · ^ 2)] using
    mono (by fun_prop) (by fun_prop) (fun g => mul_nonneg (z i) ((norm_nonneg _).trans (one (τ * g)))) no

end RankTwoForms.Arithmetic.Sampling

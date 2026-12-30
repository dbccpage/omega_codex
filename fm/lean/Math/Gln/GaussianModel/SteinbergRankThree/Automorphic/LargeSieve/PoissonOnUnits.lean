import Gln.GaussianModel.SteinbergRankThree.Automorphic.LargeSieve.Fourier

noncomputable section

namespace SteinbergRankThree.Analysis.Sieve.Poisson

open NumberField NumberField.Units dirichletUnitTheorem Finset MeasureTheory
open Automorphic.Family (toCoords)
open GaussianFoundations.HeckeCharacters₂ (pt ec additiveCharacter_add₂)
open scoped Classical Real

variable {F : Type} [Field F] [NumberField F] {k : (InfinitePlace F → ℝ) → ℂ}

def logs (γ : F) (w : InfinitePlace F) : ℝ := Real.log (w γ)

variable (F) in
def units : torsion F × (Fin (rank F) → ℤ) ≃ (𝓞 F)ˣ := .ofBijective (fun k => k.1 * ∏ i, fundSystem F i ^ k.2 i)
  ((Function.bijective_iff_existsUnique _).2 fun u => by simpa only [eq_comm] using exist_unique_eq_mul_prod F u)

theorem toCoords_units (p) : toCoords F (logs (units F p : F)) = pt p.2 := by
  have := Automorphic.Family.coords_unit p.1 p.2
  simp only [Automorphic.Family.coords, Automorphic.Family.norm_emb_apply] at this
  exact this

variable [IsTotallyReal F]

theorem toCoords_eq_zero {x} : toCoords F x = 0 ↔ ∀ w ≠ w₀, x w = 0 := by
  rw [toCoords, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.map_eq_zero_iff]; simp [funext_iff]

variable (F) in
def chart : (InfinitePlace F → ℝ) ≃L[ℝ] ℝ × (Fin (rank F) → ℝ) := LinearEquiv.toContinuousLinearEquiv <|
  ((∑ w, LinearMap.proj w).prod (toCoords F)).linearEquivOfInjective ((injective_iff_map_eq_zero _).2 fun x h => by
    obtain ⟨a, b⟩ : ∑ w, x w = 0 ∧ ∀ w ≠ w₀, x w = 0 := by simpa [toCoords_eq_zero] using h
    rw [Fintype.sum_eq_single _ b] at a
    ext w; by_cases w = w₀ <;> simp_all) (by have := Fintype.card_pos (α := InfinitePlace F); simp; rw [rank]; omega)

theorem chart_apply (x) : chart F x = (∑ w, x w, toCoords F x) := by simp [chart]

theorem chart_single (s) : chart F (Pi.single w₀ s) = (s, 0) := by simp +contextual [chart_apply, toCoords_eq_zero]

def frequency (a : Fin (rank F) → ℝ) (w : InfinitePlace F) : ℝ := 2 * π * a ⬝ᵥ toCoords F (Pi.single w 1)

omit [IsTotallyReal F] in
theorem frequency_dot (a x) : frequency a ⬝ᵥ x = 2 * π * a ⬝ᵥ toCoords F x := by
  rw [← (Pi.basisFun ℝ _).sum_repr x]; simp [dotProduct_sum, frequency, mul_sum, mul_left_comm]

theorem frequency_first (a) : frequency (F := F) a w₀ = 0 := by rw [frequency, toCoords_eq_zero.2] <;> simp +contextual

theorem toCoords_symm (p) : toCoords F ((chart F).symm p) = p.2 := by simpa using congr($(chart_apply ((chart F).symm p)).2).symm

theorem frequency_injective : (frequency (F := F)).Injective := fun a b h => funext fun i => by
  simpa [frequency_dot, toCoords_symm] using congr($h ⬝ᵥ (chart F).symm (0, Pi.single i 1))

theorem exists_frequency {t : InfinitePlace F → ℝ} (h : t w₀ = 0) : ∃ a, frequency a = t := by
  obtain ⟨a, e⟩ := (dotProductEquiv ℝ _).surjective (dotProductEquiv ℝ _ t ∘ₗ (chart F).symm.toLinearMap ∘ₗ .inr ..)
  refine ⟨(2 * π)⁻¹ • a, dotProduct_eq _ _ fun x => ?_⟩
  have : x = Pi.single w₀ (∑ w, x w) + (chart F).symm (0, toCoords F x) := (chart F).injective (by simp [chart_single, chart_apply x])
  rw [frequency_dot, smul_dotProduct, smul_eq_mul, mul_inv_cancel_left₀ Real.two_pi_pos.ne']
  conv_rhs => rw [this]
  simpa [h] using congr($e (toCoords F x))

def slice (k : (InfinitePlace F → ℝ) → ℂ) (x t : InfinitePlace F → ℝ) : ℂ := ∫ τ : ℝ, transform k (t - fun _ => τ) * cis ((t - fun _ => τ) ⬝ᵥ x)

theorem isTest_level (h : IsTest k) (s : ℝ) : IsTest fun y => k ((chart F).symm (s, y)) :=
  ⟨h.smooth.comp (by fun_prop), .intro (h.compact.image (toCoords F).continuous_of_finiteDimensional) fun y n =>
    image_eq_zero_of_notMem_tsupport fun m => n ⟨_, m, toCoords_symm _⟩⟩

variable (F) in
theorem slice_eq : ∃ J > (0 : ℝ), ∀ {k}, IsTest k → ∀ x a,
    slice k x (frequency a) = J * (GaussianFoundations.HeckeCharacters₂.hat (fun y => k ((chart F).symm (∑ w, x w, y))) a * ec (a ⬝ᵥ toCoords F x)) := by
  obtain ⟨J, p, change⟩ : ∃ J > (0 : ℝ), ∀ f : _ → ℂ, ∫ x, f (chart F x) = J * ∫ p, f p := by
    have : Measure.IsAddHaarMeasure (volume : Measure (ℝ × (Fin (rank F) → ℝ))) := Measure.prod.instIsAddHaarMeasure _ _
    refine ⟨_, NNReal.coe_pos.2 (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure (volume.map (chart F)) volume), fun f => ?_⟩
    refine ((chart F).toHomeomorph.measurableEmbedding.integral_map f).symm.trans ?_
    refine (congrArg (integral · f) (Measure.isAddLeftInvariant_eq_smul (volume.map (chart F)) volume)).trans ?_
    simp [NNReal.smul_def]
  refine ⟨2 * π * J, by positivity, fun {k} h x a => ?_⟩
  have := h.smooth.continuous
  let f (p : ℝ × (Fin (rank F) → ℝ)) := J * (ec (-(a ⬝ᵥ p.2)) * k ((chart F).symm p))
  have c : Continuous f := by fun_prop
  have i : Integrable f := c.integrable_of_hasCompactSupport (h.compact.comp_homeomorph (chart F).symm.toHomeomorph).mul_left.mul_left
  have dot (τ x) : (frequency a - fun _ => τ) ⬝ᵥ x = 2 * π * a ⬝ᵥ toCoords F x + -(τ * ∑ w, x w) := by
    rw [sub_dotProduct, frequency_dot, mul_sum]; rfl
  have key (τ) : transform k (frequency a - fun _ => τ) = ∫ s, (∫ y, f (s, y)) * cis (τ * s) := by
    simp only [← integral_mul_const]
    refine .trans ?_ (integral_prod (fun p => f p * cis (τ * p.1)) (i.mul_bdd (c := 1) (by fun_prop) (by simp)))
    simp only [f, mul_assoc, integral_const_mul]
    refine .trans (integral_congr_ae (.of_forall fun x => ?_)) (change _)
    simp only [dot, ContinuousLinearEquiv.symm_apply_apply, neg_add, cis_add]
    simp [chart_apply, ec, cis]; ring
  have := inversion (g := fun s => ∫ y, f (s, y)) (continuousOn_univ.1 <| continuousOn_integral_of_compact_support
    (h.compact.image (toCoords F).continuous_of_finiteDimensional) c.continuousOn fun s y _ n => by
      simp [f, image_eq_zero_of_notMem_tsupport fun m => n ⟨_, m, toCoords_symm (s, y)⟩]) i.integral_prod_left
    (by simpa only [key] using integrable_line h (frequency a)) (∑ w, x w)
  simp only [slice, key, dot, cis_add, mul_left_comm _ (cis (2 * π * _))]
  rw [integral_const_mul, this]
  simp [f, integral_const_mul, GaussianFoundations.HeckeCharacters₂.hat, ec, cis]; ring

def dual (ρ : (𝓞 F)ˣ →* Circle) : Set (InfinitePlace F → ℝ) := {t | t w₀ = 0 ∧ ∀ u, ρ u * cis (t ⬝ᵥ logs (u : F)) = 1}

omit [IsTotallyReal F] in
theorem exists_shift (ρ : (𝓞 F)ˣ →* Circle) : ∃ τ, ‖τ‖ ≤ 1 ∧ ∀ p, ρ (units F p) = ρ p.1 * ec (τ ⬝ᵥ pt p.2) :=
  (Automorphic.Abelian.exists_frequency ⟨fun n => ρ (∏ i, fundSystem F i ^ n i), by simp, by simp [zpow_add, prod_mul_distrib]⟩).imp
    fun τ h => ⟨h.1, fun p => by simp [← h.2, units]⟩

theorem mem_dual {ρ : (𝓞 F)ˣ →* Circle} {τ t} (h : ∀ p, ρ (units F p) = ρ p.1 * ec (τ ⬝ᵥ pt p.2)) :
    t ∈ dual ρ ↔ (∀ ζ : torsion F, ρ ζ = 1) ∧ ∃ m, frequency (pt m - τ) = t := by
  have key (a) : frequency a ∈ dual ρ ↔ ∀ (ζ : torsion F) n, ρ ζ * ec ((τ + a) ⬝ᵥ pt n) = 1 := by
    simp only [dual, Set.mem_ofPred_eq, frequency_first, true_and, (units F).surjective.forall, h, frequency_dot, toCoords_units, Prod.forall,
      add_dotProduct, additiveCharacter_add₂, mul_assoc _ (ec _)]; rfl
  refine ⟨fun m => ?_, fun ⟨o, m, e⟩ => e ▸ (key _).2 fun ζ n => ?_⟩
  · obtain ⟨a, rfl⟩ := exists_frequency m.1
    replace m := (key a).1 m
    choose n e using fun i => (GaussianFoundations.HeckeCharacters₂.additiveCharacter_eq_one (x := τ i + a i)).1 (by simpa [dotProduct, pt, Pi.single_apply] using m 1 (Pi.single i 1))
    exact ⟨fun ζ => Circle.ext (by simpa [dotProduct, pt] using m ζ 0), n, congrArg _ (funext (by simp [pt, ← e]))⟩
  · rw [o, add_sub_cancel, GaussianFoundations.HeckeCharacters₂.additiveCharacter_eq_one.2 ⟨m ⬝ᵥ n, by simp [dotProduct, pt]⟩]; simp

variable (F) in
theorem exists_gap : ∃ L ≥ (1 : ℝ), ∀ ρ : (𝓞 F)ˣ →* Circle, ∀ t ∈ dual ρ, ∀ u ∈ dual ρ, (∀ w, L * |t w - u w| < 1) → t = u := by
  obtain ⟨L, le⟩ := Finite.exists_le fun i => ∑ w, |(chart F).symm (0, Pi.single i 1) w|
  refine ⟨max L 1, by simp, fun ρ t a u b near => ?_⟩
  obtain ⟨τ, -, h⟩ := exists_shift ρ
  obtain ⟨-, m, a⟩ := (mem_dual h).1 a
  obtain ⟨-, n, b⟩ := (mem_dual h).1 b
  rw [← a, ← b]; congr 3; ext i
  have p : 0 < max L 1 := by simp
  have : |(t - u) ⬝ᵥ (chart F).symm (0, Pi.single i 1)| ≤ 1 := by
    grw [dotProduct, abs_sum_le_sum_abs, ← inv_mul_le_one_of_le₀ ((le i).trans (le_max_left L 1)) p.le, mul_sum]
    gcongr with w
    grw [abs_mul, Pi.sub_apply, (lt_inv_mul_iff₀ p).2 (near w), mul_one]
  replace : 2 * π * |(m i - n i : ℝ)| ≤ 1 := by simpa [← a, ← b, frequency_dot, toCoords_symm, ← mul_sub, pt, abs_of_pos Real.pi_pos] using this
  have : |(m i - n i : ℝ)| < 1 := by nlinarith [Real.pi_gt_three]
  exact sub_eq_zero.1 (Int.abs_lt_one_iff.1 (mod_cast this))

theorem summable_hat {κ : Type} [Fintype κ] {Φ : (κ → ℝ) → ℂ} (h : IsTest Φ) {τ} (o : ‖τ‖ ≤ 1) : Summable fun m => GaussianFoundations.HeckeCharacters₂.hat Φ (pt m - τ) := by
  obtain ⟨d, s⟩ := Automorphic.Abelian.exists_summable κ
  obtain ⟨B, t⟩ := Automorphic.Abelian.exists_test h.smooth h.compact d
  obtain ⟨C, le⟩ : ∃ C, ∀ y, (1 + ‖y‖) ^ d * ‖GaussianFoundations.HeckeCharacters₂.hat Φ y‖ ≤ C := ⟨_, t.hat_le h.compact⟩
  refine (s.mul_left (2 ^ d * C)).of_norm_bounded fun m => (le_mul_inv_iff₀ (by positivity)).2 ?_
  grw [show 1 + ‖pt m‖ ≤ 2 * (1 + ‖pt m - τ‖) by linarith [norm_sub_norm_le (pt m) τ, norm_nonneg (pt m - τ)], mul_pow, ← le (pt m - τ)]
  linarith

variable (F) in
theorem poisson_units : ∃ J > (0 : ℝ), ∀ {k}, IsTest k → ∀ (ρ : (𝓞 F)ˣ →* Circle) x {S},
    HasSum (fun u => ρ u * k (x + logs (u : F))) S → HasSum (fun t : dual ρ => slice k x t) (J * S) := by
  obtain ⟨J, p, eq⟩ := slice_eq F
  have := Fintype.ofFinite (torsion F)
  refine ⟨J / Fintype.card (torsion F), by positivity, fun {k} h ρ x S sum => ?_⟩
  obtain ⟨τ, o, shift⟩ := exists_shift ρ
  have l := isTest_level h (∑ w, x w)
  have po := (Automorphic.Abelian.poisson l.smooth.continuous l.compact (summable_hat l o) (toCoords F x)).mul_left (J : ℂ)
  have add (p) : x + logs (units F p : F) = (chart F).symm (∑ w, x w, toCoords F x + pt p.2) := by
    rw [ContinuousLinearEquiv.eq_symm_apply, chart_apply, map_add, toCoords_units]
    simpa [sum_add_distrib, logs] using sum_mult_mul_log (units F p)
  rw [← (units F).hasSum_iff] at sum
  rw [← sum.tsum_eq, sum.summable.tsum_prod, tsum_fintype]
  simp only [Function.comp, add, shift, mul_assoc, tsum_mul_left, ← sum_mul]
  by_cases t : ∀ ζ : torsion F, ρ ζ = 1
  · let e : _ ≃ dual ρ := .ofBijective (fun m => ⟨frequency (pt m - τ), (mem_dual shift).2 ⟨t, m, rfl⟩⟩)
      ⟨fun m n e => Automorphic.Abelian.pt_injective (sub_left_injective (frequency_injective congr($e.1))),
        fun u => ((mem_dual shift).1 u.2).2.imp fun _ => Subtype.ext⟩
    rw [← e.hasSum_iff]
    convert po using 1
    · exact funext fun m => eq h ..
    · simp only [t]; simp [← mul_assoc]
  have : IsEmpty (dual ρ) := ⟨fun u => t ((mem_dual shift).1 u.2).1⟩
  rw [show ∑ ζ : torsion F, (ρ ζ : ℂ) = 0 from
    sum_hom_units_eq_zero (Circle.coeHom.comp (ρ.comp (torsion F).subtype)) fun e => t fun ζ => Circle.ext congr($e ζ)]
  simp

end SteinbergRankThree.Analysis.Sieve.Poisson

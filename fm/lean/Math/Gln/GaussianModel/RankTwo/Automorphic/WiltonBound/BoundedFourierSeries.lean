import Mathlib

noncomputable section
namespace Automorphic.Whittaker
open Finset Filter Topology MeasureTheory ComplexConjugate
open scoped ContDiff FourierTransform Convolution
variable {Λ : Type} [AddCommGroup Λ] {C D : ℝ} {c d : Λ → ℂ}

def Bdd (C : ℝ) (c : Λ → ℂ) : Prop := ∀ (s t : Finset Λ) (θ : AddChar Λ Circle), ‖∑ p ∈ s ×ˢ t, c (p.1 - p.2) * θ (p.1 - p.2)‖ ≤ C * (#s + #t)

theorem exists_doubling (T : Finset Λ) : ∃ s t : Finset Λ, 0 < #t ∧ #s ≤ 2 * #t ∧ ∀ a ∈ T, ∀ j ∈ t, a + j ∈ s := by
  classical
  let t (n : ℕ) := (Fintype.piFinset fun _ : T => range (n + 1)).image fun k => ∑ a, k a • a.1
  by_contra H
  have (n : ℕ) : 2 ^ n ≤ #(t n) := by
    induction n with
    | zero => exact card_pos.2 (by simp [t])
    | succ n h =>
      refine not_lt.1 fun l => H ⟨t (n + 1), t n, n.two_pow_pos.trans_le h, by omega, fun a m => forall_mem_image.2 fun k h => ?_⟩
      refine mem_image.2 ⟨fun b => (if b = ⟨a, m⟩ then 1 else 0) + k b, ?_, by simp [add_smul, sum_add_distrib]⟩
      simp only [Fintype.mem_piFinset] at h ⊢; grind
  obtain ⟨n, h⟩ := (((tendsto_pow_const_div_const_pow_of_one_lt #T one_lt_two).comp (tendsto_add_atTop_nat 1)).eventually_lt_const one_half_pos).exists
  have : 2 ^ n ≤ (n + 1) ^ #T := by simpa using (this n).trans card_image_le
  simp only [Function.comp, pow_succ, div_lt_iff₀ (by positivity : (0 : ℝ) < 2 ^ n * 2)] at h
  rify at this h; linarith

theorem Bdd.nonneg (h : Bdd C c) : 0 ≤ C := by simpa using h {0} ∅ 1

theorem Bdd.finsum (h : Bdd C c) (θ : AddChar Λ Circle) : ‖∑ᶠ μ, c μ * θ μ‖ ≤ 3 * C := by
  have := h.nonneg
  obtain f | f := (Function.support fun μ => c μ * θ μ).finite_or_infinite
  swap; · simpa [finsum_of_infinite_support f]
  obtain ⟨s, t, p, l, m⟩ := exists_doubling f.toFinset
  have e (j) (h : j ∈ t) : ∑ i ∈ s, c (i - j) * θ (i - j) = ∑ᶠ μ, c μ * θ μ := by
    rw [← finsum_comp_equiv (Equiv.subRight j)]
    exact (finsum_eq_sum_of_support_subset _ fun i n => by simpa using m (i - j) (f.mem_toFinset.2 n) j h).symm
  have h := h s t θ
  rw [sum_product_right, sum_congr rfl e, sum_const, RCLike.norm_nsmul ℂ, nsmul_eq_mul] at h
  rify at p l
  exact le_of_mul_le_mul_left (by nlinarith) p

theorem Bdd.add (h : Bdd C c) (k : Bdd D d) : Bdd (C + D) fun μ => c μ + d μ := fun s t θ => by
  simpa only [add_mul, sum_add_distrib] using norm_add_le_of_le (h s t θ) (k s t θ)

theorem Bdd.twist (h : Bdd C c) (χ : AddChar Λ Circle) : Bdd C fun μ => c μ * χ μ := fun s t θ => by simpa [mul_assoc] using h s t (χ * θ)

theorem Bdd.integral {X : Type} [MeasurableSpace X] {ν : Measure X} {k : X → ℂ} {c : X → Λ → ℂ} (h : ∀ x, Bdd C (c x)) (i : Integrable k ν)
    (j : ∀ μ, Integrable (fun x => k x * c x μ) ν) : Bdd ((∫ x, ‖k x‖ ∂ν) * C) fun μ => ∫ x, k x * c x μ ∂ν := fun s t θ => by
  simp only [← integral_mul_const]
  rw [← integral_finsetSum _ fun _ _ => (j _).mul_const _]
  refine norm_integral_le_of_norm_le ((i.norm.mul_const _).mul_const _) (.of_forall fun x => ?_)
  simp only [mul_assoc, ← mul_sum]
  grw [norm_mul, h x s t θ]

theorem Bdd.classes {Q : Type} [Fintype Q] (r : Λ → Q) (p : 0 ≤ C)
    (h : ∀ i j, c (i - j) ≠ 0 → ∃ d, Bdd C d ∧ ∀ i' j', r i' = r i → r j' = r j → c (i' - j') = d (i' - j')) : Bdd (Fintype.card (Q × Q) * C) c := by
  classical
  intro s t θ
  rw [← sum_fiberwise _ (Prod.map r r), mul_assoc, ← nsmul_eq_mul, ← card_univ, ← sum_const]
  refine norm_sum_le_of_le _ fun q _ => ?_
  by_cases! z : ∀ p, Prod.map r r p = q → c (p.1 - p.2) = 0
  · rw [sum_eq_zero fun p m => by rw [z p (mem_filter.1 m).2, zero_mul], norm_zero]; positivity
  obtain ⟨⟨i, j⟩, rfl, n⟩ := z
  obtain ⟨d, b, e⟩ := h i j n
  refine le_trans (le_of_eq (congrArg _ (sum_congr (by ext ⟨_, _⟩; simp; tauto) ?_))) ((b {x ∈ s | r x = r i} {x ∈ t | r x = r j} θ).trans
    (by gcongr <;> apply filter_subset))
  simp +contextual [e]

variable {E : Type} [NormedCommRing E] {a : Λ → ℂ} {ι : Λ →+ E} {h k V : E → ℂ}

def Good (a : Λ → ℂ) (ι : Λ →+ E) (h : E → ℂ) : Prop := ∃ C, ∀ x : Eˣ, Bdd C fun μ => a μ * h (x * ι μ)

theorem Good.add : Good a ι h → Good a ι k → Good a ι (h + k) :=
  fun ⟨C, p⟩ ⟨D, q⟩ => ⟨C + D, fun x => by simpa [mul_add] using (p x).add (q x)⟩

theorem Good.dilate (g : Good a ι h) (u : Eˣ) : Good a ι fun z => h (u * z) := g.imp fun _ p x => by simpa [mul_assoc] using p (u * x)

variable [NormedAlgebra ℝ E]

theorem contDiff_mul (s : ContDiff ℝ ∞ V) (t : ∀ z ∈ tsupport V, ContDiffAt ℝ ∞ h z) : ContDiff ℝ ∞ (h * V) :=
  contDiff_iff_contDiffAt.2 fun z => (em _).elim (fun m => (t z m).mul s.contDiffAt) fun m =>
    (contDiffAt_const (c := 0)).congr_of_eventuallyEq ((notMem_tsupport_iff_eventuallyEq.1 m).mono fun _ e => by simp [e])

variable [FiniteDimensional ℝ E]

theorem Good.mul (g : Good a ι h) (s : ContDiff ℝ ∞ V) (c : HasCompactSupport V) : Good a ι (h * V) := by
  let e := toEuclidean (E := E)
  let W := (c.comp_homeomorph e.symm.toHomeomorph).toSchwartzMap (s.comp e.symm.contDiff)
  obtain ⟨C, b⟩ := g
  refine ⟨(∫ ξ, ‖𝓕 W ξ‖) * C, fun x => ?_⟩
  let χ (ξ) := 𝐞.compAddMonoidHom (.mk' (fun μ => inner ℝ ξ (e (x * ι μ))) (by simp [mul_add, inner_add_right]))
  convert Bdd.integral (ν := volume) (fun ξ => (b x).twist (χ ξ)) (𝓕 W).integrable fun μ =>
    (𝓕 W).integrable.mul_bdd (c := ‖a μ * h (x * ι μ)‖) (Continuous.aestronglyMeasurable (f := fun ξ => _ * (𝐞 (inner ℝ ξ (e (x * ι μ))) : ℂ)) (by fun_prop))
      (by simp) using 2 with μ
  have : V (x * ι μ) = (𝓕⁻ (𝓕 W) : SchwartzMap _ ℂ) (e (x * ι μ)) := by simp [W]
  rw [Pi.mul_apply, this, SchwartzMap.fourierInv_coe, Real.fourierInv_eq, ← mul_assoc, ← integral_const_mul]
  congr with ξ; simp [χ, Circle.smul_def]; ring

open NormedSpace in
theorem Good.exists_smooth (g : Good a ι h) (c : Continuous fun u : Eˣ => h u) (z : ∀ z, ¬IsUnit z → h z = 0) (n : h 1 ≠ 0) :
    ∃ k, Good a ι k ∧ k 1 ≠ 0 ∧ ∀ᶠ z in 𝓝 1, ContDiffAt ℝ ∞ k z := by
  borelize E
  let := NormedAlgebra.restrictScalars ℚ ℝ E
  have cont (y) : Continuous fun t => h (exp t * y) := by
    by_cases u : IsUnit y
    · exact c.comp (f := fun t => ((isUnit_exp t).mul u).unit) (Units.isOpenEmbedding_val.continuous_iff.2 (exp_continuous.mul continuous_const))
    · simpa [z, u] using continuous_const
  have c : Continuous fun t => h (exp t) := by simpa using cont 1
  obtain ⟨r, p, near⟩ := Metric.continuous_iff.1 c 0 (‖h 1‖ / 2) (by positivity)
  let ρ : ContDiffBump (0 : E) := ⟨r / 2, r, half_pos p, half_lt_self p⟩
  let ν : Measure E := .addHaar
  let k (y) := ∫ t, ρ.normed ν t * h (exp (-t) * y) ∂ν
  have e (s) : k (exp s) = (ρ.normed ν ⋆[.lsmul ℝ ℝ, ν] fun t => h (exp t)) s := by simp [k, convolution_def, sub_eq_neg_add, exp_add]
  obtain ⟨C, b⟩ := g
  refine ⟨k, ⟨(∫ t, ‖(ρ.normed ν t : ℂ)‖ ∂ν) * C, fun x => ?_⟩, fun o => ?_, ?_⟩
  · have := Bdd.integral (k := fun t => ρ.normed ν t) (fun t => b ((isUnit_exp (-t)).unit * x)) (ρ.integrable_normed (μ := ν)).ofReal
    simp only [Units.val_mul, IsUnit.unit_spec, mul_assoc, mul_left_comm _ (a _), integral_const_mul] at this
    exact this fun μ => (((Complex.continuous_ofReal.comp ρ.continuous_normed).mul ((cont _).comp continuous_neg)).integrable_of_hasCompactSupport
      (ρ.hasCompactSupport_normed.comp_left Complex.ofReal_zero).mul_right).const_mul _
  · have := ρ.dist_normed_convolution_le (μ := ν) c.aestronglyMeasurable fun x m => (near x m).le
    rw [← e, exp_zero, o, dist_zero_left] at this
    linarith [norm_pos_iff.2 n]
  · have s : ContDiffAt ℝ ω exp (0 : E) := (exp_analytic _).contDiffAt
    have d : HasFDerivAt exp (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) 0 := hasFDerivAt_exp_zero
    rw [← exp_zero]
    filter_upwards [(s.to_localInverse d (by simp)).eventually (by simp),
      (s.hasStrictFDerivAt' d (by simp)).eventually_right_inverse.eventually_nhds] with y l i
    exact ((ρ.hasCompactSupport_normed.contDiff_convolution_left (n := ⊤) _ ρ.contDiff_normed c.locallyIntegrable).contDiffAt.comp y
      (l.of_le le_top)).congr_of_eventuallyEq (i.mono fun x i => (congrArg k i.symm).trans (e _))

theorem Good.all (g : Good a ι h) (c : Continuous fun u : Eˣ => h u) (z : ∀ z, ¬IsUnit z → h z = 0) (n : h 1 ≠ 0) {W : E → ℂ}
    (sW : ContDiff ℝ ∞ W) (cW : HasCompactSupport W) (u : ∀ z ∈ tsupport W, IsUnit z) : Good a ι W := by
  obtain ⟨k, g, n, s⟩ := g.exists_smooth c z n
  obtain ⟨V, sub, c, s, -, one⟩ := exists_contDiff_tsupport_subset (n := ⊤) s
  replace s := Complex.ofRealCLM.contDiff.comp s
  replace c := c.comp_left Complex.ofRealCLM.map_zero
  have t := contDiff_mul s fun z m => sub (tsupport_comp_subset (map_zero _) _ m)
  let q (z) := ‖k z * V z‖ ^ 2
  replace g : Good a ι fun z => q z := by
    convert (g.mul s c).mul (Complex.conjCLE.contDiff.comp t) (c.mul_left.comp_left (map_zero _)) with z
    exact (Complex.ofReal_pow ..).trans (Complex.mul_conj' _).symm
  replace s : ContDiff ℝ ∞ q := t.norm_sq ℂ
  obtain ⟨T, cover⟩ := cW.elim_finite_subcover (fun u : Eˣ => {z | 0 < q (u * z)}) (fun _ => isOpen_lt continuous_const (s.continuous.comp (by fun_prop)))
    fun z m => Set.mem_iUnion.2 ⟨(u z m).unit⁻¹, by simp [q, one, n]⟩
  let K (z) : ℂ := ∑ u ∈ T, (q (u * z) : ℂ)
  have ne (z) (m : z ∈ tsupport W) : K z ≠ 0 := by
    simp only [K]; exact_mod_cast (sum_pos' (fun _ _ => by positivity) (by simpa using cover m)).ne'
  replace g : Good a ι K := by
    simpa only [sum_fn] using sum_induction (s := T) _ (Good a ι) (fun _ _ => .add) ⟨0, by simp [Bdd]⟩ fun u _ => g.dilate u
  replace s : ContDiff ℝ ∞ K := .sum fun _ _ => Complex.ofRealCLM.contDiff.comp (s.comp (by fun_prop))
  convert g.mul (contDiff_mul sW fun z m => s.contDiffAt.inv (ne z m)) cW.mul_left
  ext z
  by_cases e : W z = 0
  · simp [e]
  · simp [ne z (subset_tsupport _ e)]

end Automorphic.Whittaker

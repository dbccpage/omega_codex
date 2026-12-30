import Gln.GaussianModel.SteinbergRankThree.Automorphic.LargeSieve.Fibres
import Gln.GaussianModel.SteinbergRankThree.Automorphic.LargeSieve.PoissonOnUnits

noncomputable section

namespace SteinbergRankThree.Analysis.Sieve

open NumberField Finset MeasureTheory Units.dirichletUnitTheorem
open GaussianFoundations.Statement.Hecke (arch)
open scoped Classical

variable {F : Type} [Field F] [NumberField F] {𝔮 : Ideal (𝓞 F)} {γ : F}

namespace Poisson

theorem sign_eq (e) (γ : F) : sign e γ = arch 0 e γ := by simp [sign, GaussianFoundations.Statement.Hecke.arch_eq]

theorem arch_eq (t e) (z : γ ≠ 0) : arch t e γ = arch 0 e γ * cis (t ⬝ᵥ logs γ) := by
  simp [GaussianFoundations.Statement.Hecke.arch_apply, GaussianFoundations.Statement.Hecke.unitaryComplexCharacter_eq, z, cis, dotProduct, sum_mul, Complex.exp_sum, prod_mul_distrib, logs,
    InfinitePlace.norm_embedding_eq]
  exact mul_comm ..

def onUnits (h : 𝔮 ≠ ⊥) (η : MulChar (𝓞 F ⧸ 𝔮) ℂ) (e : InfinitePlace F → ℤ) : (𝓞 F)ˣ →* Circle := .mk' (fun u => ⟨η u.1 * arch 0 e (u : F),
  mem_sphere_zero_iff_norm.2 (by rw [norm_mul, norm_mulChar η h (u.isUnit.map _), GaussianFoundations.Statement.Hecke.norm_arch (by simp), mul_one])⟩)
    fun a b => Circle.ext (by change _ * _ = _ * _ * (_ * _); simp; ring)

theorem coe_onUnits (h : 𝔮 ≠ ⊥) (η e u) : onUnits h η e u = η u.1 * arch 0 e (u : F) := rfl

theorem mem_dual_onUnits {h : 𝔮 ≠ ⊥} {η e t} : t ∈ dual (onUnits h η e) ↔ t w₀ = 0 ∧ Fits η t e := by simp [dual, Fits, coe_onUnits, arch_eq t, mul_assoc]

theorem sum_separated (κ : Type) [Fintype κ] {L : ℝ} (o : 1 ≤ L) : ∃ C ≥ 0, ∀ {ι : Type} (s : Finset ι) (p : ι → κ → ℝ),
    (∀ i ∈ s, ∀ j ∈ s, (∀ w, L * |p i w - p j w| < 1) → i = j) → ∑ i ∈ s, (size (p i) ^ 2)⁻¹ ≤ C := by
  have sum : Summable fun m : ℤ => (L / (1 + |(m : ℝ)|)) ^ 2 := ((Real.summable_one_div_int_pow.2 one_lt_two).mul_left (L ^ 2)).of_norm_bounded_eventually <|
    (Filter.eventually_cofinite_ne 0).mono fun m n => by rw [Real.norm_of_nonneg (by positivity), div_pow, mul_one_div, ← sq_abs (m : ℝ)]; gcongr; simp
  refine ⟨∏ _w : κ, ∑' m : ℤ, (L / (1 + |(m : ℝ)|)) ^ 2, by positivity, fun s p sep => ?_⟩
  calc _ ≤ ∑ m ∈ s.image fun i w => ⌊L * p i w⌋, ∏ w, (L / (1 + |(m w : ℝ)|)) ^ 2 := ?_
    _ ≤ ∏ w, ∑ m ∈ s.image fun i => ⌊L * p i w⌋, (L / (1 + |(m : ℝ)|)) ^ 2 := ?_
    _ ≤ _ := by gcongr; exact sum.sum_le_tsum _ fun _ _ => by positivity
  · rw [sum_image fun i a j b e => sep i a j b fun w => by
      simpa [← mul_sub, abs_of_pos (one_pos.trans_le o)] using Int.abs_sub_lt_one_of_floor_eq_floor (congrFun e w)]
    simp only [size, ← prod_pow, ← prod_inv_distrib, ← inv_pow]
    gcongr with i _ w
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : |(⌊L * p i w⌋ : ℝ)| ≤ |L * p i w| + 1 := by grind [Int.floor_le (L * p i w), Int.lt_floor_add_one (L * p i w)]
    rw [abs_mul, abs_of_pos (one_pos.trans_le o)] at this; linarith
  rw [prod_univ_sum]
  exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.2 fun i m => Fintype.mem_piFinset.2 fun w => mem_image_of_mem _ m) fun _ _ _ => by positivity

variable (F) [IsTotallyReal F]

theorem count_over : ∃ C ≥ 0, ∀ {𝔮 : Ideal (𝓞 F)} (η : MulChar (𝓞 F ⧸ 𝔮) ℂ) (e ξ) (s : Finset (Hecke F)), 𝔮 ≠ ⊥ →
    (∀ ψ ∈ s, ψ.t w₀ = 0 ∧ Over η ψ.t e ψ) → ∑ ψ ∈ s, (size (ψ.t - ξ) ^ 2)⁻¹ ≤ C := by
  obtain ⟨L, o, gap⟩ := exists_gap F
  obtain ⟨C, p, le⟩ := sum_separated (InfinitePlace F) o
  refine ⟨classNumber F * C, by positivity, fun η e ξ s n h => ?_⟩
  have mem : ∀ t ∈ s.image (·.t), t ∈ dual (onUnits n η e) := forall_mem_image.2 fun ψ m => mem_dual_onUnits.2 ⟨(h ψ m).1, (h ψ m).2.fits⟩
  grw [sum_comp (fun t => (size (t - ξ) ^ 2)⁻¹) fun ψ : Hecke F => ψ.t,
    ← le (s.image (·.t)) (· - ξ) fun t a u b near => gap _ t (mem t a) u (mem u b) (by simpa using near), mul_sum]
  simp only [nsmul_eq_mul]; gcongr with t m
  obtain ⟨f, mem, card, -⟩ := (mem_dual_onUnits.1 (mem t m)).2.exists_finset n
  exact card ▸ card_le_card fun ψ m => (mem ψ).2 ((mem_filter.1 m).2 ▸ (h ψ (mem_filter.1 m).1).2)

theorem count_near (E : Finset (InfinitePlace F → ℤ)) : ∃ C ≥ (0 : ℝ), ∀ ξ (𝔮 : Ideal (𝓞 F)) (s : Finset (Hecke F)),
    (∀ ψ ∈ s, (ψ.t w₀ = 0 ∧ ψ.n ∈ E) ∧ ψ.𝔪 = 𝔮) → ∑ ψ ∈ s, (size (ψ.t - ξ) ^ 2)⁻¹ ≤ C * totient 𝔮 := by
  obtain ⟨C, p, le⟩ := count_over F
  refine ⟨#E * C, by positivity, fun ξ 𝔮 s h => ?_⟩
  obtain rfl | ⟨ψ, m⟩ := s.eq_empty_or_nonempty
  · rw [sum_empty]; positivity
  have n : 𝔮 ≠ ⊥ := (h ψ m).2 ▸ ψ.ne_bot
  have := Ideal.finiteQuotientOfFreeOfNeBot 𝔮 n
  have := Fintype.ofFinite (MulChar (𝓞 F ⧸ 𝔮) ℂ)
  choose! η ov using fun ψ m => exists_over (h ψ m).2
  grw [← sum_fiberwise_of_maps_to (g := fun ψ => (η ψ, ψ.n)) (t := univ ×ˢ E) fun ψ m => by simpa using (h ψ m).1.2,
    sum_le_card_nsmul _ _ C fun x _ => le x.1 x.2 ξ _ n fun ψ i => by obtain ⟨m, rfl⟩ := mem_filter.1 i; exact ⟨(h ψ m).1.1, ov ψ m⟩]
  rw [card_product, card_univ, ← Nat.card_eq_fintype_card, MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity, ← totient]
  simp; linarith

end Poisson

open Poisson

variable (F) [IsTotallyReal F]

variable {F} in
theorem integrable_archSize (ψ : Hecke F) : Integrable fun t => (archSize ψ t ^ 2)⁻¹ := by
  refine (integrable_inv_one_add_sq.comp_sub_left (ψ.t w₀)).mono' (Measurable.aestronglyMeasurable (by fun_prop)) (.of_forall fun τ => ?_)
  grw [Real.norm_of_nonneg (by positivity), archSize_eq_size, ← le_size _ w₀]
  gcongr ?_⁻¹
  simp [add_sq]; linarith [abs_nonneg (ψ.t w₀ - τ)]

theorem count_parities (E : Finset (InfinitePlace F → ℤ)) : ∃ C : ℝ, ∀ (𝔮 : Ideal (𝓞 F)) (s : Finset (Hecke F)),
    (∀ ψ ∈ s, (ψ.t w₀ = 0 ∧ ψ.n ∈ E) ∧ ψ.𝔪 = 𝔮) → ∑ ψ ∈ s, ∫ t, (archSize ψ t ^ 2)⁻¹ ≤ C * totient 𝔮 := by
  obtain ⟨C, p, le⟩ := count_near F E
  refine ⟨(∫ t : ℝ, 4 * (1 + t ^ 2)⁻¹) * C, fun 𝔮 s h => ?_⟩
  rw [← integral_finsetSum _ fun ψ _ => integrable_archSize ψ, mul_assoc, ← integral_mul_const]
  refine integral_mono_of_nonneg (.of_forall fun _ => by positivity) ((integrable_inv_one_add_sq.const_mul _).mul_const _) (.of_forall fun t => ?_)
  beta_reduce
  grw [← le (Function.update (fun _ => t) w₀ 0) 𝔮 s h, mul_sum]
  gcongr with ψ m
  have : archSize ψ t = (2 + |t|) / 2 * size (ψ.t - Function.update (fun _ => t) w₀ 0) := by
    simp only [archSize_eq_size, size, ← mul_prod_erase _ _ (mem_univ w₀), ← mul_assoc]
    exact congr_arg₂ _ (by simp [(h ψ m).1.1]) (prod_congr rfl (by simp +contextual))
  rw [this, mul_pow, mul_inv]
  gcongr ?_ * _
  field_simp; linarith [sq_abs t, abs_nonneg t]

theorem count : ∃ C : ℝ, ∀ (𝔮 : Ideal (𝓞 F)) (s : Finset (Hecke F)), (∀ ψ ∈ s, Normal ψ ∧ ψ.𝔪 = 𝔮) →
    ∑ ψ ∈ s, ∫ t, (archSize ψ t ^ 2)⁻¹ ≤ C * totient 𝔮 := (count_parities F (Fintype.piFinset fun _ => {0, 1})).imp fun _ le 𝔮 s h =>
  le 𝔮 s fun ψ m => (h ψ m).imp_left fun n => ⟨n.1, by simpa using n.2⟩

theorem count_zero : ∃ C : ℝ, ∀ (𝔮 : Ideal (𝓞 F)) (s : Finset (Hecke F)), (∀ ψ ∈ s, Normal ψ ∧ ψ.𝔪 = 𝔮) →
    ∑ ψ ∈ s, (archSize ψ 0 ^ 2)⁻¹ ≤ C * totient 𝔮 := (count_near F (Fintype.piFinset fun _ => {0, 1})).imp fun _ le 𝔮 s h => by
  simpa only [archSize_eq_size] using le.2 (fun _ => 0) 𝔮 s fun ψ m => (h ψ m).imp_left fun n => ⟨n.1, by simpa using n.2⟩

end SteinbergRankThree.Analysis.Sieve

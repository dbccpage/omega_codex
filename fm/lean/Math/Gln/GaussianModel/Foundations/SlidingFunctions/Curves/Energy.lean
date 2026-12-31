import Gln.GaussianModel.Foundations.SlidingFunctions.Curves.Defs
import Gln.GaussianModel.Foundations.Zeros.Margin.PositiveTrace
import Gln.GaussianModel.Foundations.Zeros.TameProfiles
import Gln.GaussianModel.Foundations.Motives.Reductions.Curve

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Curves
open Filter Topology MeasureTheory Set Rules
open Zeros (Energy Spectrum normSq)
open scoped ENNReal
variable {Z : Flow} (𝓔 : Energy Z) {S : Spectrum Z} {A B ψ : Z → ℝ}

open Classical in
def energy (A : Z → ℝ) : ℝ≥0∞ := if 𝓔.Fin A then .ofReal (𝓔.E A) else ∞

variable {𝓔}

theorem energy_eq (h : 𝓔.Fin A) : energy 𝓔 A = .ofReal (𝓔.E A) := ite_eq_left h
theorem energy_ne_top : energy 𝓔 A ≠ ∞ ↔ 𝓔.Fin A := by simp [energy]
theorem isOpen_of_fin (h : 𝓔.Fin A) : IsOpenProfile A := let ⟨a, b, c, d⟩ := 𝓔.profile h; ⟨a, b, c, d⟩
theorem toZeros : IsOpenProfile A → Zeros.IsOpenProfile A := fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩

theorem sum_inf_le {ι : Type} [Fintype ι] {β : ι → Z → ℝ} {K : ℝ} (f : 𝓔.Fin ψ) (b : IsProfile B) (l : ψ ≤ B) (n : 0 ≤ K)
    (h : ∀ i, 𝓔.Fin (β i) ∧ 𝓔.E (β i) ≤ K * comass (β i)) (le : ∀ i, β i ≤ B) (d : ∀ z i j, β i z ≠ 0 → β j z ≠ 0 → i = j) :
    ∑ i, 𝓔.E (ψ ⊓ β i) ≤ 𝓔.E ψ + (K + mass B) * comass B := by
  have pr {φ} (h : 𝓔.Fin φ) := (isOpen_of_fin h).profile
  have mono {φ ψ : Z → ℝ} (a : IsProfile φ) (b : IsProfile ψ) (l : φ ≤ ψ) : mass φ * comass φ ≤ mass ψ * comass ψ :=
    mul_le_mul (mass_mono a b l) (comass_mono a b l) (comass_nonneg a) (mass_nonneg b)
  have key (s : Finset ι) : ∃ φ, 𝓔.Fin φ ∧ φ ≤ B ∧ (∀ i ∉ s, φ ⊓ β i = ψ ⊓ β i) ∧
      𝓔.E φ - mass φ * comass φ + ∑ i ∈ s, 𝓔.E (ψ ⊓ β i) ≤ 𝓔.E ψ + K * comass (∑ i ∈ s, β i) := by
    induction s using Finset.cons_induction with
    | empty => exact ⟨ψ, f, l, by simp, by simpa using mul_nonneg (mass_nonneg (pr f)) (comass_nonneg (pr f))⟩
    | cons i s new ih =>
      obtain ⟨φ, a, l, same, ih⟩ := ih
      obtain ⟨sup, inf, (k : _ - mass _ * comass _ + (_ - mass _ * comass _) ≤ _ - mass _ * comass _ + (_ - mass _ * comass _))⟩ := 𝓔.lattice a (h i).1
      refine ⟨_, sup, sup_le l (le i), fun j m => ?_, ?_⟩
      · rw [Finset.mem_cons, not_or] at m
        rw [← same j m.2]; ext z
        have := d z j i; have := (pr a).nonneg z; simp only [Pi.inf_apply, Pi.sup_apply]; grind
      rw [Finset.sum_cons, Finset.sum_cons, comass_add (pr (h i).1) (.sum fun i _ => pr (h i).1), ← same i new]
      linarith [mono (pr inf) (pr (h i).1) inf_le_right, (h i).2]
  obtain ⟨φ, a, l, -, k⟩ := key .univ
  have := comass_mono (.sum (s := .univ) fun i _ => pr (h i).1) b fun z => by
    rw [Finset.sum_apply]
    by_cases! e : ∀ i, β i z = 0
    · simpa [e] using b.nonneg z
    exact e.elim fun i e => (Fintype.sum_eq_single i fun j => not_imp_comm.1 (d z j i · e)).trans_le (le i z)
  linarith [mono (pr a) b l, 𝓔.nonneg a, mul_le_mul_of_nonneg_left this n]

theorem tsum_lintegral_le {ι X : Type*} [MeasurableSpace X] (μ : Measure X) (f : ι → X → ℝ≥0∞) : ∑' i, ∫⁻ x, f i x ∂μ ≤ ∫⁻ x, ∑' i, f i x ∂μ :=
  ENNReal.summable.tsum_le_of_sum_le fun s => le_trans (by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons i s n ih => simp only [Finset.sum_cons]; grw [ih, le_lintegral_add]) (lintegral_mono fun x => ENNReal.sum_le_tsum s)

variable (G : S.Gives 𝓔)
include G

theorem two_mul_energy (o : IsOpenProfile A) : 2 * energy 𝓔 A = ∑' π : (Z → ℂ) × ℝ, ENNReal.ofReal (S.m π.1 π.2 * normSq π.1 π.2 A) := by
  have n π : 0 ≤ S.terms (normSq · · A) π := by simpa [Spectrum.terms] using S.terms_mono (fun χ i t => Zeros.Irr.normSq_nonneg i t (toZeros o).isBdd) π
  by_cases f : 𝓔.Fin A
  · rw [← ENNReal.ofReal_tsum_of_nonneg (by exact n) (G.hasSum f).summable, (G.hasSum f).tsum_eq, energy_eq f]; simp
  rw [energy, ite_eq_right f, ENNReal.mul_top two_ne_zero]
  exact by_contra fun h => f (G.fin (toZeros o) ((ENNReal.summable_toReal (Ne.symm h)).congr fun π => ENNReal.toReal_ofReal (n π)))

theorem fin_of_add (o : IsOpenProfile A) (b : 𝓔.Fin B) (s : 𝓔.Fin (A + B)) : 𝓔.Fin A :=
  G.fin (toZeros o) <| (((G.hasSum s).summable.add (G.hasSum b).summable).mul_left 2).of_norm_bounded fun π =>
    (S.norm_terms_le (f := (normSq · · A)) (g := fun χ t => 2 * (normSq χ t (A + B) + normSq χ t B)) (fun χ i t => by
      have b := (𝓔.profile b).isBdd; have s := (𝓔.profile s).isBdd
      have n := Zeros.Irr.normSq_nonneg i t (toZeros o).isBdd
      have := (pow_le_pow_left₀ (Real.sqrt_nonneg _) (Zeros.Irr.sqrt_normSq_add_le i t s b.neg) 2).trans add_sq_le
      simpa [abs_of_nonneg n, n, Zeros.Irr.normSq_nonneg i t s, Zeros.Irr.normSq_nonneg i t b] using this) π).trans_eq (by rw [Spectrum.terms]; ring)

open scoped Matrix.Norms.Frobenius in
theorem energy_mean_le {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {f : X → Z → ℝ} (o : IsOpenProfile A) (b : IsOpenProfile B)
    (m : Measurable f.uncurry) (h : ∀ᵐ x ∂μ, IsOpenProfile (f x) ∧ f x ≤ B) (e : ∀ z, A z = ∫ x, f x z ∂μ) : energy 𝓔 A ≤ ∫⁻ x, energy 𝓔 (f x) ∂μ := by
  rw [← ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, two_mul_energy G o,
    lintegral_congr_ae (h.mono fun _ h => two_mul_energy G h.1)]
  refine le_trans (ENNReal.tsum_le_tsum fun ⟨χ, t⟩ => ?_) (tsum_lintegral_le ..)
  by_cases z : S.m χ t = 0; · simp [z]
  obtain ⟨σ, -, rfl⟩ := S.irr z
  simp only [ENNReal.ofReal_mul (S.zero_le_m ..), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  gcongr 1
  obtain ⟨E, _, _, _, k, c, sq⟩ : ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : CompleteSpace E) (k : Z → E), Continuous k ∧
      ∀ {A}, IsOpenProfile A → ENNReal.ofReal (normSq σ.char t A) = ‖∫ z, A z • k z‖ₑ ^ 2 :=
    ⟨Matrix σ.ι σ.ι ℂ, inferInstance, inferInstance, inferInstance, fun z => Complex.exp ((1 / 2 + t * Complex.I) * Z.pos z) • σ.hom z, by have := σ.continuous; fun_prop,
      fun o => by rw [σ.normSq_eq t (toZeros o).isBdd, σ.hat_eq_integral _ (toZeros o).isBdd, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]⟩
  have i : Integrable (Function.uncurry fun x z => f x z • k z) (μ.prod volume) :=
    ((b.profile.integrable_mul c.norm).comp_snd μ).mono' (m.aestronglyMeasurable.smul c.aestronglyMeasurable.comp_snd)
      ((Measure.quasiMeasurePreserving_fst.ae h).mono fun x h => by
        rw [Function.uncurry, norm_smul, Real.norm_of_nonneg (h.1.nonneg _), mul_comm]; gcongr; exact h.2 _)
  rw [sq o, lintegral_congr_ae (h.mono fun _ h => sq h.1)]
  simp only [e, ← integral_smul_const, ← integral_integral_swap i]
  have := eLpNorm'_le_eLpNorm'_of_exponent_le one_pos one_le_two μ i.integral_prod_left.1
  grw [enorm_integral_le_lintegral_enorm]
  simpa [eLpNorm', ENNReal.le_rpow_inv_iff] using this

end GaussianFoundations.SlidingFunctions.Curves

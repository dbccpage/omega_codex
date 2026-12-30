import Gln.GaussianModel.Foundations.Zeros.HarmonicAnalysis.TestFunctions
import Gln.GaussianModel.Foundations.Zeros.ThetaDivisor.Defs

noncomputable section
namespace GaussianFoundations.Zeros.Spectrum
open MeasureTheory Filter Topology
open Complex (I)
open scoped Matrix.Norms.Frobenius
variable {Z : Flow} (S : Spectrum Z) {A B : Z → ℝ} {f g : (Z → ℂ) → ℝ → ℝ}

theorem zero_le_m (χ t) : 0 ≤ S.m χ t := (eq_or_ne (S.m χ t) 0).elim Eq.ge fun h => zero_le_one.trans (S.one_le h)

def terms (f : (Z → ℂ) → ℝ → ℝ) (π : (Z → ℂ) × ℝ) : ℝ := S.m π.1 π.2 * f π.1 π.2

theorem terms_mono (h : ∀ χ ∈ Irr Z, ∀ t, f χ t ≤ g χ t) : S.terms f ≤ S.terms g := fun π => by
  by_cases e : S.m π.1 π.2 = 0
  · simp [terms, e]
  exact mul_le_mul_of_nonneg_left (h _ (S.irr e) _) (S.zero_le_m ..)

theorem terms_congr (h : ∀ χ ∈ Irr Z, ∀ t, f χ t = g χ t) : S.terms f = S.terms g :=
  le_antisymm (S.terms_mono fun χ m t => (h χ m t).le) (S.terms_mono fun χ m t => (h χ m t).ge)

theorem norm_terms_le (h : ∀ χ ∈ Irr Z, ∀ t, |f χ t| ≤ g χ t) (π) : ‖S.terms f π‖ ≤ S.terms g π :=
  le_of_eq_of_le (by simp [terms, abs_of_nonneg, zero_le_m]) (S.terms_mono h π)

structure Dominated {α : Type*} (f : α → (Z → ℂ) → ℝ → ℝ) : Prop where
  finite : ∃ F : Finset (Z → ℂ), ∀ σ : URep Z, σ.Irreducible → σ.char ∉ F → ∀ n t, f n σ.char t = 0
  decay (σ : URep Z) : ∃ C, ∀ n t, (1 + t ^ 2) * |f n σ.char t| ≤ C

section
variable {α : Type*} {f : α → (Z → ℂ) → ℝ → ℝ} (d : Dominated f)
include d

theorem exists_summable_bound : ∃ b, Summable b ∧ ∀ n π, ‖S.terms (f n) π‖ ≤ b π := by
  classical
  obtain ⟨F, h⟩ := d.finite
  choose! C k using show ∀ χ ∈ Irr Z, ∃ C, ∀ n t, (1 + t ^ 2) * |f n χ t| ≤ C from Set.forall_mem_image.2 fun σ _ => d.decay σ
  refine ⟨S.terms fun χ t => ∑ ψ ∈ F, if χ = ψ then C ψ / (1 + t ^ 2) else 0, ?_, fun n => S.norm_terms_le fun χ m t => ?_⟩
  · unfold terms
    simp only [Finset.mul_sum]
    refine summable_sum fun ψ _ => ((Prod.mk_right_injective ψ).summable_iff (by simp +contextual [eq_comm])).1 ?_
    exact ((S.summable ψ).mul_left (C ψ)).congr fun t => by simp; ring
  rw [Finset.sum_ite_eq]
  split_ifs with e
  · exact (le_div_iff₀' (by positivity)).2 (k χ m n t)
  · obtain ⟨σ, i, rfl⟩ := m; simp [h σ i e]

theorem summable_terms (n) : Summable (S.terms (f n)) :=
  have ⟨_, s, h⟩ := S.exists_summable_bound d
  s.of_norm_bounded (h n)

theorem tendsto_terms {F : Filter α} (h : ∀ χ t, S.m χ t ≠ 0 → Tendsto (f · χ t) F (𝓝 (g χ t))) :
    Tendsto (fun n => ∑' π, S.terms (f n) π) F (𝓝 (∑' π, S.terms g π)) := by
  obtain ⟨_, s, k⟩ := S.exists_summable_bound d
  refine tendsto_tsum_of_dominated_convergence s (fun π => ?_) (.of_forall k)
  by_cases e : S.m π.1 π.2 = 0
  · simp [terms, e, tendsto_const_nhds]
  exact (h _ _ e).const_mul _

end

theorem τ_eq (A) : S.τ A = (∑' π, S.terms (fun χ t => (trace χ t A).re) π) / 2 := rfl
theorem traceSq_eq (A) : traceSq S.τ A = (∑' π, S.terms (normSq · · A) π) / 2 := rfl

theorem exists_bound_shift (a : A ∈ flowTestFunctions Z) :
    ∃ b, Summable b ∧ ∀ z π, ‖S.terms (fun χ t => (trace χ t (shift z A)).re) π‖ ≤ b π * Real.exp (2⁻¹ * Z.pos z) := by
  have b := flowTestFunctions.isBdd a
  refine (S.exists_summable_bound (f := fun z χ t => (trace χ t (shift z A)).re / Real.exp (2⁻¹ * Z.pos z)) ⟨?_, fun σ => ?_⟩).imp
    fun _ h => ⟨h.1, fun z π => by simpa [terms, ← mul_div_assoc, div_le_iff₀ (Real.exp_pos _)] using h.2 z π⟩
  · exact (flowTestFunctions.finite a).imp fun F h σ i n z t => by simp [σ.trace_eq t (b.shift z), σ.hat_shift _ b, h σ i n]
  obtain ⟨C, h⟩ := flowTestFunctions.hat_decay a σ 1
  refine ⟨C * ‖(1 : Matrix σ.ι σ.ι ℂ)‖, fun z t => ?_⟩
  grw [abs_div, Complex.abs_re_le_norm, σ.trace_eq t (b.shift z), σ.hat_shift _ b, Matrix.trace_smul, norm_smul, norm_trace_mul_le,
    ← h t, ← σ.norm_hom_mul z 1]
  simp [Complex.norm_exp, mul_assoc]

theorem hasSum_τ (a : A ∈ flowTestFunctions Z) : HasSum (S.terms (fun χ t => (trace χ t A).re)) (2 * S.τ A) := by
  obtain ⟨b, s, h⟩ := S.exists_bound_shift a
  rw [τ_eq, mul_div_cancel₀ _ two_ne_zero]
  exact (s.of_norm_bounded fun π => by simpa using h 1 π).hasSum

theorem hasSum_traceSq (a : A ∈ flowTestFunctions Z) : HasSum (S.terms (normSq · · A)) (2 * traceSq S.τ A) := S.hasSum_τ (flowTestFunctions.conv (flowTestFunctions.transpose a) a)

private theorem trace_shift {χ} (m : χ ∈ Irr Z) (t) (a : IsBdd A) (b : IsBdd B) :
    (Continuous fun z => (trace χ t (shift z A)).re) ∧ ∫ z, (trace χ t (shift z A)).re * B z = (trace χ t (conv A B)).re := by
  obtain ⟨σ, -, rfl⟩ := m
  simp only [σ.trace_eq t (a.shift _), σ.hat_shift _ a, σ.trace_eq t (a.conv b), σ.hat_conv _ a b]
  generalize σ.hat _ A = M
  refine ⟨by fun_prop, ?_⟩
  let L : Matrix σ.ι σ.ι ℂ →L[ℝ] ℝ := ⟨⟨⟨fun N => (M * N).trace.re, by simp [mul_add]⟩, by simp⟩, by dsimp; fun_prop⟩
  rw [σ.hat_eq_integral _ b]
  refine .trans (integral_congr_ae (.of_forall fun z => ?_)) (L.integral_comp_comm (b.integrable_smul (by fun_prop)))
  change _ = (M * _).trace.re
  simp only [mul_smul_comm, Matrix.trace_smul, Complex.smul_re, smul_eq_mul, mul_comm]

private theorem terms_shift (π) (a : IsBdd A) (b : IsBdd B) : (Continuous fun z => S.terms (fun χ t => (trace χ t (shift z A)).re) π) ∧
    ∫ z, S.terms (fun χ t => (trace χ t (shift z A)).re) π * B z = S.terms (fun χ t => (trace χ t (conv A B)).re) π := by
  by_cases e : S.m π.1 π.2 = 0
  · simp [terms, e, continuous_const]
  obtain ⟨c, h⟩ := trace_shift (S.irr e) π.2 a b
  exact ⟨c.const_mul _, by simp only [terms, mul_assoc, integral_const_mul, h]⟩

theorem isTrace : IsTrace S.τ where
  add {A B} a b := by
    have := ((S.hasSum_τ a).add (S.hasSum_τ b)).tsum_eq
    rw [τ_eq, S.terms_congr fun χ m t => congrArg Complex.re (Irr.trace_add m t (flowTestFunctions.isBdd a) (flowTestFunctions.isBdd b))]
    simp only [terms, Complex.add_re, mul_add] at this ⊢
    linarith
  smul t _ := by simp [τ, mul_left_comm _ t, tsum_mul_left, mul_div_assoc]
  comm a b := by rw [τ_eq, S.terms_congr fun χ m t => congrArg Complex.re (Irr.trace_conv_comm m t (flowTestFunctions.isBdd a) (flowTestFunctions.isBdd b)), τ_eq]
  transpose a := by rw [τ_eq, S.terms_congr fun χ m t => congrArg Complex.re (Irr.trace_transpose m t (flowTestFunctions.isBdd a))]; rfl
  nonneg {A} a := by
    simpa using (S.hasSum_traceSq a).nonneg fun π =>
      (mul_zero _).ge.trans (S.terms_mono (fun χ m t => Irr.normSq_nonneg m t (flowTestFunctions.isBdd a)) π)
  bounded {B} b := ⟨halfMass B ^ 2, fun A a => by
    linarith [hasSum_le (fun π => (S.terms_mono (fun χ m t => Irr.normSq_conv_le_right m t (flowTestFunctions.isBdd b) (flowTestFunctions.isBdd a)) π).trans_eq
      (mul_left_comm ..)) (S.hasSum_traceSq (flowTestFunctions.conv b a)) ((S.hasSum_traceSq a).mul_left (halfMass B ^ 2))]⟩
  continuous {A} a := continuous_iff_continuousAt.2 fun z => by
    obtain ⟨b, s, h⟩ := S.exists_bound_shift a
    refine (tendsto_tsum_of_dominated_convergence (s.abs.mul_right (Real.exp (2⁻¹ * (Z.pos z + 1))))
      (fun π => (terms_shift S π (flowTestFunctions.isBdd a) .zero).1.tendsto z) ?_).div_const 2
    filter_upwards [(Z.continuous_pos.tendsto z).eventually_le_const (lt_add_one _)] with y l π
    grw [h, le_abs_self (b π), l]
  integral {A B} a b := by
    obtain ⟨c, s, h⟩ := S.exists_bound_shift a
    have k (π) := terms_shift S π (flowTestFunctions.isBdd a) (flowTestFunctions.isBdd b)
    have := s.countable_support.to_subtype
    have zero (π) (e : c π = 0) (z) : S.terms (fun χ t => (trace χ t (shift z A)).re) π = 0 := by simpa [e] using h z π
    have := hasSum_integral_of_dominated_convergence (μ := volume) (F := fun (π : c.support) z => S.terms (fun χ t => (trace χ t (shift z A)).re) π * B z)
      (fun π z => c π * Real.exp (2⁻¹ * Z.pos z) * |B z|) (fun π => ((k π).1.mul (flowTestFunctions.continuous b)).aestronglyMeasurable)
      (fun π => .of_forall fun z => norm_mul_le_of_le (h z π) le_rfl) (.of_forall fun z => ((s.subtype _).mul_right _).mul_right _)
      (by simp only [tsum_mul_right]; exact ((flowTestFunctions.isBdd b).abs.continuous_mul (by fun_prop)).integrable)
      (.of_forall fun z => ((hasSum_subtype_iff_of_support_subset fun π => mt (zero π · z)).2 (S.hasSum_τ (flowTestFunctions.shift a z))).mul_right (B z))
    simp only [(k _).2, mul_assoc, integral_const_mul] at this
    exact mul_left_cancel₀ two_ne_zero (this.unique ((hasSum_subtype_iff_of_support_subset fun π => mt fun e => by
      simp [← (k π).2, zero π e]).2 (S.hasSum_τ (flowTestFunctions.conv a b))))

variable {S} {𝓔 : Energy Z}

theorem Gives.of_test (G : S.Gives 𝓔) (a : A ∈ flowTestFunctions Z) (p : 0 ≤ A) : 𝓔.Fin A ∧ 𝓔.E A = traceSq S.τ A :=
  have h := G.fin (flowTestFunctions.isOpenProfile a p) (S.hasSum_traceSq a).summable
  ⟨h, mul_left_cancel₀ two_ne_zero ((G.hasSum h).unique (S.hasSum_traceSq a))⟩

end GaussianFoundations.Zeros.Spectrum

import Gln.GaussianModel.RationalPoints.Duality.BesselInequality

noncomputable section
namespace GaussianFoundations.Points.UnitaryFlowRepresentation.Cup
open Zeros ComplexConjugate Submodule Set
open scoped InnerProductSpace
variable {Z : Flow} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {R : UnitaryFlowRepresentation Z H} {S : Spectrum Z}
  {ι : Type} [Fintype ι] {ω : H →ₗ[ℂ] H →ₗ[ℂ] ℂ} {ε t : ℝ} {σ : URep Z} {k : ℕ} (h : R.Cup S ω ε)
include h

theorem bessel : R.Bessel S := h.hodge.bessel ⟨univ, by simp, fun _ u _ => ⟨u, fun _ _ _ => rfl⟩⟩

variable (i : σ.Irreducible)
include i

theorem index {u : ι → H} (f : R.Family σ t k u) (c : ℝ) :
    2 * c * k * σ.dim ≤ weight σ t * (S.m σ.char t * σ.dim) / 2 + c ^ 2 * (k * σ.dim + ε * ∑ j, ∑ l, ‖ω (u j) (u l)‖ ^ 2) :=
  peak S i t fun ψ m p => by
    classical
    have := h.hodge.nonneg u u (fun j l => if j = l then c else 0) m p
    simp only [id, apply_ite (starRingEnd ℂ), map_zero, ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Finset.sum_ite_irrel, Finset.sum_const_zero, Complex.conj_ofReal] at this
    simp only [orthonormal_iff_ite.1 f.1, mul_assoc, Complex.conj_mul', ← Complex.ofReal_pow, ← Finset.mul_sum, Complex.re_ofReal_mul,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_one] at this
    simp only [Complex.re_sum, Complex.ofReal_re, f.trace_op (flowTestFunctions.isBdd m), Finset.sum_const, Complex.re_nsmul,
      Finset.card_univ] at this
    rw [nsmul_eq_mul, f.card] at this
    linarith

theorem eq_zero (n : ¬ (star σ.char = σ.char ∧ t = 0)) {u v} (a : u ∈ R.part σ t) (b : v ∈ R.part σ t) : ω u v = 0 := by
  obtain ⟨J, e, -, comm⟩ := h.exists_star
  have : R.part σ t ≤ (R.part σ.bar (-t)).comap J := part_le.2 fun v m => mem_part (σ := σ.bar) (v := J ∘ v) fun z a => by
    simp [← comm, m z, mix_apply, twist_bar σ]
  exact (e u v).trans ((isOrtho_part i.bar i fun x => n ⟨by simpa using x.1, by linarith [x.2]⟩).inner_eq (this a) b)

theorem mult_le (t) : ∃ k : ℕ, R.mult σ t = k ∧ k ≤ S.m σ.char t := by
  obtain ⟨k, e⟩ := h.bessel.finite i t
  obtain ⟨u, f, m, -⟩ := exists_family i e.ge
  refine ⟨k, e, ?_⟩
  by_cases c : star σ.char = σ.char ∧ t = 0
  · simpa [weight, c] using h.bessel.family_le i f
  have := h.index i f 1
  simp [weight, c, h.eq_zero i c (m _) (m _)] at this
  exact le_of_mul_le_mul_right (by linarith) (Nat.cast_pos.2 i.dim_pos)

theorem quaternions {J : H →ₗ⋆[ℂ] H} (star : ∀ u v, ω u v = ⟪J u, v⟫_ℂ) (le : ∀ u, ‖J u‖ ≤ ‖u‖)
    (m : S.m σ.char t = k) (e : R.mult σ t = k) (e' : R.mult σ.bar (-t) = k) :
    (0 < k → ε = 1) ∧ ∀ u ∈ R.part σ t ⊔ R.part σ.bar (-t), ‖J u‖ = ‖u‖ ∧ J (J u) = -u := by
  obtain ⟨ι, _, n, u, two, f, sp⟩ := exists_family_pair i e e'
  have hn : (n : ℝ) = weight σ t * k := by rify at two; linarith
  have main : n * σ.dim ≤ ε * ∑ j, ∑ l, ‖ω (u j) (u l)‖ ^ 2 := by
    have := h.index i f (1 / 2)
    rw [m, ← mul_assoc, ← hn] at this
    linarith
  have pos : 0 ≤ ∑ j, ∑ l, ‖ω (u j) (u l)‖ ^ 2 := by positivity
  refine ⟨fun p => h.sign.resolve_right fun s => ?_, ?_⟩
  · have := i.dim_pos
    have : (0 : ℝ) < n * σ.dim := by rw [hn, weight]; positivity
    subst s; linarith
  have ge : ∑ _ : ι, 1 ≤ ∑ j, ‖J (u j)‖ ^ 2 := calc
    _ = (n * σ.dim : ℝ) := by simp [f.card]
    _ ≤ ∑ j, ∑ l, ‖ω (u j) (u l)‖ ^ 2 := by rcases h.sign with rfl | rfl <;> linarith
    _ ≤ _ := Finset.sum_le_sum fun j _ => by simpa only [star, norm_inner_symm (J _)] using f.1.sum_inner_products_le (J (u j))
  have le' (j) (_ : j ∈ Finset.univ) : ‖J (u j)‖ ^ 2 ≤ 1 := by simpa [f.1.1 j] using le (u j)
  have one := (Finset.sum_eq_sum_iff_of_le le').1 (ge.antisymm' (Finset.sum_le_sum le'))
  have sq : span ℂ (range u) ≤ LinearMap.ker ((J.comp J : H →ₗ[ℂ] H) + .id) := span_le.2 <| range_subset_iff.2 fun j => by
    have a : (⟪J (J (u j)), u j⟫_ℂ).re = -1 := by
      rw [← star, h.swap, star, Complex.neg_re, ← RCLike.re_to_complex, inner_self_eq_norm_sq, one j (by simp)]
    have b : ‖J (J (u j)) + u j‖ ^ 2 ≤ 0 := by
      rw [norm_add_sq (𝕜 := ℂ), RCLike.re_to_complex, a, f.1.1]
      linarith [one j (by simp), pow_le_pow_left₀ (norm_nonneg _) (le (J (u j))) 2]
    simpa using b
  intro v mem
  have : J (J v) = -v := eq_neg_of_add_eq_zero_left (sq (sp mem))
  exact ⟨(le v).antisymm (by simpa [this] using le (J v)), this⟩

end GaussianFoundations.Points.UnitaryFlowRepresentation.Cup

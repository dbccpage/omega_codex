import Gln.GaussianModel.Foundations.Zeros.HarmonicAnalysis.SchurOrthogonality

noncomputable section
namespace GaussianFoundations.Zeros
open MeasureTheory Set ComplexConjugate Matrix
open scoped Kronecker
variable {Z : Flow}

namespace URep
variable (σ : URep Z)

abbrev sub {κ : Type} [Fintype κ] [DecidableEq κ] (V : Matrix σ.ι κ ℂ) (u : Vᴴ * V = 1) (c : ∀ z, Commute (V * Vᴴ) (σ.hom z)) : URep Z :=
  ⟨κ, ⟨⟨fun z => Vᴴ * σ.hom z * V, by simpa⟩, fun z w => by
    simpa [Matrix.mul_assoc, u] using congr(Vᴴ * σ.hom z * $((c w).eq.symm) * V)⟩,
    (by fun_prop : Continuous fun z => Vᴴ * σ.hom z * V), by simp [star_eq_conjTranspose, conjTranspose_hom, Matrix.mul_assoc], by simpa⟩

private theorem exists_hermitian (e : Nonempty σ.ι) (n : ¬ σ.Irreducible) :
    ∃ (H : Matrix σ.ι σ.ι ℂ) (h : H.IsHermitian), (∀ z, Commute H (σ.hom z)) ∧ ∃ i j, h.eigenvalues i ≠ h.eigenvalues j := by
  contrapose! n
  have key (M) (c : ∀ z, Commute M (σ.hom z)) : ∃ a : ℂ, M + Mᴴ = a • 1 := by
    have h := isHermitian_add_transpose_self M
    have k := n _ h fun z => (c z).add_left (by simpa [← σ.unitary, ← star_eq_conjTranspose] using (c z⁻¹).star_star)
    refine ⟨h.eigenvalues e.some, h.spectral_theorem.trans ?_⟩
    rw [show Matrix.diagonal (RCLike.ofReal ∘ h.eigenvalues) = (h.eigenvalues e.some : ℂ) • (1 : Matrix σ.ι σ.ι ℂ) by
      ext i j; simp [diagonal_apply, one_apply, k i e.some], map_smul, map_one]
  refine ⟨e, fun M c => ?_⟩
  obtain ⟨a, p⟩ := key M c
  obtain ⟨b, q⟩ := key (Complex.I • M) fun z => (c z).smul_left _
  refine ⟨2⁻¹ * (a - Complex.I * b), ?_⟩
  rw [mul_smul, sub_smul, mul_smul, ← p, ← q]; simp [smul_smul]; module

theorem decompose : ∃ (κ : Type) (_ : Fintype κ) (ρ : κ → URep Z) (V : ∀ k, Matrix σ.ι (ρ k).ι ℂ),
    (∀ k, (ρ k).Irreducible ∧ (V k)ᴴ * V k = 1) ∧ ∀ z, σ.hom z = ∑ k, V k * (ρ k).hom z * (V k)ᴴ := by
  classical
  induction d : σ.dim using Nat.strong_induction_on generalizing σ with | _ n ih
  subst d
  rcases isEmpty_or_nonempty σ.ι with e | e
  · exact ⟨Empty, inferInstance, nofun, nofun, nofun, fun _ => Subsingleton.elim ..⟩
  by_cases n : σ.Irreducible
  · exact ⟨Unit, inferInstance, fun _ => σ, fun _ => 1, by simpa, by simp⟩
  obtain ⟨H, h, c, i, j, n⟩ := exists_hermitian σ e n
  let p (x : ℝ) : Bool := x = h.eigenvalues j
  let V (b : Bool) : Matrix σ.ι {a // p (h.eigenvalues a) = b} ℂ := h.eigenvectorUnitary.1.submatrix id Subtype.val
  have u (b) : (V b)ᴴ * V b = 1 := by
    ext x y; exact congr($(h.eigenvectorUnitary.2.1) x y).trans (by simp only [one_apply, Subtype.ext_iff])
  have v (b) : V b * (V b)ᴴ = h.eigenvectorUnitary.1 * diagonal (fun a => if p (h.eigenvalues a) = b then 1 else 0) * star h.eigenvectorUnitary.1 := by
    ext x y
    rw [mul_apply, mul_apply]
    simp only [mul_diagonal, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, ← Finset.sum_filter]
    exact (Finset.sum_subtype _ (by simp) fun a => h.eigenvectorUnitary.1 x a * star h.eigenvectorUnitary.1 a y).symm
  have comm (b z) : Commute (V b * (V b)ᴴ) (σ.hom z) := by
    convert (c z).cfc_real fun x => if p x = b then 1 else 0 using 1
    simp [v, h.cfc_eq, IsHermitian.cfc, Function.comp_def, apply_ite]
  have one : ∑ b, V b * (V b)ᴴ = 1 := by
    have (b : Bool) : ((if b = true then 1 else 0) + if b = false then 1 else 0) = (1 : ℂ) := by cases b <;> simp
    simp [v, ← Matrix.add_mul, ← Matrix.mul_add, this]
  choose κ _ ρ W irr sum using fun b => ih _ (by
    cases b
    exacts [Fintype.card_subtype_lt (x := j) (by simp [p]), Fintype.card_subtype_lt (x := i) (by simpa [p])]) (σ.sub (V b) (u b) (comm b)) rfl
  refine ⟨Σ b, κ b, inferInstance, fun k => ρ k.1 k.2, fun k => V k.1 * W k.1 k.2, fun k => ⟨(irr ..).1, ?_⟩, fun z => ?_⟩
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (V _), u, Matrix.one_mul, (irr ..).2]
  rw [← mul_one (σ.hom z), ← one, Finset.mul_sum, Fintype.sum_sigma]
  congr 1 with b : 1
  trans V b * (V b)ᴴ * σ.hom z * V b * (V b)ᴴ
  · rw [(comm b z).eq]; simp [Matrix.mul_assoc _ _ (V b), u, Matrix.mul_assoc _ (V b)]
  · simpa [Matrix.mul_assoc, Matrix.mul_sum, Matrix.sum_mul] using congr(V b * $(sum b z) * (V b)ᴴ)

theorem char_eq_sum : ∃ (κ : Type) (_ : Fintype κ) (ρ : κ → URep Z), (∀ k, (ρ k).Irreducible) ∧ σ.char = ∑ k, (ρ k).char := by
  obtain ⟨κ, f, ρ, V, h, e⟩ := σ.decompose
  exact ⟨κ, f, ρ, fun k => (h k).1, by ext z; simp [char, e, trace_mul_cycle (V _), (h _).2]⟩

theorem char_mem_closure : σ.char ∈ AddSubmonoid.closure (Irr Z) := by
  obtain ⟨κ, _, ρ, h, e⟩ := σ.char_eq_sum
  exact e ▸ sum_mem fun k _ => AddSubmonoid.subset_closure ⟨_, h k, rfl⟩

end URep

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] (π : Z.ker →ₜ* Matrix ι ι ℂ)

theorem integral_trace_eq_finrank : ∫ g, (π g).trace ∂haar Z = Module.finrank ℂ ↥(⨅ x, LinearMap.ker (π x - 1).toLin') := by
  have i := integrable_entries (map_continuous π)
  rw [← trace_matrixIntegral i, ← Matrix.trace_toLin'_eq]
  refine LinearMap.IsProj.trace ⟨fun v => ?_, fun v h => ?_⟩
  · have this (x) : π x * matrixIntegral₂ (haar Z) π = matrixIntegral₂ (haar Z) π := by
      ext a b; simpa [mul_matrixIntegral i, matrixIntegral_apply] using integral_mul_left_eq_self (μ := haar Z) (π · a b) x
    simp [this]
  have h (x) : π x *ᵥ v = v := by simpa [sub_eq_zero] using (Submodule.mem_iInf _).1 h x
  ext a
  exact congr($(matrixIntegral_mul i (replicateCol Unit v)) a ()).trans (by simp [matrixIntegral_apply, ← replicateCol_mulVec, h])

abbrev URep.ofKer (u : ∀ g, star (π g) * π g = 1) : URep Z :=
  ⟨ι, π.toMonoidHom.comp (toKer Z), π.continuous.comp (continuous_toKer Z),
    fun z => (left_inv_eq_right_inv (u (toKer Z z)) (by simp [← map_mul])).symm, by simp⟩

open scoped ComplexOrder MatrixOrder in
theorem exists_conj_unitary : ∃ (B : (Matrix ι ι ℂ)ˣ) (ρ : Z.ker →ₜ* Matrix ι ι ℂ), (∀ g, star (ρ g) * ρ g = 1) ∧ ∀ g, ρ g = B * π g * B⁻¹.1 := by
  let P := matrixIntegral₂ (haar Z) fun g => star (π g) * π g
  have key {κ : Type} (X : Matrix κ ι ℂ) (Y : Matrix ι κ ℂ) : X * P * Y = matrixIntegral₂ (haar Z) fun g => X * (star (π g) * π g) * Y := by
    rw [mul_matrixIntegral (integrable_entries (by fun_prop)), matrixIntegral_mul (integrable_entries (by fun_prop))]
  have inv (h) : star (π h) * P * π h = P := by
    ext a b
    rw [key]; exact .trans (by simp [matrixIntegral_apply, mul_assoc]) (integral_mul_right_eq_self _ h)
  have pos : P.PosDef := .of_dotProduct_mulVec_pos (by ext a b; simp [P, matrixIntegral_apply, ← integral_conj, mul_apply, mul_comm]) fun v n => by
    have e (M : Matrix ι ι ℂ) : star v ⬝ᵥ M *ᵥ v = (replicateRow Unit (star v) * M * replicateCol Unit v) () () := by rw [Matrix.mul_assoc]; rfl
    have f (M : Matrix ι ι ℂ) : star v ⬝ᵥ (star M * M) *ᵥ v = (∑ a, ‖(M *ᵥ v) a‖ ^ 2 : ℝ) := by
      rw [← mulVec_mulVec, dotProduct_mulVec, star_eq_conjTranspose, ← star_mulVec]; simp [dotProduct, Complex.conj_mul']
    rw [e, key, matrixIntegral_apply]
    simp only [← e, f, integral_complex_ofReal, Complex.zero_lt_real]
    exact Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 1) (by fun_prop) (.of_compactSpace _) (fun _ => by dsimp; positivity)
      (by simpa [Finset.sum_eq_zero_iff_of_nonneg, funext_iff] using n)
  obtain ⟨_, ⟨B, rfl⟩, e⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 pos.isStrictlyPositive
  refine ⟨B, ⟨⟨⟨fun g => B * π g * B⁻¹.1, by simp⟩, by simp [mul_assoc]⟩, by fun_prop⟩, fun g => ?_, fun _ => rfl⟩
  change star (B * π g * B⁻¹.1) * (B * π g * B⁻¹.1) = 1
  trans star (B * B⁻¹.1) * (B * B⁻¹.1)
  · simpa only [e, star_mul, mul_assoc] using congr(star B⁻¹.1 * $(inv g) * B⁻¹.1)
  · simp

theorem exists_unitaryRep_trace_det_eq : ∃ σ : URep Z, σ.dim = Fintype.card ι ∧ (∀ z, σ.char z = (π (toKer Z z)).trace) ∧
    ∀ (c : ℂ) z, (1 - c • σ.hom z).det = (1 - c • π (toKer Z z)).det := by
  obtain ⟨B, ρ, u, e⟩ := exists_conj_unitary π
  refine ⟨.ofKer ρ u, rfl, fun z => (congrArg _ (e _)).trans (trace_units_conj ..), fun c z => ?_⟩
  rw [eq_comm, ← det_units_conj B]; simp [e, mul_sub, sub_mul]

end

theorem URep.integral_char (σ : URep Z) : ∫ g, σ.char g ∂haar Z = Module.finrank ℂ ↥(⨅ g : Z.ker, LinearMap.ker (σ.hom g - 1).toLin') :=
  integral_trace_eq_finrank ⟨σ.hom.comp Z.ker.subtype, σ.continuous.comp continuous_subtype_val⟩

variable (Z) in
def polys : StarSubalgebra ℂ (Z → ℂ) where
  carrier := {f | ∃ (σ : URep Z) (M : _), σ.coeff M = f}
  mul_mem' := by
    rintro _ _ ⟨σ, M, rfl⟩ ⟨ρ, N, rfl⟩
    exact ⟨σ.prod ρ, M ⊗ₖ N, by ext; simp [URep.coeff, ← mul_kronecker_mul, trace_kronecker]⟩
  add_mem' := by
    rintro _ _ ⟨σ, M, rfl⟩ ⟨ρ, N, rfl⟩
    exact ⟨σ.sum ρ, fromBlocks M 0 0 N, by ext; simp [URep.coeff, fromBlocks_multiply, Matrix.trace]⟩
  algebraMap_mem' c := ⟨.one Z, c • 1, by ext; simp [URep.coeff]⟩
  star_mem' := by
    rintro _ ⟨σ, M, rfl⟩
    exact ⟨σ.bar, M.map conj, by ext; simp [URep.coeff, Matrix.trace, mul_apply]⟩

theorem URep.coeff_mem (σ : URep Z) (M) : σ.coeff M ∈ polys Z := ⟨σ, M, rfl⟩
theorem URep.char_mem (σ : URep Z) : σ.char ∈ polys Z := ⟨σ, 1, σ.coeff_one⟩
theorem URep.entry_mem (σ : URep Z) (i j) : (σ.hom · i j) ∈ polys Z := ⟨σ, single j i 1, by ext; simp [coeff, trace_single_mul]⟩

namespace polys
variable {f : Z → ℂ} (h : f ∈ polys Z)
include h

protected theorem continuous : Continuous f := by obtain ⟨σ, M, rfl⟩ := h; fun_prop
theorem real_mul (t z) : f (Z.real t * z) = f z := by obtain ⟨σ, M, rfl⟩ := h; simp [URep.coeff]

theorem bdd : ∃ c, ∀ z, ‖f z‖ ≤ c :=
  (Z.isCompact_ker.exists_bound_of_continuousOn (polys.continuous h).continuousOn).imp fun _ k z => real_mul h _ z ▸ k _ (Z.pos_phase z)

theorem translate (a b : Z) : (fun z => f (a * z * b)) ∈ polys Z := by
  obtain ⟨σ, M, rfl⟩ := h
  exact ⟨σ, σ.hom b * M * σ.hom a, by ext; simp [URep.coeff, mul_assoc, trace_mul_comm (σ.hom b)]⟩

protected theorem inv : (fun z => f z⁻¹) ∈ polys Z := by
  obtain ⟨σ, M, rfl⟩ := h
  exact ⟨σ.bar, Mᵀ, by ext; simpa [URep.coeff, Matrix.trace, mul_apply, σ.inv_apply] using Finset.sum_comm⟩

theorem mem_span : f ∈ Submodule.span ℂ {f : Z → ℂ | ∃ σ : URep Z, σ.Irreducible ∧ ∃ i j, (σ.hom · i j) = f} := by
  obtain ⟨σ, M, rfl⟩ := h
  obtain ⟨κ, _, ρ, V, h, e⟩ := σ.decompose
  have : σ.coeff M = ∑ k, ∑ i, ∑ j, ((V k)ᴴ * M * V k) i j • ((ρ k).hom · j i) := by
    ext z
    simp only [URep.coeff, e, Finset.mul_sum, trace_sum, Finset.sum_apply]
    congr with k
    rw [← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]; rfl
  rw [this]
  exact sum_mem fun k _ => sum_mem fun i _ => sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, (h k).1, _, _, rfl⟩)

end polys
end GaussianFoundations.Zeros

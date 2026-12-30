import Gln.GaussianModel.Foundations.Zeros.HarmonicAnalysis.PeterWeyl
import Gln.GaussianModel.Foundations.Zeros.HarmonicAnalysis.FourierTransform

noncomputable section
namespace GaussianFoundations.Zeros
open MeasureTheory Set ComplexConjugate
open Complex (I)
open scoped ContDiff Matrix.Norms.Frobenius Convolution
variable {Z : Flow} {A B : Z → ℝ} {φ : ℝ → ℝ} {p : Z → ℂ}

theorem tilde_decay (d : ContDiff ℝ ∞ φ) (k : HasCompactSupport φ) (n : ℕ) : ∃ C, ∀ t : ℝ, (1 + t ^ 2) ^ n * ‖tilde φ t‖ ≤ C := by
  have (n : ℕ) : ∃ C, ∀ t : ℝ, ‖(1 / 2 + t * I) ^ n * tilde φ t‖ ≤ C := by
    induction n generalizing φ with
    | zero =>
      refine ⟨∫ ξ, |φ ξ| * Real.exp (2⁻¹ * ξ), fun t => ?_⟩
      rw [pow_zero, one_mul]; exact (norm_integral_le_integral_norm _).trans (by simp [Complex.norm_exp])
    | succ n ih =>
      obtain ⟨e, d'⟩ := contDiff_infty_iff_deriv.1 d
      refine (ih d' k.deriv).imp fun C h t => le_of_eq_of_le ?_ (h t)
      have i {ψ : ℝ → ℝ} {g : ℝ → ℂ} (d : ContDiff ℝ ∞ ψ) (k : HasCompactSupport ψ) (c : Continuous g) : Integrable fun x => ψ x * g x :=
        ((Complex.continuous_ofReal.comp d.continuous).mul c).integrable_of_hasCompactSupport (k.comp_left Complex.ofReal_zero).mul_right
      unfold tilde
      generalize 1 / 2 + t * I = s
      have := integral_mul_deriv_eq_deriv_mul_of_integrable (fun x _ => (e x).hasDerivAt.ofReal_comp)
        (fun x _ => (hasDerivAt_const_mul s).cexp.comp_ofReal) (i d k (by fun_prop)) (i d' k.deriv (by fun_prop)) (i d k (by fun_prop))
      simp only [← mul_assoc, integral_mul_const] at this
      rw [← neg_eq_iff_eq_neg.2 this]; simp; ring
  obtain ⟨C, h⟩ := this (2 * n)
  refine ⟨4 ^ n * C, fun t => ?_⟩
  grw [← h t, norm_mul, norm_pow, pow_mul, ← mul_assoc, ← mul_pow]
  gcongr
  simp [Complex.sq_norm, Complex.normSq_apply]; nlinarith

protected theorem polys.re (m : p ∈ polys Z) : (fun z => ((p z).re : ℂ)) ∈ polys Z := by
  convert SMulMemClass.smul_mem (2⁻¹ : ℂ) (add_mem m (star_mem m)) using 1
  ext; simp [-smul_add, Complex.add_conj]

theorem polys.finite (m : p ∈ polys Z) : ∃ F : Finset (Z → ℂ), ∀ σ : URep Z, σ.Irreducible → σ.char ∉ F → σ.mean p = 0 := by
  classical
  simp only [← Matrix.ext_iff, URep.mean_apply, Matrix.zero_apply]
  refine And.right (a := Continuous p) ?_
  replace m := polys.mem_span m
  induction m using Submodule.span_induction with
  | mem _ m =>
    obtain ⟨ρ, h, x, y, rfl⟩ := m
    exact ⟨by fun_prop, {ρ.bar.char}, fun σ k n i j => by simpa [mul_comm] using k.schur_ne h.bar (Finset.notMem_singleton.1 n) i j x y⟩
  | zero => exact ⟨continuous_const, by simp⟩
  | smul a q _ h => exact ⟨h.1.const_smul a, h.2.imp fun F h => by simp +contextual [mul_assoc, integral_const_mul, h]⟩
  | add q r _ _ h k =>
    obtain ⟨c, F, h⟩ := h
    obtain ⟨d, G, k⟩ := k
    refine ⟨c.add d, F ∪ G, fun σ irr n i j => ?_⟩
    simp only [Pi.add_apply, add_mul, Finset.notMem_union] at n ⊢
    rw [integral_add (integrable_haar (by fun_prop)) (integrable_haar (by fun_prop)), h σ irr n.1, k σ irr n.2, add_zero]

namespace flowTestFunctions

theorem mem (d : ContDiff ℝ ∞ φ) (k : HasCompactSupport φ) (m : p ∈ polys Z) : (fun z => φ (Z.pos z) * (p z).re) ∈ flowTestFunctions Z := by
  obtain ⟨σ, M, rfl⟩ := m; exact Submodule.subset_span ⟨φ, σ, M, d, k, rfl⟩

theorem comp_pos (d : ContDiff ℝ ∞ φ) (k : HasCompactSupport φ) : (fun z => φ (Z.pos z)) ∈ flowTestFunctions Z := by simpa using mem d k (one_mem (polys Z))

theorem re_mem {φ : ℝ → ℂ} (d : ContDiff ℝ ∞ φ) (k : HasCompactSupport φ) (m : p ∈ polys Z) : (fun z => (φ (Z.pos z) * p z).re) ∈ flowTestFunctions Z := by
  simpa [Pi.add_def, sub_eq_add_neg] using add_mem (mem (Complex.reCLM.contDiff.comp d) (k.comp_left rfl) m)
    (mem (Complex.imCLM.contDiff.comp d) (k.comp_left rfl) (SMulMemClass.smul_mem I m))

@[elab_as_elim] protected theorem induction {P : ∀ A, A ∈ flowTestFunctions Z → Prop}
    (gen : ∀ φ p d k m, P (fun z => φ (Z.pos z) * (p z).re) (mem (φ := φ) (p := p) d k m))
    (add : ∀ A B a b, P A a → P B b → P (A + B) (add_mem a b)) (a : A ∈ flowTestFunctions Z) : P A a := by
  suffices ∀ c : ℝ, P (c • A) (Submodule.smul_mem _ c a) by simpa using this 1
  induction a using Submodule.span_induction with
  | mem _ m =>
    obtain ⟨φ, σ, M, d, k, rfl⟩ := m
    intro c; simpa [Pi.smul_def, mul_assoc, URep.coeff] using gen (c * φ ·) _ (contDiff_const.mul d) k.mul_left (σ.coeff_mem M)
  | zero => intro c; simpa [← Pi.zero_def] using gen 0 0 contDiff_const .zero (zero_mem _)
  | add A B _ _ h k => intro c; simpa using add _ _ _ _ (h c) (k c)
  | smul t A _ h => intro c; simpa [mul_smul] using h (c * t)

section
variable (a : A ∈ flowTestFunctions Z)
include a

protected theorem continuous : Continuous A := by
  induction a using flowTestFunctions.induction with
  | gen φ p d k m => have := polys.continuous m; have := d.continuous; fun_prop
  | add _ _ _ _ h k => exact h.add k

protected theorem compact : HasCompactSupport A := by
  induction a using flowTestFunctions.induction with
  | gen φ p d k m => exact (hasCompactSupport_comp_pos k).mul_right
  | add _ _ _ _ h k => exact h.add k

theorem isBdd : IsBdd A := .of_continuous (flowTestFunctions.continuous a) (flowTestFunctions.compact a)
theorem isOpenProfile (p : 0 ≤ A) : IsOpenProfile A := .of_continuous (flowTestFunctions.continuous a) (flowTestFunctions.compact a) p

theorem smooth_mul (e : ContDiff ℝ ∞ φ) : (fun z => φ (Z.pos z) * A z) ∈ flowTestFunctions Z := by
  induction a using flowTestFunctions.induction with
  | gen ψ p d k m => simpa [mul_assoc] using mem (e.mul d) k.mul_left m
  | add _ _ _ _ h k => simpa [mul_add, Pi.add_def] using add_mem h k

theorem poly_mul (n : p ∈ polys Z) : (fun z => (p z).re * A z) ∈ flowTestFunctions Z := by
  induction a using flowTestFunctions.induction with
  | gen φ q d k m =>
    convert mem d k (SMulMemClass.smul_mem (2⁻¹ : ℂ) (mul_mem (add_mem n (star_mem n)) m)) using 2
    simp; ring
  | add _ _ _ _ h k => simpa [mul_add, Pi.add_def] using add_mem h k

protected theorem mul (b : B ∈ flowTestFunctions Z) : A * B ∈ flowTestFunctions Z := by
  induction a using flowTestFunctions.induction with
  | gen φ p d k m => simpa [mul_assoc, Pi.mul_def] using smooth_mul (poly_mul b m) d
  | add _ _ _ _ h k => simpa [add_mul] using add_mem h k

theorem translate (x y : Z) : (fun z => A (x * z * y)) ∈ flowTestFunctions Z := by
  induction a using flowTestFunctions.induction with
  | gen φ p d k m =>
    simpa using mem (φ := fun ξ => φ (Z.pos x + ξ + Z.pos y)) (by fun_prop)
      (k.comp_homeomorph ((Homeomorph.addLeft _).trans (.addRight _))) (polys.translate m x y)
  | add _ _ _ _ h k => exact add_mem h k

protected theorem shift (z : Z) : shift z A ∈ flowTestFunctions Z := by unfold shift; simpa using translate a 1 z⁻¹
protected theorem leftShift_mem_testFunctions (z : Z) : leftShift₂ z A ∈ flowTestFunctions Z := by unfold leftShift₂; simpa using translate a z⁻¹ 1

protected theorem inv : (fun z => A z⁻¹) ∈ flowTestFunctions Z := by
  induction a using flowTestFunctions.induction with
  | gen φ p d k m => simpa using mem (φ := fun ξ => φ (-ξ)) (by fun_prop) (k.comp_homeomorph (.neg ℝ)) (polys.inv m)
  | add _ _ _ _ h k => exact add_mem h k

protected theorem transpose : transpose A ∈ flowTestFunctions Z := by
  unfold transpose; simpa [Real.exp_neg, Flow.exp] using smooth_mul (φ := fun ξ => Real.exp (-ξ)) (flowTestFunctions.inv a) (by fun_prop)

theorem conv_bdd (b : IsBdd B) : conv A B ∈ flowTestFunctions Z := by
  induction a using flowTestFunctions.induction with
  | add _ _ x y h k => rw [add_conv (isBdd x) (isBdd y) b]; exact add_mem h k
  | gen φ p d k m =>
    obtain ⟨σ, M, rfl⟩ := m
    have c := d.continuous
    have int (ξ : ℝ) (i j : σ.ι) : Integrable fun y => B y • φ (ξ - Z.pos y) • (σ.hom y⁻¹ * M) i j :=
      b.integrable_smul ((c.comp (continuous_const.sub Z.continuous_pos)).smul (((σ.continuous.comp continuous_inv).mul_const M).matrix_elem i j))
    have key (i j) : (fun z => ((∫ y, B y • φ (Z.pos z - Z.pos y) • (σ.hom y⁻¹ * M) i j) * σ.hom z j i).re) ∈ flowTestFunctions Z := by
      let f (y : Z) : ℂ := B y • (σ.hom y⁻¹ * M) i j
      let ψ (ξ) := ∫ g, f (Z.real ξ * g) ∂haar Z
      have h : Integrable ψ := (integrable_split.2 (b.integrable_smul (f := fun y => (σ.hom y⁻¹ * M) i j) (.matrix_elem (by fun_prop) ..))).integral_prod_left
      have l : HasCompactSupport ψ := .intro (IsCompact.image b.compact Z.continuous_pos) fun ξ n => by
        simp [ψ, f, fun g : Z.ker => image_eq_zero_of_notMem_tsupport (f := B) (x := Z.real ξ * g) fun m => n ⟨_, m, by simp⟩]
      convert re_mem (k.contDiff_convolution_left (.lsmul ℝ ℝ) d h.locallyIntegrable) (k.convolution _ l) (σ.entry_mem j i) using 4
      rw [integral_split (int ..), convolution_lsmul_swap]
      simp only [ψ, f, ← integral_smul, smul_comm (B _), Z.pos_mul, Z.pos_real, pos_coe_ker, add_zero]
    convert sum_mem (t := .univ) fun (q : σ.ι × σ.ι) _ => key q.1 q.2 using 1
    ext z
    simp only [Finset.sum_apply, ← Complex.re_sum, ← integral_mul_const]
    rw [← integral_finsetSum _ fun _ _ => (int ..).mul_const _, conv]
    refine .trans (integral_congr_ae (.of_forall fun y => ?_)) (integral_re (integrable_finsetSum _ fun _ _ => (int ..).mul_const _))
    simp only [smul_mul_assoc, ← Finset.smul_sum, Fintype.sum_prod_type, ← Matrix.mul_apply]
    rw [URep.coeff, map_mul, ← mul_assoc, Matrix.trace_mul_cycle]
    simp [← sub_eq_add_neg, Matrix.trace, mul_comm]

theorem bdd_conv (b : IsBdd B) : conv B A ∈ flowTestFunctions Z := by
  simpa [transpose_conv] using flowTestFunctions.transpose (conv_bdd (flowTestFunctions.transpose a) b.transpose)

protected theorem conv (b : B ∈ flowTestFunctions Z) : conv A B ∈ flowTestFunctions Z := conv_bdd a (isBdd b)

theorem finite : ∃ F : Finset (Z → ℂ), ∀ σ : URep Z, σ.Irreducible → σ.char ∉ F → ∀ s, σ.hat s A = 0 := by
  classical
  induction a using flowTestFunctions.induction with
  | add _ _ x y h k =>
    obtain ⟨F, h⟩ := h
    obtain ⟨G, k⟩ := k
    exact ⟨F ∪ G, by simp +contextual [URep.hat_add _ _ (isBdd x) (isBdd y), h, k]⟩
  | gen φ p d k m =>
    refine (polys.finite (polys.re m)).imp fun F h σ irr n s => ?_
    rw [σ.hat_pos_mul s φ (by simp [polys.real_mul m]), h σ irr n, smul_zero]

theorem hat_decay (σ : URep Z) (n : ℕ) : ∃ C, ∀ t : ℝ, (1 + t ^ 2) ^ n * ‖σ.hat (1 / 2 + t * I) A‖ ≤ C := by
  induction a using flowTestFunctions.induction with
  | add _ _ x y h k =>
    obtain ⟨C, h⟩ := h
    obtain ⟨D, k⟩ := k
    exact ⟨C + D, fun t => by grw [σ.hat_add _ (isBdd x) (isBdd y), norm_add_le, mul_add, h, k]⟩
  | gen φ p d k m =>
    obtain ⟨C, h⟩ := tilde_decay d k n
    obtain ⟨M, e⟩ : ∃ M, ∀ t : ℝ, σ.hat (1 / 2 + t * I) (fun z => φ (Z.pos z) * (p z).re) = tilde φ t • M :=
      ⟨_, fun t => σ.hat_pos_mul _ φ (by simp [polys.real_mul m])⟩
    exact ⟨C * ‖M‖, fun t => by grw [e, norm_smul, ← mul_assoc, h]⟩

end

theorem dense (c : Continuous A) (k : HasCompactSupport A) {U : Set ℝ} (o : IsOpen U) (sub : tsupport A ⊆ Z.pos ⁻¹' U) {ε : ℝ} (pos : 0 < ε) :
    ∃ B ∈ flowTestFunctions Z, tsupport B ⊆ Z.pos ⁻¹' U ∧ ∀ z, A z ≤ B z ∧ B z ≤ A z + ε := by
  have kA := IsCompact.image k Z.continuous_pos
  obtain ⟨K, kK, i, j⟩ := exists_compact_between kA o (image_subset_iff.2 sub)
  obtain ⟨φ, d, r, s, one⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤) isOpen_interior kA.isClosed i
  have s : tsupport φ ⊆ K := closure_minimal (s.le.trans interior_subset) kK.isClosed
  let S : Subalgebra ℝ C(Z, ℝ) := {
    carrier := {f | ∀ B ∈ flowTestFunctions Z, f * B ∈ flowTestFunctions Z}
    mul_mem' := fun h k B b => by simpa [mul_assoc] using h _ (k B b)
    add_mem' := fun h k B b => by simpa [add_mul] using add_mem (h B b) (k B b)
    algebraMap_mem' := fun t B b => Submodule.smul_mem _ t b }
  have sep : S.SeparatesPoints := fun x y n => by
    by_cases e : Z.pos x = Z.pos y
    swap
    · exact ⟨_, ⟨⟨_, Z.continuous_pos⟩, fun B b => smooth_mul b contDiff_id, rfl⟩, e⟩
    obtain ⟨p, m, n⟩ := polys.separates (g := toKer Z x) (h := toKer Z y) fun h => n ((split Z).symm.injective (Prod.ext e h))
    simp only [coe_toKer, Z.phase_apply, polys.real_mul m] at n
    have m' := SMulMemClass.smul_mem (p x - p y)⁻¹ m
    refine ⟨_, ⟨⟨_, Complex.continuous_re.comp (polys.continuous m')⟩, fun B b => poly_mul b m', rfl⟩, sub_ne_zero.1 ?_⟩
    change ((p x - p y)⁻¹ * p x - (p x - p y)⁻¹ * p y).re ≠ 0
    simp [← mul_sub, sub_ne_zero.2 n]
  obtain ⟨f, m, near⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints sep
    ⟨fun z => A z + ε / 2, by fun_prop⟩ (Z.isCompact_preimage_pos kK) (half_pos pos)
  refine ⟨_, m _ (comp_pos d (kK.of_isClosed_subset isClosed_closure s)),
    tsupport_mul_subset_right.trans ((tsupport_comp_subset_preimage φ Z.continuous_pos).trans (preimage_mono (s.trans j))), fun z => ?_⟩
  have e : A z * φ (Z.pos z) = A z := by
    by_cases h : A z = 0
    · simp [h]
    · rw [(one _).1 ⟨z, subset_tsupport _ h, rfl⟩, mul_one]
  change _ ≤ f z * φ (Z.pos z) ∧ f z * φ (Z.pos z) ≤ _
  by_cases h : φ (Z.pos z) = 0
  · rw [← e]; simp [h, pos.le]
  obtain ⟨l, u⟩ := abs_lt.1 (show |f z - (A z + ε / 2)| < _ from near z (s (subset_tsupport _ h)))
  obtain ⟨x, y⟩ := r ⟨Z.pos z, rfl⟩
  constructor <;> nlinarith

end flowTestFunctions
end GaussianFoundations.Zeros

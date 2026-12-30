import Gln.GaussianModel.SteinbergForms.TrueCovers.Statement.Exponents
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SteinbergForms.Actual.Cayley
open Statement Filter Topology Matrix MeasureTheory ComplexConjugate
open Module (finrank)
open scoped ContDiff Matrix.Norms.Operator

variable {n k : ℕ} {𝕜 : Type} [RCLike 𝕜]

variable (𝕜) in
theorem real_or_complex : (RCLike.I : 𝕜) = 0 ∧ finrank ℝ 𝕜 = 1 ∨ RCLike.im (RCLike.I : 𝕜) = 1 ∧ finrank ℝ 𝕜 = 2 :=
  RCLike.I_eq_zero_or_im_I_eq_one.imp (fun h => ⟨h, (RCLike.realLinearIsometryEquiv h).toLinearEquiv.finrank_eq.trans (Module.finrank_self ℝ)⟩)
    fun h => ⟨h, (RCLike.complexLinearIsometryEquiv h).toLinearEquiv.finrank_eq.trans Complex.finrank_real_complex⟩

def inc : 𝕜 →+* ℂ where
  toFun := RCLike.map 𝕜 ℂ
  map_one' := by simp
  map_mul' _ _ := by apply Complex.ext <;> simp
  map_zero' := map_zero _
  map_add' := map_add _

theorem inc_apply (z : 𝕜) : inc z = RCLike.re z + RCLike.im z * Complex.I := rfl
@[simp] theorem inc_complex (z : ℂ) : inc z = z := Complex.re_add_im z
@[simp] theorem inc_real (x : ℝ) : inc x = x := by simp [inc_apply]
@[simp] theorem norm_inc (z : 𝕜) : ‖inc z‖ = ‖z‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), RCLike.norm_sq_eq_def, RCLike.norm_sq_eq_def]; simp [inc_apply]
@[fun_prop] theorem contDiff_inc {r} : ContDiff ℝ r (inc (𝕜 := 𝕜)) := (RCLike.map 𝕜 ℂ).contDiff

def wirtingerLinearPart (L : 𝕜 → ℂ) : ℂ := (L 1 - Complex.I * L RCLike.I) / finrank ℝ 𝕜

theorem wirtingerLinearPart_comp_mul (L : 𝕜 →ₗ[ℝ] ℂ) (c : 𝕜) : wirtingerLinearPart (fun z => L (c * z)) = inc c * wirtingerLinearPart L := by
  have e (z : 𝕜) : L z = RCLike.re z * L 1 + RCLike.im z * L RCLike.I := by
    simp only [← Complex.real_smul, ← map_smul, ← map_add]; simp [RCLike.real_smul_eq_coe_mul]
  rw [wirtingerLinearPart, wirtingerLinearPart, e (c * 1), e (c * _), inc_apply]
  obtain ⟨h, -⟩ | ⟨h, -⟩ := real_or_complex 𝕜
  · simp [h, RCLike.im_eq_zero h, mul_div_assoc]
  · simp only [mul_one, RCLike.mul_re, RCLike.mul_im, h, RCLike.I_re]; push_cast
    linear_combination (RCLike.im c * L RCLike.I / finrank ℝ 𝕜) * Complex.I_sq

theorem wirtinger_inclusion : wirtingerLinearPart (inc (𝕜 := 𝕜)) = 1 := by obtain ⟨h, d⟩ | ⟨h, d⟩ := real_or_complex 𝕜 <;> simp [wirtingerLinearPart, inc_apply, h, d]

variable {f g γ : Matrix (Fin n) (Fin n) 𝕜 → ℂ} {A y : Matrix (Fin n) (Fin n) 𝕜} {i j : Fin n} {a b : Fin k → Fin n}

theorem entryDeriv_line {L : 𝕜 → ℂ} (h : ∀ z, HasDerivAt (fun t : ℝ => f (A + t • single i j z)) (L z) 0) : entryDeriv i j f A = wirtingerLinearPart L := by
  simp only [entryDeriv, wirtingerLinearPart, (h _).deriv]

theorem entryDeriv_eq {L : _ →L[ℝ] ℂ} (h : HasFDerivAt f L A) : entryDeriv i j f A = wirtingerLinearPart fun z => L (single i j z) :=
  entryDeriv_line fun _ => h.hasLineDerivAt _

theorem eventually_differentiable (h : ContDiffAt ℝ ∞ f A) : ∀ᶠ B in 𝓝 A, DifferentiableAt ℝ f B :=
  ((h.of_le (m := 1) (by simp)).eventually (by simp)).mono fun _ h => h.differentiableAt one_ne_zero

theorem smooth_entryDeriv (h : ContDiffAt ℝ ∞ f A) : ContDiffAt ℝ ∞ (entryDeriv i j f) A :=
  have d (X) := (h.fderiv_right (m := ∞) le_rfl).clm_apply (contDiffAt_const (c := X))
  (((d _).sub (contDiffAt_const.mul (d _))).div_const _).congr_of_eventuallyEq ((eventually_differentiable h).mono fun _ d => entryDeriv_eq d.hasFDerivAt)

theorem entryDeriv_congr (h : f =ᶠ[𝓝 A] g) : entryDeriv i j f =ᶠ[𝓝 A] entryDeriv i j g :=
  h.eventuallyEq_nhds.mono fun _ h => congrArg wirtingerLinearPart (funext fun z : 𝕜 => h.lineDeriv_eq (𝕜 := ℝ) (v := single i j z))

theorem entryDeriv_const_mul (c : ℂ) : entryDeriv i j (fun A => c * f A) = fun A => c * entryDeriv i j f A := by
  ext; simp only [entryDeriv, deriv_const_mul_field]; ring

theorem entryDeriv_mul (p : DifferentiableAt ℝ f A) (q : DifferentiableAt ℝ g A) :
    entryDeriv i j (fun A => f A * g A) A = entryDeriv i j f A * g A + f A * entryDeriv i j g A := by
  rw [entryDeriv_eq (p.hasFDerivAt.fun_mul q.hasFDerivAt), entryDeriv_eq p.hasFDerivAt, entryDeriv_eq q.hasFDerivAt]; simp [wirtingerLinearPart]; ring

theorem entryDeriv_sum {ι : Type} {s : Finset ι} {f : ι → Matrix (Fin n) (Fin n) 𝕜 → ℂ} (p : ∀ c, DifferentiableAt ℝ (f c) A) :
    entryDeriv i j (fun A => ∑ c ∈ s, f c A) A = ∑ c ∈ s, entryDeriv i j (f c) A := by
  rw [entryDeriv_eq (.fun_sum fun c _ => (p c).hasFDerivAt)]; simp [entryDeriv_eq (p _).hasFDerivAt, wirtingerLinearPart, ← Finset.sum_div, Finset.mul_sum]

theorem entryDeriv_comp {u : ℂ → ℂ} {c} (d : HasDerivAt u c (f A)) (p : DifferentiableAt ℝ f A) :
    entryDeriv i j (fun A => u (f A)) A = c * entryDeriv i j f A := by
  rw [entryDeriv_eq (f := fun A => u (f A)) (d.comp_hasFDerivAt A p.hasFDerivAt), entryDeriv_eq p.hasFDerivAt]; simp [wirtingerLinearPart]; ring

theorem entryDeriv_mul_left (d : DifferentiableAt ℝ f (y * A)) :
    entryDeriv i j (fun A => f (y * A)) A = ∑ c, inc (y c i) * entryDeriv c j f (y * A) := by
  have e (z) : y * single i j z = ∑ c, single c j (y c i * z) := by ext p q; simp [Matrix.sum_apply, mul_apply, single_apply, ite_and]
  have w (c) := wirtingerLinearPart_comp_mul ((fderiv ℝ f (y * A)).toLinearMap ∘ₗ singleLinearMap ℝ c j) (y c i)
  rw [entryDeriv_eq (f := fun A => f (y * A)) (d.hasFDerivAt.comp A ((hasFDerivAt_id A).const_mul y))]
  simp only [entryDeriv_eq d.hasFDerivAt]
  refine .trans ?_ (Fintype.sum_congr _ _ w)
  simp [wirtingerLinearPart, e, ← Finset.sum_div, Finset.mul_sum]

theorem contDiff_entryDeriv (h : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (entryDeriv i j f) := contDiff_iff_contDiffAt.2 fun _ => smooth_entryDeriv h.contDiffAt

theorem entryDeriv_comm (h : ContDiff ℝ ∞ f) (p q) : entryDeriv i j (entryDeriv p q f) = entryDeriv p q (entryDeriv i j f) := by
  ext A
  have d (X) := ((h.fderiv_right (m := ∞) le_rfl).differentiable (by simp) A).hasFDerivAt.clm_apply (hasFDerivAt_const X A)
  have e (i j p q) : entryDeriv i j (entryDeriv p q f) A = wirtingerLinearPart fun z => wirtingerLinearPart fun w => fderiv ℝ (fderiv ℝ f) A (single i j z) (single p q w) := by
    rw [funext (f := entryDeriv p q f) fun A => entryDeriv_eq (h.differentiable (by simp) A).hasFDerivAt]
    refine (entryDeriv_eq (((d _).fun_sub ((d _).const_mul _)).mul_const _)).trans (congrArg _ (funext fun z => ?_))
    simp [wirtingerLinearPart]; ring
  rw [e, e]; simp only [wirtingerLinearPart, (h.contDiffAt.isSymmSndFDerivAt (x := A) (by simp)).eq (single i j _)]; ring

def word (a b : Fin k → Fin n) (f : Matrix (Fin n) (Fin n) 𝕜 → ℂ) := Fin.foldr k (fun j => entryDeriv (a j) (b j)) f

@[simp] theorem word_zero (a b : Fin 0 → Fin n) : word a b f = f := Fin.foldr_zero ..
theorem word_succ (a b : Fin (k + 1) → Fin n) : word a b f = entryDeriv (a 0) (b 0) (word (Fin.tail a) (Fin.tail b) f) := Fin.foldr_succ ..
theorem cayley_eq : cayley f A = ∑ π : Equiv.Perm (Fin n), (π.sign : ℤ) * word π id f A := rfl

theorem word_rel (P : (Matrix (Fin n) (Fin n) 𝕜 → ℂ) → (Matrix (Fin n) (Fin n) 𝕜 → ℂ) → Prop) (h : P f g)
    (step : ∀ i j f g, P f g → P (entryDeriv i j f) (entryDeriv i j g)) (a b : Fin k → Fin n) : P (word a b f) (word a b g) := by
  induction k with
  | zero => simpa
  | succ k ih => rw [word_succ, word_succ]; exact step _ _ _ _ (ih ..)

theorem smooth_word (h : ContDiffAt ℝ ∞ f A) : ContDiffAt ℝ ∞ (word a b f) A :=
  word_rel (g := f) (fun f _ => ContDiffAt ℝ ∞ f A) h (fun _ _ _ _ => smooth_entryDeriv) a b

theorem word_congr (h : f =ᶠ[𝓝 A] g) : word a b f =ᶠ[𝓝 A] word a b g := word_rel _ h (fun _ _ _ _ => entryDeriv_congr) a b

theorem cayley_congr (h : f =ᶠ[𝓝 A] g) : cayley f A = cayley g A := by simp only [cayley_eq, (word_congr h).eq_of_nhds]

theorem cayley_const_mul (c : ℂ) : cayley (fun A => c * f A) A = c * cayley f A := by
  simp only [cayley_eq, word_rel (g := f) (fun f g => f = fun A => c * g A) rfl fun _ _ _ _ e => e ▸ entryDeriv_const_mul c, Finset.mul_sum, mul_left_comm]

theorem cayley_translate : cayley (fun A => f (y + A)) A = cayley f (y + A) := by
  simp only [cayley_eq, word_rel (g := f) (fun f g => f = fun A => g (y + A)) rfl fun _ _ _ _ e => by ext; simp only [e, entryDeriv, add_assoc]]

theorem cayley_eq_zero (h : f =ᶠ[𝓝 A] 0) : cayley f A = 0 := by
  rw [cayley_congr (g := fun A => 0 * f A) (by simpa using! h), cayley_const_mul, zero_mul]

theorem cayley_flat_mul (z : ∀ᶠ B in 𝓝 A, DifferentiableAt ℝ g B ∧ ∀ i j, entryDeriv i j g B = 0) (h : ContDiffAt ℝ ∞ f A) :
    cayley (fun A => g A * f A) A = g A * cayley f A := by
  have := word_rel (k := n) (fun u f => ContDiffAt ℝ ∞ f A ∧ u =ᶠ[𝓝 A] fun A => g A * f A) ⟨h, .rfl⟩ fun i j u f h => ⟨smooth_entryDeriv h.1,
    (entryDeriv_congr h.2).trans (by filter_upwards [z, eventually_differentiable h.1] with B z d; simp [entryDeriv_mul z.1 d, z.2])⟩
  simp only [cayley_eq, (this ..).2.eq_of_nhds, Finset.mul_sum, mul_left_comm]

theorem cayley_eigen {M : Matrix (Fin n) (Fin n) ℂ} (h : ∀ i j A, entryDeriv i j f A = M i j * f A) : cayley f A = M.det * f A := by
  have {k} (a b : Fin k → Fin n) : word a b f = fun A => (∏ j, M (a j) (b j)) * f A := by
    induction k with
    | zero => simp
    | succ k ih => simp only [word_succ, ih, entryDeriv_const_mul, h, Fin.prod_univ_succ, Fin.tail]; ext; ring
  simp only [cayley_eq, this, det_apply', Finset.sum_mul, mul_assoc, id]

theorem word_mul_left (h : ContDiffAt ℝ ∞ f (y * A)) :
    word a b (fun A => f (y * A)) =ᶠ[𝓝 A] fun B => ∑ c : Fin k → Fin n, (∏ j, inc (y (c j) (a j))) * word c b f (y * B) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [word_succ]
    refine (entryDeriv_congr ih).trans ?_
    filter_upwards [((continuous_const_mul y).tendsto A).eventually
      (eventually_all.2 fun c => eventually_differentiable (smooth_word (a := c) (b := Fin.tail b) h))] with B d
    rw [entryDeriv_sum fun c => by exact ((d c).comp B (differentiableAt_id.const_mul y)).const_mul _, ← (Fin.consEquiv _).sum_comp, Fintype.sum_prod_type_right]
    simp only [entryDeriv_const_mul, entryDeriv_mul_left (d _), Finset.mul_sum, word_succ, Fin.prod_univ_succ]
    congr! 2 with c _ r
    simp [Fin.consEquiv]; simp only [Fin.tail]; ring

theorem cayley_mul_left (h : ContDiffAt ℝ ∞ f (y * A)) : cayley (fun A => f (y * A)) A = inc y.det * cayley f (y * A) := by
  trans ∑ c : Fin n → Fin n, ((y.map inc).submatrix c id).det * word c id f (y * A)
  · have e (c : Fin n → Fin n) := (det_transpose ((y.map inc).submatrix c id)).symm.trans (det_apply' _)
    simp only [cayley_eq, (word_mul_left h).eq_of_nhds, e, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  rw [cayley_eq, Finset.mul_sum]
  refine (Fintype.sum_of_injective (M := ℂ) (fun π : Equiv.Perm (Fin n) => ⇑π) DFunLike.coe_injective _ _ (fun c r => ?_) fun π => ?_).symm
  · obtain ⟨i, j, e, ne⟩ := Function.not_injective_iff.1 fun i => r ⟨.ofBijective c i.bijective_of_finite, rfl⟩
    rw [det_zero_of_row_eq ne (by ext; simp [e]), zero_mul]
  · rw [det_permute, RingHom.map_det, RingHom.mapMatrix_apply]; ring

theorem tsupport_entryDeriv : tsupport (entryDeriv i j f) ⊆ tsupport f := fun _ => not_imp_not.1 fun h =>
  notMem_tsupport_iff_eventuallyEq.2 ((entryDeriv_congr (notMem_tsupport_iff_eventuallyEq.1 h)).trans (.of_forall (by simp [entryDeriv])))

variable [MeasurableSpace (Matrix (Fin n) (Fin n) 𝕜)] [BorelSpace (Matrix (Fin n) (Fin n) 𝕜)] (μ : Measure (Matrix (Fin n) (Fin n) 𝕜)) [μ.IsAddHaarMeasure]
  (s : ContDiff ℝ ∞ γ) (c : HasCompactSupport γ) (h : ∀ A ∈ tsupport γ, ContDiffAt ℝ ∞ f A)
include s c h

theorem integral_entryDeriv : ∫ A, entryDeriv i j γ A * f A ∂μ = -∫ A, γ A * entryDeriv i j f A ∂μ := by
  have int {u v : Matrix (Fin n) (Fin n) 𝕜 → ℂ} (p : Continuous u) (l : tsupport u ⊆ tsupport γ) (q : ∀ A ∈ tsupport γ, ContinuousAt v A) :
      Integrable (fun A => u A * v A) μ := (ContinuousOn.integrableOn_compact c fun A m => (p.continuousAt.mul (q A m)).continuousWithinAt)
    |>.integrable_of_forall_notMem_eq_zero fun A m => mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport (mt (@l A) m)) _
  have p (X) := int ((s.continuous_fderiv (by simp)).clm_apply continuous_const) (tsupport_fderiv_apply_subset ℝ X) fun A m => (h A m).continuousAt
  have q (X) := int s.continuous le_rfl fun A m => (((h A m).fderiv_right (m := ∞) le_rfl).clm_apply (contDiffAt_const (c := X))).continuousAt
  have e (X) := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (p X) (q X) (int s.continuous le_rfl fun A m => (h A m).continuousAt)
    (fun A _ => s.differentiable (by simp) A) fun A m => (h A m).differentiableAt (by simp)
  have w {u : 𝕜 → Matrix (Fin n) (Fin n) 𝕜 → ℂ} (i : ∀ z, Integrable (u z) μ) : ∫ A, wirtingerLinearPart (u · A) ∂μ = wirtingerLinearPart fun z => ∫ A, u z A ∂μ := by
    simp only [wirtingerLinearPart]; rw [integral_div, integral_sub (i _) ((i _).const_mul _), integral_const_mul]
  refine .trans (.trans (congrArg _ (funext fun A => ?_)) (w fun z => p (single i j z))) (.trans ?_ (congrArg _ ((w fun z => q (single i j z)).symm.trans
    (congrArg _ (funext fun A => ?_)))))
  · rw [entryDeriv_eq (s.differentiable (by simp) A).hasFDerivAt, wirtingerLinearPart, wirtingerLinearPart]; ring
  · simp only [e, wirtingerLinearPart]; ring
  by_cases m : A ∈ tsupport γ
  · rw [entryDeriv_eq ((h A m).differentiableAt (by simp)).hasFDerivAt, wirtingerLinearPart, wirtingerLinearPart]; ring
  · simp [image_eq_zero_of_notMem_tsupport m, wirtingerLinearPart]

theorem integral_word : ∫ A, word a b γ A * f A ∂μ = (-1) ^ k * ∫ A, γ A * word a b f A ∂μ := by
  induction k generalizing γ with
  | zero => simp
  | succ k ih =>
    rw [word_succ, word_succ, ← (word_rel (fun u f => ContDiff ℝ ∞ f ∧ u = entryDeriv (a 0) (b 0) f) ⟨s, rfl⟩
        (fun _ _ _ _ h => ⟨contDiff_entryDeriv h.1, h.2 ▸ entryDeriv_comm h.1 ..⟩) ..).2,
      ih (contDiff_entryDeriv s) (c.of_isClosed_subset (isClosed_tsupport _) tsupport_entryDeriv) fun A m => h A (tsupport_entryDeriv m),
      integral_entryDeriv μ s c fun A m => smooth_word (h A m)]
    ring

theorem integral_cayley : ∫ A, cayley γ A * f A ∂μ = (-1) ^ n * ∫ A, γ A * cayley f A ∂μ := by
  have int {k l} (a b : Fin k → Fin n) (p q : Fin l → Fin n) : Integrable (fun A => word a b γ A * word p q f A) μ :=
    (ContinuousOn.integrableOn_compact c fun A m => ((smooth_word s.contDiffAt).mul (smooth_word (h A m))).continuousAt.continuousWithinAt)
    |>.integrable_of_forall_notMem_eq_zero fun A m => mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport fun i => m <|
      word_rel (g := f) (fun u _ => tsupport u ⊆ tsupport γ) le_rfl (fun _ _ _ _ => tsupport_entryDeriv.trans) a b i) _
  simp only [cayley_eq, Finset.sum_mul, Finset.mul_sum, mul_assoc, mul_left_comm (γ _)]
  rw [integral_finsetSum _ fun π _ => .const_mul (by simpa using int π id ![] ![]) _, integral_finsetSum _ fun π _ => .const_mul (by simpa using int ![] ![] π id) _]
  simp only [integral_const_mul, integral_word μ s c h, Finset.mul_sum, mul_left_comm ((-1 : ℂ) ^ n)]

end SteinbergForms.Actual.Cayley

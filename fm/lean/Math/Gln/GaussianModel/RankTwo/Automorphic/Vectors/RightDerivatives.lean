import Gln.GaussianModel.RankTwo.Automorphic.Vectors.SmoothFunctions

noncomputable section
namespace Automorphic.Vectors
open NumberField MeasureTheory Topology GaussianFoundations.Ideles RankTwoForms.Statement ComplexConjugate
open Matrix.GeneralLinearGroup (map upperRightHom)
open mixedEmbedding (mixedSpace)
open scoped ContDiff Matrix.Norms.Operator Classical
variable {F : Type} [Field F] [NumberField F] {φ φ' : Fn F}

theorem norm_mat_le (X : Mat F) : ‖X‖ ≤ ∑ i, ∑ j, ‖X i j‖ := by
  have : ‖X‖₊ ≤ ∑ i, ∑ j, ‖X i j‖₊ := X.linfty_opNNNorm_def.trans_le
    (Finset.sup_le fun _ => Finset.single_le_sum (f := fun i => ∑ j, ‖X i j‖₊) fun _ _ => zero_le)
  exact_mod_cast NNReal.coe_le_coe.2 this

theorem norm_entry_le (X : Mat F) (i j) : ‖X i j‖ ≤ ‖X‖ :=
  show ‖X i j‖₊ ≤ ‖X‖₊ from X.linfty_opNNNorm_def ▸ Finset.le_sup_of_le (Finset.mem_univ i)
    (Finset.single_le_sum (f := fun j => ‖X i j‖₊) (fun _ _ => zero_le) (Finset.mem_univ j))

def ad (h : GA F) (X : Mat F) : Mat F := (map arch h).1 * X * (map arch h⁻¹).1

def stretch (h : GA F) : ℝ := ‖(map arch h).1‖ * ‖(map arch h⁻¹).1‖

theorem one_le_stretch (h : GA F) : 1 ≤ stretch h := by grw [stretch, ← norm_mul_le, map_inv, Units.mul_inv, norm_one]

theorem continuous_arch_part : Continuous fun h : GA F => (map arch h).1 := Units.continuous_val.matrix_map continuous_arch

@[fun_prop] theorem continuous_stretch : Continuous (stretch (F := F)) := continuous_arch_part.norm.mul (continuous_arch_part.comp continuous_inv).norm

def iteratedRightDerivative (L : List (Mat F)) : Module.End ℂ (Fn F) := (L.map der).prod

@[simp] theorem iteratedRightDeriv_nil : iteratedRightDerivative [] φ = φ := rfl
@[simp] theorem iteratedRightDeriv_cons (X L) : iteratedRightDerivative (X :: L) φ = der X (iteratedRightDerivative L φ) := rfl
theorem iteratedRightDeriv_concat (L X) : iteratedRightDerivative (L ++ [X]) φ = iteratedRightDerivative L (der X φ) := by simp [iteratedRightDerivative]

def ofEntries : (Fin 2 → Fin 2 → mixedSpace F) →L[ℝ] Mat F := (Matrix.ofLinearEquiv ℝ).toLinearMap.toContinuousLinearMap

namespace Smooth
variable (s : Smooth φ)

theorem orbit_rightBy (h : GA F) : orbit (rightBy h φ) =ᶠ[𝓝 1] fun A => rightBy h (orbit φ (ad h⁻¹ A)) := by
  filter_upwards [Units.nhds (1 : (Mat F)ˣ)]; rintro _ ⟨y, rfl⟩
  rw [ad, ← Units.val_mul, ← Units.val_mul, orbit_unit, orbit_unit, ← rightBy_mul, ← rightBy_mul]
  congr 2; apply GA.ext <;> simp [mul_assoc]

theorem _root_.Automorphic.Vectors.ad_one (h : GA F) : ad h 1 = 1 := by rw [ad, mul_one, map_inv, Units.mul_inv]
theorem _root_.Automorphic.Vectors.ad_inv (h : GA F) (X) : ad h⁻¹ (ad h X) = X := by
  simp only [ad, map_inv, inv_inv, mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul, mul_one]

include s

theorem right (h : GA F) : Smooth (rightBy h φ) :=
  (((rightBy h).restrictScalars ℝ).contDiff.comp_contDiffAt _
    (ContDiffAt.comp (g := orbit φ) (f := ad h⁻¹) 1 (by rwa [ad_one]) (by unfold ad; fun_prop))).congr_of_eventuallyEq (orbit_rightBy h)

theorem der_rightBy (h X) : der X (rightBy h φ) = rightBy h (der (ad h⁻¹ X) φ) := by
  have := (((rightBy h).restrictScalars ℝ).hasFDerivAt.comp 1 (HasFDerivAt.comp (g := orbit φ) (g' := fderiv ℝ (orbit φ) 1) (f := ad h⁻¹) 1
    (by rw [ad_one]; exact (s.differentiableAt (by simp)).hasFDerivAt)
    (ContinuousLinearMap.mulLeftRight ℝ (Mat F) (map arch h⁻¹).1 (map arch h⁻¹⁻¹).1).hasFDerivAt)).congr_of_eventuallyEq (orbit_rightBy h)
  rw [(s.right h).der_eq, s.der_eq]; exact congr($this.fderiv X)

theorem rightBy_der (h X) : rightBy h (der X φ) = der (ad h X) (rightBy h φ) := by rw [s.der_rightBy, ad_inv]

theorem comp (T : Fn F →L[ℝ] Fn F) (e : Equivariant T) : Smooth (T φ) :=
  (T.contDiff.comp_contDiffAt (1 : Mat F) s).congr_of_eventuallyEq (.of_forall fun _ => (e ..).symm)

theorem der_comp (T : Fn F →L[ℝ] Fn F) (e : Equivariant T) (X) : der X (T φ) = T (der X φ) := by
  rw [(s.comp T e).der_eq, s.der_eq, show orbit (T φ) = T ∘ orbit φ from funext fun _ => (e ..).symm]
  exact congr($((T.hasFDerivAt.comp (1 : Mat F) (s.differentiableAt (by simp)).hasFDerivAt).fderiv) X)

theorem mul (t : Smooth φ') : Smooth (φ * φ') := ContDiffAt.mul (𝕜 := ℝ) (n := ∞) (x := 1) (f := orbit φ) (g := orbit φ') s t
protected theorem star : Smooth (star φ) := s.comp (starL' ℝ : Fn F ≃L[ℝ] Fn F) fun _ _ => rfl

theorem contDiff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {c : E → (Mat F)ˣ} (d : ∀ i j, ContDiff ℝ ∞ fun x => (c x).1 i j) (g) :
    ContDiff ℝ ∞ fun x => φ (g * archGL (c x)) := contDiff_iff_contDiffAt.2 fun x => by
  have d : ContDiff ℝ ∞ fun x => (c x).1 :=
    (ContinuousLinearMap.contDiff (F := Mat F) ofEntries).comp (f := fun x i j => (c x).1 i j) (contDiff_pi.2 fun i => contDiff_pi.2 (d i))
  simpa [Function.comp_def] using (BoundedContinuousFunction.evalCLM ℝ g).contDiff.comp_contDiffAt x ((s.contDiffAt (c x)).comp x d.contDiffAt)

theorem hasDerivAt {c : ℝ → (Mat F)ˣ} {t} {X : Mat F} (d : ∀ i j, HasDerivAt (fun t => (c t).1 i j) (((c t).1 * X) i j) t) (g) :
    HasDerivAt (fun t => φ (g * archGL (c t))) (der X φ (g * archGL (c t))) t := by
  have d : HasDerivAt (fun x => (c x).1) ((c t).1 * X) t :=
    ofEntries.hasFDerivAt.comp_hasDerivAt (f := fun x i j => (c x).1 i j) t (hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 (d i))
  have := (BoundedContinuousFunction.evalCLM ℝ g).hasFDerivAt.comp_hasDerivAt t ((s.hasFDerivAt (c t)).comp_hasDerivAt t d)
  refine (this.congr_of_eventuallyEq (.of_forall (by simp))).congr_deriv ?_
  rw [s.der_eq]; exact congr(fderiv ℝ (orbit φ) 1 $((c t).inv_mul_cancel_left X) _)

theorem iteratedDeriv_eq {c : ℝ → (Mat F)ˣ} {X : Mat F} (d : ∀ t i j, HasDerivAt (fun t => (c t).1 i j) (((c t).1 * X) i j) t) (g n) :
    iteratedDeriv n (fun t => φ (g * archGL (c t))) = fun t => (der X ^ n) φ (g * archGL (c t)) := by
  induction n generalizing φ with
  | zero => simp
  | succ n ih => rw [iteratedDeriv_succ', funext fun t => (s.hasDerivAt (d t) g).deriv]; exact ih (smooth_der X φ)

theorem der_mem {M : Submodule ℂ (Fn F)} (c : IsClosed (M : Set (Fn F))) (m : ∀ y, rightBy (archGL y) φ ∈ M) (X) : der X φ ∈ M := by
  rw [s.der_eq]
  exact c.mem_of_tendsto ((s.differentiableAt (by simp)).hasFDerivAt.lim_real X) (.of_forall fun _ => M.smul_of_tower_mem _ (sub_mem (m _) (m _)))

protected theorem smooth_iteratedRightDerivative : ∀ L, Smooth (iteratedRightDerivative L φ)
  | [] => s
  | _ :: _ => smooth_der _ _

theorem iteratedRightDeriv_rightBy (h L) : iteratedRightDerivative L (rightBy h φ) = rightBy h (iteratedRightDerivative (L.map (ad h⁻¹)) φ) := by
  induction L <;> simp [*, (s.smooth_iteratedRightDerivative _).der_rightBy]

end Smooth

theorem Smooth.der_der (s : Smooth φ) (X Y) : der X (der Y φ) - der Y (der X φ) = der (X * Y - Y * X) φ := by
  have d := ((ContDiffAt.fderiv_right (m := ∞) s le_rfl).differentiableAt (by simp)).hasFDerivAt
  have e (X Y : Mat F) := congr($(((d.clm_apply ((hasFDerivAt_id (𝕜 := ℝ) (1 : Mat F)).mul_const' Y)).congr_of_eventuallyEq (s.orbit_fderiv Y)).fderiv) X)
  rw [(smooth_der Y φ).der_eq, (smooth_der X φ).der_eq]; simp only [s.der_eq]
  refine (congrArg₂ (· - ·) (e X Y) (e Y X)).trans ((add_sub_add_comm ..).trans ?_)
  have := (add_eq_left.2 (sub_eq_zero.2 (ContDiffAt.isSymmSndFDerivAt s (by simp) X Y))).trans (map_sub (fderiv ℝ (orbit φ) 1) (X * Y) (Y * X)).symm
  rw [id, one_mul, one_mul]; exact this

theorem der_bracket (X Y : Mat F) : der X * der Y - der Y * der X = der (X * Y - Y * X) := LinearMap.ext fun φ => by
  obtain ⟨φ', s, e⟩ : ∃ φ', Smooth φ' ∧ ∀ X, der X φ' = der X φ := (exists_der F).choose_spec.2.2 φ
  simpa only [e] using! s.der_der X Y

theorem norm_iteratedRightDeriv_le (φ : Fn F) (n : ℕ) : ∃ K ≥ 0, ∀ L : List (Mat F), L.length = n → ‖iteratedRightDerivative L φ‖ ≤ K * (L.map (‖·‖)).prod := by
  induction n generalizing φ with
  | zero => exact ⟨‖φ‖, by simp⟩
  | succ n ih =>
  let b := Module.finBasis ℝ (Mat F)
  choose K p l using fun i => ih (der (b i) φ)
  choose B q r using fun i => SemilinearMapClass.bound_of_continuous (b.coord i) (b.coord i).continuous_of_finiteDimensional
  refine ⟨∑ i, B i * K i, Finset.sum_nonneg fun i _ => mul_nonneg (q i).le (p i), fun L e => ?_⟩
  obtain rfl | ⟨L, X, rfl⟩ := L.eq_nil_or_concat'
  · cases e
  rw [iteratedRightDeriv_concat, Finset.sum_mul]
  nth_rw 1 [← b.sum_repr X]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.map_smul_of_tower]
  refine norm_sum_le_of_le _ fun i _ => ?_
  rw [norm_smul]
  apply (mul_le_mul (r i X) (l i L (by simpa using e)) (norm_nonneg _) ((norm_nonneg _).trans (r i X))).trans
  apply le_of_eq; simp; ring

theorem der_pow_le (φ : Fn F) (n : ℕ) : ∃ K ≥ 0, ∀ X g, ‖(der X ^ n) φ g‖ ≤ K * ‖X‖ ^ n :=
  (norm_iteratedRightDeriv_le φ n).imp fun _ ⟨p, l⟩ => ⟨p, fun X g => (BoundedContinuousFunction.norm_coe_le_norm ..).trans (by simpa [iteratedRightDerivative] using l (.replicate n X))⟩

theorem Smooth.norm_iteratedRightDeriv_rightBy_le (s : Smooth φ) (L) : ∃ K ≥ 0, ∀ h, ‖iteratedRightDerivative L (rightBy h φ)‖ ≤ K * stretch h ^ L.length := by
  obtain ⟨K, p, l⟩ := norm_iteratedRightDeriv_le φ L.length
  refine ⟨K * (L.map (‖·‖)).prod, mul_nonneg p (List.prod_nonneg (by simp)), fun h => ?_⟩
  have (X : Mat F) : ‖ad h⁻¹ X‖ ≤ ‖X‖ * stretch h := norm_mul₃_le.trans_eq (by rw [stretch, inv_inv]; ring)
  grw [s.iteratedRightDeriv_rightBy, norm_rightBy, l _ (by simp), List.map_map]
  apply (mul_le_mul_of_nonneg_left (List.prod_map_le_prod_map₀ _ _ (by simp) fun X _ => this X) p).trans
  simp [List.prod_map_mul, mul_assoc]

end Automorphic.Vectors

import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Complex.CauchyEntireFunctions
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.FormalGroupLaw

noncomputable section
namespace SteinbergForms.Abelian
open MvPowerSeries Matrix Filter Topology
open scoped ComplexOrder ComplexConjugate Real
set_option linter.unusedSectionVars false

variable {ι κ : Type} [Fintype ι] [Fintype κ] {f g : (ι → ℂ) → ℂ} {F G : MvPowerSeries ι ℂ}

def slice {R : Type*} [CommRing R] (e : κ →₀ ℕ) : MvPowerSeries (ι ⊕ κ) R →ₗ[R] MvPowerSeries ι R :=
  ⟨⟨fun F d => coeff (d.sumElim e) F, fun _ _ => rfl⟩, fun _ _ => rfl⟩

@[simp] theorem coeff_slice {R : Type*} [CommRing R] (e : κ →₀ ℕ) (F : MvPowerSeries (ι ⊕ κ) R) (d) : coeff d (slice e F) = coeff (d.sumElim e) F := rfl

@[fun_prop] theorem differentiable_mulVec (P : Matrix ι κ ℂ) : Differentiable ℂ (P *ᵥ ·) := P.mulVecLin.toContinuousLinearMap.differentiable

namespace HasTaylor

theorem unique (a : HasTaylor f F) (b : HasTaylor g F) : f = g := funext fun z => (a z).unique (b z)

protected theorem monomial (d : ι →₀ ℕ) (c : ℂ) : HasTaylor (fun z => c * ∏ i, z i ^ d i) (monomial d c) := fun z => by
  simpa using hasSum_single (f := fun e : ι →₀ ℕ => coeff e (monomial d c) * ∏ i, z i ^ e i) d fun e n => by simp [coeff_monomial_ne n]

theorem const (c : ℂ) : HasTaylor (fun _ : ι → ℂ => c) (C c) := by simpa using HasTaylor.monomial (ι := ι) 0 c

theorem coord (i : ι) : HasTaylor (· i) (X i) := by
  classical
  simpa [Finsupp.single_apply, X_def] using HasTaylor.monomial (.single i 1) 1

theorem zero : HasTaylor (0 : (ι → ℂ) → ℂ) 0 := fun z => by simp
theorem one : HasTaylor (1 : (ι → ℂ) → ℂ) 1 := const 1
theorem add (a : HasTaylor f F) (b : HasTaylor g G) : HasTaylor (f + g) (F + G) := fun z => by simpa [add_mul] using (a z).add (b z)
theorem sub (a : HasTaylor f F) (b : HasTaylor g G) : HasTaylor (f - g) (F - G) := fun z => by simpa [sub_mul] using (a z).sub (b z)
theorem smul (a : HasTaylor f F) (c : ℂ) : HasTaylor (c • f) (c • F) := fun z => by simpa [mul_assoc] using (a z).mul_left c

theorem mul (a : HasTaylor f F) (b : HasTaylor g G) : HasTaylor (f * g) (F * G) := fun z => by
  classical
  have s := summable_mul_of_summable_norm (a z).summable.norm (b z).summable.norm
  have h := (a z).mul (b z) s
  refine (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff.2 h).sigma fun d => ?_
  convert hasSum_fintype _ using 1
  · rw [coeff_mul, Finset.sum_mul, ← Finset.sum_coe_sort]
    refine Finset.sum_congr rfl fun ⟨e, m⟩ _ => ?_
    obtain rfl := Finset.HasAntidiagonal.mem_antidiagonal.1 m
    simp [pow_add, Finset.prod_mul_distrib]; ring

theorem pow (a : HasTaylor f F) (n : ℕ) : HasTaylor (f ^ n) (F ^ n) := by
  induction n with
  | zero => exact one
  | succ n h => simpa only [pow_succ] using h.mul a

theorem sum {α : Type*} (s : Finset α) {f : α → (ι → ℂ) → ℂ} {F : α → _} (h : ∀ a, HasTaylor (f a) (F a)) : HasTaylor (∑ a ∈ s, f a) (∑ a ∈ s, F a) :=
  Finset.sum_hom_rel zero fun a _ _ => (h a).add

theorem prod {α : Type*} (s : Finset α) {f : α → (ι → ℂ) → ℂ} {F : α → _} (h : ∀ a, HasTaylor (f a) (F a)) : HasTaylor (∏ a ∈ s, f a) (∏ a ∈ s, F a) :=
  Finset.prod_hom_rel one fun a _ _ => (h a).mul

theorem constantCoeff_eq (h : HasTaylor f F) : constantCoeff F = f 0 := by
  simpa using (hasSum_single 0 fun d n => by
    obtain ⟨i, n⟩ := Finsupp.ne_iff.1 n
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow n), mul_zero]).unique (h 0)

theorem coeff_single [DecidableEq ι] (h : HasTaylor f F) (i) : coeff (.single i 1) F = fderiv ℂ f 0 (Pi.single i 1) := by
  have s : HasFPowerSeriesAt (fun t => f (Pi.single i t)) (.ofScalars ℂ fun n => coeff (.single i n) F) 0 := hasFPowerSeriesAt_iff.2 <| .of_forall fun t => by
    simpa [Function.comp_def, Finsupp.single_apply, mul_comm] using ((Finsupp.single_injective i).hasSum_iff fun d n => by
      obtain ⟨j, a, b⟩ : ∃ j, j ≠ i ∧ d j ≠ 0 := by
        by_contra! e; exact n ⟨d i, by ext j; by_cases a : j = i <;> simp [a, e]⟩
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [a, b]), mul_zero]).2 (h (Pi.single i t))
  simpa using s.hasDerivAt.unique ((h.differentiable _).hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_single i 0))

theorem comp (h : HasTaylor f F) {u : (κ → ℂ) → ι → ℂ} {ψ : Germ κ ι ℂ} (k : ∀ i, HasTaylor (u · i) (ψ i)) : HasTaylor (fun z => f (u z)) (ψ.pull F) := by
  have du : Differentiable ℂ u := differentiable_pi.2 fun i => (k i).differentiable
  have t (d : ι →₀ ℕ) : HasTaylor (fun z => coeff d F * ∏ i, u z i ^ d i) (coeff d F • ∏ i, ψ i ^ d i) := by
    convert (prod .univ fun i => (k i).pow (d i)).smul (coeff d F); simp
  obtain ⟨r, l⟩ := (isCompact_closedBall 0 1).exists_bound_of_continuousOn du.continuous.continuousOn
  obtain ⟨c, s, b⟩ := h.normal r
  have df : Differentiable ℂ fun z => f (u z) := h.differentiable.comp du
  convert hasTaylor_taylor df; ext m
  rw [← (hasSum_coeff_taylor (fun d => (t d).differentiable) df s (fun d z n => b d _ (l z (by simpa using n))) (fun z => h (u z)) m).tsum_eq,
    Germ.pull_eq, coeff_subst ψ.hasSubst, ← tsum_eq_finsum (L := .unconditional _) (coeff_subst_finite ψ.hasSubst F m)]
  simp [(t _).taylor_eq]

theorem linear (h : HasTaylor f F) (P : Matrix ι κ ℂ) : HasTaylor (fun z => f (P *ᵥ z)) ((Germ.ofMatrix P).pull F) := h.comp fun i => by
  convert sum .univ fun k => (coord k).smul (P i k)
  · simp [mulVec, dotProduct]
  · rfl

protected theorem slice {f : (ι ⊕ κ → ℂ) → ℂ} {F} (h : HasTaylor f F) (e) : HasTaylor (fun z => coeff e (taylor fun v => f (Sum.elim z v))) (slice e F) := fun z => by
  have k (v : κ → ℂ) : HasSum (fun p : (κ →₀ ℕ) × (ι →₀ ℕ) => coeff p.2 (slice p.1 F) * (∏ i, z i ^ p.2 i) * ∏ i, v i ^ p.1 i) (f (Sum.elim z v)) := by
    convert ((Equiv.prodComm ..).trans Finsupp.sumFinsuppEquivProdFinsupp.symm).hasSum_iff.2 (h (Sum.elim z v)) with p
    simp [mul_assoc]
  have s (e) : Summable fun d : ι →₀ ℕ => coeff d (slice e F) * ∏ i, z i ^ d i := by simpa using (k 1).summable.prod_factor e
  have t : HasTaylor (fun v => f (Sum.elim z v)) fun e => ∑' d : ι →₀ ℕ, coeff d (slice e F) * ∏ i, z i ^ d i := fun v =>
    (k v).prod_fiberwise fun e => (s e).hasSum.mul_right (∏ i, v i ^ e i)
  beta_reduce; rw [t.taylor_eq]; exact (s e).hasSum

end HasTaylor

@[simp] theorem taylor_zero : taylor (0 : (ι → ℂ) → ℂ) = 0 := HasTaylor.zero.taylor_eq
@[simp] theorem taylor_one : taylor (1 : (ι → ℂ) → ℂ) = 1 := HasTaylor.one.taylor_eq

theorem constantCoeff_taylor (h : Differentiable ℂ f) : constantCoeff (taylor f) = f 0 := (hasTaylor_taylor h).constantCoeff_eq

theorem taylor_add (a : Differentiable ℂ f) (b : Differentiable ℂ g) : taylor (f + g) = taylor f + taylor g :=
  ((hasTaylor_taylor a).add (hasTaylor_taylor b)).taylor_eq

theorem taylor_mul (a : Differentiable ℂ f) (b : Differentiable ℂ g) : taylor (f * g) = taylor f * taylor g :=
  ((hasTaylor_taylor a).mul (hasTaylor_taylor b)).taylor_eq

theorem taylor_smul (c : ℂ) (a : Differentiable ℂ f) : taylor (c • f) = c • taylor f := ((hasTaylor_taylor a).smul c).taylor_eq

theorem taylor_linear (a : Differentiable ℂ f) (P : Matrix ι κ ℂ) : taylor (fun z => f (P *ᵥ z)) = (Germ.ofMatrix P).pull (taylor f) :=
  ((hasTaylor_taylor a).linear P).taylor_eq

theorem eq_of_taylor (a : Differentiable ℂ f) (b : Differentiable ℂ g) (e : taylor f = taylor g) : f = g :=
  (hasTaylor_taylor a).unique (e ▸ hasTaylor_taylor b)

theorem dense_ne_zero (h : Differentiable ℂ f) (n : f ≠ 0) : Dense {z | f z ≠ 0} := fun z => by
  rw [mem_closure_iff_frequently]
  refine fun e => n (funext fun w => ?_)
  have d : Differentiable ℂ fun t : ℂ => f (z + t • (w - z)) := by fun_prop
  have t : Tendsto (fun t : ℂ => z + t • (w - z)) (𝓝 0) (𝓝 z) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
  simpa using congrFun (AnalyticOnNhd.eq_of_eventuallyEq (fun t _ => d.analyticAt t) (analyticOnNhd_const (v := 0)) ((t.eventually e).mono fun _ => not_not.1)) 1

theorem exists_both_ne (a : Differentiable ℂ f) (b : Continuous g) (m : f ≠ 0) (n : g ≠ 0) : ∃ z, f z ≠ 0 ∧ g z ≠ 0 :=
  (dense_ne_zero a m).exists_mem_open (isOpen_ne_fun b continuous_const) (Function.ne_iff.1 n)

theorem entire_cancel {g' : (ι → ℂ) → ℂ} (a : Differentiable ℂ f) (n : f ≠ 0) (b : Continuous g) (c : Continuous g') (e : ∀ z, f z * g z = f z * g' z) : g = g' :=
  b.ext_on (dense_ne_zero a n) c fun z h => mul_left_cancel₀ h (e z)

end SteinbergForms.Abelian

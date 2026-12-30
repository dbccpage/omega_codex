import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.Algebraisation.Defs
import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.ParameterOfTorus
import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.FormsSurjective
import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.Rigidity

noncomputable section
namespace AbelianMotives.ClassicalResults₂.SiegelFamily
open ShtukaTheory.Abelian Complex MvPolynomial
open scoped Real

namespace LefschetzLevelThree
variable {g n : ℕ} {τ : sym g} {u : Fin g → ℂ} {f h : (Fin g → ℂ) → ℂ}

theorem cl_mul (hf : IsClassicalThetaFunction 3 τ u f) (hh : IsClassicalThetaFunction 3 τ u h) (a : Fin g → ℂ) : IsClassicalThetaFunction (3 * 2) τ u fun x => f (x + a) * h (x + -a) where
  diff := by
    have := hf.diff
    have := hh.diff
    fun_prop
  one j z := by rw [add_right_comm z _ a, add_right_comm z _ (-a), hf.one, hh.one]
  tau j z := by
    rw [add_right_comm z _ a, add_right_comm z _ (-a), hf.tau, hh.tau, mul_mul_mul_comm, ← Complex.exp_add]
    congr 2
    simp only [Pi.add_apply, Pi.neg_apply]
    push_cast
    ring

theorem exp_single (j k : Fin g) : exp (2 * π * I * (Pi.single j 1 : Fin g → ℂ) k) = 1 := by
  by_cases h : k = j <;> simp [h]

theorem cl_one (hf : IsClassicalThetaFunction 3 τ u f) (j : Fin g) : IsClassicalThetaFunction 3 τ u fun x => f (x + (3 : ℂ)⁻¹ • Pi.single j 1) where
  diff := by
    have := hf.diff
    fun_prop
  one k z := by rw [add_right_comm z, hf.one]
  tau k z := by
    have e1 (x : ℂ) : exp x = exp (x + 2 * π * I * (Pi.single j 1 : Fin g → ℂ) k) := by
      rw [Complex.exp_add, exp_single, mul_one]
    rw [add_right_comm z, hf.tau, e1]
    congr 2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring

theorem cl_tau (hf : IsClassicalThetaFunction 3 τ u f) (j : Fin g) : IsClassicalThetaFunction 3 τ u fun x => exp (2 * π * I * x j) * f (x + (3 : ℂ)⁻¹ • τ.1 j) where
  diff := by
    have := hf.diff
    fun_prop
  one k z := by rw [add_right_comm z, hf.one, Pi.add_apply, mul_add, Complex.exp_add, exp_single, mul_one]
  tau k z := by
    rw [add_right_comm z, hf.tau, ← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
    congr 2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, τ.2 k j]
    push_cast
    ring

theorem lattice_of_factor (hlog : AppellHumbert₂.StLog) (hτ : Function.Surjective (pos τ)) {s : (Fin g → ℂ) → ℂ} {δ : Fin g → ℂ}
    (hs : Differentiable ℂ s) (h0 : ∀ x, s x ≠ 0) (h1 : ∀ j x, s (x + Pi.single j 1) = s x)
    (h2 : ∀ j x, exp (2 * π * I * δ j) * s (x + τ.1 j) = s x) : ∃ a : HomologyBasisIndex g → ℤ, δ = pos τ fun i => a i := by
  obtain ⟨p, hp, hsp⟩ := hlog g (s ∘ EuclideanSpace.equiv (Fin g) ℂ)
    (hs.comp (EuclideanSpace.equiv (Fin g) ℂ).differentiable) fun _ => h0 _
  obtain ⟨q, hq, hsq⟩ : ∃ q : (Fin g → ℂ) → ℂ, Differentiable ℂ q ∧ ∀ z, exp (q z) = s z :=
    ⟨p ∘ (EuclideanSpace.equiv (Fin g) ℂ).symm, hp.comp (EuclideanSpace.equiv (Fin g) ℂ).symm.differentiable,
      fun z => (hsp _).symm⟩
  have key (c : ℂ) (v) (hv : ∀ x, exp c * s (x + v) = s x) : ∃ k : ℤ, ∀ x, c + q (x + v) - q x = k * (2 * π * I) := by
    have e1 (x) : exp (c + q (x + v) - q x) = 1 := by
      rw [Complex.exp_sub, Complex.exp_add, hsq, hsq, hv, div_self (h0 x)]
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 (e1 0)
    exact ⟨k, fun x => (EmbeddedTorusParameter.const_of_exp (h := fun x => c + q (x + v) - q x) (by fun_prop) e1 x 0).trans hk⟩
  choose k hk using fun j => key 0 (Pi.single j 1) fun x => by rw [Complex.exp_zero, one_mul, h1]
  choose l hl using fun j => key _ _ (h2 j)
  have hc := TangentVectorRigidity.const_of_periods hτ (f := fun x => q x - 2 * π * I * ∑ i, x i * k i)
    (c := fun j => l j * (2 * π * I) - 2 * π * I * δ j - 2 * π * I * ∑ i, τ.1 j i * k i) (by fun_prop)
    (fun j x => by
      have e1 : ∑ i, (x + Pi.single j 1 : Fin g → ℂ) i * k i = ∑ i, x i * k i + k j := by
        simp [add_mul, Finset.sum_add_distrib, Pi.single_apply]
      simp only [e1]
      linear_combination hk j x)
    (fun j x => by
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      linear_combination hl j x)
  refine ⟨Sum.elim (-k) l, funext fun j => mul_left_cancel₀ Complex.two_pi_I_ne_zero ?_⟩
  have e1 := hc (τ.1 j)
  have e2 := hl j 0
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add] at e1 e2
  simp only [pos, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, Int.cast_neg, ofReal_neg, ofReal_intCast, mul_neg,
    Finset.sum_neg_distrib]
  linear_combination e2 - e1

variable {P : (Fin g → ℂ) → Fin (n + 1) → ℂ} (hP : ∀ i, IsClassicalThetaFunction 3 τ u fun z => P z i) (h0 : ∀ z, P z ≠ 0)
  (hN : ∀ f, IsClassicalThetaFunction (3 * 2) τ u f → ∃ Q : MvPolynomial (Fin (n + 1)) ℂ, Q.IsHomogeneous 2 ∧ ∀ z, f z = eval (P z) Q)
include hP h0 hN

theorem points (hlog : AppellHumbert₂.StLog) (hτ : Function.Surjective (pos τ)) {w δ : Fin g → ℂ} {c : ℂ} (hc : P (w + δ) = c • P w) :
    ∃ a : HomologyBasisIndex g → ℤ, δ = pos τ fun i => a i := by
  have hi (z) : ∃ i, P z i ≠ 0 := Function.ne_iff.1 (h0 z)
  have h1 (x) : ∃ r : ℂ, ∀ f, IsClassicalThetaFunction 3 τ u f → f (x + δ) = r * f x := by
    obtain ⟨i, hi⟩ := hi (w + δ + -(x - w))
    refine ⟨c ^ 2 * P (w + -(x - w)) i / P (w + δ + -(x - w)) i, fun f hf => ?_⟩
    obtain ⟨Q, hQ, hf⟩ := hN _ (cl_mul hf (hP i) (x - w))
    have e1 := hf (w + δ)
    rw [hc, FormsOntoTheta.eval_smul hQ, ← hf w, show w + δ + (x - w) = x + δ by abel, show w + (x - w) = x by abel] at e1
    rw [div_mul_eq_mul_div, eq_div_iff hi]
    linear_combination e1
  choose r hr using h1
  have hrP (x) : P (x + δ) = r x • P x := funext fun i => hr x _ (hP i)
  have hrd : Differentiable ℂ r := EmbeddedTorusParameter.ratio_diff (P := fun x => P (x + δ))
    (fun i => (hP i).diff.comp (differentiable_id.add_const δ)) (fun i => (hP i).diff) h0 hrP
  refine lattice_of_factor hlog hτ (s := fun x => r ((3 : ℂ)⁻¹ • x)) (by fun_prop)
    (fun x hx => h0 _ (by rw [hrP, hx, zero_smul])) (fun j x => ?_) fun j x => ?_
  · obtain ⟨i, hi⟩ := hi ((3 : ℂ)⁻¹ • x + (3 : ℂ)⁻¹ • Pi.single j 1)
    have e1 := hr ((3 : ℂ)⁻¹ • x) _ (cl_one (hP i) j)
    rw [add_right_comm, hr _ _ (hP i)] at e1
    rw [smul_add]
    exact mul_right_cancel₀ hi e1
  · obtain ⟨i, hi⟩ := hi ((3 : ℂ)⁻¹ • x + (3 : ℂ)⁻¹ • τ.1 j)
    have e1 := hr ((3 : ℂ)⁻¹ • x) _ (cl_tau (hP i) j)
    rw [add_right_comm, hr _ _ (hP i), Pi.add_apply, mul_add, Complex.exp_add] at e1
    rw [smul_add]
    refine mul_right_cancel₀ (mul_ne_zero (Complex.exp_ne_zero (2 * π * I * ((3 : ℂ)⁻¹ • x) j)) hi) ?_
    linear_combination e1

omit h0 in
theorem euler {z v : Fin g → ℂ} {c : ℂ} (hc : fderiv ℂ P z v = c • P z) (hf : IsClassicalThetaFunction (3 * 2) τ u f) :
    HasDerivAt (fun t : ℂ => f (z + t • v)) (2 * c * f z) 0 := by
  obtain ⟨Q, hQ, hf⟩ := hN f hf
  have dP : Differentiable ℂ P := differentiable_pi.2 fun i => (hP i).diff
  have dQ : Differentiable ℂ fun x : Fin (n + 1) → ℂ => eval x Q := by
    simp only [eval_eq']
    fun_prop
  have e1 := TangentVectorRigidity.line (dQ (P z)) (c • P z)
  have e2 : HasDerivAt (fun t : ℂ => eval (P z + t • c • P z) Q) (2 * c * eval (P z) Q) 0 := by
    have e3 (t : ℂ) : eval (P z + t • c • P z) Q = (1 + t * c) ^ 2 * eval (P z) Q := by
      rw [← FormsOntoTheta.eval_smul hQ, add_smul, one_smul, mul_smul]
    simp only [e3]
    have e4 := (((((hasDerivAt_id (0 : ℂ)).mul_const c).const_add 1).fun_pow 2).mul_const (eval (P z) Q))
    simpa using e4
  have e5 := TangentVectorRigidity.line ((dQ (P z)).comp z (dP z)) v
  rw [fderiv_comp z (dQ _) (dP z), ContinuousLinearMap.comp_apply, hc, e1.unique e2] at e5
  simp only [hf]
  exact e5

theorem tangent (hτ : Function.Surjective (pos τ)) {z v : Fin g → ℂ} {c : ℂ}
    (hP' : Differentiable ℂ fun z => fderiv ℂ P z v) (hc : fderiv ℂ P z v = c • P z) : v = 0 := by
  have dP : Differentiable ℂ P := differentiable_pi.2 fun i => (hP i).diff
  refine (TangentVectorRigidity.key (Q := fun _ => 0) hτ (by norm_num) hP
    (fun i => ⟨differentiable_const _, fun _ _ => rfl, fun _ _ => (mul_zero _).symm⟩) hP' h0 fun x i k => ?_).1
  obtain ⟨a, rfl⟩ : ∃ a, x = z + a := ⟨x - z, by abel⟩
  obtain ⟨l, hl⟩ : ∃ l, P (z + -a) l ≠ 0 := Function.ne_iff.1 (h0 _)
  have e1 (i) : fderiv ℂ P (z + a) v i * P (z + -a) l + P (z + a) i * fderiv ℂ P (z + -a) v l =
      2 * c * (P (z + a) i * P (z + -a) l) := by
    have e2 := (hasDerivAt_pi.1 (TangentVectorRigidity.line (dP (z + a)) v) i).fun_mul (hasDerivAt_pi.1 (TangentVectorRigidity.line (dP (z + -a)) v) l)
    have e3 := euler hP hN hc (cl_mul (hP i) (hP l) a)
    simp only [zero_smul, add_zero] at e2
    simp only [add_right_comm z _ a, add_right_comm z _ (-a)] at e3
    exact e2.unique e3
  rw [zero_add]
  refine mul_right_cancel₀ hl ?_
  linear_combination P (z + a) k * e1 i - P (z + a) i * e1 k

end LefschetzLevelThree
open LefschetzLevelThree

theorem aLefschetz : AppellHumbertInputs → StSeries → StNoBase → ANormal → ALefschetz := by
  rintro ⟨-, hlog, -⟩ hS hB hN g n m hn hm
  have hd : 0 < 3 := by norm_num
  have hcl : ∀ c, IsClassicalThetaFunction 3 m.1 m.2.1 fun z => classicalThetaSeries 3 c m.1 (z + m.2.1) := fun c => (((hS g).2.2 3 c hd).2 m.1 hm.1).2 _
  have hτ : Function.Surjective (pos m.1) := (((hS g).2.2 3 0 hd).2 m.1 hm.1).1.2
  have h0 := hB g n 3 m (by norm_num) hn hm
  have hP := TangentVectorRigidity.isClassicalThetaFunction_Pz_coord m hcl
  have h2 := fun f => hN g n m hn hm 2 f two_pos
  refine ⟨fun z w => ⟨?_, ?_⟩, fun z v c hc => tangent hP h0 h2 hτ ?_ hc⟩
  · rintro ⟨-, c, hc⟩
    obtain ⟨δ, rfl⟩ : ∃ δ, z = w + δ := ⟨z - w, by abel⟩
    obtain ⟨a, ha⟩ := points hP h0 h2 hlog hτ hc
    exact ⟨a, by rw [ha]⟩
  · rintro ⟨a, rfl⟩
    have : pos m.1 (fun i => a i) ∈ EmbeddedTorusParameter.periods (ProjectiveMapComplex m) h0 := by
      rw [EmbeddedTorusParameter.pos_int]
      refine sum_mem fun k _ => zsmul_mem (show EmbeddedTorusParameter.gen m.1 k ∈ EmbeddedTorusParameter.periods (ProjectiveMapComplex m) h0 from fun z => ?_) _
      obtain ⟨p, hp⟩ := EmbeddedTorusParameter.Pz_add_gen hcl k
      exact ⟨_, hp z⟩
    exact ⟨h0 _, this w⟩
  · have aG := TangentVectorRigidity.analytic_G hS hd hm.1
    simpa only [TangentVectorRigidity.fderiv_point aG (EmbeddedTorusParameter.differentiable_Pz hcl)] using TangentVectorRigidity.diff_fderiv aG (0, v)

end AbelianMotives.ClassicalResults₂.SiegelFamily

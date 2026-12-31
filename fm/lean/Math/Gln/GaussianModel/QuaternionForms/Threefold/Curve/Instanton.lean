import Gln.GaussianModel.QuaternionForms.Threefold.Curve.GreenFormula

noncomputable section
namespace QuaternionForms.Walls
open Set Filter Topology MeasureTheory
open scoped ENNReal ContDiff Quaternion RightActions
set_option linter.unusedSectionVars false
open Grad

variable {X κ : Type} [Fintype κ] [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X] [SigmaCompactSpace X]
  {H : Set (X → ℝ≥0∞)} [Boxed H] {U K : Set X} {Y : Cut H U} {φ ψ f g w : X → ℝ} {r : ℝ}

def Grad.component (s : Fin 4) : ℍ →L[ℝ] ℝ := (EuclideanSpace.proj s).comp Quaternion.linearIsometryEquivTuple.toLinearIsometry.toContinuousLinearMap

theorem Grad.component_apply (s) (c : ℍ) : component s c = ![c.re, c.imI, c.imJ, c.imK] s := rfl

def Grad.quat (r : Fin 4 → ℝ) : ℍ := ⟨r 0, r 1, r 2, r 3⟩

@[simp] theorem Grad.quat_parts (r) : (quat r).re = r 0 ∧ (quat r).imI = r 1 ∧ (quat r).imJ = r 2 ∧ (quat r).imK = r 3 := ⟨rfl, rfl, rfl, rfl⟩

theorem Cut.Gradient.instanton_equation_of_green (G : Y.Gradient) (c : Y.IsCurve) {A : Set (X → ℝ)} {t : X → ℝ} {D : Fin 4 → (X → ℝ) → X → ℝ} (m : t ∈ A)
    (harmonic : G.Δ t =ᵐ[G.μ] 0) (smooth : ∀ f ∈ A, SmoothOn H f U)
    (closed : ∀ n (h : Fin n → X → ℝ) (Φ : (Fin n → ℝ) → ℝ), (∀ a, h a ∈ A) → ContDiff ℝ ∞ Φ → (fun x => Φ (h · x)) ∈ A)
    (cover : ∀ x ∈ U, ∃ f ∈ A, HasCompactSupport f ∧ tsupport f ⊆ U ∧ f x ≠ 0) (mem : ∀ s, ∀ f ∈ A, D s f ∈ A)
    (e : ∀ f ∈ A, ∀ᵐ x ∂G.μ, G.d f x = G.d t x <• (id ⟨D 0 f x, D 1 f x, D 2 f x, D 3 f x⟩ : ℍ)) :
    let m := G.μ.withDensity fun x => ‖G.d t x‖ₑ ^ 2
    let B (a b) (g) := D a (D b g) - D b (D a g)
    (∀ g ∈ A, B 0 1 g =ᵐ[m] B 2 3 g ∧ B 0 2 g =ᵐ[m] B 3 1 g ∧ B 0 3 g =ᵐ[m] B 1 2 g) ∧ ∀ f ∈ A, HasCompactSupport f → tsupport f ⊆ U →
      (∀ s, ∫ x, D s f x ∂m = 0) ∧ ∀ g ∈ A, Y.Δ f g = ∫ x, f x * ∑ s, D s (D s g) x ∂m := by
  intro ν B
  replace e : ∀ f ∈ A, ∀ᵐ x ∂G.μ, G.d f x = G.d t x <• quat (D · f x) := e
  have mul {f g} (a : f ∈ A) (b : g ∈ A) : f * g ∈ A := closed 2 ![f, g] (fun y => y 0 * y 1) (by simp [a, b]) (by fun_prop)
  have sub {f g} (a : f ∈ A) (b : g ∈ A) : f - g ∈ A := closed 2 ![f, g] (fun y => y 0 - y 1) (by simp [a, b]) (by fun_prop)
  have inside {f} (a : f ∈ A) (k : HasCompactSupport f) (s : tsupport f ⊆ U) : Inside H f U := ⟨SmoothOn.smoothAt (fun x m => smooth f a x (s m)) k, k, s⟩
  have green {f g} (i : Inside H f U) (b : g ∈ A) := green_inside G c i fun x m => smooth g b x (i.3 m)
  have I (T : ℍ →L[ℝ] ℝ) {p : X → ℍ} (u : X → ℝ) (i : Integrable p G.μ) (h : ∀ᵐ x ∂G.μ, T (p x) = ‖G.d t x‖ ^ 2 * u x) :
      Integrable u ν ∧ ∫ x, u x ∂ν = T (∫ x, p x ∂G.μ) := by
    rw [integrable_withDensity_iff_integrable_smul' (by fun_prop) (by simp), integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp),
      ← T.integral_comp_comm i, integral_congr_ae h]
    simpa using (T.integrable_comp i).congr h
  have zero {f} (i : Inside H f U) : ∫ x, herm (G.d f x) (G.d t x) ∂G.μ = 0 := by
    rw [(green i m).2.2, integral_eq_zero_of_ae (harmonic.mono (by simp +contextual))]
    simp
  let N (g x) := ∑ b, star (quat (D · (D b g) x)) * quat (Pi.single b 1)
  have key (s) {f g} (a : f ∈ A) (i : Inside H f U) (b : g ∈ A) :
      Integrable (fun x => f x * component s (N g x)) ν ∧ ∫ x, f x * component s (N g x) ∂ν = component s (Y.Δ f g) := by
    have j (s) := i.mul (smooth _ (mem s g b))
    have k (s) (_ : s ∈ Finset.univ) := (green (j s) m).1.mul_const (quat (Pi.single s 1))
    refine (I (component s) _ ((integrable_finsetSum _ k).sub' (green i b).1) ?_).imp_right fun h => h.trans ?_
    · filter_upwards [e g b, ae_all_iff.2 fun s => e _ (mem s g b), ae_all_iff.2 fun s => G.mul f (D s g), G.ae_mem] with x e e' d m
      rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul]
      have : quat (D · g x) = ∑ s, D s g x • quat (Pi.single s 1) := by ext <;> simp [Fin.sum_univ_four]
      simp only [fun s => (d s (i.1 x) (smooth _ (mem s g b) x m)).1, e, e', add_herm, smul_herm, op_smul_herm, herm_op_smul, herm_self, this, add_mul,
        Finset.sum_add_distrib, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, add_sub_cancel_right, Quaternion.mul_coe_eq_smul, N, Finset.smul_sum,
        smul_comm (f x) (‖G.d t x‖ ^ 2)]
    · rw [integral_sub (integrable_finsetSum _ k) (green i b).1, integral_finsetSum _ k, (green i b).2.2, G.Δ_eq i.test fun x m => smooth g b x (i.3 m)]
      simp [integral_mul_const_of_integrable (green (j _) m).1, zero (j _)]
  refine ⟨fun g b => ?_, fun f a k s => ⟨fun n => ?_, fun g b => ?_⟩⟩
  · have V (s i j k l) (z : ∀ r : ℝ, component s r = 0) (h : ∀ x, component s (N g x) = (B i j g - B k l g) x) : B i j g =ᵐ[ν] B k l g := by
      have M (i j) : B i j g ∈ A := sub (mem _ _ (mem _ _ b)) (mem _ _ (mem _ _ b))
      refine (ae_withDensity_iff (by fun_prop)).2 (G.ae_mem.mp (ae_of_local fun x n => ?_))
      obtain ⟨f, a, p, q, n⟩ := cover x (Classical.not_imp.1 n).1
      have u := mul a (sub (M i j) (M k l))
      have := key s (mul a u) ((inside a p q).mul (smooth _ u)) b
      simp only [z, h, Pi.mul_apply, show ∀ a b : ℝ, a * (a * b) * b = (a * b) ^ 2 by intros; ring] at this
      refine ⟨_, (inside a p q).continuous.continuousAt.eventually_ne n, ?_⟩
      filter_upwards [(ae_withDensity_iff (by fun_prop)).1 ((integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) this.1).1 this.2)] with y e n _ d
      simpa [n, sub_eq_zero] using e d
    refine ⟨V 1 _ _ _ _ (fun _ => rfl) ?_, V 2 _ _ _ _ (fun _ => rfl) ?_, V 3 _ _ _ _ (fun _ => rfl) ?_⟩ <;>
    · intro x
      simp [component_apply, N, B, Fin.sum_univ_four]
      ring
  · refine (I ((component n).comp starL) _ (green (inside a k s) m).1 ((e f a).mono fun x e => ?_)).2.trans (by simp [zero (inside a k s)])
    fin_cases n <;> simp [e, herm_self, component_apply, -Quaternion.coe_pow]
  · simpa [component_apply, N, Fin.sum_univ_four] using (key 0 a (inside a k s) b).2.symm

end QuaternionForms.Walls

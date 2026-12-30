import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.NormalGeneration.Defs

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Cv
open ShtukaTheory.Abelian Complex Matrix Filter Topology
open AppellHumbert₂ (E Period Principal)
open scoped Real ComplexConjugate

namespace LefschetzTangentSeparation
variable {g : ℕ}

theorem line {f : E g → ℂ} (h : Differentiable ℂ f) (x y : E g) :
    HasDerivAt (fun t : ℂ => f (x + t • y)) (fderiv ℂ f x y) 0 :=
  (h x).hasFDerivAt.hasLineDerivAt y

theorem euler {ι : Type} [Fintype ι] {p : ι → ℂ → ℂ} {c : ℂ} (hp : ∀ i, HasDerivAt (p i) (c * p i 0) 0)
    {F : MvPolynomial ι ℂ} {k : ℕ} (hF : F.IsHomogeneous k) :
    HasDerivAt (fun t => MvPolynomial.eval (p · t) F) (k * c * MvPolynomial.eval (p · 0) F) 0 := by
  classical
  have h1 : ∀ (d : ι → ℕ) (s : Finset ι),
      HasDerivAt (fun t => ∏ i ∈ s, p i t ^ d i) ((∑ i ∈ s, d i : ℕ) * c * ∏ i ∈ s, p i 0 ^ d i) 0 := fun d s => by
    induction s using Finset.induction_on with
    | empty => simpa using hasDerivAt_const (0 : ℂ) (1 : ℂ)
    | insert i s hi ih =>
      simp only [Finset.prod_insert hi, Finset.sum_insert hi]
      refine HasDerivAt.congr_deriv (((hp i).fun_pow (d i)).fun_mul ih) ?_
      generalize ∑ i ∈ s, d i = m
      rcases d i with _ | n
      · simp
      · rw [Nat.add_sub_cancel]
        push_cast
        ring
  simp only [MvPolynomial.eval_eq', Finset.mul_sum]
  refine HasDerivAt.fun_sum fun d hd => HasDerivAt.congr_deriv ((h1 d Finset.univ).const_mul _) ?_
  have hd' : ∑ i, d i = k := by
    rw [← hF (MvPolynomial.mem_support_iff.1 hd), Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp
  rw [hd']
  ring

theorem translate {Ω : Period g} (hΩ : Principal Ω) {θ : E g → ℂ} (hθ : IsTheta Ω 1 1 θ) (k : ℕ) (q : HomologyBasisIndex g → ℝ)
    (b : HomologyBasisIndex g → ℤ) (hb : ∀ i, k * q i = b i) :
    IsTheta Ω 1 k fun y => (exp (-(6 * π * inner ℂ (Ω q) y)) * θ (y + Ω q)) ^ k := by
  obtain ⟨ψ, -, hψ⟩ := hΩ
  refine ⟨?_, fun a y => ?_⟩
  · exact ((((innerSL ℂ (Ω q)).differentiable.const_mul (6 * π : ℂ)).neg.cexp).mul
      (hθ.1.comp (differentiable_id.add_const _))).pow k
  · intro w
    have h1 : θ (y + Ω q + w) = exp ((1 : ℕ) * (6 * π * inner ℂ w (y + Ω q) + 3 * π * ‖w‖ ^ 2)) * θ (y + Ω q) :=
      hθ.2 a (y + Ω q)
    have h2 : (k : ℝ) * (inner ℂ w (Ω q)).im = ((a ⬝ᵥ ψ *ᵥ b : ℤ) : ℝ) := by
      rw [hψ]
      simp only [dotProduct, mulVec, Finset.mul_sum, Int.cast_sum, Int.cast_mul, ← hb, Matrix.map_apply]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      push_cast
      ring
    have h3 : (k : ℂ) * (inner ℂ w (Ω q)).im = ((a ⬝ᵥ ψ *ᵥ b : ℤ) : ℂ) := by exact_mod_cast h2
    have h4 := sub_conj (inner ℂ w (Ω q))
    rw [inner_conj_symm] at h4
    change (exp (-(6 * π * inner ℂ (Ω q) (y + w))) * θ (y + w + Ω q)) ^ k = _
    rw [add_right_comm, h1, ← mul_assoc, mul_pow, mul_pow (exp _) (θ _), ← mul_assoc, ← exp_add, ← exp_nat_mul,
      ← exp_nat_mul, ← exp_add]
    congr 1
    refine exp_eq_exp_iff_exists_int.2 ⟨6 * (a ⬝ᵥ ψ *ᵥ b), ?_⟩
    rw [Int.cast_mul, ← h3, inner_add_right, inner_add_right]
    push_cast at h4 ⊢
    linear_combination 6 * π * k * h4

theorem eq_zero_of_conj {s : ℂ} (h : DifferentiableAt ℂ (fun t : ℂ => conj t * s) 0) : s = 0 := by
  have h1 := (h.hasFDerivAt.restrictScalars ℝ).unique (conjCLE.toContinuousLinearMap.hasFDerivAt.mul_const s)
  have h2 : ∀ t, fderiv ℂ (fun t : ℂ => conj t * s) 0 t = conj t * s := fun t => by
    simpa [mul_comm] using congrArg (· t) h1
  have h3 := (fderiv ℂ (fun t : ℂ => conj t * s) 0).map_smul I 1
  rw [h2, h2] at h3
  simp only [smul_eq_mul, mul_one, conj_I, map_one, one_mul] at h3
  linear_combination (I / 2) * h3 + s * I_mul_I

end LefschetzTangentSeparation
open LefschetzTangentSeparation

theorem kImmersion_of (hC : CitedThetaStatements) (hN : KNormal) : KImmersion := by
  intro g Ω ι _ θ hΩ hS ⟨i, y, hy⟩ z v c h
  have hθ := hS.1 i
  have hk : ∀ (k : ℕ) φ, 0 < k → IsTheta Ω 1 k φ → HasDerivAt (fun t : ℂ => φ (z + t • v)) (k * c * φ z) 0 := by
    intro k φ hk hφ
    obtain ⟨F, hF, e⟩ := hN g Ω ι θ hΩ hS k φ hk hφ
    have := euler (p := fun j t => θ j (z + t • v)) (c := c) (fun j => by simpa [h] using line (hS.1 j).1 z v) hF
    simpa [e] using this
  generalize θ i = f at hθ hy
  have an : AnalyticOnNhd ℂ f Set.univ := hC.1.1 g _ f isOpen_univ hθ.1.differentiableOn
  have df : Differentiable ℂ fun x => fderiv ℂ f x v := fun x =>
    (an.fderiv x trivial).differentiableAt.clm_apply (differentiableAt_const v)
  have key : ∀ q : HomologyBasisIndex g → ℝ,
      f (z + Ω q) * fderiv ℂ f (z + Ω q) v = f (z + Ω q) * ((c + 6 * π * inner ℂ (Ω q) v) * f (z + Ω q)) := fun q => by
    have cΩ : Continuous fun x : HomologyBasisIndex g → ℝ => Ω x := Ω.toLinearMap.continuous_of_finiteDimensional
    have c1 := hθ.1.continuous.comp (continuous_const.add cΩ : Continuous fun x => z + Ω x)
    have c2 := df.continuous.comp (continuous_const.add cΩ : Continuous fun x => z + Ω x)
    refine (DenseRange.piMap fun _ : HomologyBasisIndex g => (Rat.denseRange_cast : DenseRange ((↑) : ℚ → ℝ))).induction_on q
      (isClosed_eq (c1.mul c2) (c1.mul ((continuous_const.add
        (continuous_const.mul (cΩ.inner continuous_const))).mul c1))) fun r => ?_
    have hb : ∀ j, ∃ b : ℤ, ((∏ l, (r l).den : ℕ) : ℝ) * Pi.map (fun _ => ((↑) : ℚ → ℝ)) r j = b := fun j => by
      obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem (fun l => (r l).den) (Finset.mem_univ j)
      refine ⟨m * (r j).num, ?_⟩
      have : ((r j).den : ℝ) * r j = (r j).num := by exact_mod_cast (r j).den_mul_eq_num
      rw [hm, Pi.map_apply]
      push_cast
      linear_combination m * this
    choose b hb using hb
    have k0 : 0 < ∏ l, (r l).den := Finset.prod_pos fun l _ => (r l).den_pos
    have h1 := hk _ _ k0 (translate hΩ hθ _ _ b hb)
    generalize Ω (Pi.map (fun _ => ((↑) : ℚ → ℝ)) r) = u at h1 ⊢
    generalize ∏ l, (r l).den = k at k0 h1
    obtain ⟨k, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    by_cases h0 : f (z + u) = 0
    · simp [h0]
    have h2 : HasDerivAt (fun t : ℂ => inner ℂ u (z + t • v)) (inner ℂ u v) 0 :=
      (innerSL ℂ u).hasFDerivAt.hasLineDerivAt v
    have h3 := (((h2.const_mul (6 * π : ℂ)).fun_neg.cexp).fun_mul (line hθ.1 (z + u) v)).fun_pow (k + 1)
    simp only [add_right_comm z _ u] at h1
    have h4 := h3.unique h1
    simp only [zero_smul, add_zero, Nat.add_sub_cancel] at h4
    have h5 : ((k + 1 : ℕ) : ℂ) * (exp (-(6 * π * inner ℂ u z)) * f (z + u)) ^ k * exp (-(6 * π * inner ℂ u z)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.2 k.succ_ne_zero) (pow_ne_zero _ (mul_ne_zero (exp_ne_zero _) h0)))
        (exp_ne_zero _)
    congr 1
    refine mul_left_cancel₀ h5 ?_
    linear_combination h4
  have key' : ∀ x, f x ≠ 0 → fderiv ℂ f x v = (c + 6 * π * inner ℂ (x - z) v) * f x := fun x hx => by
    have := key (Ω.symm (x - z))
    rw [Ω.apply_symm_apply, add_sub_cancel] at this
    exact mul_left_cancel₀ hx this
  have l1 := (line hθ.1 y v).differentiableAt
  have l2 := (line df y v).differentiableAt
  have hy' : f (y + (0 : ℂ) • v) ≠ 0 := by simpa using hy
  have l3 : DifferentiableAt ℂ (fun t : ℂ => conj t * (6 * π * inner ℂ v v)) 0 := by
    refine ((l2.fun_div l1 hy').sub_const (c + 6 * π * inner ℂ (y - z) v)).congr_of_eventuallyEq ?_
    filter_upwards [l1.continuousAt.eventually_ne hy'] with t ht
    rw [key' _ ht, mul_div_cancel_right₀ _ ht, add_sub_right_comm y, inner_add_left, inner_smul_left]
    ring
  have h6 := (mul_eq_zero.1 (eq_zero_of_conj l3)).resolve_left
    (mul_ne_zero (by norm_num) (ofReal_ne_zero.2 Real.pi_ne_zero))
  exact inner_self_eq_zero.1 h6

end AbelianMotives.ClassicalResults₂.Cv

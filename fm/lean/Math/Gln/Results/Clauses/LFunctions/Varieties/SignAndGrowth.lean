import Gln.Results.Clauses.LFunctions.SerreFactors.UnitaryTwist
import Gln.Results.Clauses.LFunctions.Poles.Statement

set_option autoImplicit false

open NumberField Filter Complex
open scoped ComplexConjugate

namespace MainClauses.ArithmeticGeometry.Variety

theorem cpow_conj_of_pos {x : ℝ} (pos : 0 ≤ x) (s : ℂ) : (x : ℂ) ^ conj s = conj ((x : ℂ) ^ s) := by
  rw [cpow_conj _ _ (by rw [arg_ofReal_of_nonneg pos]; exact Real.pi_pos.ne), conj_ofReal]

theorem conj_Gammaℝ (s : ℂ) : conj (Gammaℝ s) = Gammaℝ (conj s) := by
  rw [Gammaℝ_def, Gammaℝ_def, map_mul, ← cpow_conj_of_pos Real.pi_pos.le, ← Gamma_conj]
  simp [map_ofNat]

theorem conj_Gammaℂ (s : ℂ) : conj (Gammaℂ s) = Gammaℂ (conj s) := by
  rw [← Gammaℝ_mul_Gammaℝ_add_one, ← Gammaℝ_mul_Gammaℝ_add_one, map_mul, conj_Gammaℝ, conj_Gammaℝ, map_add, map_one]

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {D : LocalFactors F} {w : ℤ} {m : ℕ} {C : ℝ} {η : ℂ} {Λ : ℂ → ℂ}

theorem conj_gamma (s : ℂ) : conj (D.gamma w s) = D.gamma w (conj s) := by
  simp only [LocalFactors.gamma, map_mul, map_prod, map_pow, map_multiset_prod, Multiset.map_map, Function.comp_def, conj_Gammaℝ, conj_Gammaℂ,
    map_sub, map_add, map_one, map_div₀, map_intCast, map_ofNat]

theorem sign (h : IsCompleted D w (Multiset.replicate m 0) C η Λ) (real : ∀ v s, conj (D.linv v s) = D.linv v (conj s)) :
    (η = 1 ∨ η = -1) ∧ ∀ s, Λ s = η * Λ (w + 1 - s) := by
  obtain ⟨μ, gamma, re, pos, -, diff, eq, prod⟩ := h.completes
  have shift (z : ℂ) : conj (conj z + w / 2) = z + w / 2 := by simp [map_ofNat]
  have right (z : ℂ) (one : 1 < z.re) : conj (Λ (conj z + w / 2)) = Λ (z + w / 2) := by
    have a := (prod (conj z) one).map (starRingEnd ℂ) continuous_conj
    have b := prod z one
    simp only [Function.comp_def, map_inv₀, real, shift] at a
    have e := a.unique b
    have g : D.gamma w (z + w / 2) ≠ 0 := by
      rw [← gamma]
      refine Multiset.prod_ne_zero fun mem => ?_
      obtain ⟨x, hx, zero⟩ := Multiset.mem_map.1 mem
      exact Gammaℝ_ne_zero_of_re_pos (by rw [add_re]; linarith [re x hx]) zero
    have z0 : z ≠ 0 := fun k => by rw [k, zero_re] at one; linarith
    have z1 : z - 1 ≠ 0 := fun k => by rw [sub_eq_zero.1 k, one_re] at one; linarith
    have c0 : (C : ℂ) ^ (z / 2) ≠ 0 := fun k => pos.ne' (ofReal_eq_zero.1 ((cpow_eq_zero_iff _ _).1 k).1)
    simp only [Multiset.prod_map_inv, gamma, Multiset.map_replicate, Multiset.prod_replicate, ofReal_zero, zero_mul, sub_zero, map_div₀, map_mul,
      map_inv₀, conj_gamma, shift, ← cpow_conj_of_pos pos.le, map_pow, map_sub, map_one, conj_conj, map_ofNat] at e
    rwa [div_left_inj' (mul_ne_zero c0 (pow_ne_zero _ (mul_ne_zero z0 z1))), mul_left_inj' (inv_ne_zero g)] at e
  have diff' : Differentiable ℂ fun z => conj (Λ (conj z + w / 2)) := fun z => by
    have := (diff (conj z)).conj_conj
    rwa [conj_conj] at this
  have all := AnalyticOnNhd.eq_of_eventuallyEq (z₀ := 2) (fun z _ => diff'.analyticAt z) (fun z _ => diff.analyticAt z)
    (mem_of_superset ((isOpen_lt continuous_const continuous_re).mem_nhds (show (1 : ℝ) < (2 : ℂ).re by norm_num)) right)
  have fe (s : ℂ) : Λ s = η * Λ (w + 1 - s) := by
    have a := eq (s - w / 2)
    have b := congrFun all (1 - (s - w / 2))
    simp only [sub_add_cancel] at a
    rw [map_sub, map_one] at b
    rw [a, b]
    exact congrArg (η * Λ ·) (by ring)
  refine ⟨mul_self_eq_one_iff.1 ?_, fe⟩
  have ne : Λ (w / 2) ≠ 0 := fun k => by
    have := h.zeros _ k
    rw [← Factor.half, ofReal_re] at this
    linarith
  have a := fe (w / 2)
  rw [fe (w + 1 - w / 2), sub_sub_cancel, ← mul_assoc] at a
  exact (mul_eq_right₀ ne).1 a.symm

theorem growth (grand : GrandRiemannWithPoles) (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) {A : AutomorphicTensorProduct.Isob F} (unit : AutomorphicTensorProduct.Unit (Factor.twist A w)) (eq : D.linv = LocalLanglandsTheory.localLFactorInv A)
    (h : IsCompleted D w (Multiset.replicate m 0) C η Λ) : ∃ L : ℂ → ℂ, Differentiable ℂ L ∧ RankinSelbergTheory.Poly L ∧ (∀ s : ℂ, (w + 1 : ℝ) / 2 < s.re → L s ≠ 0) ∧
      ∀ s : ℂ, (w : ℝ) / 2 + 1 < s.re → HasProd (fun v => (D.linv v s)⁻¹) (L s / (s - w / 2 - 1) ^ m) := by
  obtain ⟨-, one, f, diff, poly, ne, prod⟩ := grand F _ unit
  obtain ⟨μ, -, done⟩ := h.completes
  simp only [eq, ← Factor.linv_twist_eq_shift S] at done
  have re (s : ℂ) : (s - w / 2).re = s.re - w / 2 := by rw [← Factor.half, sub_re, ofReal_re]
  have im (s : ℂ) : (s - w / 2).im = s.im := by rw [← Factor.half, sub_im, ofReal_im, sub_zero]
  rw [← one _ _ _ _ _ done fun s k e => by
    have := h.zeros _ k
    rw [← Factor.half, add_re, ofReal_re, e] at this
    linarith] at prod
  refine ⟨fun s => f (s - w / 2), diff.comp (differentiable_id.sub_const _), fun a b => ?_, fun s k => ne _ (by rw [re]; linarith), fun s k => ?_⟩
  · obtain ⟨B, N, bound⟩ := poly (a - w / 2) (b - w / 2)
    exact ⟨B, N, fun s lo hi => im s ▸ bound _ (by rw [re]; linarith) (by rw [re]; linarith)⟩
  · simpa only [eq, Factor.linv_twist_eq_shift S, sub_add_cancel, Multiset.map_replicate, Multiset.prod_replicate, ofReal_zero, zero_mul, sub_zero]
      using prod (s - w / 2) (by rw [re]; linarith)

end MainClauses.ArithmeticGeometry.Variety

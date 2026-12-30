import Mathlib
import Gln.ZilberPink.ModularEffective.Defs
import Gln.ZilberPink.ModularEffective.Germs.Taylor
import Gln.ZilberPink.ModularEffective.Germs.Germ
import Gln.ZilberPink.ModularEffective.Logarithms.ModularPolynomial
import Gln.ZilberPink.Modular.Reduction.Rationality

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularEffective.A

open Filter Topology MvPolynomial ZilberPinkModular

theorem sol (y : Fin 4 → ℂ) (hQ : y 2 ≠ 0) (hR : y 3 ≠ 0) (h : y 2 ^ 3 ≠ y 3 ^ 2) :
    ∃ (z : ℂ → ℂ) (Y : ℂ → Fin 4 → ℂ) (a b c d : ℂ), Y (y 0) = y ∧ a * d - b * c ≠ 0 ∧ ∀ᶠ T in 𝓝 (y 0),
      0 < (z T).im ∧ DifferentiableAt ℂ z T ∧ (∀ e, HasDerivAt (fun u => Y u e) (rv (Y T) e) T) ∧ Y T 0 = T ∧
      modularJComplex (z T) = 1728 * Y T 2 ^ 3 / (Y T 2 ^ 3 - Y T 3 ^ 2) ∧ c * z T + d ≠ 0 ∧ T * (c * z T + d) = a * z T + b := by
  obtain ⟨τ, hτ⟩ := ZilberPinkModularCurves.J.J2_holds (1728 * y 2 ^ 3 / (y 2 ^ 3 - y 3 ^ 2))
  have hp : 0 < (τ : ℂ).im := τ.im_pos
  obtain ⟨j1, j2⟩ := yv_discriminant_ne_zero_and_j_eq hp
  rw [show modularJComplex τ = _ from (dif_pos hp).trans hτ, div_eq_div_iff (sub_ne_zero.2 h) j1] at j2
  generalize (τ : ℂ) = p at hp j1 j2
  have j3 : y 2 ^ 3 * yv p 3 ^ 2 = y 3 ^ 2 * yv p 2 ^ 3 := by linear_combination (-1 / 1728) * j2
  have h6 : yv p 3 ≠ 0 := fun h0 => j1 (by
    rw [h0, zero_pow two_ne_zero, mul_zero] at j3
    rw [h0, (mul_eq_zero.1 j3.symm).resolve_left (pow_ne_zero _ hR)]; simp)
  have h4 : yv p 2 ≠ 0 := fun h0 => mul_ne_zero (pow_ne_zero 3 hQ) (pow_ne_zero 2 h6) (by rw [j3, h0]; simp)
  obtain ⟨w, w0, w2, w3⟩ : ∃ w : ℂ, w ≠ 0 ∧ w ^ 2 * yv p 2 = y 2 ∧ w ^ 3 * yv p 3 = y 3 := by
    refine ⟨y 3 * yv p 2 / (y 2 * yv p 3), div_ne_zero (mul_ne_zero hR h4) (mul_ne_zero hQ h6), ?_, ?_⟩
    · field_simp
      linear_combination -j3
    · field_simp
      linear_combination -j3
  obtain ⟨κ, hκ⟩ : ∃ κ : ℂ, κ = 2 * Real.pi * Complex.I / 12 := ⟨_, rfl⟩
  have κ0 : κ ≠ 0 := by simp [hκ]
  obtain ⟨e, he⟩ : ∃ e, e = y 1 - w * yv p 1 := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℂ → ℂ, ρ = fun T => (1 - e * (T - y 0))⁻¹ := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : ℂ → ℂ, z = fun T => p + w / κ * ((T - y 0) * ρ T) := ⟨_, rfl⟩
  have ρ0 : ρ (y 0) = 1 := by simp [hρ]
  have z0 : z (y 0) = p := by simp [hz]
  have h1 : ∀ᶠ T in 𝓝 (y 0), ρ T * (1 - e * (T - y 0)) = 1 ∧ HasDerivAt ρ (e * ρ T ^ 2) T ∧
      HasDerivAt z (w / κ * ρ T ^ 2) T := by
    filter_upwards [(show ContinuousAt (fun T => 1 - e * (T - y 0)) (y 0) by fun_prop).eventually_ne
      (y := 0) (by simp)] with T hT
    have k1 : ρ T * (1 - e * (T - y 0)) = 1 := by rw [hρ]; exact inv_mul_cancel₀ hT
    have k2 : HasDerivAt ρ (e * ρ T ^ 2) T := by
      rw [hρ]
      refine (((((hasDerivAt_id' T).sub_const (y 0)).const_mul e).const_sub 1).fun_inv hT).congr_deriv ?_
      field_simp
    refine ⟨k1, k2, ?_⟩
    rw [hz]
    refine (((((hasDerivAt_id' T).sub_const (y 0)).fun_mul k2).const_mul (w / κ)).const_add p).congr_deriv ?_
    linear_combination (-(w / κ) * ρ T) * k1
  refine ⟨z, fun T => ![T, w * ρ T ^ 2 * yv (z T) 1 + e * ρ T, (w * ρ T ^ 2) ^ 2 * yv (z T) 2,
    (w * ρ T ^ 2) ^ 3 * yv (z T) 3], κ * (1 + e * y 0), y 0 * w - κ * p * (1 + e * y 0), e * κ, w - e * κ * p,
    funext fun i => by fin_cases i <;> simp [ρ0, z0, he, w2, w3], fun h0 => mul_ne_zero κ0 w0 (by
      linear_combination h0), ?_⟩
  filter_upwards [h1, h1.self_of_nhds.2.2.continuousAt.eventually
    (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds (show 0 < (z _).im from z0 ▸ hp))] with T ⟨k1, k2, k3⟩ k4
  have k5 : ∀ i, HasDerivAt (fun u => yv (z u) i) (rv (yv (z T)) i * (w * ρ T ^ 2)) T := fun i =>
    ((hasDerivAt_yv_ramanujan k4 i).comp T k3).congr_deriv (by rw [← hκ]; field_simp)
  have k6 := (k2.fun_pow 2).const_mul w
  have k7 : w * ρ T ≠ 0 := mul_ne_zero w0 (left_ne_zero_of_mul_eq_one k1)
  have k8 : κ * (z T - p) = w * ((T - y 0) * ρ T) := by rw [hz]; field_simp; ring
  refine ⟨k4, k3.differentiableAt, fun i => ?_, rfl, ?_, fun h0 => k7 ?_, ?_⟩
  · fin_cases i
    · exact hasDerivAt_id' T
    · exact ((k6.fun_mul (k5 1)).fun_add (k2.const_mul e)).congr_deriv (by simp [rv]; ring)
    · exact ((k6.fun_pow 2).fun_mul (k5 2)).congr_deriv (by simp [rv]; ring)
    · exact ((k6.fun_pow 3).fun_mul (k5 3)).congr_deriv (by simp [rv]; ring)
  · have k9 := mul_ne_zero k7 (left_ne_zero_of_mul_eq_one k1)
    rw [(yv_discriminant_ne_zero_and_j_eq k4).2, ← mul_div_mul_left _ _ (pow_ne_zero 6 k9)]
    congr 1 <;> simp <;> ring
  · linear_combination h0 - e * k8 + w * k1
  · linear_combination (e * T - 1 - e * y 0) * k8 - w * (T - y 0) * k1

theorem relation_mobius (a b c d : Fin 2 → ℂ) (h : ∀ i, a i * d i - b i * c i ≠ 0) (H : MvPolynomial (Fin 2) ℂ) (hH : H ≠ 0) :
    ∃ H' : MvPolynomial (Fin 2) ℂ, H' ≠ 0 ∧ ∀ z T : Fin 2 → ℂ, (∀ i, T i * (c i * z i + d i) = a i * z i + b i) →
      eval T H = 0 → eval z H' = 0 := by
  have key : ∀ H : MvPolynomial (Fin 2) ℂ, ∃ (n : ℕ) (H' : MvPolynomial (Fin 2) ℂ), ∀ z T : Fin 2 → ℂ,
      (∀ i, T i * (c i * z i + d i) = a i * z i + b i) → eval z H' = (∏ i, (c i * z i + d i)) ^ n * eval T H := by
    intro H
    induction H using MvPolynomial.induction_on with
    | C u => exact ⟨0, C u, by simp⟩
    | add p q hp hq =>
      obtain ⟨n, p', hp⟩ := hp
      obtain ⟨m, q', hq⟩ := hq
      refine ⟨n + m, p' * (∏ i, (C (c i) * X i + C (d i))) ^ m + q' * (∏ i, (C (c i) * X i + C (d i))) ^ n,
        fun z T e => ?_⟩
      simp only [map_add, map_mul, map_pow, map_prod, eval_C, eval_X, hp z T e, hq z T e]
      ring
    | mul_X p k hp =>
      obtain ⟨n, p', hp⟩ := hp
      refine ⟨n + 1, p' * ((C (a k) * X k + C (b k)) * ∏ i ∈ Finset.univ.erase k, (C (c i) * X i + C (d i))),
        fun z T e => ?_⟩
      simp only [map_add, map_mul, map_prod, eval_C, eval_X, hp z T e, ← e k]
      rw [mul_assoc (T k), Finset.mul_prod_erase _ (fun i => c i * z i + d i) (Finset.mem_univ k)]
      ring
  obtain ⟨n, H', k⟩ := key H
  refine ⟨H', fun h0 => hH (funext_set (fun i => {a i / c i}ᶜ)
    (fun i => (Set.finite_singleton _).infinite_compl) fun T hT => ?_), fun z T e h0 => by rw [k z T e, h0, mul_zero]⟩
  have h1 : ∀ i, a i - c i * T i ≠ 0 := fun i h2 => by
    by_cases hc : c i = 0
    · exact h i (by linear_combination d i * h2 + (d i * T i - b i) * hc)
    · exact hT i trivial (by rw [Set.mem_singleton_iff, eq_div_iff hc]; linear_combination -h2)
  have h2 := k (fun i => (d i * T i - b i) / (a i - c i * T i)) T fun i => by
    linear_combination -div_mul_cancel₀ (d i * T i - b i) (h1 i)
  rw [h0, map_zero] at h2
  refine ((mul_eq_zero.1 h2.symm).resolve_left (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun i _ h3 => h i ?_))).trans
    (map_zero _).symm
  linear_combination (a i - c i * T i) * h3 - c i * div_mul_cancel₀ (d i * T i - b i) (h1 i)

theorem exists_modRel_le_totalDegree (C : IntermediateField ℚ ℂ) (D : Derivation C ℂ ℂ) (t P Q R : Fin 2 → ℂ) (H G : MvPolynomial (Fin 2) C)
    (h : ∀ i, D (t i) ≠ 0 ∧ Ram D (t i) (P i) (Q i) (R i)) (h1 : D (t 0) = 1) (hH : H ≠ 0) (hG : G ≠ 0)
    (Ht : aeval t H = 0) (Gx : aeval (jInvariantOfEisenstein Q R) G = 0) : ∃ N ≤ G.totalDegree, ZilberPinkModularCurves.ModRel N (jInvariantOfEisenstein Q R 0) (jInvariantOfEisenstein Q R 1) := by
  have ind : AlgebraicIndependent C fun i : ({0} : Finset (Fin 2)) => t i :=
    closed _ Empty.elim (fun a => a.elim) algebraicIndependent_empty_type fun F hF i _ => by
      have := derivation_aeval_eq_sum_pderiv D (fun i : ({0} : Finset (Fin 2)) => t i) F
      rw [hF, map_zero, Fintype.sum_subsingleton _ i] at this
      exact (mul_eq_zero.1 this.symm).resolve_right (h i).1
  have dep : ¬ AlgebraicIndependent C t := fun hi => hH (algebraicIndependent_iff.1 hi H Ht)
  obtain ⟨F, F0, F1⟩ : ∃ F : MvPolynomial (Fin 2) C, aeval t F = 0 ∧ aeval t (pderiv 1 F) ≠ 0 := by
    by_contra! hc
    refine dep (closed t _ Subtype.val_injective ind fun F hF i hi => ?_)
    fin_cases i
    · exact absurd ⟨⟨0, by simp⟩, rfl⟩ hi
    · exact hc F hF
  obtain ⟨θ, θ1, θ2, θ3⟩ := germs t {0} ind (fun i => by
    fin_cases i
    · exact isAlgebraic_algebraMap (⟨t 0, IntermediateField.subset_adjoin _ _ ⟨⟨0, by simp⟩, rfl⟩⟩ :
        IntermediateField.adjoin C (Set.range fun i : ({0} : Finset (Fin 2)) => t i))
    · refine IntermediateField.isAlgebraic_adjoin_iff.2 (by_contra fun ht => dep ?_)
      convert ((ind.option_iff_transcendental (t 1)).2 ht).comp ![some ⟨0, by simp⟩, none] (by decide) using 1
      exact funext fun k => by fin_cases k <;> rfl) (fun i u => t i + u) fun i => ⟨by fun_prop, by simp⟩
  have hQ : ∀ i, Q i ≠ 0 := fun i h0 => by
    obtain ⟨a, b, -, c, -⟩ := h i
    rw [h0] at b c
    rw [map_zero, zero_eq_mul, or_iff_right a] at c
    exact b (by rw [show R i = 0 by linear_combination (-1 / 4) * c]; simp)
  have hR : ∀ i, R i ≠ 0 := fun i h0 => by
    obtain ⟨a, -, -, -, c⟩ := h i
    rw [h0, map_zero, zero_eq_mul, or_iff_right a] at c
    exact pow_ne_zero 2 (hQ i) (by linear_combination (-1 / 6) * c)
  choose z Y a b c d s1 s2 s3 using fun i => sol ![t i, P i, Q i, R i] (hQ i) (hR i) (h i).2.1
  have ev := fun i => (show Tendsto (θ i) (𝓝 0) (𝓝 (t i)) from (θ1 i).2 ▸ (θ1 i).1.continuousAt).eventually (s3 i)
  have an := fun i => (θ1 i).1.eventually_analyticAt
  have θt : (fun i => θ i 0) = t := funext fun i => (θ1 i).2
  let f : Fin 2 × Fin 4 → ℂ → ℂ := fun p u => Y p.1 (θ p.1 u) p.2
  have f0 : ∀ i, Y i (θ i 0) = ![t i, P i, Q i, R i] := fun i => by rw [(θ1 i).2]; exact s1 i
  have fd : ∀ p, ∀ᶠ u in 𝓝 (0 : ℂ), HasDerivAt (f p) (rv (Y p.1 (θ p.1 u)) p.2 * deriv (θ p.1) u) u := fun p => by
    filter_upwards [ev p.1, an p.1] with u k1 k2 using (k1.2.2.1 p.2).comp u k2.differentiableAt.hasDerivAt
  have fa : ∀ p, AnalyticAt ℂ (f p) 0 := fun p =>
    Complex.analyticAt_iff_eventually_differentiableAt.2 ((fd p).mono fun _ k => k.differentiableAt)
  have iθ : ∀ i, IsGeneratedGerm C f (θ i) := fun i => (IsGeneratedGerm.gen (i, 0)).congr ((ev i).mono fun _ k => k.2.2.2.1)
  have d0 : deriv (θ 0) =ᶠ[𝓝 0] fun _ => 1 := (θ2 ⟨0, by simp⟩).deriv.mono fun u k => by simpa using k
  have i1 := IsGeneratedGerm.aeval iθ (pderiv 1 F)
  have d1 : ∀ᶠ u in 𝓝 (0 : ℂ), aeval (fun i => θ i u) (pderiv 0 F) + aeval (fun i => θ i u) (pderiv 1 F) *
      deriv (θ 1) u = 0 := by
    filter_upwards [d0, eventually_all.2 an, (θ3 F F0).eventually_nhds] with u k1 k2 k3
    simpa [k1] using chain0 (fun i => (k2 i).differentiableAt.hasDerivAt) k3
  have dθ : ∀ i, D (t i) = deriv (θ i) 0 ∧ IsGeneratedGerm C f (deriv (θ i)) := Fin.forall_fin_two.2
    ⟨⟨h1.trans d0.self_of_nhds.symm, (IsGeneratedGerm.nat 1).congr (d0.mono fun u k => by simp [k])⟩, by
      have k1 := derivation_aeval_eq_sum_pderiv D t F
      have k2 := d1.self_of_nhds
      rw [F0, map_zero, Fin.sum_univ_two, h1] at k1
      rw [θt] at k2
      exact mul_left_cancel₀ F1 (by linear_combination -k1 - k2),
    ((IsGeneratedGerm.aeval iθ (pderiv 0 F)).neg.mul (i1.inv (θt ▸ F1))).congr (by
      filter_upwards [d1, (i1.an fa).continuousAt.eventually_ne (θt ▸ F1)] with u k1 k2
      rw [mul_inv_eq_iff_eq_mul₀ k2]
      linear_combination -k1)⟩
  have hf : ∀ p, AnalyticAt ℂ (f p) 0 ∧ D (f p 0) = deriv (f p) 0 ∧ IsGeneratedGerm C f (deriv (f p)) := by
    rintro ⟨i, e⟩
    refine ⟨fa _, ?_, (IsGeneratedGerm.mul (g := fun u => rv (Y i (θ i u)) e) ?_ (dθ i).2).congr
      ((fd (i, e)).mono fun u k => k.deriv.symm)⟩
    · rw [(fd (i, e)).self_of_nhds.deriv, ← (dθ i).1]
      obtain ⟨-, -, r1, r2, r3⟩ := h i
      simp only [f, f0]
      fin_cases e <;> simp [rv, r1, r2, r3, mul_comm]
    · have g1 := IsGeneratedGerm.gen (C := C) (f := f) (i, 1)
      have g2 := IsGeneratedGerm.gen (C := C) (f := f) (i, 2)
      have g3 := IsGeneratedGerm.gen (C := C) (f := f) (i, 3)
      fin_cases e
      · exact (IsGeneratedGerm.nat 1).congr (Eventually.of_forall fun u => by simp [rv])
      · exact (g1.pow 2).sub g2
      · exact (IsGeneratedGerm.nat 4).mul ((g1.mul g2).sub g3)
      · exact (IsGeneratedGerm.nat 6).mul ((g1.mul g3).sub (g2.pow 2))
  have x0 : ∀ i, modularJComplex (z i (θ i 0)) = jInvariantOfEisenstein Q R i := fun i => by rw [(ev i).self_of_nhds.2.2.2.2.1, f0]; rfl
  have ix : ∀ i, IsGeneratedGerm C f fun u => modularJComplex (z i (θ i u)) := fun i =>
    (((IsGeneratedGerm.nat 1728).mul ((IsGeneratedGerm.gen (i, 2)).pow 3)).mul ((((IsGeneratedGerm.gen (i, 2)).pow 3).sub ((IsGeneratedGerm.gen (i, 3)).pow 2)).inv
      (by simpa [f, f0, sub_eq_zero] using (h i).2.1))).congr ((ev i).mono fun u k => k.2.2.2.2.1.symm)
  have za : ∀ i, AnalyticAt ℂ (fun u => z i (θ i u)) 0 := fun i => Complex.analyticAt_iff_eventually_differentiableAt.2 (by
    filter_upwards [ev i, an i] with u k1 k2 using k1.2.1.comp u k2.differentiableAt)
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff_ball.1 ((eventually_all.2 fun i => (ev i).and
    ((za i).eventually_analyticAt.and ((ix i).an fa).eventually_analyticAt)).and ((θ3 H Ht).and
      ((IsGeneratedGerm.aeval ix G).zero D hf (by simpa only [x0] using Gx))))
  have aZ : ∀ i, AnalyticOnNhd ℂ (fun u => z i (θ i u)) (Metric.ball 0 δ) := fun i u hu => ((hb u hu).1 i).2.1
  have inj := map_injective (σ := Fin 2) (algebraMap C ℂ) (algebraMap C ℂ).injective
  obtain ⟨H', k1, k2⟩ := relation_mobius a b c d s2 (map (algebraMap C ℂ) H) ((map_ne_zero_iff _ inj).2 hH)
  have nc : ∀ i, ∃ s s', (ModularTori.ArcRestriction.arc hδ _ (aZ i)).1 s ≠ (ModularTori.ArcRestriction.arc hδ _ (aZ i)).1 s' := fun i => by
    by_contra! hc
    obtain ⟨v, hv⟩ : ∃ v, ∀ᶠ u in 𝓝 (0 : ℂ), z i (θ i u) = v :=
      ⟨_, (ModularTori.ArcRestriction.arc_iff hδ _ (aZ i) (z i (θ i ((δ * (1 / 2 : ℝ) : ℝ) : ℂ)))).1 fun s => by
        simpa [ModularTori.ArcRestriction.arc] using hc s ⟨1 / 2, by norm_num⟩⟩
    refine (h i).1 ((dθ i).1.trans ((hasDerivAt_const 0 ((a i * v + b i) / (c i * v + d i))).congr_of_eventuallyEq
      ?_).deriv)
    filter_upwards [hv, ev i] with u k3 k4
    rw [← k3]
    exact eq_div_of_mul_eq k4.2.2.2.2.2.1 k4.2.2.2.2.2.2
  have hm := fun s : Z.OpenUnitInterval => hb _ (ModularTori.ArcRestriction.mem_ball hδ s.2)
  have e2 : ∀ v : Fin 2 → ℂ, ![v 0, v 1] = v := fun v => funext fun k => by fin_cases k <;> rfl
  obtain ⟨N, n1, n2⟩ := Z.T1_of Z.UltrafilterGermLemmas.R3b_holds _ _ (ModularTori.ArcRestriction.arc hδ _ (aZ 0)).2 (ModularTori.ArcRestriction.arc hδ _ (aZ 1)).2
    (fun s => ((hm s).1 0).1.1) (fun s => ((hm s).1 1).1.1) (nc 0) (nc 1) H' (map (algebraMap C ℂ) G) k1
    ((map_ne_zero_iff _ inj).2 hG) (fun s => (congrArg (eval · H') (e2 fun i => z i (θ i _))).trans
      (k2 _ _ (fun i => ((hm s).1 i).1.2.2.2.2.2.2) ((eval_map ..).trans (hm s).2.1)))
    fun s => (congrArg (eval · _) (e2 fun i => modularJComplex (z i (θ i _)))).trans ((eval_map ..).trans (hm s).2.2)
  obtain ⟨Φ, -, hΦ⟩ := phi_holds N (Nat.pos_of_ne_zero fun h0 =>
    ZilberPinkModularCurves.not_modRel_zero _ _ (h0 ▸ n2 ⟨1 / 2, by norm_num⟩))
  refine ⟨N, n1.trans ((degreeOf_le_totalDegree _ _).trans (Finset.sup_mono (support_map_subset _ _))), (hΦ _ _).1 ?_⟩
  have k3 := (ModularTori.ArcRestriction.arc_iff hδ (fun u => aeval (fun i => modularJComplex (z i (θ i u))) Φ) (fun u hu =>
    Z.ArcsAndGenericRelations.analytic_aeval _ u (fun i => ((hb u hu).1 i).2.2) Φ) 0).1 fun s =>
      (congrArg (aeval · Φ) (e2 _).symm).trans ((hΦ _ _).2 (n2 s))
  simpa only [x0, e2] using k3.self_of_nhds

end ModularEffective.A

theorem ModularEffective.rat_holds : ModularEffective.TaylorExpansionProperty → ModularEffective.RationalStatement := by
  intro _ C D t P Q R H G h
  refine ModularEffective.A.exists_modRel_le_totalDegree C ((D (t 0))⁻¹ • D) t P Q R H G (fun i => ?_) (inv_mul_cancel₀ (h 0).1)
  obtain ⟨a, b, r1, r2, r3⟩ := h i
  refine ⟨mul_ne_zero (inv_ne_zero (h 0).1) a, b, ?_, ?_, ?_⟩ <;>
    simp only [Derivation.smul_apply, smul_eq_mul, r1, r2, r3, mul_assoc]

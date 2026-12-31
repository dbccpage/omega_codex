import Gln.Motives.AbelianVarieties.ClassicalResults.Motives.HalfTwist.Defs
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.MvPolynomial.Homogeneous

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.HalfTwist₂
open Filter Topology Metric MvPolynomial

theorem poly_eq_zero_of_eventually {n : ℕ} (Q : MvPolynomial (Fin n) ℂ) (y : Fin n → ℂ)
    (h : ∀ᶠ w in 𝓝 y, eval w Q = 0) : Q = 0 := by
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 h
  refine MvPolynomial.funext_set (fun i => ball (y i) ε) (fun i => infinite_of_mem_nhds (y i) (ball_mem_nhds _ hε))
    fun x hx => ?_
  rw [map_zero]
  exact hb (by rwa [ball_pi _ hε])

theorem coeff_eq_zero_of_eventually {n d : ℕ} (b : (Fin n → Fin d) → ℂ) (y : Fin n → ℂ)
    (h : ∀ᶠ w in 𝓝 y, ∑ α, b α * ∏ j, w j ^ (α j : ℕ) = 0) : b = 0 := by
  classical
  let e : (Fin n → Fin d) → Fin n →₀ ℕ := fun α => Finsupp.equivFunOnFinite.symm fun j => α j
  have he : Function.Injective e := fun α β h =>
    funext fun j => Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective h) j)
  have := poly_eq_zero_of_eventually (∑ α, monomial (e α) (b α)) y (h.mono fun w hw => by
    rw [map_sum, ← hw]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [eval_monomial, Finsupp.prod_fintype _ _ (by simp)]
    rfl)
  funext β
  have h2 := congrArg (fun p : MvPolynomial (Fin n) ℂ => p.coeff (e β)) this
  simpa [coeff_sum, coeff_monomial, he.eq_iff] using h2

theorem exists_coordinates {n : ℕ} {ι : Type} [Fintype ι] {θ : ι → (Fin n → ℂ) → ℂ} {x : Fin n → ℂ} {i₀ : ι}
    (hθ : ∀ i, AnalyticAt ℂ (θ i) x) (h0 : θ i₀ x ≠ 0) (hI : Imm θ x) :
    ∃ (A : Fin n → ι → ℂ) (y : Fin n → ℂ), map (fun w j => (∑ i, A j i * θ i w) / θ i₀ w) (𝓝 x) = 𝓝 y := by
  classical
  let ψ : (Fin n → ℂ) → ι → ℂ := fun w i => θ i w / θ i₀ w
  have hψi : ∀ i, AnalyticAt ℂ (fun w => ψ w i) x := fun i => (hθ i).fun_div (hθ i₀) h0
  have hψ := hasStrictFDerivAt_pi.2 fun i => (hψi i).hasStrictFDerivAt
  set D := ContinuousLinearMap.pi fun i => fderiv ℂ (fun w => ψ w i) x with hD
  have hker : LinearMap.ker (D : (Fin n → ℂ) →ₗ[ℂ] ι → ℂ) = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun v hv => hI v (fderiv ℂ (θ i₀) x v / θ i₀ x) fun i => ?_
    have hvi : fderiv ℂ (fun w => ψ w i) x v = 0 := congrFun hv i
    have he : θ i =ᶠ[𝓝 x] fun w => ψ w i * θ i₀ w :=
      ((hθ i₀).continuousAt.eventually_ne h0).mono fun w hw => (div_mul_cancel₀ _ hw).symm
    rw [he.fderiv_eq, fderiv_fun_mul (hψi i).differentiableAt (hθ i₀).differentiableAt]
    simp only [_root_.add_apply, _root_.smul_apply, hvi, smul_eq_mul]
    simp only [ψ]
    ring
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _ hker
  have h1 := (LinearMap.toContinuousLinearMap g).hasStrictFDerivAt.comp x hψ
  have h2 := h1.map_nhds_eq_of_surj (LinearMap.range_eq_top.2 fun v => ⟨v, LinearMap.congr_fun hg v⟩)
  refine ⟨LinearMap.toMatrix' g, _, Eq.trans ?_ h2⟩
  congr 1
  funext w j
  change _ = g (ψ w) j
  rw [← LinearMap.toMatrix'_mulVec, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => mul_div_assoc _ _ _

theorem stDegree (hDim : StDim) : StDegree := by
  intro n B K ι _ θ 𝓡 hB hK hKB hθ hne ⟨x₀, hx₀, hI⟩ hR hθR
  classical
  obtain ⟨C₀, hC₀⟩ := hDim n B K (fun x => ‖fun i => θ i x‖) hB hK hKB
    (continuousOn_pi.2 fun i => (hθ i).continuousOn).norm fun x hx => by
      obtain ⟨i, hi⟩ := hne x hx
      exact norm_pos_iff.2 fun h => hi (congrFun h i)
  obtain ⟨i₀, hi₀⟩ := hne x₀ hx₀
  obtain ⟨A, y, hA⟩ := exists_coordinates (fun i => hθ i x₀ hx₀) hi₀ hI
  obtain ⟨N, hN⟩ : ∃ N, N = C₀ * (n + 1) ^ n := ⟨_, rfl⟩
  refine ⟨N, fun e G H hG hH hGH => ?_⟩
  obtain ⟨d, hd⟩ : ∃ d, d = e * N := ⟨_, rfl⟩
  let m : (Fin n → Fin (d + 1)) → MvPolynomial ι ℂ := fun α =>
    ∏ j, (∑ i, C (A j i) * X i) ^ (α j : ℕ) * X i₀ ^ (d - α j)
  have hm (α) : (m α).IsHomogeneous (n * d) := by
    have := IsHomogeneous.prod Finset.univ
      (fun j => ((∑ i, C (A j i) * X i) ^ (α j : ℕ) * X i₀ ^ (d - α j) : MvPolynomial ι ℂ)) (fun _ => d) fun j _ => by
        have h := ((IsHomogeneous.sum Finset.univ (fun i => (C (A j i) * X i : MvPolynomial ι ℂ)) 1 fun i _ =>
          (isHomogeneous_X ℂ i).C_mul _).pow (α j)).mul ((isHomogeneous_X ℂ i₀).pow (d - α j))
        have := (α j).2
        rwa [show 1 * (α j : ℕ) + 1 * (d - α j) = d by omega] at h
    simpa using this
  have hev (α) (u : ι → ℂ) : eval u (m α) = ∏ j, (∑ i, A j i * u i) ^ (α j : ℕ) * u i₀ ^ (d - α j) := by
    simp [m]
  have hsc (α) (c : ℂ) (u : ι → ℂ) : eval (fun i => c * u i) (m α) = c ^ (n * d) * eval u (m α) := by
    rw [hev, hev, show c ^ (n * d) = ∏ _j : Fin n, c ^ d by simp [← pow_mul, mul_comm], ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    have h1 : ∑ i, A j i * (c * u i) = c * ∑ i, A j i * u i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    have h2 : c ^ d = c ^ (α j : ℕ) * c ^ (d - α j) := by
      have := (α j).2
      rw [← pow_add]; congr 1; omega
    rw [h1, h2, mul_pow, mul_pow]; ring
  obtain ⟨a, ha0, ha⟩ := hC₀ (n * d + d) (Fin (N + 1) × (Fin n → Fin (d + 1)))
    (fun z x => eval (θ · x) (m z.2) * G x ^ (z.1 : ℕ) * H x ^ (N - z.1))
    (fun z x hx => by
      simp only [hev]
      exact ((Finset.analyticAt_fun_prod _ fun j _ => ((Finset.analyticAt_fun_sum _ fun i _ =>
        analyticAt_const.fun_mul (hθ i x hx)).fun_pow _).fun_mul ((hθ i₀ x hx).fun_pow _)).fun_mul
        ((hG x hx).fun_pow _)).fun_mul ((hH x hx).fun_pow _))
    (fun x hx => by
      obtain ⟨x', hx', c, hc⟩ := hR x hx
      have h1 : (fun i => θ i x) = fun i => c * θ i x' := funext (hθR _ _ _ hc)
      refine ⟨x', hx', c, by rw [h1, ← norm_smul]; rfl, fun z => ?_⟩
      have h2 : c ^ d = (c ^ e) ^ (z.1 : ℕ) * (c ^ e) ^ (N - z.1) := by
        have := z.1.2
        rw [← pow_add, ← pow_mul, show (z.1 : ℕ) + (N - z.1) = N by omega, ← hd]
      rw [h1, hsc, (hGH _ _ _ hc).1, (hGH _ _ _ hc).2, pow_add, h2, mul_pow, mul_pow]; ring)
    (by
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
      calc C₀ * (n * d + d + 1) ^ n ≤ C₀ * ((n + 1) * (d + 1)) ^ n :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by nlinarith) _)
        _ = N * (d + 1) ^ n := by rw [hN, mul_pow, mul_assoc]
        _ < (N + 1) * (d + 1) ^ n := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (by positivity))
  refine ⟨n * d, fun i => ∑ α, C (a (i, α)) * m α, fun i => IsHomogeneous.sum _ _ _ fun α _ => (hm α).C_mul _, ?_,
    fun x hx => ?_⟩
  · by_contra hcon
    push Not at hcon
    refine ha0 (funext fun z => congrFun (coeff_eq_zero_of_eventually (fun α => a (z.1, α)) y ?_) z.2)
    rw [← hA, eventually_map]
    filter_upwards [hB.mem_nhds hx₀, (hθ i₀ x₀ hx₀).continuousAt.eventually_ne hi₀] with w hw hw0
    have h1 := congrArg ((θ i₀ w)⁻¹ ^ (n * d) * ·) (hcon z.1 w hw)
    simp only [map_sum, map_mul, eval_C, mul_zero, Finset.mul_sum] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [mul_left_comm, ← hsc, hev]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [inv_mul_cancel₀ hw0, one_pow, mul_one, Finset.sum_div]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  · rw [← ha x hx, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [map_sum, map_mul, eval_C, Finset.sum_mul]
    exact Finset.sum_congr rfl fun α _ => by ring

end AbelianMotives.ClassicalResults₂.HalfTwist₂

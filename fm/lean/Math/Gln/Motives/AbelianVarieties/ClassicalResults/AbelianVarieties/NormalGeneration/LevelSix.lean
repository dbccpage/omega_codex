import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.NormalGeneration.IntegralCharacteristics

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Cv
open IntegralThetaCharacteristics Filter Topology

theorem kBase_of (hC : CitedThetaStatements) (hP : KProduct) : LevelThreeProductsGenerateLevelSix := by
  obtain ⟨-, -, hS, hB, -⟩ := hC
  intro g τ u u' w f hτ hu hf
  refine mem_of_dual hB (by norm_num) hτ (fun ξ hξ c => ?_) hf
  obtain ⟨t, rfl⟩ : ∃ t, u = w + t := ⟨u - w, by abel⟩
  obtain rfl : u' = w - t := by
    rw [two_nsmul] at hu
    linear_combination (exp := 1) hu
  set k : (Fin g → Fin 2) → ℂ := fun μ => ξ fun z => th 6 (fun i => c i + 3 * (μ i : ℕ)) τ (z + w) with hk
  have h1 : ∀ ν : Fin g → ℤ, ∑ μ : Fin g → Fin 2, k μ * th 6 (fun i => c i + 3 * (μ i : ℕ) + 2 * ν i) τ t = 0 := by
    intro ν
    have h := dual_product hP (e := 3) (a := 1) (b := 1) (by norm_num) one_pos one_pos hτ ξ (c + ν) (-ν) w t
    rw [one_nsmul, hξ _ ⟨_, _, cl_th hS (by norm_num) hτ _ _, cl_th hS (by norm_num) hτ _ _, rfl⟩] at h
    rw [h]
    refine Finset.sum_congr rfl fun μ _ => ?_
    have e1 : (fun i => (c + ν) i + (-ν) i + (3 : ℕ) * (1 : ℕ) * (μ i : ℕ)) = fun i => c i + 3 * (μ i : ℕ) := by
      funext i
      simp only [Pi.add_apply, Pi.neg_apply]
      push_cast
      ring
    have e2 : (fun i => (1 : ℕ) * (c + ν) i - (1 : ℕ) * (-ν) i + (3 : ℕ) * (1 : ℕ) * (1 : ℕ) * (μ i : ℕ)) =
        fun i => c i + 3 * (μ i : ℕ) + 2 * ν i := by
      funext i
      simp only [Pi.add_apply, Pi.neg_apply]
      push_cast
      ring
    rw [e1, e2]
  have h2 : ∀ x, (∑ μ : Fin g → Fin 2, k μ * th 2 (fun i => c i + 3 * (μ i : ℕ)) τ x) * th 1 0 τ (x - 3 • t) = 0 := by
    intro x
    have h3 : ∀ μ : Fin g → Fin 2, th 2 (fun i => c i + 3 * (μ i : ℕ)) τ x * th 1 0 τ (x - 3 • t) =
        ∑ ν : Fin g → Fin 3, th 3 (fun i => c i + 2 * (ν i : ℕ)) τ (x - t) *
          th 6 (fun i => c i + 3 * (μ i : ℕ) + 2 * (ν i : ℕ)) τ t := by
      intro μ
      refine (hP g 1 2 1 (fun i => c i + 3 * (μ i : ℕ)) 0 τ x (x - 3 • t) one_pos two_pos one_pos hτ).trans ?_
      refine Finset.sum_congr rfl fun ν _ => ?_
      congr 1
      · refine (congrFun (th_congr (d := 3) fun i => ⟨(μ i : ℕ), ?_⟩) _).trans (congrArg _ ?_)
        · simp only [Pi.zero_apply]
          push_cast
          ring
        · funext i
          simp only [Pi.sub_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
          push_cast
          ring
      · refine (congrFun (th_congr (d := 6) fun i => ⟨0, ?_⟩) _).trans (congrArg _ ?_)
        · simp only [Pi.zero_apply]
          push_cast
          ring
        · funext i
          simp only [Pi.sub_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
          push_cast
          ring
    simp only [Finset.sum_mul, mul_assoc, h3, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun ν _ => ?_
    simp only [mul_left_comm (k _), ← Finset.mul_sum]
    rw [h1 fun i => (ν i : ℕ), mul_zero]
  obtain ⟨y, hy⟩ : ∃ y, th 1 0 τ y ≠ 0 := by
    by_contra hn
    push Not at hn
    exact one_ne_zero (th_indep hB one_pos hτ (fun _ : Unit => 0) (fun _ _ _ => rfl) (fun _ => 1) (by simp [hn]) ())
  have h4 : AnalyticOnNhd ℂ (fun x => ∑ μ : Fin g → Fin 2, k μ * th 2 (fun i => c i + 3 * (μ i : ℕ)) τ x) Set.univ :=
    Finset.analyticOnNhd_fun_sum _ fun μ _ => analyticOnNhd_const.mul (analytic_th hS two_pos hτ _)
  have h5 : Continuous fun x => th 1 0 τ (x - 3 • t) :=
    (continuousOn_univ.1 (analytic_th hS one_pos hτ 0).continuousOn).comp (continuous_sub_right _)
  have h6 : ∀ᶠ x in 𝓝 (y + 3 • t), th 1 0 τ (x - 3 • t) ≠ 0 :=
    h5.continuousAt.eventually_ne (by rwa [add_sub_cancel_right])
  have h7 := h4.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ (y + 3 • t))
    (h6.mono fun x hx => (mul_eq_zero.1 (h2 x)).resolve_right hx)
  have h8 := th_indep hB two_pos hτ (fun (μ : Fin g → Fin 2) i => c i + 3 * (μ i : ℕ)) (fun μ μ' h => funext fun i =>
    fin_eq_of_dvd (by have := h i; omega)) k (fun x => h7 (Set.mem_univ x)) 0
  simpa [hk] using h8

end AbelianMotives.ClassicalResults₂.Cv

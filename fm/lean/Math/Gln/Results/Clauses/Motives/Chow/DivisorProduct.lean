import Gln.Results.Clauses.Motives.CorrespondenceRing.CompositionSteps
import Gln.Results.Clauses.Motives.Chow.DivisorIntersectionNumbers

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits ReciprocityAllWeights.EtaleCohomologyOfVarieties
open UnitarySimilitudeShimura (Sp spectrumMap₂)

namespace MainClauses.ArithmeticGeometry.Chow

open Degree

theorem st_cap (cup : Cup) (maps : St_maps) (sect : St_section) (_hyper : St_hyper) : St_cap := by
  intro κ _ _ c d T t ht D
  have key : ∀ A : Div t, VeryAmple A → ∃ C : Cycle d t, ∀ (ℓ : ℕ) [Fact ℓ.Prime], (ℓ : κ) ≠ 0 → ∀ (h : Hyper ℓ κ) (w : H ℓ T (2 * d)) (s : C.I → ℚ_[ℓ]),
      (∀ i, primeTrace ℓ d (C.ι i ≫ t) (pull (C.ι i) _ w) = s i • prod d fun _ => h.h d) → letI := C.fin
      primeTrace ℓ (c + d) t (Chow.adicCupProduct _ (by omega) (prod c fun _ => h.cl A) w) = (∑ i, s i) • prod (c + d) fun _ => h.h _ := by
    rintro A ⟨n, e, he, rfl, hA⟩
    obtain ⟨C, hC⟩ := sect κ c d n T e ht
    refine ⟨C, fun ℓ _ hℓ h w s hs => ?_⟩
    rw [hA]
    refine hC ℓ hℓ h w _ ?_
    rw [Cycle.trace, LinearMap.sum_apply, Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ => hs i
  obtain ⟨n, e, he, hez⟩ := ht.2.1
  choose Q hQ hQ' using fun i => exists_keeps maps (D i)
  let a : Div t := FreeAbelianGroup.of ⟨n, e, hez⟩ + ∑ j, Q j
  have ha : ∀ ε : Fin c → Bool, VeryAmple (a + ∑ j, if ε j then D j else 0) := fun ε => by
    rw [add_assoc, ← Finset.sum_add_distrib]
    refine Finset.sum_induction _ Keeps (fun _ _ => Keeps.add) keeps_zero (fun j _ => ?_) _ ⟨n, e, he, hez, fun ℓ _ h => cl_of h _⟩
    split_ifs
    exacts [hQ' j, (hQ j).add keeps_zero]
  choose C hC using fun ε => key _ (ha ε)
  obtain ⟨N, m, hN, hm⟩ := polar (Fin c)
  letI := fun ε => (C ε).fin
  refine ⟨{ I := Σ ε, (C ε).I, Z := fun i => (C i.1).Z i.2, ι := fun i => (C i.1).ι i.2, prime := fun i => (C i.1).prime i.2 },
    fun i => (N : ℚ)⁻¹ * m i.1, fun ℓ _ hℓ h w s hs => ?_⟩
  obtain ⟨μ, hμ⟩ := (cup ℓ).multilinear T c
  have h0 := fun ε => hC ε ℓ hℓ h w (fun i => s ⟨ε, i⟩) fun i => hs ⟨ε, i⟩
  let L : H ℓ T (2 * c) →ₗ[ℚ_[ℓ]] H ℓ (Space κ (c + d)) (2 * (c + d)) := primeTrace ℓ (c + d) t ∘ₗ (Chow.adicCupProduct _ (by omega)).flip w
  have h0' : ∀ ε, L (prod c fun _ => h.cl (a + ∑ j, if ε j then D j else 0)) = (∑ i, s ⟨ε, i⟩) • prod (c + d) fun _ => h.h _ := h0
  have h1 := congrArg L (hm _ _ _ μ (fun z σ => by rw [hμ, hμ, (cup ℓ).symm]) (h.cl a) fun i => h.cl (D i))
  have h2 : ∀ ε : Fin c → Bool, (h.cl a + ∑ j, if ε j then h.cl (D j) else 0) = h.cl (a + ∑ j, if ε j then D j else 0) := fun ε => by
    rw [map_add h.cl a, map_sum h.cl fun j => if ε j then D j else 0]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    exacts [rfl, (map_zero _).symm]
  simp only [h2, hμ, map_smul L, map_sum L, h0', smul_smul, ← Finset.sum_smul] at h1
  have h3 : (∑ i : Σ ε, (C ε).I, (((N : ℚ)⁻¹ * m i.1 : ℚ) : ℚ_[ℓ]) * s i) = (N : ℚ_[ℓ])⁻¹ * ∑ ε, (m ε : ℚ_[ℓ]) * ∑ i, s ⟨ε, i⟩ := by
    rw [Fintype.sum_sigma, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ε _ => ?_
    rw [← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    rfl
  change L _ = (∑ i : Σ ε, (C ε).I, (((N : ℚ)⁻¹ * m i.1 : ℚ) : ℚ_[ℓ]) * s i) • _
  rw [h3, mul_smul, ← h1, inv_smul_smul₀ (Nat.cast_ne_zero.2 hN)]

end MainClauses.ArithmeticGeometry.Chow

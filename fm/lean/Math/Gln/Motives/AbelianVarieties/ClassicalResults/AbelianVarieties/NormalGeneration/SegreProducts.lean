import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.NormalGeneration.ClassicalTheta

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Cv
open ShtukaTheory.Abelian Complex KClassical
open SiegelFamily (IsClassicalThetaFunction)

theorem kSegre_of (hC : CitedThetaStatements) (hB : LevelThreeProductsGenerateLevelSix) (hD : CanonicalToClassicalTheta) : KSegre := by
  obtain ⟨-, -, -, hb, -⟩ := hC
  intro g m Ω χ ϑ hΩ hm hχ hϑ hli
  obtain ⟨τ, L, q, hτ, -, hq, h, h'⟩ := hD g Ω hΩ
  obtain ⟨l, u, hu⟩ := h' 3 χ (by norm_num) hχ
  let f : Fin m → (Fin g → ℂ) → ℂ := fun i z => exp ((3 : ℕ) * q z + l z) * ϑ i (L z)
  have hf : ∀ i, IsClassicalThetaFunction 3 τ u (f i) := fun i => hu _ (hϑ i)
  have hp : ∀ i j z, f i z * f j (-z) = exp (6 * (1 : ℕ) * q z) * (ϑ i (L z) * ϑ j (-L z)) := by
    intro i j z
    simp only [f]
    rw [mul_mul_mul_comm, ← Complex.exp_add, hq, map_neg, map_neg]
    congr 2
    push_cast
    ring
  have hfl : LinearIndependent ℂ f := by
    rw [Fintype.linearIndependent_iff] at hli ⊢
    intro c hc
    refine hli c ?_
    funext v
    obtain ⟨z, rfl⟩ := L.surjective v
    have h4 := congrFun hc z
    simp only [f, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_left_comm (c _),
      ← Finset.mul_sum] at h4 ⊢
    exact (mul_eq_zero.1 h4).resolve_left (Complex.exp_ne_zero _)
  have hs : ∀ φ, IsClassicalThetaFunction 3 τ u φ → ∃ c : Fin m → ℂ, ∀ z, φ z = ∑ i, c i * f i z := by
    intro φ hφ
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (le_span hb hτ (by norm_num) hm hf hfl hφ)
    exact ⟨c, fun z => by simp [← hc]⟩
  refine ⟨fun i => ?_, fun φ hφ => ?_⟩
  · rw [h]
    simp only [← hp]
    exact cl_mul (a := 3) (b := 3) (by simp) (hf i.1) (cl_neg (hf i.2))
  · have h1 : space 3 τ u * space 3 τ (-u) ≤
        Submodule.span ℂ (Set.range fun (i : Fin m × Fin m) z => f i.1 z * f i.2 (-z)) := by
      refine Submodule.mul_le.2 fun a ha b hb => ?_
      obtain ⟨c, hc⟩ := hs a ha
      obtain ⟨c', hc'⟩ := hs (fun z => b (-z)) (by simpa using cl_neg hb)
      refine (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨fun i => c i.1 * c' i.2, ?_⟩
      funext z
      have h2 := hc' (-z)
      rw [neg_neg] at h2
      rw [Pi.mul_apply, hc, h2, Finset.sum_mul_sum, Finset.sum_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1
      (h1 (base_le hB hτ (u := u) (u' := -u) (w := 0) (by simp) ((h 1 φ).1 hφ)))
    refine ⟨c, fun v => ?_⟩
    obtain ⟨z, rfl⟩ := L.surjective v
    have h2 := congrFun hc z
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hp, mul_left_comm (c _) (exp _), ← Finset.mul_sum] at h2
    exact (mul_left_cancel₀ (Complex.exp_ne_zero _) h2).symm

end AbelianMotives.ClassicalResults₂.Cv

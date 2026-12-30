import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.InAbelianSchemes.Basic

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Cv
open ShtukaTheory.Abelian MvPolynomial Pre

variable {R : Type} [CommRing R] {g n : ℕ} {M : Pre R n}

theorem no_zero_near (hM : M.IsModel g) (hN : HomogeneousNullstellensatzInFamily) {L ι : Type} (φ₀ : R →+* Qbar) (υ : L → V n R)
    (H : ι → MvPolynomial (Fin (n + 1)) R) (hH : ∀ j, ∃ e, (H j).IsHomogeneous e)
    (h₀ : ∀ p, p ≠ 0 → M.IsOnCone φ₀ p → (∀ k, lin φ₀ (υ k) p = 0) → ∃ j, eval₂ φ₀ p (H j) ≠ 0) :
    ∃ f, φ₀ f ≠ 0 ∧ ∀ (K : Type) [Field K] (φ : R →+* K), φ f ≠ 0 →
      ∀ p, p ≠ 0 → M.IsOnCone φ p → (∀ k, lin φ (υ k) p = 0) → ∃ j, eval₂ φ p (H j) ≠ 0 := by
  obtain ⟨f, m, hf, hm⟩ := hN.near φ₀ (Sum.elim M.G (Sum.elim (fun k => linearFormPolynomial₂ (υ k)) H))
    (by
      rintro (a | k | j)
      exacts [hM.homog a, ⟨1, isHomogeneous_linearFormPolynomial _⟩, hH j])
    (by
      intro p hp
      by_contra hc
      simp only [not_exists, not_not] at hc
      obtain ⟨j, hj⟩ := h₀ p hp (fun a => hc (.inl a)) fun k => (eval_linearFormPolynomial₂ _ _ _).symm.trans (hc (.inr (.inl k)))
      exact hj (hc (.inr (.inr j))))
  refine ⟨f, hf, fun K _ φ hφ p hp h1 h2 => ?_⟩
  by_contra hc
  simp only [not_exists, not_not] at hc
  have hle : Ideal.span (Set.range (Sum.elim M.G (Sum.elim (fun k => linearFormPolynomial₂ (υ k)) H))) ≤ RingHom.ker (eval₂Hom φ p) := by
    rw [Ideal.span_le]
    rintro _ ⟨a | k | j, rfl⟩
    exacts [h1 a, (eval_linearFormPolynomial₂ _ _ _).trans (h2 k), hc j]
  refine hp (funext fun i => ?_)
  have := hle (hm i)
  rw [RingHom.mem_ker, map_mul, map_pow, eval₂Hom_C, eval₂Hom_X'] at this
  exact eq_zero_of_pow_eq_zero ((mul_eq_zero.1 this).resolve_left hφ)

theorem pencilOpen_of (hM : M.IsModel g) (hN : HomogeneousNullstellensatzInFamily) (hS : RepSmooth M) : PencilOpen M g := by
  intro φ₀ σ τ υ h
  choose ι H hH hU using fun a b : V n R => hS.minors a b υ
  obtain ⟨f₁, hf₁, h₁⟩ := no_zero_near hM hN φ₀ υ (fun b : Bool => linearFormPolynomial₂ (cond b σ τ)) (fun _ => ⟨1, isHomogeneous_linearFormPolynomial _⟩) (by
    intro p h0 h1 h2
    rcases (h p h0 h1 h2).1 with e | e
    · exact ⟨true, by rwa [eval_linearFormPolynomial₂]⟩
    · exact ⟨false, by rwa [eval_linearFormPolynomial₂]⟩)
  obtain ⟨f₂, hf₂, h₂⟩ := no_zero_near hM hN φ₀ υ
    (fun j : Σ i : Fin (n + 1) × Fin (n + 1), ι (Pi.single i.1 1) (Pi.single i.2 1) => H _ _ j.2) (fun j => hH _ _ j.2) (by
    intro p h0 h1 h2
    obtain ⟨i, k, e⟩ := (h p h0 h1 h2).2.1
    obtain ⟨j, hj⟩ := (hU _ _ _ φ₀ p).1 e
    exact ⟨⟨(i, k), j⟩, hj⟩)
  obtain ⟨f₃, hf₃, h₃⟩ := no_zero_near hM hN φ₀ υ (fun j : Option (ι σ τ) => j.elim (linearFormPolynomial₂ σ * linearFormPolynomial₂ τ) (H σ τ))
    (by
      rintro (_ | j)
      exacts [⟨_, (isHomogeneous_linearFormPolynomial σ).mul (isHomogeneous_linearFormPolynomial τ)⟩, hH _ _ j]) (by
    intro p h0 h1 h2
    by_cases e : lin φ₀ σ p * lin φ₀ τ p = 0
    · obtain ⟨j, hj⟩ := (hU _ _ _ φ₀ p).1 ((h p h0 h1 h2).2.2 e)
      exact ⟨some j, hj⟩
    · exact ⟨none, by rwa [Option.elim_none, eval₂_mul, eval_linearFormPolynomial₂, eval_linearFormPolynomial₂]⟩)
  refine ⟨f₁ * f₂ * f₃, by simp [hf₁, hf₂, hf₃], fun K _ φ hφ p h0 h1 h2 => ?_⟩
  simp only [map_mul, ne_eq, mul_eq_zero, not_or] at hφ
  refine ⟨?_, ?_, fun e => ?_⟩
  · obtain ⟨_ | _, hb⟩ := h₁ K φ hφ.1.1 p h0 h1 h2
    · exact .inr (by rwa [eval_linearFormPolynomial₂] at hb)
    · exact .inl (by rwa [eval_linearFormPolynomial₂] at hb)
  · obtain ⟨⟨i, j⟩, hj⟩ := h₂ K φ hφ.1.2 p h0 h1 h2
    exact ⟨i.1, i.2, (hU _ _ K φ p).2 ⟨j, hj⟩⟩
  · obtain ⟨_ | j, hj⟩ := h₃ K φ hφ.2 p h0 h1 h2
    · rw [Option.elim_none, eval₂_mul, eval_linearFormPolynomial₂, eval_linearFormPolynomial₂] at hj
      exact absurd e hj
    · exact (hU _ _ K φ p).2 ⟨j, hj⟩

end AbelianMotives.ClassicalResults₂.Cv

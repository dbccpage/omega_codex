import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.DivisionTower.Defs

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Curves
open ShtukaTheory.Abelian Matrix Polynomial Filter Topology Real

variable (ℓ : ℕ) [Fact ℓ.Prime] (g : ℕ)

theorem lUnit : PatchNullstellensatz ℓ g := by
  intro X P q hq
  let J := MvPolynomial.vanishingIdeal ℚ (P.coord '' {x | P.In x})
  have ren (y : Option (Fin X.m) → Qbar) (f : MvPolynomial (Fin X.m) ℚ) :
      MvPolynomial.aeval y (MvPolynomial.rename some f) = MvPolynomial.aeval (y ∘ some) f := MvPolynomial.aeval_rename ..
  have top : J ⊔ Ideal.span {q} = ⊤ := by
    by_contra ne
    obtain ⟨m, hm, le⟩ := Ideal.exists_le_maximal _ ne
    obtain ⟨y, rfl⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal Qbar hm
    have on : X.IsPointOfBase (y ∘ some) := fun f hf => by
      rw [← ren]
      refine le (Ideal.mem_sup_left ?_) y rfl
      rintro _ ⟨x, hx, rfl⟩
      rw [ren]
      exact hx.1 f hf
    have inv : y none * MvPolynomial.aeval (y ∘ some) P.f = 1 := by
      have mem : MvPolynomial.X none * MvPolynomial.rename some P.f - 1 ∈ J := by
        rintro _ ⟨x, hx, rfl⟩
        rw [map_sub, map_mul, map_one, ren, MvPolynomial.aeval_X, sub_eq_zero]
        exact inv_mul_cancel₀ hx.2
      have := le (Ideal.mem_sup_left mem) y rfl
      rwa [map_sub, map_mul, map_one, ren, MvPolynomial.aeval_X, sub_eq_zero] at this
    have eq : P.coord (y ∘ some) = y := by
      funext i
      cases i with
      | none => exact (eq_inv_of_mul_eq_one_left inv).symm
      | some i => rfl
    refine hq (y ∘ some) ⟨on, right_ne_zero_of_mul_eq_one inv⟩ ?_
    change MvPolynomial.aeval (P.coord (y ∘ some)) q = 0
    rw [eq]
    exact le (Ideal.mem_sup_right (Ideal.mem_span_singleton_self q)) y rfl
  obtain ⟨a, ha, c, hc, sum⟩ := Submodule.mem_sup.1 ((Ideal.eq_top_iff_one _).1 top)
  obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton'.1 hc
  refine ⟨u, fun x hx => ?_⟩
  have zero : P.ev x a = 0 := ha _ ⟨x, hx, rfl⟩
  rw [← (P.ev x).map_one, ← sum, map_add, zero, zero_add]

end AbelianMotives.ClassicalResults₂.Curves

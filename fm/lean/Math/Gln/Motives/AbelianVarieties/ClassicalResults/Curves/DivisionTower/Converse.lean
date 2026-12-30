import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.DivisionTower.Defs

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Curves
open ShtukaTheory.Abelian Matrix Polynomial Filter Topology

variable {ℓ : ℕ} [Fact ℓ.Prime] {g r : ℕ}

namespace Converse
variable {C : Tower ℓ g r}

theorem rankLE {D j : ℕ} (h : Split C D j) : RankLE C j D := fun u => by
  obtain ⟨f, -, h, -⟩ := h
  choose w hw using fun i => (h _ (u i).2).exists
  have dep : ¬ LinearIndependent Qbar[X] w := fun l => by simpa using l.fintype_card_le_finrank
  obtain ⟨P, zero, i, ne⟩ := Fintype.not_linearIndependent_iff.1 dep
  refine ⟨P, fun z => ne (congrFun z i), ?_⟩
  simp only [← hw, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k _ => ?_
  have : ∑ i, P i * w i k = 0 := by simpa using congrFun zero k
  simp only [← mul_assoc, ← map_mul]
  rw [← Finset.sum_mul, ← map_sum, this, map_zero, zero_mul]

theorem generic {d δ} (G : C.Generic d δ) : Generic' C d δ where
  domain := G.isDomain
  taylor_t := G.taylor_t
  origin := G.origin
  deck_add := G.deck_add
  exists_level := G.exists_level
  level_zero := G.level_zero
  derivation i := G.derivation _ (G.y_mem i)
  rank := by simpa using rankLE (G.split 0)

theorem reduces {d v j} (R : C.Reduces d v j) : Reduces' C d v j where
  smooth := R.smooth
  poles := by
    obtain ⟨b, k, pole, int, h⟩ := R.poles
    refine ⟨b, pole, int, fun i i' n => ?_⟩
    obtain ⟨f, hf, le, lead⟩ := h i
    exact ⟨f, hf, k, le, by simp [lead, n.symm]⟩

theorem analytic {d δ e period betti} (G : C.Generic d δ) (T : C.Analytic δ e period betti) :
    ∃ T' : Analytic' C δ e period betti, T'.θ = T.θ :=
  ⟨{  θ := T.θ
      curve := T.curve
      point := T.point
      γ := T.γ
      isTheta := T.isTheta
      θ_zero := T.θ_zero
      point_const := T.point_const
      point_y i z hz := by rw [T.point_y i z hz, div_mul_cancel₀ _ (T.θ_ne z hz)]
      point_add := T.point_add
      point_zero f := by
        have h := (T.hasSum f).self_of_nhds.2
        rw [T.γ_zero] at h
        simpa using h.unique (hasSum_single 0 fun n hn => by simp [hn])
      exists_point := T.exists_point
      algebraic := T.algebraic
      γ_zero := T.γ_zero
      analyticAt := T.analyticAt
      inverse := (T.hasSum C.t).mono fun t h => ⟨h.1, by
        have h := h.2
        rw [G.taylor_t] at h
        simpa using h.unique (hasSum_single 1 fun n hn => by simp [PowerSeries.coeff_X, hn])⟩
      differential := T.differential }, rfl⟩

theorem standard {X : Family ℓ g} {P : Patch X} (S : P.Standard) : Standard' P where
  monic := S.monic
  unit hx z := by
    obtain ⟨u, h⟩ := S.unit
    have := h _ hx
    rw [map_mul, z, mul_zero] at this
    exact zero_ne_one this
  generic h := generic (S.generic h)
  reduces j h := reduces (S.reduces j h)
  congruent := S.congruent
  parameter := S.parameter
  finite := S.finite
  analytic := by
    obtain ⟨M, Q, F, hQ, hF, h⟩ := S.analytic
    refine ⟨M, Q, F, hQ, hF, fun x e hx => ?_⟩
    obtain ⟨T, hT⟩ := h x e hx
    obtain ⟨T', same⟩ := analytic (S.generic hx) T
    refine ⟨T', ?_⟩
    rw [← same] at hT
    exact hT

end Converse

theorem lConverse (ℓ : ℕ) [Fact ℓ.Prime] (g : ℕ) : LConverse ℓ g := fun X h x hx => by
  by_contra n
  have : (⊤ : Ideal (MvPolynomial (Fin X.m) ℚ)) ≤ RingHom.ker (MvPolynomial.aeval x).toRingHom := by
    refine h.ge.trans (sup_le hx (Ideal.span_le.2 ?_))
    rintro _ ⟨P, S, rfl⟩
    by_contra ne
    exact n ⟨P, Converse.standard S, hx, ne⟩
  exact RingHom.ker_ne_top _ (top_le_iff.1 this)

end AbelianMotives.ClassicalResults₂.Curves

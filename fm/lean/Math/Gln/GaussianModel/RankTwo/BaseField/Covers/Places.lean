import Gln.GaussianModel.RankTwo.BaseField.Covers.CoverOfIntegers

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Integers Lin.Sub Filter Topology Galois Places MeasureTheory Set
open Maass.Legs (Selects mem_primesAbove_of_eq)
variable {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L}

theorem tendsto_fst_likely {D : PrimeDivisors L RayPrime} : Tendsto Prod.fst (likely D) cofinite :=
  fun _ h => likely_of_ae (Eventually.mono h fun _ m => ae_of_all _ fun _ => m)

namespace Integers.Theta.Over
variable (O : Θ.Over)

theorem ae_selects : ∀ᶠ p : RayPrime in cofinite, ∀ᵐ v : L.Place, 0 < order (Θ.primes.div p) v →
    Selects O.old.primes O.div p.rat v p.ideal ∧ order (Θ.primes.div p) v = fldDeg * order (O.old.primes.div p.rat) v := by
  filter_upwards [RayPrime.tendsto_rat.eventually O.part.factors.ae_selects_iff] with p h
  filter_upwards [h, order_smul (O.part.factors.nonneg p.ideal) (Nat.cast_nonneg fldDeg)] with v h e pos
  rw [O.div_eq, e] at pos ⊢
  have s := h.1 p.ideal (mem_primesAbove_of_eq p.absNorm_ideal) (pos_of_mul_pos_right pos (Nat.cast_nonneg _))
  exact ⟨s, by simp [s.order_eq, show Ideles.pnorm p.ideal = p.1 from p.absNorm_ideal, Real.logb_self_eq_one (b := p) (mod_cast p.2.one_lt)]⟩

theorem likely_selects : ∀ᶠ x in likely Θ.primes,
    Selects O.old.primes O.div x.1.rat x.2 x.1.ideal ∧ order (Θ.primes.div x.1) x.2 = fldDeg * order (O.old.primes.div x.1.rat) x.2 :=
  likely_of_ae (O.ae_selects.mono fun p h => (ae_order_pos _ p).mp ((placesOver_ac _ p).ae_le h))

theorem placesOver_le : ∀ᶠ p : RayPrime in cofinite, placesOver Θ.primes p ≤ (fldDeg : ENNReal) • GaussianFoundations.Integers.placesOver O.old.primes p.rat := by
  filter_upwards [O.ae_selects] with p h
  rw [GaussianFoundations.Integers.placesOver, ← withDensity_smul' _ _ (by simp)]
  refine withDensity_mono (h.mono fun v h => ?_)
  obtain l | l := le_or_gt (order (Θ.primes.div p) v) 0
  · simp [ENNReal.ofReal_of_nonpos l]
  · simp [(h l).2]

theorem tendsto_likely : Tendsto (fun x : PrimePlace L => (x.1.rat, x.2)) (likely Θ.primes) (GaussianFoundations.Integers.likely O.old.primes) := fun S h => by
  have := ENNReal.Tendsto.const_mul (a := fldDeg) ((GaussianFoundations.Integers.likely_iff.1 h).comp RayPrime.tendsto_rat) (by simp)
  rw [mul_zero] at this
  exact likely_iff.2 (tendsto_nhds_bot_mono this (O.placesOver_le.mono fun p l => l _))

theorem likely_period : ∀ᶠ x in likely Θ.primes, ∃ u, IsConj (O.part.Fr x.1.degOne) u ∧ u.1 ∈ O.N.act.periods x.2 ∧ O.posn u = x.1.frob := by
  filter_upwards [O.tendsto_likely.eventually O.part.period, O.likely_selects, tendsto_fst_likely.eventually O.position_frobenius] with x h s e
  exact (h x.1.degOne s.1).imp fun u h => ⟨h.1, h.2, (O.position_eq_of_isConj h.1).symm.trans e⟩

end Integers.Theta.Over
end RankTwoForms

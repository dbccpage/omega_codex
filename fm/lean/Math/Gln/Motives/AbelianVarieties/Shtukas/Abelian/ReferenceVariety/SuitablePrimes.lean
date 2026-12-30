import Gln.Motives.AbelianVarieties.Shtukas.Abelian.ReferenceVariety.TracesAndWeights
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.ReferenceVariety.Scalars
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.ReferenceVariety.Density
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.ReferenceVariety.FrobeniusTypes

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory.Abelian.Reference
open Polynomial

variable {ℓ : ℕ} [Fact ℓ.Prime] (V : WeightOne ℓ)

structure IsLargeOrdinaryPrime (v : AlgebraicPrime) : Prop where
  prime : v.p.Prime
  large : V.p₀ + 4 ≤ v.p
  mem : v.frob ∈ V.H
  slopes : ∃ P : ℤ[X], (V.order.ι (V.rep v.frob)).charpoly = P.map (Int.castRingHom _) ∧ Slopes v.p 1 P

def HasType (C : ℕ) (v : AlgebraicPrime) (t : ℕ) : Prop := Speed.Ordinary ℤ_[ℓ] C v.p (V.rep v.frob) (V.dag (V.rep v.frob)) t

structure Suitable (C t h : ℕ) (c : ℝ) (v : AlgebraicPrime) (P : ℤ[X]) : Prop extends IsLargeOrdinaryPrime V v where
  type : HasType V C v t
  ordinary : Ordinary v.p P
  degree : P.natDegree = 2 * h
  root : aeval (V.rep v.frob) P = 0
  apart (z z' : ℂ) : aeval z P = 0 → aeval z' P = 0 → z ≠ z' → c * √v.p ≤ ‖z - z'‖

variable {V} in
theorem IsLargeOrdinaryPrime.of_separated {v : AlgebraicPrime} {P r} (o : IsLargeOrdinaryPrime V v) (s : Separated (V.order.ι (V.rep v.frob)) P r) :
    Ordinary v.p P ∧ P.natDegree ≤ V.d ∧ aeval (V.rep v.frob) P = 0 ∧ ∃ h > 0, P.natDegree = 2 * h := by
  obtain ⟨Q, c, m, deg, w⟩ := Ordinary.exists_weil V (σ := ⟨_, o.mem⟩) (le_of_add_le_left o.large) (AlgebraicPrime.isFrob_frob o.prime)
  obtain ⟨Q', c', sl⟩ := o.slopes
  rw [← V.ι_rep] at c
  obtain rfl : Q = Q' := map_injective _ Int.cast_injective (c.symm.trans c')
  have dvd : P ∣ Q := (map_dvd_map (Int.castRingHom ℚ_[ℓ]) Int.cast_injective s.monic).1 (c ▸ s.minpoly ▸ Matrix.minpoly_dvd_charpoly _)
  have w' (z : ℂ) (h : aeval z P = 0) := w z (aeval_eq_zero_of_dvd_aeval_eq_zero dvd h)
  refine ⟨⟨s.monic, s.separable, by simpa using w', fun a hv h => ?_⟩, deg ▸ natDegree_le_of_dvd dvd m.ne_zero, V.order.injective ?_, ?_⟩
  · obtain ⟨u, e, rfl⟩ := hv.exists_algebraicPrime
    simpa using sl u e a (aeval_eq_zero_of_dvd_aeval_eq_zero dvd h)
  · rw [map_zero, ← minpoly.aeval ℚ_[ℓ] (V.order.ι (V.rep v.frob)), s.minpoly]
    exact (aeval_algHom_apply V.order.ι.toIntAlgHom _ _).symm.trans (aeval_map_algebraMap ℚ_[ℓ] _ _).symm
  have : Nonempty (Fin V.d) := ⟨⟨0, V.pos⟩⟩
  have pos := minpoly.natDegree_pos (Matrix.isIntegral (V.order.ι (V.rep v.frob)))
  rw [s.minpoly, s.monic.natDegree_map] at pos
  have := congrArg (fun n : ℤ => n.natAbs.factorization v.p) (Ordinary.coeff_zero_sq s.monic w')
  simp only [Int.natAbs_pow, Nat.factorization_pow, pow_one, Int.natAbs_natCast, Finsupp.smul_apply, smul_eq_mul,
    o.prime.factorization_self, mul_one] at this
  exact ⟨_, by omega, this.symm⟩

theorem exists_suitable [Chebotarev] (W : HeightedPlaceSystem) [W.HasShtukas] [StateTheory] [ElementFunctorNoiseTheory] [HeightAverageLaws]
    (ord : OrdinaryTheorem ℓ) (sep : SeparatedTheorem ℓ) (con : V.Connected) :
    ∃ C t, ∃ h > 0, ∃ c > 0, ¬ Thin {p | ∃ v P, v.p = p ∧ Suitable V C t h c v P} ∧
      Thin {p | ∃ v, v.p = p ∧ IsLargeOrdinaryPrime V v ∧ ¬ ∃ t' ≤ t, HasType V C v t'} := by
  obtain ⟨C, hC⟩ := exists_type ℓ V.d
  have empty {A : Set ℕ} (h : ¬ Thin A) : A.Nonempty := by_contra fun n => h ((thin_lt 0).mono fun p m => (n ⟨p, m⟩).elim)
  have untyped : Thin {p | ∃ v, v.p = p ∧ IsLargeOrdinaryPrime V v ∧ ¬ ∃ t, HasType V C v t} := fun ε pos => by
    obtain ⟨c, -, h⟩ := sep V con ε pos
    refine h.mono ?_
    rintro _ ⟨v, rfl, o, n⟩
    have f := AlgebraicPrime.isFrob_frob o.prime
    refine ⟨v, ⟨_, o.mem⟩, rfl, f, fun P s => n ?_⟩
    rw [← V.ι_rep] at s
    obtain ⟨a, b, c, -⟩ := o.of_separated s
    have m := rep_mul_dag_of_isFrob f (le_of_add_le_left o.large) o.mem
    exact hC V.O V.tr V.isTrace.comm V.isTrace.nondeg _ P _ _ o.prime a b m.1 m.2 c <|
      isRat_biTrace W (V := V.base) (fun I => (hasWeight_base V I).small) V.isTrace o.prime
        (Finset.mem_range.not.2 o.large.not_gt) ⟨o.mem, trivial⟩
  let T (t : ℕ) := {p | ∃ v, v.p = p ∧ IsLargeOrdinaryPrime V v ∧ HasType V C v t}
  have bound {v t} (h : HasType V C v t) : t ≤ Module.finrank ℤ_[ℓ] V.O := by have := Speed.Ordinary.type_le h; omega
  have ne : {t | ¬ Thin (T t)}.Nonempty := by
    by_contra n
    obtain ⟨ε, pos, h⟩ := ord V
    refine h (Thin.mono ((thin_lt (V.p₀ + 4)).union (untyped.union
      (thin_exists (A := T) (Module.finrank ℤ_[ℓ] V.O) fun t => not_not.1 fun k => n ⟨t, k⟩))) ?_ ε pos)
    rintro _ ⟨v, σ, P, rfl, f, c, sl⟩
    refine (lt_or_ge v.p _).imp_right fun le => ?_
    have S : v.p ∉ V.base.S := Finset.mem_range.not.2 le.not_gt
    have e : V.rep σ = V.rep v.frob := V.base.isFrob_eq S f (AlgebraicPrime.isFrob_frob f.1) ⟨σ.2, trivial⟩
    have o : IsLargeOrdinaryPrime V v := ⟨f.1, le, ((V.base.isFrob_mem S f (AlgebraicPrime.isFrob_frob f.1)).1 ⟨σ.2, trivial⟩).1, P,
      by rw [← e, V.ι_rep σ.2]; exact c, sl⟩
    exact (em' (∃ t, HasType V C v t)).imp (fun n => ⟨v, rfl, o, n⟩) fun ⟨t, h⟩ => ⟨t, bound h, v, rfl, o, h⟩
  have bdd : BddAbove {t | ¬ Thin (T t)} := ⟨_, fun t h => let ⟨_, _, _, _, k⟩ := empty h; bound k⟩
  obtain ⟨t, ht, max⟩ := bdd.exists_isGreatest_of_nonempty ne
  obtain ⟨ε, pos, big⟩ : ∃ ε > 0, ¬ DensityLE (T t) ε := by simpa [Thin] using ht
  obtain ⟨c, c0, bad⟩ := sep V con _ (half_pos pos)
  obtain ⟨h, hh⟩ : ∃ h, ¬ Thin {p | 0 < h ∧ ∃ v P, v.p = p ∧ Suitable V C t h c v P} := by
    by_contra! n
    refine big (add_halves ε ▸ (bad.union (thin_exists V.d n _ (half_pos pos))).mono ?_)
    rintro _ ⟨v, rfl, o, ty⟩
    refine (em' (∃ P, Separated (V.ρ ⟨_, o.mem⟩) P (c * √v.p))).imp
      (fun n => ⟨v, ⟨_, o.mem⟩, rfl, AlgebraicPrime.isFrob_frob o.prime, not_exists.1 n⟩) fun ⟨P, s⟩ => ?_
    rw [← V.ι_rep] at s
    obtain ⟨a, b, r, h, h0, e⟩ := o.of_separated s
    exact ⟨h, by omega, h0, v, P, rfl, o, ty, a, e, r, s.apart⟩
  refine ⟨C, t, h, (empty hh).choose_spec.1, c, c0, fun k => hh (k.mono fun _ m => m.2), Thin.mono (untyped.union
    (thin_exists (A := fun k => {p | t < k ∧ p ∈ T k}) (Module.finrank ℤ_[ℓ] V.O) fun k => by_contra fun n =>
      (empty n).choose_spec.1.not_ge (max fun h : Thin (T k) => n (h.mono fun _ m => m.2)))) ?_⟩
  rintro _ ⟨v, rfl, o, n⟩
  exact (em' (∃ t, HasType V C v t)).imp (fun n => ⟨v, rfl, o, n⟩)
    fun ⟨k, h⟩ => ⟨k, bound h, not_le.1 fun l => n ⟨k, l, h⟩, v, rfl, o, h⟩

end ShtukaTheory.Abelian.Reference

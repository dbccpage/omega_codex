import Gln.Reciprocity.RegularWeight.AutomorphicForms.Transfer.SymmetricPowerStatements
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedPair.Defs
import Gln.Reciprocity.RegularWeight.Statements.EndStatements.NotPotentiallyAbelian
import Gln.Reciprocity.RegularWeight.EllipticCurves.MonodromyOverP.Statements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RankTwoBlocks.Existence
import Gln.Functoriality.SmallRank.HeckeAlgebras.Congruences.InducedPrime
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace RegularReciprocity.BigAutomorphicExistence
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.F
variable {p m : ℕ} [Fact p.Prime]

theorem semisimple_of_irr_galois {n : ℕ} {F : Fld} {ρ : DworkFamily.St.Rep p n} (h : St.Irr F ρ) : St.IsSemisimpleOver F ρ := by
  intro V hV
  rcases h V hV with rfl | rfl
  · exact ⟨⊤, fun _ _ _ _ => Submodule.mem_top, isCompl_bot_top⟩
  · refine ⟨⊥, fun g _ v hv => ?_, isCompl_top_bot⟩
    rw [Submodule.mem_bot] at hv ⊢
    rw [hv, Matrix.mulVec_zero]

theorem comp_symm (ι : Ql p ≃+* ℂ) (j : Qb →+* ℂ) : ι.toRingHom.comp (ι.symm.toRingHom.comp j) = j := by
  ext x; simp

theorem core (T : DeRhamReciprocity.SharedTransferHypotheses) (geo : RegularReciprocity.W0.GeoC .dR False) (ι : Ql p ≃+* ℂ) {L : Fld} [NumberField L] (hL : Fd L)
    {e : ℤ} {μ : HodgeTateWeightFamily p} {A : Rep m (Ol p)} {π : Cusp L (Fin m)} (hm : 0 < m) (hA : IsAttachedToUnitaryCuspForm False L ι e μ A π)
    (hB : HasBigAdjointImage L A) : ∃ μ', St.RegGeom .dR L μ' (gen A) ∧ St.StrongIrr L (gen A) ∧ IsCMField L := by
  have fL : FiniteDimensional ℚ L := hL.1.fd
  have hg := T.brG p m L fL
  have hA' := hg.1 A
  obtain ⟨nC, hcm⟩ := (hg.2.2.1 hL).1
  have nice : RegularReciprocity.Nice L := ⟨nC, Or.inr hcm⟩
  have u : π.Unitary := hA.uni
  obtain ⟨hrk, -, hinf, -, hatt⟩ := (T.brA T.win.laws p m ι L nice).2 π hm u
  obtain ⟨hrep, hunr, hmt⟩ := (hatt e A).1 hA.att
  have hstr : DeRhamReciprocity.StrIrr L A := (T.jd1 T.jd0 p m m L A A fL hrep hrep hB).2.1
  have hsi : RegularReciprocity.StrIrr L (gen A) := hA'.2.2.2.2.2.1.1 hstr
  have hirr : RegularReciprocity.St.Irr L (gen A) := hA'.2.2.1.1 (hstr L le_rfl fL)
  have hJ : ∀ j : Qb →+* ℂ, RegularReciprocity.W0.inf (RegularReciprocity.ofUnitaryCuspForm π hm u) j =
      (μ (ι.symm.toRingHom.comp j)).map fun a : ℤ => (e : ℂ) / 2 - (a : ℂ) := by
    intro j
    rw [← hinf j, ← hA.inf (ι.symm.toRingHom.comp j), comp_symm]
  have alg : RegularReciprocity.World.Alg (W := RegularReciprocity.W0) {RegularReciprocity.ofUnitaryCuspForm π hm u} e := by
    intro j z hz
    simp only [RegularReciprocity.World.isobaricInfinityType, Multiset.singleton_bind, hJ] at hz
    obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 hz
    exact ⟨a, rfl⟩
  have reg : RegularReciprocity.World.Reg (W := RegularReciprocity.W0) {RegularReciprocity.ofUnitaryCuspForm π hm u} := by
    intro j
    simp only [RegularReciprocity.World.isobaricInfinityType, Multiset.singleton_bind, hJ]
    exact (hA.reg _).1.map fun a b h => by simpa using h
  obtain ⟨μ', hRG, -⟩ := geo p L ι (RegularReciprocity.ofUnitaryCuspForm π hm u) e m (gen A) ⟨nC, hcm⟩ hrk alg reg (fun h => h.elim)
    (hA'.1.1 hrep) (semisimple_of_irr_galois hirr) (hA'.2.1.1 hunr) hmt
  exact ⟨μ', hRG, hsi, hcm⟩

end RegularReciprocity.BigAutomorphicExistence
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace RegularReciprocity.BigAutomorphicExistence
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity

theorem galAnti {K K' : Fld} (h : K ≤ K') : Gal K' ≤ Gal K := IntermediateField.fixingSubgroup_le h

theorem chainLe {K L : Fld} (h : DeRhamReciprocity.Chain K L) : K ≤ L := by
  induction h with
  | refl => exact le_rfl
  | tail _ hb ih => exact ih.trans hb.1

theorem galOverSelf (F : Fld) : GalOver F F :=
  ⟨le_rfl, fun _ hg _ hh => (Gal F).mul_mem ((Gal F).mul_mem hg hh) ((Gal F).inv_mem hg)⟩

theorem galOver_totallyRealSubfield₂ {K : Fld} (hK : Fd K) : GalOver (kp K) K := by
  refine ⟨hK.1.le, fun g hg h hh => ?_⟩
  by_cases hgK : g ∈ Gal K
  · exact (Gal K).mul_mem ((Gal K).mul_mem hgK hh) ((Gal K).inv_mem hgK)
  by_contra hx
  have hh' : h ∈ Gal (kp K) := galAnti hK.1.le hh
  have hx' : g * h * g⁻¹ ∈ Gal (kp K) :=
    (Gal (kp K)).mul_mem ((Gal (kp K)).mul_mem hg hh') ((Gal (kp K)).inv_mem hg)
  have t := hK.1.two _ hx' g hg hx hgK
  have e : g * h * g⁻¹ * g = g * h := by group
  rw [e] at t
  apply hgK
  have := (Gal K).mul_mem t ((Gal K).inv_mem hh)
  simpa using this

theorem avoids_self₂ {K : Fld} (hK : Fd K) : IsAvoidField K K := ⟨hK.1.fd, le_rfl, galOver_totallyRealSubfield₂ hK⟩

theorem startK (B : RegularReciprocity.Basic) (fdUp : DeRhamReciprocity.FdUp) (p : ℕ) [Fact p.Prime] : ∃ K : Fld, Fd K ∧ ContainsTwoPRootsOfUnity p K := by
  obtain ⟨hC, hmu, -⟩ := B.ab.2 p
  obtain ⟨nF, -⟩ := id hC
  obtain ⟨K, hK, hch, -⟩ := fdUp _ _ hC inferInstance (galOverSelf _)
  exact ⟨K, hK, fun z hz => chainLe hch (hmu z hz)⟩

def PlacesOverPrime₃ (q : ℕ) : Set (Ideal Zb) := {P | P.IsMaximal ∧ (q : Zb) ∈ P}

theorem isStableFinitePlaceSet_Uq (M : Fld) {q : ℕ} (hq : q.Prime) : SemistableCompatibility.I.IsStableFinitePlaceSet M (PlacesOverPrime₃ q) := by
  refine ⟨fun P hP => hP.1, ⟨{q}, fun P hP hO => hO q (Finset.mem_singleton_self q) hq hP.2⟩, fun P hP g _ => ?_⟩
  refine ⟨Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv _ Zb g) (p := P) (hp := hP.1), ?_⟩
  have := Ideal.smul_mem_pointwise_smul g (q : Zb) P hP.2
  have e : g • (q : Zb) = q := map_natCast (MulSemiringAction.toRingHom _ Zb g) q
  rwa [e] at this

theorem exP {q : ℕ} (hp : q.Prime) : ∃ P : Ideal Zb, P.IsMaximal ∧ (q : Zb) ∈ P := by
  have hm : (Ideal.span {(q : ℤ)}).IsMaximal :=
    (PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.1 hp).irreducible)
  obtain ⟨P, hP, e⟩ := CompatibilityTheory.Ideal.exists_ideal_over_maximal_of_isIntegral (S := Zb) (Ideal.span {(q : ℤ)})
    (by rw [(RingHom.injective_iff_ker_eq_bot _).1 (FaithfulSMul.algebraMap_injective ℤ Zb)]; exact bot_le)
  refine ⟨P, hP, ?_⟩
  have : (q : ℤ) ∈ P.comap (algebraMap ℤ Zb) := e ▸ Ideal.mem_span_singleton_self _
  simpa using this

theorem exists_placesOverPrime_not_mem {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) : ∃ P ∈ PlacesOverPrime₃ q, (p : Zb) ∉ P := by
  obtain ⟨P, hP, hqP⟩ := exP hq
  refine ⟨P, ⟨hP, hqP⟩, fun hpP => ?_⟩
  have hc : IsCoprime (p : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hp hq).2 hne)
  obtain ⟨a, b, hab⟩ := hc
  have e : (a : Zb) * (p : Zb) + (b : Zb) * (q : Zb) = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → Zb) hab
  exact hP.ne_top ((Ideal.eq_top_iff_one _).2 (e ▸ P.add_mem (P.mul_mem_left _ hpP) (P.mul_mem_left _ hqP)))

theorem otherPrime (p : ℕ) : ∃ q : ℕ, q.Prime ∧ p ≠ q := by
  by_cases h : p = 2
  · exact ⟨3, Nat.prime_three, by omega⟩
  · exact ⟨2, Nat.prime_two, h⟩

end RegularReciprocity.BigAutomorphicExistence
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace RegularReciprocity.BigAutomorphicExistence
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity

theorem bigExist_of' (T : DeRhamReciprocity.SharedTransferHypotheses) (B : RegularReciprocity.Basic) (fdUp : DeRhamReciprocity.FdUp) (seed : DeRhamReciprocity.InitialAutomorphicRepExists False)
    (hι : ∀ (p : ℕ) [Fact p.Prime], Nonempty (Ql p ≃+* ℂ)) (ell : SemistableCompatibility.I.T.EllipticBlockGeneral) (geo : RegularReciprocity.W0.GeoC .dR False) :
    St.BigExist := by
  intro p _
  obtain ⟨ι⟩ := hι p
  obtain ⟨K, hK, hMu⟩ := startK B fdUp p
  have nK : NumberField K := { to_finiteDimensional := hK.1.fd }
  refine ⟨?_, fun m₀ => ?_⟩
  · obtain ⟨q, hq, hne⟩ := otherPrime p
    obtain ⟨E, π, hb⟩ := ell p ι K (PlacesOverPrime₃ q) hK (isStableFinitePlaceSet_Uq K hq) (exists_placesOverPrime_not_mem (Fact.out) hq hne)
    obtain ⟨μ', hR, hS, hC⟩ := core T geo ι hK (by norm_num) hb.aut hb.big
    exact ⟨K, nK, gen E, μ', hC, hR, hS⟩
  · obtain ⟨m, L, nL, π, A, ν, hm, hext, hsd, -, -⟩ :=
      seed p ι K K K m₀ 0 (fun _ => 0) hK hMu (avoids_self₂ hK) (avoids_self₂ hK)
    have hA : IsAttachedToUnitaryCuspForm False L ι 0 ν A π := ⟨hsd.aut.conjSelfDual₂.1, fun h => h.elim, hsd.aut.att, hsd.aut.reg, hsd.aut.inf⟩
    obtain ⟨μ', hR, hS, hC⟩ := core T geo ι hext.fd (by omega) hA hsd.big
    exact ⟨m, L, nL, gen A, μ', hm.le, hC, hR, hS⟩

end RegularReciprocity.BigAutomorphicExistence
end
end
section

namespace RegularReciprocity.ReciprocityAssembly₂

theorem bigExist_of (ell : SemistableCompatibility.I.T.EllipticBlockGeneral) (geo : RegularReciprocity.W0.GeoC .dR False) : St.BigExist :=
  RegularReciprocity.BigAutomorphicExistence.bigExist_of' DeRhamReciprocity.sharedTransferHypotheses_holds RegularReciprocity.basic DeRhamReciprocity.fdUp_holds DeRhamReciprocity.seedF0 (fun p _ => CellEstimates.HeckeCongruences.exists_iota p) ell geo

end RegularReciprocity.ReciprocityAssembly₂

end

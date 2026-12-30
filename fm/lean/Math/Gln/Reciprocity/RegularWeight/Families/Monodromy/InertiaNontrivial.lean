import Gln.Reciprocity.RegularWeight.Families.Monodromy.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromyAllRanks.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurSmallPrimes.BigMonodromy
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurSmallPrimes.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurSmallPrimes.BrauerNesbitt
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.JacobiSums.Norm
import Gln.Functoriality.SmallRank.GaloisRepresentations.DeterminantClassesAllRanks.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurAllRanks.CyclotomicTower
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.CyclicMatrices
import Gln.Functoriality.SmallRank.GaloisRepresentations.ResidualMatchingAllRanks.SymmetricForms
import Gln.Functoriality.SmallRank.GaloisRepresentations.ResidualMatchingAllRanks.Polarisation
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.Defs
import Gln.Reciprocity.RegularWeight.Families.Monodromy.GaloisChainAdjointIrreducible
import Gln.Reciprocity.RegularWeight.Families.Monodromy.NormalCoresCongruences
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage
open DworkFamily DworkFamily.M DworkFamily.M.DworkMonodromyPermutation DworkFamily.DworkMonodromyAllRanks DworkFamily.DworkMonodromyAllRanks.BlockDiagonalMonodromy

theorem inertiaNontrivial_holds : SingularInertiaNontrivial := by
  intro N n u p _ j J F P _ hT
  by_contra hne
  push Not at hne
  apply hT
  intro g hg
  have hD := geo_mem affineLineSimplyConnected_holds P F 1 ⊥ (fun g _ b hb => by
      rw [Subgroup.mem_bot] at hb ⊢
      rw [hb, mul_one, mul_inv_cancel])
    (fun t0 q g h1 h2 => by
      rw [Subgroup.mem_bot]
      show (1 : GL (Fin n) (kl p))⁻¹ * F.rhob g * 1 = 1
      rw [hne t0 q g h1 h2, mul_one, inv_mul_cancel]) g hg
  have e : (1 : GL (Fin n) (kl p))⁻¹ * F.rhob g * 1 = 1 := Subgroup.mem_bot.1 hD
  simpa using e

end DeRhamReciprocity.MonodromyResidualImage
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.BigMonodromyNontrivial
open DworkFamily DworkFamily.M DworkFamily.DworkMonodromyAllRanks DworkFamily.FontaineMazurCoprimeCase DworkFamily.DworkTraceIdentitySmallPrimes DworkFamily.M.DworkMonodromyPermutation DworkFamily.DworkMonodromyAllRanks.BlockDiagonalMonodromy DworkFamily.DworkMonodromyAllRanks.DworkMonodromySubgroups DworkFamily.DworkMonodromyAllRanks.ModulusParameterMonotone DworkFamily.F.BigMonodromyFqLemmas

theorem not_imprimitive_of_monodromy_nontrivial {N n u p : ℕ} [Fact p.Prime] [NeZero n] {j : Qb →+* Ql p} {J : Jac p j}
    (F : Fam N n u p j J) (p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)) (X0 : GL (Fin n) (kl p)) (H : AddSubgroup (Fin n))
    (P : IsDworkParameterAnyRank N n u) (hpN : ¬ p ∣ N) (hPL : DworkPicardLefschetz.PLr N n p F.rhob) (hA : IsAdaptedBasisAtZero F p0 X0) (hH : H ≠ ⊤)
    (hB : ∀ g, ScalesParameterByRootOfUnity N n u g → DworkFamily.Q.BlockP H (X0⁻¹ * F.rhob g * X0)) (hT : DeRhamReciprocity.MonodromyResidualImage.GeometricMonodromyNontrivial F) : False := by
  by_cases hex : ∃ (t0 : Qb) (q : MoretBaillyTheory.PlaceOverPoint₂ t0) (g : GK), t0 ^ N = 1 ∧ IsGeometricInertiaAt q g ∧
      ∃ i i' : Fin n, (X0⁻¹ * F.rhob g * X0).val i i' ≠ 0 ∧ i - i' ∉ H
  · obtain ⟨t0, q, g, h1, h2, h3⟩ := hex
    exact inertiaFixesBlocks_holds N n u p j J F p0 X0 H P hpN hPL hA hB t0 q g h1 h2 h3
  have hbd : ∀ (t0 : Qb) (q : MoretBaillyTheory.PlaceOverPoint₂ t0) (g : GK), t0 ^ N = 1 → IsGeometricInertiaAt q g → IsCosetBlockDiagonal H (mm F X0 g) :=
    fun t0 q g h1 h2 i i' hne => by
      by_contra hi
      exact hex ⟨t0, q, g, h1, h2, i, i', hne, hi⟩
  have hGb := geo_bd affineLineSimplyConnected_holds P F X0 H hB hbd
  have hC := blockDiagonalMonodromyCriterion_holds N n u p j J F p0 X0 H P hpN hPL hA hH hB fun g hg ho => over_bd P F hA hGb hg ho
  have hD := geo_mem affineLineSimplyConnected_holds P F X0 ⊥ (fun g _ b hb => by
      rw [Subgroup.mem_bot] at hb ⊢
      rw [hb, mul_one, mul_inv_cancel])
    (fun t0 q g h1 h2 => by
      rw [Subgroup.mem_bot]
      show X0⁻¹ * F.rhob g * X0 = 1
      rw [hC t0 q g h1 h2, mul_one, inv_mul_cancel])
  apply hT
  intro g hg
  have e : X0⁻¹ * F.rhob g * X0 = 1 := Subgroup.mem_bot.1 (hD g hg)
  have e2 : F.rhob g = X0 * (X0⁻¹ * F.rhob g * X0) * X0⁻¹ := by group
  rw [e2, e, mul_one, mul_inv_cancel]

theorem big_monodromy_of_nontrivial (n : ℕ) (hn : 3 ≤ n) : ∃ C : ℕ, ∀ (N u p f : ℕ) (e : ℕ → ℕ) [Fact p.Prime] (j : Qb →+* Ql p)
    (J : Jac p j) (F : Fam N n u p j J), IsDworkParameterAnyRank N n u → DworkPicardLefschetz.PLr N n p F.rhob → DworkFamily.Q.HasPrimesOfPrescribedOrder n N u C e →
    Nat.Coprime n N → 0 < f → p ^ f ≡ 1 [MOD N] → DeRhamReciprocity.MonodromyResidualImage.GeometricMonodromyNontrivial F →
    (∀ a b : ℕ, (p : ZMod N) ^ a * (u : ZMod N) ^ b ≠ -1) →
    (∀ a b : ℕ, (p : ZMod N) ^ a = (u : ZMod N) ^ b → (p : ZMod N) ^ a = 1) →
    ∃ (X : GL (Fin n) (kl p)) (f' : ℕ), 0 < f' ∧ f' ∣ f ∧ p ^ f' ≡ 1 [MOD N] ∧
      (∀ h : GL (Fin n) (kl p), HasFrobeniusFixedEntries (p ^ f') h → h.val.det = 1 → ∃ g, Geo g ∧ F.rhob g = X⁻¹ * h * X) ∧
      ∀ g, ScalesParameterByRootOfUnity N n u g → ∃ c : (kl p)ˣ, HasFrobeniusFixedEntries (p ^ f') (c • (X * F.rhob g * X⁻¹)) := by
  obtain ⟨J₀, hJ₀⟩ := gtX n hn
  refine ⟨max J₀ (8 * n + 8), ?_⟩
  intro N u p f e _ j J F P hPL braidPermutation₂ hnN hf hpN hT hc1 hc2
  have : NeZero n := ⟨by omega⟩
  have hpp : p.Prime := Fact.out
  have hpN' := not_dvd' hpp hf hpN
  obtain ⟨p0⟩ := (MoretBaillyTheory.placeExtension_holds Qb).1 0
  obtain ⟨X0, hX0⟩ := F.spec0 p0
  have h0 : IsAdaptedBasisAtZero F p0 X0 := hX0
  obtain ⟨s0, z, ζ, hs0, hz, hr, hζ, hx⟩ := ex_xN P F h0 hpN'
  obtain ⟨s1, hs1, hφ⟩ := ex_phi P F h0 hz.pow_eq_one P.np.one_lt
  rw [← hr] at hφ
  have hnorm : ∀ g ∈ (rr P F X0).range, ∀ h ∈ (DworkGeometricSubgroupAllRanks N n u P).map (rr P F X0),
      g * h * g⁻¹ ∈ (DworkGeometricSubgroupAllRanks N n u P).map (rr P F X0) := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, hb, rfl⟩
    exact ⟨a * b * a⁻¹, (ge_normal P).conj_mem b hb a, by simp⟩
  have hsup : (rr P F X0).range ≤
      (DworkGeometricSubgroupAllRanks N n u P).map (rr P F X0) ⊔ (PlaceDecompositionGroup₄ N n u P p0).map (rr P F X0) := by
    rintro _ ⟨g, rfl⟩
    obtain ⟨s, hs, h, hh, rfl⟩ := g0_split P p0 g
    rw [map_mul, sup_comm]
    exact Subgroup.mul_mem_sup ⟨s, hs, rfl⟩ ⟨h, hh, rfl⟩
  have htr : ∀ g ∈ (rr P F X0).range, g.val.trace ^ (p ^ f) = g.val.trace := by
    rintro _ ⟨g, rfl⟩
    have e1 : (rr P F X0 g).val.trace = (F.rhob g.1).val.trace := by
      rw [conjResidualRep_apply₂, Units.val_mul, Units.val_mul]
      exact Matrix.trace_units_conj' X0 _
    rw [e1]
    exact F.ratG g.1 g.2 f hpN
  have main := hJ₀ p f N u e (kl p) (rr P F X0).range ((DworkGeometricSubgroupAllRanks N n u P).map (rr P F X0))
    ((PlaceDecompositionGroup₄ N n u P p0).map (rr P F X0)) (rr P F X0 s0) (rr P F X0 s1) ζ hpp hf fo (fin_range P F X0)
    (by rintro _ ⟨b, -, rfl⟩; exact ⟨b, rfl⟩) hnorm (by rintro _ ⟨b, -, rfl⟩; exact ⟨b, rfl⟩) (t_solv P F h0)
    hsup hζ P.ord P.unit1 (Prm_of_le braidPermutation₂ (le_max_left _ _)) hnN hc1 hc2 hx ⟨_, rfl⟩ ⟨_, rfl⟩ hφ htr
  rcases main with ⟨H, hH, hb⟩ | ⟨X, f', hf0, hfd, hpe', h1, h2⟩
  · exact (not_imprimitive_of_monodromy_nontrivial F p0 X0 H P hpN' hPL h0 hH (fun g hg => hb _ ⟨⟨g, hg⟩, rfl⟩) hT).elim
  · refine ⟨X * X0⁻¹, f', hf0, hfd, hpe', fun h hrat hdet => ?_, fun g hg => ?_⟩
    · obtain ⟨b, hb, e1⟩ := h1 h hrat hdet
      refine ⟨b.1, hb, ?_⟩
      rw [conjResidualRep_apply₂] at e1
      have e2 : F.rhob b.1 = X0 * (X0⁻¹ * F.rhob b.1 * X0) * X0⁻¹ := by group
      rw [e2, e1]
      group
    · obtain ⟨c, hc⟩ := h2 _ ⟨⟨g, hg⟩, rfl⟩
      refine ⟨c, ?_⟩
      have e1 : X * rr P F X0 ⟨g, hg⟩ * X⁻¹ = X * X0⁻¹ * F.rhob g * (X * X0⁻¹)⁻¹ := by
        rw [conjResidualRep_apply₂]; group
      rw [← e1]
      exact hc

end DeRhamReciprocity.MonodromyResidualImage.BigMonodromyNontrivial
end
end
section

open scoped Matrix Pointwise Classical commutatorElement
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial
open Matrix

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.BigMonodromySpecialLinearImage
open DworkFamily DworkFamily.M DworkFamily.DworkMonodromyAllRanks DworkFamily.FontaineMazurCoprimeCase DworkFamily.DworkTraceIdentitySmallPrimes DworkFamily.DworkMonodromyAllRanks.DworkMonodromySubgroups DworkFamily.DworkMonodromyAllRanks.ModulusParameterMonotone DworkFamily.F.BigMonodromyFqLemmas DworkFamily.FontaineMazurCoprimeCase.GoursatScalarPairSmallPrime

theorem big2qN (n : ℕ) (hn : 3 ≤ n) : ∃ C : ℕ, ∀ (N u p f l : ℕ) (e : ℕ → ℕ) [Fact p.Prime] [Fact l.Prime]
    (jp : Qb →+* Ql p) (jl : Qb →+* Ql l) (Jp : Jac p jp) (Jl : Jac l jl) (Fp : Fam N n u p jp Jp)
    (Fl : Fam N n u l jl Jl), IsDworkParameterAnyRank N n u → DworkPicardLefschetz.PLr N n p Fp.rhob → DworkPicardLefschetz.PLr N n l Fl.rhob → DworkFamily.Q.HasPrimesOfPrescribedOrder n N u C e →
    Nat.Coprime n N → 0 < f → p ^ f ≡ 1 [MOD N] → l ≡ 1 [MOD N] → p ^ (f * n ^ 2) < l → DeRhamReciprocity.MonodromyResidualImage.GeometricMonodromyNontrivial Fp →
    (∀ a b : ℕ, (p : ZMod N) ^ a * (u : ZMod N) ^ b ≠ -1) →
    (∀ a b : ℕ, (p : ZMod N) ^ a = (u : ZMod N) ^ b → (p : ZMod N) ^ a = 1) →
    ∃ (Xp : GL (Fin n) (kl p)) (Xl : GL (Fin n) (kl l)) (f' : ℕ), 0 < f' ∧ f' ∣ f ∧ p ^ f' ≡ 1 [MOD N] ∧
      (∀ g, ScalesParameterByRootOfUnity N n u g → ∃ c : (kl p)ˣ, HasFrobeniusFixedEntries (p ^ f') (c • (Xp * Fp.rhob g * Xp⁻¹))) ∧
      (∀ g, ScalesParameterByRootOfUnity N n u g → ∃ c : (kl l)ˣ, HasFrobeniusFixedEntries l (c • (Xl * Fl.rhob g * Xl⁻¹))) ∧
      (∀ h : GL (Fin n) (kl l), HasFrobeniusFixedEntries l h → h.val.det = 1 → ∃ g, Geo g ∧ Fl.rhob g = Xl⁻¹ * h * Xl) ∧
      ∀ h : GL (Fin n) (kl p), HasFrobeniusFixedEntries (p ^ f') h →
        (∃ a : kl p, a ^ (p ^ f') = a ∧ a ^ n = h.val.det) →
        ∃ g, Geo g ∧ (∃ c : (kl p)ˣ, Xp * Fp.rhob g * Xp⁻¹ = c • h) ∧ ∃ c' : (kl l)ˣ, Fl.rhob g = c' • 1 := by
  obtain ⟨C, hC⟩ := BigMonodromyNontrivial.big_monodromy_of_nontrivial n hn
  obtain ⟨Cl, hCl⟩ := bigImageSmallPrime_of_case_one case_one_exclusion_smallPrime n hn
  refine ⟨max (max C Cl) (4 * n ^ 2 + n + 23), ?_⟩
  intro N u p f l e _ _ jp jl Jp Jl Fp Fl P hPp hPl braidPermutation₂ hnN hf hpN hlN hl hT h1 h2
  have hn0 : n ≠ 0 := by omega
  have hPrm' : DworkFamily.Q.HasPrimesOfPrescribedOrder n N u C e :=
    Prm_of_le braidPermutation₂ (le_trans (le_max_left _ _) (le_max_left _ _))
  have hPrml : DworkFamily.Q.HasPrimesOfPrescribedOrder n N u Cl e :=
    Prm_of_le braidPermutation₂ (le_trans (le_max_right _ _) (le_max_left _ _))
  have hq := big_q (p := p) hn braidPermutation₂
  have hle : p ^ f ≤ p ^ (f * n ^ 2) := Nat.pow_le_pow_right (Fact.out : p.Prime).pos
    (Nat.le_mul_of_pos_right f (by positivity))
  have hnn : n ≤ n ^ 2 := Nat.le_self_pow two_ne_zero n
  have hl4 : 4 * n ^ 2 + n + 23 < l := (hq f hf hpN).trans (hle.trans_lt hl)
  have hl1 : (l : ZMod N) = 1 := by
    have := (ZMod.natCast_eq_natCast_iff l 1 N).2 hlN
    simpa using this
  obtain ⟨Xp, f', hf', hfd, hpe, b1, b2⟩ := hC N u p f e jp Jp Fp P hPp hPrm' hnN hf hpN hT h1 h2
  obtain ⟨Xl, f2, -, hfd2, -, d1, d2⟩ := hCl N u l 1 e jl Jl Fl P hPl hPrml hnN one_pos
    (by simpa using hlN)
    (fun h => by have := Nat.le_of_dvd (by omega) h; omega)
    (fun h => by have := Nat.le_of_dvd (by omega) h; omega)
    (fun a b hab => by
      rw [hl1, one_pow, one_mul] at hab
      refine P.neg ⟨b % n, Nat.mod_lt _ (by omega), ?_⟩
      rw [← hab, ← P.ord, pow_mod_orderOf])
    (fun a b _ => by rw [hl1, one_pow])
  obtain rfl : f2 = 1 := Nat.dvd_one.1 hfd2
  simp only [pow_one] at d1 d2
  refine ⟨Xp, Xl, f', hf', hfd, hpe, b2, d2, d1, ?_⟩
  let Y₁ : DworkGeometricSubgroupAllRanks N n u P →* GL (Fin n) (kl p) := (rr P Fp Xp⁻¹).comp (DworkGeometricSubgroupAllRanks N n u P).subtype
  let Y₂ : DworkGeometricSubgroupAllRanks N n u P →* GL (Fin n) (kl l) := (rr P Fl Xl⁻¹).comp (DworkGeometricSubgroupAllRanks N n u P).subtype
  have e1 : ∀ g, Y₁ g = Xp * Fp.rhob g.1.1 * Xp⁻¹ := fun g => by
    show rr P Fp Xp⁻¹ g.1 = _
    rw [conjResidualRep_apply₂, inv_inv]
  have e2 : ∀ g, Y₂ g = Xl * Fl.rhob g.1.1 * Xl⁻¹ := fun g => by
    show rr P Fl Xl⁻¹ g.1 = _
    rw [conjResidualRep_apply₂, inv_inv]
  have hl' : (p ^ f') ^ n ^ 2 < l := by
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (Fact.out : p.Prime).pos
      (Nat.mul_le_mul_right _ (Nat.le_of_dvd hf hfd))).trans_lt hl
  rintro h hh ⟨a, ha, hdet⟩
  have hd0 : h.val.det ≠ 0 := (Matrix.isUnits_det_units h).ne_zero
  have a0 : a ≠ 0 := by
    rintro rfl
    rw [zero_pow hn0] at hdet
    exact hd0 hdet.symm
  let c : (kl p)ˣ := Units.mk0 a a0
  have hs : c⁻¹ • h ∈ LarsenPinkRootElements.SpecialFixedSubgroup (IterateFrobeniusGL n p f' (kl p)) := by
    refine mem_special_fixed_iterateFrobeniusGL_iff.2 ⟨DworkFamily.M.MonodromyDecompositionGroup.rat_smul ?_ hh, ?_⟩
    · show (a⁻¹) ^ (p ^ f') = a⁻¹
      rw [inv_pow, ha]
    · rw [DworkFamily.M.MonodromyDecompositionGroup.smul_val, Matrix.det_smul, Fintype.card_fin]
      show (a⁻¹) ^ n * _ = 1
      rw [inv_pow, hdet, inv_mul_cancel₀ hd0]
  obtain ⟨g, ⟨c₁, hc⟩, c', hc'⟩ := exists_preimage_scalar_pair_goursat specialLinearLargeFieldBound_holds DworkFamily.M.goursatSimpleFactor_holds Y₁ Y₂ hf' hn (hq f' hf' hpe) hl4 hl'
    (fun g => by rw [e1]; exact b2 g.1.1 g.1.2)
    (fun h h1 h2 => by
      obtain ⟨g, hg, hr⟩ := b1 h h1 h2
      refine ⟨⟨⟨g, geo_g0 P hg⟩, hg⟩, ?_⟩
      rw [e1]
      show Xp * Fp.rhob g * Xp⁻¹ = h
      rw [hr]
      group)
    (fun g => by rw [e2]; exact d2 g.1.1 g.1.2)
    (fun h h1 h2 => by
      obtain ⟨g, hg, hr⟩ := d1 h h1 h2
      refine ⟨⟨⟨g, geo_g0 P hg⟩, hg⟩, ?_⟩
      rw [e2]
      show Xl * Fl.rhob g * Xl⁻¹ = h
      rw [hr]
      group)
    (c⁻¹ • h) hs
  refine ⟨g.1.1, g.2, ⟨c₁ * c⁻¹, by rw [← e1, hc, mul_smul]⟩, c', ?_⟩
  have e3 := e2 g
  rw [hc'] at e3
  have e4 : Fl.rhob g.1.1 = Xl⁻¹ * (Xl * Fl.rhob g.1.1 * Xl⁻¹) * Xl := by group
  rw [e4, ← e3, mul_assoc, DworkFamily.M.MonodromyDecompositionGroup.smul_one_comm, inv_mul_cancel_left]

end DeRhamReciprocity.MonodromyResidualImage.BigMonodromySpecialLinearImage
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.FontaineMazurCoprimeCase

theorem grp_holds : BigMonodromy := by
  intro n hn
  obtain ⟨C0, hC⟩ := BigMonodromySpecialLinearImage.big2qN n hn
  refine ⟨C0, ?_⟩
  intro N u p f l _ _ jp jl Jp Jl Fp Fl hX hnp hlN hl hpl _ hup hul hT
  have hprimePowEqOne : (p : ZMod N) ^ f = 1 := by
    rw [hX.fo]
    exact pow_orderOf_eq_one _
  have hmod : p ^ f ≡ 1 [MOD N] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    exact hprimePowEqOne
  have hed : ∀ d, ∃ e' : ℕ, d ∣ n → 1 < d → e'.Prime ∧ e' ∣ N ∧ orderOf (u : ZMod e') = d := by
    intro d
    by_cases h : d ∣ n ∧ 1 < d
    · obtain ⟨e', h1, h2, h3⟩ := hX.ed d h.1 h.2
      exact ⟨e', fun _ _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨0, fun a b => absurd ⟨a, b⟩ h⟩
  choose e he using hed
  have hprm : DworkFamily.Q.HasPrimesOfPrescribedOrder n N u C0 e := fun d hd h1 => by
    obtain ⟨a1, a2, a3⟩ := he d hd h1
    exact ⟨a1, a2, hX.lg _ a1 a2, a3⟩
  obtain ⟨Xp, Xl, f', hf', hdvd, hmod', h1, -, h3, h4⟩ := hC N u p f l e jp jl Jp Jl Fp Fl hX.par
    hup.picardLefschetz_residual_of_unipotent hul.picardLefschetz_residual_of_unipotent hprm hX.cop hX.f0 hmod hl hpl hT hX.neg hX.triv
  have hff : f' = f := by
    refine Nat.dvd_antisymm hdvd ?_
    rw [hX.fo]
    apply orderOf_dvd_of_pow_eq_one
    have := (ZMod.natCast_eq_natCast_iff _ _ _).2 hmod'
    push_cast at this
    exact this
  subst hff
  have hq0 : p ^ f' ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  exact DworkFamily.DworkMonodromyAllRanks.GoursatStructureAnyRank.goursat_structure_of_detClass_trivial hX.par hq0 Xp Xl h1 h3 h4
    (geometric_detClass_trivial_coprime N n u p f' jp Jp Fp Xp hX.par hX.pN hX.cop hnp hf' hmod' (fun _ => DworkFamily.DworkPicardLefschetz.trace_det_of_picardLefschetz_unipotent hup) h1)

end DeRhamReciprocity.MonodromyResidualImage
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.ProjectiveSquares
open DworkFamily

theorem projSquare_mul {n p f : ℕ} [Fact p.Prime] {A B : GL (Fin n) (kl p)} (ha : DworkFamily.Q.PSq (p ^ f) A)
    (hb : DworkFamily.Q.PSq (p ^ f) B) : DworkFamily.Q.PSq (p ^ f) (A * B) := by
  have : CharP (kl p) p := AutomorphicRepresentationsGL.LB.char_kl
  obtain ⟨μ, hμ, x, hx, hxn⟩ := ha
  obtain ⟨ν, hν, y, hy, hyn⟩ := hb
  have e : ((μ * ν : (kl p)ˣ) : kl p) • (A * B).val = ((μ : kl p) • A.val) * ((ν : kl p) • B.val) := by
    simp only [Units.val_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [mul_comm (ν : kl p)]
  refine ⟨μ * ν, ?_, x * y, ?_, ?_⟩
  · rw [e]; exact DworkFamily.F.Fr.fix_mul hμ hν
  · rw [mul_pow, hx, hy]
  · rw [e, Matrix.det_mul, mul_pow, hxn, hyn]

end DeRhamReciprocity.MonodromyResidualImage.ProjectiveSquares

namespace DeRhamReciprocity.MonodromyResidualImage
open PolarisedDeformation DworkFamily DworkFamily.F

theorem sq_holds : PrimeSwitchJacobiStatement := by
  intro N n u p f l B _ _ jp jl Jp Jl Fp Fl L hX hP hup gr fd k0
  have hprimePowEqOne : (p : ZMod N) ^ f = 1 := by
    rw [hX.fo]
    exact pow_orderOf_eq_one _
  have hmod : p ^ f ≡ 1 [MOD N] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    exact hprimePowEqOne
  have hnp : ¬ p ∣ n := hP.1
  have hs0 := DworkFamily.FontaineMazurAllRanks.DworkCyclotomicAction.acts_through_neg_memPowersMod fd hX.par k0
  have hdet := FamilyDeterminant.exists_pow_eq_det_red N n u p f jp Jp Fp L 1 hX.par hX.pN hX.cop hX.f0 hmod hX.pw fd.1.fd k0 fd.1
    (one_mem _) one_ne_zero hs0
  obtain ⟨Y, h1, h2, h3⟩ := DworkFamily.FontaineMazurCoprimeCase.FamilySquareSmallPrime.family_square_of_det_pow Fp Fl L hX.par hmod hnp gr k0 hdet
  refine ⟨Y, h1, h2, fun g σ hov hσ hg => ?_⟩
  obtain ⟨k, hk, hs⟩ := h3 g σ hov hσ hg
  have hrat : ∀ g, ScalesParameterByRootOfUnity N n u g → ∃ c : (kl p)ˣ, DworkFamily.M.HasFrobeniusFixedEntries (p ^ f) (c • (Y⁻¹ * Fp.rhob g * Y⁻¹⁻¹)) :=
    fun g hg => by
      obtain ⟨μ, hμ⟩ := h1 g hg
      exact ⟨μ, fun i j => by simpa [Units.smul_def] using hμ i j⟩
  have hk0 : ScalesParameterByRootOfUnity N n u k := DworkFamily.DworkMonodromyAllRanks.DworkMonodromySubgroups.geo_g0 hX.par hk
  obtain ⟨c, hc⟩ := hrat k hk0
  obtain ⟨a, ha, han⟩ := DworkFamily.FontaineMazurCoprimeCase.geometric_detClass_trivial_coprime N n u p f jp Jp Fp Y⁻¹ hX.par hX.pN hX.cop hnp hX.f0 hmod
    (fun _ => DworkFamily.DworkPicardLefschetz.trace_det_of_picardLefschetz_unipotent hup) hrat k hk c hc
  have hsk : DworkFamily.Q.PSq (p ^ f) (Y⁻¹ * Fp.rhob k * Y) := by
    refine ⟨c, fun i j => by simpa [Units.smul_def] using hc i j, a, ha, ?_⟩
    rw [han]
    simp [Units.smul_def]
  have e : Y⁻¹ * Fp.rhob g * Y = Y⁻¹ * Fp.rhob g * (Fp.rhob k)⁻¹ * Y * (Y⁻¹ * Fp.rhob k * Y) := by group
  rw [e]
  exact ProjectiveSquares.projSquare_mul hs hsk

end DeRhamReciprocity.MonodromyResidualImage
end
end
section

namespace DeRhamReciprocity.MonodromyResidualImage.NontrivialInertia

theorem grp : DeRhamReciprocity.MonodromyResidualImage.BigMonodromy := DeRhamReciprocity.MonodromyResidualImage.grp_holds
theorem sq : DeRhamReciprocity.MonodromyResidualImage.PrimeSwitchJacobiStatement := DeRhamReciprocity.MonodromyResidualImage.sq_holds
theorem ine : DeRhamReciprocity.MonodromyResidualImage.SingularInertiaNontrivial := DeRhamReciprocity.MonodromyResidualImage.inertiaNontrivial_holds

end DeRhamReciprocity.MonodromyResidualImage.NontrivialInertia

end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.GeometricMonodromyImage
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DworkFamily DworkFamily.F DworkFamily.R DworkFamily.Q.R

def OuterElementActsOnRootsOfUnity : Prop := ∀ (N n u : ℕ) (L : Fld), IsDworkParameterAnyRank N n u → CM (kp L) L → K0 N n u ≤ L →
  ∀ s ∈ Gal (kp L), s ∉ Gal L → ∃ a, MemPowersMod N n u a ∧ ActsOnRootsOfUnityByPow N s (-a)

def PolarisedGeomTrivialMultiplier {N n u q : ℕ} [Fact q.Prime] {j : Qb →+* Ql q} {J : Jac q j} (F : Fam N n u q j J) : Prop :=
  ∀ (h : GK) (σ : G) (a : ZMod N), Over h σ → MemPowersMod N n u a → ActsOnRootsOfUnityByPow N σ (-a) → h tt ^ N = tt ^ N →
    ∃ (lam : GK → (kl q)ˣ) (Jm : GL (Fin n) (kl q)),
      (∀ g g', ScalesParameterByRootOfUnity N n u g → ScalesParameterByRootOfUnity N n u g' → lam (g * g') = lam g * lam g') ∧
      (∀ g, ScalesParameterByRootOfUnity N n u g → lam (h * g * h⁻¹) = lam g) ∧
      (∀ (t0 : Qb) (p : MoretBaillyTheory.PlaceOverPoint₂ t0) g (σ' : G) (b : ZMod q), (t0 = 0 ∨ t0 ^ N ≠ 1) → ScalesParameterByRootOfUnity N n u g →
        MoretBaillyTheory.DecOn p g Set.univ σ' → ActsOnRootsOfUnityByPow q σ' b → (lam g : kl q) * ((b.val : ℕ) : kl q) ^ (N - 2) = 1) ∧
      (∀ g, ScalesParameterByRootOfUnity N n u g → (F.rhob (h * g * h⁻¹)).val = (lam g : kl q) • (Jm.val * ((F.rhob g)⁻¹.val)ᵀ * Jm⁻¹.val)) ∧
      ∀ g, Geo g → lam g = 1

def ScPolM : Prop := ∀ (N n u p : ℕ) [Fact p.Prime] (j : Qb →+* Ql p) (J : Jac p j) (F : Fam N n u p j J),
  IsDworkParameterAnyRank N n u → ¬ p ∣ N → IntegralFamilyMonodromy F → IrG F → PolarisedGeomTrivialMultiplier F

def ScKer : Prop := ∀ (N n u p l : ℕ) [Fact p.Prime] [Fact l.Prime] (jp : Qb →+* Ql p) (Jp : Jac p jp)
  (Fp : Fam N n u p jp Jp) (O : IntegralFamilyMonodromy Fp) (L : Fld) (S : Sg (kp L)) (c : Qb) (Θ : ConjugationTransport N n u L c S)
  (Rl : Qb → Qb → Rep n (Ol l)) (op : G →* (kl p)ˣ) (ol : G →* (kl l)ˣ)
  (Ap Bp : PolarisedRepWithAdjoint S L n (kl p)) (Al Bl : PolarisedRepWithAdjoint S L n (kl l)) (Tp : Rep n (kl p)) (Tl : Rep n (kl l))
  (p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)) (Y : Fld) (k : ℕ), IsDworkParameterAnyRank N n u → ¬ p ∣ N → K0 N n u ≤ L → c ∈ kp L → c ≠ 0 →
  CM (kp L) L → IsTransportedFamily Ap N c Fp.R op → IsTransportedFamily Al N c Rl ol → IsTargetRep Bp Tp op → IsTargetRep Bl Tl ol →
  FiniteDimensional ℚ Y → GalOver ⊥ Y → L ≤ Y →
  ∃ K : Subgroup (FunctionFieldGaloisGroup (kp L)), K.Normal ∧ IsOpenGaloisSubgroup K ∧ (∀ h, MemPlaceDecompositionGroup p0 h → S.σ h = 1 → h ∈ K) ∧
    (∀ h ∈ K, S.σ h ∈ Gal L ∧ Ap.ρ h = 1 ∧ Al.ρ h = 1 ∧ Ap.Ad h = 1 ∧ Al.Ad h = 1 ∧ Bp.Ad h = 1 ∧
      Bl.Ad h = 1) ∧
    (∀ h ∈ K, S.σ h ∈ Gal Y) ∧
    (∀ h ∈ K, ∀ g, S.σ g ∈ Gal L → ∀ a b,
      (p : Ol p) ^ k ∣ (O.ro (Θ.g (g * h))).val a b - (O.ro (Θ.g g)).val a b) ∧
    ∀ (t0 : kp L) (pa : MoretBaillyTheory.PlaceOverPoint₂ (algebraMap (kp L) Qb t0)), (algebraMap (kp L) Qb t0) ^ N ≠ c →
      (∀ h, MemPlaceDecompositionGroup pa h → S.σ h = 1 → h ∈ K) →
      ∃ W : Fld, FiniteDimensional ℚ W ∧ kp L ≤ W ∧ ∀ h, MemPlaceDecompositionGroup pa h → S.σ h ∈ Gal W → h ∈ K

def ScAd : Prop := AdjointIrreducibleFiniteWitness → SingularInertiaNontrivial → ∀ (N n u p f l : ℕ) [Fact p.Prime] [Fact l.Prime] (jp : Qb →+* Ql p)
  (jl : Qb →+* Ql l) (Jp : Jac p jp) (Jl : Jac l jl) (Fp : Fam N n u p jp Jp) (Fl : Fam N n u l jl Jl)
  (O : IntegralFamilyMonodromy Fp) (L : Fld) (c : Qb) (S : Sg (kp L)) (Θ : ConjugationTransport N n u L c S) (Y0 : GL (Fin n) (kl p))
  (Ap : PolarisedRepWithAdjoint S L n (kl p)) (Al : PolarisedRepWithAdjoint S L n (kl l)), IsDworkParameterAnyRank N n u → ¬ p ∣ N → Pty p n → 0 < f →
  n ∣ p ^ f - 1 → K0 N n u ≤ L → c ∈ kp L → c ≠ 0 → GeometricMonodromyNontrivial Fp → BigMonodromyGoursatFq Fp Fl (p ^ f) → GoursatRationalStructure (p ^ f) Ap Al →
  (∀ h, Ap.ρ h = Y0⁻¹ * Fp.rhob (Θ.g h) * Y0) → (∀ h, Al.ρ h = 1⁻¹ * Fl.rhob (Θ.g h) * 1) →
  (∀ A : GL (Fin n) (kl p), C.Fix (p ^ f) A.val → A.val.det = 1 → ∃ g, Geo g ∧
    C.inn (Fp.rhob g).val = C.inn (Y0.val * A.val * Y0⁻¹.val)) →
  ∃ (k : ℕ) (T : Finset (FunctionFieldGaloisGroup (kp L))), (∀ t ∈ T, S.σ t = 1 ∧ Ap.Ad t = 1 ∧ Al.Ad t = 1) ∧
    ∀ (Sb : Subgroup G) (r : Rep n (Ol p)) (X : GL (Fin n) (Ol p)), IsHom Sb r →
      (∀ t ∈ T, ∃ s ∈ Sb, ∀ a b, (p : Ol p) ^ k ∣ (X * r s * X⁻¹).val a b - (O.ro (Θ.g t)).val a b) →
      AdIrr Sb (gen r)

def SymmetryOfEqualAdjoint : Prop := ∀ (F L : Fld) (S : Sg F) (n : ℕ) (K : Type) [Field K] (A B : PolarisedRepWithAdjoint S L n K) (h : FunctionFieldGaloisGroup F),
  0 < n → S.σ h ∉ Gal L → A.Ad h = B.Ad h → (B.J h).valᵀ = (B.J h).val → (A.J h).valᵀ = (A.J h).val

def ScX : Prop := ∀ (N n u p : ℕ) [Fact p.Prime] (jp : Qb →+* Ql p) (Jp : Jac p jp) (Fp : Fam N n u p jp Jp)
  (L : Fld) (c : Qb) (S : Sg (kp L)) (Θ : ConjugationTransport N n u L c S) (Y0 : GL (Fin n) (kl p)) (Ap : PolarisedRepWithAdjoint S L n (kl p))
  (op : G →* (kl p)ˣ) (p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)) (h : FunctionFieldGaloisGroup (kp L)), IsDworkParameterAnyRank N n u → ¬ p ∣ N → Fd L → K0 N n u ≤ L →
  ContainsTwoPRootsOfUnity p L → c ∈ kp L → c ≠ 0 → IsCyclotomicCharacterPower p N op → IsTransportedFamily Ap N c Fp.R op →
  (∀ g, Ap.ρ g = Y0⁻¹ * Fp.rhob (Θ.g g) * Y0) → (∀ g, S.σ g = 1 → Ap.lam g = 1) →
  (∃ (γ z : Qb) (e : ℕ) (τ' : G), γ ^ N = c ∧ (∃ c', GreenbergWilesCohomology.Conj c' ∧ c' γ = γ) ∧ e.Prime ∧ e ∣ N ∧
    orderOf (u : ZMod e) = n ∧ z ^ e = 1 ∧ z ≠ 1 ∧ τ' ∈ Gal (L ⊔ cyc N) ∧
    (∀ s ∈ Gal (kp L), red (Fp.R 1 0) (s * τ' * s⁻¹) = 1) ∧ τ' γ = z * γ) →
  MemPlaceDecompositionGroup p0 h → GreenbergWilesCohomology.Conj (S.σ h) →
  ∃ x, MemPlaceDecompositionGroup p0 x ∧ S.σ x ∈ Gal L ∧ S.σ h * S.σ x * (S.σ h)⁻¹ = (S.σ x)⁻¹ ∧ Ap.lam x = 1 ∧
    ∃ (P : GL (Fin n) (kl p)) (d : Fin n → kl p), Function.Injective d ∧
      (Ap.ρ x).val = P.val * Matrix.diagonal d * P⁻¹.val

end DeRhamReciprocity.MonodromyResidualImage.GeometricMonodromyImage
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial
noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.GeometricMultiplierPolarisation
open DeRhamReciprocity.MonodromyResidualImage.GeometricMonodromyImage (PolarisedGeomTrivialMultiplier)
open DworkFamily DworkFamily.R DworkFamily.ResidualMatchingAllRanks.DworkSpecialisation DworkFamily.ResidualMatchingAllRanks.DworkSpecialisation.G DworkFamily.ResidualMatchingAllRanks.DworkCurveMonodromyGroups DworkFamily.ResidualMatchingAllRanks.DworkCurvePolarisationInputs
open PolarisedDeformation
open _root_.DworkFamily.R.C in
theorem exists_polarised_rep_trivial_multiplier (prx : PolarisedRepConstruction) (dworkSpecialisationCompat_holds : DworkSpecialisationCompat) (N n u q : ℕ) [Fact q.Prime] (j : Qb →+* Ql q) (J : Jac q j)
    (F : Fam N n u q j J) (L : Fld) (c : Qb) (S : Sg (kp L)) (Θ : ConjugationTransport N n u L c S) (Y : GL (Fin n) (kl q))
    (om : G →* (kl q)ˣ) (par : IsDworkParameterAnyRank N n u) (cm : CM (kp L) L) (k0 : K0 N n u ≤ L)
    (out : ∀ s ∈ Gal (kp L), s ∉ Gal L → ∃ a, MemPowersMod N n u a ∧ ActsOnRootsOfUnityByPow N s (-a)) (hc : c ∈ kp L) (c0 : c ≠ 0)
    (iom : IsCyclotomicCharacterPower q N om) (pm : PolarisedGeomTrivialMultiplier F)
    (com : ∀ M : Mat n (kl q), (∀ g, Geo g → M * (F.rhob g).val = (F.rhob g).val * M) → ∃ a : kl q, M = a • 1) :
    ∃ A : PolarisedRepWithAdjoint S L n (kl q), IsTransportedFamily A N c F.R om ∧ (∀ h, A.ρ h = Y⁻¹ * F.rhob (Θ.g h) * Y) ∧
      ∀ h, S.σ h = 1 → A.lam h = 1 := by
  have hn : 0 < n := par.np.pos
  obtain ⟨cc, hcc⟩ : ∃ c : G, GreenbergWilesCohomology.Conj c := by
    obtain ⟨c, hc⟩ := CharactersWithLocalConditions.exists_conj (IsAlgClosed.lift : Qb →ₐ[ℚ] ℂ).toRingHom
    exact ⟨c, _, hc⟩
  have ccF : cc ∈ Gal (kp L) := (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx =>
    (IntermediateField.mem_fixedField_iff _ _).1 hx.2 cc (Subgroup.subset_closure hcc)
  obtain ⟨pl⟩ := (MoretBaillyTheory.placeExtension_holds Qb).1 (0 : Qb)
  obtain ⟨h₀, -, hh₀⟩ := S.lift 0 pl cc ccF (map_zero cc)
  have o₀ : S.σ h₀ ∉ Gal L := hh₀ ▸ cm.cx cc hcc
  obtain ⟨a, ha, hOm⟩ := out _ (S.mem h₀) o₀
  have hNt : Θ.g h₀ tt ^ N = tt ^ N := by
    have e1 : (Θ.γ / S.σ h₀ Θ.γ) ^ N = 1 := by
      have hfix : S.σ h₀ c = c := (IntermediateField.mem_fixingSubgroup_iff _ _).1 (S.mem h₀) c hc
      rw [div_pow, ← map_pow, Θ.hγ, hfix, div_self c0]
    rw [Θ.ht, mul_pow, kc_eq_algebraMap, ← map_pow, e1, map_one, one_mul]
  obtain ⟨lam, Jm, lmul, lconj, lloc, lpol, lgeo⟩ := pm (Θ.g h₀) (S.σ h₀) a (Θ.ovr h₀) ha hOm hNt
  set H : Subgroup (FunctionFieldGaloisGroup (kp L)) := (Gal L).comap S.σ with hH
  have inH : ∀ {h}, h ∈ H ↔ S.σ h ∈ Gal L := Iff.rfl
  have hR : ∀ a ∈ H, ∀ b ∈ H, F.rhob (Θ.g (a * b)) = F.rhob (Θ.g a) * F.rhob (Θ.g b) := fun a ha b hb => by
    rw [map_mul, F.mul _ _ (Θ.in0 a ha) (Θ.in0 b hb)]
  have hl : ∀ a ∈ H, ∀ b ∈ H, lam (Θ.g (a * b)) = lam (Θ.g a) * lam (Θ.g b) := fun a ha b hb => by
    rw [map_mul, lmul _ _ (Θ.in0 a ha) (Θ.in0 b hb)]
  have hlc : ∀ t ∈ H, ∀ g ∈ H, lam (Θ.g (t * g * t⁻¹)) = lam (Θ.g g) := fun t ht g hg => by
    rw [map_conj_of_map_mul_on_subgroup H (fun h => lam (Θ.g h)) hl ht hg, mul_comm (lam (Θ.g t)), mul_inv_cancel_right]
  have hout : ∀ s g, S.σ s ∉ Gal L → S.σ g ∈ Gal L → s * g * s⁻¹ = h₀ * ((h₀⁻¹ * s) * g * (h₀⁻¹ * s)⁻¹) * h₀⁻¹ := by
    intro s g _ _
    group
  have hx : ∀ s g, S.σ s ∉ Gal L → S.σ g ∈ Gal L → S.σ ((h₀⁻¹ * s) * g * (h₀⁻¹ * s)⁻¹) ∈ Gal L :=
    fun s g _ hg => conj_in cm _ _ hg
  obtain ⟨A, hρ, hlam, -⟩ := prx L S n (kl q) (fun h => Y⁻¹ * F.rhob (Θ.g h) * Y) (fun h => lam (Θ.g h))
    (fun s => Y⁻¹ * Jm * tI (F.rhob (Θ.g (h₀⁻¹ * s))) * tI Y) cm
    (fun a b ha hb => by
      show Y⁻¹ * F.rhob (Θ.g (a * b)) * Y = _
      rw [hR a ha b hb]; group)
    (fun a b ha hb => by
      show lam (Θ.g (a * b)) = _
      rw [hl a ha b hb])
    (fun s g hg => by
      show lam (Θ.g (s * g * s⁻¹)) = lam (Θ.g g)
      by_cases hs : S.σ s ∈ Gal L
      · exact hlc s hs g hg
      · rw [hout s g hs hg, map_mul, map_mul, map_inv, lconj _ (Θ.in0 _ (hx s g hs hg))]
        exact hlc _ (cross cm o₀ hs) g hg)
    (fun s g hs hg => by
      have ht : h₀⁻¹ * s ∈ H := cross cm o₀ hs
      have e1 := lpol _ (Θ.in0 _ (hx s g hs hg))
      rw [← map_inv, ← map_mul, ← map_mul, ← hout s g hs hg, map_conj_of_map_mul_on_subgroup H (fun h => F.rhob (Θ.g h)) hR ht hg,
        hlc _ ht g hg] at e1
      exact pol_core Y Jm _ _ _ _ e1)
    (fun M hM => by
      obtain ⟨b, hb⟩ := com (Y.val * M * Y⁻¹.val) fun g hg => by
        obtain ⟨h, h1, rfl⟩ := Θ.geo' g hg
        exact comm_conj Y _ M (hM h (by rw [h1]; exact (Gal L).one_mem))
      refine ⟨b, ?_⟩
      have h1 : Y⁻¹.val * Y.val = 1 := by rw [← Units.val_mul]; simp
      calc M = Y⁻¹.val * (Y.val * M * Y⁻¹.val) * Y.val := by
            simp only [mul_assoc, h1, mul_one]
            simp only [← mul_assoc, h1, one_mul]
        _ = b • 1 := by rw [hb]; simp)
  have hone : F.rhob (Θ.g 1) = 1 := pm_one H (fun h => F.rhob (Θ.g h)) hR
  refine ⟨A, ⟨?_, ?_, ?_⟩, fun h => by rw [hρ], fun h hσ => by simp only [hlam]; exact lgeo _ (Θ.geo h hσ)⟩
  ·
    obtain ⟨S0, hS0⟩ := F.cont
    obtain ⟨T0, hT0⟩ := fix_gens cm.fd
    obtain ⟨T', hT'⟩ := Θ.opn (S0 ∪ S0.image (Θ.g h₀).symm)
    refine ⟨T' ∪ T0.image kc, fun h hf => ?_⟩
    have hL : S.σ h ∈ Gal L := hT0 _ fun x hx => by
      have e := hf (kc x) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))
      rw [S.act] at e
      exact eq_of_kc_eq e
    have hfix := hT' h fun z hz => hf z (Finset.mem_union_left _ hz)
    have r1 : F.rhob (Θ.g h) = 1 := by
      rw [← hone]
      exact hS0 _ _ (Θ.in0 h hL) (Θ.in0 1 (by rw [map_one]; exact (Gal L).one_mem)) fun y hy => by
        rw [hfix y (Finset.mem_union_left _ hy), map_one]; rfl
    have hL2 := conj_in cm h₀ h hL
    have r2 : F.rhob (Θ.g (h₀ * h * h₀⁻¹)) = 1 := by
      rw [← hone]
      refine hS0 _ _ (Θ.in0 _ hL2) (Θ.in0 1 (by rw [map_one]; exact (Gal L).one_mem)) fun y hy => ?_
      have e := hfix _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy))
      rw [map_mul, map_mul, map_inv, map_one]
      show Θ.g h₀ (Θ.g h ((Θ.g h₀).symm y)) = y
      rw [e]
      exact (Θ.g h₀).apply_symm_apply y
    refine ⟨hL, by rw [hρ]; show Y⁻¹ * F.rhob (Θ.g h) * Y = 1; rw [r1]; simp, ?_⟩
    rw [hlam]
    have e := lpol _ (Θ.in0 h hL)
    rw [← map_inv, ← map_mul, ← map_mul, r2, r1] at e
    apply Units.ext
    refine one_smul_eq hn _ ?_
    have h2 : Jm.val * Jm⁻¹.val = 1 := by rw [← Units.val_mul]; simp
    simpa [h2] using e
  · rw [hρ]
    exact dworkSpecialisationCompat_holds N n u q j J F L c S Θ Y par k0 hc c0
  · intro x pl' hx g hg hgL
    rw [hlam]
    obtain ⟨p', hp'⟩ := Θ.plc x pl'
    obtain ⟨b, hb⟩ := iom.1 (S.σ g)
    have ne : (x / Θ.γ) ^ N ≠ 1 := by
      rw [div_pow, Θ.hγ]
      intro e
      exact hx ((div_eq_one_iff_eq c0).1 e)
    have l1 := lloc _ p' (Θ.g g) (S.σ g) b (Or.inr ne) (Θ.in0 g hgL) (hp' g hg) hb
    have o1 := iom.2 (S.σ g) b hb
    apply Units.ext
    show (lam (Θ.g g) : kl q) = om (S.σ g)
    linear_combination (om (S.σ g) : kl q) * l1 - (lam (Θ.g g) : kl q) * o1
end DeRhamReciprocity.MonodromyResidualImage.GeometricMultiplierPolarisation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.GeometricMonodromyImage
namespace OuterConjugation
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DworkFamily DworkFamily.F DworkFamily.R

theorem conj_sq {c : G} (hc : GreenbergWilesCohomology.Conj c) : c * c = 1 := by
  obtain ⟨φ, hφ⟩ := hc
  exact AlgEquiv.ext fun z => φ.injective (by
    show φ (c (c z)) = φ z
    rw [hφ, hφ, Complex.conj_conj])

theorem conj_inv {c : G} (hc : GreenbergWilesCohomology.Conj c) : c⁻¹ = c := inv_eq_of_mul_eq_one_right (conj_sq hc)

theorem conj_root {c : G} (hc : GreenbergWilesCohomology.Conj c) {N : ℕ} (hN : 0 < N) {w : Qb} (hw : w ^ N = 1) : c w = w⁻¹ := by
  obtain ⟨φ, hφ⟩ := hc
  have h1 : ‖φ w‖ = 1 := Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, hw, map_one]) hN.ne'
  have h2 : φ (c w * w) = 1 := by
    rw [map_mul, hφ, Complex.conj_mul', h1]
    simp
  exact eq_inv_of_mul_eq_one_left (φ.injective (h2.trans (map_one φ).symm))

theorem fix_root {τ : G} {N : ℕ} (hτ : τ ∈ Gal (cyc N)) {w : Qb} (hw : w ^ N = 1) : τ w = w :=
  mem_Gal.1 hτ w (IntermediateField.subset_adjoin _ _ hw)

theorem inv_app {τ : G} {a b : Qb} (h : τ b = a) : τ⁻¹ a = b := by
  rw [← h]
  exact τ.symm_apply_apply b

theorem y_act {c τ : G} (hc : GreenbergWilesCohomology.Conj c) {N : ℕ} (hN : 0 < N) (hτ : τ ∈ Gal (cyc N)) {γ z : Qb}
    (hγ0 : γ ≠ 0) (hcγ : c (γ ^ N) = γ ^ N) (hz : z ^ N = 1) (hτγ : τ γ = z * γ) :
    (τ * (c * τ⁻¹ * c)) γ = z ^ 2 * γ := by
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_pow hN.ne'] at hz
    exact zero_ne_one hz
  set w := c γ / γ with hw
  have hcw : c γ = w * γ := by rw [hw, div_mul_cancel₀ _ hγ0]
  have hwN : w ^ N = 1 := by
    rw [hw, div_pow, ← map_pow, hcγ, div_self (pow_ne_zero _ hγ0)]
  have hτinv : τ⁻¹ ∈ Gal (cyc N) := (Gal (cyc N)).inv_mem hτ
  have e1 : τ⁻¹ γ = z⁻¹ * γ := inv_app (by rw [map_mul, map_inv₀, fix_root hτ hz, hτγ, inv_mul_cancel_left₀ hz0])
  have e2 : τ⁻¹ (c γ) = w * z⁻¹ * γ := by
    rw [hcw, map_mul, fix_root hτinv hwN, e1, mul_assoc]
  have hw0 : w ≠ 0 := fun e => by
    rw [e, zero_pow hN.ne'] at hwN
    exact zero_ne_one hwN
  have e3 : c (w * z⁻¹ * γ) = z * γ := by
    rw [map_mul, map_mul, map_inv₀, conj_root hc hN hwN, conj_root hc hN hz, inv_inv, hcw]
    field_simp
  have e4 : τ (z * γ) = z ^ 2 * γ := by rw [map_mul, fix_root hτ hz, hτγ]; ring
  simp only [AlgEquiv.mul_apply]
  rw [e2, e3, e4]

theorem y_mem {L : Fld} (cm : CM (kp L) L) {c τ : G} (hc : c ∈ Gal (kp L)) (hcL : c ∉ Gal L) (hτ : τ ∈ Gal L) :
    τ * (c * τ⁻¹ * c) ∈ Gal L := by
  have hτk : τ ∈ Gal (kp L) := Gal_anti cm.le hτ
  have h1 : c * τ⁻¹ ∉ Gal L := fun e => hcL (by simpa using (Gal L).mul_mem e hτ)
  have h2 : c * τ⁻¹ * c ∈ Gal L :=
    cm.two _ ((Gal (kp L)).mul_mem hc ((Gal (kp L)).inv_mem hτk)) _ hc h1 hcL
  exact (Gal L).mul_mem hτ h2

theorem y_inv {c τ : G} (hc : GreenbergWilesCohomology.Conj c) : c * (τ * (c * τ⁻¹ * c)) * c⁻¹ = (τ * (c * τ⁻¹ * c))⁻¹ := by
  have hcc := conj_sq hc
  rw [conj_inv hc]
  simp only [mul_inv_rev, inv_inv, conj_inv hc, mul_assoc, hcc, mul_one]

theorem om_eq_one_of_mu {p N : ℕ} [Fact p.Prime] {L : Fld} {om : G →* (kl p)ˣ} (hmu : ContainsTwoPRootsOfUnity p L) (iom : IsCyclotomicCharacterPower p N om)
    {y : G} (hy : y ∈ Gal L) : om y = 1 := by
  have hO : ActsOnRootsOfUnityByPow p y 1 := fun w hw => by
    have hwL : w ∈ L := hmu w (by rw [mul_comm, pow_mul, hw, one_pow])
    rw [mem_Gal.1 hy w hwL, ZMod.val_one, pow_one]
  have h := iom.2 y 1 hO
  rw [ZMod.val_one, Nat.cast_one, one_pow, mul_one] at h
  exact Units.ext h

end OuterConjugation
end DeRhamReciprocity.MonodromyResidualImage.GeometricMonodromyImage
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.GeometricMonodromyImage
namespace RootOfUnityOrder
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DworkFamily DworkFamily.F DworkFamily.R

theorem inj_pow {e N n u : ℕ} [Fact e.Prime] (hN : 0 < N) (heN : e ∣ N) (ho : orderOf (u : ZMod e) = n)
    {e0 : ZMod N} (he0 : IsUnit e0) {w : Qbˣ} (hw : orderOf w = e) :
    Function.Injective fun i : Fin n => (w : Qb) ^ (e0 * (u : ZMod N) ^ i.val).val := by
  haveI : NeZero N := ⟨hN.ne'⟩
  intro i k hik
  simp only at hik
  have hik' : w ^ (e0 * (u : ZMod N) ^ i.val).val = w ^ (e0 * (u : ZMod N) ^ k.val).val :=
    Units.ext (by simpa only [Units.val_pow_eq_pow_val] using hik)
  have h1 := (pow_eq_pow_iff_modEq.1 hik')
  rw [hw] at h1
  have h2 := (ZMod.natCast_eq_natCast_iff _ _ e).2 h1
  rw [ZMod.natCast_val, ZMod.natCast_val] at h2
  have h3 : ((e0 * (u : ZMod N) ^ i.val).cast : ZMod e) = (ZMod.castHom heN (ZMod e)) (e0 * (u : ZMod N) ^ i.val) := rfl
  have h4 : ((e0 * (u : ZMod N) ^ k.val).cast : ZMod e) = (ZMod.castHom heN (ZMod e)) (e0 * (u : ZMod N) ^ k.val) := rfl
  rw [h3, h4, map_mul, map_mul, map_pow, map_pow, map_natCast] at h2
  have h5 := (he0.map (ZMod.castHom heN (ZMod e))).mul_left_cancel h2
  exact Fin.ext (pow_injOn_Iio_orderOf (by simpa [ho] using i.2) (by simpa [ho] using k.2) h5)

theorem ord_w {e : ℕ} [he : Fact e.Prime] (he2 : e ≠ 2) {z : Qbˣ} (hze : z ^ e = 1) (hz1 : z ≠ 1) :
    orderOf (z ^ 2)⁻¹ = e := by
  have h1 : orderOf z = e := orderOf_eq_prime hze hz1
  rw [orderOf_inv, orderOf_pow' z two_ne_zero, h1]
  have : Nat.gcd e 2 = 1 := (Nat.coprime_primes he.out Nat.prime_two).2 he2
  rw [this, Nat.div_one]

theorem n_le {u n : ℕ} (ho : orderOf (u : ZMod 2) = n) : n ≤ 1 := by
  rw [← ho]
  have h : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases h (u : ZMod 2) with e | e <;> rw [e]
  · rw [orderOf_eq_zero_iff'.2 fun m hm => by rw [zero_pow hm.ne']; decide]
    omega
  · rw [orderOf_one]

end RootOfUnityOrder
end DeRhamReciprocity.MonodromyResidualImage.GeometricMonodromyImage
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.GeometricMonodromyImage
namespace ReductionDiagonal
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DworkFamily DworkFamily.F DworkFamily.R

theorem rd_V0_eq_diagonal_residue {N n u p : ℕ} [Fact p.Prime] {jp : Qb →+* Ql p} {Jp : Jac p jp} (Fp : Fam N n u p jp Jp)
    {e0 : ZMod N} (hv : ∀ z : Qb, z ^ N = 1 →
      (gn (Fp.V0 1 z)).val = Matrix.diagonal fun i : Fin n => jp z ^ (e0 * (u : ZMod N) ^ i.val).val)
    {w : Qb} (hw : w ^ N = 1) :
    (rd (Fp.V0 1 w)).val = Matrix.diagonal fun i => IsLocalRing.residue (Ol p) ((Fp.V0 1 w).val i i) := by
  ext i k
  by_cases hik : i = k
  · subst hik
    simp [rd, Matrix.GeneralLinearGroup.map]
  · have h0 : (Fp.V0 1 w).val i k = 0 := by
      have := DworkFamily.F.Fr.zeroFibre_rootOfUnity_entries Fp hv hw i k
      rw [if_neg hik] at this
      exact Subtype.ext this
    rw [Matrix.diagonal_apply_ne _ hik]
    simp [rd, Matrix.GeneralLinearGroup.map, h0]

theorem res_inj {N p : ℕ} [Fact p.Prime] (hN : 0 < N) (hpN : ¬ p ∣ N) {a b : Ol p} (ha : a ^ N = 1)
    (hb : b ^ N = 1) (h : IsLocalRing.residue (Ol p) a = IsLocalRing.residue (Ol p) b) : a = b := by
  have hx : (a * b ^ (N - 1)) ^ N = 1 := by
    rw [mul_pow, ← pow_mul, mul_comm (N - 1), pow_mul, hb, one_pow, ha, one_mul]
  have hbN : b ^ (N - 1) * b = 1 := by rw [← pow_succ, Nat.sub_add_cancel hN, hb]
  have hr : IsLocalRing.residue (Ol p) (a * b ^ (N - 1)) = 1 := by
    rw [map_mul, map_pow, h, ← map_pow, ← map_mul, ← pow_succ', Nat.sub_add_cancel hN, hb, map_one]
  have h1 := DworkFamily.F.Fr.root_res hN hpN _ hx hr
  calc a = a * (b ^ (N - 1) * b) := by rw [hbN, mul_one]
    _ = (a * b ^ (N - 1)) * b := by ring
    _ = b := by rw [h1, one_mul]

end ReductionDiagonal
end DeRhamReciprocity.MonodromyResidualImage.GeometricMonodromyImage
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.GeometricMonodromyImage
namespace DiagonalMonodromy
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DworkFamily DworkFamily.F DworkFamily.R

theorem rho_diag {N n u p : ℕ} [Fact p.Prime] {jp : Qb →+* Ql p} {Jp : Jac p jp} (Fp : Fam N n u p jp Jp)
    {L : Fld} {c : Qb} {S : Sg (kp L)} {Ap : PolarisedRepWithAdjoint S L n (kl p)} {op : G →* (kl p)ˣ} {p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)}
    (hN : 0 < N) (hpN : ¬ p ∣ N) (cm : CM (kp L) L) (k0 : K0 N n u ≤ L) (hc : c ∈ kp L) (hc0 : c ≠ 0)
    (tp : IsTransportedFamily Ap N c Fp.R op) {γ : Qb} {z : Qbˣ} {e : ℕ} [Fact e.Prime] (heN : e ∣ N)
    (ho : orderOf (u : ZMod e) = n) (hze : z ^ e = 1) (hz1 : z ≠ 1) (hγN : γ ^ N = c) {x : FunctionFieldGaloisGroup (kp L)}
    (hx : MemPlaceDecompositionGroup p0 x) (hxL : S.σ x ∈ Gal L) (hxγ : S.σ x γ = (z : Qb) ^ 2 * γ)
    (hR1 : red (Fp.R 1 0) (S.σ x) = 1) :
    ∃ (P : GL (Fin n) (kl p)) (d : Fin n → kl p), Function.Injective d ∧
      (Ap.ρ x).val = P.val * Matrix.diagonal d * P⁻¹.val := by
  have fdL : FiniteDimensional ℚ L := cm.fd
  obtain ⟨-, X', hX'⟩ := DworkFamily.R.I.isHom_red_and_exists_conj tp hN hc0 cm p0
  obtain ⟨W, hW⟩ := (Fp.v0c L c γ fdL k0 (cm.le hc) hγN hc0).red
  have hγ0 : γ ≠ 0 := fun e => hc0 (by rw [← hγN, e, zero_pow hN.ne'])
  have hzN : (z : Qb) ^ N = 1 := by
    obtain ⟨m, rfl⟩ := heN
    rw [pow_mul, ← Units.val_pow_eq_pow_val, hze, Units.val_one, one_pow]
  set w : Qb := ((z : Qb) ^ 2)⁻¹ with hwdef
  have hwN : w ^ N = 1 := by rw [hwdef, inv_pow, ← pow_mul, mul_comm, pow_mul, hzN, one_pow, inv_one]
  have hq : γ / S.σ x γ = w := by
    rw [hxγ, hwdef]
    field_simp
  have hyK : S.σ x ∈ Gal (K0 N n u) := Gal_anti k0 hxL
  have hV : Fp.V0 (S.σ x) w = Fp.V0 1 w * Fp.R 1 0 (S.σ x) := by
    have := Fp.v0mul 1 (S.σ x) w 1 (one_mem _) hyK hwN (one_pow _)
    rw [one_mul, AlgEquiv.one_apply, mul_one] at this
    rw [this, Fp.v0R _ hyK]
  have e1 : Ap.ρ x = (X' * W) * rd (Fp.V0 1 w) * (X' * W)⁻¹ := by
    rw [hX' x hx hxL, hW _ hxL]
    show X' * (W * rd (Fp.V0 (S.σ x) (γ / S.σ x γ)) * W⁻¹) * X'⁻¹ = _
    have h1 : rd (Fp.R 1 0 (S.σ x)) = 1 := hR1
    rw [hq, hV, show rd (Fp.V0 1 w * Fp.R 1 0 (S.σ x)) = rd (Fp.V0 1 w) * rd (Fp.R 1 0 (S.σ x)) from
      map_mul (Matrix.GeneralLinearGroup.map (IsLocalRing.residue (Ol p))) _ _, h1, mul_one]
    group
  obtain ⟨e0, he0, hv⟩ := Fp.v0z
  have hD := ReductionDiagonal.rd_V0_eq_diagonal_residue Fp hv hwN
  refine ⟨X' * W, fun i => IsLocalRing.residue (Ol p) ((Fp.V0 1 w).val i i), ?_, ?_⟩
  · intro i k hik
    simp only at hik
    have ai := DworkFamily.F.Fr.zeroFibre_rootOfUnity_entries Fp hv hwN i i
    have ak := DworkFamily.F.Fr.zeroFibre_rootOfUnity_entries Fp hv hwN k k
    rw [if_pos rfl] at ai ak
    have rt : ∀ m : ℕ, (jp w ^ m) ^ N = 1 := fun m => by
      rw [← pow_mul, mul_comm, pow_mul, ← map_pow, hwN, map_one, one_pow]
    have ha : ((Fp.V0 1 w).val i i) ^ N = 1 := Subtype.ext (by
      rw [SubmonoidClass.coe_pow, ai, rt]; rfl)
    have hb : ((Fp.V0 1 w).val k k) ^ N = 1 := Subtype.ext (by
      rw [SubmonoidClass.coe_pow, ak, rt]; rfl)
    have hab := ReductionDiagonal.res_inj hN hpN ha hb hik
    have e2 : jp w ^ (e0 * (u : ZMod N) ^ i.val).val = jp w ^ (e0 * (u : ZMod N) ^ k.val).val := by
      rw [← ai, ← ak, hab]
    rw [← map_pow, ← map_pow] at e2
    have e3 := jp.injective e2
    by_cases he2 : e = 2
    · subst he2
      have := RootOfUnityOrder.n_le ho
      exact Fin.ext (by omega)
    · have hwu : ((((z ^ 2)⁻¹ : Qbˣ)) : Qb) = w := by
        rw [hwdef, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
      have hinj := RootOfUnityOrder.inj_pow hN heN ho he0 (RootOfUnityOrder.ord_w he2 hze hz1)
      rw [hwu] at hinj
      exact hinj e3
  · rw [e1, Units.val_mul, Units.val_mul, hD]

end DiagonalMonodromy
end DeRhamReciprocity.MonodromyResidualImage.GeometricMonodromyImage
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.GeometricMonodromyImage
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DworkFamily DworkFamily.F DworkFamily.R

theorem scX_holds : ScX := by
  intro N n u p _ jp Jp Fp L c S Θ Y0 Ap op p0 h par hpN fd k0 hmu hc hc0 hop tp hAp hlam hkum hh hcj
  obtain ⟨γ, z, e, τ', hγN, -, he, heN, ho, hze, hz1, hτ, hR, hτγ⟩ := hkum
  haveI : Fact e.Prime := ⟨he⟩
  have cm : CM (kp L) L := fd.1
  have hN : 0 < N := by have := par.three; omega
  have hτL : τ' ∈ Gal L := (DworkFamily.R.Z.gal_sup hτ).1
  have hτC : τ' ∈ Gal (cyc N) := (DworkFamily.R.Z.gal_sup hτ).2
  have hcL : S.σ h ∉ Gal L := cm.cx _ hcj
  have hyL := OuterConjugation.y_mem cm (S.mem h) hcL hτL
  have hyk : τ' * (S.σ h * τ'⁻¹ * S.σ h) ∈ Gal (kp L) := Gal_anti cm.le hyL
  obtain ⟨x, hx, hσx⟩ := S.lift 0 p0 _ hyk (map_zero _)
  have hxL : S.σ x ∈ Gal L := by rw [hσx]; exact hyL
  have hγ0 : γ ≠ 0 := fun e => hc0 (by rw [← hγN, e, zero_pow hN.ne'])
  have hz0 : z ≠ 0 := fun e => by
    rw [e, zero_pow he.ne_zero] at hze
    exact zero_ne_one hze
  have hzN : z ^ N = 1 := by
    obtain ⟨m, rfl⟩ := heN
    rw [pow_mul, hze, one_pow]
  have fdL : FiniteDimensional ℚ L := cm.fd
  have hom : IsHom (Gal L) (red (Fp.R 1 0)) :=
    (Fp.rep L 1 0 fdL k0 (one_mem L) (zero_mem L) one_ne_zero (by rw [zero_pow hN.ne']; exact zero_ne_one)).1.red
  have r1 : red (Fp.R 1 0) τ' = 1 := by
    have := hR 1 (Gal (kp L)).one_mem
    rwa [one_mul, inv_one, mul_one] at this
  have hg : S.σ h * τ' * (S.σ h)⁻¹ ∈ Gal L := by
    rw [OuterConjugation.conj_inv hcj]
    have h1 : S.σ h * τ' ∉ Gal L := fun e => hcL (by simpa using (Gal L).mul_mem e ((Gal L).inv_mem hτL))
    exact cm.two _ ((Gal (kp L)).mul_mem (S.mem h) (Gal_anti cm.le hτL)) _ (S.mem h) h1 hcL
  have r2 : red (Fp.R 1 0) (S.σ h * τ' * (S.σ h)⁻¹) = 1 := hR _ (S.mem h)
  have hinv : S.σ h * τ'⁻¹ * S.σ h = (S.σ h * τ' * (S.σ h)⁻¹)⁻¹ := by
    simp only [mul_inv_rev, inv_inv, OuterConjugation.conj_inv hcj, mul_assoc]
  have r3 : red (Fp.R 1 0) (S.σ h * τ'⁻¹ * S.σ h) = 1 := by
    have e1 := hom _ ((Gal L).inv_mem hg) _ hg
    rw [inv_mul_cancel, DworkFamily.R.I.hom_one hom, r2, mul_one] at e1
    rw [hinv, ← e1]
  have hR1 : red (Fp.R 1 0) (S.σ x) = 1 := by
    rw [hσx, hom _ hτL _ (by rw [hinv]; exact (Gal L).inv_mem hg), r1, r3, one_mul]
  have hxγ : S.σ x γ = ((Units.mk0 z hz0 : Qbˣ) : Qb) ^ 2 * γ := by
    rw [hσx, Units.val_mk0]
    exact OuterConjugation.y_act hcj hN hτC hγ0 (by rw [hγN]; exact mem_Gal.1 (S.mem h) c hc) hzN hτγ
  refine ⟨x, hx, hxL, by rw [hσx]; exact OuterConjugation.y_inv hcj, ?_, ?_⟩
  · have h0c : (0 : Qb) ^ N ≠ c := by rw [zero_pow hN.ne']; exact hc0.symm
    rw [tp.lamD 0 p0 h0c x hx hxL]
    exact OuterConjugation.om_eq_one_of_mu hmu hop hxL
  · exact DiagonalMonodromy.rho_diag Fp hN hpN cm k0 hc hc0 tp heN ho
      (Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_mk0, hze, Units.val_one]))
      (fun e => hz1 (by simpa using congrArg Units.val e)) hγN hx hxL hxγ hR1

end DeRhamReciprocity.MonodromyResidualImage.GeometricMonodromyImage
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.CommonFiniteExtension
open PolarisedDeformation DworkFamily DworkFamily.R DeRhamReciprocity.MonodromyResidualImage DeRhamReciprocity.MonodromyResidualImage.InnerNormalCore DeRhamReciprocity.MonodromyResidualImage.OpenLevelKernel DeRhamReciprocity.MonodromyResidualImage.FiniteLevelTriviality₂ DeRhamReciprocity.MonodromyResidualImage.KernelConjugationFiniteness

theorem exists_finiteDimensional_gal_le_five (A B C D E : Fld) (fa : FiniteDimensional ℚ A) (fb : FiniteDimensional ℚ B)
    (fc : FiniteDimensional ℚ C) (fd : FiniteDimensional ℚ D) (fe : FiniteDimensional ℚ E) :
    ∃ W : Fld, FiniteDimensional ℚ W ∧ Gal W ≤ Gal A ∧ Gal W ≤ Gal B ∧ Gal W ≤ Gal C ∧ Gal W ≤ Gal D ∧
      Gal W ≤ Gal E := by
  have : FiniteDimensional ℚ (A ⊔ B : Fld) := IntermediateField.finiteDimensional_sup _ _
  have : FiniteDimensional ℚ (A ⊔ B ⊔ C : Fld) := IntermediateField.finiteDimensional_sup _ _
  have : FiniteDimensional ℚ (A ⊔ B ⊔ C ⊔ D : Fld) := IntermediateField.finiteDimensional_sup _ _
  have : FiniteDimensional ℚ (A ⊔ B ⊔ C ⊔ D ⊔ E : Fld) := IntermediateField.finiteDimensional_sup _ _
  exact ⟨_, this, Gal_anti (le_sup_left.trans (le_sup_left.trans (le_sup_left.trans le_sup_left))),
    Gal_anti (le_sup_right.trans (le_sup_left.trans (le_sup_left.trans le_sup_left))),
    Gal_anti (le_sup_right.trans (le_sup_left.trans le_sup_left)), Gal_anti (le_sup_right.trans le_sup_left),
    Gal_anti le_sup_right⟩

end DeRhamReciprocity.MonodromyResidualImage.CommonFiniteExtension

namespace DeRhamReciprocity.MonodromyResidualImage.GeometricMonodromyImage
open PolarisedDeformation DworkFamily DworkFamily.R DeRhamReciprocity.MonodromyResidualImage DeRhamReciprocity.MonodromyResidualImage.InnerNormalCore DeRhamReciprocity.MonodromyResidualImage.OpenLevelKernel DeRhamReciprocity.MonodromyResidualImage.FiniteLevelTriviality₂ DeRhamReciprocity.MonodromyResidualImage.KernelConjugationFiniteness DeRhamReciprocity.MonodromyResidualImage.CommonFiniteExtension

theorem scKer_holds : ScKer := by
  intro N n u p l _ _ jp Jp Fp O L S c Θ Rl op ol Ap Bp Al Bl Tp Tl p0 Y k hP hpN hK hc hc0 hC hAp hAl hBp hBl
    fY gY hLY
  have hN : N ≠ 0 := by have := hP.three; omega
  let U := InnerKernelSubgroup Ap ⊓ InnerKernelSubgroup Al ⊓ K4 O Θ k
  have hn : ∀ g h, S.σ g ∈ Gal L → h ∈ U → g * h * g⁻¹ ∈ U := fun g h hg hh =>
    ⟨⟨conj_mem_innerKernelSubgroup Ap g h hg hh.1.1, conj_mem_innerKernelSubgroup Al g h hg hh.1.2⟩, conj_mem_K4 O Θ k g h hg hh.2⟩
  have pt : ∀ (a : Qb) (pl : MoretBaillyTheory.PlaceOverPoint₂ a), a ^ N ≠ c → a ∈ L → ∃ M : Fld, FiniteDimensional ℚ M ∧
      ∀ g, MemPlaceDecompositionGroup pl g → S.σ g ∈ Gal L → S.σ g ∈ Gal M → g ∈ U ∧ Bp.Ad g = 1 ∧ Bl.Ad g = 1 := by
    intro a pl ha haL
    obtain ⟨M1, f1, e1⟩ := exists_finite_field_trivial_on_stabiliser hAp hC.fd a pl ha haL
    obtain ⟨M2, f2, e2⟩ := exists_finite_field_trivial_on_stabiliser hAl hC.fd a pl ha haL
    obtain ⟨M3, f3, e3⟩ := spk O Θ hN hK hc hc0 hC.fd k a pl ha haL
    obtain ⟨M4, f4, e4⟩ := hBp.sm
    obtain ⟨M5, f5, e5⟩ := hBl.sm
    obtain ⟨M, fM, w1, w2, w3, w4, w5⟩ := exists_finiteDimensional_gal_le_five M1 M2 M3 M4 M5 f1 f2 f3 f4 f5
    refine ⟨M, fM, fun g hg hgL hm => ⟨⟨⟨⟨hgL, e1 g hg hgL (w1 hm)⟩, ⟨hgL, e2 g hg hgL (w2 hm)⟩⟩,
      ⟨hgL, e3 g hg hgL (w3 hm)⟩⟩, ?_, ?_⟩⟩
    · exact DworkFamily.R.L.ad_one Bp hgL (by rw [hBp.hρ g hgL]; exact e4 _ hgL (w4 hm))
    · exact DworkFamily.R.L.ad_one Bl hgL (by rw [hBl.hρ g hgL]; exact e5 _ hgL (w5 hm))
  have oL : ∃ T : Finset Kb, ∀ h : FunctionFieldGaloisGroup (kp L), (∀ z ∈ T, h.1 z = z) → S.σ h ∈ Gal L := by
    obtain ⟨T, hT⟩ := hAp.opn
    exact ⟨T, fun h hh => (hT h hh).1⟩
  have oU : IsOpenGaloisSubgroup U := openSubgroup_inf (openSubgroup_inf (opn_Kr_of_isTransportedFamily hAp) (opn_Kr_of_isTransportedFamily hAl)) (opn_K4_of_finset_fixed O Θ k oL)
  have oB : ∀ {q : ℕ} [Fact q.Prime] {B : PolarisedRepWithAdjoint S L n (kl q)} {T : Rep n (kl q)} {om : G →* (kl q)ˣ},
      IsTargetRep B T om → IsOpenGaloisSubgroup B.Ad.ker := by
    intro q _ B T om hB
    obtain ⟨T1, h1⟩ := oL
    obtain ⟨T3, h3⟩ := DworkFamily.R.L.exists_finset_Ad_eq_one_of_fixes hB
    exact ⟨T1 ∪ T3, fun h hh => MonoidHom.mem_ker.2 (h3 h (h1 h fun z hz => hh z (by simp [hz]))
      fun z hz => hh z (by simp [hz]))⟩
  have := galoisSubgroupPreimage_normal (S := S) Y gY
  refine ⟨U.normalCore ⊓ Bp.Ad.ker ⊓ Bl.Ad.ker ⊓ GaloisSubgroupPreimage S Y, inferInstance,
    openSubgroup_inf (openSubgroup_inf (openSubgroup_inf (opn_normalCore hC hn oU) (oB hBp)) (oB hBl)) (opn_KY_of_finiteDimensional Y fY), ?_, ?_, ?_, ?_, ?_⟩
  · intro h hS h1
    have a0 : (0 : Qb) ^ N ≠ c := by rw [zero_pow hN]; exact fun e => hc0 e.symm
    obtain ⟨M, fM, hM⟩ := pt 0 p0 a0 L.zero_mem
    have inU : ∀ g, MemPlaceDecompositionGroup p0 g → S.σ g = 1 → g ∈ U := fun g hg e =>
      (hM g hg (by rw [e]; exact one_mem _) (by rw [e]; exact one_mem _)).1
    refine ⟨⟨⟨core_mem hC hn (inU h hS h1) fun b hb => ?_, ?_⟩, ?_⟩, ?_⟩
    · obtain ⟨s, hs1, hs2⟩ := S.lift 0 p0 (S.σ b) (S.mem b) (map_zero _)
      refine ⟨s, by rw [hs2]; exact hb, inU _ (st_mul (st_mul hs1 hS) (st_inv hs1)) ?_⟩
      rw [map_mul, map_mul, h1, mul_one, map_inv, mul_inv_cancel]
    · exact MonoidHom.mem_ker.2 (DworkFamily.R.L.Ad_eq_one_of_sigma_eq_one hBp h h1)
    · exact MonoidHom.mem_ker.2 (DworkFamily.R.L.Ad_eq_one_of_sigma_eq_one hBl h h1)
    · exact Subgroup.mem_comap.2 (by rw [h1]; exact one_mem _)
  · rintro h ⟨⟨⟨hU, hb1⟩, hb2⟩, -⟩
    obtain ⟨⟨⟨a1, a2⟩, ⟨-, a3⟩⟩, -⟩ := Subgroup.normalCore_le _ hU
    exact ⟨a1, a2, a3, DworkFamily.R.L.ad_one Ap a1 a2, DworkFamily.R.L.ad_one Al a1 a3, MonoidHom.mem_ker.1 hb1,
      MonoidHom.mem_ker.1 hb2⟩
  · rintro h ⟨-, hy⟩
    exact Subgroup.mem_comap.1 hy
  · rintro h ⟨⟨⟨hU, -⟩, -⟩, -⟩ g hg a b
    exact pow_dvd_monodromy_mul_sub O Θ k (Subgroup.normalCore_le _ hU).2 g hg a b
  · intro t0 pa ha _
    have ht0 : (algebraMap (kp L) Qb t0) ∈ kp L := t0.2
    obtain ⟨M, fM, hM⟩ := pt _ pa ha (hC.le ht0)
    obtain ⟨s0, hs0, hs0'⟩ : ∃ s0 : FunctionFieldGaloisGroup (kp L), MemPlaceDecompositionGroup pa s0 ∧ ∀ b, S.σ b ∉ Gal L → S.σ s0 ∉ Gal L := by
      by_cases hx : ∃ b : FunctionFieldGaloisGroup (kp L), S.σ b ∉ Gal L
      · obtain ⟨b, hb⟩ := hx
        obtain ⟨s, hs1, hs2⟩ := S.lift _ pa (S.σ b) (S.mem b) (mem_Gal.1 (S.mem b) _ ht0)
        exact ⟨s, hs1, fun _ _ => by rw [hs2]; exact hb⟩
      · exact ⟨1, fun z => Iff.rfl, fun b hb => absurd ⟨b, hb⟩ hx⟩
    obtain ⟨T, hT⟩ := conjW M fM (S.σ s0)
    obtain ⟨W, fW, hYW, hW⟩ := exists_finiteDimensional_fixing_finset T Y fY
    refine ⟨W, fW, hC.le.trans (hLY.trans hYW), fun h hs hm => ?_⟩
    have hgL : S.σ h ∈ Gal L := Gal_anti (hLY.trans hYW) hm
    have fx := hT _ (hW _ hm)
    obtain ⟨hU, b1, b2⟩ := hM h hs hgL fx.1
    refine ⟨⟨⟨core_mem hC hn hU fun b hb => ⟨s0, hs0' b hb, ?_⟩, MonoidHom.mem_ker.2 b1⟩,
      MonoidHom.mem_ker.2 b2⟩, Subgroup.mem_comap.2 (Gal_anti hYW hm)⟩
    refine (hM _ (st_mul (st_mul hs0 hs) (st_inv hs0)) ?_ ?_).1
    · rw [map_mul, map_mul, map_inv]; exact DworkFamily.R.L.gal_conj hC (S.mem s0) hgL
    · rw [map_mul, map_mul, map_inv]; exact fx.2

end DeRhamReciprocity.MonodromyResidualImage.GeometricMonodromyImage
end
end

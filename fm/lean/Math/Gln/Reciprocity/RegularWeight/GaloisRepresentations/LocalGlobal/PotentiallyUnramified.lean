import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.Statements
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalCompatibility.TotallyRealStatement
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilGroupEmbedding
import Gln.Functoriality.SmallRank.AutomorphicForms.Definitions.HypothesisBundles
import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.TateModule
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.Recognition
open scoped NumberField Matrix Classical Pointwise
open NumberField Filter
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open AdelicSymplecticBasics (Pl)
open UnitaryLift (cP)
noncomputable section
namespace RegularReciprocity
namespace ComplexConjugationOnCM
open AutomorphyLifting.TrivialMonodromyCompatibility (IsAttachedSemisimple NoN)

def TrZ : Prop := ∀ (l m : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (π : AutomorphicRepresentationsGL.FC m) (r : Rep m (Ol l)) (P : Ideal Zb)
  (hP : P.IsMaximal), 0 < m → Nice π.k → π.π.IsRegularAlgebraic → IsAttachedSemisimple π l ι r → (l : Zb) ∉ P → NoN (π.normalizedTwistParameter P hP) →
  (∀ c, St.IsComplexConjugationElement c → ∀ hc : (c • P).IsMaximal, NoN (π.normalizedTwistParameter (c • P) hc)) →
  (∀ g ∈ (π.pt P hP).W, deg π.k P g < 0 → ι (gen r g).val.trace = chP (π.pt P hP) (π.normalizedTwistParameter P hP) g) ∧
  ∃ K : Fld, FiniteDimensional ℚ K ∧ ∀ σ ∈ LocalInertiaGroup π.k P, σ ∈ Gal K → gen r σ = 1

theorem lgZero_of (lo : AutomorphyLifting.TrivialMonodromyCompatibility.LocalParameterFromTraces) (dm : AutomorphyLifting.TrivialMonodromyCompatibility.LocalParameterDimension) (tz : TrZ) : RegularReciprocity.LocalGlobal₂.LocalGlobalZeroMonodromy := by
  intro l m _ ι π r P hP hm hk hra a hl hN hc
  obtain ⟨h1, h2⟩ := tz l m ι π r P hP hm hk hra a hl hN hc
  exact lo l m (π.pt P hP) ι r (π.normalizedTwistParameter P hP) a.1.1 hl (dm m π P hP hm) hN h1 h2

def KeyZ : Prop := ∀ (l m : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (π : AutomorphicRepresentationsGL.FC m) (r : Rep m (Ol l)) (P : Ideal Zb)
  (hP : P.IsMaximal), 0 < m → Nice π.k → π.π.IsRegularAlgebraic → IsAttachedSemisimple π l ι r → (l : Zb) ∉ P → NoN (π.normalizedTwistParameter P hP) →
  (∀ c, St.IsComplexConjugationElement c → ∀ hc : (c • P).IsMaximal, NoN (π.normalizedTwistParameter (c • P) hc)) →
  ∀ g ∈ (π.pt P hP).W, deg π.k P g < 0 →
  ∃ K : Fld, FiniteDimensional ℚ K ∧ ι (gen r g).val.trace = chP (π.pt P hP) (π.normalizedTwistParameter P hP) g ∧
    ∀ σ ∈ LocalInertiaGroup π.k P, σ ∈ Gal K → gen r σ = 1

theorem trZ_of_negativeDegreeTraceWitness (kz : KeyZ) : TrZ := by
  intro l m _ ι π r P hP hm hk hra a hl hN hc
  refine ⟨fun g hg hd => (kz l m ι π r P hP hm hk hra a hl hN hc g hg hd).choose_spec.2.1, ?_⟩
  have ph := TotallyRealModularity.TateModuleCompatibility.weil'.phi (π.pt P hP)
  have hd : deg π.k P (Phi (π.pt P hP).k (π.pt P hP).P) < 0 := lt_of_eq_of_lt ph.2.1 (by norm_num)
  obtain ⟨K, fK, -, hK⟩ := kz l m ι π r P hP hm hk hra a hl hN hc _ ph.1 hd
  exact ⟨K, fK, hK⟩

def UnramifyingFieldExists : Prop := ∀ (m : ℕ) (π : AutomorphicRepresentationsGL.FC m) (P : Ideal Zb) (hP : P.IsMaximal), Nice π.k → NoN (π.normalizedTwistParameter P hP) →
  (∀ c, St.IsComplexConjugationElement c → ∀ hc : (c • P).IsMaximal, NoN (π.normalizedTwistParameter (c • P) hc)) →
  ∀ g ∈ (π.pt P hP).W, deg π.k P g < 0 →
  ∃ (K : Fld) (_ : NumberField K), St.IsTotallyRealOrCM K ∧ π.k ≤ K ∧ g ∈ (ptP K inferInstance P hP).W ∧
    SymmetricPowerDeduction.Loc.Unr (AutomorphicRepresentationsGL.resP (π.pt P hP) (ptP K inferInstance P hP) 1 (π.normalizedTwistParameter P hP)) ∧
    ∃ c, St.IsComplexConjugationElement c ∧ ∃ hc : (c • P).IsMaximal,
      SymmetricPowerDeduction.Loc.Unr (AutomorphicRepresentationsGL.resP (π.pt (c • P) hc) (ptP K inferInstance (c • P) hc) 1 (π.normalizedTwistParameter (c • P) hc))

def TracesOfSemisimpleRep : Prop := St.GaloisRepExistsConjUnramified → ∀ (l m : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (π : AutomorphicRepresentationsGL.FC m) (r : Rep m (Ol l)) (P : Ideal Zb)
  (hP : P.IsMaximal) (K : Fld) [NumberField K], St.IsTotallyRealOrCM K → 0 < m → Nice π.k → π.π.IsRegularAlgebraic → IsAttachedSemisimple π l ι r →
  (l : Zb) ∉ P → π.k ≤ K →
  SymmetricPowerDeduction.Loc.Unr (AutomorphicRepresentationsGL.resP (π.pt P hP) (ptP K inferInstance P hP) 1 (π.normalizedTwistParameter P hP)) →
  ∀ c, St.IsComplexConjugationElement c → ∀ hc : (c • P).IsMaximal,
    SymmetricPowerDeduction.Loc.Unr (AutomorphicRepresentationsGL.resP (π.pt (c • P) hc) (ptP K inferInstance (c • P) hc) 1 (π.normalizedTwistParameter (c • P) hc)) →
  ∃ (ρ : Rep m (Ol l)) (t : Finset ℕ) (d : ℕ → ℕ) (σ : ∀ i, Rep (d i) (Ol l)) (φ : ℕ → Par (ptP K inferInstance P hP)),
    IsRep (Gal K) ρ ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen ρ) ∧ (∀ g ∈ Gal K, (gen r g).val.trace = (gen ρ g).val.trace) ∧
    (∀ s ∈ LocalInertiaGroup π.k P, s ∈ Gal K → gen ρ s = 1) ∧
    ∑ i ∈ t, φ i = AutomorphicRepresentationsGL.resP (π.pt P hP) (ptP K inferInstance P hP) 1 (π.normalizedTwistParameter P hP) ∧
    (∀ g ∈ Gal K, (gen ρ g).val.trace = ∑ i ∈ t, (gen (σ i) g).val.trace) ∧
    ∀ i ∈ t, ∀ g ∈ (ptP K inferInstance P hP).W, ι (gen (σ i) g).val.trace = chP _ (φ i) g

theorem keyZ_of (l3 : St.GaloisRepExistsConjUnramified) (fz : UnramifyingFieldExists) (mz : TracesOfSemisimpleRep) (cl : AutomorphicRepresentationsGL.T.Cliff) : KeyZ := by
  intro l m _ ι π r P hP hm hk hra a hl hN hc g hg hd
  obtain ⟨K, nK, cmK, hkK, hgy, u1, c0, hc0, hm0, u2⟩ := fz m π P hP hk hN hc g hg hd
  obtain ⟨ρ, t, d, σ, φ, rρ, sρ, eρ, uρ, hs, htr, hσ⟩ := mz l3 l m ι π r P hP K cmK hm hk hra a hl hkK u1 c0 hc0 hm0 u2
  have fK : FiniteDimensional ℚ K := nK.to_finiteDimensional
  have repK : IsRep (Gal K) r := a.1.1.mono (Gal_anti hkK)
  have ssK : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen r) := cl m l π.k K (gen r) fK hkK (AutomorphicRepresentationsGL.isRep_genericFibre a.1.1).1 a.2
  have ov : WeilDeligneTheory.Ov (π.pt P hP) (ptP K inferInstance P hP) 1 := ⟨hkK, one_mem _, by simp [ptP, AutomorphicRepresentationsGL.FC.pt]⟩
  have wK : ∀ g ∈ (ptP K inferInstance P hP).W, g ∈ Gal K := fun g h => (weilGroup_le_loc h).2
  refine ⟨K, fK, tr_decomp ι r t d σ φ (π.normalizedTwistParameter P hP) ov hs
    (fun g h => (eρ g (wK g h)).trans (htr g (wK g h))) hσ g hgy, ?_⟩
  intro s hs1 hs2
  exact triv_of_tr repK rρ ssK sρ eρ hs2 (uρ s hs1 hs2)

end ComplexConjugationOnCM
end RegularReciprocity
end

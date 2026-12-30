import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.PotentiallyUnramified
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalCompatibility.TotallyReal
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalCompatibility.UnramifiedPlaces
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.TraceCongruence
import Gln.Reciprocity.RegularWeight.RepresentationTheory.Semisimple.BlockSums
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BaseChange.MultisetEnumeration
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BaseChange.Defs
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Automorphy.PatchingRepresentations
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.NegativeDegreeTraces
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DefiniteUnitary.IwahoriEigenvectors
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.Basic
import Gln.Reciprocity.RegularWeight.NumberFields.CMFields.ComplexConjugation
import Gln.Functoriality.SmallRank.AutomorphicForms.Definitions.HypothesisBundles
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.GrunwaldPrimeDegree
import Gln.Functoriality.SmallRank.LFunctions.SolubleConverseTheorem.SmallParameters
import Gln.Functoriality.SmallRank.LFunctions.GammaFactors.ClassScalarProduct
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglandsRankOne.SegmentsOfCharacters
import Gln.Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.SupercuspidalParameters
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.CuspidalSupport
section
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

def BaseChangeIsobaricSum₂ : Prop := St.GaloisRepExistsConjUnramified → ∀ (l m : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (π : AutomorphicRepresentationsGL.FC m) (r : Rep m (Ol l)) (P : Ideal Zb)
  (hP : P.IsMaximal) (K : Fld) [NumberField K], St.IsTotallyRealOrCM K → 0 < m → Nice π.k → π.π.IsRegularAlgebraic → IsAttachedSemisimple π l ι r →
  (l : Zb) ∉ P → π.k ≤ K →
  SymmetricPowerDeduction.Loc.Unr (AutomorphicRepresentationsGL.resP (π.pt P hP) (ptP K inferInstance P hP) 1 (π.normalizedTwistParameter P hP)) →
  ∀ c, St.IsComplexConjugationElement c → ∀ hc : (c • P).IsMaximal,
    SymmetricPowerDeduction.Loc.Unr (AutomorphicRepresentationsGL.resP (π.pt (c • P) hc) (ptP K inferInstance (c • P) hc) 1 (π.normalizedTwistParameter (c • P) hc)) →
  ∃ (ρ : Rep m (Ol l)) (t : Finset ℕ) (d : ℕ → ℕ) (τ : ∀ i, AutomorphicRepresentationsGL.Cusp K (Fin (d i))) (e : ℕ → ℤ)
    (σ : ∀ i, Rep (d i) (Ol l)),
    IsRep (Gal K) ρ ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen ρ) ∧ (∀ g ∈ Gal K, (gen r g).val.trace = (gen ρ g).val.trace) ∧
    (∀ g ∈ Gal K, (gen ρ g).val.trace = ∑ i ∈ t, (gen (σ i) g).val.trace) ∧
    (∀ s ∈ Gal K, (∀ i ∈ t, gen (σ i) s = 1) → gen ρ s = 1) ∧
    ∑ i ∈ t, SymmetricPowerDeduction.Loc.shift (-(e i : ℝ) / 2) (AutomorphicRepresentationsGL.Cusp.par (ptP K inferInstance P hP) (τ i)) =
      AutomorphicRepresentationsGL.resP (π.pt P hP) (ptP K inferInstance P hP) 1 (π.normalizedTwistParameter P hP) ∧
    ∀ i ∈ t, 0 < d i ∧ Even ((d i : ℤ) - 1 - e i) ∧ (τ i).IsRegularAlgebraic ∧ AutomorphyLifting.E.IsAttachedHalfExponent (τ i) ι (e i) (σ i) ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen (σ i)) ∧
      SymmetricPowerDeduction.Loc.Unr (AutomorphicRepresentationsGL.Cusp.par (ptP K inferInstance P hP) (τ i)) ∧
      SymmetricPowerDeduction.Loc.Unr (AutomorphicRepresentationsGL.Cusp.par (ptP K inferInstance (c • P) hc) (τ i))

def SphericalCompatibilityTwisted : Prop := St.GaloisRepExistsConjUnramified → ∀ (l n : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (K : Fld) [NumberField K], St.IsTotallyRealOrCM K →
  ∀ (τ : AutomorphicRepresentationsGL.Cusp K (Fin n)) (e : ℤ) (σ : Rep n (Ol l)) (P : Ideal Zb) (hP : P.IsMaximal) (c : G), St.IsComplexConjugationElement c →
  ∀ hc : (c • P).IsMaximal, 0 < n → Even ((n : ℤ) - 1 - e) → τ.IsRegularAlgebraic → AutomorphyLifting.E.IsAttachedHalfExponent τ ι e σ → AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen σ) → (l : Zb) ∉ P →
  SymmetricPowerDeduction.Loc.Unr (AutomorphicRepresentationsGL.Cusp.par (ptP K inferInstance P hP) τ) → SymmetricPowerDeduction.Loc.Unr (AutomorphicRepresentationsGL.Cusp.par (ptP K inferInstance (c • P) hc) τ) →
  (∀ s ∈ LocalInertiaGroup K P, gen σ s = 1) ∧ ∀ g ∈ (ptP K inferInstance P hP).W,
    ι (gen σ g).val.trace = chP _ (SymmetricPowerDeduction.Loc.shift (-(e : ℝ) / 2) (AutomorphicRepresentationsGL.Cusp.par (ptP K inferInstance P hP) τ)) g

theorem tracesOfSemisimpleRep_of_baseChangeIsobaricSum (ma : BaseChangeIsobaricSum₂) (sc : SphericalCompatibilityTwisted) : TracesOfSemisimpleRep := by
  intro l3 l m _ ι π r P hP K _ hK hm hk hra a hl hkK u1 c hc hmc u2
  obtain ⟨ρ, t, d, τ, e, σ, rρ, sρ, eρ, htr, htriv, hsum, hmem⟩ :=
    ma l3 l m ι π r P hP K hK hm hk hra a hl hkK u1 c hc hmc u2
  have S := fun i (hi : i ∈ t) => sc l3 l (d i) ι K hK (τ i) (e i) (σ i) P hP c hc hmc (hmem i hi).1
    (hmem i hi).2.1 (hmem i hi).2.2.1 (hmem i hi).2.2.2.1 (hmem i hi).2.2.2.2.1 hl (hmem i hi).2.2.2.2.2.1
    (hmem i hi).2.2.2.2.2.2
  refine ⟨ρ, t, d, σ, fun i => SymmetricPowerDeduction.Loc.shift (-(e i : ℝ) / 2) (AutomorphicRepresentationsGL.Cusp.par (ptP K inferInstance P hP) (τ i)),
    rρ, sρ, eρ, ?_, hsum, htr, fun i hi => (S i hi).2⟩
  intro s hs1 hs2
  exact htriv s hs2 fun i hi => (S i hi).1 s ⟨hs1.1, hs2⟩

def SphericalAtConjugatePlace : Prop := St.GaloisRepExistsConjUnramified → ∀ (l n : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (K : Fld) [NumberField K], St.IsTotallyRealOrCM K →
  ∀ (τ : AutomorphicRepresentationsGL.Cusp K (Fin n)) (e : ℤ) (σ : Rep n (Ol l)) (P : Ideal Zb) (hP : P.IsMaximal) (c : G), St.IsComplexConjugationElement c →
  ∀ hc : (c • P).IsMaximal, 0 < n → Even ((n : ℤ) - 1 - e) → τ.IsRegularAlgebraic → AutomorphyLifting.E.IsAttachedHalfExponent τ ι e σ → AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen σ) → (l : Zb) ∉ P →
  SymmetricPowerDeduction.Loc.Unr (AutomorphicRepresentationsGL.Cusp.par (ptP K inferInstance P hP) τ) → SymmetricPowerDeduction.Loc.Unr (AutomorphicRepresentationsGL.Cusp.par (ptP K inferInstance (c • P) hc) τ) →
  wdPar (ptP K inferInstance P hP) ι (fun g => (gen σ g).val) =
    SymmetricPowerDeduction.Loc.shift (-(e : ℝ) / 2) (AutomorphicRepresentationsGL.Cusp.par (ptP K inferInstance P hP) τ)

theorem sphericalCompatibilityTwisted_of_conjugatePlace (sw : SphericalAtConjugatePlace) (ch : AutomorphyLifting.TrivialMonodromyCompatibility.WeilDeligneTraceCharacter) : SphericalCompatibilityTwisted := by
  intro l3 l n _ ι K _ hK τ e σ P hP c hc hmc hn hev hra a ss hl u1 u2
  have w := sw l3 l n ι K hK τ e σ P hP c hc hmc hn hev hra a ss hl u1 u2
  have repK : IsRep (Gal K) σ := a.1
  have nonN : NoN (wdPar (ptP K inferInstance P hP) ι fun g => (gen σ g).val) := by
    rw [w]; exact (AutomorphyLifting.TrivialMonodromyCompatibility.LocalGlobalTotallyRealAssembly.trivialMonodromy_shift_iff _ _).2 (AutomorphyLifting.TrivialMonodromyCompatibility.LocalGlobalTotallyRealAssembly.trivialMonodromy_of_unramified u1)
  refine ⟨fun s hs => ?_, fun g hg => ?_⟩
  · have U := (AutomorphicRepresentationsGL.weilDeligneFacts_holds.unr l n (ptP K inferInstance P hP) ι (gen σ) hl
      ((AutomorphicRepresentationsGL.isRep_genericFibre repK).mono inf_le_right)).1 (by rw [w]; exact AutomorphicRepresentationsGL.unr_shift.2 u1)
    exact U s hs
  · rw [ch l n (ptP K inferInstance P hP) ι σ repK hl nonN g hg, w]

def GaloisAttachedRepConjUnramified : Prop := St.GaloisRepExistsConjUnramified → ∀ (l n : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (K : Fld) [NumberField K], St.IsTotallyRealOrCM K →
  ∀ (τ : AutomorphicRepresentationsGL.Cusp K (Fin n)) (e : ℤ) (σ : Rep n (Ol l)) (P : Ideal Zb) (hP : P.IsMaximal) (c : G), St.IsComplexConjugationElement c →
  ∀ hc : (c • P).IsMaximal, 0 < n → Even ((n : ℤ) - 1 - e) → τ.IsRegularAlgebraic → AutomorphyLifting.E.IsAttachedHalfExponent τ ι e σ → AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen σ) → (l : Zb) ∉ P →
  SymmetricPowerDeduction.Loc.Unr (AutomorphicRepresentationsGL.Cusp.par (ptP K inferInstance P hP) τ) → SymmetricPowerDeduction.Loc.Unr (AutomorphicRepresentationsGL.Cusp.par (ptP K inferInstance (c • P) hc) τ) →
  (∀ s ∈ LocalInertiaGroup K P, gen σ s = 1) ∧
    ∀ φ, IsFrob K P φ → (gen σ φ⁻¹).val.charpoly.map ι.toRingHom = AutomorphyLifting.E.hp τ e P hP

theorem sphericalAtConjugatePlace_of (gc : GaloisAttachedRepConjUnramified) : SphericalAtConjugatePlace := by
  intro l3 l n _ ι K _ hK τ e σ P hP c hc hmc hn hev hra a ss hl u1 u2
  obtain ⟨hu, hfr⟩ := gc l3 l n ι K hK τ e σ P hP c hc hmc hn hev hra a ss hl u1 u2
  have sph := ((LocalCoefficients.Det.parOps LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal) n (ptP K inferInstance P hP) τ).2.2.2.2.2.1.2 u1
  have rq : AutomorphicRepresentationsGL.IsRepQ (ptP K inferInstance P hP).D (gen σ) := AutomorphicRepresentationsGL.isRep_genericFibre (a.1.mono inf_le_right)
  have uW := (AutomorphicRepresentationsGL.weilDeligneFacts_holds.unr l n (ptP K inferInstance P hP) ι (gen σ) hl rq).2 (fun g hg => hu g hg)
  obtain ⟨φ, hφ⟩ := TotallyRealModularity.FrobeniusRootsBaseChange.exists_frob (ptP K inferInstance P hP)
  have c1 := AutomorphicRepresentationsGL.weilDeligneFacts_holds.frob l n (ptP K inferInstance P hP) ι (gen σ) hl rq uW φ hφ
  rw [hfr φ hφ, AutomorphyLifting.TrivialMonodromyCompatibility.UnramifiedLocalGlobal.hp_polyOf] at c1
  have sW := (congrArg Polynomial.roots c1).symm
  rw [AutomorphyLifting.TrivialMonodromyCompatibility.UnramifiedLocalGlobal.polyOf_roots, AutomorphyLifting.TrivialMonodromyCompatibility.UnramifiedLocalGlobal.polyOf_roots] at sW
  refine AutomorphicRepresentationsGL.GaloisRepresentationBasics.unr_ext uW (AutomorphicRepresentationsGL.GaloisRepresentationBasics.unr_shift _ |>.2 u1) ?_
  rw [sW, AutomorphicRepresentationsGL.GaloisRepresentationBasics.sat_shift, ← AutomorphyLifting.TrivialMonodromyCompatibility.UnramifiedLocalGlobal.satake_eq_satake_parameter hn τ P hP sph]
  refine Multiset.map_congr rfl fun α _ => ?_
  rw [mul_comm]
  congr 2
  push_cast
  ring

theorem iso_of_attached_semisimple {l : ℕ} [Fact l.Prime] {K : Fld} [NumberField K] {ι : Ql l ≃+* ℂ} {n : ℕ} {τ : AutomorphicRepresentationsGL.Cusp K (Fin n)}
    {e : ℤ} {r r' : Rep n (Ol l)} (a : AutomorphyLifting.E.IsAttachedHalfExponent τ ι e r) (s : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen r))
    (a' : AutomorphyLifting.E.IsAttachedHalfExponent τ ι e r') (s' : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen r')) : Iso (Gal K) (gen r') (gen r) := by
  obtain ⟨q, -, f⟩ := AutomorphyLifting.E.HalfExponentBaseChange.isAttachedHalfExponent_iff.1 a
  obtain ⟨q', -, f'⟩ := AutomorphyLifting.E.HalfExponentBaseChange.isAttachedHalfExponent_iff.1 a'
  exact AutomorphicRepresentationsGL.GaloisRepresentationBasics.brauerNesbitt_semisimple_of_chebotarev PolarisedDeformation.ka.cheb n l K ι (gen r') (gen r) _ inferInstance (AutomorphicRepresentationsGL.isRep_genericFibre q') (AutomorphicRepresentationsGL.isRep_genericFibre q) s' s f' f

def AttachedConjugateForm : Prop := St.GaloisRepExistsConjUnramified → ∀ (l n : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (K : Fld) [NumberField K], St.IsTotallyRealOrCM K →
  ∀ (τ : AutomorphicRepresentationsGL.Cusp K (Fin n)) (e : ℤ) (σ : Rep n (Ol l)) (P : Ideal Zb) (hP : P.IsMaximal) (c : G), St.IsComplexConjugationElement c →
  ∀ hc : (c • P).IsMaximal, 0 < n → τ.IsRegularAlgebraic → AutomorphyLifting.E.IsAttachedHalfExponent τ ι e σ → (l : Zb) ∉ P →
  SymmetricPowerDeduction.Loc.Unr (AutomorphicRepresentationsGL.Cusp.par (ptP K inferInstance P hP) τ) → SymmetricPowerDeduction.Loc.Unr (AutomorphicRepresentationsGL.Cusp.par (ptP K inferInstance (c • P) hc) τ) →
  ∃ σ' : Rep n (Ol l), AutomorphyLifting.E.IsAttachedHalfExponent τ ι e σ' ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen σ') ∧ (∀ s ∈ LocalInertiaGroup K P, gen σ' s = 1) ∧
    ∀ φ, IsFrob K P φ → (gen σ' φ⁻¹).val.charpoly.map ι.toRingHom = AutomorphyLifting.E.hp τ e P hP

theorem galoisAttachedRepConjUnramified_of_conjugateForm (g1 : AttachedConjugateForm) : GaloisAttachedRepConjUnramified := by
  intro l3 l n _ ι K _ hK τ e σ P hP c hc hmc hn hev hra a ss hl u1 u2
  obtain ⟨σ', a', s', hu, hfr⟩ := g1 l3 l n ι K hK τ e σ P hP c hc hmc hn hra a hl u1 u2
  obtain ⟨X, hX⟩ := iso_of_attached_semisimple a ss a' s'
  refine ⟨fun s hs => ?_, fun φ hφ => ?_⟩
  · rw [hX s hs.2, hu s hs]; simp
  · have hφK : φ⁻¹ ∈ Gal K := inv_mem (frob_loc hφ).2
    rw [hX _ hφK, Units.val_mul, Units.val_mul, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, ← Units.val_mul,
      inv_mul_cancel, Units.val_one, Matrix.one_mul]
    exact hfr φ hφ

end ComplexConjugationOnCM
end RegularReciprocity
end
end
section
open scoped NumberField Matrix Classical Pointwise
open NumberField Filter
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open AdelicSymplecticBasics (Pl)
open UnitaryLift (cP)
noncomputable section
namespace RegularReciprocity
namespace SatakeBaseChange
open AutomorphyLifting.TrivialMonodromyCompatibility (IsAttachedSemisimple NoN)

def BaseChangeMembers : Prop := ∀ (l m : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (π : AutomorphicRepresentationsGL.FC m) (r : Rep m (Ol l)) (K : Fld) [NumberField K],
  St.IsTotallyRealOrCM K → 0 < m → Nice π.k → π.π.IsRegularAlgebraic → IsAttachedSemisimple π l ι r → π.k ≤ K →
  ∃ (t : Finset ℕ) (d : ℕ → ℕ) (τ : ∀ i, AutomorphicRepresentationsGL.Cusp K (Fin (d i))),
    ∑ i ∈ t, d i = m ∧ (∀ i ∈ t, 0 < d i ∧ (τ i).IsRegularAlgebraic) ∧
    (∀ (P : Ideal Zb) (hP : P.IsMaximal), ∑ i ∈ t, SymmetricPowerDeduction.Loc.shift (-((AutomorphyLifting.E.hf (d i) : ℤ) : ℝ) / 2)
      (AutomorphicRepresentationsGL.Cusp.par (ptP K inferInstance P hP) (τ i)) = AutomorphicRepresentationsGL.resP (π.pt P hP) (ptP K inferInstance P hP) 1 (π.normalizedTwistParameter P hP)) ∧
    AutomorphicRepresentationsGL.ForAlmostAllPrimes₂ fun P => ∀ hP : P.IsMaximal, PolarisedDeformation.UnramifiedWithFrobeniusCharpoly ι K P r (∏ i ∈ t, AutomorphyLifting.E.hp (τ i) (AutomorphyLifting.E.hf (d i)) P hP)

def GalK : Prop := St.GaloisRepExistsConjUnramified → ∀ (l n : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (K : Fld) [NumberField K], St.IsTotallyRealOrCM K →
  ∀ τ : AutomorphicRepresentationsGL.Cusp K (Fin n), 0 < n → τ.IsRegularAlgebraic → ∃ σ : Rep n (Ol l), AutomorphyLifting.E.IsAttachedHalfExponent τ ι (AutomorphyLifting.E.hf n) σ ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen σ)

def SumRep : Prop := ∀ (l : ℕ) [Fact l.Prime] (H : Subgroup G) (t : Finset ℕ) (d : ℕ → ℕ) (σ : ∀ i, Rep (d i) (Ol l)),
  (∀ i ∈ t, IsRep H (σ i) ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ H (gen (σ i))) →
  ∃ ρ : Rep (∑ i ∈ t, d i) (Ol l), IsRep H ρ ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ H (gen ρ) ∧
    (∀ g ∈ H, (gen ρ g).val.trace = ∑ i ∈ t, (gen (σ i) g).val.trace) ∧
    (∀ g ∈ H, (∀ i ∈ t, gen (σ i) g = 1) → gen ρ g = 1) ∧
    (∀ g ∈ H, (gen ρ g).val.charpoly = ∏ i ∈ t, (gen (σ i) g).val.charpoly)

theorem unr_of_sum {L : SymmetricPowerDeduction.Loc} {t : Finset ℕ} {x : ℕ → ℝ} {φ : ℕ → L.Par}
    (h : SymmetricPowerDeduction.Loc.Unr (∑ i ∈ t, SymmetricPowerDeduction.Loc.shift (x i) (φ i))) {i : ℕ} (hi : i ∈ t) : SymmetricPowerDeduction.Loc.Unr (φ i) := by
  intro a ha
  have m : (a.1, a.2 + x i) ∈ ∑ i ∈ t, SymmetricPowerDeduction.Loc.shift (x i) (φ i) :=
    Multiset.mem_sum.2 ⟨i, hi, Multiset.mem_map.2 ⟨a, ha, rfl⟩⟩
  exact h (a.1, a.2 + x i) m

theorem ae_fin {t : Finset ℕ} {p : ℕ → Ideal Zb → Prop} (h : ∀ i ∈ t, AutomorphicRepresentationsGL.ForAlmostAllPrimes₂ (p i)) : AutomorphicRepresentationsGL.ForAlmostAllPrimes₂ fun P => ∀ i ∈ t, p i P := by
  have h' : ∀ i, ∃ B : Finset ℕ, i ∈ t → ∀ P : Ideal Zb, P.IsMaximal → Off B P → p i P := fun i => by
    by_cases hi : i ∈ t
    · obtain ⟨B, hB⟩ := h i hi
      exact ⟨B, fun _ => hB⟩
    · exact ⟨∅, fun h => absurd h hi⟩
  choose B hB using h'
  refine ⟨t.biUnion B, fun P hP o i hi => hB i hi P hP fun q hq => o q (Finset.mem_biUnion.2 ⟨i, hi, hq⟩)⟩

end SatakeBaseChange
end RegularReciprocity
end
end
section
open scoped NumberField Matrix Classical Pointwise
open NumberField Filter
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open AdelicSymplecticBasics (Pl)
open UnitaryLift (cP)
noncomputable section
namespace RegularReciprocity
namespace SatakeBaseChange
open AutomorphyLifting.TrivialMonodromyCompatibility (IsAttachedSemisimple NoN)

theorem baseChangeIsobaricSum_of_chebotarev (ch : Chebotarev) (bc : BaseChangeMembers) (gk : GalK) (sr : SumRep) : ComplexConjugationOnCM.BaseChangeIsobaricSum₂ := by
  intro l3 l m _ ι π r P hP K _ hK hm hk hra a hl hkK u1 c hc hmc u2
  obtain ⟨t, d, τ, hd, hmem, hpar, hfr⟩ := bc l m ι π r K hK hm hk hra a hkK
  have G : ∀ i, ∃ σ : Rep (d i) (Ol l), i ∈ t → AutomorphyLifting.E.IsAttachedHalfExponent (τ i) ι (AutomorphyLifting.E.hf (d i)) σ ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen σ) :=
    fun i => by
      by_cases hi : i ∈ t
      · obtain ⟨σ, h1, h2⟩ := gk l3 l (d i) ι K hK (τ i) (hmem i hi).1 (hmem i hi).2
        exact ⟨σ, fun _ => ⟨h1, h2⟩⟩
      · exact ⟨fun _ => 1, fun h => absurd h hi⟩
  choose σ hσ using G
  obtain ⟨ρ, rρ, sρ, trρ, kρ, cpρ⟩ := sr l (Gal K) t d σ fun i hi => ⟨(hσ i hi).1.1, (hσ i hi).2⟩
  subst hd
  have rK : IsRep (Gal K) r := a.1.1.mono (Gal_anti hkK)
  refine ⟨ρ, t, d, τ, fun i => (AutomorphyLifting.E.hf (d i) : ℤ), σ, rρ, sρ, ?_, trρ, kρ, hpar P hP, fun i hi =>
    ⟨(hmem i hi).1, ?_, (hmem i hi).2, (hσ i hi).1, (hσ i hi).2, ?_, ?_⟩⟩
  · intro g hg
    have aeσ : AutomorphicRepresentationsGL.ForAlmostAllPrimes₂ fun Q => ∀ i ∈ t, ∀ hQ : Q.IsMaximal,
        PolarisedDeformation.UnramifiedWithFrobeniusCharpoly ι K Q (σ i) (AutomorphyLifting.E.hp (τ i) (AutomorphyLifting.E.hf (d i)) Q hQ) := ae_fin fun i hi => by
      obtain ⟨-, B, hB⟩ := (hσ i hi).1
      exact ⟨B, fun Q hQ o hQ' => (hB Q hQ' o).2⟩
    obtain ⟨B1, h1⟩ := hfr
    obtain ⟨B2, h2⟩ := aeσ
    refine AutomorphicRepresentationsGL.GaloisRepresentationBasics.dense_frob ch inferInstance (f := fun g => (gen r g).val.trace)
      (f' := fun g => (gen ρ g).val.trace) (continuous_id.matrix_trace.comp_continuousOn rK.2)
      (continuous_id.matrix_trace.comp_continuousOn rρ.2) ⟨B1 ∪ B2, fun Q hQ o φ hφ => ?_⟩ hg
    have o1 : Off B1 Q := fun q hq => o q (Finset.mem_union_left _ hq)
    have o2 : Off B2 Q := fun q hq => o q (Finset.mem_union_right _ hq)
    have e1 := (h1 Q hQ o1 hQ).2 φ hφ
    have hφK : φ⁻¹ ∈ Gal K := inv_mem hφ.1
    have e2 : (gen ρ φ⁻¹).val.charpoly.map ι.toRingHom = ∏ i ∈ t, AutomorphyLifting.E.hp (τ i) (AutomorphyLifting.E.hf (d i)) Q hQ := by
      rw [cpρ _ hφK, Polynomial.map_prod]
      exact Finset.prod_congr rfl fun i hi => (h2 Q hQ o2 i hi hQ).2 φ hφ
    have := Polynomial.map_injective _ ι.toRingHom.injective (e1.trans e2.symm)
    simp only [Matrix.trace_eq_neg_charpoly_nextCoeff, this]
  · have := (hmem i hi).1
    rw [show ((d i : ℤ) - 1 - ((AutomorphyLifting.E.hf (d i) : ℤ))) = 0 by
      simp only [AutomorphyLifting.E.hf]; push_cast [Nat.cast_sub (by omega : 1 ≤ d i)]; ring]
    exact ⟨0, rfl⟩
  · exact unr_of_sum (by rw [hpar P hP]; exact u1) hi
  · exact unr_of_sum (by rw [hpar (c • P) hmc]; exact u2) hi

end SatakeBaseChange
end RegularReciprocity
end
end
section
open scoped Matrix Classical
open Matrix Polynomial
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
noncomputable section
namespace RegularReciprocity
namespace SatakeBaseChange
open WeightedShifting.BlockSumRepresentations

theorem trace_blkD {A : Type} [CommRing A] {m n : ℕ} (M : Matrix (Fin m) (Fin m) A) (U : Matrix (Fin n) (Fin n) A) :
    (finBlockDiag M U).trace = M.trace + U.trace := by
  rw [finBlockDiag, Matrix.trace, Matrix.trace, Matrix.trace]
  simp [Fin.sum_univ_add]

variable {l : ℕ} [Fact l.Prime]

theorem sumRep_aux (H : Subgroup G) (d : ℕ → ℕ) (σ : ∀ i, Rep (d i) (Ol l)) (t : Finset ℕ) :
    (∀ i ∈ t, IsRep H (σ i) ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ H (gen (σ i))) → ∀ n, n = ∑ i ∈ t, d i →
    ∃ ρ : Rep n (Ol l), IsRep H ρ ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ H (gen ρ) ∧
      (∀ g ∈ H, (gen ρ g).val.trace = ∑ i ∈ t, (gen (σ i) g).val.trace) ∧
      (∀ g ∈ H, (∀ i ∈ t, gen (σ i) g = 1) → gen ρ g = 1) ∧
      (∀ g ∈ H, (gen ρ g).val.charpoly = ∏ i ∈ t, (gen (σ i) g).val.charpoly) := by
  induction t using Finset.induction_on with
  | empty =>
    intro _ n hn
    simp only [Finset.sum_empty] at hn
    subst hn
    refine ⟨fun _ => 1, ⟨fun a _ b _ => by simp, ?_⟩, ?_, fun g _ => ?_, fun g _ _ => ?_, fun g _ => ?_⟩
    · exact (continuousOn_const (c := (1 : Matrix (Fin 0) (Fin 0) (Ql l)))).congr fun g _ => Subsingleton.elim _ _
    · intro V _
      have hV : V = ⊤ := Submodule.eq_top_iff'.2 fun x => by rw [Subsingleton.elim x 0]; exact V.zero_mem
      refine ⟨⊥, fun _ _ v _ => ?_, hV ▸ isCompl_top_bot⟩
      rw [Subsingleton.elim v 0]
      exact Submodule.zero_mem _
    · simp [Matrix.trace]
    · exact Units.ext (Subsingleton.elim _ _)
    · simp [Matrix.charpoly, Matrix.det_isEmpty]
  | insert a s ha ih =>
    intro h n hn
    rw [Finset.sum_insert ha] at hn
    subst hn
    obtain ⟨ρ, r1, r2, r3, r4, r5⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi)) _ rfl
    have ha' := h a (Finset.mem_insert_self a s)
    refine ⟨repBlockSum₂ (σ a) ρ, isRep_repBlockSum ha'.1 r1, semisimple_of_eq_finBlockDiag (fun g _ => genericFibre_repBlockSum _ _ g) ha'.2 r2, fun g hg => ?_,
      fun g hg h1 => ?_, fun g hg => ?_⟩
    · rw [genericFibre_repBlockSum, trace_blkD, r3 g hg, Finset.sum_insert ha]
    · refine Units.ext ?_
      rw [genericFibre_repBlockSum, h1 a (Finset.mem_insert_self a s), r4 g hg fun i hi => h1 i (Finset.mem_insert_of_mem hi)]
      exact finBlockDiag_one
    · rw [genericFibre_repBlockSum, charpoly_finBlockDiag, r5 g hg, Finset.prod_insert ha]

theorem sumRep : SumRep := fun _ _ H t d σ h => sumRep_aux H d σ t h _ rfl

end SatakeBaseChange
end RegularReciprocity
end
end
section
open scoped NumberField Matrix Classical Pointwise
open NumberField Filter
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
noncomputable section
namespace RegularReciprocity
namespace SatakeBaseChange
open AutomorphyLifting.TrivialMonodromyCompatibility (IsAttachedSemisimple)

def BaseChangeSatakeParameters₂ : Prop := ∀ (m : ℕ) (π : AutomorphicRepresentationsGL.FC m) (K : Fld) [NumberField K],
  St.IsTotallyRealOrCM K → 0 < m → Nice π.k → π.π.IsRegularAlgebraic → π.k ≤ K →
  ∃ (t : Finset ℕ) (d : ℕ → ℕ) (τ : ∀ i, AutomorphicRepresentationsGL.Cusp K (Fin (d i))),
    ∑ i ∈ t, d i = m ∧ (∀ i ∈ t, 0 < d i ∧ (τ i).IsRegularAlgebraic) ∧
    (∀ (P : Ideal Zb) (hP : P.IsMaximal), ∑ i ∈ t, SymmetricPowerDeduction.Loc.shift (-((AutomorphyLifting.E.hf (d i) : ℤ) : ℝ) / 2)
      (AutomorphicRepresentationsGL.Cusp.par (ptP K inferInstance P hP) (τ i)) = AutomorphicRepresentationsGL.resP (π.pt P hP) (ptP K inferInstance P hP) 1 (π.normalizedTwistParameter P hP)) ∧
    AutomorphicRepresentationsGL.ForAlmostAllPrimes₂ fun P => (AutomorphyLifting.E.HalfExponentBaseChange.tF π.π (AutomorphyLifting.E.hf m) P).map (· ^ AutomorphicRepresentationsGL.relativeResidueDegree₂ π.k K P) =
      ∑ i ∈ t, AutomorphyLifting.E.HalfExponentBaseChange.tF (τ i) (AutomorphyLifting.E.hf (d i)) P

theorem polyOf_sum (t : Finset ℕ) (s : ℕ → Multiset ℂ) : AutomorphicRepresentationsGL.polyOf (∑ i ∈ t, s i) = ∏ i ∈ t, AutomorphicRepresentationsGL.polyOf (s i) := by
  induction t using Finset.induction_on with
  | empty => simp [AutomorphicRepresentationsGL.polyOf]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, ← ih]
    simp [AutomorphicRepresentationsGL.polyOf, Multiset.map_add, Multiset.prod_add]

theorem baseChangeMembers_of (fo : AutomorphicRepresentationsGL.T.FrOps) (bs : BaseChangeSatakeParameters₂) : BaseChangeMembers := by
  intro l m _ ι π r K _ hK hm hk hra a hkK
  obtain ⟨t, d, τ, hd, hmem, hpar, hsat⟩ := bs m π K hK hm hk hra hkK
  refine ⟨t, d, τ, hd, hmem, hpar, ?_⟩
  obtain ⟨rr, -, f⟩ := AutomorphyLifting.E.HalfExponentBaseChange.isAttachedHalfExponent_iff.1 a.1
  have F := fo m l π.k ι (gen r) (AutomorphyLifting.E.HalfExponentBaseChange.tF π.π (AutomorphyLifting.E.hf m)) inferInstance (AutomorphicRepresentationsGL.isRep_genericFibre rr) f
  obtain ⟨B1, h1⟩ := F.2.2.2.1 K hkK inferInstance
  obtain ⟨B2, h2⟩ := hsat
  refine ⟨B1 ∪ B2, fun P hP o hP' => ?_⟩
  have o1 : Off B1 P := fun q hq => o q (Finset.mem_union_left _ hq)
  have o2 : Off B2 P := fun q hq => o q (Finset.mem_union_right _ hq)
  obtain ⟨u, e⟩ := h1 P hP o1
  refine ⟨PolarisedDeformation.ka.unram_gen.1 u, fun φ hφ => ?_⟩
  have h2' : (AutomorphyLifting.E.HalfExponentBaseChange.tF π.π (AutomorphyLifting.E.hf m) P).map (· ^ AutomorphicRepresentationsGL.relativeResidueDegree₂ π.k K P) =
      ∑ i ∈ t, AutomorphyLifting.E.HalfExponentBaseChange.tF (τ i) (AutomorphyLifting.E.hf (d i)) P := h2 P hP o2
  rw [e φ hφ]
  show AutomorphicRepresentationsGL.polyOf ((AutomorphyLifting.E.HalfExponentBaseChange.tF π.π (AutomorphyLifting.E.hf m) P).map (· ^ AutomorphicRepresentationsGL.relativeResidueDegree₂ π.k K P)) = _
  rw [h2', polyOf_sum]
  exact Finset.prod_congr rfl fun i _ => (AutomorphyLifting.E.HalfExponentBaseChange.hp_eq (τ i) _ hP').symm

end SatakeBaseChange
end RegularReciprocity
end
end
section
open scoped NumberField Matrix Classical Pointwise
open NumberField Filter
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
noncomputable section
namespace RegularReciprocity
namespace SatakeBaseChange
open World TensorDualLaws

def ParRes : Prop := ∀ (k K : Fld) [NumberField k] [NumberField K], k ≤ K → ∀ (A : AutomorphicTensorProduct.Isob k) (A' : AutomorphicTensorProduct.Isob K),
  AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A' → TotallyRealFunctoriality.IsWeilRestriction A A' → ∀ (P : Ideal Zb) (hP : P.IsMaximal),
  LocalLanglandsCorrespondence.parI (PolarisedDeformation.pt K P hP) A' = AutomorphicRepresentationsGL.resP (PolarisedDeformation.pt k P hP) (PolarisedDeformation.pt K P hP) 1 (LocalLanglandsCorrespondence.parI (PolarisedDeformation.pt k P hP) A)

def SatakeBaseChangeRelation₂ : Prop := ∀ (m : ℕ) (π : AutomorphicRepresentationsGL.FC m) (K : Fld) [NumberField K] (x : ℝ) (hm : 0 < m)
  (hu : (π.π.twAbs (x : ℂ)).Unitary) (A' : W0.I K) (t : Finset ℕ) (c : ℕ → W0.C K), Nice π.k → Nice K → π.k ≤ K →
  IsBC {ofUnitaryCuspForm (π.π.twAbs (x : ℂ)) hm hu} A' →
  (∀ f : W0.C K → Multiset ℂ, ∑ i ∈ t, f (c i) = (A'.map f).sum) →
  AutomorphicRepresentationsGL.ForAlmostAllPrimes₂ fun P => (AutomorphyLifting.E.HalfExponentBaseChange.tF π.π (AutomorphyLifting.E.hf m) P).map (· ^ AutomorphicRepresentationsGL.relativeResidueDegree₂ π.k K P) =
    ∑ i ∈ t, AutomorphyLifting.E.HalfExponentBaseChange.tF (((c i).π.1.2 : AutomorphicRepresentationsGL.Cusp K (Fin (W0.rk (c i)))).twAbs
      ((((W0.rk (c i) : ℝ) - m) / 2 - x : ℝ) : ℂ)) (AutomorphyLifting.E.hf (W0.rk (c i))) P

theorem bcSat_of (B : Basic) (L : W0.Laws) (C : W0.Calc) (X : TotallyRealFunctoriality.X2) (pr : ParRes) (PO : AutomorphicRepresentationsGL.T.ParOps)
    (WO : AutomorphicRepresentationsGL.T.WtOps) (sb : SatakeBaseChangeRelation₂) : BaseChangeSatakeParameters₂ := by
  intro m π K _ hK hm hk hra hkK
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨x, hu⟩ := π.π.exists_unitary
  let U : W0.C π.k := ofUnitaryCuspForm (π.π.twAbs x) hm hu
  have hK' : Nice K := ⟨inferInstance, hK⟩
  obtain ⟨A', hbc⟩ := L.bc π.k K hk hK' hkK {U}
  have hrk : rank A' = m := by
    rw [((C.a π.k hk).2.2 K hK' hkK).1 {U} A' hbc |>.1]
    simp [rank]
    rfl
  have hne : A' ≠ 0 := fun h => by rw [h] at hrk; simp [rank] at hrk; omega
  obtain ⟨a0, -⟩ := Multiset.exists_mem_of_ne_zero hne
  obtain ⟨t, c, hsum, hmemc⟩ := exists_finset_enumeration_multiset A' a0
  let d : ℕ → ℕ := fun i => W0.rk (c i)
  let τ' : ∀ i, AutomorphicRepresentationsGL.Cusp K (Fin (d i)) := fun i => (c i).π.1.2
  refine ⟨t, d, fun i => (τ' i).twAbs ((((d i : ℝ) - m) / 2 - x : ℝ) : ℂ), ?_, ?_, ?_, ?_⟩
  · rw [← hrk, rank, ← hsum ℕ W0.rk]
  · intro i hi
    have hd : 0 < d i := (L.bas K hK' (c i)).1
    refine ⟨hd, (WO K (d i) _).2.2.2.1.2 fun σ => ?_⟩
    obtain ⟨j, hj⟩ := RegularAlgebraicPatching.ext_emb' σ
    have tw : ∀ {n : ℕ} {F : Type} [Field F] [NumberField F] (Pi : AutomorphicRepresentationsGL.Cusp F (Fin n)) (y : ℂ) (s : F →+* ℂ),
        (Pi.twAbs y).inf s = (Pi.inf s).map (· + y) := fun {n F} _ _ Pi y s => by
      rw [((WO F n (Pi.twAbs _)).1 s).1, ((WO F n Pi).1 s).2.2.2.2.1, ((WO F n Pi).1 s).1, AutomorphicRepresentationsGL.pz, AutomorphicRepresentationsGL.pz,
        Multiset.map_map, Multiset.map_map]
      refine Multiset.map_congr rfl fun a _ => ?_
      simp only [Function.comp_apply]
      ring
    obtain ⟨M, hM, hMe⟩ := (WO π.k m π.π).2.2.2.1.1 hra (j.comp (algebraMap π.k Qb))
    have le1 : W0.inf (c i) j ≤ isobaricInfinityType A' j := Multiset.le_bind _ (hmemc i hi)
    rw [L.baseChangeInput π.k K hk hK' hkK {U} A' hbc j, isobaricInfinityType, Multiset.singleton_bind] at le1
    have e0 : W0.inf U j = (π.π.inf (j.comp (algebraMap π.k Qb))).map (· + (x : ℂ)) := tw π.π x _
    have e1 : W0.inf (c i) j = (τ' i).inf σ := by rw [← hj]; rfl
    rw [e0, e1, hMe, Multiset.map_map] at le1
    let f : ℤ → ℂ := fun z => (z : ℂ) + ((d i : ℂ) - 1) / 2
    have finj : Function.Injective f := fun a b h => by
      have := add_right_cancel h
      exact_mod_cast this
    have le2 : ((τ' i).twAbs ((((d i : ℝ) - m) / 2 - x : ℝ) : ℂ)).inf σ ≤ M.map f := by
      rw [tw, show M.map f = ((M.map fun z : ℤ => (z : ℂ) + ((m : ℂ) - 1) / 2 + x).map
          (· + ((((d i : ℝ) - m) / 2 - x : ℝ) : ℂ))) by
        rw [Multiset.map_map]
        refine Multiset.map_congr rfl fun z _ => ?_
        simp only [Function.comp_apply, f]
        push_cast
        ring]
      exact Multiset.map_le_map le1
    set s := ((τ' i).twAbs ((((d i : ℝ) - m) / 2 - x : ℝ) : ℂ)).inf σ
    have nd : (M.map f).Nodup := hM.map finj
    refine ⟨M.filter fun z => f z ∈ s, hM.filter _, ?_⟩
    refine (Multiset.Nodup.ext (Multiset.nodup_of_le le2 nd) ((hM.filter _).map finj)).2 fun a => ?_
    constructor
    · intro ha
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 (Multiset.mem_of_le le2 ha)
      exact Multiset.mem_map.2 ⟨z, Multiset.mem_filter.2 ⟨hz, ha⟩, rfl⟩
    · intro ha
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 ha
      exact (Multiset.mem_filter.1 hz).2
  · intro P hP
    have sh : ∀ (L' : SymmetricPowerDeduction.Loc) (a b : ℝ) (φ : L'.Par), SymmetricPowerDeduction.Loc.shift a (SymmetricPowerDeduction.Loc.shift b φ) = SymmetricPowerDeduction.Loc.shift (b + a) φ :=
      fun L' a b φ => by
        unfold SymmetricPowerDeduction.Loc.shift
        rw [Multiset.map_map]
        refine Multiset.map_congr rfl fun z _ => ?_
        simp only [Function.comp_apply, add_assoc]
    have shs : ∀ (L' : SymmetricPowerDeduction.Loc) (a : ℝ) (φ : ℕ → L'.Par), ∑ i ∈ t, SymmetricPowerDeduction.Loc.shift a (φ i) =
        SymmetricPowerDeduction.Loc.shift a (∑ i ∈ t, φ i) := fun L' a φ => by
      unfold SymmetricPowerDeduction.Loc.shift
      exact (map_sum (Multiset.mapAddMonoidHom fun b : L'.Irr × ℝ => (b.1, b.2 + a)) φ t).symm
    have hd : ∀ i ∈ t, 0 < d i := fun i hi => (L.bas K hK' (c i)).1
    have e1 : ∀ i ∈ t, SymmetricPowerDeduction.Loc.shift (-((AutomorphyLifting.E.hf (d i) : ℤ) : ℝ) / 2)
        (AutomorphicRepresentationsGL.Cusp.par (ptP K inferInstance P hP) ((τ' i).twAbs ((((d i : ℝ) - m) / 2 - x : ℝ) : ℂ))) =
        SymmetricPowerDeduction.Loc.shift ((1 - (m : ℝ)) / 2 - x) (AutomorphicRepresentationsGL.Cusp.par (ptP K inferInstance P hP) (τ' i)) := fun i hi => by
      have e := (PO (d i) (ptP K inferInstance P hP) (τ' i)).2.2.1 (((d i : ℝ) - m) / 2 - x)
      erw [e, sh]
      congr 1
      have := hd i hi
      simp only [AutomorphyLifting.E.hf]
      push_cast [Nat.cast_sub (by omega : 1 ≤ d i)]
      ring
    rw [Finset.sum_congr rfl e1, shs]
    have e2 : ∑ i ∈ t, AutomorphicRepresentationsGL.Cusp.par (ptP K inferInstance P hP) (τ' i) = LocalLanglandsCorrespondence.parI (PolarisedDeformation.pt K P hP) (toI A') := by
      show _ = (A'.map toF).bind fun ρ => ρ.f.par (PolarisedDeformation.pt K P hP)
      rw [Multiset.bind_map, Multiset.bind, Multiset.join, ← hsum]
      rfl
    have w : AutomorphicTensorProduct.WBC hkK (toI {U}) (toI A') := (isBaseChange_iff_weakBaseChange B hkK {U} A').1 hbc
    have r := (X π.k K hkK hk.2 hK (toI {U}) (toI A') (toI_unitary _) (toI_unitary _)).1 w
    have e3 := pr π.k K hkK (toI {U}) (toI A') (toI_unitary _) (toI_unitary _) r P hP
    have e4 : LocalLanglandsCorrespondence.parI (PolarisedDeformation.pt π.k P hP) (toI {U}) = SymmetricPowerDeduction.Loc.shift x (AutomorphicRepresentationsGL.Cusp.par (π.pt P hP) π.π) := by
      show (Multiset.map toF {U}).bind (fun ρ => ρ.f.par (PolarisedDeformation.pt π.k P hP)) = _
      rw [Multiset.map_singleton, Multiset.singleton_bind]
      exact (PO m (π.pt P hP) π.π).2.2.1 x
    have e5 := (PO m (π.pt P hP) π.π).2.2.2.1
    rw [e2]
    erw [e3, e4, AutomorphicRepresentationsGL.ArthurClozelStrongLifting.restrictParameter_shift, sh, AutomorphicRepresentationsGL.FC.normalizedTwistParameter, e5, AutomorphicRepresentationsGL.ArthurClozelStrongLifting.restrictParameter_shift]
    congr 1
    ring
  · exact sb m π K x hm hu A' t c hk hK' hkK hbc fun f => hsum _ f

end SatakeBaseChange
end RegularReciprocity
end
end
section
open scoped NumberField Polynomial Classical Pointwise
open NumberField Polynomial Filter
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
namespace BaseChangeMemberGaloisRep
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open AdelicSymplecticBasics (Pl)
open UnitaryLift (cP)

def AttachedConjugateFormParity : Prop := St.GaloisRepExistsConjUnramified → ∀ (l n : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (K : Fld) [NumberField K], St.IsTotallyRealOrCM K →
  ∀ (τ : AutomorphicRepresentationsGL.Cusp K (Fin n)) (e : ℤ) (σ : Rep n (Ol l)) (P : Ideal Zb) (hP : P.IsMaximal) (c : G), St.IsComplexConjugationElement c →
  ∀ hc : (c • P).IsMaximal, 0 < n → Even ((n : ℤ) - 1 - e) → τ.IsRegularAlgebraic → AutomorphyLifting.E.IsAttachedHalfExponent τ ι e σ → (l : Zb) ∉ P →
  SymmetricPowerDeduction.Loc.Unr (AutomorphicRepresentationsGL.Cusp.par (ptP K inferInstance P hP) τ) → SymmetricPowerDeduction.Loc.Unr (AutomorphicRepresentationsGL.Cusp.par (ptP K inferInstance (c • P) hc) τ) →
  ∃ σ' : Rep n (Ol l), AutomorphyLifting.E.IsAttachedHalfExponent τ ι e σ' ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen σ') ∧ (∀ s ∈ LocalInertiaGroup K P, gen σ' s = 1) ∧
    ∀ φ, IsFrob K P φ → (gen σ' φ⁻¹).val.charpoly.map ι.toRingHom = AutomorphyLifting.E.hp τ e P hP

def UnrSph : Prop := ∀ (K : Fld) [NumberField K] (n : ℕ) (τ : AutomorphicRepresentationsGL.Cusp K (Fin n)) (P : Ideal Zb) (hP : P.IsMaximal),
  SymmetricPowerDeduction.Loc.Unr (AutomorphicRepresentationsGL.Cusp.par (ptP K inferInstance P hP) τ) → (τ.loc (ptP K inferInstance P hP).v).Sph
def TwBack : Prop := ∀ (K : Fld) [NumberField K] (n : ℕ) (U : AutomorphicRepresentationsGL.Cusp K (Fin n)) (x : ℂ) (v : Pl K),
  ((U.twAbs x).loc v).Sph → (U.loc v).Sph
def CcSame : Prop := ∀ (K : Fld) [NumberField K], St.IsTotallyRealOrCM K → ∀ c c' : G, St.IsComplexConjugationElement c → St.IsComplexConjugationElement c' → ∀ P : Ideal Zb,
  (c • P).under (𝓞 K) = (c' • P).under (𝓞 K)

theorem off_smul {B : Finset ℕ} {P : Ideal Zb} (c : G) (o : Off B P) : Off B (c • P) := by
  intro p hp pp h
  refine o p hp pp ?_
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem] at h
  have e : c⁻¹ • (p : Zb) = (p : Zb) := map_natCast (MulSemiringAction.toRingHom G Zb c⁻¹) p
  rwa [e] at h

theorem max_smul {P : Ideal Zb} (hP : P.IsMaximal) (c : G) : (c • P).IsMaximal :=
  haveI := hP; Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv G Zb c)

theorem pow_match (q : ℕ) (hq : 0 < q) (e m : ℤ) (β : ℂ) :
    (q : ℂ) ^ ((e : ℂ) / 2) * ((q : ℂ) ^ (-((m : ℂ) / 2)) * β) = ((Real.sqrt q : ℝ) : ℂ) ^ (e - m) * β := by
  have h0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [← mul_assoc, ← Complex.cpow_add _ _ h0]
  have := RegularAlgebraicPatching.cpow_half_int_eq_sqrt_zpow (q := (q : ℝ)) (by exact_mod_cast hq) (e - m)
  push_cast at this
  rw [← this]
  congr 2
  ring

end BaseChangeMemberGaloisRep
end RegularReciprocity
end
end
section
open scoped NumberField Matrix Classical Pointwise
open NumberField Filter
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open AdelicSymplecticBasics (Pl)
open UnitaryLift (cP)
noncomputable section
namespace RegularReciprocity
namespace SatakeBaseChange

theorem galoisAttachedRepConjUnramified_of_parity (g1 : BaseChangeMemberGaloisRep.AttachedConjugateFormParity) : ComplexConjugationOnCM.GaloisAttachedRepConjUnramified := by
  intro l3 l n _ ι K _ hK τ e σ P hP c hc hmc hn hev hra a ss hl u1 u2
  obtain ⟨σ', a', s', hu, hfr⟩ := g1 l3 l n ι K hK τ e σ P hP c hc hmc hn hev hra a hl u1 u2
  obtain ⟨X, hX⟩ := ComplexConjugationOnCM.iso_of_attached_semisimple a ss a' s'
  refine ⟨fun s hs => ?_, fun φ hφ => ?_⟩
  · rw [hX s hs.2, hu s hs]; simp
  · have hφK : φ⁻¹ ∈ Gal K := inv_mem (frob_loc hφ).2
    rw [hX _ hφK, Units.val_mul, Units.val_mul, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, ← Units.val_mul,
      inv_mul_cancel, Units.val_one, Matrix.one_mul]
    exact hfr φ hφ

end SatakeBaseChange
end RegularReciprocity
end
end
section
open scoped NumberField Polynomial Classical Pointwise
open NumberField Polynomial Filter
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
namespace BaseChangeMemberGaloisRep
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open AdelicSymplecticBasics (Pl)

theorem prime_norm_pos (K : Fld) [NumberField K] (P : Ideal Zb) (hP : P.IsMaximal) : 0 < DworkFamily.St.qN K P := by
  rw [← TensorDualLaws.absNorm_place_eq_qN P hP]
  exact Nat.pos_of_ne_zero (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact (TensorDualLaws.pl K P hP).ne_bot)

theorem attachedConjugateForm_of (hB : W0.CuspFormBasicLaws) (hUp : W0.LUp) (LA : DworkFamily.T.StableLatticeExists₅) (hE : ExUnit) (hI : InfTw) (hH : UnitaryTwistExponentHalfIntegral)
    (hT : RegularAlgebraicPatching.TwAbsF) (hS : UnrSph) (hBk : TwBack) (hC : CcSame) : AttachedConjugateFormParity := by
  intro l3 l n _ ι K _ hK τ e σ P hP c hc hmc hn hev hra a hl u1 u2
  obtain ⟨x, U, hU, rfl⟩ := hE K n τ hn
  obtain ⟨m, hm⟩ := hH K n U x hK hn hU hra
  have hw : (x : ℂ) = (m : ℂ) / 2 := by
    have := congrArg (fun t : ℝ => (t : ℂ)) hm
    push_cast at this
    linear_combination this / 2
  obtain ⟨k, hk⟩ := hev
  have hk' : ((n : ℂ) - 1 - e) = (k : ℂ) + k := by exact_mod_cast hk
  obtain ⟨wt, hwt⟩ := hra
  obtain ⟨φ, cusp, hsat, hinf⟩ := hUp K n (ofUnitaryCuspForm U hn hU) hK rfl
  let f : RamanujanSelberg.Form K := ⟨n, hn, φ, cusp⟩
  have reg : UnitaryTraceFormula.RegAlgTw f (m + ((n : ℤ) - 1 - e)) := by
    intro τ0
    obtain ⟨j, rfl⟩ := RegularAlgebraicPatching.ext_emb' τ0
    refine ⟨U.inf (j.comp (algebraMap K Qb)), hinf j, ?_, fun z hz => ?_⟩
    · have h3 := (hwt (j.comp (algebraMap K Qb))).2
      rw [hI] at h3
      exact Multiset.Nodup.of_map (· + (x : ℂ)) (h3 ▸ nodup_wt wt _ (hwt _).1)
    · have h2 : z + (x : ℂ) ∈ (U.twAbs x).inf (j.comp (algebraMap K Qb)) := by
        rw [hI]; exact Multiset.mem_map_of_mem _ hz
      rw [(hwt _).2] at h2
      obtain ⟨i, -, hi⟩ := Multiset.mem_map.1 h2
      refine ⟨-wt (j.comp (algebraMap K Qb)) i + (i : ℕ) - ((n : ℤ) - 1) + k, ?_⟩
      rw [AutomorphicRepresentationsGL.rhoB] at hi
      push_cast
      linear_combination -hi - hw + hk' / 2
  have sae : St.HasSatakeAlmostEverywhere f.φ := by
    obtain ⟨-, ⟨B3, hB3⟩, -⟩ := hB K ⟨inferInstance, hK⟩ (ofUnitaryCuspForm U hn hU)
    exact LocalLanglandsCorrespondence.pg.ev_of_off (B := B3) fun P hP o => ⟨_, hsat P _ hP rfl (hB3 P hP o)⟩
  obtain ⟨ρ, hρ, hss, hatt⟩ := l3 l K ι f (m + ((n : ℤ) - 1 - e)) hK reg sae
  obtain ⟨X, r, hr⟩ := LA l n K inferInstance ρ hρ
  have key : ∀ (P : Ideal Zb) (hP : P.IsMaximal), (l : Zb) ∉ P → (U.loc (ptP K inferInstance P hP).v).Sph →
      ∀ c0, St.IsComplexConjugationElement c0 → (U.loc (ptP K inferInstance (c0 • P) (max_smul hP c0)).v).Sph →
      UnitarySimilitudeShimura.HasFrobeniusCharpoly ι K P r (AutomorphyLifting.E.hp (U.twAbs x) e P hP) := by
    intro P hP hlP s0 c0 hc0 s1
    have sP : W0.sph (ofUnitaryCuspForm U hn hU) P := ⟨hP, s0⟩
    obtain ⟨hun, hmat⟩ := hatt P (RegularAlgebraicPatching.placeUnderMaximalIdeal K P hP) (W0.sat (ofUnitaryCuspForm U hn hU) P) hP hlP rfl (hsat P _ hP rfl sP)
      (fun c' hc' v' hv' => ⟨_, hsat (c' • P) v' (max_smul hP c') hv' ⟨max_smul hP c', by
        have e1 : (ptP K inferInstance (c' • P) (max_smul hP c')).v = (ptP K inferInstance (c0 • P) (max_smul hP c0)).v :=
          IsDedekindDomain.HeightOneSpectrum.ext (hC K hK c' c0 hc' hc0 P)
        rw [e1]; exact s1⟩⟩)
    refine ⟨unram_conj hr P hun, fun φ' hφ => ?_⟩
    rw [charpoly_conj hr ((Gal K).inv_mem hφ.1), hmat φ' hφ, Polynomial.map_map]
    have hid : ι.toRingHom.comp ι.symm.toRingHom = RingHom.id _ := by ext z; simp
    have hs : W0.sat (ofUnitaryCuspForm U hn hU) P = AutomorphicTensorProduct.sat (U.loc (ptP K inferInstance P hP).v) := by
      show (if h : P.IsMaximal then _ else 0) = _
      rw [dif_pos hP]; rfl
    have hq : (RamanujanSelberg.q (RegularAlgebraicPatching.placeUnderMaximalIdeal K P hP) : ℝ) = (DworkFamily.St.qN K P : ℝ) := by
      rw [RegularAlgebraicPatching.q_eq, SymplecticTransfer.qv]; exact_mod_cast TensorDualLaws.absNorm_place_eq_qN P hP
    have hq2 : (SymplecticTransfer.qv (ptP K inferInstance P hP).v : ℝ) = (DworkFamily.St.qN K P : ℝ) := by
      rw [SymplecticTransfer.qv]; exact_mod_cast TensorDualLaws.absNorm_place_eq_qN P hP
    rw [hid, Polynomial.map_id, St.heckePoly, AutomorphyLifting.E.hp, hs, (hT K n U _ (x : ℂ) hn s0).2, Multiset.map_map, hq]
    congr 1
    refine Multiset.map_congr rfl fun β _ => ?_
    simp only [Function.comp_apply]
    have e4 : ((SymplecticTransfer.qv (ptP K inferInstance P hP).v : ℝ) : ℂ) = ((DworkFamily.St.qN K P : ℕ) : ℂ) := by exact_mod_cast hq2
    have fn : (f.n : ℤ) = n := rfl
    simp only [hw, fn]
    have := pow_match (DworkFamily.St.qN K P) (prime_norm_pos K P hP) e m β
    refine congrArg (fun t => Polynomial.X - C t) ?_
    have ex : (n : ℤ) - 1 - (m + ((n : ℤ) - 1 - e)) = e - m := by ring
    rw [ex, ← this, show (GaloisComparison.qq K P : ℂ) = (DworkFamily.St.qN K P : ℂ) from rfl]
    congr 3
  obtain ⟨B0, hB0⟩ := a.2
  have sph_of : ∀ (Q : Ideal Zb) (hQ : Q.IsMaximal), ((U.twAbs x).loc (ptP K inferInstance Q hQ).v).Sph →
      (U.loc (ptP K inferInstance Q hQ).v).Sph := fun Q hQ h => hBk K n U (x : ℂ) _ h
  have s0 := sph_of P hP (hS K n _ P hP u1)
  have s1 := sph_of (c • P) (max_smul hP c) (hS K n _ (c • P) hmc u2)
  have kP := key P hP hl s0 c hc s1
  refine ⟨r, ⟨isRep_conj hr hρ, B0 ∪ {l}, fun Q hQ o => ?_⟩, semisimple_gen_of_conj hr hss, fun s hs => ?_, kP.2⟩
  · have o0 : Off B0 Q := fun p hp => o p (by simp [hp])
    have hlQ : (l : Zb) ∉ Q := o l (by simp) Fact.out
    obtain ⟨⟨hQ', sQ⟩, -⟩ := hB0 Q hQ o0
    obtain ⟨⟨hQ'', sQc⟩, -⟩ := hB0 (c • Q) (max_smul hQ c) (off_smul c o0)
    exact ⟨⟨hQ', sQ⟩, key Q hQ hlQ (sph_of Q hQ sQ) c hc (sph_of _ _ sQc)⟩
  · show Matrix.GeneralLinearGroup.map _ (r s) = 1
    rw [kP.1 s hs, map_one]

end BaseChangeMemberGaloisRep
end RegularReciprocity
end
end
section
open scoped NumberField Classical Polynomial Pointwise
open NumberField Polynomial
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open AdelicSymplecticBasics (Pl)
open UnitaryLift (cP)
noncomputable section
namespace RegularReciprocity.RestrictedParameterSupport

def ConjugationOnPlaceUnder : Prop := ∀ (K : Fld) [NumberField K] [IsCMField K] (P : Ideal Zb) (hP : P.IsMaximal),
  ∃ c, St.IsComplexConjugationElement c ∧ ∃ hc : (c • P).IsMaximal, cP (plK K P hP) = plK K (c • P) hc

def IwahoriFixedOfUnramified : Prop := ∀ (K : Fld) [NumberField K] (P : Ideal Zb) (hP : P.IsMaximal) (N : ℕ) (Q : AutomorphicRepresentationsGL.Cusp K (Fin N)),
  0 < N → SymmetricPowerDeduction.Loc.Unr (SymmetricPowerDeduction.Loc.sup (AutomorphicRepresentationsGL.Cusp.par (ptK K P hP) Q)) → AutomorphicRepresentationsGL.Fixes (Q.loc (plK K P hP)) (AutomorphicRepresentationsGL.Iw (plK K P hP) N)

def EvFix : Prop := ∀ (K : Fld) [NumberField K] (w : Pl K) (N : ℕ) (Q : AutomorphicRepresentationsGL.Cusp K (Fin N)), 0 < N →
  AutomorphicRepresentationsGL.Fixes (Q.loc w) (AutomorphicRepresentationsGL.Iw w N) → ∃ α, NonPolarizableAndCovers.HasIwahoriEigenvector (Q.loc w) α

def FinSph : Prop := ∀ (K : Fld) [NumberField K] (N : ℕ) (Q : AutomorphicRepresentationsGL.Cusp K (Fin N)), 0 < N →
  {u : Pl K | ¬ (Q.loc u).Sph}.Finite

def UnrSphK : Prop := ∀ (K : Fld) [NumberField K] (n : ℕ) (τ : AutomorphicRepresentationsGL.Cusp K (Fin n)) (P : Ideal Zb) (hP : P.IsMaximal),
  SymmetricPowerDeduction.Loc.Unr (AutomorphicRepresentationsGL.Cusp.par (ptK K P hP) τ) → (τ.loc (plK K P hP)).Sph

def PiUnr : Prop := ∀ (m : ℕ) (π : AutomorphicRepresentationsGL.FC m) (K : Fld) [NumberField K] (hkK : π.k ≤ K) (u : Pl K),
  (π.π.loc (AutomorphicTensorProduct.und hkK u)).Sph → ∃ (P : Ideal Zb) (hP : P.IsMaximal), plK K P hP = u ∧
    SymmetricPowerDeduction.Loc.Unr (AutomorphicRepresentationsGL.resP (π.pt P hP) (ptK K P hP) 1 (π.normalizedTwistParameter P hP))

def PlacesOverFinite : Prop := ∀ (K : Fld) [NumberField K] [IsCMField K] (l : ℕ), l.Prime → (UnitaryTraceFormula.ovP K l).Finite

def FrobAE : Prop := ∀ (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (K : Fld) [NumberField K] [IsCMField K] (m : ℕ)
  (r : Rep m (Ol l)) (t : Finset ℕ) (d : ℕ → ℕ) (τ : ∀ i, AutomorphicRepresentationsGL.Cusp K (Fin (d i))), (∀ i ∈ t, 0 < d i) →
  AutomorphicRepresentationsGL.ForAlmostAllPrimes₂ (fun P => ∀ hP : P.IsMaximal, PolarisedDeformation.UnramifiedWithFrobeniusCharpoly ι K P r (∏ i ∈ t, AutomorphyLifting.E.hp (τ i) (AutomorphyLifting.E.hf (d i)) P hP)) →
  ∀ᶠ u in Filter.cofinite, ∀ v' : UnitarySimilitudeShimura.Over K u,
    UnitarySimilitudeShimura.HasFrobeniusCharpoly ι K v'.P r (∏ i : t, UnitaryTraceFormula.NormalizedHeckePolynomial (d i) u (AutomorphicTensorProduct.sat ((τ i).loc u)))

theorem sup_sum {L : SymmetricPowerDeduction.Loc} (t : Finset ℕ) (φ : ℕ → L.Par) :
    SymmetricPowerDeduction.Loc.sup (∑ i ∈ t, φ i) = ∑ i ∈ t, SymmetricPowerDeduction.Loc.sup (φ i) := by
  induction t using Finset.induction_on with
  | empty => simp [SymmetricPowerDeduction.Loc.sup]
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; simp [SymmetricPowerDeduction.Loc.sup, Multiset.add_bind]

theorem unr_sup_mem {L : SymmetricPowerDeduction.Loc} {t : Finset ℕ} {x : ℕ → ℝ} {φ : ℕ → L.Par}
    (h : SymmetricPowerDeduction.Loc.Unr (SymmetricPowerDeduction.Loc.sup (∑ i ∈ t, SymmetricPowerDeduction.Loc.shift (x i) (φ i)))) {i : ℕ} (hi : i ∈ t) :
    SymmetricPowerDeduction.Loc.Unr (SymmetricPowerDeduction.Loc.sup (φ i)) := by
  rw [sup_sum] at h
  simp only [SymmetricPowerDeduction.Loc.sup_shift] at h
  exact SatakeBaseChange.unr_of_sum h hi

theorem unr_mem {L : SymmetricPowerDeduction.Loc} {t : Finset ℕ} {x : ℕ → ℝ} {φ : ℕ → L.Par}
    (h : SymmetricPowerDeduction.Loc.Unr (∑ i ∈ t, SymmetricPowerDeduction.Loc.shift (x i) (φ i))) {i : ℕ} (hi : i ∈ t) : SymmetricPowerDeduction.Loc.Unr (φ i) :=
  SatakeBaseChange.unr_of_sum h hi

theorem hf_eq {d : ℕ} (hd : 0 < d) : -(((AutomorphyLifting.E.hf d : ℤ) : ℝ)) / 2 = (1 - (d : ℝ)) / 2 := by
  simp only [AutomorphyLifting.E.hf]
  push_cast [Nat.cast_sub (by omega : 1 ≤ d)]
  ring

end RegularReciprocity.RestrictedParameterSupport
end
end
section
open scoped NumberField Classical Polynomial Pointwise
open NumberField Polynomial
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open AdelicSymplecticBasics (Pl)
open UnitaryLift (cP)
noncomputable section
namespace RegularReciprocity.RestrictedParameterSupport

theorem exists_conj_stable_finset_spherical_outside (of : PlacesOverFinite) (fs : FinSph) {K : Fld} [NumberField K] [IsCMField K] {l N : ℕ} (hl : l.Prime)
    (Q : AutomorphicRepresentationsGL.Cusp K (Fin N)) (hN : 0 < N) (h : ∀ u, (u ∈ UnitaryTraceFormula.ovP K l ∨ ¬ (Q.loc u).Sph) → cP u ≠ u) :
    ∃ S : Finset (Pl K), (∀ u ∈ S, cP u ≠ u ∧ cP u ∈ S) ∧ UnitaryTraceFormula.ovP K l ⊆ S ∧ ∀ u ∉ S, (Q.loc u).Sph := by
  set T : Set (Pl K) := UnitaryTraceFormula.ovP K l ∪ {u | ¬ (Q.loc u).Sph} with hTd
  have hT : T.Finite := (of K l hl).union (fs K N Q hN)
  have hU : (T ∪ cP '' T).Finite := hT.union (hT.image _)
  refine ⟨hU.toFinset, fun u hu => ?_, fun u hu => ?_, fun u hu => ?_⟩
  · rw [Set.Finite.mem_toFinset] at hu
    rcases hu with hu | ⟨t, ht, rfl⟩
    · exact ⟨h u hu, (Set.Finite.mem_toFinset _).2 (Or.inr ⟨u, hu, rfl⟩)⟩
    · have e : cP (cP t) = t := AutomorphyLiftingStatement.cPl_cPl t
      refine ⟨?_, ?_⟩
      · rw [e]; exact fun h' => h t ht h'.symm
      · rw [e]; exact (Set.Finite.mem_toFinset _).2 (Or.inl ht)
  · exact (Set.Finite.mem_toFinset _).2 (Or.inl (Or.inl hu))
  · by_contra hs
    exact hu ((Set.Finite.mem_toFinset _).2 (Or.inl (Or.inr hs)))

theorem finSph : FinSph := fun _ _ _ Q _ => Filter.eventually_cofinite.1 (BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae Q)

theorem evFix_of (il : NonPolarizableAndCovers.IwahoriRefinements) : EvFix := fun K _ w N Q hN f =>
  (il K w N (Q.loc w) hN (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good Q w)).1 f

theorem ovFin : PlacesOverFinite := fun K _ _ l hl => by
  have : Fact l.Prime := ⟨hl⟩
  exact UnitaryTraceFormula.AttachedGaloisRepresentation.finite_placesOver₄

end RegularReciprocity.RestrictedParameterSupport
end
end
section
open scoped NumberField Classical Polynomial Pointwise
open NumberField Polynomial
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open AdelicSymplecticBasics (Pl)
open UnitaryLift (cP)
noncomputable section
namespace RegularReciprocity.RestrictedParameterSupport

theorem bcAut_of (bm : SatakeBaseChange.BaseChangeMembers) (cc : ConjugationOnPlaceUnder) (ifx : IwahoriFixedOfUnramified) (ef : EvFix) (fs : FinSph) (us : UnrSphK)
    (pu : PiUnr) (of : PlacesOverFinite) (fa : FrobAE) : BaseChangeIwahoriMembers := by
  intro l m _ ι π r P hP K _ _ E₀ hkK g hm hn hra a hl hF hB hBs hsp hw hc hu1 hu2
  have hK : St.IsTotallyRealOrCM K := Or.inr inferInstance
  obtain ⟨t, d, τ, hdm, hmem, hpar, hfr⟩ := bm l m ι π r K hK hm hn hra a hkK
  have hpar' : ∀ (Q : Ideal Zb) (hQ : Q.IsMaximal), ∑ i ∈ t, SymmetricPowerDeduction.Loc.shift ((1 - (d i : ℝ)) / 2)
      (AutomorphicRepresentationsGL.Cusp.par (ptK K Q hQ) (τ i)) = AutomorphicRepresentationsGL.resP (π.pt Q hQ) (ptK K Q hQ) 1 (π.normalizedTwistParameter Q hQ) := fun Q hQ => by
    rw [← hpar Q hQ]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hf_eq (hmem i hi).1]
  obtain ⟨c, hcc, hcm, hcP⟩ := cc K P hP
  have hu2' := hu2 c hcc hcm
  have hle : ∀ i ∈ t, d i ≤ m := fun i hi => hdm ▸ Finset.single_le_sum (fun j _ => Nat.zero_le (d j)) hi
  have hfix : ∀ i ∈ t, AutomorphicRepresentationsGL.Fixes ((τ i).loc (plK K P hP)) (AutomorphicRepresentationsGL.Iw (plK K P hP) (d i)) := fun i hi =>
    ifx K P hP (d i) (τ i) (hmem i hi).1 (unr_sup_mem (by rw [hpar' P hP]; exact hu1) hi)
  have hfixc : ∀ i ∈ t, AutomorphicRepresentationsGL.Fixes ((τ i).loc (cP (plK K P hP))) (AutomorphicRepresentationsGL.Iw (cP (plK K P hP)) (d i)) := fun i hi => by
    rw [hcP]
    exact ifx K (c • P) hcm (d i) (τ i) (hmem i hi).1 (unr_sup_mem (by rw [hpar' (c • P) hcm]; exact hu2') hi)
  have hev : ∀ i ∈ t, ∃ α, NonPolarizableAndCovers.HasIwahoriEigenvector ((τ i).loc (plK K P hP)) α := fun i hi =>
    ef K _ (d i) (τ i) (hmem i hi).1 (hfix i hi)
  choose α hα using hev
  have down : ∀ i ∈ t, ∀ u, ¬ ((τ i).loc u).Sph → ¬ (π.π.loc (AutomorphicTensorProduct.und hkK u)).Sph := by
    intro i hi u hns hs
    obtain ⟨Q, hQ, rfl, hU⟩ := pu m π K hkK u hs
    exact hns (us K (d i) (τ i) Q hQ (unr_mem (by rw [hpar' Q hQ]; exact hU) hi))
  have hS : ∀ i ∈ t, ∃ S : Finset (Pl K), (∀ u ∈ S, cP u ≠ u ∧ cP u ∈ S) ∧ UnitaryTraceFormula.ovP K l ⊆ S ∧
      ∀ u ∉ S, ((τ i).loc u).Sph := fun i hi =>
    exists_conj_stable_finset_spherical_outside of fs (Fact.out) (τ i) (hmem i hi).1 fun u hu => hc u (hu.imp id (down i hi u))
  choose S hS using hS
  let v : UnitarySimilitudeShimura.Over K (plK K P hP) := ⟨P, hP, (ptK K P hP).ov⟩
  refine ⟨v, t, inferInstance, fun i => d i, fun i => τ i, fun i => Classical.choose (hmem i i.2).2,
    fun i => S i i.2, fun i => α i i.2, rfl, fun i => ?_, fa l ι K m r t d τ (fun i hi => (hmem i hi).1) hfr, ?_⟩
  · exact ⟨(hmem i i.2).1, (hmem i i.2).2, hBs _ (hmem i i.2).1 (hle i i.2), (hS i i.2).1, (hS i i.2).2.1,
      Classical.choose_spec (hmem i i.2).2, (hS i i.2).2.2, hα i i.2, hfixc i i.2⟩
  · rw [← hpar' P hP]
    exact Finset.sum_coe_sort t (fun i => SymmetricPowerDeduction.Loc.shift ((1 - (d i : ℝ)) / 2) (AutomorphicRepresentationsGL.Cusp.par (ptK K P hP) (τ i)))

end RegularReciprocity.RestrictedParameterSupport
end
end
section
open scoped NumberField Classical Polynomial Pointwise
open NumberField Polynomial
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open AdelicSymplecticBasics (Pl)
open UnitaryLift (cP)
noncomputable section
namespace RegularReciprocity.RestrictedParameterSupport

theorem conjugationOnPlaceUnder_holds : ConjugationOnPlaceUnder := by
  intro K _ _ P hP
  obtain ⟨c, hc⟩ := AutomorphicRepresentationsGL.exists_complexConj_of_embedding (IsAlgClosed.lift : Qb →ₐ[ℚ] ℂ).toRingHom
  have hx : AutomorphicRepresentationsGL.IsCx c := ⟨_, hc⟩
  have o := WeightedShifting.FrobeniusConjugation.liesOver_complexConj_smul (L := K) hx (w := plK K P hP) (P := P) ⟨hP, rfl⟩
  exact ⟨c, ⟨_, hc⟩, o.1, IsDedekindDomain.HeightOneSpectrum.ext o.2.symm⟩

theorem unrSphK_of (po : AutomorphicRepresentationsGL.T.ParOps) : UnrSphK := fun K _ n τ P hP u =>
  ((po n (ptK K P hP) τ).2.2.2.2.2.1).2 u

theorem piUnr_of (po : AutomorphicRepresentationsGL.T.ParOps) (sr : AutomorphicRepresentationsGL.T.SatRes) : PiUnr := by
  intro m π K _ hkK u hs
  obtain ⟨P, hP, hPu⟩ := WeilDeligneTheory.exists_over K u
  refine ⟨P, hP, IsDedekindDomain.HeightOneSpectrum.ext hPu, ?_⟩
  have hv : AutomorphicTensorProduct.und hkK u = (π.pt P hP).v := (AutomorphicTensorProduct.below_eq_iff _ u _).2 (by rw [← hPu]; rfl)
  have hs' : (π.π.loc (π.pt P hP).v).Sph := hv ▸ hs
  have hU : SymmetricPowerDeduction.Loc.Unr (π.π.par (π.pt P hP)) := ((po m (π.pt P hP) π.π).2.2.2.2.2.1).1 hs'
  have hT : SymmetricPowerDeduction.Loc.Unr (π.normalizedTwistParameter P hP) := by
    have e := (po m (π.pt P hP) π.π).2.2.2.1
    have e' : π.normalizedTwistParameter P hP = SymmetricPowerDeduction.Loc.shift ((1 - (m : ℝ)) / 2) (AutomorphicRepresentationsGL.Cusp.par (π.pt P hP) π.π) := e
    rw [e']
    exact SymmetricPowerDeduction.Loc.unr_shift.2 hU
  exact (sr.1 (π.pt P hP) (ptK K P hP) (π.normalizedTwistParameter P hP) ⟨hkK, rfl⟩ hT).1

end RegularReciprocity.RestrictedParameterSupport
end
end
section
open scoped NumberField Classical
open NumberField
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open AdelicSymplecticBasics (Pl)
open AutomorphicComparison (Rp GLv)
noncomputable section
namespace RegularReciprocity.RestrictedParameterSupport

theorem eq_ch_nu_of_cuspidal_unramified (Z : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) {x : WeilDeligneTheory.Pt} {c : LocalHarmonicAnalysis.LinkedSegments.Cl x} (hc : LocalHarmonicAnalysis.LinkedSegments.Cu c)
    (hu : SymmetricPowerDeduction.Loc.Unr (SolubleTowers.SmallParameters.R c)) : ∃ z, c = BaseChangeAndInduction.ch (BaseChangeAndInduction.nu x z) := by
  obtain ⟨n, σ, ⟨hn, g, hsc⟩, rfl⟩ := hc
  have Rr := (LocalCoefficients.recs Z).1 x
  obtain ⟨e, t, he⟩ := (Rr.sc (Fin n) σ ⟨⟨0, hn⟩⟩ g).1 hsc
  rw [SolubleTowers.SmallParameters.rec_cl Z g, he] at hu
  have hd := Rr.dim (Fin n) σ g
  rw [he] at hd
  have hc1 := (LocalCoefficients.wlf.laws x).card_unr hu
  rw [hd, Fintype.card_fin] at hc1
  have n1 : n = 1 := hc1.symm.trans rfl
  subst n1
  have hdm : LocalHarmonicAnalysis.LinkedSegments.dm (LocalHarmonicAnalysis.LinkedSegments.cl σ) = 1 := by rw [LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card g]; simp
  obtain ⟨χ, hχ, hch⟩ := BaseChangeAndInduction.exists_charClass_of_dim_eq_one hdm
  have hR : SolubleTowers.SmallParameters.R (LocalHarmonicAnalysis.LinkedSegments.cl σ) = WeilDeligneTheory.parameterOfQuasicharacter x χ := by
    rw [← hch, BaseChangeAndInduction.ch, SolubleTowers.SmallParameters.rec_cl Z (BaseChangeAndInduction.good_chr hχ)]
    exact Rr.gl1 χ hχ
  rw [SolubleTowers.SmallParameters.rec_cl Z g, he] at hR
  have hu0 := (hu _ (Multiset.mem_singleton_self _)).2
  have : Fact AutomorphicRepresentationsGL.WeilGroupTheorems := ⟨LocalCoefficients.wlf⟩
  have hq := (LocalCoefficients.PrincipalSeriesSegments.unr_iff hχ hR.symm).1 hu0
  obtain ⟨z, hz⟩ := SolubleTowers.SmallParameters.unr_nu hq
  exact ⟨z, by rw [← hch, hz]⟩

end RegularReciprocity.RestrictedParameterSupport
end
end
section
open scoped NumberField Classical
open NumberField
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open AdelicSymplecticBasics (Pl)
open AutomorphicComparison (Rp GLv)
noncomputable section
namespace RegularReciprocity.RestrictedParameterSupport

theorem supp_of_unramified_cuspidalSupport (Z : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) {x : WeilDeligneTheory.Pt} {N : ℕ} (ρ : Rp (GLv (Fin N) x.v)) (g : ρ.Good) (hN : 0 < N)
    (hU : SymmetricPowerDeduction.Loc.Unr (SymmetricPowerDeduction.Loc.sup (AutomorphicRepresentationsGL.rec' x _ ρ))) :
    ∀ a ∈ LocalHarmonicAnalysis.LinkedSegments.supp (LocalHarmonicAnalysis.LinkedSegments.cl (x := x) ρ), ∃ z, a = BaseChangeAndInduction.ch (BaseChangeAndInduction.nu x z) := by
  have hs := SolubleTowers.SmallParameters.sum_R (x := x) Z g hN
  intro a ha
  have cu := LocalHarmonicAnalysis.LinkedSegments.isSupercuspidalClass_of_mem_supp (by rw [LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card g, Fintype.card_fin]; exact hN) a ha
  have ua : SymmetricPowerDeduction.Loc.Unr (SolubleTowers.SmallParameters.R a) := fun e he =>
    hU e (by rw [← hs]; exact Multiset.mem_of_le (Multiset.le_sum_of_mem (Multiset.mem_map_of_mem SolubleTowers.SmallParameters.R ha)) he)
  exact eq_ch_nu_of_cuspidal_unramified Z cu ua

theorem iwahoriFixedOfUnramified_of (Z : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (hG : BaseChangeAndInduction.Glob) : IwahoriFixedOfUnramified := by
  intro K _ P hP N Q hN hU
  have g := BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good Q (plK K P hP)
  have key := supp_of_unramified_cuspidalSupport Z (x := ptK K P hP) (Q.loc (plK K P hP)) g hN hU
  have hG' := (hG K N Q (plK K P hP) hN).2.2.2.2.2.2.2.2.2.2.2.1
  refine hG'.1 ?_
  intro a ha
  obtain ⟨z, hz⟩ := key a ha
  have q : (ptK K P hP).q = (ptV K (plK K P hP)).q :=
    (WeilDeligneTheory.weil.phi _).2.2.2.trans (WeilDeligneTheory.weil.phi (ptV K (plK K P hP))).2.2.2.symm
  have en : BaseChangeAndInduction.nu (ptK K P hP) z = BaseChangeAndInduction.nu (ptV K (plK K P hP)) z := MonoidHom.ext fun b => Units.ext
    (congrArg (fun r : ℕ => (r : ℂ) ^ (-(WeilDeligneTheory.F.od b : ℂ) * z)) q)
  rw [en] at hz
  exact ⟨z, hz⟩

end RegularReciprocity.RestrictedParameterSupport
end
end

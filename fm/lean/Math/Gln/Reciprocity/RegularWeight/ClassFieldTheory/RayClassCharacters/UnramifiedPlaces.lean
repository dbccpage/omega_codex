import Gln.Reciprocity.RegularWeight.PadicGroups.Parahorics.TaylorWilesParahoric
import Gln.Functoriality.SmallRank.GaloisRepresentations.TaylorWilesCM.AdjointRepresentation
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalTorsion.HeckeData
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalTorsion.Statements
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.SmallIwahoriLevels
import Gln.Functoriality.SmallRank.ClassFieldTheory.BrauerGroup.PrescribedNormClasses
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AbstractDatum
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.PowerSumsTriangularMatrices
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.GrunwaldPrimeDegree
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.Places
import Gln.Reciprocity.RegularWeight.ClassFieldTheory.RayClassCharacters.FiniteFieldPowerResidues
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.ChebotarevDegreeOne
import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.FrobeniusMatching
import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.FrobeniusRoots
import Gln.Functoriality.SmallRank.NumberFields.QuadraticCMExtensions.GaloisGroups
section
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace CyclotomicUnramifiedStatement
open scoped Classical Pointwise
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
def ThB : Prop := ∀ (L : Fld) [NumberField L] [IsCMField L] (l : ℕ) [Fact l.Prime] (M : Fld) (S : Finset (Pl L)) (N₀ : ℕ)
  (c : G), FiniteDimensional ℚ M → AutomorphicRepresentationsGL.IsCx c → ∃ (l₂ : ℕ) (q₂ : Pl L) (Q₂ : Ideal Zb) (θ : G → (Ol l)ˣ),
    l₂.Prime ∧ N₀ < l₂ ∧ l₂ ≠ l ∧ q₂ ∉ S ∧ cP q₂ ∉ S ∧ cP q₂ ≠ q₂ ∧ TameTaylorWilesSystems.Ov q₂ Q₂ ∧
    (∀ g ∈ Gal L, ∀ h ∈ Gal L, θ (g * h) = θ g * θ h) ∧ (∀ g ∈ Gal L, θ g ^ l₂ = 1) ∧
    (∃ K' : Fld, FiniteDimensional ℚ K' ∧ ∀ g ∈ Gal L ⊓ Gal K', θ g = 1) ∧
    (∀ P : Ideal Zb, P.IsMaximal → ¬ AutomorphyLiftingStatement.Same L Q₂ P → ∀ g ∈ Ine P ⊓ Gal L, θ g = 1) ∧
    (∃ τ ∈ Ine Q₂ ⊓ Gal L, θ τ ≠ 1) ∧
    Ine Q₂ ⊓ Gal L ≤ Gal M ⊓ ⨅ n : ℕ, Gal (cyc (l ^ n)) ∧
    Ine (c⁻¹ • Q₂) ⊓ Gal L ≤ Gal M ⊓ ⨅ n : ℕ, Gal (cyc (l ^ n)) ∧
    ¬ AutomorphyLiftingStatement.Same L Q₂ (c • Q₂) ∧ ¬ AutomorphyLiftingStatement.Same L Q₂ (c⁻¹ • Q₂)
theorem conj_mem_inertia_smul₅ (P : Ideal Zb) (c g : G) (hg : g ∈ Ine P) : c * g * c⁻¹ ∈ Ine (c • P) := by
  intro x
  show _ ∈ c • P
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  have e : c⁻¹ • ((c * g * c⁻¹) • x - x) = g • (c⁻¹ • x) - c⁻¹ • x := by
    rw [smul_sub, ← mul_smul, ← mul_smul]; congr 2; group
  rw [e]; exact hg (c⁻¹ • x)
theorem max_smul (P : Ideal Zb) (hP : P.IsMaximal) (c : G) : (c • P).IsMaximal := by
  rw [Ideal.pointwise_smul_eq_comap]
  exact Ideal.comap_isMaximal_of_surjective _ (MulSemiringAction.toRingEquiv _ _ c⁻¹).surjective
theorem complexConj_mem_cmField (L : Fld) [NumberField L] [IsCMField L] (c : G) (hc : AutomorphicRepresentationsGL.IsCx c) (x : Qb) (hx : x ∈ L) : c x ∈ L := by
  obtain ⟨φ, hφ⟩ := hc
  have key : φ (c x) = φ ((NumberField.IsCMField.complexConj L ⟨x, hx⟩ : L) : Qb) := by
    rw [hφ]
    exact (NumberField.IsCMField.complexEmbedding_complexConj (φ := φ.comp L.val.toRingHom) (x := ⟨x, hx⟩)).symm
  rw [φ.injective key]; exact SetLike.coe_mem _
theorem complexConj_mul_self₅ (c : G) (hc : AutomorphicRepresentationsGL.IsCx c) : c * c = 1 := by
  obtain ⟨φ, hφ⟩ := hc
  ext z; apply φ.injective
  simp only [AlgEquiv.mul_apply, AlgEquiv.one_apply, hφ, Complex.conj_conj]
theorem complexConj_inv_eq_self (c : G) (hc : AutomorphicRepresentationsGL.IsCx c) : c⁻¹ = c := inv_eq_of_mul_eq_one_right (complexConj_mul_self₅ c hc)
theorem complexConj_conj_mem_galoisGroup (L : Fld) [NumberField L] [IsCMField L] (c : G) (hc : AutomorphicRepresentationsGL.IsCx c) (g : G) (hg : g ∈ Gal L) :
    c * g * c⁻¹ ∈ Gal L ∧ c⁻¹ * g * c ∈ Gal L := by
  have hmain : c * g * c ∈ Gal L := by
    rw [Gal, IntermediateField.mem_fixingSubgroup_iff] at *
    intro x hx
    simp only [AlgEquiv.mul_apply]
    rw [hg _ (complexConj_mem_cmField L c hc x hx)]
    have := congrArg (fun h : G => h x) (complexConj_mul_self₅ c hc)
    simpa using this
  rw [complexConj_inv_eq_self c hc]; exact ⟨hmain, hmain⟩
theorem complexConj_apply_eq_cmConj (L : Fld) [NumberField L] [IsCMField L] (c : G) (hc : AutomorphicRepresentationsGL.IsCx c) (x : Qb) (hx : x ∈ L) :
    c x = ((NumberField.IsCMField.complexConj L ⟨x, hx⟩ : L) : Qb) := by
  obtain ⟨φ, hφ⟩ := hc
  apply φ.injective
  rw [hφ]
  exact (NumberField.IsCMField.complexEmbedding_complexConj (φ := φ.comp L.val.toRingHom) (x := ⟨x, hx⟩)).symm
theorem complexConj_induces_cmConj (L : Fld) [NumberField L] [IsCMField L] (c : G) (hc : AutomorphicRepresentationsGL.IsCx c) : ModularityOverCMFields.InducesComplexConjugation L c := by
  refine ⟨?_, ?_⟩
  · rw [Gal, IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    have h2 : x ∈ IntermediateField.fixedField (Subgroup.closure {c | PolarisedDeformation.GreenbergWilesCohomology.Conj c}) := hx.2
    exact (IntermediateField.mem_fixedField_iff _ x).mp h2 c (Subgroup.subset_closure hc)
  · intro h
    rw [Gal, IntermediateField.mem_fixingSubgroup_iff] at h
    apply NumberField.IsCMField.complexConj_ne_one L
    ext y
    have := complexConj_apply_eq_cmConj L c hc y y.2
    rw [h y y.2] at this
    simp only [AlgEquiv.one_apply]
    exact this.symm
theorem not_same (L : Fld) [NumberField L] [IsCMField L] (c : G) (hc : AutomorphicRepresentationsGL.IsCx c) (w : Pl L) (Q : Ideal Zb)
    (hw : cP w ≠ w) (hQ : TameTaylorWilesSystems.Ov w Q) : ¬ AutomorphyLiftingStatement.Same L Q (c • Q) := by
  rintro ⟨g, hg, e⟩
  have h1 : TameTaylorWilesSystems.Ov w (c • Q) := e ▸ DerivedPatching.AdjointTraceZeroCM.liesOver_galois_smul hQ hg
  have h2 : TameTaylorWilesSystems.Ov (cP w) (c • Q) := LocalGlobalTorsion.T.HeckeDataPlaces.liesOver_conjugatePlace hQ (complexConj_induces_cmConj L c hc)
  exact hw (DerivedPatching.AdjointTraceZeroCM.liesOver_place_unique h2 h1)
theorem thA_of_thB (hB : ThB) : AuxiliaryCharacterStatement.ThetaCharacterWithInertiaFacts := by
  intro L _ _ l _ M S N₀ c hM hc
  obtain ⟨l₂, q₂, Q₂, θ, hl, hN, hne, hS, hcS, hcq, hov, hmul, hord, hK, hun, hτ, hI1, hI2, hs1, hs2⟩ :=
    hB L l M S N₀ c hM hc
  refine ⟨l₂, q₂, Q₂, θ, hl, hN, hne, hS, hcS, hcq, hov, hmul, hord, hK, hun, hτ, ?_⟩
  intro g hg
  have h1 : c * g * c⁻¹ ∈ Ine (c • Q₂) := conj_mem_inertia_smul₅ Q₂ c g hg.1
  have h2 : c⁻¹ * g * c ∈ Ine (c⁻¹ • Q₂) := by
    have := conj_mem_inertia_smul₅ Q₂ c⁻¹ g hg.1; rwa [inv_inv] at this
  have hL1 := (complexConj_conj_mem_galoisGroup L c hc g hg.2).1
  have hL2 := (complexConj_conj_mem_galoisGroup L c hc g hg.2).2
  have hg1 := hI1 hg
  have hg2 := hI2 ⟨h2, hL2⟩
  refine ⟨⟨hg1.1, hg.2, hg1.2⟩, ⟨hg2.1, hL2, hg2.2⟩, hL1, ?_, ?_⟩
  · exact hun _ (max_smul Q₂ hov.1 c) hs1 _ ⟨h1, hL1⟩
  · exact hun _ (max_smul Q₂ hov.1 c⁻¹) hs2 _ ⟨h2, hL2⟩
end CyclotomicUnramifiedStatement
end WeightedShifting
end
end
section
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace AuxiliaryCharacterPower
open scoped Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
theorem pow_gen {l p : ℕ} [Fact l.Prime] (hp : p.Prime) (ζ z : (Ol l)ˣ) (hζ : ζ ^ p = 1) (h1 : ζ ≠ 1)
    (hz : z ^ p = 1) : ∃ a : ℕ, ζ ^ a = z := by
  have := Fact.mk hp
  have ho : orderOf ζ = p := orderOf_eq_prime hζ h1
  have hpr : IsPrimitiveRoot ζ p := by rw [IsPrimitiveRoot.iff_orderOf] at *; exact ho
  have hpr' : IsPrimitiveRoot (ζ : Ol l) p := IsPrimitiveRoot.coe_units_iff.mpr hpr
  have hz' : (z : Ol l) ^ p = 1 := by rw [← Units.val_pow_eq_pow_val, hz, Units.val_one]
  obtain ⟨i, -, hi⟩ := hpr'.eq_pow_of_pow_eq_one hz'
  exact ⟨i, Units.ext (by rw [Units.val_pow_eq_pow_val]; exact hi)⟩
theorem thPow {l : ℕ} [Fact l.Prime] (L : Fld) (θ : G → (Ol l)ˣ)
    (hθ : ∀ g ∈ Gal L, ∀ h ∈ Gal L, θ (g * h) = θ g * θ h) (g : G) (hg : g ∈ Gal L) :
    ∀ a : ℕ, θ (g ^ a) = θ g ^ a
  | 0 => by
    have h := hθ 1 (Subgroup.one_mem _) 1 (Subgroup.one_mem _)
    simp only [mul_one] at h
    simp only [pow_zero]
    have : θ 1 * θ 1 = θ 1 * 1 := by rw [mul_one]; exact h.symm
    exact mul_left_cancel this
  | a + 1 => by
    rw [pow_succ, hθ _ (Subgroup.pow_mem _ hg a) _ hg, thPow L θ hθ g hg a, pow_succ]
end AuxiliaryCharacterPower
open scoped Classical
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
theorem thetaEx_ofA (hA : AuxiliaryCharacterStatement.ThetaCharacterWithInertiaFacts) : WeightedShifting.ThetaEx := by
  intro L _ _ l _ M S N₀ c hM hc
  obtain ⟨l₂, q₂, Q₂, θ, hl, hN, hne, hS, hcS, hcq, hov, hmul, hord, hK, hun, ⟨τ, hτ, hτ1⟩, hin⟩ :=
    hA L l M S N₀ c hM hc
  refine ⟨l₂, q₂, Q₂, θ, hl, hN, hne, hS, hcS, hcq, hov, hmul, hord, hK, hun, ⟨τ, hτ, hτ1⟩, ?_⟩
  intro z₁ z₂ h₁ h₂
  have hτL : τ ∈ Gal L := hτ.2
  obtain ⟨a, ha⟩ := AuxiliaryCharacterPower.pow_gen hl (θ τ) z₁ (hord τ hτL) hτ1 h₁
  obtain ⟨b, hb⟩ := AuxiliaryCharacterPower.pow_gen hl (θ τ) z₂ (hord τ hτL) hτ1 h₂
  have hta : τ ^ a ∈ Ine Q₂ ⊓ Gal L := Subgroup.pow_mem _ hτ a
  have htb : τ ^ b ∈ Ine Q₂ ⊓ Gal L := Subgroup.pow_mem _ hτ b
  obtain ⟨ha1, -, ha3, ha4, -⟩ := hin _ hta
  obtain ⟨-, hb2, -, -, hb5⟩ := hin _ htb
  refine ⟨τ ^ a * (c⁻¹ * τ ^ b * c), Subgroup.mul_mem _ ha1 hb2, ?_, ?_⟩
  · rw [hmul _ hta.2 _ hb2.2.1, hb5, mul_one, AuxiliaryCharacterPower.thPow L θ hmul τ hτL, ha]
  · have e : c * (τ ^ a * (c⁻¹ * τ ^ b * c)) * c⁻¹ = (c * τ ^ a * c⁻¹) * τ ^ b := by group
    rw [e, hmul _ ha3 _ htb.2, ha4, one_mul, AuxiliaryCharacterPower.thPow L θ hmul τ hτL, hb]
theorem thetaEx_of (hB : CyclotomicUnramifiedStatement.ThB) : WeightedShifting.ThetaEx := thetaEx_ofA (CyclotomicUnramifiedStatement.thA_of_thB hB)
end WeightedShifting
end
end
section
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace RayClassExistenceStatements
open scoped Classical
open NumberField
open AdelicSymplecticBasics (Pl)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
def RayEx : Prop := ∀ (L : Fld) [NumberField L] [IsCMField L] (l : ℕ) [Fact l.Prime] (M : Fld) (S : Finset (Pl L))
  (N₀ : ℕ), FiniteDimensional ℚ M → ∃ (l₂ : ℕ) (q₂ : Pl L) (A : Type) (_ : CommRing A) (η : LocalGlobalTorsion.RC L A)
    (ψ : Aˣ →* (Ol l)ˣ), Finite A ∧ l₂.Prime ∧ N₀ < l₂ ∧ l₂ ≠ l ∧ q₂ ∉ S ∧ cP q₂ ∉ S ∧ cP q₂ ≠ q₂ ∧
    (∀ a, ψ a ^ l₂ = 1) ∧ (∀ w : Pl L, w ≠ q₂ → ∀ y : TameTaylorWilesSystems.Fv w, Valued.v y = 1 → ψ (η.loc w y) = 1) ∧
    (∃ y : TameTaylorWilesSystems.Fv q₂, Valued.v y = 1 ∧ ψ (η.loc q₂ y) ≠ 1) ∧
    ∀ P : Ideal Zb, TameTaylorWilesSystems.Ov q₂ P ∨ TameTaylorWilesSystems.Ov (cP q₂) P → Ine P ≤ Gal M ⊓ ⨅ n : ℕ, Gal (cyc (l ^ n))
def AuxiliaryPrimeAndPlaceExist : Prop := ∀ (L : Fld) [NumberField L] [IsCMField L] (l : ℕ) [Fact l.Prime] (M : Fld) (S : Finset (Pl L))
  (N₀ : ℕ), FiniteDimensional ℚ M → ∃ (l₂ : ℕ) (q₂ : Pl L), l₂.Prime ∧ N₀ < l₂ ∧ l₂ ≠ l ∧
    ¬ l₂ ∣ Fintype.card (ClassGroup (𝓞 L)) ∧ l₂ ∣ Ideal.absNorm q₂.asIdeal - 1 ∧
    (∀ u : (𝓞 L)ˣ, ∃ z : 𝓞 L, (u : 𝓞 L) - z ^ l₂ ∈ q₂.asIdeal) ∧ q₂ ∉ S ∧ cP q₂ ∉ S ∧ cP q₂ ≠ q₂ ∧
    ∀ P : Ideal Zb, TameTaylorWilesSystems.Ov q₂ P ∨ TameTaylorWilesSystems.Ov (cP q₂) P → Ine P ≤ Gal M ⊓ ⨅ n : ℕ, Gal (cyc (l ^ n))
def ExtEx : Prop := ∀ (L : Fld) [NumberField L] [IsCMField L] (l : ℕ) [Fact l.Prime] (q₂ : Pl L) (l₂ : ℕ),
  l₂.Prime → ¬ l₂ ∣ Fintype.card (ClassGroup (𝓞 L)) → l₂ ∣ Ideal.absNorm q₂.asIdeal - 1 →
  (∀ u : (𝓞 L)ˣ, ∃ z : 𝓞 L, (u : 𝓞 L) - z ^ l₂ ∈ q₂.asIdeal) →
  ∃ (A : Type) (_ : CommRing A) (η : LocalGlobalTorsion.RC L A) (ψ : Aˣ →* (Ol l)ˣ), Finite A ∧ (∀ a, ψ a ^ l₂ = 1) ∧
    (∀ w : Pl L, w ≠ q₂ → ∀ y : TameTaylorWilesSystems.Fv w, Valued.v y = 1 → ψ (η.loc w y) = 1) ∧
    (∃ y : TameTaylorWilesSystems.Fv q₂, Valued.v y = 1 ∧ ψ (η.loc q₂ y) ≠ 1)
end RayClassExistenceStatements
end WeightedShifting
end
end
section
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace CyclotomicUnramifiedProof
open scoped Classical
open NumberField
open AdelicSymplecticBasics (Pl)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
theorem ovW (L : Fld) [NumberField L] (P : Ideal Zb) (hP : P.IsMaximal) : ∃ w : Pl L, TameTaylorWilesSystems.Ov w P := by
  obtain ⟨w, hw⟩ := SimpleTraceFormula.Aux.under_place L P hP
  exact ⟨w, hP, hw⟩
theorem thB (hC : LocalGlobalTorsion.T.RayClassGaloisCharacters) (hR : RayClassExistenceStatements.RayEx) : CyclotomicUnramifiedStatement.ThB := by
  intro L _ _ l _ M S N₀ c hM hc
  obtain ⟨l₂, q₂, A, _, η, ψ, hA, hl, hN, hne, hS, hcS, hcq, hψ, hun, ⟨y, hy1, hy⟩, hI⟩ := hR L l M S N₀ hM
  obtain ⟨Θ, hH, ⟨N, hNf, hNc⟩, hloc⟩ := hC L A η hA
  obtain ⟨Q₂, hQ⟩ := TameTaylorWilesSystems.A2.exists_prime_over_place₂ (K := L) q₂
  have hrc := TameTaylorWilesSystems.T.rc L q₂ Q₂ hQ
  have h1 : Θ 1 = 1 := by
    have e := hH 1 (one_mem _) 1 (one_mem _)
    rw [mul_one] at e
    have e2 := congrArg (fun z => (Θ 1)⁻¹ * z) e
    simpa using e2.symm
  refine ⟨l₂, q₂, Q₂, fun g => ψ (Θ g), hl, hN, hne, hS, hcS, hcq, hQ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g hg h hh
    simp only [hH g hg h hh, map_mul]
  · intro g _
    exact hψ _
  · refine ⟨N, hNf, fun g hg => ?_⟩
    have e := hNc 1 (one_mem _) g hg.1 hg.2
    simp only [one_mul] at e
    simp only [e, h1, map_one]
  · intro P hP hs g hg
    obtain ⟨w, hw⟩ := ovW L P hP
    have hwq : w ≠ q₂ := by
      rintro rfl
      exact hs (TameTaylorWilesSystems.UnitaryFormTowers.same_place_of_liesOver hQ hw)
    have hv := (TameTaylorWilesSystems.T.rc L w P hw).1 g hg
    have hne0 : TameTaylorWilesSystems.rc w P g ≠ 0 := fun e => by rw [e] at hv; simp at hv
    have hgl : g ∈ AutomorphyLiftingStatement.loc L P := ⟨Ideal.inertia_le_stabilizer P hg.1, hg.2⟩
    show ψ (Θ g) = 1
    rw [hloc w P g hw hgl hne0]
    exact hun w hwq _ hv
  · have hy0 : y ≠ 0 := fun e => by rw [e] at hy1; simp at hy1
    obtain ⟨g, hgl, hgr, hgi, -⟩ := hrc.2.1 (Units.mk0 y hy0)
    rw [Units.val_mk0] at hgr
    refine ⟨g, ⟨hgi hy1, hgl.2⟩, ?_⟩
    show ψ (Θ g) ≠ 1
    rw [hloc q₂ Q₂ g hQ hgl (by rw [hgr]; exact hy0), hgr]
    exact hy
  · exact inf_le_left.trans (hI Q₂ (Or.inl hQ))
  · rw [CyclotomicUnramifiedStatement.complexConj_inv_eq_self c hc]
    exact inf_le_left.trans (hI _ (Or.inr (LocalGlobalTorsion.T.HeckeDataPlaces.liesOver_conjugatePlace hQ (CyclotomicUnramifiedStatement.complexConj_induces_cmConj L c hc))))
  · exact CyclotomicUnramifiedStatement.not_same L c hc q₂ Q₂ hcq hQ
  · rw [CyclotomicUnramifiedStatement.complexConj_inv_eq_self c hc]
    exact CyclotomicUnramifiedStatement.not_same L c hc q₂ Q₂ hcq hQ
end CyclotomicUnramifiedProof
end WeightedShifting
end
end
section
noncomputable section
namespace WeightedShifting
namespace PlaceUnderConjugate
open NumberField CharactersWithLocalConditions
open scoped Pointwise

def plU (L : Fld) [NumberField L] (P : Ideal Zb) [P.IsMaximal] : IsDedekindDomain.HeightOneSpectrum (𝓞 L) :=
  ⟨P.under (𝓞 L), inferInstance, under_ne_bot L P⟩

theorem placeUnder_asIdeal (L : Fld) [NumberField L] (P : Ideal Zb) [P.IsMaximal] :
    (plU L P).asIdeal = P.under (𝓞 L) := rfl

theorem conjPlace_ne_of_decomposition_le (L : Fld) [NumberField L] [IsCMField L] (P : Ideal Zb) [P.IsMaximal] (hD : Dec P ≤ Gal L) :
    UnitaryLift.cP (plU L P) ≠ plU L P := by
  obtain ⟨c, hcE, hck⟩ := AutomorphicTensorProduct.exists_cc L
  have hne : P.under (𝓞 L) ≠ (c⁻¹ • P).under (𝓞 L) := fun h => by
    have : (c⁻¹ • P).IsPrime := Ideal.map_isPrime_of_equiv (MulSemiringAction.toRingEquiv G Zb c⁻¹)
    obtain ⟨g, hg, e2⟩ := CharactersWithLocalConditions.trans_primes L P (c⁻¹ • P) h
    have hd : g⁻¹ * c⁻¹ ∈ Dec P := by rw [CharactersWithLocalConditions.mem_Dec, mul_smul, e2, inv_smul_smul]
    have : c⁻¹ ∈ Gal L := by
      have := mul_mem hg (hD hd)
      rwa [mul_inv_cancel_left] at this
    exact hcE (by simpa using inv_mem this)
  intro e
  apply hne
  have key : (c⁻¹ • P).under (𝓞 L) = (UnitaryLift.cP (plU L P)).asIdeal := by
    ext x
    have ex : c • algebraMap (𝓞 L) Zb x = algebraMap (𝓞 L) Zb (IsCMField.ringOfIntegersComplexConj L x) :=
      RingOfIntegers.ext (by
        change c ((x : L) : Qb) = (((IsCMField.ringOfIntegersComplexConj L x : 𝓞 L) : L) : Qb)
        rw [hck, IsCMField.coe_ringOfIntegersComplexConj])
    rw [UnitaryLift.cP, UnitarySimilitudeShimura.E.mem_cPl, placeUnder_asIdeal, Ideal.mem_comap, Ideal.mem_comap,
      Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv, ex]
  rw [key, e, placeUnder_asIdeal]

end PlaceUnderConjugate
end WeightedShifting
end
end
section
noncomputable section
namespace WeightedShifting
open NumberField CharactersWithLocalConditions
open AutomorphyLiftingStatement (Off cyc)

theorem place_existence_holds : RayClassExistenceStatements.AuxiliaryPrimeAndPlaceExist := by
  intro L _ _ l _ M S N₀ fdM
  obtain ⟨l₂, hl₂, hN₀, hl, hh⟩ :=
    PowerResidueAuxPrime.exists_l2 N₀ l (Fintype.card (ClassGroup (𝓞 L))) Fintype.card_pos
  obtain ⟨U, hU⟩ := (Monoid.FG.fg_top : (⊤ : Submonoid (𝓞 L)ˣ).FG)
  obtain ⟨BM, hBM⟩ := SolubleTowers.FrobeniusMatching.unram M fdM
  let B : Finset ℕ := BM ∪ {l, l₂} ∪ S.biUnion (fun w => (Ideal.absNorm w.asIdeal).primeFactors)
  have hl₂0 : 0 < l₂ := hl₂.pos
  have := UnitRootsFiniteSet.finiteDimensional_kum L U hl₂0
  let K : Fld := L ⊔ UnitRootsFiniteSet.unitRootKummerField L U l₂
  have fdK : FiniteDimensional ℚ K := inferInstance
  obtain ⟨P, hPm, hOff, hDec, -, -⟩ := TotallyRealModularity.chebotarevDegreeOne_holds K K le_rfl fdK 1 (one_mem _) B
  have := hPm
  have hDL : Dec P ≤ Gal L := hDec.trans (Gal_anti le_sup_left)
  have hDk : Dec P ≤ Gal (UnitRootsFiniteSet.unitRootKummerField L U l₂) := hDec.trans (Gal_anti le_sup_right)
  obtain ⟨φ, hφ⟩ := CharactersWithLocalConditions.exists_frob L P
  have hφD : φ ∈ Dec P := BaseChangeAndInduction.Ch.frob_dec hφ
  have fix : ∀ z ∈ UnitRootsFiniteSet.unitRootSet L U l₂, φ z = z := fun z hz =>
    mem_Gal.1 (hDk hφD) z (UnitRootsFiniteSet.mem_kum_of_mem_unitRootSet L U l₂ hz)
  have : Finite (𝓞 L ⧸ P.under (𝓞 L)) := Ideal.finiteQuotientOfFreeOfNeBot _ (under_ne_bot L P)
  have hQ0 : 0 < Nat.card (𝓞 L ⧸ P.under (𝓞 L)) := Nat.card_pos
  have hl₂P : (l₂ : Zb) ∉ P := hOff l₂ (by simp [B]) hl₂
  have hlP : (l : Zb) ∉ P := hOff l (by simp [B]) (Fact.out)
  have hNZ : NeZero (l₂ : Qb) := ⟨by exact_mod_cast hl₂.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic l₂ Qb)
    (Polynomial.degree_cyclotomic_pos l₂ Qb hl₂0).ne'
  have hprim : IsPrimitiveRoot ζ l₂ := Polynomial.isRoot_cyclotomic_iff.1 hζ
  have hζ1 : ζ ^ l₂ = 1 := hprim.pow_eq_one
  have e1 : φ ζ = ζ ^ Nat.card (𝓞 L ⧸ P.under (𝓞 L)) := TotallyRealModularity.CyclotomicInertiaAction.apply_rootOfUnity_eq_pow₂ hl₂P hφ.2 hζ1
  have e2 : φ ζ = ζ := fix ζ (Or.inl hζ1)
  have hdvd : l₂ ∣ Nat.card (𝓞 L ⧸ P.under (𝓞 L)) - 1 :=
    PowerResidueAuxPrime.dvd_of_fix hprim hl₂0 hQ0 (e1.symm.trans e2)
  have hgen : ∀ u ∈ U, ∃ z : 𝓞 L, (u : 𝓞 L) - z ^ l₂ ∈ P.under (𝓞 L) := by
    intro u hu
    let uZ : Zb := algebraMap (𝓞 L) Zb u
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (uZ : Qb) hl₂0
    have hαi : IsIntegral ℤ α := IsIntegral.of_pow hl₂0 (hα ▸ RingOfIntegers.isIntegral_coe uZ)
    let y : Zb := ⟨α, hαi⟩
    have hy : y ^ l₂ = uZ := RingOfIntegers.ext (by push_cast; exact hα)
    have hfy : φ • y = y := RingOfIntegers.ext (fix α (Or.inr ⟨u, hu, hα⟩))
    have h1 : y - y ^ Nat.card (𝓞 L ⧸ P.under (𝓞 L)) ∈ P := by simpa [hfy] using hφ.2 y
    have huZ : IsUnit uZ := u.isUnit.map _
    have hyP : y ∉ P := fun h => (Ideal.IsPrime.ne_top inferInstance)
      (Ideal.eq_top_of_isUnit_mem _ (hy ▸ P.pow_mem_of_mem h l₂ hl₂0) huZ)
    have h2 : y * (y ^ (Nat.card (𝓞 L ⧸ P.under (𝓞 L)) - 1) - 1) ∈ P := by
      have : y * (y ^ (Nat.card (𝓞 L ⧸ P.under (𝓞 L)) - 1) - 1) =
          -(y - y ^ Nat.card (𝓞 L ⧸ P.under (𝓞 L))) := by
        rw [mul_sub, ← pow_succ', Nat.sub_add_cancel hQ0]; ring
      rw [this]; exact P.neg_mem h1
    have h3 := ((inferInstance : P.IsPrime).mem_or_mem h2).resolve_left hyP
    refine PowerResidueAuxPrime.res_root (P.under (𝓞 L)) hdvd (fun h => (Ideal.IsPrime.ne_top inferInstance)
      (Ideal.eq_top_of_isUnit_mem _ h u.isUnit)) ?_
    rw [Ideal.under, Ideal.mem_comap, map_sub, map_pow, map_one]
    change uZ ^ ((Nat.card (𝓞 L ⧸ P.under (𝓞 L)) - 1) / l₂) - 1 ∈ P
    rw [← hy, ← pow_mul, Nat.mul_div_cancel' hdvd]
    exact h3
  have hunits := UnitRootsFiniteSet.all_units L (P.under (𝓞 L)) l₂ U hU hgen
  have bad : ∀ w ∈ S, ∀ I : Ideal (𝓞 L), I = P.under (𝓞 L) → (Ideal.absNorm w.asIdeal : 𝓞 L) ∈ I → False := by
    intro w hw I hI h
    subst hI
    have h0 : Ideal.absNorm w.asIdeal ≠ 0 := fun e => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 e)
    obtain ⟨p, hp, hpP⟩ := UnitRootsFiniteSet.prime_factor_mem P _ h0 ((nat_mem_under L P _).1 h)
    exact hOff p (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨w, hw, hp⟩))
      (Nat.prime_of_mem_primeFactors hp) hpP
  have hnat : ∀ (w : IsDedekindDomain.HeightOneSpectrum (𝓞 L)), w = PlaceUnderConjugate.plU L P ∨ w = UnitaryLift.cP (PlaceUnderConjugate.plU L P) →
      ∀ n : ℕ, (n : 𝓞 L) ∈ w.asIdeal ↔ (n : Zb) ∈ P := by
    rintro w (rfl | rfl) n
    · exact nat_mem_under L P n
    · rw [UnitaryLift.cP, UnitarySimilitudeShimura.E.nat_mem_cPl]; exact nat_mem_under L P n
  refine ⟨l₂, PlaceUnderConjugate.plU L P, hl₂, hN₀, hl, hh, ?_, hunits, ?_, ?_, PlaceUnderConjugate.conjPlace_ne_of_decomposition_le L P hDL, ?_⟩
  · rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]; exact hdvd
  · intro hq
    exact bad _ hq _ rfl (Ideal.absNorm_mem _)
  · intro hq
    exact bad _ hq _ rfl ((hnat _ (Or.inl rfl) _).2 ((hnat _ (Or.inr rfl) _).1 (Ideal.absNorm_mem _)))
  · intro P' hP'
    have hm : P'.IsMaximal := hP'.elim (·.1) (·.1)
    have hOff' : Off B P' := by
      intro p hp hpr hpP'
      have hw : (p : 𝓞 L) ∈ P'.under (𝓞 L) := (nat_mem_under L P' p).2 hpP'
      rcases hP' with ⟨-, e⟩ | ⟨-, e⟩
      · rw [e] at hw; exact hOff p hp hpr ((hnat _ (Or.inl rfl) p).1 hw)
      · rw [e] at hw; exact hOff p hp hpr ((hnat _ (Or.inr rfl) p).1 hw)
    refine le_inf (hBM P' hm fun p hp => hOff' p (Finset.mem_union_left _ (Finset.mem_union_left _ hp)))
      (le_iInf fun n => TotallyRealModularity.CyclotomicInertiaAction.inertia_le_gal_cyclotomic₂ ?_)
    push_cast
    exact fun h => hOff' l (by simp [B]) Fact.out (hm.isPrime.mem_of_pow_mem n h)

end WeightedShifting
end
end

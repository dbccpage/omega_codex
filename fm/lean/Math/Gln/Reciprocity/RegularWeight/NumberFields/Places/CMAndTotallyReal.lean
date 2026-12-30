import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.PotentiallyUnramified
import Gln.Functoriality.SmallRank.GaloisRepresentations.GlobalLifts.Adequacy
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.FrobeniusSquareRoots
import Gln.Functoriality.SmallRank.EllipticCurves.HasseWeil.ReductionType
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.InertTraceZeroPlace
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.LocalGlobalCompatibility
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.NegativeDegreeTraces
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.ReciprocityStatements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Automorphy.PatchingRepresentations
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.PrimitiveTraces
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

theorem exists_isComplexConjugation : ∃ c, St.IsComplexConjugationElement c := by
  obtain ⟨φ, c, h⟩ := EllipticTateModule.InertPlaceTraceZero.ex_cc
  exact ⟨c, φ, h⟩

theorem cc_cm {K : Fld} [NumberField K] [IsCMField K] {c : G} (hc : St.IsComplexConjugationElement c) (x : K) :
    c (x : Qb) = ((IsCMField.complexConj K x : K) : Qb) := by
  obtain ⟨φ, hφ⟩ := hc
  apply φ.injective
  rw [hφ]
  have := NumberField.IsCMField.complexEmbedding_complexConj K (φ.comp (algebraMap K Qb)) x
  simp only [RingHom.comp_apply, IntermediateField.algebraMap_apply] at this
  exact this.symm

theorem cc_stab {k : Fld} [NumberField k] (hk : St.IsTotallyRealOrCM k) {c : G} (hc : St.IsComplexConjugationElement c) :
    ∀ x ∈ k, c x ∈ k ∧ c⁻¹ x ∈ k := by
  intro x hx
  rcases hk with tr | cm
  · have m : c ∈ Gal k := TotallyRealModularity.SLTwoPerfect.cc_mem ⟨inferInstance, tr⟩ hc
    have m' : c⁻¹ ∈ Gal k := inv_mem m
    rw [mem_Gal.1 m x hx, mem_Gal.1 m' x hx]
    exact ⟨hx, hx⟩
  · refine ⟨?_, ?_⟩
    · rw [show x = ((⟨x, hx⟩ : k) : Qb) from rfl, cc_cm hc]
      exact SetLike.coe_mem _
    · set y : k := IsCMField.complexConj k ⟨x, hx⟩
      have e : c (y : Qb) = x := by
        rw [cc_cm hc, NumberField.IsCMField.complexConj_apply_apply]
      have : c⁻¹ x = (y : Qb) := by
        rw [← e]; simp
      rw [this]; exact SetLike.coe_mem _

theorem conj_gal {k : Fld} (hs : ∀ x ∈ k, c x ∈ k ∧ c⁻¹ x ∈ k) {h : G} (hh : h ∈ Gal k) :
    c⁻¹ * h * c ∈ Gal k ∧ c * h * c⁻¹ ∈ Gal k := by
  refine ⟨mem_Gal.2 fun x hx => ?_, mem_Gal.2 fun x hx => ?_⟩
  · simp only [AlgEquiv.mul_apply]
    rw [mem_Gal.1 hh _ (hs x hx).1]; simp
  · simp only [AlgEquiv.mul_apply]
    rw [mem_Gal.1 hh _ (hs x hx).2]; simp

theorem conjFld {k : Fld} [NumberField k] (hk : St.IsTotallyRealOrCM k) {c : G} (hc : St.IsComplexConjugationElement c) {N : Fld}
    (fN : FiniteDimensional ℚ N) (gN : GalOver k N) :
    ∃ N' : Fld, FiniteDimensional ℚ N' ∧ GalOver k N' ∧ ∀ h, h ∈ Gal N' ↔ c * h * c⁻¹ ∈ Gal N := by
  have hs := cc_stab hk hc
  let f : Qb →ₐ[ℚ] Qb := ((c⁻¹ : G) : Qb →ₐ[ℚ] Qb)
  have key : ∀ h : G, h ∈ Gal (N.map f) ↔ c * h * c⁻¹ ∈ Gal N := by
    intro h
    constructor
    · intro H
      refine mem_Gal.2 fun x hx => ?_
      have := mem_Gal.1 H (f x) ((IntermediateField.mem_map _).2 ⟨x, hx, rfl⟩)
      simp only [AlgEquiv.mul_apply]
      simp only [f, AlgEquiv.coe_toAlgHom] at this
      rw [this]; simp
    · intro H
      refine mem_Gal.2 fun y hy => ?_
      obtain ⟨x, hx, rfl⟩ := (IntermediateField.mem_map _).1 hy
      have := mem_Gal.1 H x hx
      simp only [AlgEquiv.mul_apply] at this
      simp only [f, AlgEquiv.coe_toAlgHom]
      have e := congrArg (fun z => c⁻¹ z) this
      simpa using e
  refine ⟨N.map f, ?_, ⟨?_, ?_⟩, key⟩
  · exact (IntermediateField.equivMap N f).toLinearEquiv.finiteDimensional
  · intro x hx
    refine (IntermediateField.mem_map _).2 ⟨c x, gN.1 (hs x hx).1, ?_⟩
    simp [f]
  · intro s hs' h hh
    rw [key] at hh ⊢
    have e : c * (s * h * s⁻¹) * c⁻¹ = (c * s * c⁻¹) * (c * h * c⁻¹) * (c * s * c⁻¹)⁻¹ := by group
    rw [e]
    exact gN.2 _ (conj_gal hs hs').2 _ hh

theorem mem_sup' {A B : Fld} {s : G} (h : s ∈ Gal (A ⊔ B)) : s ∈ Gal A ∧ s ∈ Gal B := by
  rw [CharactersWithLocalConditions.Gal_sup] at h; exact h

theorem unramifyingFieldExists_of_fldCM (fc : AutomorphyLifting.TrivialMonodromyCompatibility.ExistsCMFieldWithFrobenius) (fa : TotallyRealModularity.TotallyRealFieldWithFrobeniusPower) (uf : AutomorphyLifting.TrivialMonodromyCompatibility.TrivialMonodromyPotentiallyUnramified) : UnramifyingFieldExists := by
  intro m π P hP hk hN hc g hg hd
  obtain ⟨_, tk⟩ := hk
  have hgi : g⁻¹ ∈ (π.pt P hP).W := inv_mem hg
  have hdeg : deg π.k P g⁻¹ = -deg π.k P g := deg_inv hg
  set d : ℕ := (deg π.k P g⁻¹).toNat with hd0
  have hdi : deg (π.pt P hP).k (π.pt P hP).P g⁻¹ = (d : ℤ) := by
    show deg π.k P g⁻¹ = _
    omega
  have dpos : 0 < d := by omega
  obtain ⟨gk, gc, -⟩ := TotallyRealModularity.TateModuleCompatibility.pos_deg hgi hdi
  obtain ⟨N1, f1, g1, h1⟩ := uf (π.pt P hP) (π.normalizedTwistParameter P hP) hN
  obtain ⟨c0, hc0⟩ := exists_isComplexConjugation
  have hm0 : (c0 • P).IsMaximal := AutomorphicRepresentationsGL.max_smul c0 hP
  obtain ⟨N2, f2, g2, h2⟩ := uf (π.pt (c0 • P) hm0) (π.normalizedTwistParameter (c0 • P) hm0) (hc c0 hc0 hm0)
  obtain ⟨N2', f2', g2', e2'⟩ := conjFld tk hc0 f2 g2
  have gN : GalOver π.k ((N1 ⊔ N2' : Fld)) := EllipticTateModule.SolubleExtensionBadPlaces.galOver_sup g1 g2'
  have fN : FiniteDimensional ℚ ((N1 ⊔ N2' : Fld)) := by infer_instance
  obtain ⟨K, nK, trK, hkK, frK, iK⟩ : ∃ (K : Fld) (_ : NumberField K), St.IsTotallyRealOrCM K ∧ π.k ≤ K ∧ IsFrob K P g⁻¹ ∧
      Ine P ⊓ Gal K ≤ Gal (N1 ⊔ N2') := by
    rcases tk with tr | cm
    · obtain ⟨K, hkK, fK, trK, frK, -, iK⟩ := fa π.k P g⁻¹ (N1 ⊔ N2') d hP gk gc fN gN dpos
      exact ⟨K, { to_finiteDimensional := fK }, Or.inl trK, hkK, frK, iK⟩
    · obtain ⟨K, nK, hkK, cmK, frK, iK⟩ := fc π.k P g⁻¹ (N1 ⊔ N2') d hP gk gc fN gN dpos
      exact ⟨K, nK, Or.inr cmK, hkK, frK, iK⟩
  refine ⟨K, nK, trK, hkK, ?_, h1 (ptP K inferInstance P hP) rfl hkK ?_, c0, hc0, hm0,
    h2 (ptP K inferInstance (c0 • P) hm0) rfl hkK ?_⟩
  · have h1 : g⁻¹ ∈ (ptP K inferInstance P hP).W := Subgroup.subset_closure frK
    simpa using inv_mem h1
  · intro s hs
    exact (mem_sup' (iK hs)).1
  · rintro s ⟨hs1, hs2⟩
    have a1 : c0⁻¹ * s * c0 ∈ Ine P := DworkFamily.R.Z.conj_mem_inertia_of_mem_smul hs1
    have a2 : c0⁻¹ * s * c0 ∈ Gal K := (conj_gal (cc_stab trK hc0) hs2).1
    have a3 := (mem_sup' (iK ⟨a1, a2⟩)).2
    have a4 := (e2' _).1 a3
    simpa [mul_assoc] using a4

end ComplexConjugationOnCM
end RegularReciprocity
end
end
section
open scoped NumberField Classical Pointwise
open NumberField
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open AdelicSymplecticBasics (Pl)
open UnitaryLift (cP)
noncomputable section
namespace RegularReciprocity.RestrictedParameterSupport

theorem cuspidalSupport_resP (x y : Pt) (s : G) (φ : Par x) :
    SymmetricPowerDeduction.Loc.sup (AutomorphicRepresentationsGL.resP x y s φ) = AutomorphicRepresentationsGL.resP x y s (SymmetricPowerDeduction.Loc.sup φ) := by
  simp only [SymmetricPowerDeduction.Loc.sup, AutomorphicRepresentationsGL.resP, Multiset.bind_assoc, Multiset.bind_map]
  refine Multiset.bind_congr fun a _ => ?_
  obtain ⟨⟨b, n⟩, t⟩ := a
  simp only [WeilDeligneTheory.restrictIndecomposable, locOf, Multiset.map_map, Function.comp_def, Multiset.bind_map]
  simp_rw [← Multiset.bind_singleton]
  exact Multiset.bind_bind _ _

theorem noMonodromy_cuspidalSupport {x : Pt} (φ : Par x) : AutomorphyLifting.TrivialMonodromyCompatibility.NoN (SymmetricPowerDeduction.Loc.sup φ) := by
  intro e he
  simp only [SymmetricPowerDeduction.Loc.sup, Multiset.mem_bind, Multiset.mem_map] at he
  obtain ⟨a, -, j, -, rfl⟩ := he
  rfl

def AuxiliaryFieldAtPrime : Prop := ∀ (l m : ℕ) [Fact l.Prime] (k : Fld) [NumberField k], St.IsTotallyRealOrCM k → ∀ (P : Ideal Zb) (hP : P.IsMaximal)
  (g : G) (N : Fld) (d : ℕ) (T : Set (Pl k)), T.Finite → g ∈ Gal k → (∀ x : Zb, g • x - x ^ (GaloisComparison.qq k P ^ d) ∈ P) →
  FiniteDimensional ℚ N → GalOver k N → 0 < d → (l : Zb) ∉ P →
  ∃ (K : Fld) (_ : NumberField K) (_ : IsCMField K) (E₀ : Fld) (hkK : k ≤ K), IsFrob K P g ∧ Ine P ⊓ Gal K ≤ Gal N ∧
    UnitarySimilitudeShimura.Base K E₀ ∧ (∀ n, 0 < n → n ≤ m → UnitaryTraceFormula.IsLargeCMField K (2 * n)) ∧ UnitarySimilitudeShimura.SplitE E₀ (plK K P hP) ∧
    ∀ u : Pl K, (u ∈ UnitaryTraceFormula.ovP K l ∨ AutomorphicTensorProduct.und hkK u ∈ T) → cP u ≠ u

def UnramifiedSupportConjugate : Prop := ∀ (m : ℕ) (π : AutomorphicRepresentationsGL.FC m) (P : Ideal Zb) (hP : P.IsMaximal) (K : Fld) [NumberField K] (_ : π.k ≤ K)
  (h : G), h ∈ Gal K → ∀ hP' : (h • P).IsMaximal,
  SymmetricPowerDeduction.Loc.Unr (SymmetricPowerDeduction.Loc.sup (AutomorphicRepresentationsGL.resP (π.pt P hP) (ptK K P hP) 1 (π.normalizedTwistParameter P hP))) →
  SymmetricPowerDeduction.Loc.Unr (SymmetricPowerDeduction.Loc.sup (AutomorphicRepresentationsGL.resP (π.pt (h • P) hP') (ptK K (h • P) hP') 1 (π.normalizedTwistParameter (h • P) hP')))

theorem frobeniusCMFieldExists_of_auxiliaryField (hG : BaseChangeAndInduction.Glob) (hL : UnitaryTraceFormula.PlaceSplittingProperties) (fx : AuxiliaryFieldAtPrime) (uf : AutomorphyLifting.TrivialMonodromyCompatibility.TrivialMonodromyPotentiallyUnramified) (uc : UnramifiedSupportConjugate) : FrobeniusCMFieldExists := by
  intro l m _ π P hP hm hk hl g hg hd
  obtain ⟨_, tk⟩ := hk
  have hgi : g⁻¹ ∈ (π.pt P hP).W := inv_mem hg
  have hdeg : deg π.k P g⁻¹ = -deg π.k P g := deg_inv hg
  set d : ℕ := (deg π.k P g⁻¹).toNat with hd0
  have hdi : deg (π.pt P hP).k (π.pt P hP).P g⁻¹ = (d : ℤ) := by
    show deg π.k P g⁻¹ = _
    omega
  have dpos : 0 < d := by omega
  obtain ⟨gk, gc, -⟩ := TotallyRealModularity.TateModuleCompatibility.pos_deg hgi hdi
  obtain ⟨N1, f1, g1, h1⟩ := uf (π.pt P hP) (SymmetricPowerDeduction.Loc.sup (π.normalizedTwistParameter P hP)) (noMonodromy_cuspidalSupport _)
  obtain ⟨c0, hc0⟩ := ComplexConjugationOnCM.exists_isComplexConjugation
  have hm0 : (c0 • P).IsMaximal := AutomorphicRepresentationsGL.max_smul c0 hP
  obtain ⟨N2, f2, g2, h2⟩ := uf (π.pt (c0 • P) hm0) (SymmetricPowerDeduction.Loc.sup (π.normalizedTwistParameter (c0 • P) hm0)) (noMonodromy_cuspidalSupport _)
  obtain ⟨N2', f2', g2', e2'⟩ := ComplexConjugationOnCM.conjFld tk hc0 f2 g2
  have gN : GalOver π.k ((N1 ⊔ N2' : Fld)) := EllipticTateModule.SolubleExtensionBadPlaces.galOver_sup g1 g2'
  have fN : FiniteDimensional ℚ ((N1 ⊔ N2' : Fld)) := by infer_instance
  have hT : {v : Pl π.k | ¬ (π.π.loc v).Sph}.Finite := RegularAlgebraicPatching.finN hG hL hm π.π
  obtain ⟨K, nK, cK, E₀, hkK, frK, iK, hB, hBs, hsp, hcp⟩ :=
    fx l m π.k tk P hP g⁻¹ (N1 ⊔ N2') d _ hT gk gc fN gN dpos hl
  have trK : St.IsTotallyRealOrCM K := Or.inr cK
  have u1 : SymmetricPowerDeduction.Loc.Unr (SymmetricPowerDeduction.Loc.sup (AutomorphicRepresentationsGL.resP (π.pt P hP) (ptK K P hP) 1 (π.normalizedTwistParameter P hP))) := by
    rw [cuspidalSupport_resP]
    exact h1 (ptK K P hP) rfl hkK fun s hs => (ComplexConjugationOnCM.mem_sup' (iK hs)).1
  have u0 : SymmetricPowerDeduction.Loc.Unr (SymmetricPowerDeduction.Loc.sup (AutomorphicRepresentationsGL.resP (π.pt (c0 • P) hm0) (ptK K (c0 • P) hm0) 1 (π.normalizedTwistParameter (c0 • P) hm0))) := by
    rw [cuspidalSupport_resP]
    refine h2 (ptK K (c0 • P) hm0) rfl hkK ?_
    rintro s ⟨hs1, hs2⟩
    have a1 : c0⁻¹ * s * c0 ∈ Ine P := DworkFamily.R.Z.conj_mem_inertia_of_mem_smul hs1
    have a2 : c0⁻¹ * s * c0 ∈ Gal K := (ComplexConjugationOnCM.conj_gal (ComplexConjugationOnCM.cc_stab trK hc0) hs2).1
    have a3 := (ComplexConjugationOnCM.mem_sup' (iK ⟨a1, a2⟩)).2
    have a4 := (e2' _).1 a3
    simpa [mul_assoc] using a4
  refine ⟨K, nK, cK, E₀, hkK, frK, hB, hBs, hsp, ?_, fun u hu => hcp u ?_, u1, fun c hc hmc => ?_⟩
  · intro h
    apply hl
    have h3 : algebraMap (𝓞 K) Zb (l : 𝓞 K) ∈ P := h
    rwa [map_natCast] at h3
  · rcases hu with h | h
    · exact Or.inl h
    · exact Or.inr h
  · have hh : c * c0⁻¹ ∈ Gal K := mem_Gal.2 fun x hx => by
      set y : K := IsCMField.complexConj K ⟨x, hx⟩
      have e0 : c0 (y : Qb) = x := by
        rw [ComplexConjugationOnCM.cc_cm hc0, NumberField.IsCMField.complexConj_apply_apply]
      have e1 : c (y : Qb) = x := by
        rw [ComplexConjugationOnCM.cc_cm hc, NumberField.IsCMField.complexConj_apply_apply]
      have e2 : c0⁻¹ x = (y : Qb) := by
        rw [← e0]; simp
      simp only [AlgEquiv.mul_apply, e2, e1]
    have hm' : ((c * c0⁻¹) • (c0 • P)).IsMaximal := AutomorphicRepresentationsGL.max_smul _ hm0
    have key := uc m π (c0 • P) hm0 K hkK (c * c0⁻¹) hh hm' u0
    have e : (c * c0⁻¹) • (c0 • P) = c • P := by
      rw [mul_smul, inv_smul_smul]
    have tr : ∀ (Q : Ideal Zb) (hQ : Q.IsMaximal), Q = c • P →
        SymmetricPowerDeduction.Loc.Unr (SymmetricPowerDeduction.Loc.sup (AutomorphicRepresentationsGL.resP (π.pt Q hQ) (ptK K Q hQ) 1 (π.normalizedTwistParameter Q hQ))) →
        SymmetricPowerDeduction.Loc.Unr (SymmetricPowerDeduction.Loc.sup (AutomorphicRepresentationsGL.resP (π.pt (c • P) hmc) (ptK K (c • P) hmc) 1 (π.normalizedTwistParameter (c • P) hmc))) := by
      rintro Q hQ rfl h
      exact h
    exact tr _ hm' e key

end RegularReciprocity.RestrictedParameterSupport
end
end
section
open scoped NumberField Classical Pointwise
open NumberField
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open AdelicSymplecticBasics (Pl)
open UnitaryLift (cP)
noncomputable section
namespace RegularReciprocity.RestrictedParameterSupport

def AuxiliaryFieldWithSplitPrimes : Prop := ∀ (k : Fld) [NumberField k], St.IsTotallyRealOrCM k → ∀ (P : Ideal Zb) (g : G) (N : Fld) (d M l : ℕ)
  (T : Set (Pl k)), P.IsMaximal → T.Finite → g ∈ Gal k → (∀ x : Zb, g • x - x ^ (GaloisComparison.qq k P ^ d) ∈ P) →
  FiniteDimensional ℚ N → GalOver k N → 0 < d → l.Prime → (l : Zb) ∉ P →
  ∃ (K : Fld) (_ : NumberField K) (_ : IsCMField K) (E₀ : Fld) (hkK : k ≤ K), IsFrob K P g ∧ Ine P ⊓ Gal K ≤ Gal N ∧
    UnitaryTraceFormula.Gd K E₀ M l ∧ (∃ (m : ℕ) (x : Qb), ¬ IsSquare m ∧ x ∈ K ∧ x ^ 2 = m) ∧ 2 * M + 8 ≤ Module.finrank ℚ K ∧
    Dec P ≤ Gal E₀ ∧ ∀ (u : Pl K) (v : UnitarySimilitudeShimura.Over K u), AutomorphicTensorProduct.und hkK u ∈ T → Dec v.P ≤ Gal E₀

theorem bs_of_le {E : Type} [Field E] [NumberField E] [IsCMField E] {N N' : ℕ} (h : UnitaryTraceFormula.IsLargeCMField E N) (hN : N' ≤ N) :
    UnitaryTraceFormula.IsLargeCMField E N' := by
  obtain ⟨⟨u, b⟩, c1, c2⟩ := h
  refine ⟨⟨u, fun w hw => le_trans ?_ (b w hw)⟩, le_trans ?_ c1, c2⟩
  · have : (N' : ℝ) ≤ N := by exact_mod_cast hN
    have h0 : (0 : ℝ) ≤ N' := by positivity
    nlinarith
  · have := Nat.div_le_div_right (c := 2) hN
    omega

theorem auxiliaryFieldAtPrime_of_splitPrimes (hL : UnitaryTraceFormula.PlaceSplittingProperties) (fg : AuxiliaryFieldWithSplitPrimes) : AuxiliaryFieldAtPrime := by
  intro l m _ k _ tk P hP g N d T hT gk gc fN gN dpos hl
  obtain ⟨K, nK, cK, E₀, hkK, frK, iK, hGd, hrq, hdeg, hDP, hDT⟩ :=
    fg k tk P g N d (2 * m) l T hP hT gk gc fN gN dpos (Fact.out) hl
  have hBl := hL.1 K E₀ (2 * m) l (Fact.out) hGd hrq hdeg
  have sp : ∀ (u : Pl K) (v : UnitarySimilitudeShimura.Over K u), Dec v.P ≤ Gal E₀ → cP u ≠ u := fun u v h =>
    (hL.2.1 K E₀ u v hGd.iq hGd.le).2 ((hL.2.1 K E₀ u v hGd.iq hGd.le).1 h)
  refine ⟨K, nK, cK, E₀, hkK, frK, iK, hBl.1, fun n _ hn => bs_of_le hBl.2.1 (by omega), ?_, ?_⟩
  · exact (hL.2.1 K E₀ (plK K P hP) ⟨P, hP, rfl⟩ hGd.iq hGd.le).1 hDP
  · rintro u (hu | hu)
    · exact hBl.2.2 u hu
    · obtain ⟨v⟩ := (hL.2.2.1 K).2.2.1 u
      exact sp u v (hDT u v hu)

end RegularReciprocity.RestrictedParameterSupport
end
end
section
open scoped NumberField Classical Pointwise
open NumberField
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open AdelicSymplecticBasics (Pl)
noncomputable section
namespace RegularReciprocity.RestrictedParameterSupport

def ParSmul : Prop := ∀ (m : ℕ) (π : AutomorphicRepresentationsGL.FC m) (Q : Ideal Zb) (hQ : Q.IsMaximal) (h : G), h ∈ Gal π.k →
  ∀ hQ' : (h • Q).IsMaximal, π.normalizedTwistParameter (h • Q) hQ' = AutomorphicRepresentationsGL.resP (π.pt Q hQ) (π.pt (h • Q) hQ') h (π.normalizedTwistParameter Q hQ)

def ResComp : Prop := ∀ (x x' y y' : Pt) (h : G), Ov x x' h → Ov y y' h → Ov x y 1 → Ov x' y' 1 → ∀ φ : Par x,
  AutomorphicRepresentationsGL.resP x' y' 1 (AutomorphicRepresentationsGL.resP x x' h φ) = AutomorphicRepresentationsGL.resP y y' h (AutomorphicRepresentationsGL.resP x y 1 φ)

theorem unr_tr (hW : T.Weil) {y y' : Pt} {h : G} (o : Ov y y' h) (hk : y.k = y'.k) {ψ : Par y} (u : SymmetricPowerDeduction.Loc.Unr ψ) :
    SymmetricPowerDeduction.Loc.Unr (AutomorphicRepresentationsGL.resP y y' h ψ) := by
  intro e he
  simp only [AutomorphicRepresentationsGL.resP, Multiset.mem_bind] at he
  obtain ⟨a, ha, he⟩ := he
  obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 he
  obtain ⟨c0, e0, u0, -⟩ := restrictIndecomposable_unramified hW (f := 1) o (fun g _ => by rw [hk]; simp) a.1 (u a ha)
  rw [e0] at hc
  have hc' : c = c0 := Multiset.mem_singleton.1 hc
  subst hc'
  exact u0

theorem resC_comp {H H' : Subgroup G} {s s' : G} (h : ∀ g ∈ H, s⁻¹ * g * s ∈ H') (f : G → ℂ) :
    restrictConjCharacter H s (restrictConjCharacter H' s' f) = restrictConjCharacter H (s * s') f := funext fun g => by
  by_cases hg : g ∈ H
  · rw [restrictConjCharacter_of_mem hg, restrictConjCharacter_of_mem hg, restrictConjCharacter_of_mem (h g hg)]
    simp only [mul_inv_rev, mul_assoc]
  · rw [restrictConjCharacter_of_not_mem hg, restrictConjCharacter_of_not_mem hg]

theorem resComp_of (hW : T.Weil) : ResComp := by
  intro x x' y y' h o1 o2 o3 o4 φ
  change restrictParameter₂ x' y' 1 (restrictParameter₂ x x' h φ) = restrictParameter₂ y y' h (restrictParameter₂ x y 1 φ)
  refine Z_inj hW y' (funext fun t => funext fun g => ?_)
  have e1 : Z x' (restrictParameter₂ x x' h φ) t = restrictConjCharacter x'.W h (Z x φ t) := funext (Z_res hW o1 φ t)
  have e3 : Z y (restrictParameter₂ x y 1 φ) t = restrictConjCharacter y.W 1 (Z x φ t) := funext (Z_res hW o3 φ t)
  have i4 : ∀ g ∈ y'.W, (1 : G)⁻¹ * g * 1 ∈ x'.W := fun g hg => (o4.memW hW).1 (o4.leW hW hg)
  have i2 : ∀ g ∈ y'.W, h⁻¹ * g * h ∈ y.W := fun g hg => (o2.memW hW).1 (o2.leW hW hg)
  rw [Z_res hW o4, Z_res hW o2, e1, e3, resC_comp i4, resC_comp i2, one_mul, mul_one]

theorem unramifiedSupportConjugate_of (hW : T.Weil) (ps : ParSmul) (rc : ResComp) : UnramifiedSupportConjugate := by
  intro m π P hP K _ hkK h hh hP' u
  have hk : h ∈ Gal π.k := Gal_anti hkK hh
  have o1 : Ov (π.pt P hP) (π.pt (h • P) hP') h := ⟨le_rfl, hk, rfl⟩
  have o2 : Ov (ptK K P hP) (ptK K (h • P) hP') h := ⟨le_rfl, hh, rfl⟩
  have o3 : Ov (π.pt P hP) (ptK K P hP) 1 := ⟨hkK, one_mem _, (one_smul _ _).symm⟩
  have o4 : Ov (π.pt (h • P) hP') (ptK K (h • P) hP') 1 := ⟨hkK, one_mem _, (one_smul _ _).symm⟩
  rw [cuspidalSupport_resP] at u
  rw [ps m π P hP h hk hP', cuspidalSupport_resP, cuspidalSupport_resP, rc _ _ _ _ h o1 o2 o3 o4]
  exact unr_tr hW o2 rfl u

def LocGood : Prop := ∀ (m : ℕ) (π : AutomorphicRepresentationsGL.FC m) (v : IsDedekindDomain.HeightOneSpectrum (𝓞 π.k)) (z : ℂ),
  ((π.π.loc v).tw z).Good

theorem under_smul {k : Fld} [NumberField k] {Q : Ideal Zb} {h : G} (hh : h ∈ Gal k) :
    (h • Q).under (𝓞 k) = Q.under (𝓞 k) := by
  ext a
  simp only [Ideal.under, Ideal.mem_comap]
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  have e : h⁻¹ • algebraMap (𝓞 k) Zb a = algebraMap (𝓞 k) Zb a :=
    RingOfIntegers.ext (mem_Gal.1 (inv_mem hh) _ (a : k).2)
  rw [e]

theorem parSmul_of (hR : AutomorphicRepresentationsGL.IsRecs AutomorphicRepresentationsGL.rec') (hG : LocGood) : ParSmul := by
  intro m π Q hQ h hh hQ'
  have ev : (π.pt (h • Q) hQ').v = (π.pt Q hQ).v :=
    IsDedekindDomain.HeightOneSpectrum.ext (under_smul hh)
  have gen : ∀ (v' : IsDedekindDomain.HeightOneSpectrum (𝓞 π.k)) (ov' : (h • Q).under (𝓞 π.k) = v'.asIdeal),
      v' = (π.pt Q hQ).v →
      AutomorphicRepresentationsGL.rec' (⟨π.k, π.fd, v', h • Q, hQ', ov'⟩ : Pt) (Fin m) ((π.π.loc v').tw ((1 - (m : ℂ)) / 2)) =
        AutomorphicRepresentationsGL.resP (π.pt Q hQ) ⟨π.k, π.fd, v', h • Q, hQ', ov'⟩ h (π.normalizedTwistParameter Q hQ) := by
    rintro v' ov' rfl
    rw [hR.2 (π.pt Q hQ) ⟨π.k, π.fd, (π.pt Q hQ).v, h • Q, hQ', ov'⟩ h (RingEquiv.refl _) rfl continuous_id
      (fun a => ⟨a, (mem_Gal.1 hh a a.2).symm, rfl⟩) (fun b => ⟨b, (mem_Gal.1 hh b b.2).symm⟩) (Fin m) _ (hG m π _ _)]
    rfl
  exact gen _ rfl ev

end RegularReciprocity.RestrictedParameterSupport
end
end
section
open scoped NumberField Classical Pointwise
open NumberField
open CharactersWithLocalConditions WeilDeligneTheory UnitaryTraceFormula
open AutomorphyLiftingStatement hiding Pl
open AdelicSymplecticBasics (Pl)
noncomputable section
namespace RegularReciprocity.RestrictedParameterSupport

def AuxiliaryFieldConclusion (k : Fld) [NumberField k] : Prop := ∀ (P : Ideal Zb) (g : G) (N : Fld) (d M l : ℕ)
  (T : Set (Pl k)), P.IsMaximal → T.Finite → g ∈ Gal k → (∀ x : Zb, g • x - x ^ (GaloisComparison.qq k P ^ d) ∈ P) →
  FiniteDimensional ℚ N → GalOver k N → 0 < d → l.Prime → (l : Zb) ∉ P →
  ∃ (K : Fld) (_ : NumberField K) (_ : IsCMField K) (E₀ : Fld) (hkK : k ≤ K), IsFrob K P g ∧ Ine P ⊓ Gal K ≤ Gal N ∧
    UnitaryTraceFormula.Gd K E₀ M l ∧ (∃ (m : ℕ) (x : Qb), ¬ IsSquare m ∧ x ∈ K ∧ x ^ 2 = m) ∧ 2 * M + 8 ≤ Module.finrank ℚ K ∧
    Dec P ≤ Gal E₀ ∧ ∀ (u : Pl K) (v : UnitarySimilitudeShimura.Over K u), AutomorphicTensorProduct.und hkK u ∈ T → Dec v.P ≤ Gal E₀

def FldGc : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k], AuxiliaryFieldConclusion k
def FldGt : Prop := ∀ (k : Fld) [NumberField k] [IsTotallyReal k], AuxiliaryFieldConclusion k

def FrobUp : Prop := ∀ (F L : Fld) [NumberField F] [NumberField L] (P : Ideal Zb) (φ : G), F ≤ L → P.IsMaximal →
  IsFrob F P φ → φ ∈ Gal L → IsFrob L P φ

theorem auxiliaryFieldWithSplitPrimes_of_cases (gc : FldGc) (gt : FldGt) : AuxiliaryFieldWithSplitPrimes := by
  intro k _ tk
  rcases tk with tr | cm
  · exact gt k
  · exact gc k

theorem galOver_self (K : Fld) : GalOver K K := ⟨le_rfl, fun _ ha _ hb => mul_mem (mul_mem ha hb) (inv_mem ha)⟩

theorem real_step (fu : FrobUp) (qf : UnitaryTraceFormula.QuadraticStepExistence) {P : Ideal Zb} (hP : P.IsMaximal) {g : G} {R : Finset ℕ} {l0 : ℕ}
    (hl0 : l0 ∈ R) (hp0 : l0.Prime) (h0 : (l0 : Zb) ∈ P) (K : Fld) [NumberField K] [IsCMField K] (hU : AutomorphicTensorProduct.IsUnramifiedCMField K)
    (hF : IsFrob K P g) :
    ∃ (K' : Fld) (_ : NumberField K') (_ : IsCMField K'), K ≤ K' ∧ AutomorphicTensorProduct.IsUnramifiedCMField K' ∧ IsFrob K' P g ∧
      2 * Module.finrank ℚ K ≤ Module.finrank ℚ K' ∧ ∃ (m : ℕ) (x : Qb), ¬ IsSquare m ∧ x ∈ K' ∧ x ^ 2 = m := by
  obtain ⟨K', nK, cK, m, δ, η, q, hU'⟩ := (qf K).1 R ∅ K inferInstance (galOver_self K) hU
  obtain ⟨s, σ, C⟩ := q.cyc
  have hD : Dec P ≤ Gal (IntermediateField.adjoin ℚ {δ}) := q.spl l0 hl0 hp0 P hP h0
  have hg : g ∈ Gal K' := q.at' P hD (WeilDeligneTheory.frob_loc hF)
  refine ⟨K', nK, cK, C.le, hU', fu K K' P g C.le hP hF hg, q.deg.ge, m, δ, ?_, q.mem, ?_⟩
  · exact (Nat.prime_iff.1 q.pr.1).not_isSquare
  · have := q.sq
    simpa using this

theorem real_steps (fu : FrobUp) (qf : UnitaryTraceFormula.QuadraticStepExistence) {P : Ideal Zb} (hP : P.IsMaximal) {g : G} {R : Finset ℕ} {l0 : ℕ}
    (hl0 : l0 ∈ R) (hp0 : l0.Prime) (h0 : (l0 : Zb) ∈ P) (j : ℕ) : ∀ (K : Fld) [NumberField K] [IsCMField K],
    AutomorphicTensorProduct.IsUnramifiedCMField K → IsFrob K P g →
    ∃ (K' : Fld) (_ : NumberField K') (_ : IsCMField K'), K ≤ K' ∧ AutomorphicTensorProduct.IsUnramifiedCMField K' ∧ IsFrob K' P g ∧
      2 ^ (j + 1) * Module.finrank ℚ K ≤ Module.finrank ℚ K' ∧ ∃ (m : ℕ) (x : Qb), ¬ IsSquare m ∧ x ∈ K' ∧ x ^ 2 = m := by
  induction j with
  | zero =>
    intro K _ _ hU hF
    obtain ⟨K', a, b, c, d, e, f, rq⟩ := real_step fu qf hP hl0 hp0 h0 K hU hF
    exact ⟨K', a, b, c, d, e, by simpa using f, rq⟩
  | succ j ih =>
    intro K _ _ hU hF
    obtain ⟨K1, n1, c1, l1, u1, f1, d1, -⟩ := real_step fu qf hP hl0 hp0 h0 K hU hF
    obtain ⟨K2, n2, c2, l2, u2, f2, d2, rq⟩ := ih K1 u1 f1
    refine ⟨K2, n2, c2, l1.trans l2, u2, f2, ?_, rq⟩
    calc 2 ^ (j + 1 + 1) * Module.finrank ℚ K = 2 ^ (j + 1) * (2 * Module.finrank ℚ K) := by ring
      _ ≤ 2 ^ (j + 1) * Module.finrank ℚ K1 := Nat.mul_le_mul_left _ d1
      _ ≤ _ := d2

theorem cm_tail (fu : FrobUp) (qf : UnitaryTraceFormula.QuadraticStepExistence) (hL : UnitaryTraceFormula.PlaceSplittingProperties) {k : Fld} [NumberField k] {P : Ideal Zb} {g : G} {N : Fld}
    {M l : ℕ} {T : Set (Pl k)} (hP : P.IsMaximal) (hT : T.Finite) (K1 : Fld) [NumberField K1] [IsCMField K1]
    (hk1 : k ≤ K1) (f1 : IsFrob K1 P g) (i1 : Ine P ⊓ Gal K1 ≤ Gal N) :
    ∃ (K : Fld) (_ : NumberField K) (_ : IsCMField K) (E₀ : Fld) (hkK : k ≤ K), IsFrob K P g ∧ Ine P ⊓ Gal K ≤ Gal N ∧
      UnitaryTraceFormula.Gd K E₀ M l ∧ (∃ (m : ℕ) (x : Qb), ¬ IsSquare m ∧ x ∈ K ∧ x ^ 2 = m) ∧ 2 * M + 8 ≤ Module.finrank ℚ K ∧
      Dec P ≤ Gal E₀ ∧ ∀ (u : Pl K) (v : UnitarySimilitudeShimura.Over K u), AutomorphicTensorProduct.und hkK u ∈ T → Dec v.P ≤ Gal E₀ := by
  obtain ⟨T', hT'p, hT'c, -⟩ := (hL.2.2.1 k).2.2.2.2 (insert (plK k P hP) T) (hT.insert _)
  obtain ⟨l0, hl0T, hl0P⟩ := hT'c (plK k P hP) (Set.mem_insert _ _)
  have h0 : (l0 : Zb) ∈ P := ((hL.2.2.1 k).2.2.2.1 (plK k P hP) ⟨P, hP, rfl⟩ l0).1 hl0P
  obtain ⟨R₀, hR₀⟩ := (qf K1).2
  obtain ⟨K2, n2, c2, m, δ, η, q, h7, hU2⟩ := hR₀ (R₀ ∪ T' ∪ insert l (Finset.range (M + 2))) ∅ K1
    (fun x hx => by simp [hx]) inferInstance (galOver_self K1)
  obtain ⟨s, σ, C⟩ := q.cyc
  have hl0R : l0 ∈ R₀ ∪ T' ∪ insert l (Finset.range (M + 2)) := by simp [hl0T]
  have hD : Dec P ≤ Gal (IntermediateField.adjoin ℚ {δ}) := q.spl l0 hl0R (hT'p l0 hl0T) P hP h0
  have f2 : IsFrob K2 P g := fu K1 K2 P g C.le hP f1 (q.at' P hD (WeilDeligneTheory.frob_loc f1))
  obtain ⟨K, nK, cK, l3, hU, fK, dK, rq⟩ :=
    real_steps fu qf hP hl0R (hT'p l0 hl0T) h0 (2 * M + 8) K2 hU2 f2
  have hsq : δ ^ 2 = -(m : Qb) := by
    have := q.sq
    simpa using this
  have hE0 : IntermediateField.adjoin ℚ {δ} ≤ K := (IntermediateField.adjoin_le_iff.2 (by
    intro x hx
    rw [Set.mem_singleton_iff.1 hx]
    exact q.mem)).trans l3
  have hm0 : 0 < m := q.pr.1.pos
  have iq : ImaginaryQuadratic (IntermediateField.adjoin ℚ {δ}) := ⟨m, δ, hm0, hsq, rfl⟩
  have h1K : K1 ≤ K := C.le.trans l3
  have hkK : k ≤ K := hk1.trans h1K
  refine ⟨K, nK, cK, IntermediateField.adjoin ℚ {δ}, hkK, fK, fun s hs => i1 ⟨hs.1, Gal_anti h1K hs.2⟩,
    ⟨iq, hE0, ⟨m, δ, h7, IntermediateField.mem_adjoin_simple_self ℚ δ, hsq⟩, hU, ?_⟩, rq, ?_, hD, ?_⟩
  · intro r hr hor Q hQ hrQ
    refine q.spl r ?_ hr Q hQ hrQ
    rcases hor with h | h
    · simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_range]
      right; right; omega
    · simp [h]
  · have h1 : 1 ≤ Module.finrank ℚ K2 := Module.finrank_pos
    have h2 : 2 * M + 8 < 2 ^ (2 * M + 8) := Nat.lt_two_pow_self
    have h3 : 2 ^ (2 * M + 8) ≤ 2 ^ (2 * M + 8 + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    calc 2 * M + 8 ≤ 2 ^ (2 * M + 8 + 1) * 1 := by omega
      _ ≤ 2 ^ (2 * M + 8 + 1) * Module.finrank ℚ K2 := Nat.mul_le_mul_left _ h1
      _ ≤ _ := dK
  · intro u v hu
    obtain ⟨r, hrT, hru⟩ := hT'c (AutomorphicTensorProduct.und hkK u) (Set.mem_insert_of_mem _ hu)
    obtain ⟨⟨u', hu'⟩, -, -⟩ := hL.2.2.2 k K hkK u v
    have hrv : (r : Zb) ∈ v.P := hu' ▸ ((hL.2.2.1 k).2.2.2.1 _ u' r).1 hru
    exact q.spl r (by simp [hrT]) (hT'p r hrT) v.P v.max hrv

theorem fldGc_of (fu : FrobUp) (fc : AutomorphyLifting.TrivialMonodromyCompatibility.ExistsCMFieldWithFrobenius) (qf : UnitaryTraceFormula.QuadraticStepExistence) (hL : UnitaryTraceFormula.PlaceSplittingProperties) : FldGc := by
  intro k _ _ P g N d M l T hP hT gk gc fN gN dpos hlp hl
  obtain ⟨K1, n1, hk1, c1, f1, i1⟩ := fc k P g N d hP gk gc fN gN dpos
  exact cm_tail fu qf hL hP hT K1 hk1 f1 i1

def CmSup : Prop := ∀ (F E₀ : Fld), AutomorphyLiftingStatement.TR F → ImaginaryQuadratic E₀ → FiniteDimensional ℚ ↥(F ⊔ E₀) ∧ IsCMField ↥(F ⊔ E₀)

theorem fldGt_of (fu : FrobUp) (fa : TotallyRealModularity.TotallyRealFieldWithFrobeniusPower) (qf : UnitaryTraceFormula.QuadraticStepExistence) (hL : UnitaryTraceFormula.PlaceSplittingProperties) (cs : CmSup) : FldGt := by
  intro k _ tk P g N d M l T hP hT gk gc fN gN dpos hlp hl
  obtain ⟨K1, hk1, fd1, tr1, f1, -, i1⟩ := fa k P g N d hP gk gc fN gN dpos
  have : NumberField K1 := { to_finiteDimensional := fd1 }
  obtain ⟨T', hT'p, hT'c, -⟩ := (hL.2.2.1 k).2.2.2.2 {plK k P hP} (Set.finite_singleton _)
  obtain ⟨l0, hl0T, hl0P⟩ := hT'c (plK k P hP) rfl
  have h0 : (l0 : Zb) ∈ P := ((hL.2.2.1 k).2.2.2.1 (plK k P hP) ⟨P, hP, rfl⟩ l0).1 hl0P
  obtain ⟨δ', hδ'⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : Qb) two_pos
  have hE' : ImaginaryQuadratic (IntermediateField.adjoin ℚ {δ'}) := ⟨1, δ', one_pos, by simpa using hδ', rfl⟩
  obtain ⟨fdC, cmC⟩ := cs K1 _ ⟨fd1, tr1⟩ hE'
  have : NumberField ↥(K1 ⊔ IntermediateField.adjoin ℚ {δ'}) := { to_finiteDimensional := fdC }
  obtain ⟨R₀, hR₀⟩ := (qf (K1 ⊔ IntermediateField.adjoin ℚ {δ'})).2
  obtain ⟨K', nK', cK', m, δ, η, q, -, -⟩ := hR₀ (R₀ ∪ T') ∅ _ (fun x hx => by simp [hx]) inferInstance (galOver_self _)
  have hsq : δ ^ 2 = -(m : Qb) := by
    have := q.sq
    simpa using this
  have hE : ImaginaryQuadratic (IntermediateField.adjoin ℚ {δ}) := ⟨m, δ, q.pr.1.pos, hsq, rfl⟩
  have hD : Dec P ≤ Gal (IntermediateField.adjoin ℚ {δ}) := q.spl l0 (by simp [hl0T]) (hT'p l0 hl0T) P hP h0
  obtain ⟨fd2, cm2⟩ := cs K1 _ ⟨fd1, tr1⟩ hE
  have : NumberField ↥(K1 ⊔ IntermediateField.adjoin ℚ {δ}) := { to_finiteDimensional := fd2 }
  have f2 : IsFrob (K1 ⊔ IntermediateField.adjoin ℚ {δ}) P g :=
    fu K1 _ P g le_sup_left hP f1 (mem_Gal_sup.2 ⟨f1.1, hD (WeilDeligneTheory.frob_loc f1).1⟩)
  exact cm_tail fu qf hL hP hT _ (hk1.trans le_sup_left) f2
    fun s hs => i1 ⟨hs.1, Gal_anti le_sup_left hs.2⟩

end RegularReciprocity.RestrictedParameterSupport
end
end
